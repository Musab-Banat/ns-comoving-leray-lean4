/*
 * iv_kernels.c — ZERO-BLAS IEEE-754 Outward-Rounded Interval Arithmetic Kernels
 *
 * Compiled with:
 *   gcc -O2 -shared -fPIC -fno-fast-math -ffp-contract=off iv_kernels.c -lm -o libiv_kernels.so
 *
 * Mathematical guarantee:
 *   Under IEEE-754-2008 binary64 default round-to-nearest-even with FMA disabled
 *   (-fno-fast-math -ffp-contract=off), every scalar operation fl(x op y) satisfies
 *   |fl(x op y) - (x op y)| <= 0.5 ulp (or underflows within +-DBL_TRUE_MIN).
 *   Therefore [bump_down(fl(x op y)), bump_up(fl(x op y))] strictly encloses
 *   the exact real result (x op y) for all finite operands, WITHOUT relying on
 *   dynamic CPU rounding-mode registers (fesetround) or any BLAS black box.
 */

#include <math.h>
#include <stdint.h>
#include <string.h>
#include <float.h>

static inline double bump_up(double x) {
    if (!isfinite(x)) return nextafter(x, INFINITY);
    if (x == 0.0) return DBL_TRUE_MIN;
    uint64_t u;
    memcpy(&u, &x, sizeof(u));
    if (x > 0.0) {
        u += 1ULL;
    } else {
        u -= 1ULL;
    }
    double r;
    memcpy(&r, &u, sizeof(r));
    return r;
}

static inline double bump_down(double x) {
    if (!isfinite(x)) return nextafter(x, -INFINITY);
    if (x == 0.0) return -DBL_TRUE_MIN;
    uint64_t u;
    memcpy(&u, &x, sizeof(u));
    if (x > 0.0) {
        u -= 1ULL;
    } else {
        u += 1ULL;
    }
    double r;
    memcpy(&r, &u, sizeof(r));
    return r;
}

/* Unit test verifying bit-for-bit identity of bump_up/bump_down vs libm nextafter */
int test_bump_vs_nextafter(const double *vals, int n) {
    for (int i = 0; i < n; ++i) {
        double x = vals[i];
        double bu = bump_up(x);
        double nu = nextafter(x, INFINITY);
        double bd = bump_down(x);
        double nd = nextafter(x, -INFINITY);
        /* Note: nextafter(-0.0, +inf) = +DBL_TRUE_MIN and nextafter(+0.0, -inf) = -DBL_TRUE_MIN;
           nextafter(DBL_TRUE_MIN, -inf) = +0.0 vs bump_down(DBL_TRUE_MIN) = +0.0.
           Compare exact numerical equality and sign consistency (or exact bit equality for nonzero). */
        if (isnan(x)) {
            if (!isnan(bu) || !isnan(bd)) return 0;
        } else {
            if (bu != nu || bd != nd) return 0;
        }
    }
    return 1;
}

static inline void iv_mul_acc(double al, double ah, double bl, double bh,
                              double *slo, double *shi) {
    if ((al == 0.0 && ah == 0.0) || (bl == 0.0 && bh == 0.0)) return;
    double p1 = al * bl;
    double p2 = al * bh;
    double p3 = ah * bl;
    double p4 = ah * bh;
    double pmin = p1;
    if (p2 < pmin) pmin = p2;
    if (p3 < pmin) pmin = p3;
    if (p4 < pmin) pmin = p4;
    double pmax = p1;
    if (p2 > pmax) pmax = p2;
    if (p3 > pmax) pmax = p3;
    if (p4 > pmax) pmax = p4;
    double plo = bump_down(pmin);
    double phi = bump_up(pmax);
    *slo = bump_down(*slo + plo);
    *shi = bump_up(*shi + phi);
}

static inline void iv_mul_pt_acc(double a, double bl, double bh,
                                 double *slo, double *shi) {
    if (a == 0.0 || (bl == 0.0 && bh == 0.0)) return;
    double plo, phi;
    if (a > 0.0) {
        plo = bump_down(a * bl);
        phi = bump_up(a * bh);
    } else {
        plo = bump_down(a * bh);
        phi = bump_up(a * bl);
    }
    *slo = bump_down(*slo + plo);
    *shi = bump_up(*shi + phi);
}

static inline void iv_sq_acc(double al, double ah, double *slo, double *shi) {
    if (al == 0.0 && ah == 0.0) return;
    double a1 = fabs(al);
    double a2 = fabs(ah);
    double hi_a = (a1 > a2) ? a1 : a2;
    double phi = bump_up(hi_a * hi_a);
    double plo;
    if (al <= 0.0 && ah >= 0.0) {
        plo = 0.0;
    } else {
        double lo_a = (a1 < a2) ? a1 : a2;
        double d = bump_down(lo_a * lo_a);
        plo = (d > 0.0) ? d : 0.0;
    }
    if (plo > 0.0) {
        double s = bump_down(*slo + plo);
        *slo = (s > 0.0) ? s : 0.0;
    }
    *shi = bump_up(*shi + phi);
}

/* C = A @ B, A is (M x K), B is (K x N), C is (M x N) */
void iv_matmul_zero_blas_c(int M, int K, int N,
                           const double *Alo, const double *Ahi,
                           const double *Blo, const double *Bhi,
                           double *Clo, double *Chi) {
    for (int i = 0; i < M; ++i) {
        const double *al_row = Alo + (size_t)i * K;
        const double *ah_row = Ahi + (size_t)i * K;
        double *cl_row = Clo + (size_t)i * N;
        double *ch_row = Chi + (size_t)i * N;
        for (int j = 0; j < N; ++j) {
            cl_row[j] = 0.0;
            ch_row[j] = 0.0;
        }
        for (int k = 0; k < K; ++k) {
            double al = al_row[k];
            double ah = ah_row[k];
            if (al == 0.0 && ah == 0.0) continue;
            const double *bl_row = Blo + (size_t)k * N;
            const double *bh_row = Bhi + (size_t)k * N;
            for (int j = 0; j < N; ++j) {
                iv_mul_acc(al, ah, bl_row[j], bh_row[j], &cl_row[j], &ch_row[j]);
            }
        }
    }
}

/* C = A_pt @ B_iv */
void iv_matmul_pt_left_c(int M, int K, int N,
                         const double *A,
                         const double *Blo, const double *Bhi,
                         double *Clo, double *Chi) {
    for (int i = 0; i < M; ++i) {
        const double *a_row = A + (size_t)i * K;
        double *cl_row = Clo + (size_t)i * N;
        double *ch_row = Chi + (size_t)i * N;
        for (int j = 0; j < N; ++j) {
            cl_row[j] = 0.0;
            ch_row[j] = 0.0;
        }
        for (int k = 0; k < K; ++k) {
            double a = a_row[k];
            if (a == 0.0) continue;
            const double *bl_row = Blo + (size_t)k * N;
            const double *bh_row = Bhi + (size_t)k * N;
            for (int j = 0; j < N; ++j) {
                iv_mul_pt_acc(a, bl_row[j], bh_row[j], &cl_row[j], &ch_row[j]);
            }
        }
    }
}

/* C = A_iv @ B_pt */
void iv_matmul_pt_right_c(int M, int K, int N,
                          const double *Alo, const double *Ahi,
                          const double *B,
                          double *Clo, double *Chi) {
    for (int i = 0; i < M; ++i) {
        const double *al_row = Alo + (size_t)i * K;
        const double *ah_row = Ahi + (size_t)i * K;
        double *cl_row = Clo + (size_t)i * N;
        double *ch_row = Chi + (size_t)i * N;
        for (int j = 0; j < N; ++j) {
            cl_row[j] = 0.0;
            ch_row[j] = 0.0;
        }
        for (int k = 0; k < K; ++k) {
            double al = al_row[k];
            double ah = ah_row[k];
            if (al == 0.0 && ah == 0.0) continue;
            const double *b_row = B + (size_t)k * N;
            for (int j = 0; j < N; ++j) {
                iv_mul_pt_acc(b_row[j], al, ah, &cl_row[j], &ch_row[j]);
            }
        }
    }
}

/* C = A_pt @ B_pt */
void iv_matmul_pt_pt_c(int M, int K, int N,
                       const double *A, const double *B,
                       double *Clo, double *Chi) {
    for (int i = 0; i < M; ++i) {
        const double *a_row = A + (size_t)i * K;
        double *cl_row = Clo + (size_t)i * N;
        double *ch_row = Chi + (size_t)i * N;
        for (int j = 0; j < N; ++j) {
            cl_row[j] = 0.0;
            ch_row[j] = 0.0;
        }
        for (int k = 0; k < K; ++k) {
            double a = a_row[k];
            if (a == 0.0) continue;
            const double *b_row = B + (size_t)k * N;
            for (int j = 0; j < N; ++j) {
                double b = b_row[j];
                if (b == 0.0) continue;
                double p = a * b;
                double plo = bump_down(p);
                double phi = bump_up(p);
                cl_row[j] = bump_down(cl_row[j] + plo);
                ch_row[j] = bump_up(ch_row[j] + phi);
            }
        }
    }
}

/* Symmetric Gram G = A^T @ A where A is (K x N), G is (N x N) */
void iv_gram_ata_c(int K, int N,
                   const double *Alo, const double *Ahi,
                   double *Glo, double *Ghi) {
    for (int i = 0; i < N * N; ++i) {
        Glo[i] = 0.0;
        Ghi[i] = 0.0;
    }
    int nz[4096];
    for (int k = 0; k < K; ++k) {
        const double *al_row = Alo + (size_t)k * N;
        const double *ah_row = Ahi + (size_t)k * N;
        int nnz = 0;
        if (N <= 4096) {
            for (int i = 0; i < N; ++i) {
                if (al_row[i] != 0.0 || ah_row[i] != 0.0) nz[nnz++] = i;
            }
            for (int a = 0; a < nnz; ++a) {
                int i = nz[a];
                double ali = al_row[i];
                double ahi = ah_row[i];
                double *gl_row = Glo + (size_t)i * N;
                double *gh_row = Ghi + (size_t)i * N;
                iv_sq_acc(ali, ahi, &gl_row[i], &gh_row[i]);
                for (int b = a + 1; b < nnz; ++b) {
                    int j = nz[b];
                    iv_mul_acc(ali, ahi, al_row[j], ah_row[j], &gl_row[j], &gh_row[j]);
                }
            }
        } else {
            for (int i = 0; i < N; ++i) {
                double ali = al_row[i];
                double ahi = ah_row[i];
                if (ali == 0.0 && ahi == 0.0) continue;
                double *gl_row = Glo + (size_t)i * N;
                double *gh_row = Ghi + (size_t)i * N;
                iv_sq_acc(ali, ahi, &gl_row[i], &gh_row[i]);
                for (int j = i + 1; j < N; ++j) {
                    iv_mul_acc(ali, ahi, al_row[j], ah_row[j], &gl_row[j], &gh_row[j]);
                }
            }
        }
    }
    for (int i = 0; i < N; ++i) {
        for (int j = i + 1; j < N; ++j) {
            Glo[(size_t)j * N + i] = Glo[(size_t)i * N + j];
            Ghi[(size_t)j * N + i] = Ghi[(size_t)i * N + j];
        }
    }
}

/* Symmetric Gram G = A_pt^T @ A_pt where A is (K x N), G is (N x N) */
void iv_gram_pt_ata_c(int K, int N, const double *A, double *Glo, double *Ghi) {
    for (int i = 0; i < N * N; ++i) {
        Glo[i] = 0.0;
        Ghi[i] = 0.0;
    }
    for (int k = 0; k < K; ++k) {
        const double *a_row = A + (size_t)k * N;
        for (int i = 0; i < N; ++i) {
            double ai = a_row[i];
            if (ai == 0.0) continue;
            double *gl_row = Glo + (size_t)i * N;
            double *gh_row = Ghi + (size_t)i * N;
            double pii = ai * ai;
            double d = bump_down(pii);
            if (d > 0.0) {
                double s = bump_down(gl_row[i] + d);
                gl_row[i] = (s > 0.0) ? s : 0.0;
            }
            gh_row[i] = bump_up(gh_row[i] + bump_up(pii));
            for (int j = i + 1; j < N; ++j) {
                double aj = a_row[j];
                if (aj == 0.0) continue;
                double p = ai * aj;
                gl_row[j] = bump_down(gl_row[j] + bump_down(p));
                gh_row[j] = bump_up(gh_row[j] + bump_up(p));
            }
        }
    }
    for (int i = 0; i < N; ++i) {
        for (int j = i + 1; j < N; ++j) {
            Glo[(size_t)j * N + i] = Glo[(size_t)i * N + j];
            Ghi[(size_t)j * N + i] = Ghi[(size_t)i * N + j];
        }
    }
}

/*
 * Alefeld-Mayer / Rump Interval Cholesky SPD certificate.
 * Returns 1 if EVERY symmetric matrix M in [Mlo, Mhi] is strictly SPD, else 0.
 * Writes minimum certified diagonal pivot lower bound into *min_piv_out.
 */
int iv_cholesky_certify_spd_c(int n, const double *Mlo, const double *Mhi,
                              double *Llo, double *Lhi, double *min_piv_out) {
    for (int i = 0; i < n * n; ++i) {
        Llo[i] = 0.0;
        Lhi[i] = 0.0;
    }
    double min_piv = INFINITY;
    for (int j = 0; j < n; ++j) {
        double slo = 0.0, shi = 0.0;
        const double *ll_j = Llo + (size_t)j * n;
        const double *lh_j = Lhi + (size_t)j * n;
        for (int k = 0; k < j; ++k) {
            iv_sq_acc(ll_j[k], lh_j[k], &slo, &shi);
        }
        double dlo = bump_down(Mlo[(size_t)j * n + j] - shi);
        double dhi = bump_up(Mhi[(size_t)j * n + j] - slo);
        if (!(dlo > 0.0) || !isfinite(dlo) || !isfinite(dhi)) {
            *min_piv_out = dlo;
            return 0;
        }
        double ljj_lo = bump_down(sqrt(dlo));
        double ljj_hi = bump_up(sqrt(dhi));
        if (!(ljj_lo > 0.0) || !isfinite(ljj_lo) || !isfinite(ljj_hi)) {
            *min_piv_out = 0.0;
            return 0;
        }
        Llo[(size_t)j * n + j] = ljj_lo;
        Lhi[(size_t)j * n + j] = ljj_hi;
        if (ljj_lo < min_piv) min_piv = ljj_lo;

        for (int i = j + 1; i < n; ++i) {
            const double *ll_i = Llo + (size_t)i * n;
            const double *lh_i = Lhi + (size_t)i * n;
            double ilo = 0.0, ihi = 0.0;
            for (int k = 0; k < j; ++k) {
                iv_mul_acc(ll_i[k], lh_i[k], ll_j[k], lh_j[k], &ilo, &ihi);
            }
            double nlo = bump_down(Mlo[(size_t)i * n + j] - ihi);
            double nhi = bump_up(Mhi[(size_t)i * n + j] - ilo);
            /* Divide [nlo, nhi] by positive [ljj_lo, ljj_hi] */
            double q1 = nlo / ljj_lo;
            double q2 = nlo / ljj_hi;
            double q3 = nhi / ljj_lo;
            double q4 = nhi / ljj_hi;
            double qmin = q1;
            if (q2 < qmin) qmin = q2;
            if (q3 < qmin) qmin = q3;
            if (q4 < qmin) qmin = q4;
            double qmax = q1;
            if (q2 > qmax) qmax = q2;
            if (q3 > qmax) qmax = q3;
            if (q4 > qmax) qmax = q4;
            Llo[(size_t)i * n + j] = bump_down(qmin);
            Lhi[(size_t)i * n + j] = bump_up(qmax);
        }
    }
    *min_piv_out = min_piv;
    return 1;
}

/* =========================================================================
 * Sparse Fourier-Space 3D Navier-Stokes Interval Convolution Kernels
 * ========================================================================= */

static inline void iv_add_s(double al, double ah, double bl, double bh,
                            double *ol, double *oh) {
    *ol = bump_down(al + bl);
    *oh = bump_up(ah + bh);
}

static inline void iv_sub_s(double al, double ah, double bl, double bh,
                            double *ol, double *oh) {
    *ol = bump_down(al - bh);
    *oh = bump_up(ah - bl);
}

static inline void iv_mul_s(double al, double ah, double bl, double bh,
                            double *ol, double *oh) {
    if ((al == 0.0 && ah == 0.0) || (bl == 0.0 && bh == 0.0)) {
        *ol = 0.0;
        *oh = 0.0;
        return;
    }
    double p1 = al * bl;
    double p2 = al * bh;
    double p3 = ah * bl;
    double p4 = ah * bh;
    double pmin = p1;
    if (p2 < pmin) pmin = p2;
    if (p3 < pmin) pmin = p3;
    if (p4 < pmin) pmin = p4;
    double pmax = p1;
    if (p2 > pmax) pmax = p2;
    if (p3 > pmax) pmax = p3;
    if (p4 > pmax) pmax = p4;
    *ol = bump_down(pmin);
    *oh = bump_up(pmax);
}

static inline void iv_mul_pt_s(double al, double ah, double c,
                               double *ol, double *oh) {
    if (c == 0.0 || (al == 0.0 && ah == 0.0)) {
        *ol = 0.0;
        *oh = 0.0;
        return;
    }
    if (c > 0.0) {
        *ol = bump_down(al * c);
        *oh = bump_up(ah * c);
    } else {
        *ol = bump_down(ah * c);
        *oh = bump_up(al * c);
    }
}

static inline void iv_div_pos_pt_s(double al, double ah, double dpos,
                                   double *ol, double *oh) {
    if (al == 0.0 && ah == 0.0) {
        *ol = 0.0;
        *oh = 0.0;
        return;
    }
    *ol = bump_down(al / dpos);
    *oh = bump_up(ah / dpos);
}

static inline void iv_dot3_pt_s(const double *alo, const double *ahi,
                                const double *q, double *ol, double *oh) {
    double s0l, s0h, s1l, s1h, s2l, s2h, t1l, t1h;
    iv_mul_pt_s(alo[0], ahi[0], q[0], &s0l, &s0h);
    iv_mul_pt_s(alo[1], ahi[1], q[1], &s1l, &s1h);
    iv_mul_pt_s(alo[2], ahi[2], q[2], &s2l, &s2h);
    iv_add_s(s0l, s0h, s1l, s1h, &t1l, &t1h);
    iv_add_s(t1l, t1h, s2l, s2h, ol, oh);
}

static inline void iv_dot3_iv_s(const double *alo, const double *ahi,
                                const double *blo, const double *bhi,
                                double *ol, double *oh) {
    double s0l, s0h, s1l, s1h, s2l, s2h, t1l, t1h;
    iv_mul_s(alo[0], ahi[0], blo[0], bhi[0], &s0l, &s0h);
    iv_mul_s(alo[1], ahi[1], blo[1], bhi[1], &s1l, &s1h);
    iv_mul_s(alo[2], ahi[2], blo[2], bhi[2], &s2l, &s2h);
    iv_add_s(s0l, s0h, s1l, s1h, &t1l, &t1h);
    iv_add_s(t1l, t1h, s2l, s2h, ol, oh);
}

static void leray_inv_lap_box_c(int N_box, int zero_idx,
                                const double *K_box, const double *K2_box_pos,
                                const double *G_lo, const double *G_hi,
                                double *H_lo, double *H_hi) {
    for (int f = 0; f < N_box; ++f) {
        if (f == zero_idx) {
            H_lo[3*f] = 0.0; H_lo[3*f+1] = 0.0; H_lo[3*f+2] = 0.0;
            H_hi[3*f] = 0.0; H_hi[3*f+1] = 0.0; H_hi[3*f+2] = 0.0;
            continue;
        }
        const double *gl = G_lo + 3*f;
        const double *gh = G_hi + 3*f;
        if (gl[0] == 0.0 && gh[0] == 0.0 && gl[1] == 0.0 && gh[1] == 0.0 && gl[2] == 0.0 && gh[2] == 0.0) {
            H_lo[3*f] = 0.0; H_lo[3*f+1] = 0.0; H_lo[3*f+2] = 0.0;
            H_hi[3*f] = 0.0; H_hi[3*f+1] = 0.0; H_hi[3*f+2] = 0.0;
            continue;
        }
        const double *kv = K_box + 3*f;
        double k2 = K2_box_pos[f];
        double kgl, kgh, dotl, doth;
        iv_dot3_pt_s(gl, gh, kv, &kgl, &kgh);
        iv_div_pos_pt_s(kgl, kgh, k2, &dotl, &doth);
        for (int c = 0; c < 3; ++c) {
            double kdl, kdh, pgl, pgh;
            iv_mul_pt_s(dotl, doth, kv[c], &kdl, &kdh);
            iv_sub_s(gl[c], gh[c], kdl, kdh, &pgl, &pgh);
            iv_div_pos_pt_s(pgl, pgh, k2, &H_lo[3*f + c], &H_hi[3*f + c]);
        }
    }
}

static void project_H_box_c(int d, const int *P_f_base,
                            const int *orb_off, const int *orb_k2,
                            const int *orb_m_idx,
                            const double *orb_c_lo, const double *orb_c_hi,
                            const double *H_lo, const double *H_hi,
                            double *out_lo, double *out_hi) {
    for (int beta = 0; beta < d; ++beta) {
        int s = orb_off[beta];
        int e = orb_off[beta + 1];
        double k2 = (double)orb_k2[beta];
        double acc_l = 0.0, acc_h = 0.0;
        for (int r = s; r < e; ++r) {
            int f = P_f_base[orb_m_idx[r]];
            double dl, dh;
            iv_dot3_iv_s(H_lo + 3*f, H_hi + 3*f, orb_c_lo + 3*r, orb_c_hi + 3*r, &dl, &dh);
            acc_l = bump_down(acc_l + dl);
            acc_h = bump_up(acc_h + dh);
        }
        out_lo[beta] = bump_down(acc_l * k2);
        out_hi[beta] = bump_up(acc_h * k2);
    }
}

/* Rigorous sparse Fourier Q(u, v) = (-Delta)^{-1} P((u . grad) v) in box */
void eval_Q_bilinear_iv_c(int M_k, int N_box, int Sxy, int Sz, int zero_idx,
                          const int *P_int, const double *P_arr, const int *P_f_base,
                          const double *K_box, const double *K2_box_pos,
                          const double *Bu_lo, const double *Bu_hi,
                          const double *Bv_lo, const double *Bv_hi,
                          double *G_lo, double *G_hi,
                          double *H_lo, double *H_hi) {
    for (int i = 0; i < 3 * N_box; ++i) {
        G_lo[i] = 0.0;
        G_hi[i] = 0.0;
    }
    for (int m2 = 0; m2 < M_k; ++m2) {
        const double *cl = Bv_lo + 3*m2;
        const double *ch = Bv_hi + 3*m2;
        if (cl[0] == 0.0 && ch[0] == 0.0 && cl[1] == 0.0 && ch[1] == 0.0 && cl[2] == 0.0 && ch[2] == 0.0)
            continue;
        const int *qi = P_int + 3*m2;
        const double *qf = P_arr + 3*m2;
        int dq_flat = (qi[0] * Sxy + qi[1]) * Sz + (qi[2] / 2);
        for (int m1 = 0; m1 < M_k; ++m1) {
            const double *bl = Bu_lo + 3*m1;
            const double *bh = Bu_hi + 3*m1;
            if (bl[0] == 0.0 && bh[0] == 0.0 && bl[1] == 0.0 && bh[1] == 0.0 && bl[2] == 0.0 && bh[2] == 0.0)
                continue;
            double bpql, bpqh;
            iv_dot3_pt_s(bl, bh, qf, &bpql, &bpqh);
            if (bpql == 0.0 && bpqh == 0.0) continue;
            int out_f = P_f_base[m1] + dq_flat;
            for (int c = 0; c < 3; ++c) {
                double tl, th;
                iv_mul_s(bpql, bpqh, cl[c], ch[c], &tl, &th);
                iv_sub_s(G_lo[3*out_f + c], G_hi[3*out_f + c], tl, th,
                         &G_lo[3*out_f + c], &G_hi[3*out_f + c]);
            }
        }
    }
    leray_inv_lap_box_c(N_box, zero_idx, K_box, K2_box_pos, G_lo, G_hi, H_lo, H_hi);
}

/*
 * Complete exact sparse Fourier interval assembly of:
 *   A11 (d x d), A11_adj (d x d), L21 (3*n_tail_orb x d), L12s (3*n_tail_orb x d)
 * If add_identity != 0, adds I_d to A11 and A11_adj (for DF(u) = I + B_u);
 * if add_identity == 0, omits I_d (for tangent bilinear operator B_v).
 */
void eval_linear_ops_iv_c(int d, int M_k, int N_box, int Sxy, int Sz, int zero_idx,
                          int n_tail_orb, int add_identity,
                          const double *P_arr, const int *P_f_base,
                          const double *K_box, const double *K2_box_pos,
                          const int *tail_orb_flat, const double *w_lo, const double *w_hi,
                          const int *orb_off, const int *orb_k2,
                          const int *orb_m_idx, const int *orb_q_int,
                          const double *orb_c_lo, const double *orb_c_hi,
                          const double *B_lo, const double *B_hi,
                          double *A11_lo, double *A11_hi,
                          double *A11_adj_lo, double *A11_adj_hi,
                          double *L21_lo, double *L21_hi,
                          double *L12s_lo, double *L12s_hi,
                          double *work_G_lo, double *work_G_hi,
                          double *work_Gs_lo, double *work_Gs_hi,
                          double *work_H_lo, double *work_H_hi,
                          double *work_col_lo, double *work_col_hi) {
    int n_rows = 3 * n_tail_orb;
    for (int i = 0; i < d * d; ++i) {
        A11_lo[i] = 0.0; A11_hi[i] = 0.0;
        A11_adj_lo[i] = 0.0; A11_adj_hi[i] = 0.0;
    }
    if (add_identity) {
        for (int i = 0; i < d; ++i) {
            A11_lo[i * d + i] = 1.0; A11_hi[i * d + i] = 1.0;
            A11_adj_lo[i * d + i] = 1.0; A11_adj_hi[i * d + i] = 1.0;
        }
    }

    for (int alpha = 0; alpha < d; ++alpha) {
        for (int i = 0; i < 3 * N_box; ++i) {
            work_G_lo[i] = 0.0; work_G_hi[i] = 0.0;
            work_Gs_lo[i] = 0.0; work_Gs_hi[i] = 0.0;
        }
        int s = orb_off[alpha];
        int e = orb_off[alpha + 1];
        for (int r = s; r < e; ++r) {
            const int *qi = orb_q_int + 3*r;
            double qf[3] = { (double)qi[0], (double)qi[1], (double)qi[2] };
            const double *cl = orb_c_lo + 3*r;
            const double *ch = orb_c_hi + 3*r;
            int dq_flat = (qi[0] * Sxy + qi[1]) * Sz + (qi[2] / 2);

            for (int m = 0; m < M_k; ++m) {
                const double *bl = B_lo + 3*m;
                const double *bh = B_hi + 3*m;
                if (bl[0] == 0.0 && bh[0] == 0.0 && bl[1] == 0.0 && bh[1] == 0.0 && bl[2] == 0.0 && bh[2] == 0.0)
                    continue;
                const double *pf = P_arr + 3*m;
                int out_f = P_f_base[m] + dq_flat;

                double bpql, bpqh, cqpl, cqph, bpcl, bpch;
                iv_dot3_pt_s(bl, bh, qf, &bpql, &bpqh);
                iv_dot3_pt_s(cl, ch, pf, &cqpl, &cqph);
                iv_dot3_iv_s(bl, bh, cl, ch, &bpcl, &bpch);

                for (int c = 0; c < 3; ++c) {
                    double t1l, t1h, t2l, t2h, sl, sh;
                    iv_mul_s(bpql, bpqh, cl[c], ch[c], &t1l, &t1h);
                    iv_mul_s(cqpl, cqph, bl[c], bh[c], &t2l, &t2h);
                    iv_add_s(t1l, t1h, t2l, t2h, &sl, &sh);
                    iv_sub_s(work_G_lo[3*out_f + c], work_G_hi[3*out_f + c], sl, sh,
                             &work_G_lo[3*out_f + c], &work_G_hi[3*out_f + c]);

                    double t3l, t3h, dsl, dsh;
                    iv_mul_pt_s(bpcl, bpch, pf[c], &t3l, &t3h);
                    iv_sub_s(t1l, t1h, t3l, t3h, &dsl, &dsh);
                    iv_add_s(work_Gs_lo[3*out_f + c], work_Gs_hi[3*out_f + c], dsl, dsh,
                             &work_Gs_lo[3*out_f + c], &work_Gs_hi[3*out_f + c]);
                }
            }
        }

        /* Forward H = (-Delta)^{-1} P G -> project to A11 col alpha and extract L21 col alpha */
        leray_inv_lap_box_c(N_box, zero_idx, K_box, K2_box_pos,
                            work_G_lo, work_G_hi, work_H_lo, work_H_hi);
        project_H_box_c(d, P_f_base, orb_off, orb_k2, orb_m_idx, orb_c_lo, orb_c_hi,
                        work_H_lo, work_H_hi, work_col_lo, work_col_hi);
        for (int beta = 0; beta < d; ++beta) {
            iv_add_s(A11_lo[beta * d + alpha], A11_hi[beta * d + alpha],
                     work_col_lo[beta], work_col_hi[beta],
                     &A11_lo[beta * d + alpha], &A11_hi[beta * d + alpha]);
        }
        for (int t = 0; t < n_tail_orb; ++t) {
            int f = tail_orb_flat[t];
            double wl = w_lo[t], wh = w_hi[t];
            for (int c = 0; c < 3; ++c) {
                int row = 3 * t + c;
                iv_mul_s(work_H_lo[3*f + c], work_H_hi[3*f + c], wl, wh,
                         &L21_lo[(size_t)row * d + alpha], &L21_hi[(size_t)row * d + alpha]);
            }
        }

        /* Adjoint Hs = (-Delta)^{-1} P Gs -> project to A11_adj col alpha and extract L12s col alpha */
        leray_inv_lap_box_c(N_box, zero_idx, K_box, K2_box_pos,
                            work_Gs_lo, work_Gs_hi, work_H_lo, work_H_hi);
        project_H_box_c(d, P_f_base, orb_off, orb_k2, orb_m_idx, orb_c_lo, orb_c_hi,
                        work_H_lo, work_H_hi, work_col_lo, work_col_hi);
        for (int beta = 0; beta < d; ++beta) {
            iv_add_s(A11_adj_lo[beta * d + alpha], A11_adj_hi[beta * d + alpha],
                     work_col_lo[beta], work_col_hi[beta],
                     &A11_adj_lo[beta * d + alpha], &A11_adj_hi[beta * d + alpha]);
        }
        for (int t = 0; t < n_tail_orb; ++t) {
            int f = tail_orb_flat[t];
            double wl = w_lo[t], wh = w_hi[t];
            for (int c = 0; c < 3; ++c) {
                int row = 3 * t + c;
                iv_mul_s(work_H_lo[3*f + c], work_H_hi[3*f + c], wl, wh,
                         &L12s_lo[(size_t)row * d + alpha], &L12s_hi[(size_t)row * d + alpha]);
            }
        }
    }
    (void)n_rows;
}

/* General cross-Gram C = A^T @ B where A and B are (K x N), C is (N x N) */
void iv_cross_atb_c(int K, int N,
                    const double *Alo, const double *Ahi,
                    const double *Blo, const double *Bhi,
                    double *Clo, double *Chi) {
    for (int i = 0; i < N * N; ++i) {
        Clo[i] = 0.0;
        Chi[i] = 0.0;
    }
    int nza[4096], nzb[4096];
    for (int k = 0; k < K; ++k) {
        const double *al_row = Alo + (size_t)k * N;
        const double *ah_row = Ahi + (size_t)k * N;
        const double *bl_row = Blo + (size_t)k * N;
        const double *bh_row = Bhi + (size_t)k * N;
        if (N <= 4096) {
            int na = 0, nb = 0;
            for (int i = 0; i < N; ++i) {
                if (al_row[i] != 0.0 || ah_row[i] != 0.0) nza[na++] = i;
                if (bl_row[i] != 0.0 || bh_row[i] != 0.0) nzb[nb++] = i;
            }
            if (na == 0 || nb == 0) continue;
            for (int a = 0; a < na; ++a) {
                int i = nza[a];
                double ali = al_row[i];
                double ahi = ah_row[i];
                double *cl_row = Clo + (size_t)i * N;
                double *ch_row = Chi + (size_t)i * N;
                for (int b = 0; b < nb; ++b) {
                    int j = nzb[b];
                    iv_mul_acc(ali, ahi, bl_row[j], bh_row[j], &cl_row[j], &ch_row[j]);
                }
            }
        } else {
            for (int i = 0; i < N; ++i) {
                double ali = al_row[i];
                double ahi = ah_row[i];
                if (ali == 0.0 && ahi == 0.0) continue;
                double *cl_row = Clo + (size_t)i * N;
                double *ch_row = Chi + (size_t)i * N;
                for (int j = 0; j < N; ++j) {
                    iv_mul_acc(ali, ahi, bl_row[j], bh_row[j], &cl_row[j], &ch_row[j]);
                }
            }
        }
    }
}
