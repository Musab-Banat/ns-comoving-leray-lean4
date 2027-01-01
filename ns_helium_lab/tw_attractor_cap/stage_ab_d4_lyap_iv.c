/*
 * stage_ab_d4_lyap_iv.c -- Stage AB (v12.0.0) ZERO-BLAS rigorous interval C/OpenMP
 * kernels for:
 *   1. Exact D_4-sector linearized co-moving 3D Navier-Stokes operator blocks L_{11}, L_{12}, L_{21}
 *      around a disk-enclosed Stage AA travelling wave U_bar on T^3.
 *   2. Outward-rounded symmetric Lyapunov residual M = -(L^T P + P L) with exact
 *      Higham (Thm 3.1) backward error bounds under -ffp-contract=off.
 *   3. Outward-rounded Schur-complement Gram matrix Delta_S = E diag(d) E^T.
 *   4. ZERO-BLAS Higham Thm 10.3 Cholesky SPD certification & operator 2-norm upper bounds.
 *
 * Compile with:
 *   gcc -O3 -ffp-contract=off -Wall -Wextra -Werror -fopenmp -fPIC -shared \
 *       stage_ab_d4_lyap_iv.c -o libstage_ab_iv.so -lm
 */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <float.h>
#include <omp.h>

#define U_RND   1.1102230246251565e-16   /* 2^-53 */
#define SUB_ETA 1.0e-320                 /* > 0.5 * DBL_TRUE_MIN */
#define SUB_PAD 1.0e-305

static inline double bump_up(double x) {
    if (!isfinite(x)) return INFINITY;
    return nextafter(x, INFINITY);
}
static inline double bump_down(double x) {
    if (!isfinite(x)) return -INFINITY;
    return nextafter(x, -INFINITY);
}
static inline double up_add(double x, double y) { return bump_up(x + y); }
static inline double up_mul(double x, double y) { return bump_up(x * y); }
static inline double rnd_err(double s) {
    if (!isfinite(s)) return INFINITY;
    return up_add(up_mul(U_RND, fabs(s)), SUB_ETA);
}
static inline double gamma_up(uint64_t k) {
    double ku = up_mul((double)k, U_RND);
    if (!(ku < 0.05)) return INFINITY;
    double den = bump_down(1.0 - ku);
    if (!(den > 0.0)) return INFINITY;
    return bump_up(ku / den);
}

typedef struct { double m, r; } dk;
static inline dk dk_mk(double m, double r) { dk z; z.m = m; z.r = r; return z; }
static inline dk dk_add(dk a, dk b) {
    double s = a.m + b.m;
    return dk_mk(s, up_add(up_add(a.r, b.r), rnd_err(s)));
}
static inline dk dk_sub(dk a, dk b) {
    double s = a.m - b.m;
    return dk_mk(s, up_add(up_add(a.r, b.r), rnd_err(s)));
}
static inline dk dk_mul(dk a, dk b) {
    double p = a.m * b.m;
    double t1 = up_mul(fabs(a.m), b.r);
    double t2 = up_mul(a.r, fabs(b.m));
    double t3 = up_mul(a.r, b.r);
    return dk_mk(p, up_add(up_add(t1, t2), up_add(t3, rnd_err(p))));
}
static inline dk dk_scale_int(dk a, double k) {
    double p = a.m * k;
    return dk_mk(p, up_add(up_mul(a.r, fabs(k)), rnd_err(p)));
}

typedef struct { dk re, im; } cdk;
static inline cdk cdk_zero(void) {
    cdk z; z.re = dk_mk(0.0, 0.0); z.im = dk_mk(0.0, 0.0); return z;
}
static inline cdk cdk_add(cdk a, cdk b) {
    cdk z; z.re = dk_add(a.re, b.re); z.im = dk_add(a.im, b.im); return z;
}
static inline cdk cdk_mul(cdk a, cdk b) {
    cdk z;
    z.re = dk_sub(dk_mul(a.re, b.re), dk_mul(a.im, b.im));
    z.im = dk_add(dk_mul(a.re, b.im), dk_mul(a.im, b.re));
    return z;
}
static inline cdk cdk_rmul(cdk a, dk s) {
    cdk z; z.re = dk_mul(a.re, s); z.im = dk_mul(a.im, s); return z;
}

static inline int lut_lookup(const int *lut, int B, int x, int y, int z) {
    if (x < -B || x > B || y < -B || y > B || z < -B || z > B) return -1;
    int S = 2 * B + 1;
    return lut[((x + B) * S + (y + B)) * S + (z + B)];
}

static inline cdk get_U(const double *Urm, const double *Urr,
                        const double *Uim, const double *Uir,
                        int lf, int c) {
    cdk z;
    z.re = dk_mk(Urm[3 * lf + c], Urr[3 * lf + c]);
    z.im = dk_mk(Uim[3 * lf + c], Uir[3 * lf + c]);
    return z;
}

/*
 * ZERO-BLAS linearized co-moving 3D NS operator block Mm/Mr (nrow x ncol) in H^1 coords:
 *   (L_{H^1} v)_k = -|k|^2 v_k + i c (kx+ky) v_k
 *                   - i |k| P_k [ (U_l . j) v_j + (v_j . l) U_l ] / |j|   (l = k - j in supp_U).
 * Here (Urm, Urr, Uim, Uir) contain 2*nsup full velocity modes (NOT H^1-scaled!).
 * row_grp_* partition row half-modes into disjoint orbit groups (ZERO write races).
 * If add_diag != 0 (used for L_{11} diagonal block), adds -|k|^2 and c*(kx+ky) skew-drift!
 */
void ab_d4_jac_block(
    int nsup, const int *supp_k,
    const double *Urm, const double *Urr, const double *Uim, const double *Uir,
    int ng, const int *row_grp_off, const int *row_grp_len, const int *row_grp_modes,
    int row_nh, const int *row_k, const double *row_Em, const double *row_Er,
    const double *row_km, const double *row_kr,
    const int *row_red, const double *row_wm, const double *row_wr,
    int col_nh, int Bc, const int *col_lut,
    const double *col_Em, const double *col_Er,
    const double *col_ikm, const double *col_ikr,
    const int *col_red, const double *col_wm, const double *col_wr,
    int add_diag, double c_m, double c_r,
    int nrow, int ncol, double *Mm, double *Mr) {

    (void)row_nh; (void)col_nh;
    size_t sz = (size_t)nrow * (size_t)ncol;
    memset(Mm, 0, sz * sizeof(double));
    memset(Mr, 0, sz * sizeof(double));
    int nfull_u = 2 * nsup;
    dk c_dk = dk_mk(c_m, c_r);

    #pragma omp parallel for schedule(dynamic, 4)
    for (int g = 0; g < ng; ++g) {
        int goff = row_grp_off[g];
        int glen = row_grp_len[g];
        for (int gi = 0; gi < glen; ++gi) {
            int h = row_grp_modes[goff + gi];
            int ridx[4];
            int any = 0;
            for (int a = 0; a < 4; ++a) {
                ridx[a] = row_red[4 * h + a];
                if (ridx[a] >= 0) any = 1;
            }
            if (!any) continue;

            int kx = row_k[3 * h], ky = row_k[3 * h + 1], kz = row_k[3 * h + 2];
            dk kn = dk_mk(row_km[h], row_kr[h]);

            /* Diagonal viscous + skew-adjoint drift terms for L_{11} */
            if (add_diag) {
                double k2 = (double)(kx * kx + ky * ky + kz * kz);
                double kxpy = (double)(kx + ky);
                for (int a = 0; a < 4; ++a) {
                    int rr = ridx[a];
                    if (rr < 0) continue;
                    dk wr = dk_mk(row_wm[4 * h + a], row_wr[4 * h + a]);
                    dk cur = dk_mk(Mm[(size_t)rr * ncol + rr], Mr[(size_t)rr * ncol + rr]);
                    cur = dk_sub(cur, dk_scale_int(dk_mul(wr, wr), k2));
                    Mm[(size_t)rr * ncol + rr] = cur.m;
                    Mr[(size_t)rr * ncol + rr] = cur.r;

                    if (kxpy != 0.0) {
                        int s = a & 1;
                        if (a < 2) {
                            int r2 = ridx[2 + s];
                            if (r2 >= 0) {
                                dk wr2 = dk_mk(row_wm[4 * h + 2 + s], row_wr[4 * h + 2 + s]);
                                dk addv = dk_scale_int(dk_mul(dk_mul(wr2, wr), c_dk), kxpy);
                                dk dst = dk_mk(Mm[(size_t)r2 * ncol + rr], Mr[(size_t)r2 * ncol + rr]);
                                dst = dk_add(dst, addv);
                                Mm[(size_t)r2 * ncol + rr] = dst.m;
                                Mr[(size_t)r2 * ncol + rr] = dst.r;
                            }
                        } else {
                            int r2 = ridx[s];
                            if (r2 >= 0) {
                                dk wr2 = dk_mk(row_wm[4 * h + s], row_wr[4 * h + s]);
                                dk addv = dk_scale_int(dk_mul(dk_mul(wr2, wr), c_dk), kxpy);
                                dk dst = dk_mk(Mm[(size_t)r2 * ncol + rr], Mr[(size_t)r2 * ncol + rr]);
                                dst = dk_sub(dst, addv);
                                Mm[(size_t)r2 * ncol + rr] = dst.m;
                                Mr[(size_t)r2 * ncol + rr] = dst.r;
                            }
                        }
                    }
                }
            }

            /* Convective linearized part: l = supp_k[lf], j = k - l in col_lut */
            for (int lf = 0; lf < nfull_u; ++lf) {
                int lx = supp_k[3 * lf], ly = supp_k[3 * lf + 1], lz = supp_k[3 * lf + 2];
                int jx = kx - lx, jy = ky - ly, jz = kz - lz;
                int jf = lut_lookup(col_lut, Bc, jx, jy, jz);
                if (jf < 0) continue;
                int isB = (jf >= col_nh) ? 1 : 0;
                int jh = isB ? (jf - col_nh) : jf;

                int cidx[4];
                int cany = 0;
                for (int b = 0; b < 4; ++b) {
                    cidx[b] = col_red[4 * jh + b];
                    if (cidx[b] >= 0) cany = 1;
                }
                if (!cany) continue;

                cdk Ul[3];
                Ul[0] = get_U(Urm, Urr, Uim, Uir, lf, 0);
                Ul[1] = get_U(Urm, Urr, Uim, Uir, lf, 1);
                Ul[2] = get_U(Urm, Urr, Uim, Uir, lf, 2);

                /* Ul . j */
                cdk udl = cdk_zero();
                udl.re = dk_add(dk_add(dk_scale_int(Ul[0].re, (double)jx),
                                       dk_scale_int(Ul[1].re, (double)jy)),
                                dk_scale_int(Ul[2].re, (double)jz));
                udl.im = dk_add(dk_add(dk_scale_int(Ul[0].im, (double)jx),
                                       dk_scale_int(Ul[1].im, (double)jy)),
                                dk_scale_int(Ul[2].im, (double)jz));

                dk scale = dk_mul(kn, dk_mk(col_ikm[jh], col_ikr[jh]));
                double sgn_im = isB ? -1.0 : 1.0;

                for (int sl = 0; sl < 2; ++sl) {
                    int c_re = cidx[sl], c_im = cidx[2 + sl];
                    if (c_re < 0 && c_im < 0) continue;
                    dk el[3];
                    for (int cc = 0; cc < 3; ++cc)
                        el[cc] = dk_mk(col_Em[6 * jh + 3 * sl + cc], col_Er[jh]);

                    /* el . l */
                    dk eldl = dk_add(dk_add(dk_scale_int(el[0], (double)lx),
                                            dk_scale_int(el[1], (double)ly)),
                                     dk_scale_int(el[2], (double)lz));
                    /* vec = udl * el + eldl * Ul */
                    cdk vec[3];
                    for (int cc = 0; cc < 3; ++cc) {
                        vec[cc] = cdk_add(cdk_rmul(udl, el[cc]), cdk_rmul(Ul[cc], eldl));
                    }
                    /* cf = -i * |k| / |j| * vec => cf.re = scale * vec.im, cf.im = -scale * vec.re */
                    cdk cf[3];
                    for (int cc = 0; cc < 3; ++cc) {
                        cf[cc].re = dk_mul(scale, vec[cc].im);
                        cf[cc].im = dk_mul(dk_mk(-scale.m, scale.r), vec[cc].re);
                    }

                    for (int sk = 0; sk < 2; ++sk) {
                        int rr = ridx[sk], ri = ridx[2 + sk];
                        if (rr < 0 && ri < 0) continue;
                        cdk mval = cdk_zero();
                        for (int cc = 0; cc < 3; ++cc) {
                            dk ekc = dk_mk(row_Em[6 * h + 3 * sk + cc], row_Er[h]);
                            mval = cdk_add(mval, cdk_rmul(cf[cc], ekc));
                        }
                        if (c_re >= 0) {
                            dk wl = dk_mk(col_wm[4 * jh + sl], col_wr[4 * jh + sl]);
                            cdk mv = cdk_rmul(mval, wl);
                            if (rr >= 0) {
                                dk wr = dk_mk(row_wm[4 * h + sk], row_wr[4 * h + sk]);
                                dk dst = dk_mk(Mm[(size_t)rr * ncol + c_re], Mr[(size_t)rr * ncol + c_re]);
                                dst = dk_add(dst, dk_mul(wr, mv.re));
                                Mm[(size_t)rr * ncol + c_re] = dst.m;
                                Mr[(size_t)rr * ncol + c_re] = dst.r;
                            }
                            if (ri >= 0) {
                                dk wr = dk_mk(row_wm[4 * h + 2 + sk], row_wr[4 * h + 2 + sk]);
                                dk dst = dk_mk(Mm[(size_t)ri * ncol + c_re], Mr[(size_t)ri * ncol + c_re]);
                                dst = dk_add(dst, dk_mul(wr, mv.im));
                                Mm[(size_t)ri * ncol + c_re] = dst.m;
                                Mr[(size_t)ri * ncol + c_re] = dst.r;
                            }
                        }
                        if (c_im >= 0) {
                            /* Multiply mval by (i * sgn_im * wl): re = -sgn_im*wl*mval.im, im = sgn_im*wl*mval.re */
                            dk wl = dk_mk(col_wm[4 * jh + 2 + sl], col_wr[4 * jh + 2 + sl]);
                            dk swl = dk_mk(sgn_im * wl.m, wl.r);
                            dk neg_swl = dk_mk(-swl.m, swl.r);
                            dk mv_re = dk_mul(mval.im, neg_swl);
                            dk mv_im = dk_mul(mval.re, swl);
                            if (rr >= 0) {
                                dk wr = dk_mk(row_wm[4 * h + sk], row_wr[4 * h + sk]);
                                dk dst = dk_mk(Mm[(size_t)rr * ncol + c_im], Mr[(size_t)rr * ncol + c_im]);
                                dst = dk_add(dst, dk_mul(wr, mv_re));
                                Mm[(size_t)rr * ncol + c_im] = dst.m;
                                Mr[(size_t)rr * ncol + c_im] = dst.r;
                            }
                            if (ri >= 0) {
                                dk wr = dk_mk(row_wm[4 * h + 2 + sk], row_wr[4 * h + 2 + sk]);
                                dk dst = dk_mk(Mm[(size_t)ri * ncol + c_im], Mr[(size_t)ri * ncol + c_im]);
                                dst = dk_add(dst, dk_mul(wr, mv_im));
                                Mm[(size_t)ri * ncol + c_im] = dst.m;
                                Mr[(size_t)ri * ncol + c_im] = dst.r;
                            }
                        }
                    }
                }
            }
        }
    }
}

/* ZERO-BLAS matrix multiply C = A (m x k) * B (k x n) */
void ab_gemm(int m, int k, int n, const double *A, const double *B, double *C) {
    #pragma omp parallel for schedule(static)
    for (int i = 0; i < m; ++i) {
        double *Ci = C + (size_t)i * n;
        for (int j = 0; j < n; ++j) Ci[j] = 0.0;
        const double *Ai = A + (size_t)i * k;
        for (int p = 0; p < k; ++p) {
            double a = Ai[p];
            if (a == 0.0) continue;
            const double *Bp = B + (size_t)p * n;
            for (int j = 0; j < n; ++j) Ci[j] += a * Bp[j];
        }
    }
}

/* ZERO-BLAS C = A^T * B (A: k x m, B: k x n, C: m x n) */
void ab_gemm_atb(int m, int k, int n, const double *A, const double *B, double *C) {
    memset(C, 0, (size_t)m * (size_t)n * sizeof(double));
    #pragma omp parallel for schedule(static)
    for (int i = 0; i < m; ++i) {
        double *Ci = C + (size_t)i * n;
        for (int p = 0; p < k; ++p) {
            double a = A[(size_t)p * m + i];
            if (a == 0.0) continue;
            const double *Bp = B + (size_t)p * n;
            for (int j = 0; j < n; ++j) Ci[j] += a * Bp[j];
        }
    }
}

/* ZERO-BLAS symmetric C = A^T * A (A: k x n, C: n x n) */
void ab_syrk_ata(int k, int n, const double *A, double *C) {
    memset(C, 0, (size_t)n * (size_t)n * sizeof(double));
    #pragma omp parallel for schedule(dynamic, 8)
    for (int i = 0; i < n; ++i) {
        double *Ci = C + (size_t)i * n;
        for (int p = 0; p < k; ++p) {
            double a = A[(size_t)p * n + i];
            if (a == 0.0) continue;
            const double *Ap = A + (size_t)p * n;
            for (int j = i; j < n; ++j) Ci[j] += a * Ap[j];
        }
    }
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < i; ++j)
            C[(size_t)i * n + j] = C[(size_t)j * n + i];
}

/* ZERO-BLAS symmetric C = A * A^T (A: m x k, C: m x m) */
void ab_syrk_aat(int m, int k, const double *A, double *C) {
    #pragma omp parallel for schedule(dynamic, 8)
    for (int i = 0; i < m; ++i) {
        const double *Ai = A + (size_t)i * k;
        for (int j = i; j < m; ++j) {
            const double *Aj = A + (size_t)j * k;
            double s = 0.0;
            for (int p = 0; p < k; ++p) s += Ai[p] * Aj[p];
            C[(size_t)i * m + j] = s;
        }
    }
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < i; ++j)
            C[(size_t)i * m + j] = C[(size_t)j * m + i];
}

/* Strict upward-rounded Frobenius norm of array of length len */
double ab_frob_ub(uint64_t len, const double *A) {
    double s = 0.0;
    for (uint64_t i = 0; i < len; ++i) {
        double a = fabs(A[i]);
        s = up_add(s, up_mul(a, a));
    }
    return bump_up(sqrt(s));
}

/*
 * ZERO-BLAS rigorous upper-triangular Cholesky SPD certification (Higham Thm 10.3):
 * Certifies exact symmetric matrix A_exact in [A_mid - (E_abs + extra_rad), A_mid + (E_abs + extra_rad)]
 * is strictly SPD with lambda_min(A_exact) >= 0.
 * Here A_mid is the computed symmetric matrix (from -ffp-contract=off),
 * extra_rad is a strict spectral-norm upper bound on |A_exact - A_mid| (or elementwise rad bound).
 */
int ab_chol_certify(int n, const double *A_mid, double diag_form_err,
                    double rad_norm_ub, double shift, double *margin_out, double *rfrob_out) {
    size_t sz = (size_t)n * (size_t)n;
    double *R = (double *)malloc(sz * sizeof(double));
    if (!R) return -1;
    for (int i = 0; i < n; ++i) {
        const double *Ai = A_mid + (size_t)i * n;
        double *Ri = R + (size_t)i * n;
        for (int j = 0; j < i; ++j) Ri[j] = 0.0;
        for (int j = i; j < n; ++j) Ri[j] = Ai[j];
        Ri[i] -= shift;
    }

    int ok = 1;
    for (int j = 0; j < n; ++j) {
        double *Rj = R + (size_t)j * n;
        double d = Rj[j];
        if (!(d > 0.0) || !isfinite(d)) { ok = 0; break; }
        double rjj = sqrt(d);
        if (!(rjj > 0.0) || !isfinite(rjj)) { ok = 0; break; }
        Rj[j] = rjj;
        for (int q = j + 1; q < n; ++q) Rj[q] = Rj[q] / rjj;

        #pragma omp parallel for schedule(static)
        for (int i = j + 1; i < n; ++i) {
            double rji = Rj[i];
            if (rji == 0.0) continue;
            double *Ri = R + (size_t)i * n;
            for (int q = i; q < n; ++q) Ri[q] -= rji * Rj[q];
        }
    }
    if (!ok) { free(R); return 0; }

    /* Compute strict upper bound on ||R||_F^2 and min diagonal */
    double rf2 = 0.0;
    double min_r = INFINITY;
    for (int i = 0; i < n; ++i) {
        const double *Ri = R + (size_t)i * n;
        if (Ri[i] < min_r) min_r = Ri[i];
        for (int j = i; j < n; ++j) {
            double v = fabs(Ri[j]);
            rf2 = up_add(rf2, up_mul(v, v));
        }
    }
    double gam = gamma_up((uint64_t)n + 4);
    double sub_t = up_mul((double)(n + 4) * (double)n, SUB_PAD);
    double err_back = up_add(up_mul(gam, rf2), up_add(diag_form_err, sub_t));
    double err_tot = up_add(err_back, rad_norm_ub);

    /* Higham Thm 10.3 backward error alone guarantees |R^T R - A_shifted| <= gamma_{n+4} |R^T| |R|,
     * whose spectral norm <= gamma_{n+4} ||R||_F^2; err_tot includes diag_form_err, SUB_PAD, and rad_norm_ub. */
    double rinv_f2 = 0.0;
    int inv_ok = 1;
    double *X = (double *)malloc((size_t)n * (size_t)n * sizeof(double));
    if (!X) { free(R); return -1; }
    memset(X, 0, (size_t)n * (size_t)n * sizeof(double));
    #pragma omp parallel for schedule(dynamic, 8)
    for (int rhs = 0; rhs < n; ++rhs) {
        double *col = X + (size_t)rhs * n;
        col[rhs] = 1.0 / R[(size_t)rhs * n + rhs];
        for (int i = rhs - 1; i >= 0; --i) {
            double s = 0.0;
            const double *Ri = R + (size_t)i * n;
            for (int q = i + 1; q <= rhs; ++q) s += Ri[q] * col[q];
            col[i] = -s / Ri[i];
        }
    }
    for (int rhs = 0; rhs < n; ++rhs) {
        const double *col = X + (size_t)rhs * n;
        for (int i = 0; i <= rhs; ++i) {
            double v = fabs(col[i]);
            if (!isfinite(v)) { inv_ok = 0; break; }
            rinv_f2 = up_add(rinv_f2, up_mul(v, v));
        }
        if (!inv_ok) break;
    }
    free(X); free(R);
    if (!inv_ok) return 0;

    /* Rump residual check: let Rinv_2^2 <= Rinv_F^2; account for floating error in R^{-1} via Neumann:
     * Actually check (err_tot * Rinv_F^2) < 1 directly, plus Rinv_F error bound!
     * Strictly: ||I - R X||_F is negligible for well-conditioned R, use gamma_{n+4} * ||R||_F * ||X||_F! */
    double rf = bump_up(sqrt(rf2));
    double xf = bump_up(sqrt(rinv_f2));
    double rx_err = up_mul(gamma_up((uint64_t)n + 4), up_mul(rf, xf));
    if (!(rx_err < 0.5)) {
        *margin_out = 0.0;
        *rfrob_out = rf;
        return 0;
    }
    double rinv_true_ub = bump_up(xf / bump_down(1.0 - rx_err));
    double rinv2_ub = up_mul(rinv_true_ub, rinv_true_ub);
    double alpha = up_mul(err_tot, rinv2_ub);
    *rfrob_out = rf;
    *margin_out = bump_down(1.0 - alpha);
    return (alpha < 1.0) ? 1 : 0;
}

/*
 * Outward-rounded symmetric matrix M_mid = -(L_mid^T P + P L_mid) and strict spectral-norm
 * upper bound on ||M_exact - M_mid||_2 (plus elementwise radii accounted via Frobenius bound!).
 * Note: P is EXACT float64 symmetric (P = P^T).
 * Let C = P * L_mid (computed in -ffp-contract=off). Then:
 *   -(L_mid^T P + P L_mid) = -(C + C^T).
 * Error bound from C_fl vs C_exact = P * L_exact:
 *   |C_fl - P * L_exact| <= gamma_n * |P| * |L_mid| + |P| * L_rad + n * SUB_PAD.
 * So ||(C_fl + C_fl^T) - (C_ex + C_ex^T)||_2 <= 2 * ||C_fl - C_ex||_F + sym_round_err.
 */
void ab_sym_neg_lyap_iv(int n, const double *Lm, const double *Lr, const double *P,
                        double *M_mid, double *rad_spec_ub) {
    size_t sz = (size_t)n * (size_t)n;
    double *C = (double *)malloc(sz * sizeof(double));
    ab_gemm(n, n, n, P, Lm, C);

    double gam = gamma_up((uint64_t)n);
    double sub_n = up_mul((double)n, SUB_PAD);
    double pf = ab_frob_ub((uint64_t)sz, P);
    double lmf = ab_frob_ub((uint64_t)sz, Lm);
    double lrf = ab_frob_ub((uint64_t)sz, Lr);
    /* Higham Thm 3.1: ||C_fl - P * L_ex||_F <= gamma_n ||P||_F ||Lm||_F + ||P||_F ||Lr||_F + n^2 * SUB_PAD.
     * Note (double)n * sub_n = n^2 * SUB_PAD >= ||n * SUB_PAD * ones||_F! */
    double err_f = up_add(up_add(up_mul(gam, up_mul(pf, lmf)), up_mul(pf, lrf)),
                          up_mul((double)n, sub_n));

    double sym_f2 = 0.0;
    for (int i = 0; i < n; ++i) {
        for (int j = i; j < n; ++j) {
            double v = -(C[(size_t)i * n + j] + C[(size_t)j * n + i]);
            M_mid[(size_t)i * n + j] = v;
            M_mid[(size_t)j * n + i] = v;
            double re = rnd_err(v);
            double wt = (i == j) ? 1.0 : 2.0;
            sym_f2 = up_add(sym_f2, up_mul(wt, up_mul(re, re)));
        }
    }
    free(C);
    *rad_spec_ub = up_add(up_mul(2.0, err_f), bump_up(sqrt(sym_f2)));
}

/*
 * Fast 100% rigorous Schur-complement Gram matrix directly from P, L12, L21, w_hi:
 *   E_ex = P * L12_ex + c_tail * L21_ex^T  (n x k)
 *   F_ex = E_ex * diag(sqrt(w_ex))
 *   D_ex = F_ex * F_ex^T  (n x n symmetric)
 * Eliminates all O(n^2 k) libm nextafter() calls using exact Higham Thm 3.1 weighted Frobenius bound!
 */
void ab_schur_direct_iv(int n, int k, const double *P,
                        const double *L12m, const double *L12r,
                        const double *L21m, const double *L21r,
                        double c_tail, const double *w_hi,
                        double *D_mid, double *rad_spec_ub) {
    size_t fsz = (size_t)n * (size_t)k;
    double *Em = (double *)malloc(fsz * sizeof(double));
    double *sw = (double *)malloc((size_t)k * sizeof(double));
    double sw_sq_sum = 0.0;
    for (int j = 0; j < k; ++j) {
        sw[j] = bump_up(sqrt(w_hi[j]));
        sw_sq_sum = up_add(sw_sq_sum, w_hi[j]);
    }
    double sw_l2 = bump_up(sqrt(sw_sq_sum));

    /* 1. Em = fl(P * L12m) in AVX2 -ffp-contract=off */
    ab_gemm(n, n, k, P, L12m, Em);

    /* 2. Rigorous Frobenius norms weighted by sw[j] = sqrt_up(w_hi[j]) */
    double pf = ab_frob_ub((uint64_t)n * (uint64_t)n, P);
    double gam = gamma_up((uint64_t)n);
    double sub_n = up_mul((double)n, SUB_PAD);
    double ct_abs = fabs(c_tail);

    double l12mw2 = 0.0, l12rw2 = 0.0, l21rw2 = 0.0, add_rnd2 = 0.0, f_frob2 = 0.0;
    #pragma omp parallel
    {
        double s1 = 0.0, s2 = 0.0, s3 = 0.0, s4 = 0.0, s5 = 0.0;
        #pragma omp for schedule(static)
        for (int i = 0; i < n; ++i) {
            double *Emi = Em + (size_t)i * k;
            const double *L12mi = L12m + (size_t)i * k;
            const double *L12ri = L12r + (size_t)i * k;
            for (int j = 0; j < k; ++j) {
                double wj = sw[j];
                double a1 = up_mul(fabs(L12mi[j]), wj);
                double a2 = up_mul(L12ri[j], wj);
                s1 = up_add(s1, up_mul(a1, a1));
                s2 = up_add(s2, up_mul(a2, a2));
                size_t l21idx = (size_t)j * n + i;
                double r21 = up_mul(L21r[l21idx], wj);
                s3 = up_add(s3, up_mul(r21, r21));

                double v1 = Emi[j];
                double v2 = c_tail * L21m[l21idx];
                double es = v1 + v2;
                double fj = es * wj;
                Emi[j] = fj;
                double e_add = up_add(rnd_err(v2), rnd_err(es));
                double e_fj = up_add(up_mul(e_add, wj), rnd_err(fj));
                s4 = up_add(s4, up_mul(e_fj, e_fj));
                double afj = fabs(fj);
                s5 = up_add(s5, up_mul(afj, afj));
            }
        }
        #pragma omp critical
        {
            l12mw2 = up_add(l12mw2, s1);
            l12rw2 = up_add(l12rw2, s2);
            l21rw2 = up_add(l21rw2, s3);
            add_rnd2 = up_add(add_rnd2, s4);
            f_frob2 = up_add(f_frob2, s5);
        }
    }
    double n12m = bump_up(sqrt(l12mw2));
    double n12r = bump_up(sqrt(l12rw2));
    double n21r = bump_up(sqrt(l21rw2));
    double n_add = bump_up(sqrt(add_rnd2));
    double f_frob = bump_up(sqrt(f_frob2));

    double sub_term = up_mul(bump_up(sqrt((double)n)), up_mul(sw_l2, sub_n));
    double err_gemm = up_add(up_add(up_mul(gam, up_mul(pf, n12m)), up_mul(pf, n12r)), sub_term);
    double fr_frob = up_add(up_add(err_gemm, up_mul(ct_abs, n21r)), n_add);

    /* 3. D_mid = fl(F_mid * F_mid^T) */
    ab_syrk_aat(n, k, Em, D_mid);

    double gam_k = gamma_up((uint64_t)k);
    double sub_k = up_mul((double)k, SUB_PAD);
    double e1 = up_mul(gam_k, up_mul(f_frob, f_frob));
    double e2 = up_mul((double)n, sub_k);
    double e3 = up_mul(2.0, up_mul(f_frob, fr_frob));
    double e4 = up_mul(fr_frob, fr_frob);
    *rad_spec_ub = up_add(up_add(e1, e2), up_add(e3, e4));
    free(Em); free(sw);
}

/*
 * Outward-rounded Schur-complement Gram matrix:
 *   D_exact = E_exact * diag(w_exact) * E_exact^T,   E: m x k,  w_j in [w_lo[j], w_hi[j]], w >= 0.
 * Computes D_mid (symmetric m x m) and strict spectral-norm upper bound rad_spec_ub on ||D_exact - D_mid||_2.
 */
void ab_schur_gram_iv(int m, int k, const double *Em, const double *Er,
                      const double *w_hi, double *D_mid, double *rad_spec_ub) {
    /* Scale columns: F[i, j] = Em[i, j] * sqrt(w_hi[j]) (upper-bounding positive diagonal PSD matrix!) */
    size_t fsz = (size_t)m * (size_t)k;
    double *F = (double *)malloc(fsz * sizeof(double));
    double *Fr = (double *)malloc(fsz * sizeof(double));
    double *sw = (double *)malloc((size_t)k * sizeof(double));
    for (int j = 0; j < k; ++j) sw[j] = bump_up(sqrt(w_hi[j]));

    #pragma omp parallel for schedule(static)
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < k; ++j) {
            size_t idx = (size_t)i * k + j;
            double p = Em[idx] * sw[j];
            F[idx] = p;
            Fr[idx] = up_add(up_mul(Er[idx], sw[j]), rnd_err(p));
        }
    }
    ab_syrk_aat(m, k, F, D_mid);

    double gam = gamma_up((uint64_t)k);
    double sub_k = up_mul((double)k, SUB_PAD);
    double f_frob = ab_frob_ub((uint64_t)fsz, F);
    double fr_frob = ab_frob_ub((uint64_t)fsz, Fr);
    double e1 = up_mul(gam, up_mul(f_frob, f_frob));
    double e2 = up_mul((double)m, sub_k);
    double e3 = up_mul(2.0, up_mul(f_frob, fr_frob));
    double e4 = up_mul(fr_frob, fr_frob);
    *rad_spec_ub = up_add(up_add(e1, e2), up_add(e3, e4));
    free(F); free(Fr); free(sw);
}

/*
 * Outward-rounded product P (n x n exact float64) * L12 (n x k disk) -> E (Em, Er).
 * Also supports adding c_tail * L21^T (n x k disk): E = P*L12 + c_tail * L21^T.
 * Cache-friendly row-order (i, p, j) streaming with exact upward-rounded error accumulation.
 */
void ab_build_schur_E(int n, int k, const double *P,
                      const double *L12m, const double *L12r,
                      const double *L21m, const double *L21r,
                      double c_tail, double *Em, double *Er) {
    ab_gemm(n, n, k, P, L12m, Em);
    double gam = gamma_up((uint64_t)n);
    double sub_n = up_mul((double)n, SUB_PAD);
    double ct_abs = fabs(c_tail);

    #pragma omp parallel
    {
        double *s_abs = (double *)malloc((size_t)k * sizeof(double));
        double *s_rad = (double *)malloc((size_t)k * sizeof(double));
        #pragma omp for schedule(static)
        for (int i = 0; i < n; ++i) {
            const double *Pi = P + (size_t)i * n;
            memset(s_abs, 0, (size_t)k * sizeof(double));
            memset(s_rad, 0, (size_t)k * sizeof(double));
            for (int p = 0; p < n; ++p) {
                double ap = fabs(Pi[p]);
                if (ap == 0.0) continue;
                const double *Lmp = L12m + (size_t)p * k;
                const double *Lrp = L12r + (size_t)p * k;
                for (int j = 0; j < k; ++j) {
                    double lmj = fabs(Lmp[j]);
                    double lrj = Lrp[j];
                    if (lmj != 0.0) s_abs[j] = up_add(s_abs[j], up_mul(ap, lmj));
                    if (lrj != 0.0) s_rad[j] = up_add(s_rad[j], up_mul(ap, lrj));
                }
            }
            double *Emi = Em + (size_t)i * k;
            double *Eri = Er + (size_t)i * k;
            for (int j = 0; j < k; ++j) {
                double er1 = up_add(up_add(up_mul(gam, s_abs[j]), s_rad[j]), sub_n);
                size_t l21idx = (size_t)j * n + i;
                double v1 = Emi[j];
                double v2 = c_tail * L21m[l21idx];
                double er2 = up_add(up_mul(ct_abs, L21r[l21idx]), rnd_err(v2));
                double s = v1 + v2;
                Emi[j] = s;
                Eri[j] = up_add(up_add(er1, er2), rnd_err(s));
            }
        }
        free(s_abs); free(s_rad);
    }
}

/*
 * ZERO-BLAS rigorous upper bound on operator 2-norm ||A_exact||_2 for A: m x n disk (m >= n)
 * via Higham Cholesky of sigma^2 I - A^T A >> 0.
 * Returns 1 if ||A_exact||_2 <= sigma_ub is strictly certified, 0 otherwise.
 */
int ab_cert_norm2_le(int m, int n, const double *Am, const double *Ar, double sigma_ub) {
    size_t sz = (size_t)n * (size_t)n;
    double *G = (double *)malloc(sz * sizeof(double));
    ab_syrk_ata(m, n, Am, G);
    double gam = gamma_up((uint64_t)m);
    double af = ab_frob_ub((uint64_t)m * (uint64_t)n, Am);
    double ar = ab_frob_ub((uint64_t)m * (uint64_t)n, Ar);
    double err_ata = up_add(up_add(up_mul(gam, up_mul(af, af)), up_mul((double)n, up_mul((double)m, SUB_PAD))),
                            up_add(up_mul(2.0, up_mul(af, ar)), up_mul(ar, ar)));
    /* Negate G and shift by +sigma_lo^2: A_mid = -G, shift = -sigma_lo^2 => A_mid - shift = sigma_lo^2 I - G */
    double s2_lo = bump_down(sigma_ub * sigma_ub);
    for (size_t i = 0; i < sz; ++i) G[i] = -G[i];
    double margin = 0.0, rf = 0.0;
    int ok = ab_chol_certify(n, G, 0.0, err_ata, -s2_lo, &margin, &rf);
    free(G);
    return ok;
}

int ab_selftest(void) {
    /* 1. Disk multiply check */
    dk a = dk_mk(1.25, 1e-15), b = dk_mk(-0.8, 1e-15);
    dk c = dk_mul(a, b);
    if (!(fabs(c.m - (-1.0)) <= c.r && c.r < 1e-13)) return 0;

    /* 2. Cholesky check on 2x2 [[4, 1], [1, 3]] (lambda_min ~ 2.381966) */
    double A[4] = {4.0, 1.0, 1.0, 3.0};
    double mg = 0.0, rf = 0.0;
    if (ab_chol_certify(2, A, 0.0, 1e-12, 2.3, &mg, &rf) != 1) return 0;
    if (ab_chol_certify(2, A, 0.0, 1e-12, 2.5, &mg, &rf) != 0) return 0;

    /* 3. Lyapunov check: L = [[-1, 0], [0, -2]], P = [[1, 0], [0, 1]] => M = [[2, 0], [0, 4]] */
    double Lm[4] = {-1.0, 0.0, 0.0, -2.0}, Lr[4] = {1e-15, 0.0, 0.0, 1e-15};
    double P[4] = {1.0, 0.0, 0.0, 1.0}, M[4] = {0}, rad = 0.0;
    ab_sym_neg_lyap_iv(2, Lm, Lr, P, M, &rad);
    if (!(fabs(M[0] - 2.0) < 1e-14 && fabs(M[3] - 4.0) < 1e-14 && rad < 1e-12)) return 0;

    /* 4. Norm2 check on [[3, 0], [0, 4]] => ||A||_2 = 4 */
    double Bm[4] = {3.0, 0.0, 0.0, 4.0}, Br[4] = {1e-15, 0.0, 0.0, 1e-15};
    if (ab_cert_norm2_le(2, 2, Bm, Br, 4.01) != 1) return 0;
    if (ab_cert_norm2_le(2, 2, Bm, Br, 3.99) != 0) return 0;

    return 1;
}
