/*
 * stage_y_iv_helper.c — Outward-rounded ZERO-BLAS 128-bit/IEEE-754 interval
 * kernels for Stage Y full-T^3 orthogonal-fiber Lyapunov + collar Schur
 * certification and H_diag^(even+odd) Newton-Kantorovich CAPs.
 */
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <omp.h>
#include <immintrin.h>

static inline double bump_down(double x) {
    if (isnan(x)) return -INFINITY;
    if (x == -INFINITY || x == INFINITY) return x;
    return nextafter(x, -INFINITY);
}

static inline double bump_up(double x) {
    if (isnan(x)) return INFINITY;
    if (x == -INFINITY || x == INFINITY) return x;
    return nextafter(x, INFINITY);
}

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

static inline void iv_mul_acc(double al, double ah, double bl, double bh,
                              double *ol, double *oh) {
    if ((al == 0.0 && ah == 0.0) || (bl == 0.0 && bh == 0.0)) return;
    double pl, ph;
    iv_mul_s(al, ah, bl, bh, &pl, &ph);
    *ol = bump_down(*ol + pl);
    *oh = bump_up(*oh + ph);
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

static inline void iv_dot3_iv_s(const double *alo, const double *ahi,
                                const double *blo, const double *bhi,
                                double *ol, double *oh) {
    double sl = 0.0, sh = 0.0;
    for (int c = 0; c < 3; ++c) {
        iv_mul_acc(alo[c], ahi[c], blo[c], bhi[c], &sl, &sh);
    }
    *ol = sl;
    *oh = sh;
}

/*
 * Assemble exact outward-rounded interval fiber operators L11, L12, L21 in
 * H^1-orthonormal coordinates for a single (sigma, m) fiber.
 *
 * Basis vector j in finite or collar block is represented by two symmetric or
 * complex wavevector poles inside a lookup array:
 *   Mode basis vectors live at site index `site_k[j]` (and optional conjugate
 *   `site_k2[j]` for m=0 real parity subspaces with `sign2` in {0, +1, -1}).
 *   More directly: given `M_f` finite sites and `M_c` collar sites, and
 *   sparse wavevector-to-site map via hash or direct lookup over base modes `nz_p`:
 *
 * We pass precomputed triad interactions:
 *   tri11: (n11 x 5) int [row_site, col_site, p_idx, is_conj_src(0/1), sign_m0(+1/-1)]
 * Instead, passing direct mode descriptors and base modes makes C do exact
 * triad matching in O(N_base * (M_f + M_c)) integer hash lookups, completely
 * self-contained and exact!
 *
 * Even cleaner and 100% bug-free: pass explicit integer triad lists:
 *   - For matrix B_base (M_b active base modes p_vec[3], B_lo[3], B_hi[3]):
 *     Remember L(v)_k = |k| * P_k sum_{p+q=k} [ (B_p . q) v_q / |q| + (v_q/|q| . p) B_p ]
 *     Wait: in P_inv=+1 or P_inv=-1 for m=0, basis has c_pos at +k and s_conj * c_pos at -k!
 *     So passing the EXACT active wavevector table of ALL participating k vectors
 *     in finite (Kf_all) and collar (Kc_all) plus projection table keeps C 50 lines!
 */
void sy_assemble_fiber_iv_c(
    /* Active base modes u_bar in [B_lo, B_hi] */
    int M_base, const int *P_base, const double *B_lo, const double *B_hi,
    /* Finite modes df: each mode j has vector e_lo/e_hi at primary kv_pos[j],
       optional partner factor sym_sign (+1 for m=0 P=-1, -1 for m=0 P=+1, 0 for m>0)
       with norm factor inv_norm_lo/hi (1/|k| for m>0, 1/(sqrt(2)*|k|) for m=0),
       and row factor row_scale_lo/hi (|k| for m>0, sqrt(2)*|k| / 2? wait check!) */
    /* Even simpler & cleaner: supply exact vector components per triad directly!
       Let finite block have M_f_all Fourier sites (for m>0: just k with kx+ky=m;
       for m=0: both +k and -k), and df basis cols, where basis col j puts interval
       V_lo[site, c], V_hi[site, c] (only 1 or 2 nonzero sites per col!)
       and projects row i via W_lo[site, c], W_hi[site, c] (<phi_i, (-Delta) u> = |k|^2 <phi_i, u>!). */
    int M_f_all, const int *K_f_all,
    int df, const int *f_n_sites, const int *f_site_idx,
    const double *Vf_lo, const double *Vf_hi,   /* normalized div-free L^2/|k| col vector at each site (df * 2 * 3) */
    const double *Wf_lo, const double *Wf_hi,   /* dual H^1 projection weight |k| * e_hat at each site (df * 2 * 3) */
    const double *k2_f,                          /* diagonal -k^2 exact integer squared norm */
    /* Collar block: M_c_all Fourier sites, dc basis cols */
    int M_c_all, const int *K_c_all,
    int dc, const int *c_n_sites, const int *c_site_idx,
    const double *Vc_lo, const double *Vc_hi,
    const double *Wc_lo, const double *Wc_hi,
    /* Precomputed triad tables:
       For each (b_idx in 0..M_base-1, q_site in 0..M_f_all-1) that lands in f_all or c_all:
         f2f: (n_f2f x 3): [tgt_f_site, b_idx, src_f_site]
         f2c: (n_f2c x 3): [tgt_c_site, b_idx, src_f_site]
         c2f: (n_c2f x 3): [tgt_f_site, b_idx, src_c_site] */
    int n_f2f, const int *tri_f2f,
    int n_f2c, const int *tri_f2c,
    int n_c2f, const int *tri_c2f,
    /* Outputs */
    double *L11_lo, double *L11_hi,
    double *L12_lo, double *L12_hi,
    double *L21_lo, double *L21_hi,
    double *work_lo, double *work_hi /* size 3 * max(M_f_all, M_c_all) * 2 */
) {
    /* Zero outputs */
    for (int i = 0; i < df * df; ++i) { L11_lo[i] = 0.0; L11_hi[i] = 0.0; }
    for (int i = 0; i < df * dc; ++i) { L12_lo[i] = 0.0; L12_hi[i] = 0.0; }
    for (int i = 0; i < dc * df; ++i) { L21_lo[i] = 0.0; L21_hi[i] = 0.0; }

    double *Gf_lo = work_lo;
    double *Gf_hi = work_hi;
    double *Gc_lo = work_lo + 3 * M_f_all;
    double *Gc_hi = work_hi + 3 * M_f_all;

    /* 1. Finite columns alpha = 0..df-1 -> fill L11 and L21 */
    for (int alpha = 0; alpha < df; ++alpha) {
        for (int i = 0; i < 3 * M_f_all; ++i) { Gf_lo[i] = 0.0; Gf_hi[i] = 0.0; }
        for (int i = 0; i < 3 * M_c_all; ++i) { Gc_lo[i] = 0.0; Gc_hi[i] = 0.0; }

        int ns = f_n_sites[alpha];
        int s0 = f_site_idx[2 * alpha];
        int s1 = (ns > 1) ? f_site_idx[2 * alpha + 1] : -1;

        for (int idx = 0; idx < n_f2f; ++idx) {
            int src = tri_f2f[3 * idx + 2];
            int slot = (src == s0) ? 0 : ((src == s1) ? 1 : -1);
            if (slot < 0) continue;
            int tgt = tri_f2f[3 * idx];
            int b = tri_f2f[3 * idx + 1];
            const double *bl = B_lo + 3 * b, *bh = B_hi + 3 * b;
            double pf[3] = { (double)P_base[3*b], (double)P_base[3*b+1], (double)P_base[3*b+2] };
            double qf[3] = { (double)K_f_all[3*src], (double)K_f_all[3*src+1], (double)K_f_all[3*src+2] };
            const double *vl = Vf_lo + (2 * alpha + slot) * 3;
            const double *vh = Vf_hi + (2 * alpha + slot) * 3;

            double bpql = 0.0, bpqh = 0.0, vpl = 0.0, vph = 0.0;
            for (int c = 0; c < 3; ++c) {
                double t1l, t1h, t2l, t2h;
                iv_mul_pt_s(bl[c], bh[c], qf[c], &t1l, &t1h);
                bpql = bump_down(bpql + t1l); bpqh = bump_up(bpqh + t1h);
                iv_mul_pt_s(vl[c], vh[c], pf[c], &t2l, &t2h);
                vpl = bump_down(vpl + t2l); vph = bump_up(vph + t2h);
            }
            for (int c = 0; c < 3; ++c) {
                iv_mul_acc(bpql, bpqh, vl[c], vh[c], &Gf_lo[3*tgt + c], &Gf_hi[3*tgt + c]);
                iv_mul_acc(bl[c], bh[c], vpl, vph, &Gf_lo[3*tgt + c], &Gf_hi[3*tgt + c]);
            }
        }
        for (int idx = 0; idx < n_f2c; ++idx) {
            int src = tri_f2c[3 * idx + 2];
            int slot = (src == s0) ? 0 : ((src == s1) ? 1 : -1);
            if (slot < 0) continue;
            int tgt = tri_f2c[3 * idx];
            int b = tri_f2c[3 * idx + 1];
            const double *bl = B_lo + 3 * b, *bh = B_hi + 3 * b;
            double pf[3] = { (double)P_base[3*b], (double)P_base[3*b+1], (double)P_base[3*b+2] };
            double qf[3] = { (double)K_f_all[3*src], (double)K_f_all[3*src+1], (double)K_f_all[3*src+2] };
            const double *vl = Vf_lo + (2 * alpha + slot) * 3;
            const double *vh = Vf_hi + (2 * alpha + slot) * 3;

            double bpql = 0.0, bpqh = 0.0, vpl = 0.0, vph = 0.0;
            for (int c = 0; c < 3; ++c) {
                double t1l, t1h, t2l, t2h;
                iv_mul_pt_s(bl[c], bh[c], qf[c], &t1l, &t1h);
                bpql = bump_down(bpql + t1l); bpqh = bump_up(bpqh + t1h);
                iv_mul_pt_s(vl[c], vh[c], pf[c], &t2l, &t2h);
                vpl = bump_down(vpl + t2l); vph = bump_up(vph + t2h);
            }
            for (int c = 0; c < 3; ++c) {
                iv_mul_acc(bpql, bpqh, vl[c], vh[c], &Gc_lo[3*tgt + c], &Gc_hi[3*tgt + c]);
                iv_mul_acc(bl[c], bh[c], vpl, vph, &Gc_lo[3*tgt + c], &Gc_hi[3*tgt + c]);
            }
        }
        /* Project Gf onto rows beta of L11 */
        for (int beta = 0; beta < df; ++beta) {
            int nsb = f_n_sites[beta];
            double sl = 0.0, sh = 0.0;
            for (int slt = 0; slt < nsb; ++slt) {
                int site = f_site_idx[2 * beta + slt];
                const double *wl = Wf_lo + (2 * beta + slt) * 3;
                const double *wh = Wf_hi + (2 * beta + slt) * 3;
                double dl, dh;
                iv_dot3_iv_s(wl, wh, Gf_lo + 3*site, Gf_hi + 3*site, &dl, &dh);
                sl = bump_down(sl + dl); sh = bump_up(sh + dh);
            }
            if (beta == alpha) {
                sl = bump_down(sl - k2_f[alpha]);
                sh = bump_up(sh - k2_f[alpha]);
            }
            L11_lo[(size_t)beta * df + alpha] = sl;
            L11_hi[(size_t)beta * df + alpha] = sh;
        }
        /* Project Gc onto rows beta of L21 */
        for (int beta = 0; beta < dc; ++beta) {
            int nsb = c_n_sites[beta];
            double sl = 0.0, sh = 0.0;
            for (int slt = 0; slt < nsb; ++slt) {
                int site = c_site_idx[2 * beta + slt];
                const double *wl = Wc_lo + (2 * beta + slt) * 3;
                const double *wh = Wc_hi + (2 * beta + slt) * 3;
                double dl, dh;
                iv_dot3_iv_s(wl, wh, Gc_lo + 3*site, Gc_hi + 3*site, &dl, &dh);
                sl = bump_down(sl + dl); sh = bump_up(sh + dh);
            }
            L21_lo[(size_t)beta * df + alpha] = sl;
            L21_hi[(size_t)beta * df + alpha] = sh;
        }
    }

    /* 2. Collar columns alpha = 0..dc-1 -> fill L12 */
    for (int alpha = 0; alpha < dc; ++alpha) {
        for (int i = 0; i < 3 * M_f_all; ++i) { Gf_lo[i] = 0.0; Gf_hi[i] = 0.0; }
        int ns = c_n_sites[alpha];
        int s0 = c_site_idx[2 * alpha];
        int s1 = (ns > 1) ? c_site_idx[2 * alpha + 1] : -1;

        for (int idx = 0; idx < n_c2f; ++idx) {
            int src = tri_c2f[3 * idx + 2];
            int slot = (src == s0) ? 0 : ((src == s1) ? 1 : -1);
            if (slot < 0) continue;
            int tgt = tri_c2f[3 * idx];
            int b = tri_c2f[3 * idx + 1];
            const double *bl = B_lo + 3 * b, *bh = B_hi + 3 * b;
            double pf[3] = { (double)P_base[3*b], (double)P_base[3*b+1], (double)P_base[3*b+2] };
            double qf[3] = { (double)K_c_all[3*src], (double)K_c_all[3*src+1], (double)K_c_all[3*src+2] };
            const double *vl = Vc_lo + (2 * alpha + slot) * 3;
            const double *vh = Vc_hi + (2 * alpha + slot) * 3;

            double bpql = 0.0, bpqh = 0.0, vpl = 0.0, vph = 0.0;
            for (int c = 0; c < 3; ++c) {
                double t1l, t1h, t2l, t2h;
                iv_mul_pt_s(bl[c], bh[c], qf[c], &t1l, &t1h);
                bpql = bump_down(bpql + t1l); bpqh = bump_up(bpqh + t1h);
                iv_mul_pt_s(vl[c], vh[c], pf[c], &t2l, &t2h);
                vpl = bump_down(vpl + t2l); vph = bump_up(vph + t2h);
            }
            for (int c = 0; c < 3; ++c) {
                iv_mul_acc(bpql, bpqh, vl[c], vh[c], &Gf_lo[3*tgt + c], &Gf_hi[3*tgt + c]);
                iv_mul_acc(bl[c], bh[c], vpl, vph, &Gf_lo[3*tgt + c], &Gf_hi[3*tgt + c]);
            }
        }
        for (int beta = 0; beta < df; ++beta) {
            int nsb = f_n_sites[beta];
            double sl = 0.0, sh = 0.0;
            for (int slt = 0; slt < nsb; ++slt) {
                int site = f_site_idx[2 * beta + slt];
                const double *wl = Wf_lo + (2 * beta + slt) * 3;
                const double *wh = Wf_hi + (2 * beta + slt) * 3;
                double dl, dh;
                iv_dot3_iv_s(wl, wh, Gf_lo + 3*site, Gf_hi + 3*site, &dl, &dh);
                sl = bump_down(sl + dl); sh = bump_up(sh + dh);
            }
            L12_lo[(size_t)beta * dc + alpha] = sl;
            L12_hi[(size_t)beta * dc + alpha] = sh;
        }
    }
    (void)M_base;
}

/*
 * Interval weighted Gram Delta_S = weight_inv * E @ diag(Dc_inv) @ E^T
 * where E is (d x dc) interval matrix [Elo, Ehi], diag(Dc_inv) is [Dlo, Dhi] >= 0,
 * and weight_inv is [w_inv_lo, w_inv_hi] > 0 (i.e. 1 / (4 * gamma_t)).
 */
void sy_schur_gram_iv_c(int d, int dc,
                        const double *Elo, const double *Ehi,
                        const double *Dlo, const double *Dhi,
                        double winv_lo, double winv_hi,
                        double *Slo, double *Shi) {
    for (int i = 0; i < d; ++i) {
        for (int j = i; j < d; ++j) {
            double sl = 0.0, sh = 0.0;
            for (int k = 0; k < dc; ++k) {
                double eik_l = Elo[(size_t)i * dc + k], eik_h = Ehi[(size_t)i * dc + k];
                double ejk_l = Elo[(size_t)j * dc + k], ejk_h = Ehi[(size_t)j * dc + k];
                if ((eik_l == 0.0 && eik_h == 0.0) || (ejk_l == 0.0 && ejk_h == 0.0)) continue;
                double pl, ph, ql, qh;
                iv_mul_s(eik_l, eik_h, ejk_l, ejk_h, &pl, &ph);
                iv_mul_s(pl, ph, Dlo[k], Dhi[k], &ql, &qh);
                sl = bump_down(sl + ql);
                sh = bump_up(sh + qh);
            }
            double rl, rh;
            iv_mul_s(sl, sh, winv_lo, winv_hi, &rl, &rh);
            Slo[(size_t)i * d + j] = rl;
            Shi[(size_t)i * d + j] = rh;
            Slo[(size_t)j * d + i] = rl;
            Shi[(size_t)j * d + i] = rh;
        }
    }
}

static inline double sy_hsum256(__m256d v) {
    __m128d lo = _mm256_castpd256_pd128(v);
    __m128d hi = _mm256_extractf128_pd(v, 1);
    __m128d s = _mm_add_pd(lo, hi);
    __m128d shuf = _mm_unpackhi_pd(s, s);
    return _mm_cvtsd_f64(_mm_add_sd(s, shuf));
}

static inline void sy_iv_dot_avx2(int kp,
                                  const double *am, const double *ar,
                                  const double *bm, const double *br,
                                  double *sm_out, double *ab_out, double *er_out) {
    const __m256d abs_mask = _mm256_set1_pd(-0.0);
    __m256d sm0 = _mm256_setzero_pd(), sm1 = _mm256_setzero_pd();
    __m256d ab0 = _mm256_setzero_pd(), ab1 = _mm256_setzero_pd();
    __m256d er0 = _mm256_setzero_pd(), er1 = _mm256_setzero_pd();
    for (int p = 0; p < kp; p += 8) {
        __m256d x0 = _mm256_loadu_pd(am + p), x1 = _mm256_loadu_pd(am + p + 4);
        __m256d rx0 = _mm256_loadu_pd(ar + p), rx1 = _mm256_loadu_pd(ar + p + 4);
        __m256d y0 = _mm256_loadu_pd(bm + p), y1 = _mm256_loadu_pd(bm + p + 4);
        __m256d ry0 = _mm256_loadu_pd(br + p), ry1 = _mm256_loadu_pd(br + p + 4);
        __m256d ax0 = _mm256_andnot_pd(abs_mask, x0), ax1 = _mm256_andnot_pd(abs_mask, x1);
        __m256d ay0 = _mm256_andnot_pd(abs_mask, y0), ay1 = _mm256_andnot_pd(abs_mask, y1);
        sm0 = _mm256_fmadd_pd(x0, y0, sm0);
        sm1 = _mm256_fmadd_pd(x1, y1, sm1);
        ab0 = _mm256_fmadd_pd(ax0, ay0, ab0);
        ab1 = _mm256_fmadd_pd(ax1, ay1, ab1);
        er0 = _mm256_fmadd_pd(ax0, ry0, _mm256_fmadd_pd(rx0, _mm256_add_pd(ay0, ry0), er0));
        er1 = _mm256_fmadd_pd(ax1, ry1, _mm256_fmadd_pd(rx1, _mm256_add_pd(ay1, ry1), er1));
    }
    *sm_out = sy_hsum256(_mm256_add_pd(sm0, sm1));
    *ab_out = sy_hsum256(_mm256_add_pd(ab0, ab1));
    *er_out = sy_hsum256(_mm256_add_pd(er0, er1));
}

static inline void sy_iv_dot4_avx2(int kp,
                                   const double *am0, const double *am1, const double *am2, const double *am3,
                                   const double *ar0, const double *ar1, const double *ar2, const double *ar3,
                                   const double *bm, const double *br,
                                   double sm_o[4], double ab_o[4], double er_o[4]) {
    const __m256d abs_mask = _mm256_set1_pd(-0.0);
    __m256d sm0 = _mm256_setzero_pd(), sm1 = _mm256_setzero_pd(), sm2 = _mm256_setzero_pd(), sm3 = _mm256_setzero_pd();
    __m256d ab0 = _mm256_setzero_pd(), ab1 = _mm256_setzero_pd(), ab2 = _mm256_setzero_pd(), ab3 = _mm256_setzero_pd();
    __m256d er0 = _mm256_setzero_pd(), er1 = _mm256_setzero_pd(), er2 = _mm256_setzero_pd(), er3 = _mm256_setzero_pd();
    for (int p = 0; p < kp; p += 4) {
        __m256d y = _mm256_loadu_pd(bm + p);
        __m256d ry = _mm256_loadu_pd(br + p);
        __m256d ay = _mm256_andnot_pd(abs_mask, y);
        __m256d ayr = _mm256_add_pd(ay, ry);

        __m256d x0 = _mm256_loadu_pd(am0 + p), rx0 = _mm256_loadu_pd(ar0 + p), ax0 = _mm256_andnot_pd(abs_mask, x0);
        sm0 = _mm256_fmadd_pd(x0, y, sm0); ab0 = _mm256_fmadd_pd(ax0, ay, ab0);
        er0 = _mm256_fmadd_pd(ax0, ry, _mm256_fmadd_pd(rx0, ayr, er0));

        __m256d x1 = _mm256_loadu_pd(am1 + p), rx1 = _mm256_loadu_pd(ar1 + p), ax1 = _mm256_andnot_pd(abs_mask, x1);
        sm1 = _mm256_fmadd_pd(x1, y, sm1); ab1 = _mm256_fmadd_pd(ax1, ay, ab1);
        er1 = _mm256_fmadd_pd(ax1, ry, _mm256_fmadd_pd(rx1, ayr, er1));

        __m256d x2 = _mm256_loadu_pd(am2 + p), rx2 = _mm256_loadu_pd(ar2 + p), ax2 = _mm256_andnot_pd(abs_mask, x2);
        sm2 = _mm256_fmadd_pd(x2, y, sm2); ab2 = _mm256_fmadd_pd(ax2, ay, ab2);
        er2 = _mm256_fmadd_pd(ax2, ry, _mm256_fmadd_pd(rx2, ayr, er2));

        __m256d x3 = _mm256_loadu_pd(am3 + p), rx3 = _mm256_loadu_pd(ar3 + p), ax3 = _mm256_andnot_pd(abs_mask, x3);
        sm3 = _mm256_fmadd_pd(x3, y, sm3); ab3 = _mm256_fmadd_pd(ax3, ay, ab3);
        er3 = _mm256_fmadd_pd(ax3, ry, _mm256_fmadd_pd(rx3, ayr, er3));
    }
    sm_o[0] = sy_hsum256(sm0); ab_o[0] = sy_hsum256(ab0); er_o[0] = sy_hsum256(er0);
    sm_o[1] = sy_hsum256(sm1); ab_o[1] = sy_hsum256(ab1); er_o[1] = sy_hsum256(er1);
    sm_o[2] = sy_hsum256(sm2); ab_o[2] = sy_hsum256(ab2); er_o[2] = sy_hsum256(er2);
    sm_o[3] = sy_hsum256(sm3); ab_o[3] = sy_hsum256(ab3); er_o[3] = sy_hsum256(er3);
}

/*
 * Fast ZERO-BLAS interval general dense matrix multiply C = A @ B
 * using Rump's midpoint-radius enclosure + Higham's rigorous IEEE-754 dot bound
 * + 4x1 AVX2/FMA register blocking + L2 column blocking + OpenMP.
 */
void sy_iv_matmul_c(int m, int k, int n,
                    const double *Alo, const double *Ahi,
                    const double *Blo, const double *Bhi,
                    double *Clo, double *Chi) {
    const double u2 = 2.220446049250313e-16;
    const double g1 = (double)(k + 24) * u2;
    const double g_err = 1.0 + (double)(k + 32) * u2;
    const double sub_pad = (double)(k + 4) * 1e-300;
    int kp = (k + 7) & ~7;
    if (kp < 8) kp = 8;
    size_t szA = (size_t)m * kp;
    size_t szB = (size_t)n * kp;
    double *Am = (double *)calloc(szA * 2 + szB * 2, sizeof(double));
    double *Ar = Am + szA;
    double *Bm = Ar + szA; /* stored transposed: (n x kp) */
    double *Br = Bm + szB;
    for (int i = 0; i < m; ++i) {
        double *am_row = Am + (size_t)i * kp;
        double *ar_row = Ar + (size_t)i * kp;
        const double *alo_row = Alo + (size_t)i * k;
        const double *ahi_row = Ahi + (size_t)i * k;
        for (int p = 0; p < k; ++p) {
            double al = alo_row[p], ah = ahi_row[p];
            double ma = 0.5 * (al + ah);
            am_row[p] = ma;
            ar_row[p] = bump_up(fmax(ma - al, ah - ma));
        }
    }
    for (int p = 0; p < k; ++p) {
        for (int j = 0; j < n; ++j) {
            double bl = Blo[(size_t)p * n + j], bh = Bhi[(size_t)p * n + j];
            double mb = 0.5 * (bl + bh);
            Bm[(size_t)j * kp + p] = mb;
            Br[(size_t)j * kp + p] = bump_up(fmax(mb - bl, bh - mb));
        }
    }
    int m4 = (m / 4) * 4;
    #pragma omp parallel for num_threads(2) schedule(dynamic, 1) if((long)m * k * n > 200000L)
    for (int jb = 0; jb < n; jb += 32) {
        int je = (jb + 32 < n) ? jb + 32 : n;
        for (int i = 0; i < m4; i += 4) {
            const double *am0 = Am + (size_t)(i + 0) * kp, *ar0 = Ar + (size_t)(i + 0) * kp;
            const double *am1 = Am + (size_t)(i + 1) * kp, *ar1 = Ar + (size_t)(i + 1) * kp;
            const double *am2 = Am + (size_t)(i + 2) * kp, *ar2 = Ar + (size_t)(i + 2) * kp;
            const double *am3 = Am + (size_t)(i + 3) * kp, *ar3 = Ar + (size_t)(i + 3) * kp;
            for (int j = jb; j < je; ++j) {
                double sm[4], ab[4], er[4];
                sy_iv_dot4_avx2(kp, am0, am1, am2, am3, ar0, ar1, ar2, ar3,
                                Bm + (size_t)j * kp, Br + (size_t)j * kp, sm, ab, er);
                for (int r = 0; r < 4; ++r) {
                    double tot = bump_up(bump_up(g1 * ab[r]) + bump_up(g_err * er[r]) + sub_pad);
                    Clo[(size_t)(i + r) * n + j] = bump_down(sm[r] - tot);
                    Chi[(size_t)(i + r) * n + j] = bump_up(sm[r] + tot);
                }
            }
        }
        for (int i = m4; i < m; ++i) {
            const double *am = Am + (size_t)i * kp, *ar = Ar + (size_t)i * kp;
            for (int j = jb; j < je; ++j) {
                double sm, ab, er;
                sy_iv_dot_avx2(kp, am, ar, Bm + (size_t)j * kp, Br + (size_t)j * kp, &sm, &ab, &er);
                double tot = bump_up(bump_up(g1 * ab) + bump_up(g_err * er) + sub_pad);
                Clo[(size_t)i * n + j] = bump_down(sm - tot);
                Chi[(size_t)i * n + j] = bump_up(sm + tot);
            }
        }
    }
    free(Am);
}

/* Fast ZERO-BLAS interval Gram G = A^T @ B where A, B are (m x n), output G is (n x n). */
void sy_iv_cross_atb_c(int m, int n,
                       const double *Alo, const double *Ahi,
                       const double *Blo, const double *Bhi,
                       double *Glo, double *Ghi) {
    const double u2 = 2.220446049250313e-16;
    const double g1 = (double)(m + 24) * u2;
    const double g_err = 1.0 + (double)(m + 32) * u2;
    const double sub_pad = (double)(m + 4) * 1e-300;
    int mp = (m + 7) & ~7;
    if (mp < 8) mp = 8;
    size_t sz = (size_t)n * mp;
    double *ATm = (double *)calloc(sz * 4, sizeof(double));
    double *ATr = ATm + sz;
    double *BTm = ATr + sz;
    double *BTr = BTm + sz;
    for (int p = 0; p < m; ++p) {
        for (int j = 0; j < n; ++j) {
            double al = Alo[(size_t)p * n + j], ah = Ahi[(size_t)p * n + j];
            double ma = 0.5 * (al + ah);
            ATm[(size_t)j * mp + p] = ma;
            ATr[(size_t)j * mp + p] = bump_up(fmax(ma - al, ah - ma));
            double bl = Blo[(size_t)p * n + j], bh = Bhi[(size_t)p * n + j];
            double mb = 0.5 * (bl + bh);
            BTm[(size_t)j * mp + p] = mb;
            BTr[(size_t)j * mp + p] = bump_up(fmax(mb - bl, bh - mb));
        }
    }
    int sym = (Alo == Blo && Ahi == Bhi);
    int n4 = (n / 4) * 4;
    #pragma omp parallel for num_threads(2) schedule(dynamic, 1) if((long)m * n * n > 200000L)
    for (int i = 0; i < n4; i += 4) {
        const double *am0 = ATm + (size_t)(i + 0) * mp, *ar0 = ATr + (size_t)(i + 0) * mp;
        const double *am1 = ATm + (size_t)(i + 1) * mp, *ar1 = ATr + (size_t)(i + 1) * mp;
        const double *am2 = ATm + (size_t)(i + 2) * mp, *ar2 = ATr + (size_t)(i + 2) * mp;
        const double *am3 = ATm + (size_t)(i + 3) * mp, *ar3 = ATr + (size_t)(i + 3) * mp;
        int j_start = sym ? i : 0;
        for (int j = j_start; j < n; ++j) {
            double sm[4], ab[4], er[4];
            sy_iv_dot4_avx2(mp, am0, am1, am2, am3, ar0, ar1, ar2, ar3,
                            BTm + (size_t)j * mp, BTr + (size_t)j * mp, sm, ab, er);
            for (int r = 0; r < 4; ++r) {
                int ii = i + r;
                if (sym && j < ii) continue;
                double tot = bump_up(bump_up(g1 * ab[r]) + bump_up(g_err * er[r]) + sub_pad);
                double vl = bump_down(sm[r] - tot), vh = bump_up(sm[r] + tot);
                Glo[(size_t)ii * n + j] = vl;
                Ghi[(size_t)ii * n + j] = vh;
                if (sym && j != ii) {
                    Glo[(size_t)j * n + ii] = vl;
                    Ghi[(size_t)j * n + ii] = vh;
                }
            }
        }
    }
    for (int i = n4; i < n; ++i) {
        const double *am = ATm + (size_t)i * mp, *ar = ATr + (size_t)i * mp;
        int j_start = sym ? i : 0;
        for (int j = j_start; j < n; ++j) {
            double sm, ab, er;
            sy_iv_dot_avx2(mp, am, ar, BTm + (size_t)j * mp, BTr + (size_t)j * mp, &sm, &ab, &er);
            double tot = bump_up(bump_up(g1 * ab) + bump_up(g_err * er) + sub_pad);
            double vl = bump_down(sm - tot), vh = bump_up(sm + tot);
            Glo[(size_t)i * n + j] = vl;
            Ghi[(size_t)i * n + j] = vh;
            if (sym && j != i) {
                Glo[(size_t)j * n + i] = vl;
                Ghi[(size_t)j * n + i] = vh;
            }
        }
    }
    free(ATm);
}

/*
 * Fast ZERO-BLAS interval full H_diag^(even+odd) in P_inv=+1 evaluator & Jacobian
 * for u_quat(10) and odd-kz real saddle eigenpair CAPs!
 * Given M_pos positive wavevectors k > 0, active mode table of length dq,
 * real vector [x_lo, x_hi] (or arbitrary [xv] length dq):
 * Evaluates exact F(x) = D x - P(conv(B, B)) - f, and Jacobian DF(x).
 */
void sy_eval_pinv1_FJ_iv_c(
    int M_pos, int dq,
    const int *tri_t, const int *tri_p, const int *tri_q, const int *tri_n,
    const int *pidx, const double *psgn, const double *qva, /* qva is (T x 3) */
    const double *Bmat_lo, const double *Bmat_hi, /* (M_pos x 3 x dq) or compressed (dq -> k_pos_idx, ev[3]) */
    const int *mode_kidx, const double *ev_lo, const double *ev_hi, /* (dq x 3) */
    const double *k2_vec, const double *rhs_lo, const double *rhs_hi,
    const double *x_lo, const double *x_hi,
    double *F_lo, double *F_hi,
    double *J_lo, double *J_hi,
    double *Bp_lo, double *Bp_hi, /* size 3*M_pos */
    double *Gp_lo, double *Gp_hi  /* size 3*M_pos */
) {
    /* 1. Map x -> Bp at each k_pos */
    for (int i = 0; i < 3 * M_pos; ++i) { Bp_lo[i] = 0.0; Bp_hi[i] = 0.0; Gp_lo[i] = 0.0; Gp_hi[i] = 0.0; }
    for (int col = 0; col < dq; ++col) {
        int k = mode_kidx[col];
        double xl = x_lo[col], xh = x_hi[col];
        if (xl == 0.0 && xh == 0.0) continue;
        for (int c = 0; c < 3; ++c) {
            iv_mul_acc(ev_lo[3*col + c], ev_hi[3*col + c], xl, xh, &Bp_lo[3*k + c], &Bp_hi[3*k + c]);
        }
    }
    int T = *tri_n;
    /* 2. Accumulate nonlinear triad Gp = sum (B_p . q) B_q */
    for (int t = 0; t < T; ++t) {
        int ip = tri_p[t], iq = tri_q[t], it = tri_t[t];
        int kp = pidx[ip], kq = pidx[iq];
        double sp = psgn[ip], sq = psgn[iq];
        double dotl = 0.0, doth = 0.0;
        for (int c = 0; c < 3; ++c) {
            double bpl, bph;
            iv_mul_pt_s(Bp_lo[3*kp + c], Bp_hi[3*kp + c], sp * qva[3*t + c], &bpl, &bph);
            dotl = bump_down(dotl + bpl); doth = bump_up(doth + bph);
        }
        if (dotl == 0.0 && doth == 0.0) continue;
        for (int c = 0; c < 3; ++c) {
            double bql, bqh;
            iv_mul_pt_s(Bp_lo[3*kq + c], Bp_hi[3*kq + c], sq, &bql, &bqh);
            iv_mul_acc(dotl, doth, bql, bqh, &Gp_lo[3*it + c], &Gp_hi[3*it + c]);
        }
    }
    /* 3. F[row] = k2[row] * x[row] - <ev_row, Gp[k_row]> - rhs[row] */
    for (int row = 0; row < dq; ++row) {
        int kr = mode_kidx[row];
        double pl, ph, k2l, k2h, s1l, s1h;
        iv_dot3_iv_s(ev_lo + 3*row, ev_hi + 3*row, Gp_lo + 3*kr, Gp_hi + 3*kr, &pl, &ph);
        iv_mul_pt_s(x_lo[row], x_hi[row], k2_vec[row], &k2l, &k2h);
        iv_sub_s(k2l, k2h, pl, ph, &s1l, &s1h);
        iv_sub_s(s1l, s1h, rhs_lo[row], rhs_hi[row], &F_lo[row], &F_hi[row]);
    }
    /* 4. Jacobian J_lo/J_hi if non-NULL */
    if (J_lo != NULL && J_hi != NULL) {
        for (int i = 0; i < dq * dq; ++i) { J_lo[i] = 0.0; J_hi[i] = 0.0; }
        for (int i = 0; i < dq; ++i) {
            J_lo[(size_t)i * dq + i] = k2_vec[i];
            J_hi[(size_t)i * dq + i] = k2_vec[i];
        }
        for (int col = 0; col < dq; ++col) {
            for (int i = 0; i < 3 * M_pos; ++i) { Gp_lo[i] = 0.0; Gp_hi[i] = 0.0; }
            int kj = mode_kidx[col];
            const double *el = ev_lo + 3*col, *eh = ev_hi + 3*col;
            for (int t = 0; t < T; ++t) {
                int ip = tri_p[t], iq = tri_q[t], it = tri_t[t];
                int kp = pidx[ip], kq = pidx[iq];
                if (kp == kj) {
                    double sp = psgn[ip], sq = psgn[iq];
                    double dpl = 0.0, dph = 0.0;
                    for (int c = 0; c < 3; ++c) {
                        double tl, th;
                        iv_mul_pt_s(el[c], eh[c], sp * qva[3*t + c], &tl, &th);
                        dpl = bump_down(dpl + tl); dph = bump_up(dph + th);
                    }
                    for (int c = 0; c < 3; ++c) {
                        double bql, bqh;
                        iv_mul_pt_s(Bp_lo[3*kq + c], Bp_hi[3*kq + c], sq, &bql, &bqh);
                        iv_mul_acc(dpl, dph, bql, bqh, &Gp_lo[3*it + c], &Gp_hi[3*it + c]);
                    }
                }
                if (kq == kj) {
                    double sp = psgn[ip], sq = psgn[iq];
                    double dotl = 0.0, doth = 0.0;
                    for (int c = 0; c < 3; ++c) {
                        double tl, th;
                        iv_mul_pt_s(Bp_lo[3*kp + c], Bp_hi[3*kp + c], sp * qva[3*t + c], &tl, &th);
                        dotl = bump_down(dotl + tl); doth = bump_up(doth + th);
                    }
                    for (int c = 0; c < 3; ++c) {
                        double eql, eqh;
                        iv_mul_pt_s(el[c], eh[c], sq, &eql, &eqh);
                        iv_mul_acc(dotl, doth, eql, eqh, &Gp_lo[3*it + c], &Gp_hi[3*it + c]);
                    }
                }
            }
            for (int row = 0; row < dq; ++row) {
                int kr = mode_kidx[row];
                double pl, ph;
                iv_dot3_iv_s(ev_lo + 3*row, ev_hi + 3*row, Gp_lo + 3*kr, Gp_hi + 3*kr, &pl, &ph);
                iv_sub_s(J_lo[(size_t)row * dq + col], J_hi[(size_t)row * dq + col],
                         pl, ph, &J_lo[(size_t)row * dq + col], &J_hi[(size_t)row * dq + col]);
            }
        }
    }
    (void)Bmat_lo; (void)Bmat_hi;
}

static inline void leray_invlap_site_iv(
    const int *kv, double k2, const double *gl, const double *gh,
    double *hl, double *hh, double *pl_out, double *ph_out
) {
    double dgl = 0.0, dgh = 0.0;
    for (int c = 0; c < 3; ++c) {
        if (kv[c] != 0) {
            double t1l, t1h;
            iv_mul_pt_s(gl[c], gh[c], (double)kv[c], &t1l, &t1h);
            dgl = bump_down(dgl + t1l);
            dgh = bump_up(dgh + t1h);
        }
    }
    double dl_k2 = bump_down(dgl / k2);
    double dh_k2 = bump_up(dgh / k2);
    for (int c = 0; c < 3; ++c) {
        double kc = (double)kv[c];
        double kcl, kch, pl, ph;
        iv_mul_pt_s(dl_k2, dh_k2, kc, &kcl, &kch);
        iv_sub_s(gl[c], gh[c], kcl, kch, &pl, &ph);
        pl_out[c] = pl;
        ph_out[c] = ph;
        hl[c] = bump_down(pl / k2);
        hh[c] = bump_up(ph / k2);
    }
}

/*
 * Fast ZERO-BLAS outward-rounded C interval evaluator for HDiagExactCAP:
 * Computes H(Ba, Bb) on finite P_f_base + tail L2/H1 norms, and (if eval_jac != 0)
 * builds exact interval A11 (d x d), L21 ((3*n_tail) x d), L12T ((3*n_tail) x d).
 * work size >= 15 * N_box + 6 * M_k doubles.
 */
void sy_hdiag_eval_bilinear_iv_c(
    int M_k, int d, int N_box, int zero_idx, int n_tail,
    const int *P_int,
    const int *K_box_int,
    const double *K2_box_pos,
    const int *tri_t,
    const int *P_f_base,
    const int *is_fin_box,   /* (N_box) -> 0..M_k-1 if in P_f_base, else -1 */
    const int *is_tail_box,  /* (N_box) -> 0..n_tail-1 if in tail_set, else -1 */
    const int *orb_off,
    const int *orb_m,
    const double *orb_cl,
    const double *orb_ch,
    const double *Ba_lo, const double *Ba_hi,
    const double *Bb_lo, const double *Bb_hi,
    const double *P_lo, const double *P_hi,
    int eval_jac,
    double *H_fin_lo, double *H_fin_hi,
    double *res_tail_L2_sq_hi,
    double *res_tail_H1_sq_hi,
    double *A11_lo, double *A11_hi,
    double *L21_lo, double *L21_hi,
    double *L12T_lo, double *L12T_hi,
    double *work
) {
    (void)P_f_base;
    double *G_lo  = work;                  /* 3 * N_box */
    double *G_hi  = G_lo + 3 * N_box;      /* 3 * N_box */
    double *Gs_lo = G_hi + 3 * N_box;      /* 3 * N_box */
    double *Gs_hi = Gs_lo + 3 * N_box;     /* 3 * N_box */
    double *Hcol_lo = Gs_hi + 3 * N_box;   /* 3 * M_k */
    double *Hcol_hi = Hcol_lo + 3 * M_k;   /* 3 * M_k */

    for (int i = 0; i < 3 * N_box; ++i) { G_lo[i] = 0.0; G_hi[i] = 0.0; }
    for (int i = 0; i < 3 * M_k; ++i) { H_fin_lo[i] = 0.0; H_fin_hi[i] = 0.0; }

    /* 1. Nonlinear bilinear term Q(Ba, Bb) on box */
    for (int m1 = 0; m1 < M_k; ++m1) {
        const double *bl = Ba_lo + 3 * m1, *bh = Ba_hi + 3 * m1;
        if (bl[0] == 0.0 && bh[0] == 0.0 && bl[1] == 0.0 && bh[1] == 0.0 && bl[2] == 0.0 && bh[2] == 0.0)
            continue;
        for (int m2 = 0; m2 < M_k; ++m2) {
            const double *cl = Bb_lo + 3 * m2, *ch = Bb_hi + 3 * m2;
            if (cl[0] == 0.0 && ch[0] == 0.0 && cl[1] == 0.0 && ch[1] == 0.0 && cl[2] == 0.0 && ch[2] == 0.0)
                continue;
            int f = tri_t[(size_t)m1 * M_k + m2];
            if (f == zero_idx) continue;
            const int *qv = P_int + 3 * m2;
            double dl = 0.0, dh = 0.0;
            for (int c = 0; c < 3; ++c) {
                if (qv[c] != 0) {
                    double t1l, t1h;
                    iv_mul_pt_s(bl[c], bh[c], (double)qv[c], &t1l, &t1h);
                    dl = bump_down(dl + t1l);
                    dh = bump_up(dh + t1h);
                }
            }
            if (dl == 0.0 && dh == 0.0) continue;
            for (int c = 0; c < 3; ++c) {
                double pl, ph;
                iv_mul_s(dl, dh, cl[c], ch[c], &pl, &ph);
                G_lo[3 * f + c] = bump_down(G_lo[3 * f + c] - ph);
                G_hi[3 * f + c] = bump_up(G_hi[3 * f + c] - pl);
            }
        }
    }

    double rl2_sq = 0.0, rh1_sq = 0.0;
    for (int f = 0; f < N_box; ++f) {
        if (f == zero_idx) continue;
        const double *gl = G_lo + 3 * f, *gh = G_hi + 3 * f;
        if (gl[0] == 0.0 && gh[0] == 0.0 && gl[1] == 0.0 && gh[1] == 0.0 && gl[2] == 0.0 && gh[2] == 0.0)
            continue;
        int fm = is_fin_box[f];
        int tm = is_tail_box[f];
        if (fm < 0 && tm < 0) continue;
        double hl[3], hh[3], pl[3], ph[3];
        double k2 = K2_box_pos[f];
        leray_invlap_site_iv(K_box_int + 3 * f, k2, gl, gh, hl, hh, pl, ph);
        if (fm >= 0) {
            for (int c = 0; c < 3; ++c) {
                H_fin_lo[3 * fm + c] = hl[c];
                H_fin_hi[3 * fm + c] = hh[c];
            }
        }
        if (tm >= 0) {
            for (int c = 0; c < 3; ++c) {
                double pmax = fabs(pl[c]) > fabs(ph[c]) ? fabs(pl[c]) : fabs(ph[c]);
                double hmax = fabs(hl[c]) > fabs(hh[c]) ? fabs(hl[c]) : fabs(hh[c]);
                double p2 = bump_up(pmax * pmax);
                double h2 = bump_up(k2 * bump_up(hmax * hmax));
                rl2_sq = bump_up(rl2_sq + p2);
                rh1_sq = bump_up(rh1_sq + h2);
            }
        }
    }
    *res_tail_L2_sq_hi = rl2_sq;
    *res_tail_H1_sq_hi = rh1_sq;

    if (!eval_jac) return;

    /* 2. Initialize outputs */
    for (int i = 0; i < d * d; ++i) { A11_lo[i] = 0.0; A11_hi[i] = 0.0; }
    for (int i = 0; i < d; ++i) { A11_lo[(size_t)i * d + i] = 1.0; A11_hi[(size_t)i * d + i] = 1.0; }
    for (size_t i = 0; i < (size_t)(3 * n_tail) * d; ++i) {
        L21_lo[i] = 0.0; L21_hi[i] = 0.0;
        L12T_lo[i] = 0.0; L12T_hi[i] = 0.0;
    }

    for (int alpha = 0; alpha < d; ++alpha) {
        for (int i = 0; i < 3 * N_box; ++i) {
            G_lo[i] = 0.0; G_hi[i] = 0.0;
            Gs_lo[i] = 0.0; Gs_hi[i] = 0.0;
        }
        for (int i = 0; i < 3 * M_k; ++i) {
            Hcol_lo[i] = 0.0; Hcol_hi[i] = 0.0;
        }
        for (int eidx = orb_off[alpha]; eidx < orb_off[alpha + 1]; ++eidx) {
            int m2 = orb_m[eidx];
            const double *cl = orb_cl + 3 * eidx, *ch = orb_ch + 3 * eidx;
            const int *qv = P_int + 3 * m2;
            for (int m1 = 0; m1 < M_k; ++m1) {
                const double *bl = Ba_lo + 3 * m1, *bh = Ba_hi + 3 * m1;
                if (bl[0] == 0.0 && bh[0] == 0.0 && bl[1] == 0.0 && bh[1] == 0.0 && bl[2] == 0.0 && bh[2] == 0.0)
                    continue;
                int f = tri_t[(size_t)m1 * M_k + m2];
                if (f == zero_idx) continue;
                const int *pv = P_int + 3 * m1;
                double bpql = 0.0, bpqh = 0.0, cqpl = 0.0, cqph = 0.0, bpcl = 0.0, bpch = 0.0;
                for (int c = 0; c < 3; ++c) {
                    if (qv[c] != 0) {
                        double t1l, t1h;
                        iv_mul_pt_s(bl[c], bh[c], (double)qv[c], &t1l, &t1h);
                        bpql = bump_down(bpql + t1l); bpqh = bump_up(bpqh + t1h);
                    }
                    if (pv[c] != 0) {
                        double t2l, t2h;
                        iv_mul_pt_s(cl[c], ch[c], (double)pv[c], &t2l, &t2h);
                        cqpl = bump_down(cqpl + t2l); cqph = bump_up(cqph + t2h);
                    }
                    iv_mul_acc(bl[c], bh[c], cl[c], ch[c], &bpcl, &bpch);
                }
                for (int c = 0; c < 3; ++c) {
                    double t1l, t1h, t2l, t2h, t3l, t3h;
                    iv_mul_s(bpql, bpqh, cl[c], ch[c], &t1l, &t1h);
                    iv_mul_s(cqpl, cqph, bl[c], bh[c], &t2l, &t2h);
                    double s1l = bump_down(t1l + t2l), s1h = bump_up(t1h + t2h);
                    G_lo[3 * f + c] = bump_down(G_lo[3 * f + c] - s1h);
                    G_hi[3 * f + c] = bump_up(G_hi[3 * f + c] - s1l);

                    iv_mul_pt_s(bpcl, bpch, (double)pv[c], &t3l, &t3h);
                    double s2l = bump_down(t1l - t3h), s2h = bump_up(t1h - t3l);
                    Gs_lo[3 * f + c] = bump_down(Gs_lo[3 * f + c] + s2l);
                    Gs_hi[3 * f + c] = bump_up(Gs_hi[3 * f + c] + s2h);
                }
            }
        }
        for (int f = 0; f < N_box; ++f) {
            if (f == zero_idx) continue;
            int fm = is_fin_box[f];
            int tm = is_tail_box[f];
            if (fm < 0 && tm < 0) continue;
            double k2 = K2_box_pos[f];
            double kmid = sqrt(k2);
            double klo = bump_down(kmid), khi = bump_up(kmid);
            const double *gl = G_lo + 3 * f, *gh = G_hi + 3 * f;
            if (!(gl[0] == 0.0 && gh[0] == 0.0 && gl[1] == 0.0 && gh[1] == 0.0 && gl[2] == 0.0 && gh[2] == 0.0)) {
                double hl[3], hh[3], pl[3], ph[3];
                leray_invlap_site_iv(K_box_int + 3 * f, k2, gl, gh, hl, hh, pl, ph);
                if (fm >= 0) {
                    for (int c = 0; c < 3; ++c) {
                        Hcol_lo[3 * fm + c] = hl[c];
                        Hcol_hi[3 * fm + c] = hh[c];
                    }
                }
                if (tm >= 0) {
                    for (int c = 0; c < 3; ++c) {
                        double wlo, whi;
                        iv_mul_s(hl[c], hh[c], klo, khi, &wlo, &whi);
                        L21_lo[(size_t)(3 * tm + c) * d + alpha] = wlo;
                        L21_hi[(size_t)(3 * tm + c) * d + alpha] = whi;
                    }
                }
            }
            if (tm >= 0) {
                const double *gsl = Gs_lo + 3 * f, *gsh = Gs_hi + 3 * f;
                if (!(gsl[0] == 0.0 && gsh[0] == 0.0 && gsl[1] == 0.0 && gsh[1] == 0.0 && gsl[2] == 0.0 && gsh[2] == 0.0)) {
                    double hl[3], hh[3], pl[3], ph[3];
                    leray_invlap_site_iv(K_box_int + 3 * f, k2, gsl, gsh, hl, hh, pl, ph);
                    for (int c = 0; c < 3; ++c) {
                        double wlo, whi;
                        iv_mul_s(hl[c], hh[c], klo, khi, &wlo, &whi);
                        L12T_lo[(size_t)(3 * tm + c) * d + alpha] = wlo;
                        L12T_hi[(size_t)(3 * tm + c) * d + alpha] = whi;
                    }
                }
            }
        }
        /* Project Hcol onto A11[:, alpha] */
        for (int beta = 0; beta < d; ++beta) {
            const double *pl_row = P_lo + (size_t)beta * (3 * M_k);
            const double *ph_row = P_hi + (size_t)beta * (3 * M_k);
            double sl = 0.0, sh = 0.0;
            for (int j = 0; j < 3 * M_k; ++j) {
                if ((pl_row[j] == 0.0 && ph_row[j] == 0.0) || (Hcol_lo[j] == 0.0 && Hcol_hi[j] == 0.0))
                    continue;
                iv_mul_acc(pl_row[j], ph_row[j], Hcol_lo[j], Hcol_hi[j], &sl, &sh);
            }
            A11_lo[(size_t)beta * d + alpha] = bump_down(A11_lo[(size_t)beta * d + alpha] + sl);
            A11_hi[(size_t)beta * d + alpha] = bump_up(A11_hi[(size_t)beta * d + alpha] + sh);
        }
    }
}

