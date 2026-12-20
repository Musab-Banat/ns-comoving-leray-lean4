/*
 * stage_aa_spacetime_iv.c -- Stage AA rigorous ZERO-BLAS kernels for 3D NS
 * travelling-wave (relative periodic) CAP on T^3.
 *
 * Arithmetic & Rounding Rigor (compile with -O3 -ffp-contract=off -Wall -Wextra -Werror):
 *   1. Disk arithmetic dk = (m, r) with |exact - m| <= r, r >= 0:
 *      Uses IEEE-754 binary64 round-to-nearest-even + nextafter(..., +INFINITY)
 *      (exact upward rounding for nonnegative results of +, *, since RN error <= 0.5 ulp < 1 ulp).
 *      Handles normal and subnormal ranges strictly via rnd_err(s) = up_add(U_RND * |s|, 1e-320).
 *   2. Matrix products (aa_gemm, aa_syrk_ata, aa_syrk_aat) have ZERO BLAS dependencies.
 *      Error bounds follow Higham (Accuracy and Stability of Numerical Algorithms, Thm 3.1):
 *      for ANY summation order of length k with -ffp-contract=off and k*u < 0.01,
 *          |fl(AB) - AB| <= gamma_k |A| |B| + k * subnormal_pad,
 *      with gamma_k = k*u / (1 - k*u).
 *   3. Cholesky SPD certification (aa_chol_certify) implements direct division R_jq = R_jq / r_jj
 *      with strict Higham Thm 10.3 a posteriori backward error bound:
 *          ||Rhat^T Rhat - Atil||_2 <= gamma_{n+4} ||Rhat||_F^2 + diag_form_err.
 */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <float.h>
#include <omp.h>

#define U_RND   1.1102230246251565e-16   /* 2^-53 */
#define SUB_ETA 1.0e-320                 /* strictly > 0.5 * DBL_TRUE_MIN */
#define SUB_PAD 1.0e-305                 /* safe pad against intermediate underflow */

static inline double bump_up(double x) {
    if (!isfinite(x)) return INFINITY;
    return nextafter(x, INFINITY);
}
/* Exact upward-rounded addition/multiplication for finite x, y >= 0 in RN-even mode. */
static inline double up_add(double x, double y) {
    return bump_up(x + y);
}
static inline double up_mul(double x, double y) {
    return bump_up(x * y);
}
static inline double rnd_err(double s) {
    if (!isfinite(s)) return INFINITY;
    return up_add(up_mul(U_RND, fabs(s)), SUB_ETA);
}
static inline double gamma_up(uint64_t k) {
    double ku = up_mul((double)k, U_RND);
    if (!(ku < 0.05)) return INFINITY;
    double den = nextafter(1.0 - ku, -INFINITY);
    if (!(den > 0.0)) return INFINITY;
    return bump_up(ku / den);
}

typedef struct { double m, r; } dk;
static inline dk dk_mk(double m, double r) { dk z; z.m = m; z.r = r; return z; }
static inline dk dk_neg(dk a) { return dk_mk(-a.m, a.r); }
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
    double r = up_add(up_add(t1, t2), up_add(t3, rnd_err(p)));
    return dk_mk(p, r);
}
static inline dk dk_scale_int(dk a, double k) {
    /* k is an exact integer with |k| <= 2^52 */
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
 * Nonlinear projection on arbitrary list of output half-modes (n_out):
 *   P_{h, r} = e_r(k_h) . sum_{l in supp, k_h - l in supp} (k_h . U_l) U_{k_h - l}
 * Support has 2*nsup full modes (0..nsup-1 positive half, nsup..2*nsup-1 negatives).
 * supp_lut has side 2*Bs+1 and maps wavevector -> 0..2*nsup-1 (or -1).
 * Output: Pm[4*h + 2*r + {0,1}], Pr[4*h + 2*r + {0,1}] (re, im disks).
 */
void aa_conv_proj_list(int nsup, int Bs, const int *supp_k, const int *supp_lut,
                       const double *Urm, const double *Urr,
                       const double *Uim, const double *Uir,
                       int n_out, const int *out_k, const double *out_Em, const double *out_Er,
                       double *Pm, double *Pr) {
    #pragma omp parallel for schedule(dynamic, 8)
    for (int h = 0; h < n_out; ++h) {
        int k[3] = {out_k[3 * h], out_k[3 * h + 1], out_k[3 * h + 2]};
        cdk S[3];
        S[0] = cdk_zero(); S[1] = cdk_zero(); S[2] = cdk_zero();
        for (int lf = 0; lf < 2 * nsup; ++lf) {
            int lx = supp_k[3 * lf], ly = supp_k[3 * lf + 1], lz = supp_k[3 * lf + 2];
            int jf = lut_lookup(supp_lut, Bs, k[0] - lx, k[1] - ly, k[2] - lz);
            if (jf < 0) continue;
            cdk kU = cdk_zero();
            for (int c = 0; c < 3; ++c) {
                cdk u = get_U(Urm, Urr, Uim, Uir, lf, c);
                kU.re = dk_add(kU.re, dk_scale_int(u.re, (double)k[c]));
                kU.im = dk_add(kU.im, dk_scale_int(u.im, (double)k[c]));
            }
            for (int c = 0; c < 3; ++c) {
                S[c] = cdk_add(S[c], cdk_mul(kU, get_U(Urm, Urr, Uim, Uir, jf, c)));
            }
        }
        for (int r = 0; r < 2; ++r) {
            cdk P = cdk_zero();
            for (int c = 0; c < 3; ++c) {
                dk ec = dk_mk(out_Em[6 * h + 3 * r + c], out_Er[h]);
                P = cdk_add(P, cdk_rmul(S[c], ec));
            }
            Pm[4 * h + 2 * r]     = P.re.m;
            Pr[4 * h + 2 * r]     = P.re.r;
            Pm[4 * h + 2 * r + 1] = P.im.m;
            Pr[4 * h + 2 * r + 1] = P.im.r;
        }
    }
}

/*
 * Reduced nonlinear Jacobian block Mm/Mr of shape (nrow x ncol) with ZERO race conditions:
 *   Rows correspond to ng disjoint row-orbit groups (each group lists row_grp_len[g] half modes
 *   whose entries start at row_grp_off[g] inside row_grp_modes). All reduced rows of a group map
 *   to [0, nrow) via row_red[4*h + a], weights (row_wm, row_wr).
 *   Columns correspond to col_nh half modes mapped to [0, ncol) via col_red[4*jh + b],
 *   weights (col_wm, col_wr). col_lut (side 2*Bc+1) maps any full wavevector j to:
 *     0..col_nh-1 (positive half jh) or col_nh..2*col_nh-1 (negative half jh = jf - col_nh) or -1.
 *   Note: G_TW-equivariance guarantees that distinct orbit groups write disjoint rows.
 *   Sign convention: M_rs = +i * T_rs / (|k| |j|), where
 *     T_rs = (k . U_l) (e_r(k) . e_s(j)) + (e_r(k) . U_l) (k . e_s(j)).
 *   For negative column index (isB = 1), j = -k_jh, e_s(-k_jh) = e_s(k_jh),
 *   and block acts on conj(z_jh) -> [[Br, Bi], [Bi, -Br]].
 */
void aa_jac_block_list(
    int nsup, const int *supp_k,
    const double *Urm, const double *Urr, const double *Uim, const double *Uir,
    int ng, const int *row_grp_off, const int *row_grp_len, const int *row_grp_modes,
    int row_nh, const int *row_k, const double *row_Em, const double *row_Er,
    const double *row_ikm, const double *row_ikr,
    const int *row_red, const double *row_wm, const double *row_wr,
    int col_nh, int Bc, const int *col_lut,
    const double *col_Em, const double *col_Er,
    const double *col_ikm, const double *col_ikr,
    const int *col_red, const double *col_wm, const double *col_wr,
    int nrow, int ncol, double *Mm, double *Mr) {
    (void)row_nh;
    size_t tot = (size_t)nrow * (size_t)ncol;
    memset(Mm, 0, sizeof(double) * tot);
    memset(Mr, 0, sizeof(double) * tot);

    #pragma omp parallel for schedule(dynamic, 4)
    for (int g = 0; g < ng; ++g) {
        int off = row_grp_off[g];
        int len = row_grp_len[g];
        for (int q = 0; q < len; ++q) {
            int h = row_grp_modes[off + q];
            int k[3] = {row_k[3 * h], row_k[3 * h + 1], row_k[3 * h + 2]};
            dk ik = dk_mk(row_ikm[h], row_ikr[h]);
            int has_r = 0;
            for (int a = 0; a < 4; ++a) if (row_red[4 * h + a] >= 0) has_r = 1;
            if (!has_r) continue;
            for (int lf = 0; lf < 2 * nsup; ++lf) {
                int lx = supp_k[3 * lf], ly = supp_k[3 * lf + 1], lz = supp_k[3 * lf + 2];
                int jf = lut_lookup(col_lut, Bc, k[0] - lx, k[1] - ly, k[2] - lz);
                if (jf < 0) continue;
                int isB = (jf >= col_nh);
                int jh = isB ? (jf - col_nh) : jf;
                int has_c = 0;
                for (int b = 0; b < 4; ++b) if (col_red[4 * jh + b] >= 0) has_c = 1;
                if (!has_c) continue;

                cdk kU = cdk_zero();
                cdk eU[2]; eU[0] = cdk_zero(); eU[1] = cdk_zero();
                for (int c = 0; c < 3; ++c) {
                    cdk u = get_U(Urm, Urr, Uim, Uir, lf, c);
                    kU.re = dk_add(kU.re, dk_scale_int(u.re, (double)k[c]));
                    kU.im = dk_add(kU.im, dk_scale_int(u.im, (double)k[c]));
                    for (int r = 0; r < 2; ++r) {
                        dk er = dk_mk(row_Em[6 * h + 3 * r + c], row_Er[h]);
                        eU[r] = cdk_add(eU[r], cdk_rmul(u, er));
                    }
                }
                dk ee[2][2], ke[2];
                for (int s = 0; s < 2; ++s) {
                    ke[s] = dk_mk(0.0, 0.0);
                    for (int c = 0; c < 3; ++c) {
                        dk es = dk_mk(col_Em[6 * jh + 3 * s + c], col_Er[jh]);
                        ke[s] = dk_add(ke[s], dk_scale_int(es, (double)k[c]));
                    }
                    for (int r = 0; r < 2; ++r) {
                        ee[r][s] = dk_mk(0.0, 0.0);
                        for (int c = 0; c < 3; ++c) {
                            dk er = dk_mk(row_Em[6 * h + 3 * r + c], row_Er[h]);
                            dk es = dk_mk(col_Em[6 * jh + 3 * s + c], col_Er[jh]);
                            ee[r][s] = dk_add(ee[r][s], dk_mul(er, es));
                        }
                    }
                }
                dk w = dk_mul(ik, dk_mk(col_ikm[jh], col_ikr[jh]));
                double blk_m[4][4], blk_r[4][4];
                for (int r = 0; r < 2; ++r) {
                    for (int s = 0; s < 2; ++s) {
                        cdk T = cdk_add(cdk_rmul(kU, ee[r][s]), cdk_rmul(eU[r], ke[s]));
                        dk Mre = dk_neg(dk_mul(T.im, w));
                        dk Mim = dk_mul(T.re, w);
                        if (!isB) {
                            blk_m[r][s]         =  Mre.m; blk_r[r][s]         = Mre.r;
                            blk_m[r][2 + s]     = -Mim.m; blk_r[r][2 + s]     = Mim.r;
                            blk_m[2 + r][s]     =  Mim.m; blk_r[2 + r][s]     = Mim.r;
                            blk_m[2 + r][2 + s] =  Mre.m; blk_r[2 + r][2 + s] = Mre.r;
                        } else {
                            blk_m[r][s]         =  Mre.m; blk_r[r][s]         = Mre.r;
                            blk_m[r][2 + s]     =  Mim.m; blk_r[r][2 + s]     = Mim.r;
                            blk_m[2 + r][s]     =  Mim.m; blk_r[2 + r][s]     = Mim.r;
                            blk_m[2 + r][2 + s] = -Mre.m; blk_r[2 + r][2 + s] = Mre.r;
                        }
                    }
                }
                /* Sparse weight support per mode: max 4 reduced indices per (h, a) -> pass fixed max_w */
                for (int a = 0; a < 4; ++a) {
                    int rr = row_red[4 * h + a];
                    if (rr < 0) continue;
                    dk wa = dk_mk(row_wm[4 * h + a], row_wr[4 * h + a]);
                    for (int b = 0; b < 4; ++b) {
                        int cc = col_red[4 * jh + b];
                        if (cc < 0) continue;
                        dk wb = dk_mk(col_wm[4 * jh + b], col_wr[4 * jh + b]);
                        dk v = dk_mul(dk_mul(wa, wb), dk_mk(blk_m[a][b], blk_r[a][b]));
                        size_t o = (size_t)rr * (size_t)ncol + (size_t)cc;
                        dk cur = dk_add(dk_mk(Mm[o], Mr[o]), v);
                        Mm[o] = cur.m;
                        Mr[o] = cur.r;
                    }
                }
            }
        }
    }
}

/*
 * Exact sparse-weight variant: each full coordinate (h, a) can map to up to KMAX reduced
 * coordinates (needed for general G_TW orbits where stabilizers mix e1 and e2!).
 * row_red[4*h+a, slot] = reduced index (-1 terminates), weights row_wm/row_wr same layout.
 */
void aa_jac_block_multi(
    int nsup, const int *supp_k,
    const double *Urm, const double *Urr, const double *Uim, const double *Uir,
    int ng, const int *row_grp_off, const int *row_grp_len, const int *row_grp_modes,
    const int *row_k, const double *row_Em, const double *row_Er,
    const double *row_ikm, const double *row_ikr,
    int kmax_r, const int *row_red, const double *row_wm, const double *row_wr,
    int col_nh, int Bc, const int *col_lut,
    const double *col_Em, const double *col_Er,
    const double *col_ikm, const double *col_ikr,
    int kmax_c, const int *col_red, const double *col_wm, const double *col_wr,
    int nrow, int ncol, double *Mm, double *Mr) {
    size_t tot = (size_t)nrow * (size_t)ncol;
    memset(Mm, 0, sizeof(double) * tot);
    memset(Mr, 0, sizeof(double) * tot);

    #pragma omp parallel for schedule(dynamic, 4)
    for (int g = 0; g < ng; ++g) {
        int off = row_grp_off[g];
        int len = row_grp_len[g];
        for (int q = 0; q < len; ++q) {
            int h = row_grp_modes[off + q];
            int k[3] = {row_k[3 * h], row_k[3 * h + 1], row_k[3 * h + 2]};
            dk ik = dk_mk(row_ikm[h], row_ikr[h]);
            int has_r = 0;
            for (int a = 0; a < 4; ++a) if (row_red[(4 * h + a) * kmax_r] >= 0) has_r = 1;
            if (!has_r) continue;
            for (int lf = 0; lf < 2 * nsup; ++lf) {
                int lx = supp_k[3 * lf], ly = supp_k[3 * lf + 1], lz = supp_k[3 * lf + 2];
                int jf = lut_lookup(col_lut, Bc, k[0] - lx, k[1] - ly, k[2] - lz);
                if (jf < 0) continue;
                int isB = (jf >= col_nh);
                int jh = isB ? (jf - col_nh) : jf;
                int has_c = 0;
                for (int b = 0; b < 4; ++b) if (col_red[(4 * jh + b) * kmax_c] >= 0) has_c = 1;
                if (!has_c) continue;

                cdk kU = cdk_zero();
                cdk eU[2]; eU[0] = cdk_zero(); eU[1] = cdk_zero();
                for (int c = 0; c < 3; ++c) {
                    cdk u = get_U(Urm, Urr, Uim, Uir, lf, c);
                    kU.re = dk_add(kU.re, dk_scale_int(u.re, (double)k[c]));
                    kU.im = dk_add(kU.im, dk_scale_int(u.im, (double)k[c]));
                    for (int r = 0; r < 2; ++r) {
                        dk er = dk_mk(row_Em[6 * h + 3 * r + c], row_Er[h]);
                        eU[r] = cdk_add(eU[r], cdk_rmul(u, er));
                    }
                }
                dk ee[2][2], ke[2];
                for (int s = 0; s < 2; ++s) {
                    ke[s] = dk_mk(0.0, 0.0);
                    for (int c = 0; c < 3; ++c) {
                        dk es = dk_mk(col_Em[6 * jh + 3 * s + c], col_Er[jh]);
                        ke[s] = dk_add(ke[s], dk_scale_int(es, (double)k[c]));
                    }
                    for (int r = 0; r < 2; ++r) {
                        ee[r][s] = dk_mk(0.0, 0.0);
                        for (int c = 0; c < 3; ++c) {
                            dk er = dk_mk(row_Em[6 * h + 3 * r + c], row_Er[h]);
                            dk es = dk_mk(col_Em[6 * jh + 3 * s + c], col_Er[jh]);
                            ee[r][s] = dk_add(ee[r][s], dk_mul(er, es));
                        }
                    }
                }
                dk w = dk_mul(ik, dk_mk(col_ikm[jh], col_ikr[jh]));
                double blk_m[4][4], blk_r[4][4];
                for (int r = 0; r < 2; ++r) {
                    for (int s = 0; s < 2; ++s) {
                        cdk T = cdk_add(cdk_rmul(kU, ee[r][s]), cdk_rmul(eU[r], ke[s]));
                        dk Mre = dk_neg(dk_mul(T.im, w));
                        dk Mim = dk_mul(T.re, w);
                        if (!isB) {
                            blk_m[r][s]         =  Mre.m; blk_r[r][s]         = Mre.r;
                            blk_m[r][2 + s]     = -Mim.m; blk_r[r][2 + s]     = Mim.r;
                            blk_m[2 + r][s]     =  Mim.m; blk_r[2 + r][s]     = Mim.r;
                            blk_m[2 + r][2 + s] =  Mre.m; blk_r[2 + r][2 + s] = Mre.r;
                        } else {
                            blk_m[r][s]         =  Mre.m; blk_r[r][s]         = Mre.r;
                            blk_m[r][2 + s]     =  Mim.m; blk_r[r][2 + s]     = Mim.r;
                            blk_m[2 + r][s]     =  Mim.m; blk_r[2 + r][s]     = Mim.r;
                            blk_m[2 + r][2 + s] = -Mre.m; blk_r[2 + r][2 + s] = Mre.r;
                        }
                    }
                }
                for (int a = 0; a < 4; ++a) {
                    int rbase = (4 * h + a) * kmax_r;
                    for (int sr = 0; sr < kmax_r; ++sr) {
                        int rr = row_red[rbase + sr];
                        if (rr < 0) break;
                        dk wa = dk_mk(row_wm[rbase + sr], row_wr[rbase + sr]);
                        for (int b = 0; b < 4; ++b) {
                            int cbase = (4 * jh + b) * kmax_c;
                            for (int sc = 0; sc < kmax_c; ++sc) {
                                int cc = col_red[cbase + sc];
                                if (cc < 0) break;
                                dk wb = dk_mk(col_wm[cbase + sc], col_wr[cbase + sc]);
                                dk v = dk_mul(dk_mul(wa, wb), dk_mk(blk_m[a][b], blk_r[a][b]));
                                size_t o = (size_t)rr * (size_t)ncol + (size_t)cc;
                                dk cur = dk_add(dk_mk(Mm[o], Mr[o]), v);
                                Mm[o] = cur.m;
                                Mr[o] = cur.r;
                            }
                        }
                    }
                }
            }
        }
    }
}

/* ---------------- ZERO-BLAS float linear algebra + Higham error bounds ---------------- */

void aa_gemm(int m, int k, int n, const double *A, const double *B, double *C) {
    memset(C, 0, sizeof(double) * (size_t)m * (size_t)n);
    const int BK = 128, BN = 256;
    #pragma omp parallel for schedule(dynamic, 1)
    for (int i0 = 0; i0 < m; i0 += 16) {
        int i1 = (i0 + 16 < m) ? (i0 + 16) : m;
        for (int p0 = 0; p0 < k; p0 += BK) {
            int p1 = (p0 + BK < k) ? (p0 + BK) : k;
            for (int j0 = 0; j0 < n; j0 += BN) {
                int j1 = (j0 + BN < n) ? (j0 + BN) : n;
                for (int i = i0; i < i1; ++i) {
                    double *Ci = C + (size_t)i * (size_t)n;
                    for (int p = p0; p < p1; ++p) {
                        double a = A[(size_t)i * (size_t)k + p];
                        const double *Bp = B + (size_t)p * (size_t)n;
                        #pragma omp simd
                        for (int j = j0; j < j1; ++j) Ci[j] += a * Bp[j];
                    }
                }
            }
        }
    }
}

/* G(n x n) += A^T A for A (m x n) row-major. Note: caller tracks chunk-addition rounding! */
void aa_syrk_ata(int m, int n, const double *A, double *G) {
    #pragma omp parallel for schedule(dynamic, 4)
    for (int i = 0; i < n; ++i) {
        double *Gi = G + (size_t)i * (size_t)n;
        for (int p = 0; p < m; ++p) {
            double a = A[(size_t)p * (size_t)n + i];
            if (a == 0.0) continue;
            const double *Ap = A + (size_t)p * (size_t)n;
            #pragma omp simd
            for (int j = i; j < n; ++j) Gi[j] += a * Ap[j];
        }
    }
}

/* G(m x m) += A A^T for A (m x n) row-major (upper triangle only; mirror after). */
void aa_syrk_aat(int m, int n, const double *A, double *G) {
    #pragma omp parallel for schedule(dynamic, 4)
    for (int i = 0; i < m; ++i) {
        const double *Ai = A + (size_t)i * (size_t)n;
        double *Gi = G + (size_t)i * (size_t)m;
        for (int j = i; j < m; ++j) {
            const double *Aj = A + (size_t)j * (size_t)n;
            double s = Gi[j];
            #pragma omp simd reduction(+:s)
            for (int p = 0; p < n; ++p) s += Ai[p] * Aj[p];
            Gi[j] = s;
        }
    }
}

/* Exact upward-rounded Frobenius norm upper bound using chunked RN reduction + gamma_chunk. */
double aa_frob_ub(uint64_t n, const double *A) {
    const uint64_t BLK = 1024;
    uint64_t nblk = (n + BLK - 1) / BLK;
    double *ps = (double *)malloc(sizeof(double) * (size_t)(nblk ? nblk : 1));
    if (!ps) return INFINITY;
    #pragma omp parallel for schedule(static)
    for (uint64_t b = 0; b < nblk; ++b) {
        uint64_t i0 = b * BLK;
        uint64_t i1 = (i0 + BLK < n) ? (i0 + BLK) : n;
        double s = 0.0;
        for (uint64_t i = i0; i < i1; ++i) {
            double v = A[i];
            if (!isfinite(v)) { s = INFINITY; break; }
            s = up_add(s, up_mul(v, v));
        }
        ps[b] = s;
    }
    double tot = 0.0;
    for (uint64_t b = 0; b < nblk; ++b) tot = up_add(tot, ps[b]);
    free(ps);
    if (!isfinite(tot)) return INFINITY;
    return bump_up(sqrt(tot));
}

/* Exact upward-rounded l2 norm upper bound of disk vector (m, r) of length n. */
double aa_disk_norm2_ub(uint64_t n, const double *m, const double *r) {
    double tot = 0.0;
    for (uint64_t i = 0; i < n; ++i) {
        double a = up_add(fabs(m[i]), r[i]);
        tot = up_add(tot, up_mul(a, a));
    }
    if (!isfinite(tot)) return INFINITY;
    return bump_up(sqrt(tot));
}

/*
 * Rigorous Cholesky SPD certification of  alpha2*I - G_sym - delta*I  (G_sym = symmetrized upper
 * triangle of G). Runs plain RN Cholesky with direct division R_jq /= r_jj on
 *   Atil = (alpha2 - delta - c)*I - G_sym.
 * By Higham Thm 10.3 (with -ffp-contract=off):
 *   Rhat^T Rhat = Atil + DA,  ||DA||_2 <= gamma_{n+4} * ||Rhat||_F^2 + n * SUB_PAD.
 * Diagonal formation error |Atil_ii - exact_ii| <= 4*u*(|alpha2| + delta + c + max|G_ii|).
 * If c > need, then alpha2*I - G_sym - delta*I >> 0 rigorously.
 */
int aa_chol_certify(int n, const double *G, double alpha2, double delta, double c,
                    double *W, double *out_margin) {
    if (n <= 0 || !isfinite(alpha2) || !isfinite(delta) || !isfinite(c) || delta < 0.0 || c < 0.0) {
        *out_margin = -INFINITY;
        return 0;
    }
    double gmax = 0.0;
    for (int i = 0; i < n; ++i) {
        double gii = G[(size_t)i * (size_t)n + i];
        if (!isfinite(gii)) { *out_margin = -INFINITY; return 0; }
        if (fabs(gii) > gmax) gmax = fabs(gii);
        W[(size_t)i * (size_t)n + i] = (alpha2 - delta - c) - gii;
        for (int j = i + 1; j < n; ++j) {
            double gij = G[(size_t)i * (size_t)n + j];
            if (!isfinite(gij)) { *out_margin = -INFINITY; return 0; }
            W[(size_t)i * (size_t)n + j] = -gij;
            W[(size_t)j * (size_t)n + i] = -gij;
        }
    }
    for (int j = 0; j < n; ++j) {
        double d = W[(size_t)j * (size_t)n + j];
        if (!isfinite(d) || !(d > 0.0)) { *out_margin = -1.0; return 0; }
        double rjj = sqrt(d);
        if (!isfinite(rjj) || !(rjj > 0.0)) { *out_margin = -1.0; return 0; }
        W[(size_t)j * (size_t)n + j] = rjj;
        double *Rj = W + (size_t)j * (size_t)n;
        for (int q = j + 1; q < n; ++q) Rj[q] = Rj[q] / rjj;
        #pragma omp parallel for schedule(static)
        for (int i = j + 1; i < n; ++i) {
            double a = Rj[i];
            double *Wi = W + (size_t)i * (size_t)n;
            #pragma omp simd
            for (int q = i; q < n; ++q) Wi[q] -= a * Rj[q];
        }
    }
    double fro2 = 0.0;
    for (int i = 0; i < n; ++i) {
        double row_s = 0.0;
        const double *Wi = W + (size_t)i * (size_t)n;
        for (int q = i; q < n; ++q) row_s = up_add(row_s, up_mul(Wi[q], Wi[q]));
        fro2 = up_add(fro2, row_s);
    }
    double gam = gamma_up((uint64_t)(n + 4));
    double diag_err = up_mul(4.0 * U_RND, up_add(up_add(fabs(alpha2), gmax), up_add(delta, c)));
    double need = up_add(up_add(up_mul(gam, fro2), diag_err), up_add(up_mul((double)n, SUB_PAD), 1e-280));
    *out_margin = c - need;
    return (isfinite(need) && c > need) ? 1 : 0;
}

/* Built-in sanity self-test: verifies upward rounding & Cholesky rejection/acceptance. */
int aa_selftest(void) {
    dk a = dk_mk(1.0, 0.0), b = dk_mk(1e-16, 0.0);
    dk s = dk_add(a, b);
    if (!(s.m - s.r <= 1.0 && s.m + s.r >= 1.0 + 1e-16)) return -1;
    double G[4] = {1.0, 0.0, 0.0, 1.0}, W[4], mg = 0.0;
    if (!aa_chol_certify(2, G, 1.01, 0.0, 1e-4, W, &mg)) return -2;
    if (aa_chol_certify(2, G, 0.99, 0.0, 1e-4, W, &mg)) return -3;
    double Gbad[4] = {1.0, 2.0, 2.0, 1.0};
    if (aa_chol_certify(2, Gbad, 2.5, 0.0, 1e-4, W, &mg)) return -4;
    if (!aa_chol_certify(2, Gbad, 3.01, 0.0, 1e-4, W, &mg)) return -5;
    return 1;
}
