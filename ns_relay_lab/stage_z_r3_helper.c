#include <math.h>
#include <omp.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

/*
 * Stage Z C/OpenMP Engine (`stage_z_r3_helper.c`):
 * High-speed mixed-radix SIMD-batched 3D FFT + Pruned Hockney-Eastwood Open-Space
 * R^3 Biot-Savart + Full IFRK4 Co-Moving Trajectory, Exact Forward Tangent (TLM),
 * and Exact Reverse-Mode Discrete Adjoint (VJP) solver.
 */

typedef struct {
    int n;
    int n_rad;
    int rad[16];
    int stride_after[16];
    double *tw_re;
    double *tw_im;
    double *r2c_wr;
    double *r2c_wi;
} fft1d_plan;

static void factorize_mixed(int n, int *n_rad, int *rad) {
    int tmp = n, k = 0;
    while (tmp % 4 == 0) { rad[k++] = 4; tmp /= 4; }
    while (tmp % 2 == 0) { rad[k++] = 2; tmp /= 2; }
    while (tmp % 3 == 0) { rad[k++] = 3; tmp /= 3; }
    while (tmp % 5 == 0) { rad[k++] = 5; tmp /= 5; }
    if (tmp != 1 || k >= 16) {
        fprintf(stderr, "stage_z_r3_helper: unsupported FFT size %d\n", n);
        exit(1);
    }
    *n_rad = k;
}

static fft1d_plan *make_fft1d_plan(int n) {
    fft1d_plan *p = (fft1d_plan *)calloc(1, sizeof(fft1d_plan));
    p->n = n;
    factorize_mixed(n, &p->n_rad, p->rad);
    int sa = 1, total_tw = 0;
    for (int s = 0; s < p->n_rad; ++s) {
        p->stride_after[s] = sa;
        total_tw += sa * (p->rad[s] - 1);
        sa *= p->rad[s];
    }
    p->tw_re = (double *)malloc((size_t)(total_tw + 1) * sizeof(double));
    p->tw_im = (double *)malloc((size_t)(total_tw + 1) * sizeof(double));
    int off = 0;
    for (int s = 0; s < p->n_rad; ++s) {
        int r = p->rad[s], m = p->stride_after[s], block = r * m;
        for (int j = 0; j < m; ++j) {
            for (int t = 1; t < r; ++t) {
                double ang = -2.0 * M_PI * (double)(j * t) / (double)block;
                p->tw_re[off] = cos(ang);
                p->tw_im[off] = sin(ang);
                ++off;
            }
        }
    }
    p->r2c_wr = (double *)malloc((size_t)n * sizeof(double));
    p->r2c_wi = (double *)malloc((size_t)n * sizeof(double));
    for (int k = 0; k < n; ++k) {
        double ang = -2.0 * M_PI * (double)k / (double)(2 * n);
        p->r2c_wr[k] = cos(ang);
        p->r2c_wi[k] = sin(ang);
    }
    return p;
}

static void free_fft1d_plan(fft1d_plan *p) {
    if (!p) return;
    free(p->tw_re); free(p->tw_im); free(p->r2c_wr); free(p->r2c_wi); free(p);
}

static void cfft1d_batch(const fft1d_plan *p, int dir, int B,
                         const double * restrict in_re, const double * restrict in_im,
                         double * restrict out_re, double * restrict out_im,
                         double * restrict buf_re, double * restrict buf_im) {
    const int n = p->n;
    const double *sr = in_re, *si = in_im;
    double *dr = (p->n_rad % 2 == 1) ? out_re : buf_re;
    double *di = (p->n_rad % 2 == 1) ? out_im : buf_im;
    const int flip_im = (dir < 0);
    int tw_off = 0;

    for (int s = 0; s < p->n_rad; ++s) {
        const int r = p->rad[s];
        const int m = p->stride_after[s];
        const int n_over_rm = n / (r * m);

        if (r == 2) {
            const int step = (n / 2) * B;
            for (int k = 0; k < n_over_rm; ++k) {
                for (int j = 0; j < m; ++j) {
                    const double * restrict s0r = &sr[(k * m + j) * B];
                    const double * restrict s0i = &si[(k * m + j) * B];
                    const double * restrict s1r = s0r + step;
                    const double * restrict s1i = s0i + step;
                    double * restrict d0r = &dr[(k * 2 * m + j) * B];
                    double * restrict d0i = &di[(k * 2 * m + j) * B];
                    double * restrict d1r = d0r + m * B;
                    double * restrict d1i = d0i + m * B;
                    const double tr = p->tw_re[tw_off + j];
                    const double ti = flip_im ? -p->tw_im[tw_off + j] : p->tw_im[tw_off + j];
                    #pragma omp simd
                    for (int v = 0; v < B; ++v) {
                        double a0r = s0r[v], a0i = s0i[v];
                        double a1r = s1r[v], a1i = s1i[v];
                        double b1r = a1r * tr - a1i * ti;
                        double b1i = a1r * ti + a1i * tr;
                        d0r[v] = a0r + b1r; d0i[v] = a0i + b1i;
                        d1r[v] = a0r - b1r; d1i[v] = a0i - b1i;
                    }
                }
            }
            tw_off += m;
        } else if (r == 4) {
            const int step = (n / 4) * B;
            const double isgn = flip_im ? 1.0 : -1.0;
            for (int k = 0; k < n_over_rm; ++k) {
                for (int j = 0; j < m; ++j) {
                    const double * restrict s0r = &sr[(k * m + j) * B];
                    const double * restrict s0i = &si[(k * m + j) * B];
                    const double * restrict s1r = s0r + step, * restrict s1i = s0i + step;
                    const double * restrict s2r = s1r + step, * restrict s2i = s1i + step;
                    const double * restrict s3r = s2r + step, * restrict s3i = s2i + step;
                    double * restrict d0r = &dr[(k * 4 * m + j) * B];
                    double * restrict d0i = &di[(k * 4 * m + j) * B];
                    double * restrict d1r = d0r + m * B, * restrict d1i = d0i + m * B;
                    double * restrict d2r = d1r + m * B, * restrict d2i = d1i + m * B;
                    double * restrict d3r = d2r + m * B, * restrict d3i = d2i + m * B;
                    const double *tw = &p->tw_re[tw_off + 3 * j], *twi = &p->tw_im[tw_off + 3 * j];
                    const double w1r = tw[0], w1i = flip_im ? -twi[0] : twi[0];
                    const double w2r = tw[1], w2i = flip_im ? -twi[1] : twi[1];
                    const double w3r = tw[2], w3i = flip_im ? -twi[2] : twi[2];
                    #pragma omp simd
                    for (int v = 0; v < B; ++v) {
                        double a0r = s0r[v], a0i = s0i[v];
                        double x1r = s1r[v], x1i = s1i[v];
                        double x2r = s2r[v], x2i = s2i[v];
                        double x3r = s3r[v], x3i = s3i[v];
                        double a1r = x1r * w1r - x1i * w1i, a1i = x1r * w1i + x1i * w1r;
                        double a2r = x2r * w2r - x2i * w2i, a2i = x2r * w2i + x2i * w2r;
                        double a3r = x3r * w3r - x3i * w3i, a3i = x3r * w3i + x3i * w3r;
                        double t0r = a0r + a2r, t0i = a0i + a2i;
                        double t1r = a0r - a2r, t1i = a0i - a2i;
                        double t2r = a1r + a3r, t2i = a1i + a3i;
                        double t3r = a1r - a3r, t3i = a1i - a3i;
                        double t3mr = -isgn * t3i, t3mi = isgn * t3r;
                        d0r[v] = t0r + t2r;  d0i[v] = t0i + t2i;
                        d1r[v] = t1r + t3mr; d1i[v] = t1i + t3mi;
                        d2r[v] = t0r - t2r;  d2i[v] = t0i - t2i;
                        d3r[v] = t1r - t3mr; d3i[v] = t1i - t3mi;
                    }
                }
            }
            tw_off += 3 * m;
        } else if (r == 3) {
            const int step = (n / 3) * B;
            const double c3 = -0.5;
            const double s3 = (flip_im ? 1.0 : -1.0) * 0.86602540378443864676372317075294;
            for (int k = 0; k < n_over_rm; ++k) {
                for (int j = 0; j < m; ++j) {
                    const double * restrict s0r = &sr[(k * m + j) * B];
                    const double * restrict s0i = &si[(k * m + j) * B];
                    const double * restrict s1r = s0r + step, * restrict s1i = s0i + step;
                    const double * restrict s2r = s1r + step, * restrict s2i = s1i + step;
                    double * restrict d0r = &dr[(k * 3 * m + j) * B];
                    double * restrict d0i = &di[(k * 3 * m + j) * B];
                    double * restrict d1r = d0r + m * B, * restrict d1i = d0i + m * B;
                    double * restrict d2r = d1r + m * B, * restrict d2i = d1i + m * B;
                    const double *tw = &p->tw_re[tw_off + 2 * j], *twi = &p->tw_im[tw_off + 2 * j];
                    const double w1r = tw[0], w1i = flip_im ? -twi[0] : twi[0];
                    const double w2r = tw[1], w2i = flip_im ? -twi[1] : twi[1];
                    #pragma omp simd
                    for (int v = 0; v < B; ++v) {
                        double a0r = s0r[v], a0i = s0i[v];
                        double x1r = s1r[v], x1i = s1i[v];
                        double x2r = s2r[v], x2i = s2i[v];
                        double a1r = x1r * w1r - x1i * w1i, a1i = x1r * w1i + x1i * w1r;
                        double a2r = x2r * w2r - x2i * w2i, a2i = x2r * w2i + x2i * w2r;
                        double tr = a1r + a2r, ti = a1i + a2i;
                        double drv = a1r - a2r, div = a1i - a2i;
                        double mr = a0r + c3 * tr, mi = a0i + c3 * ti;
                        double nr = -s3 * div, ni = s3 * drv;
                        d0r[v] = a0r + tr; d0i[v] = a0i + ti;
                        d1r[v] = mr + nr;  d1i[v] = mi + ni;
                        d2r[v] = mr - nr;  d2i[v] = mi - ni;
                    }
                }
            }
            tw_off += 2 * m;
        } else if (r == 5) {
            const int step = (n / 5) * B;
            const double c1 = 0.30901699437494742410229341718282;
            const double c2 = -0.80901699437494742410229341718282;
            const double s1 = (flip_im ? 1.0 : -1.0) * 0.95105651629515357211643933337938;
            const double s2 = (flip_im ? 1.0 : -1.0) * 0.58778525229247312916870595463907;
            for (int k = 0; k < n_over_rm; ++k) {
                for (int j = 0; j < m; ++j) {
                    const double * restrict s0r = &sr[(k * m + j) * B];
                    const double * restrict s0i = &si[(k * m + j) * B];
                    const double * restrict s1r = s0r + step, * restrict s1i = s0i + step;
                    const double * restrict s2r = s1r + step, * restrict s2i = s1i + step;
                    const double * restrict s3r = s2r + step, * restrict s3i = s2i + step;
                    const double * restrict s4r = s3r + step, * restrict s4i = s3i + step;
                    double * restrict d0r = &dr[(k * 5 * m + j) * B], * restrict d0i = &di[(k * 5 * m + j) * B];
                    double * restrict d1r = d0r + m * B, * restrict d1i = d0i + m * B;
                    double * restrict d2r = d1r + m * B, * restrict d2i = d1i + m * B;
                    double * restrict d3r = d2r + m * B, * restrict d3i = d2i + m * B;
                    double * restrict d4r = d3r + m * B, * restrict d4i = d3i + m * B;
                    const double *tw = &p->tw_re[tw_off + 4 * j], *twi = &p->tw_im[tw_off + 4 * j];
                    const double w1r = tw[0], w1i = flip_im ? -twi[0] : twi[0];
                    const double w2r = tw[1], w2i = flip_im ? -twi[1] : twi[1];
                    const double w3r = tw[2], w3i = flip_im ? -twi[2] : twi[2];
                    const double w4r = tw[3], w4i = flip_im ? -twi[3] : twi[3];
                    #pragma omp simd
                    for (int v = 0; v < B; ++v) {
                        double a0r = s0r[v], a0i = s0i[v];
                        double a1r = s1r[v]*w1r - s1i[v]*w1i, a1i = s1r[v]*w1i + s1i[v]*w1r;
                        double a2r = s2r[v]*w2r - s2i[v]*w2i, a2i = s2r[v]*w2i + s2i[v]*w2r;
                        double a3r = s3r[v]*w3r - s3i[v]*w3i, a3i = s3r[v]*w3i + s3i[v]*w3r;
                        double a4r = s4r[v]*w4r - s4i[v]*w4i, a4i = s4r[v]*w4i + s4i[v]*w4r;
                        double t1r = a1r + a4r, t1i = a1i + a4i;
                        double t2r = a2r + a3r, t2i = a2i + a3i;
                        double t3r = a1r - a4r, t3i = a1i - a4i;
                        double t4r = a2r - a3r, t4i = a2i - a3i;
                        double m1r = a0r + c1 * t1r + c2 * t2r, m1i = a0i + c1 * t1i + c2 * t2i;
                        double m2r = a0r + c2 * t1r + c1 * t2r, m2i = a0i + c2 * t1i + c1 * t2i;
                        double n1r = -(s1 * t3i + s2 * t4i), n1i = (s1 * t3r + s2 * t4r);
                        double n2r = -(s2 * t3i - s1 * t4i), n2i = (s2 * t3r - s1 * t4r);
                        d0r[v] = a0r + t1r + t2r; d0i[v] = a0i + t1i + t2i;
                        d1r[v] = m1r + n1r;       d1i[v] = m1i + n1i;
                        d4r[v] = m1r - n1r;       d4i[v] = m1i - n1i;
                        d2r[v] = m2r + n2r;       d2i[v] = m2i + n2i;
                        d3r[v] = m2r - n2r;       d3i[v] = m2i - n2i;
                    }
                }
            }
            tw_off += 4 * m;
        }
        sr = dr; si = di;
        dr = (dr == out_re) ? buf_re : out_re;
        di = (di == out_im) ? buf_im : out_im;
    }
}

static void rfft1d_even_scalar(const fft1d_plan *p, const double * restrict x,
                               double * restrict out_re, double * restrict out_im,
                               double * restrict ir, double * restrict ii,
                               double * restrict zr, double * restrict zi,
                               double * restrict br, double * restrict bi) {
    const int n = p->n;
    for (int k = 0; k < n; ++k) { ir[k] = x[2*k]; ii[k] = x[2*k+1]; }
    cfft1d_batch(p, +1, 1, ir, ii, zr, zi, br, bi);
    out_re[0] = zr[0] + zi[0]; out_im[0] = 0.0;
    out_re[n] = zr[0] - zi[0]; out_im[n] = 0.0;
    for (int k = 1; k < n; ++k) {
        int km = n - k;
        double er = 0.5*(zr[k]+zr[km]), ei = 0.5*(zi[k]-zi[km]);
        double or_ = 0.5*(zi[k]+zi[km]), oi = -0.5*(zr[k]-zr[km]);
        double wr = p->r2c_wr[k], wi = p->r2c_wi[k];
        out_re[k] = er + (or_*wr - oi*wi);
        out_im[k] = ei + (or_*wi + oi*wr);
    }
}

static void irfft1d_even_scalar(const fft1d_plan *p, const double * restrict in_re, const double * restrict in_im,
                                double * restrict x_out, double * restrict zr, double * restrict zi,
                                double * restrict or_, double * restrict oi, double * restrict br, double * restrict bi) {
    const int n = p->n;
    zr[0] = 0.5*(in_re[0] + in_re[n]);
    zi[0] = 0.5*(in_re[0] - in_re[n]);
    for (int k = 1; k < n; ++k) {
        int km = n - k;
        double xkr = in_re[k], xki = in_im[k];
        double xmr = in_re[km], xmi = -in_im[km];
        double er = 0.5*(xkr+xmr), ei = 0.5*(xki+xmi);
        double dr = 0.5*(xkr-xmr), di = 0.5*(xki-xmi);
        double wr = p->r2c_wr[k], wi = -p->r2c_wi[k];
        double odr = dr*wr - di*wi, odi = dr*wi + di*wr;
        zr[k] = er - odi; zi[k] = ei + odr;
    }
    cfft1d_batch(p, -1, 1, zr, zi, or_, oi, br, bi);
    double inv_n = 1.0 / (double)n;
    for (int k = 0; k < n; ++k) { x_out[2*k] = or_[k] * inv_n; x_out[2*k+1] = oi[k] * inv_n; }
}

typedef struct {
    int N, M, Nz, Nc;
    double nu_tilde;
    fft1d_plan *pM, *pN, *pNh;
    double *chi, *c_diag, *b_zoom;
    double *dealias, *KX, *KY, *KZ, *K2, *K2_safe;
    double *Kh_re, *Kh_im;
    /* Biot-Savart scratch */
    double *z_re, *z_im, *y_re, *y_im, *x_re, *x_im;
    /* Persistent thread-shared scratch up to C_batch=9 on N^3 */
    double *n3_phys9, *n3_hat9_re, *n3_hat9_im, *n3_tmp_re, *n3_tmp_im, *n3_tmp2_re, *n3_tmp2_im;
    double *n3_phys3_a, *n3_phys3_b, *n3_phys3_c, *n3_phys3_d;
    double *n3_hat3_a_re, *n3_hat3_a_im, *n3_hat3_b_re, *n3_hat3_b_im, *n3_hat3_c_re, *n3_hat3_c_im;
    /* RK4 trajectory buffers + stage cache */
    int max_stages;
    double *u_cache, *wc_cache;
    double *y_stage_re, *y_stage_im; /* (max_stages, 3, N*N*Nc) */
    double *rk_wh_re, *rk_wh_im, *rk_k1_re, *rk_k1_im, *rk_k2_re, *rk_k2_im, *rk_k3_re, *rk_k3_im, *rk_k4_re, *rk_k4_im, *rk_y_re, *rk_y_im;
    double *adj_gk_re, *adj_gk_im, *adj_gy1_re, *adj_gy1_im, *adj_gy2_re, *adj_gy2_im, *adj_gy3_re, *adj_gy3_im, *adj_gy4_re, *adj_gy4_im;
    double *Eh, *Ef;
} R3CPlan;

R3CPlan *r3_plan_create(
    int N, double nu_tilde,
    const double *chi, const double *c_diag, const double *b_zoom,
    const double *dealias, const double *KX, const double *KY, const double *KZ,
    const double *K2, const double *K2_safe,
    const double *Kh_re, const double *Kh_im
) {
    R3CPlan *p = (R3CPlan *)calloc(1, sizeof(R3CPlan));
    int M = 2 * N, Nz = N + 1, Nc = N / 2 + 1;
    p->N = N; p->M = M; p->Nz = Nz; p->Nc = Nc;
    p->nu_tilde = nu_tilde;
    p->pM = make_fft1d_plan(M);
    p->pN = make_fft1d_plan(N);
    p->pNh = make_fft1d_plan(N / 2);

    size_t n3 = (size_t)N * N * N;
    size_t nh3 = (size_t)N * N * Nc;
    size_t full_c = (size_t)3 * M * M * Nz;

    p->chi = (double *)malloc(n3 * sizeof(double)); memcpy(p->chi, chi, n3 * sizeof(double));
    p->c_diag = (double *)malloc(n3 * sizeof(double)); memcpy(p->c_diag, c_diag, n3 * sizeof(double));
    p->b_zoom = (double *)malloc((size_t)3 * n3 * sizeof(double)); memcpy(p->b_zoom, b_zoom, (size_t)3 * n3 * sizeof(double));

    p->dealias = (double *)malloc(nh3 * sizeof(double)); memcpy(p->dealias, dealias, nh3 * sizeof(double));
    p->KX = (double *)malloc(nh3 * sizeof(double)); memcpy(p->KX, KX, nh3 * sizeof(double));
    p->KY = (double *)malloc(nh3 * sizeof(double)); memcpy(p->KY, KY, nh3 * sizeof(double));
    p->KZ = (double *)malloc(nh3 * sizeof(double)); memcpy(p->KZ, KZ, nh3 * sizeof(double));
    p->K2 = (double *)malloc(nh3 * sizeof(double)); memcpy(p->K2, K2, nh3 * sizeof(double));
    p->K2_safe = (double *)malloc(nh3 * sizeof(double)); memcpy(p->K2_safe, K2_safe, nh3 * sizeof(double));

    p->Kh_re = (double *)malloc(full_c * sizeof(double)); memcpy(p->Kh_re, Kh_re, full_c * sizeof(double));
    p->Kh_im = (double *)malloc(full_c * sizeof(double)); memcpy(p->Kh_im, Kh_im, full_c * sizeof(double));

    p->z_re = (double *)malloc((size_t)3 * N * N * Nz * sizeof(double));
    p->z_im = (double *)malloc((size_t)3 * N * N * Nz * sizeof(double));
    p->y_re = (double *)malloc((size_t)3 * N * M * Nz * sizeof(double));
    p->y_im = (double *)malloc((size_t)3 * N * M * Nz * sizeof(double));
    p->x_re = (double *)malloc(full_c * sizeof(double));
    p->x_im = (double *)malloc(full_c * sizeof(double));

    p->n3_phys9 = (double *)malloc((size_t)9 * n3 * sizeof(double));
    p->n3_hat9_re = (double *)malloc((size_t)9 * nh3 * sizeof(double));
    p->n3_hat9_im = (double *)malloc((size_t)9 * nh3 * sizeof(double));
    p->n3_tmp_re = (double *)malloc((size_t)9 * nh3 * sizeof(double));
    p->n3_tmp_im = (double *)malloc((size_t)9 * nh3 * sizeof(double));
    p->n3_tmp2_re = (double *)malloc((size_t)9 * nh3 * sizeof(double));
    p->n3_tmp2_im = (double *)malloc((size_t)9 * nh3 * sizeof(double));

    p->n3_phys3_a = (double *)malloc((size_t)3 * n3 * sizeof(double));
    p->n3_phys3_b = (double *)malloc((size_t)3 * n3 * sizeof(double));
    p->n3_phys3_c = (double *)malloc((size_t)3 * n3 * sizeof(double));
    p->n3_phys3_d = (double *)malloc((size_t)3 * n3 * sizeof(double));

    p->n3_hat3_a_re = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->n3_hat3_a_im = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->n3_hat3_b_re = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->n3_hat3_b_im = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->n3_hat3_c_re = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->n3_hat3_c_im = (double *)malloc((size_t)3 * nh3 * sizeof(double));

    p->rk_wh_re = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->rk_wh_im = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->rk_k1_re = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->rk_k1_im = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->rk_k2_re = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->rk_k2_im = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->rk_k3_re = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->rk_k3_im = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->rk_k4_re = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->rk_k4_im = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->rk_y_re  = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->rk_y_im  = (double *)malloc((size_t)3 * nh3 * sizeof(double));

    p->adj_gk_re  = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->adj_gk_im  = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->adj_gy1_re = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->adj_gy1_im = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->adj_gy2_re = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->adj_gy2_im = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->adj_gy3_re = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->adj_gy3_im = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->adj_gy4_re = (double *)malloc((size_t)3 * nh3 * sizeof(double));
    p->adj_gy4_im = (double *)malloc((size_t)3 * nh3 * sizeof(double));

    p->Eh = (double *)malloc(nh3 * sizeof(double));
    p->Ef = (double *)malloc(nh3 * sizeof(double));
    return p;
}

void r3_plan_set_nu(R3CPlan *p, double nu_tilde) {
    p->nu_tilde = nu_tilde;
}

static void ensure_stage_cache(R3CPlan *p, int n_stages) {
    if (n_stages <= p->max_stages) return;
    size_t n3 = (size_t)p->N * p->N * p->N;
    size_t nh3 = (size_t)p->N * p->N * p->Nc;
    size_t n_ys = (size_t)5 * (size_t)((n_stages + 3) / 4);
    free(p->u_cache); free(p->wc_cache);
    free(p->y_stage_re); free(p->y_stage_im);
    p->u_cache = (double *)malloc((size_t)n_stages * 3 * n3 * sizeof(double));
    p->wc_cache = (double *)malloc((size_t)n_stages * 3 * n3 * sizeof(double));
    p->y_stage_re = (double *)malloc(n_ys * 3 * nh3 * sizeof(double));
    p->y_stage_im = (double *)malloc(n_ys * 3 * nh3 * sizeof(double));
    p->max_stages = n_stages;
}

void r3_plan_free(R3CPlan *p) {
    if (!p) return;
    free_fft1d_plan(p->pM); free_fft1d_plan(p->pN); free_fft1d_plan(p->pNh);
    free(p->chi); free(p->c_diag); free(p->b_zoom);
    free(p->dealias); free(p->KX); free(p->KY); free(p->KZ); free(p->K2); free(p->K2_safe);
    free(p->Kh_re); free(p->Kh_im);
    free(p->z_re); free(p->z_im); free(p->y_re); free(p->y_im); free(p->x_re); free(p->x_im);
    free(p->n3_phys9); free(p->n3_hat9_re); free(p->n3_hat9_im); free(p->n3_tmp_re); free(p->n3_tmp_im); free(p->n3_tmp2_re); free(p->n3_tmp2_im);
    free(p->n3_phys3_a); free(p->n3_phys3_b); free(p->n3_phys3_c); free(p->n3_phys3_d);
    free(p->n3_hat3_a_re); free(p->n3_hat3_a_im); free(p->n3_hat3_b_re); free(p->n3_hat3_b_im);
    free(p->n3_hat3_c_re); free(p->n3_hat3_c_im);
    free(p->rk_wh_re); free(p->rk_wh_im); free(p->rk_k1_re); free(p->rk_k1_im);
    free(p->rk_k2_re); free(p->rk_k2_im); free(p->rk_k3_re); free(p->rk_k3_im);
    free(p->rk_k4_re); free(p->rk_k4_im); free(p->rk_y_re); free(p->rk_y_im);
    free(p->adj_gk_re); free(p->adj_gk_im);
    free(p->adj_gy1_re); free(p->adj_gy1_im); free(p->adj_gy2_re); free(p->adj_gy2_im);
    free(p->adj_gy3_re); free(p->adj_gy3_im); free(p->adj_gy4_re); free(p->adj_gy4_im);
    free(p->Eh); free(p->Ef);
    free(p->u_cache); free(p->wc_cache); free(p->y_stage_re); free(p->y_stage_im);
    free(p);
}

/* 3D RFFT of C_batch fields of shape (C_batch, N, N, N) -> (C_batch, N, N, Nc) */
void rfftn_3d_batch_c(const R3CPlan *p, int C_batch, const double * restrict phys_in,
                      double * restrict out_re, double * restrict out_im,
                      double * restrict tmp_re, double * restrict tmp_im) {
    const int N = p->N, Nc = p->Nc;
    const size_t yz_sz = (size_t)N * Nc;

    #pragma omp parallel
    {
        double *b1 = (double *)malloc((size_t)N * Nc * sizeof(double));
        double *b2 = (double *)malloc((size_t)N * Nc * sizeof(double));
        double *b3 = (double *)malloc((size_t)N * Nc * sizeof(double));
        double *b4 = (double *)malloc((size_t)N * Nc * sizeof(double));
        double *b5 = (double *)malloc((size_t)N * Nc * sizeof(double));
        double *b6 = (double *)malloc((size_t)N * Nc * sizeof(double));

        /* Z R2C on N */
        #pragma omp for collapse(3) schedule(static)
        for (int c = 0; c < C_batch; ++c) {
            for (int ix = 0; ix < N; ++ix) {
                for (int iy = 0; iy < N; ++iy) {
                    const double *src = &phys_in[((size_t)c * N * N + (size_t)ix * N + iy) * N];
                    size_t dst_off = (((size_t)c * N + ix) * N + iy) * Nc;
                    rfft1d_even_scalar(p->pNh, src, &out_re[dst_off], &out_im[dst_off], b1, b2, b3, b4, b5, b6);
                }
            }
        }

        /* Y batched C2C (B = Nc) */
        #pragma omp for collapse(2) schedule(static)
        for (int c = 0; c < C_batch; ++c) {
            for (int ix = 0; ix < N; ++ix) {
                size_t off = ((size_t)c * N + ix) * yz_sz;
                cfft1d_batch(p->pN, +1, Nc, &out_re[off], &out_im[off], &tmp_re[off], &tmp_im[off], b3, b4);
            }
        }

        /* X batched C2C (B = Nc) */
        #pragma omp for collapse(2) schedule(static)
        for (int c = 0; c < C_batch; ++c) {
            for (int ky = 0; ky < N; ++ky) {
                for (int ix = 0; ix < N; ++ix) {
                    size_t s = (((size_t)c * N + ix) * N + ky) * Nc;
                    memcpy(&b1[ix * Nc], &tmp_re[s], Nc * sizeof(double));
                    memcpy(&b2[ix * Nc], &tmp_im[s], Nc * sizeof(double));
                }
                cfft1d_batch(p->pN, +1, Nc, b1, b2, b5, b6, b3, b4);
                for (int kx = 0; kx < N; ++kx) {
                    size_t d = (((size_t)c * N + kx) * N + ky) * Nc;
                    memcpy(&out_re[d], &b5[kx * Nc], Nc * sizeof(double));
                    memcpy(&out_im[d], &b6[kx * Nc], Nc * sizeof(double));
                }
            }
        }

        free(b1); free(b2); free(b3); free(b4); free(b5); free(b6);
    }
}

void irfftn_3d_batch_c(const R3CPlan *p, int C_batch, const double * restrict hat_re, const double * restrict hat_im,
                       double * restrict phys_out, double * restrict tmp_re, double * restrict tmp_im,
                       double * restrict tmp2_re, double * restrict tmp2_im) {
    const int N = p->N, Nc = p->Nc;
    const size_t yz_sz = (size_t)N * Nc;
    const double inv_N = 1.0 / (double)N;

    #pragma omp parallel
    {
        double *b1 = (double *)malloc((size_t)N * Nc * sizeof(double));
        double *b2 = (double *)malloc((size_t)N * Nc * sizeof(double));
        double *b3 = (double *)malloc((size_t)N * Nc * sizeof(double));
        double *b4 = (double *)malloc((size_t)N * Nc * sizeof(double));
        double *b5 = (double *)malloc((size_t)N * Nc * sizeof(double));
        double *b6 = (double *)malloc((size_t)N * Nc * sizeof(double));

        /* X batched IC2C */
        #pragma omp for collapse(2) schedule(static)
        for (int c = 0; c < C_batch; ++c) {
            for (int ky = 0; ky < N; ++ky) {
                for (int kx = 0; kx < N; ++kx) {
                    size_t s = (((size_t)c * N + kx) * N + ky) * Nc;
                    memcpy(&b1[kx * Nc], &hat_re[s], Nc * sizeof(double));
                    memcpy(&b2[kx * Nc], &hat_im[s], Nc * sizeof(double));
                }
                cfft1d_batch(p->pN, -1, Nc, b1, b2, b5, b6, b3, b4);
                for (int ix = 0; ix < N; ++ix) {
                    size_t d = (((size_t)c * N + ix) * N + ky) * Nc;
                    for (int v = 0; v < Nc; ++v) {
                        tmp_re[d + v] = b5[ix * Nc + v] * inv_N;
                        tmp_im[d + v] = b6[ix * Nc + v] * inv_N;
                    }
                }
            }
        }

        /* Y batched IC2C */
        #pragma omp for collapse(2) schedule(static)
        for (int c = 0; c < C_batch; ++c) {
            for (int ix = 0; ix < N; ++ix) {
                size_t off = ((size_t)c * N + ix) * yz_sz;
                cfft1d_batch(p->pN, -1, Nc, &tmp_re[off], &tmp_im[off], &tmp2_re[off], &tmp2_im[off], b3, b4);
                for (size_t v = 0; v < yz_sz; ++v) {
                    tmp2_re[off + v] *= inv_N;
                    tmp2_im[off + v] *= inv_N;
                }
            }
        }

        /* Z C2R */
        #pragma omp for collapse(3) schedule(static)
        for (int c = 0; c < C_batch; ++c) {
            for (int ix = 0; ix < N; ++ix) {
                for (int iy = 0; iy < N; ++iy) {
                    size_t s_off = (((size_t)c * N + ix) * N + iy) * Nc;
                    double *dst = &phys_out[((size_t)c * N * N + (size_t)ix * N + iy) * N];
                    irfft1d_even_scalar(p->pNh, &tmp2_re[s_off], &tmp2_im[s_off], dst, b1, b2, b3, b4, b5, b6);
                }
            }
        }

        free(b1); free(b2); free(b3); free(b4); free(b5); free(b6);
    }
}

void bs_r3_sym_c(const R3CPlan *p, const double * restrict v_in, double * restrict u_out) {
    const int N = p->N, M = p->M, Nz = p->Nz;
    const size_t yz_sz = (size_t)M * Nz;
    const size_t n_yz = (size_t)N * Nz;
    const size_t stride_c = (size_t)M * yz_sz;
    const double inv_M = 1.0 / (double)M;

    #pragma omp parallel
    {
        double *b1 = (double *)malloc((size_t)M * Nz * sizeof(double));
        double *b2 = (double *)malloc((size_t)M * Nz * sizeof(double));
        double *b3 = (double *)malloc((size_t)M * Nz * sizeof(double));
        double *b4 = (double *)malloc((size_t)M * Nz * sizeof(double));
        double *b5 = (double *)malloc((size_t)M * Nz * sizeof(double));
        double *b6 = (double *)malloc((size_t)M * Nz * sizeof(double));
        double *xr = (double *)calloc((size_t)M, sizeof(double));

        #pragma omp for collapse(3) schedule(static)
        for (int c = 0; c < 3; ++c) {
            for (int ix = 0; ix < N; ++ix) {
                for (int iy = 0; iy < N; ++iy) {
                    const double *src = &v_in[((size_t)c * N * N + (size_t)ix * N + iy) * N];
                    const double *cp  = &p->chi[((size_t)ix * N + iy) * N];
                    for (int iz = 0; iz < N; ++iz) xr[iz] = src[iz] * cp[iz];
                    for (int iz = N; iz < M; ++iz) xr[iz] = 0.0;
                    size_t dst_off = (((size_t)c * N + ix) * N + iy) * Nz;
                    rfft1d_even_scalar(p->pN, xr, &p->z_re[dst_off], &p->z_im[dst_off], b1, b2, b3, b4, b5, b6);
                }
            }
        }

        #pragma omp for collapse(2) schedule(static)
        for (int c = 0; c < 3; ++c) {
            for (int ix = 0; ix < N; ++ix) {
                size_t s_off = ((size_t)c * N + ix) * n_yz;
                memcpy(b1, &p->z_re[s_off], n_yz * sizeof(double));
                memcpy(b2, &p->z_im[s_off], n_yz * sizeof(double));
                memset(b1 + n_yz, 0, n_yz * sizeof(double));
                memset(b2 + n_yz, 0, n_yz * sizeof(double));
                size_t d_off = ((size_t)c * N + ix) * yz_sz;
                cfft1d_batch(p->pM, +1, Nz, b1, b2, &p->y_re[d_off], &p->y_im[d_off], b3, b4);
            }
        }

        #pragma omp for collapse(2) schedule(static)
        for (int c = 0; c < 3; ++c) {
            for (int ky = 0; ky < M; ++ky) {
                for (int ix = 0; ix < N; ++ix) {
                    size_t s = (((size_t)c * N + ix) * M + ky) * Nz;
                    memcpy(&b1[ix * Nz], &p->y_re[s], Nz * sizeof(double));
                    memcpy(&b2[ix * Nz], &p->y_im[s], Nz * sizeof(double));
                }
                memset(&b1[N * Nz], 0, (size_t)N * Nz * sizeof(double));
                memset(&b2[N * Nz], 0, (size_t)N * Nz * sizeof(double));
                cfft1d_batch(p->pM, +1, Nz, b1, b2, b5, b6, b3, b4);
                for (int kx = 0; kx < M; ++kx) {
                    size_t d = (((size_t)c * M + kx) * M + ky) * Nz;
                    memcpy(&p->x_re[d], &b5[kx * Nz], Nz * sizeof(double));
                    memcpy(&p->x_im[d], &b6[kx * Nz], Nz * sizeof(double));
                }
            }
        }

        #pragma omp for schedule(static)
        for (size_t idx = 0; idx < stride_c; ++idx) {
            double k0r = p->Kh_re[idx],              k0i = p->Kh_im[idx];
            double k1r = p->Kh_re[stride_c + idx],   k1i = p->Kh_im[stride_c + idx];
            double k2r = p->Kh_re[2*stride_c + idx], k2i = p->Kh_im[2*stride_c + idx];
            double v0r = p->x_re[idx],              v0i = p->x_im[idx];
            double v1r = p->x_re[stride_c + idx],   v1i = p->x_im[stride_c + idx];
            double v2r = p->x_re[2*stride_c + idx], v2i = p->x_im[2*stride_c + idx];
            p->x_re[idx]              = (k1r*v2r - k1i*v2i) - (k2r*v1r - k2i*v1i);
            p->x_im[idx]              = (k1r*v2i + k1i*v2r) - (k2r*v1i + k2i*v1r);
            p->x_re[stride_c + idx]   = (k2r*v0r - k2i*v0i) - (k0r*v2r - k0i*v2i);
            p->x_im[stride_c + idx]   = (k2r*v0i + k2i*v0r) - (k0r*v2i + k0i*v2r);
            p->x_re[2*stride_c + idx] = (k0r*v1r - k0i*v1i) - (k1r*v0r - k1i*v0i);
            p->x_im[2*stride_c + idx] = (k0r*v1i + k0i*v1r) - (k1r*v0i + k1i*v0r);
        }

        #pragma omp for collapse(2) schedule(static)
        for (int c = 0; c < 3; ++c) {
            for (int ky = 0; ky < M; ++ky) {
                for (int kx = 0; kx < M; ++kx) {
                    size_t s = (((size_t)c * M + kx) * M + ky) * Nz;
                    memcpy(&b1[kx * Nz], &p->x_re[s], Nz * sizeof(double));
                    memcpy(&b2[kx * Nz], &p->x_im[s], Nz * sizeof(double));
                }
                cfft1d_batch(p->pM, -1, Nz, b1, b2, b5, b6, b3, b4);
                for (int ix = 0; ix < N; ++ix) {
                    size_t d = (((size_t)c * N + ix) * M + ky) * Nz;
                    for (int v = 0; v < Nz; ++v) {
                        p->y_re[d + v] = b5[ix * Nz + v] * inv_M;
                        p->y_im[d + v] = b6[ix * Nz + v] * inv_M;
                    }
                }
            }
        }

        #pragma omp for collapse(2) schedule(static)
        for (int c = 0; c < 3; ++c) {
            for (int ix = 0; ix < N; ++ix) {
                size_t s_off = ((size_t)c * N + ix) * yz_sz;
                cfft1d_batch(p->pM, -1, Nz, &p->y_re[s_off], &p->y_im[s_off], b5, b6, b3, b4);
                size_t d_off = ((size_t)c * N + ix) * n_yz;
                for (size_t v = 0; v < n_yz; ++v) {
                    p->z_re[d_off + v] = b5[v] * inv_M;
                    p->z_im[d_off + v] = b6[v] * inv_M;
                }
            }
        }

        #pragma omp for collapse(3) schedule(static)
        for (int c = 0; c < 3; ++c) {
            for (int ix = 0; ix < N; ++ix) {
                for (int iy = 0; iy < N; ++iy) {
                    size_t s_off = (((size_t)c * N + ix) * N + iy) * Nz;
                    irfft1d_even_scalar(p->pN, &p->z_re[s_off], &p->z_im[s_off], xr, b1, b2, b3, b4, b5, b6);
                    double *dst = &u_out[((size_t)c * N * N + (size_t)ix * N + iy) * N];
                    const double *cp = &p->chi[((size_t)ix * N + iy) * N];
                    for (int iz = 0; iz < N; ++iz) dst[iz] = xr[iz] * cp[iz];
                }
            }
        }

        free(b1); free(b2); free(b3); free(b4); free(b5); free(b6); free(xr);
    }
}

static void proj_div0_c(const R3CPlan *p, const double * restrict in_re, const double * restrict in_im,
                        double * restrict out_re, double * restrict out_im) {
    const size_t nh3 = (size_t)p->N * p->N * p->Nc;
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < nh3; ++i) {
        double da = p->dealias[i];
        double f0r = in_re[i] * da,           f0i = in_im[i] * da;
        double f1r = in_re[nh3 + i] * da,     f1i = in_im[nh3 + i] * da;
        double f2r = in_re[2*nh3 + i] * da,   f2i = in_im[2*nh3 + i] * da;
        double kx = p->KX[i], ky = p->KY[i], kz = p->KZ[i], invk2 = 1.0 / p->K2_safe[i];
        double kdr = (kx*f0r + ky*f1r + kz*f2r) * invk2;
        double kdi = (kx*f0i + ky*f1i + kz*f2i) * invk2;
        out_re[i]         = f0r - kx * kdr; out_im[i]         = f0i - kx * kdi;
        out_re[nh3 + i]   = f1r - ky * kdr; out_im[nh3 + i]   = f1i - ky * kdi;
        out_re[2*nh3 + i] = f2r - kz * kdr; out_im[2*nh3 + i] = f2i - kz * kdi;
    }
    out_re[0] = 0.0; out_im[0] = 0.0;
    out_re[nh3] = 0.0; out_im[nh3] = 0.0;
    out_re[2*nh3] = 0.0; out_im[2*nh3] = 0.0;
}

/* dskew_hat(fh_dealiased, f_phys) -> out_re/out_im (3, nh3), uses n3_hat9, n3_phys9, n3_tmp, n3_phys3_b */
static void dskew_hat_c(const R3CPlan *p, const double * restrict fh_re, const double * restrict fh_im,
                        const double * restrict f_phys, double * restrict out_re, double * restrict out_im) {
    const size_t n3 = (size_t)p->N * p->N * p->N;
    const size_t nh3 = (size_t)p->N * p->N * p->Nc;

    /* grad_f_h[j, c] = i * K[j] * fh[c] -> (9, nh3) */
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < nh3; ++i) {
        double kv[3] = { p->KX[i], p->KY[i], p->KZ[i] };
        for (int j = 0; j < 3; ++j) {
            for (int c = 0; c < 3; ++c) {
                size_t idx_c = (size_t)c * nh3 + i;
                size_t idx_9 = ((size_t)j * 3 + c) * nh3 + i;
                p->n3_hat9_re[idx_9] = -kv[j] * fh_im[idx_c];
                p->n3_hat9_im[idx_9] =  kv[j] * fh_re[idx_c];
            }
        }
    }
    irfftn_3d_batch_c(p, 9, p->n3_hat9_re, p->n3_hat9_im, p->n3_phys9, p->n3_tmp_re, p->n3_tmp_im, p->n3_tmp2_re, p->n3_tmp2_im);

    /* b_dot_grad -> n3_phys3_b, and bf -> n3_phys9 */
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < n3; ++i) {
        double b0 = p->b_zoom[i], b1 = p->b_zoom[n3 + i], b2 = p->b_zoom[2*n3 + i];
        for (int c = 0; c < 3; ++c) {
            double fc = f_phys[(size_t)c * n3 + i];
            double g0 = p->n3_phys9[(0*3 + c)*n3 + i];
            double g1 = p->n3_phys9[(1*3 + c)*n3 + i];
            double g2 = p->n3_phys9[(2*3 + c)*n3 + i];
            p->n3_phys3_b[(size_t)c * n3 + i] = b0 * g0 + b1 * g1 + b2 * g2;
            p->n3_phys9[(0*3 + c)*n3 + i] = b0 * fc;
            p->n3_phys9[(1*3 + c)*n3 + i] = b1 * fc;
            p->n3_phys9[(2*3 + c)*n3 + i] = b2 * fc;
        }
    }
    rfftn_3d_batch_c(p, 9, p->n3_phys9, p->n3_hat9_re, p->n3_hat9_im, p->n3_tmp_re, p->n3_tmp_im);
    rfftn_3d_batch_c(p, 3, p->n3_phys3_b, out_re, out_im, p->n3_tmp_re, p->n3_tmp_im);

    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < nh3; ++i) {
        double da = p->dealias[i];
        double kx = p->KX[i], ky = p->KY[i], kz = p->KZ[i];
        for (int c = 0; c < 3; ++c) {
            size_t ic = (size_t)c * nh3 + i;
            size_t i0 = (0*3 + (size_t)c)*nh3 + i, i1 = (1*3 + (size_t)c)*nh3 + i, i2 = (2*3 + (size_t)c)*nh3 + i;
            double div_r = -(kx*p->n3_hat9_im[i0] + ky*p->n3_hat9_im[i1] + kz*p->n3_hat9_im[i2]) * da;
            double div_i =  (kx*p->n3_hat9_re[i0] + ky*p->n3_hat9_re[i1] + kz*p->n3_hat9_re[i2]) * da;
            out_re[ic] = 0.5 * (out_re[ic] * da + div_r);
            out_im[ic] = 0.5 * (out_im[ic] * da + div_i);
        }
    }
}

void rhs_wh_cached_c(const R3CPlan *p, const double * restrict wh_re, const double * restrict wh_im,
                     double * restrict rhs_re, double * restrict rhs_im,
                     double * restrict u_out, double * restrict wc_out) {
    const size_t n3 = (size_t)p->N * p->N * p->N;
    const size_t nh3 = (size_t)p->N * p->N * p->Nc;

    proj_div0_c(p, wh_re, wh_im, p->n3_hat3_a_re, p->n3_hat3_a_im);
    irfftn_3d_batch_c(p, 3, p->n3_hat3_a_re, p->n3_hat3_a_im, p->n3_phys3_a,
                      p->n3_tmp_re, p->n3_tmp_im, p->n3_hat3_b_re, p->n3_hat3_b_im);

    /* dskew -> n3_hat3_b */
    dskew_hat_c(p, p->n3_hat3_a_re, p->n3_hat3_a_im, p->n3_phys3_a, p->n3_hat3_b_re, p->n3_hat3_b_im);

    /* c_diag * w -> n3_phys3_c -> rfft -> n3_hat3_c */
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < n3; ++i) {
        double cd = p->c_diag[i], ch = p->chi[i];
        double w0 = p->n3_phys3_a[i], w1 = p->n3_phys3_a[n3 + i], w2 = p->n3_phys3_a[2*n3 + i];
        p->n3_phys3_c[i]          = cd * w0;
        p->n3_phys3_c[n3 + i]     = cd * w1;
        p->n3_phys3_c[2*n3 + i]   = cd * w2;
        wc_out[i]                 = ch * w0;
        wc_out[n3 + i]            = ch * w1;
        wc_out[2*n3 + i]          = ch * w2;
    }
    rfftn_3d_batch_c(p, 3, p->n3_phys3_c, p->n3_hat3_c_re, p->n3_hat3_c_im, p->n3_tmp_re, p->n3_tmp_im);

    bs_r3_sym_c(p, p->n3_phys3_a, u_out);

    /* uxw -> n3_phys3_c -> rfft -> n3_hat3_a */
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < n3; ++i) {
        double u0 = u_out[i], u1 = u_out[n3 + i], u2 = u_out[2*n3 + i];
        double w0 = wc_out[i], w1 = wc_out[n3 + i], w2 = wc_out[2*n3 + i];
        p->n3_phys3_c[i]        = u1*w2 - u2*w1;
        p->n3_phys3_c[n3 + i]   = u2*w0 - u0*w2;
        p->n3_phys3_c[2*n3 + i] = u0*w1 - u1*w0;
    }
    rfftn_3d_batch_c(p, 3, p->n3_phys3_c, p->n3_hat3_a_re, p->n3_hat3_a_im, p->n3_tmp_re, p->n3_tmp_im);

    /* curl_hat(stretch) - c_diag_h - dskew_h -> proj_div0 */
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < nh3; ++i) {
        double da = p->dealias[i];
        double kx = p->KX[i], ky = p->KY[i], kz = p->KZ[i];
        double f0r = p->n3_hat3_a_re[i]*da,         f0i = p->n3_hat3_a_im[i]*da;
        double f1r = p->n3_hat3_a_re[nh3 + i]*da,   f1i = p->n3_hat3_a_im[nh3 + i]*da;
        double f2r = p->n3_hat3_a_re[2*nh3 + i]*da, f2i = p->n3_hat3_a_im[2*nh3 + i]*da;
        double s0r = -(ky*f2i - kz*f1i), s0i = (ky*f2r - kz*f1r);
        double s1r = -(kz*f0i - kx*f2i), s1i = (kz*f0r - kx*f2r);
        double s2r = -(kx*f1i - ky*f0i), s2i = (kx*f1r - ky*f0r);
        p->n3_hat3_a_re[i]         = s0r - p->n3_hat3_c_re[i]*da       - p->n3_hat3_b_re[i];
        p->n3_hat3_a_im[i]         = s0i - p->n3_hat3_c_im[i]*da       - p->n3_hat3_b_im[i];
        p->n3_hat3_a_re[nh3 + i]   = s1r - p->n3_hat3_c_re[nh3 + i]*da - p->n3_hat3_b_re[nh3 + i];
        p->n3_hat3_a_im[nh3 + i]   = s1i - p->n3_hat3_c_im[nh3 + i]*da - p->n3_hat3_b_im[nh3 + i];
        p->n3_hat3_a_re[2*nh3 + i] = s2r - p->n3_hat3_c_re[2*nh3+i]*da - p->n3_hat3_b_re[2*nh3+i];
        p->n3_hat3_a_im[2*nh3 + i] = s2i - p->n3_hat3_c_im[2*nh3+i]*da - p->n3_hat3_b_im[2*nh3+i];
    }
    proj_div0_c(p, p->n3_hat3_a_re, p->n3_hat3_a_im, rhs_re, rhs_im);
}

void rhs_tangent_c(const R3CPlan *p, const double * restrict dwh_re, const double * restrict dwh_im,
                   const double * restrict u_base, const double * restrict wc_base,
                   double * restrict drhs_re, double * restrict drhs_im) {
    const size_t n3 = (size_t)p->N * p->N * p->N;
    const size_t nh3 = (size_t)p->N * p->N * p->Nc;

    proj_div0_c(p, dwh_re, dwh_im, p->n3_hat3_a_re, p->n3_hat3_a_im);
    irfftn_3d_batch_c(p, 3, p->n3_hat3_a_re, p->n3_hat3_a_im, p->n3_phys3_a,
                      p->n3_tmp_re, p->n3_tmp_im, p->n3_hat3_b_re, p->n3_hat3_b_im);

    dskew_hat_c(p, p->n3_hat3_a_re, p->n3_hat3_a_im, p->n3_phys3_a, p->n3_hat3_b_re, p->n3_hat3_b_im);

    bs_r3_sym_c(p, p->n3_phys3_a, p->n3_phys3_d); /* du_r3 -> n3_phys3_d */

    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < n3; ++i) {
        double cd = p->c_diag[i], ch = p->chi[i];
        double dw0 = p->n3_phys3_a[i], dw1 = p->n3_phys3_a[n3 + i], dw2 = p->n3_phys3_a[2*n3 + i];
        double du0 = p->n3_phys3_d[i], du1 = p->n3_phys3_d[n3 + i], du2 = p->n3_phys3_d[2*n3 + i];
        double u0 = u_base[i], u1 = u_base[n3 + i], u2 = u_base[2*n3 + i];
        double wb0 = wc_base[i], wb1 = wc_base[n3 + i], wb2 = wc_base[2*n3 + i];
        double dwc0 = ch * dw0, dwc1 = ch * dw1, dwc2 = ch * dw2;
        p->n3_phys3_c[i]        = cd * dw0;
        p->n3_phys3_c[n3 + i]   = cd * dw1;
        p->n3_phys3_c[2*n3 + i] = cd * dw2;
        p->n3_phys3_b[i]        = (du1*wb2 - du2*wb1) + (u1*dwc2 - u2*dwc1);
        p->n3_phys3_b[n3 + i]   = (du2*wb0 - du0*wb2) + (u2*dwc0 - u0*dwc2);
        p->n3_phys3_b[2*n3 + i] = (du0*wb1 - du1*wb0) + (u0*dwc1 - u1*dwc0);
    }
    rfftn_3d_batch_c(p, 3, p->n3_phys3_c, p->n3_hat3_c_re, p->n3_hat3_c_im, p->n3_tmp_re, p->n3_tmp_im);
    rfftn_3d_batch_c(p, 3, p->n3_phys3_b, p->n3_hat3_a_re, p->n3_hat3_a_im, p->n3_tmp_re, p->n3_tmp_im);

    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < nh3; ++i) {
        double da = p->dealias[i];
        double kx = p->KX[i], ky = p->KY[i], kz = p->KZ[i];
        double f0r = p->n3_hat3_a_re[i]*da,         f0i = p->n3_hat3_a_im[i]*da;
        double f1r = p->n3_hat3_a_re[nh3 + i]*da,   f1i = p->n3_hat3_a_im[nh3 + i]*da;
        double f2r = p->n3_hat3_a_re[2*nh3 + i]*da, f2i = p->n3_hat3_a_im[2*nh3 + i]*da;
        double s0r = -(ky*f2i - kz*f1i), s0i = (ky*f2r - kz*f1r);
        double s1r = -(kz*f0i - kx*f2i), s1i = (kz*f0r - kx*f2r);
        double s2r = -(kx*f1i - ky*f0i), s2i = (kx*f1r - ky*f0r);
        p->n3_hat3_a_re[i]         = s0r - p->n3_hat3_c_re[i]*da       - p->n3_hat3_b_re[i];
        p->n3_hat3_a_im[i]         = s0i - p->n3_hat3_c_im[i]*da       - p->n3_hat3_b_im[i];
        p->n3_hat3_a_re[nh3 + i]   = s1r - p->n3_hat3_c_re[nh3 + i]*da - p->n3_hat3_b_re[nh3 + i];
        p->n3_hat3_a_im[nh3 + i]   = s1i - p->n3_hat3_c_im[nh3 + i]*da - p->n3_hat3_b_im[nh3 + i];
        p->n3_hat3_a_re[2*nh3 + i] = s2r - p->n3_hat3_c_re[2*nh3+i]*da - p->n3_hat3_b_re[2*nh3+i];
        p->n3_hat3_a_im[2*nh3 + i] = s2i - p->n3_hat3_c_im[2*nh3+i]*da - p->n3_hat3_b_im[2*nh3+i];
    }
    proj_div0_c(p, p->n3_hat3_a_re, p->n3_hat3_a_im, drhs_re, drhs_im);
}

/* Exact VJP of rhs_wh reusing (u_base, wc_base)! gh -> gy */
void rhs_wh_vjp_c(const R3CPlan *p, const double * restrict u_base, const double * restrict wc_base,
                  const double * restrict gh_re, const double * restrict gh_im,
                  double * restrict gy_re, double * restrict gy_im) {
    const size_t n3 = (size_t)p->N * p->N * p->N;
    const size_t nh3 = (size_t)p->N * p->N * p->Nc;

    proj_div0_c(p, gh_re, gh_im, p->n3_hat3_a_re, p->n3_hat3_a_im);
    irfftn_3d_batch_c(p, 3, p->n3_hat3_a_re, p->n3_hat3_a_im, p->n3_phys3_a,
                      p->n3_tmp_re, p->n3_tmp_im, p->n3_hat3_b_re, p->n3_hat3_b_im);

    /* +dskew_hat(gh_d, g_phys) -> n3_hat3_b */
    dskew_hat_c(p, p->n3_hat3_a_re, p->n3_hat3_a_im, p->n3_phys3_a, p->n3_hat3_b_re, p->n3_hat3_b_im);

    /* curl_hat(gh_d) -> n3_hat3_c -> irfft -> g_uxw (n3_phys3_b) */
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < nh3; ++i) {
        double kx = p->KX[i], ky = p->KY[i], kz = p->KZ[i];
        double f0r = p->n3_hat3_a_re[i],         f0i = p->n3_hat3_a_im[i];
        double f1r = p->n3_hat3_a_re[nh3 + i],   f1i = p->n3_hat3_a_im[nh3 + i];
        double f2r = p->n3_hat3_a_re[2*nh3 + i], f2i = p->n3_hat3_a_im[2*nh3 + i];
        p->n3_hat3_c_re[i]         = -(ky*f2i - kz*f1i); p->n3_hat3_c_im[i]         = (ky*f2r - kz*f1r);
        p->n3_hat3_c_re[nh3 + i]   = -(kz*f0i - kx*f2i); p->n3_hat3_c_im[nh3 + i]   = (kz*f0r - kx*f2r);
        p->n3_hat3_c_re[2*nh3 + i] = -(kx*f1i - ky*f0i); p->n3_hat3_c_im[2*nh3 + i] = (kx*f1r - ky*f0r);
    }
    irfftn_3d_batch_c(p, 3, p->n3_hat3_c_re, p->n3_hat3_c_im, p->n3_phys3_b,
                      p->n3_tmp_re, p->n3_tmp_im, p->n3_tmp2_re, p->n3_tmp2_im);

    /* g_u = wc_base x g_uxw -> n3_phys3_c; bs_r3_sym(g_u) -> n3_phys3_d */
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < n3; ++i) {
        double wb0 = wc_base[i], wb1 = wc_base[n3 + i], wb2 = wc_base[2*n3 + i];
        double g0 = p->n3_phys3_b[i], g1 = p->n3_phys3_b[n3 + i], g2 = p->n3_phys3_b[2*n3 + i];
        p->n3_phys3_c[i]        = wb1*g2 - wb2*g1;
        p->n3_phys3_c[n3 + i]   = wb2*g0 - wb0*g2;
        p->n3_phys3_c[2*n3 + i] = wb0*g1 - wb1*g0;
    }
    bs_r3_sym_c(p, p->n3_phys3_c, p->n3_phys3_d);

    /* g_phys_tot = -c_diag*g_phys - chi*(u_base x g_uxw) + g_w_bs -> n3_phys3_c */
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < n3; ++i) {
        double cd = p->c_diag[i], ch = p->chi[i];
        double gp0 = p->n3_phys3_a[i], gp1 = p->n3_phys3_a[n3 + i], gp2 = p->n3_phys3_a[2*n3 + i];
        double u0 = u_base[i], u1 = u_base[n3 + i], u2 = u_base[2*n3 + i];
        double gx0 = p->n3_phys3_b[i], gx1 = p->n3_phys3_b[n3 + i], gx2 = p->n3_phys3_b[2*n3 + i];
        double gw0 = -(u1*gx2 - u2*gx1), gw1 = -(u2*gx0 - u0*gx2), gw2 = -(u0*gx1 - u1*gx0);
        p->n3_phys3_c[i]        = -cd * gp0 + ch * gw0 + p->n3_phys3_d[i];
        p->n3_phys3_c[n3 + i]   = -cd * gp1 + ch * gw1 + p->n3_phys3_d[n3 + i];
        p->n3_phys3_c[2*n3 + i] = -cd * gp2 + ch * gw2 + p->n3_phys3_d[2*n3 + i];
    }
    rfftn_3d_batch_c(p, 3, p->n3_phys3_c, p->n3_hat3_a_re, p->n3_hat3_a_im, p->n3_tmp_re, p->n3_tmp_im);

    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < nh3; ++i) {
        double da = p->dealias[i];
        p->n3_hat3_a_re[i]         = p->n3_hat3_a_re[i]*da         + p->n3_hat3_b_re[i];
        p->n3_hat3_a_im[i]         = p->n3_hat3_a_im[i]*da         + p->n3_hat3_b_im[i];
        p->n3_hat3_a_re[nh3 + i]   = p->n3_hat3_a_re[nh3 + i]*da   + p->n3_hat3_b_re[nh3 + i];
        p->n3_hat3_a_im[nh3 + i]   = p->n3_hat3_a_im[nh3 + i]*da   + p->n3_hat3_b_im[nh3 + i];
        p->n3_hat3_a_re[2*nh3 + i] = p->n3_hat3_a_re[2*nh3 + i]*da + p->n3_hat3_b_re[2*nh3 + i];
        p->n3_hat3_a_im[2*nh3 + i] = p->n3_hat3_a_im[2*nh3 + i]*da + p->n3_hat3_b_im[2*nh3 + i];
    }
    proj_div0_c(p, p->n3_hat3_a_re, p->n3_hat3_a_im, gy_re, gy_im);
}

static void setup_exp(R3CPlan *p, double ds) {
    const size_t nh3 = (size_t)p->N * p->N * p->Nc;
    const double hds_nu = 0.5 * ds * p->nu_tilde;
    #pragma omp parallel for schedule(static)
    for (size_t i = 0; i < nh3; ++i) {
        double eh = exp(-hds_nu * p->K2[i]);
        p->Eh[i] = eh;
        p->Ef[i] = eh * eh;
    }
}

void evolve_comoving_c(R3CPlan *p, const double * restrict wh0_re, const double * restrict wh0_im,
                       double S_star, int nsteps, int save_cache,
                       double * restrict wh_end_re, double * restrict wh_end_im) {
    const size_t n3 = (size_t)p->N * p->N * p->N;
    const size_t nh3 = (size_t)p->N * p->N * p->Nc;
    const size_t len3_h = (size_t)3 * nh3;
    const size_t len3_p = (size_t)3 * n3;
    double ds = S_star / (double)nsteps;
    setup_exp(p, ds);

    if (save_cache) ensure_stage_cache(p, 4 * nsteps);

    double *uc_tmp = p->u_cache, *wcc_tmp = p->wc_cache;
    if (!save_cache && p->max_stages == 0) {
        ensure_stage_cache(p, 1);
        uc_tmp = p->u_cache; wcc_tmp = p->wc_cache;
    }

    proj_div0_c(p, wh0_re, wh0_im, p->rk_wh_re, p->rk_wh_im);

    for (int st = 0; st < nsteps; ++st) {
        size_t ys0 = save_cache ? (size_t)(5 * st) * len3_h : 0;
        if (save_cache) {
            memcpy(&p->y_stage_re[ys0], p->rk_wh_re, len3_h * sizeof(double));
            memcpy(&p->y_stage_im[ys0], p->rk_wh_im, len3_h * sizeof(double));
        }

        int s0 = save_cache ? (4 * st) : 0;
        rhs_wh_cached_c(p, p->rk_wh_re, p->rk_wh_im, p->rk_k1_re, p->rk_k1_im,
                        &p->u_cache[(size_t)s0 * len3_p], &p->wc_cache[(size_t)s0 * len3_p]);
        if (save_cache) {
            memcpy(&p->y_stage_re[ys0 + len3_h], p->rk_k1_re, len3_h * sizeof(double));
            memcpy(&p->y_stage_im[ys0 + len3_h], p->rk_k1_im, len3_h * sizeof(double));
        }
        #pragma omp parallel for schedule(static)
        for (size_t idx = 0; idx < len3_h; ++idx) {
            size_t i = idx % nh3;
            p->rk_k1_re[idx] *= ds; p->rk_k1_im[idx] *= ds;
            p->rk_y_re[idx] = p->Eh[i] * (p->rk_wh_re[idx] + 0.5 * p->rk_k1_re[idx]);
            p->rk_y_im[idx] = p->Eh[i] * (p->rk_wh_im[idx] + 0.5 * p->rk_k1_im[idx]);
        }

        int s1 = save_cache ? (4 * st + 1) : 0;
        rhs_wh_cached_c(p, p->rk_y_re, p->rk_y_im, p->rk_k2_re, p->rk_k2_im,
                        &p->u_cache[(size_t)s1 * len3_p], &p->wc_cache[(size_t)s1 * len3_p]);
        if (save_cache) {
            memcpy(&p->y_stage_re[ys0 + 2*len3_h], p->rk_k2_re, len3_h * sizeof(double));
            memcpy(&p->y_stage_im[ys0 + 2*len3_h], p->rk_k2_im, len3_h * sizeof(double));
        }
        #pragma omp parallel for schedule(static)
        for (size_t idx = 0; idx < len3_h; ++idx) {
            size_t i = idx % nh3;
            p->rk_k2_re[idx] *= ds; p->rk_k2_im[idx] *= ds;
            p->rk_y_re[idx] = p->Eh[i] * p->rk_wh_re[idx] + 0.5 * p->rk_k2_re[idx];
            p->rk_y_im[idx] = p->Eh[i] * p->rk_wh_im[idx] + 0.5 * p->rk_k2_im[idx];
        }

        int s2 = save_cache ? (4 * st + 2) : 0;
        rhs_wh_cached_c(p, p->rk_y_re, p->rk_y_im, p->rk_k3_re, p->rk_k3_im,
                        &p->u_cache[(size_t)s2 * len3_p], &p->wc_cache[(size_t)s2 * len3_p]);
        if (save_cache) {
            memcpy(&p->y_stage_re[ys0 + 3*len3_h], p->rk_k3_re, len3_h * sizeof(double));
            memcpy(&p->y_stage_im[ys0 + 3*len3_h], p->rk_k3_im, len3_h * sizeof(double));
        }
        #pragma omp parallel for schedule(static)
        for (size_t idx = 0; idx < len3_h; ++idx) {
            size_t i = idx % nh3;
            p->rk_k3_re[idx] *= ds; p->rk_k3_im[idx] *= ds;
            p->rk_y_re[idx] = p->Ef[i] * p->rk_wh_re[idx] + p->Eh[i] * p->rk_k3_re[idx];
            p->rk_y_im[idx] = p->Ef[i] * p->rk_wh_im[idx] + p->Eh[i] * p->rk_k3_im[idx];
        }

        int s3_idx = save_cache ? (4 * st + 3) : 0;
        rhs_wh_cached_c(p, p->rk_y_re, p->rk_y_im, p->rk_k4_re, p->rk_k4_im,
                        &p->u_cache[(size_t)s3_idx * len3_p], &p->wc_cache[(size_t)s3_idx * len3_p]);
        if (save_cache) {
            memcpy(&p->y_stage_re[ys0 + 4*len3_h], p->rk_k4_re, len3_h * sizeof(double));
            memcpy(&p->y_stage_im[ys0 + 4*len3_h], p->rk_k4_im, len3_h * sizeof(double));
        }
        #pragma omp parallel for schedule(static)
        for (size_t idx = 0; idx < len3_h; ++idx) {
            size_t i = idx % nh3;
            double eh = p->Eh[i], ef = p->Ef[i];
            double k4r = ds * p->rk_k4_re[idx], k4i = ds * p->rk_k4_im[idx];
            p->rk_wh_re[idx] = ef * p->rk_wh_re[idx] + (ef * p->rk_k1_re[idx] + 2.0 * eh * (p->rk_k2_re[idx] + p->rk_k3_re[idx]) + k4r) / 6.0;
            p->rk_wh_im[idx] = ef * p->rk_wh_im[idx] + (ef * p->rk_k1_im[idx] + 2.0 * eh * (p->rk_k2_im[idx] + p->rk_k3_im[idx]) + k4i) / 6.0;
        }
    }
    (void)uc_tmp; (void)wcc_tmp;
    memcpy(wh_end_re, p->rk_wh_re, len3_h * sizeof(double));
    memcpy(wh_end_im, p->rk_wh_im, len3_h * sizeof(double));
}

void apply_tlm_c(R3CPlan *p, const double * restrict dwh0_re, const double * restrict dwh0_im,
                 double S_star, int nsteps, double * restrict dwh_end_re, double * restrict dwh_end_im) {
    const size_t n3 = (size_t)p->N * p->N * p->N;
    const size_t nh3 = (size_t)p->N * p->N * p->Nc;
    const size_t len3_h = (size_t)3 * nh3;
    const size_t len3_p = (size_t)3 * n3;
    double ds = S_star / (double)nsteps;
    setup_exp(p, ds);

    proj_div0_c(p, dwh0_re, dwh0_im, p->rk_wh_re, p->rk_wh_im);

    for (int st = 0; st < nsteps; ++st) {
        size_t o1 = (size_t)(4 * st) * len3_p;
        rhs_tangent_c(p, p->rk_wh_re, p->rk_wh_im, &p->u_cache[o1], &p->wc_cache[o1], p->rk_k1_re, p->rk_k1_im);
        #pragma omp parallel for schedule(static)
        for (size_t idx = 0; idx < len3_h; ++idx) {
            size_t i = idx % nh3;
            p->rk_k1_re[idx] *= ds; p->rk_k1_im[idx] *= ds;
            p->rk_y_re[idx] = p->Eh[i] * (p->rk_wh_re[idx] + 0.5 * p->rk_k1_re[idx]);
            p->rk_y_im[idx] = p->Eh[i] * (p->rk_wh_im[idx] + 0.5 * p->rk_k1_im[idx]);
        }

        size_t o2 = (size_t)(4 * st + 1) * len3_p;
        rhs_tangent_c(p, p->rk_y_re, p->rk_y_im, &p->u_cache[o2], &p->wc_cache[o2], p->rk_k2_re, p->rk_k2_im);
        #pragma omp parallel for schedule(static)
        for (size_t idx = 0; idx < len3_h; ++idx) {
            size_t i = idx % nh3;
            p->rk_k2_re[idx] *= ds; p->rk_k2_im[idx] *= ds;
            p->rk_y_re[idx] = p->Eh[i] * p->rk_wh_re[idx] + 0.5 * p->rk_k2_re[idx];
            p->rk_y_im[idx] = p->Eh[i] * p->rk_wh_im[idx] + 0.5 * p->rk_k2_im[idx];
        }

        size_t o3 = (size_t)(4 * st + 2) * len3_p;
        rhs_tangent_c(p, p->rk_y_re, p->rk_y_im, &p->u_cache[o3], &p->wc_cache[o3], p->rk_k3_re, p->rk_k3_im);
        #pragma omp parallel for schedule(static)
        for (size_t idx = 0; idx < len3_h; ++idx) {
            size_t i = idx % nh3;
            p->rk_k3_re[idx] *= ds; p->rk_k3_im[idx] *= ds;
            p->rk_y_re[idx] = p->Ef[i] * p->rk_wh_re[idx] + p->Eh[i] * p->rk_k3_re[idx];
            p->rk_y_im[idx] = p->Ef[i] * p->rk_wh_im[idx] + p->Eh[i] * p->rk_k3_im[idx];
        }

        size_t o4 = (size_t)(4 * st + 3) * len3_p;
        rhs_tangent_c(p, p->rk_y_re, p->rk_y_im, &p->u_cache[o4], &p->wc_cache[o4], p->rk_k4_re, p->rk_k4_im);
        #pragma omp parallel for schedule(static)
        for (size_t idx = 0; idx < len3_h; ++idx) {
            size_t i = idx % nh3;
            double eh = p->Eh[i], ef = p->Ef[i];
            double k4r = ds * p->rk_k4_re[idx], k4i = ds * p->rk_k4_im[idx];
            p->rk_wh_re[idx] = ef * p->rk_wh_re[idx] + (ef * p->rk_k1_re[idx] + 2.0 * eh * (p->rk_k2_re[idx] + p->rk_k3_re[idx]) + k4r) / 6.0;
            p->rk_wh_im[idx] = ef * p->rk_wh_im[idx] + (ef * p->rk_k1_im[idx] + 2.0 * eh * (p->rk_k2_im[idx] + p->rk_k3_im[idx]) + k4i) / 6.0;
        }
    }
    memcpy(dwh_end_re, p->rk_wh_re, len3_h * sizeof(double));
    memcpy(dwh_end_im, p->rk_wh_im, len3_h * sizeof(double));
}

void apply_adjoint_with_dS_c(R3CPlan *p, const double * restrict gh_end_re, const double * restrict gh_end_im,
                             double S_star, int nsteps, double * restrict gh0_re, double * restrict gh0_im,
                             double *g_S_out) {
    const size_t n3 = (size_t)p->N * p->N * p->N;
    const size_t nh3 = (size_t)p->N * p->N * p->Nc;
    const size_t len3_h = (size_t)3 * nh3;
    const size_t len3_p = (size_t)3 * n3;
    const int Nc = p->Nc;
    const double inv_n6 = 1.0 / ((double)n3 * (double)n3);
    double ds = S_star / (double)nsteps;
    setup_exp(p, ds);

    proj_div0_c(p, gh_end_re, gh_end_im, p->rk_wh_re, p->rk_wh_im);
    double acc_dS = 0.0;

    for (int st = nsteps - 1; st >= 0; --st) {
        size_t o4 = (size_t)(4 * st + 3) * len3_p;
        #pragma omp parallel for schedule(static)
        for (size_t idx = 0; idx < len3_h; ++idx) {
            p->adj_gk_re[idx] = (ds / 6.0) * p->rk_wh_re[idx];
            p->adj_gk_im[idx] = (ds / 6.0) * p->rk_wh_im[idx];
        }
        rhs_wh_vjp_c(p, &p->u_cache[o4], &p->wc_cache[o4], p->adj_gk_re, p->adj_gk_im, p->adj_gy4_re, p->adj_gy4_im);

        size_t o3 = (size_t)(4 * st + 2) * len3_p;
        #pragma omp parallel for schedule(static)
        for (size_t idx = 0; idx < len3_h; ++idx) {
            size_t i = idx % nh3;
            double eh = p->Eh[i];
            p->adj_gk_re[idx] = ds * ((1.0 / 3.0) * eh * p->rk_wh_re[idx] + eh * p->adj_gy4_re[idx]);
            p->adj_gk_im[idx] = ds * ((1.0 / 3.0) * eh * p->rk_wh_im[idx] + eh * p->adj_gy4_im[idx]);
        }
        rhs_wh_vjp_c(p, &p->u_cache[o3], &p->wc_cache[o3], p->adj_gk_re, p->adj_gk_im, p->adj_gy3_re, p->adj_gy3_im);

        size_t o2 = (size_t)(4 * st + 1) * len3_p;
        #pragma omp parallel for schedule(static)
        for (size_t idx = 0; idx < len3_h; ++idx) {
            size_t i = idx % nh3;
            double eh = p->Eh[i];
            p->adj_gk_re[idx] = ds * ((1.0 / 3.0) * eh * p->rk_wh_re[idx] + 0.5 * p->adj_gy3_re[idx]);
            p->adj_gk_im[idx] = ds * ((1.0 / 3.0) * eh * p->rk_wh_im[idx] + 0.5 * p->adj_gy3_im[idx]);
        }
        rhs_wh_vjp_c(p, &p->u_cache[o2], &p->wc_cache[o2], p->adj_gk_re, p->adj_gk_im, p->adj_gy2_re, p->adj_gy2_im);

        size_t o1 = (size_t)(4 * st) * len3_p;
        #pragma omp parallel for schedule(static)
        for (size_t idx = 0; idx < len3_h; ++idx) {
            size_t i = idx % nh3;
            double eh = p->Eh[i], ef = p->Ef[i];
            p->adj_gk_re[idx] = ds * ((1.0 / 6.0) * ef * p->rk_wh_re[idx] + 0.5 * eh * p->adj_gy2_re[idx]);
            p->adj_gk_im[idx] = ds * ((1.0 / 6.0) * ef * p->rk_wh_im[idx] + 0.5 * eh * p->adj_gy2_im[idx]);
        }
        rhs_wh_vjp_c(p, &p->u_cache[o1], &p->wc_cache[o1], p->adj_gk_re, p->adj_gk_im, p->adj_gy1_re, p->adj_gy1_im);

        if (g_S_out != NULL) {
            const size_t ys0 = (size_t)(5 * st) * len3_h;
            const double *y1_r = &p->y_stage_re[ys0],             *y1_i = &p->y_stage_im[ys0];
            const double *r1_r = &p->y_stage_re[ys0 + len3_h],    *r1_i = &p->y_stage_im[ys0 + len3_h];
            const double *r2_r = &p->y_stage_re[ys0 + 2*len3_h],  *r2_i = &p->y_stage_im[ys0 + 2*len3_h];
            const double *r3_r = &p->y_stage_re[ys0 + 3*len3_h],  *r3_i = &p->y_stage_im[ys0 + 3*len3_h];
            const double *r4_r = &p->y_stage_re[ys0 + 4*len3_h],  *r4_i = &p->y_stage_im[ys0 + 4*len3_h];
            double step_acc = 0.0;
            #pragma omp parallel for reduction(+:step_acc) schedule(static)
            for (size_t idx = 0; idx < len3_h; ++idx) {
                size_t i = idx % nh3;
                int kz = (int)(i % (size_t)Nc);
                double mult = (kz == 0 || kz == Nc - 1) ? 1.0 : 2.0;
                double anu = p->nu_tilde * p->K2[i];
                double eh = p->Eh[i], ef = p->Ef[i];
                double f1 = ef * (1.0 - ds * anu);
                double h1 = eh * (1.0 - 0.5 * ds * anu);

                double dwn_r = -anu * ef * y1_r[idx] + (f1 * r1_r[idx] + 2.0 * h1 * (r2_r[idx] + r3_r[idx]) + r4_r[idx]) / 6.0;
                double dwn_i = -anu * ef * y1_i[idx] + (f1 * r1_i[idx] + 2.0 * h1 * (r2_i[idx] + r3_i[idx]) + r4_i[idx]) / 6.0;
                double dy4_r = -anu * ef * y1_r[idx] + h1 * r3_r[idx];
                double dy4_i = -anu * ef * y1_i[idx] + h1 * r3_i[idx];
                double dy3_r = -0.5 * anu * eh * y1_r[idx] + 0.5 * r2_r[idx];
                double dy3_i = -0.5 * anu * eh * y1_i[idx] + 0.5 * r2_i[idx];
                double dy2_r = -0.5 * anu * eh * y1_r[idx] + 0.5 * h1 * r1_r[idx];
                double dy2_i = -0.5 * anu * eh * y1_i[idx] + 0.5 * h1 * r1_i[idx];

                double dot = (p->rk_wh_re[idx] * dwn_r + p->rk_wh_im[idx] * dwn_i)
                           + (p->adj_gy4_re[idx] * dy4_r + p->adj_gy4_im[idx] * dy4_i)
                           + (p->adj_gy3_re[idx] * dy3_r + p->adj_gy3_im[idx] * dy3_i)
                           + (p->adj_gy2_re[idx] * dy2_r + p->adj_gy2_im[idx] * dy2_i);
                step_acc += mult * dot;
            }
            acc_dS += step_acc * inv_n6;
        }

        #pragma omp parallel for schedule(static)
        for (size_t idx = 0; idx < len3_h; ++idx) {
            size_t i = idx % nh3;
            double eh = p->Eh[i], ef = p->Ef[i];
            p->rk_y_re[idx] = ef * p->rk_wh_re[idx] + ef * p->adj_gy4_re[idx] + eh * p->adj_gy3_re[idx] + eh * p->adj_gy2_re[idx] + p->adj_gy1_re[idx];
            p->rk_y_im[idx] = ef * p->rk_wh_im[idx] + ef * p->adj_gy4_im[idx] + eh * p->adj_gy3_im[idx] + eh * p->adj_gy2_im[idx] + p->adj_gy1_im[idx];
        }
        proj_div0_c(p, p->rk_y_re, p->rk_y_im, p->rk_wh_re, p->rk_wh_im);
    }
    if (g_S_out != NULL) {
        *g_S_out = acc_dS / (double)nsteps;
    }
    memcpy(gh0_re, p->rk_wh_re, len3_h * sizeof(double));
    memcpy(gh0_im, p->rk_wh_im, len3_h * sizeof(double));
}

void apply_adjoint_c(R3CPlan *p, const double * restrict gh_end_re, const double * restrict gh_end_im,
                     double S_star, int nsteps, double * restrict gh0_re, double * restrict gh0_im) {
    apply_adjoint_with_dS_c(p, gh_end_re, gh_end_im, S_star, nsteps, gh0_re, gh0_im, NULL);
}
