#include <math.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

/*
 * Fast float64 point Newton helper for Stage W generalized symmetry bases.
 * Used STRICTLY for rapid candidate Newton/continuation root finding (bar_a, predictors);
 * ALL rigorous infinite-dimensional CAP certification uses audited ZERO-BLAS intervals
 * in libiv_kernels.so (`eval_linear_ops_iv_c`, `eval_Q_bilinear_iv_c`, etc.) and 150-bit mpmath.iv!
 */
void eval_A11_fp_c(
    int d, int M_k, int N_box, int Sxy, int Sz, int zero_idx, int add_identity,
    const double *P_arr, const int *P_f_base,
    const double *K_box, const double *K2_box_pos,
    const int *orb_off, const int *orb_k2, const int *orb_m, const int *orb_q,
    const double *orb_clo, const double *orb_chi,
    const double *B_fp, double *A11_out
) {
    double *B_nz = (double *)malloc((size_t)M_k * 3 * sizeof(double));
    double *P_nz_flt = (double *)malloc((size_t)M_k * 3 * sizeof(double));
    int *P_nz_base = (int *)malloc((size_t)M_k * sizeof(int));
    double *wG = (double *)calloc((size_t)N_box * 3, sizeof(double));
    double *wH = (double *)calloc((size_t)N_box * 3, sizeof(double));
    unsigned char *touched = (unsigned char *)calloc((size_t)N_box, 1);
    int *box_nz = (int *)malloc((size_t)N_box * sizeof(int));

    int n_nz = 0;
    for (int m = 0; m < M_k; ++m) {
        double b0 = B_fp[3*m], b1 = B_fp[3*m+1], b2 = B_fp[3*m+2];
        if (b0 != 0.0 || b1 != 0.0 || b2 != 0.0) {
            B_nz[3*n_nz] = b0; B_nz[3*n_nz+1] = b1; B_nz[3*n_nz+2] = b2;
            P_nz_flt[3*n_nz] = P_arr[3*m]; P_nz_flt[3*n_nz+1] = P_arr[3*m+1]; P_nz_flt[3*n_nz+2] = P_arr[3*m+2];
            P_nz_base[n_nz] = P_f_base[m];
            ++n_nz;
        }
    }

    for (int i = 0; i < d * d; ++i) A11_out[i] = 0.0;
    if (add_identity) {
        for (int i = 0; i < d; ++i) A11_out[i * d + i] = 1.0;
    }

    for (int j = 0; j < d; ++j) {
        int off0 = orb_off[j], off1 = orb_off[j + 1];
        int n_b = 0;
        for (int s = off0; s < off1; ++s) {
            int q0 = orb_q[3*s], q1 = orb_q[3*s+1], q2 = orb_q[3*s+2];
            double qf0 = (double)q0, qf1 = (double)q1, qf2 = (double)q2;
            double c0 = 0.5 * (orb_clo[3*s] + orb_chi[3*s]);
            double c1 = 0.5 * (orb_clo[3*s+1] + orb_chi[3*s+1]);
            double c2 = 0.5 * (orb_clo[3*s+2] + orb_chi[3*s+2]);
            int dq_flat = (q0 * Sxy + q1) * Sz + (q2 / 2);
            for (int nz = 0; nz < n_nz; ++nz) {
                int out_f = P_nz_base[nz] + dq_flat;
                if (out_f == zero_idx) continue;
                if (!touched[out_f]) {
                    touched[out_f] = 1;
                    box_nz[n_b++] = out_f;
                }
                double bp_q = B_nz[3*nz]*qf0 + B_nz[3*nz+1]*qf1 + B_nz[3*nz+2]*qf2;
                double c_p = P_nz_flt[3*nz]*c0 + P_nz_flt[3*nz+1]*c1 + P_nz_flt[3*nz+2]*c2;
                wG[3*out_f]   -= bp_q * c0 + c_p * B_nz[3*nz];
                wG[3*out_f+1] -= bp_q * c1 + c_p * B_nz[3*nz+1];
                wG[3*out_f+2] -= bp_q * c2 + c_p * B_nz[3*nz+2];
            }
        }
        for (int t = 0; t < n_b; ++t) {
            int fi = box_nz[t];
            double kx = K_box[3*fi], ky = K_box[3*fi+1], kz = K_box[3*fi+2];
            double k2 = K2_box_pos[fi];
            double gx = wG[3*fi], gy = wG[3*fi+1], gz = wG[3*fi+2];
            double kdg = (kx*gx + ky*gy + kz*gz) / k2;
            wH[3*fi]   = (gx - kx*kdg) / k2;
            wH[3*fi+1] = (gy - ky*kdg) / k2;
            wH[3*fi+2] = (gz - kz*kdg) / k2;
            wG[3*fi] = wG[3*fi+1] = wG[3*fi+2] = 0.0;
        }
        for (int i = 0; i < d; ++i) {
            int i0 = orb_off[i], i1 = orb_off[i + 1];
            double k2_i = (double)orb_k2[i];
            double acc = 0.0;
            for (int s = i0; s < i1; ++s) {
                int fi = P_f_base[orb_m[s]];
                if (!touched[fi]) continue;
                double c0 = 0.5 * (orb_clo[3*s] + orb_chi[3*s]);
                double c1 = 0.5 * (orb_clo[3*s+1] + orb_chi[3*s+1]);
                double c2 = 0.5 * (orb_clo[3*s+2] + orb_chi[3*s+2]);
                acc += k2_i * (wH[3*fi]*c0 + wH[3*fi+1]*c1 + wH[3*fi+2]*c2);
            }
            A11_out[i * d + j] += acc;
        }
        for (int t = 0; t < n_b; ++t) {
            int fi = box_nz[t];
            wH[3*fi] = wH[3*fi+1] = wH[3*fi+2] = 0.0;
            touched[fi] = 0;
        }
    }

    free(B_nz); free(P_nz_flt); free(P_nz_base);
    free(wG); free(wH); free(touched); free(box_nz);
}
