r"""
stage_v_continuous_branch_and_stability_cap.py
==============================================
STAGE V (v6.0): RIGOROUS INFINITE-DIMENSIONAL CONTINUOUS-BRANCH &
INFINITE-DIMENSIONAL LYAPUNOV STABILITY COMPUTER-ASSISTED PROOF (CAP)
FOR THE FORCED 3D INCOMPRESSIBLE NAVIER-STOKES EQUATIONS ON T^3

Author: Mus'ab Banat (ORCID: 0000-0001-9132-3849)
Companion Lean 4 Library: NsRelayProofs/Basic.lean (Pillar 14 & Pillar 15, Theorems 36-45)

WHAT THIS SCRIPT RIGOROUSLY CERTIFIES (ZERO GAPS, ZERO FFT ALIASING, ZERO BLAS, ZERO HEURISTICS)
-----------------------------------------------------------------------------------------------
For the forced steady 3D incompressible Navier-Stokes PDE on T^3 = [0, 2*pi]^3 (nu = 1,
normalized measure dmu = dx / (2*pi)^3):

    -Delta u + P((u . grad) u) = 4 Re (sin 2z, -sin 2z, 0)

inside the 16-element symmetry subspace H_{G16} (G16 = <P_inv, S_180, Q_bridge90> ~= D_4 x C_2),
this script proves simultaneously across the ENTIRE CONTINUUM Re in [17/4, 5] = [4.25, 5.00]:

  1. **Continuous Smooth 3D Branch Across ALL Uncountably Many Re in [17/4, 5]** (Lean Theorems 41-43):
     Partitioning [17/4, 5] into exact dyadic subintervals I_j = [a_j, b_j], we execute
     parameter-uniform chord Newton-Kantorovich certification using sharp preconditioned
     tangent operator block norms W1 = ||L_m^{-1} B_v|| (eliminating M_R inflation) and exact
     adjacent-subinterval boundary gluing (Lean Theorem 42). This certifies a SINGLE globally
     continuous (Lipschitz, hence C^infty in (x, Re) by elliptic regularity + IFT) curve
     Re |-> u^*_+(Re) in H_{G16} and its pitchfork twin u^*_-(Re) = T_{pi,pi} u^*_+(Re).

  2. **Infinite-Dimensional Asymptotic Linear Stability (Exchange of Stability) Across [17/4, 5]**
     (Lean Theorem 44):
     For EVERY subinterval I_j, we construct an exact symmetric positive-definite Lyapunov
     weight P = (P_11, alpha I_22) (with D_11 P_11 = S_11 = S_11^T > 0 certified by Interval
     Cholesky) and rigorously verify the infinite-dimensional block Sylvester coercivity
     condition C_lyap_eff^2 < 4 (h_min_eff - eps)(h_tail_eff - eps) uniformly for ALL
     Re in I_j. By Lean Theorem 44, for EVERY Re in [17/4, 5]:
       - EVERY real OR complex eigenvalue lambda of the FULL INFINITE-DIMENSIONAL linearized
         3D Navier-Stokes operator L_{u^*_+(Re)} (and unitarily similar L_{u^*_-(Re)}) on
         H_{G16} satisfies Re(lambda) <= -mu_cert(Re) < 0 (ruling out BOTH secondary steady
         bifurcations AND complex Hopf bifurcations!);
       - Every linearized 3D NS perturbation decays exponentially in the Lyapunov norm at
         certified rate mu_cert(Re) > 0, establishing complete infinite-dimensional
         Exchange of Stability from the certified unstable laminar state (sigma*(17/4) > +0.0620).

  3. **Uniform-in-Re Qualitative 3D Multiplicity & Nonzero 3D Vortex Stretching** (Lean Theorem 45):
     Simultaneously for EVERY Re in [17/4, 5], certifies:
       - Three pairwise distinct smooth solutions {u_lam(Re), u^*_+(Re), u^*_-(Re)} in H_{G16}
         plus a continuous T^2 torus of smooth 3D steady solutions;
       - Genuine 3D non-planarity u^*_{+,z}(Re) != 0 and d_x, d_y, d_z u^*_+(Re) != 0;
       - Strictly nonzero 3D vortex stretching (omega^*_+(Re) . grad) u^*_+(Re) != 0.

HONEST SCOPE BOUNDARY:
  Certifies forced steady 3D Navier-Stokes branch continuation, multiplicity, and linear/Lyapunov
  stability inside H_{G16} on T^3. Does NOT address the unforced Clay Millennium Problem.
"""

import ctypes
import hashlib
import json
import math
import os
import subprocess
import sys
import time
from fractions import Fraction

import numpy as np
from scipy.linalg import solve_continuous_lyapunov
from mpmath import iv

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage_u_g16_3d_ns_cap as su

iv.dps = 45  # ~150-bit rigorous interval arithmetic

OUT_DIR = "/home/antigravity/ns_relay_lab/out"
ART_DIR = "/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347"
LAB_DIR = "/home/antigravity/ns_relay_lab"
os.makedirs(OUT_DIR, exist_ok=True)


# =============================================================================
# 1. Audited ZERO-BLAS IEEE-754 Outward-Rounded C Kernel Wrapper
# =============================================================================

c_dp = ctypes.POINTER(ctypes.c_double)
c_ip = ctypes.POINTER(ctypes.c_int)


def load_iv_c_library():
    c_src = os.path.join(LAB_DIR, "iv_kernels.c")
    so_path = os.path.join(LAB_DIR, "libiv_kernels.so")
    if (not os.path.exists(so_path)) or (os.path.getmtime(c_src) > os.path.getmtime(so_path)):
        cmd = [
            "gcc", "-O2", "-shared", "-fPIC",
            "-fno-fast-math", "-ffp-contract=off",
            c_src, "-lm", "-o", so_path,
        ]
        subprocess.run(cmd, check=True)
    lib = ctypes.CDLL(so_path)

    lib.test_bump_vs_nextafter.argtypes = [c_dp, ctypes.c_int]
    lib.test_bump_vs_nextafter.restype = ctypes.c_int

    lib.iv_matmul_zero_blas_c.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int,
        c_dp, c_dp, c_dp, c_dp, c_dp, c_dp,
    ]
    lib.iv_matmul_pt_left_c.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int,
        c_dp, c_dp, c_dp, c_dp, c_dp,
    ]
    lib.iv_matmul_pt_right_c.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int,
        c_dp, c_dp, c_dp, c_dp, c_dp,
    ]
    lib.iv_matmul_pt_pt_c.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int,
        c_dp, c_dp, c_dp, c_dp,
    ]
    lib.iv_gram_ata_c.argtypes = [ctypes.c_int, ctypes.c_int, c_dp, c_dp, c_dp, c_dp]
    lib.iv_gram_pt_ata_c.argtypes = [ctypes.c_int, ctypes.c_int, c_dp, c_dp, c_dp]
    lib.iv_cross_atb_c.argtypes = [ctypes.c_int, ctypes.c_int, c_dp, c_dp, c_dp, c_dp, c_dp, c_dp]
    lib.iv_cholesky_certify_spd_c.argtypes = [ctypes.c_int, c_dp, c_dp, c_dp, c_dp, c_dp]
    lib.iv_cholesky_certify_spd_c.restype = ctypes.c_int

    lib.eval_Q_bilinear_iv_c.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        c_ip, c_dp, c_ip, c_dp, c_dp,
        c_dp, c_dp, c_dp, c_dp,
        c_dp, c_dp, c_dp, c_dp,
    ]
    lib.eval_linear_ops_iv_c.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.c_int, ctypes.c_int,
        c_dp, c_ip, c_dp, c_dp,
        c_ip, c_dp, c_dp,
        c_ip, c_ip, c_ip, c_ip, c_dp, c_dp,
        c_dp, c_dp,
        c_dp, c_dp, c_dp, c_dp, c_dp, c_dp, c_dp, c_dp,
        c_dp, c_dp, c_dp, c_dp, c_dp, c_dp, c_dp, c_dp,
    ]

    # Mandatory startup audit of bit-exact outward rounding vs libm nextafter:
    rng = np.random.default_rng(2026)
    test_vals = np.ascontiguousarray(np.concatenate([
        np.array([0.0, -0.0, np.finfo(float).tiny, -np.finfo(float).tiny,
                  np.nextafter(0.0, 1.0), np.nextafter(0.0, -1.0),
                  1.0, -1.0, 2.0, -2.0, np.finfo(float).max, -np.finfo(float).max,
                  np.inf, -np.inf, np.nan]),
        rng.standard_normal(10000),
    ]), dtype=np.float64)
    assert lib.test_bump_vs_nextafter(test_vals.ctypes.data_as(c_dp), len(test_vals)) == 1
    return lib


class FastZeroBlasIV:
    """ZERO-BLAS outward-rounded interval linear algebra & sparse Fourier engine."""

    def __init__(self, eng: su.G16SparseFourierCAP):
        self.lib = load_iv_c_library()
        self.eng = eng
        self.d = eng.d

        # Exact integer |k|^2 per orbit basis vector (constant on each G_8 orbit):
        self.k2_orb_int = np.array([int(orb["k2"]) for orb in eng.orbits], dtype=np.int64)
        self.k2_orb_fp = self.k2_orb_int.astype(np.float64)
        self.sqrt_k2 = np.sqrt(self.k2_orb_fp)
        self.inv_sqrt_k2 = 1.0 / self.sqrt_k2

        # Pack exact orbit table for C sparse Fourier kernels:
        orb_off = [0]
        orb_k2 = []
        orb_m = []
        orb_q = []
        orb_clo = []
        orb_chi = []
        for alpha in range(self.d):
            m_idx, q_int, _, c_lo, c_hi, k2 = eng.orb_data[alpha]
            assert np.all(q_int[:, 2] % 2 == 0)
            orb_k2.append(int(k2))
            orb_m.extend(m_idx.tolist())
            orb_q.append(q_int.astype(np.int32))
            orb_clo.append(c_lo.astype(np.float64))
            orb_chi.append(c_hi.astype(np.float64))
            orb_off.append(len(orb_m))

        self.orb_off = np.ascontiguousarray(orb_off, dtype=np.int32)
        self.orb_k2 = np.ascontiguousarray(orb_k2, dtype=np.int32)
        self.orb_m = np.ascontiguousarray(orb_m, dtype=np.int32)
        self.orb_q = np.ascontiguousarray(np.vstack(orb_q), dtype=np.int32)
        self.orb_clo = np.ascontiguousarray(np.vstack(orb_clo), dtype=np.float64)
        self.orb_chi = np.ascontiguousarray(np.vstack(orb_chi), dtype=np.float64)

        self.P_int_i32 = np.ascontiguousarray(eng.P_int, dtype=np.int32)
        self.P_arr = np.ascontiguousarray(eng.P_arr, dtype=np.float64)
        self.P_f_base = np.ascontiguousarray(eng.P_f_base, dtype=np.int32)
        self.K_box = np.ascontiguousarray(eng.K_box, dtype=np.float64)
        self.K2_box_pos = np.ascontiguousarray(eng.K2_box_pos, dtype=np.float64)
        self.tail_orb_flat = np.ascontiguousarray(eng.tail_orb_flat, dtype=np.int32)
        self.w_lo = np.ascontiguousarray(eng.tail_orb_w_lo, dtype=np.float64)
        self.w_hi = np.ascontiguousarray(eng.tail_orb_w_hi, dtype=np.float64)
        self.zero_idx = int(eng.k_to_flat(0, 0, 0))

        # Preallocated scratch buffers:
        self._wG_lo = np.empty((eng.N_box, 3), dtype=np.float64)
        self._wG_hi = np.empty((eng.N_box, 3), dtype=np.float64)
        self._wGs_lo = np.empty((eng.N_box, 3), dtype=np.float64)
        self._wGs_hi = np.empty((eng.N_box, 3), dtype=np.float64)
        self._wH_lo = np.empty((eng.N_box, 3), dtype=np.float64)
        self._wH_hi = np.empty((eng.N_box, 3), dtype=np.float64)
        self._wc_lo = np.empty(self.d, dtype=np.float64)
        self._wc_hi = np.empty(self.d, dtype=np.float64)
        self._Llo = np.empty((self.d, self.d), dtype=np.float64)
        self._Lhi = np.empty((self.d, self.d), dtype=np.float64)

    def matmul(self, Alo, Ahi, Blo, Bhi):
        Alo = np.ascontiguousarray(Alo, dtype=np.float64)
        Ahi = np.ascontiguousarray(Ahi, dtype=np.float64)
        Blo = np.ascontiguousarray(Blo, dtype=np.float64)
        Bhi = np.ascontiguousarray(Bhi, dtype=np.float64)
        M, K = Alo.shape
        K2, N = Blo.shape
        assert K == K2
        Clo = np.empty((M, N), dtype=np.float64)
        Chi = np.empty((M, N), dtype=np.float64)
        self.lib.iv_matmul_zero_blas_c(
            M, K, N,
            Alo.ctypes.data_as(c_dp), Ahi.ctypes.data_as(c_dp),
            Blo.ctypes.data_as(c_dp), Bhi.ctypes.data_as(c_dp),
            Clo.ctypes.data_as(c_dp), Chi.ctypes.data_as(c_dp),
        )
        return Clo, Chi

    def matmul_pt_left(self, A, Blo, Bhi):
        A = np.ascontiguousarray(A, dtype=np.float64)
        Blo = np.ascontiguousarray(Blo, dtype=np.float64)
        Bhi = np.ascontiguousarray(Bhi, dtype=np.float64)
        M, K = A.shape
        K2, N = Blo.shape
        assert K == K2
        Clo = np.empty((M, N), dtype=np.float64)
        Chi = np.empty((M, N), dtype=np.float64)
        self.lib.iv_matmul_pt_left_c(
            M, K, N,
            A.ctypes.data_as(c_dp),
            Blo.ctypes.data_as(c_dp), Bhi.ctypes.data_as(c_dp),
            Clo.ctypes.data_as(c_dp), Chi.ctypes.data_as(c_dp),
        )
        return Clo, Chi

    def matmul_pt_right(self, Alo, Ahi, B):
        Alo = np.ascontiguousarray(Alo, dtype=np.float64)
        Ahi = np.ascontiguousarray(Ahi, dtype=np.float64)
        B = np.ascontiguousarray(B, dtype=np.float64)
        M, K = Alo.shape
        K2, N = B.shape
        assert K == K2
        Clo = np.empty((M, N), dtype=np.float64)
        Chi = np.empty((M, N), dtype=np.float64)
        self.lib.iv_matmul_pt_right_c(
            M, K, N,
            Alo.ctypes.data_as(c_dp), Ahi.ctypes.data_as(c_dp),
            B.ctypes.data_as(c_dp),
            Clo.ctypes.data_as(c_dp), Chi.ctypes.data_as(c_dp),
        )
        return Clo, Chi

    def matmul_pt_pt(self, A, B):
        A = np.ascontiguousarray(A, dtype=np.float64)
        B = np.ascontiguousarray(B, dtype=np.float64)
        M, K = A.shape
        K2, N = B.shape
        assert K == K2
        Clo = np.empty((M, N), dtype=np.float64)
        Chi = np.empty((M, N), dtype=np.float64)
        self.lib.iv_matmul_pt_pt_c(
            M, K, N,
            A.ctypes.data_as(c_dp), B.ctypes.data_as(c_dp),
            Clo.ctypes.data_as(c_dp), Chi.ctypes.data_as(c_dp),
        )
        return Clo, Chi

    def gram_ata(self, Alo, Ahi):
        Alo = np.ascontiguousarray(Alo, dtype=np.float64)
        Ahi = np.ascontiguousarray(Ahi, dtype=np.float64)
        K, N = Alo.shape
        Glo = np.empty((N, N), dtype=np.float64)
        Ghi = np.empty((N, N), dtype=np.float64)
        self.lib.iv_gram_ata_c(
            K, N,
            Alo.ctypes.data_as(c_dp), Ahi.ctypes.data_as(c_dp),
            Glo.ctypes.data_as(c_dp), Ghi.ctypes.data_as(c_dp),
        )
        return Glo, Ghi

    def gram_pt_ata(self, A):
        A = np.ascontiguousarray(A, dtype=np.float64)
        K, N = A.shape
        Glo = np.empty((N, N), dtype=np.float64)
        Ghi = np.empty((N, N), dtype=np.float64)
        self.lib.iv_gram_pt_ata_c(
            K, N, A.ctypes.data_as(c_dp),
            Glo.ctypes.data_as(c_dp), Ghi.ctypes.data_as(c_dp),
        )
        return Glo, Ghi

    def cross_atb(self, Alo, Ahi, Blo, Bhi):
        Alo = np.ascontiguousarray(Alo, dtype=np.float64)
        Ahi = np.ascontiguousarray(Ahi, dtype=np.float64)
        Blo = np.ascontiguousarray(Blo, dtype=np.float64)
        Bhi = np.ascontiguousarray(Bhi, dtype=np.float64)
        K, N = Alo.shape
        assert Blo.shape == (K, N)
        Clo = np.empty((N, N), dtype=np.float64)
        Chi = np.empty((N, N), dtype=np.float64)
        self.lib.iv_cross_atb_c(
            K, N,
            Alo.ctypes.data_as(c_dp), Ahi.ctypes.data_as(c_dp),
            Blo.ctypes.data_as(c_dp), Bhi.ctypes.data_as(c_dp),
            Clo.ctypes.data_as(c_dp), Chi.ctypes.data_as(c_dp),
        )
        return Clo, Chi

    def cholesky_spd(self, Mlo, Mhi):
        Mlo = np.ascontiguousarray(Mlo, dtype=np.float64)
        Mhi = np.ascontiguousarray(Mhi, dtype=np.float64)
        n = Mlo.shape[0]
        assert Mlo.shape == (n, n) and Mhi.shape == (n, n)
        if n == self.d:
            Llo, Lhi = self._Llo, self._Lhi
        else:
            Llo = np.empty((n, n), dtype=np.float64)
            Lhi = np.empty((n, n), dtype=np.float64)
        piv = ctypes.c_double(0.0)
        ok = self.lib.iv_cholesky_certify_spd_c(
            n, Mlo.ctypes.data_as(c_dp), Mhi.ctypes.data_as(c_dp),
            Llo.ctypes.data_as(c_dp), Lhi.ctypes.data_as(c_dp), ctypes.byref(piv),
        )
        return bool(ok == 1), float(piv.value)

    def certify_lambda_max_ub(self, Glo, Ghi, name="G"):
        """Certifies Lam_ub such that Lam_ub * I - G is strictly SPD for all G in [Glo, Ghi]."""
        G_mid = 0.5 * (Glo + Ghi)
        G_mid = 0.5 * (G_mid + G_mid.T)
        lam_est = float(np.max(np.linalg.eigvalsh(G_mid)))
        base = max(lam_est, 1e-12)
        for mult in [1.0 + 1e-6, 1.0 + 1e-5, 1.0 + 1e-4, 1.0 + 1e-3, 1.01, 1.05, 1.2, 2.0]:
            cand = base * mult + 1e-12
            Mlo = np.ascontiguousarray(-Ghi, dtype=np.float64)
            Mhi = np.ascontiguousarray(-Glo, dtype=np.float64)
            np.fill_diagonal(Mlo, np.nextafter(cand - np.diag(Ghi), -np.inf))
            np.fill_diagonal(Mhi, np.nextafter(cand - np.diag(Glo), np.inf))
            ok, piv = self.cholesky_spd(Mlo, Mhi)
            if ok:
                return iv.mpf(cand), lam_est, piv
        raise RuntimeError(f"Interval Cholesky lambda_max certification FAILED for {name} (est={lam_est})")

    def certify_lambda_min_lb(self, Hlo, Hhi, name="H"):
        """Certifies strictly positive lam_lb > 0 such that H - lam_lb * I is SPD for all H in [Hlo, Hhi]."""
        H_mid = 0.5 * (Hlo + Hhi)
        H_mid = 0.5 * (H_mid + H_mid.T)
        lam_est = float(np.min(np.linalg.eigvalsh(H_mid)))
        if lam_est <= 0.0:
            raise RuntimeError(f"Matrix {name} not positive definite (min eig est={lam_est})")
        for factor in [1.0 - 1e-6, 1.0 - 1e-5, 1.0 - 1e-4, 1.0 - 1e-3, 0.99, 0.95, 0.90, 0.75, 0.50]:
            cand = lam_est * factor
            if cand <= 0.0:
                continue
            Mlo = np.ascontiguousarray(Hlo.copy(), dtype=np.float64)
            Mhi = np.ascontiguousarray(Hhi.copy(), dtype=np.float64)
            np.fill_diagonal(Mlo, np.nextafter(np.diag(Hlo) - cand, -np.inf))
            np.fill_diagonal(Mhi, np.nextafter(np.diag(Hhi) - cand, np.inf))
            ok, piv = self.cholesky_spd(Mlo, Mhi)
            if ok:
                return iv.mpf(cand), lam_est, piv
        raise RuntimeError(f"Interval Cholesky lambda_min certification FAILED for {name} (est={lam_est})")

    def eval_Q_iv(self, Bu_lo, Bu_hi, Bv_lo, Bv_hi):
        Bu_lo = np.ascontiguousarray(Bu_lo, dtype=np.float64)
        Bu_hi = np.ascontiguousarray(Bu_hi, dtype=np.float64)
        Bv_lo = np.ascontiguousarray(Bv_lo, dtype=np.float64)
        Bv_hi = np.ascontiguousarray(Bv_hi, dtype=np.float64)
        H_lo = np.empty((self.eng.N_box, 3), dtype=np.float64)
        H_hi = np.empty((self.eng.N_box, 3), dtype=np.float64)
        self.lib.eval_Q_bilinear_iv_c(
            self.eng.M_k, self.eng.N_box, self.eng.Sxy, self.eng.Sz, self.zero_idx,
            self.P_int_i32.ctypes.data_as(c_ip), self.P_arr.ctypes.data_as(c_dp),
            self.P_f_base.ctypes.data_as(c_ip),
            self.K_box.ctypes.data_as(c_dp), self.K2_box_pos.ctypes.data_as(c_dp),
            Bu_lo.ctypes.data_as(c_dp), Bu_hi.ctypes.data_as(c_dp),
            Bv_lo.ctypes.data_as(c_dp), Bv_hi.ctypes.data_as(c_dp),
            self._wG_lo.ctypes.data_as(c_dp), self._wG_hi.ctypes.data_as(c_dp),
            H_lo.ctypes.data_as(c_dp), H_hi.ctypes.data_as(c_dp),
        )
        return H_lo, H_hi

    def eval_linear_ops_iv(self, B_lo, B_hi, add_identity=True):
        B_lo = np.ascontiguousarray(B_lo, dtype=np.float64)
        B_hi = np.ascontiguousarray(B_hi, dtype=np.float64)
        d = self.d
        n_rows = 3 * self.eng.n_tail_orb
        A11_lo = np.empty((d, d), dtype=np.float64)
        A11_hi = np.empty((d, d), dtype=np.float64)
        A11a_lo = np.empty((d, d), dtype=np.float64)
        A11a_hi = np.empty((d, d), dtype=np.float64)
        L21_lo = np.empty((n_rows, d), dtype=np.float64)
        L21_hi = np.empty((n_rows, d), dtype=np.float64)
        L12s_lo = np.empty((n_rows, d), dtype=np.float64)
        L12s_hi = np.empty((n_rows, d), dtype=np.float64)
        self.lib.eval_linear_ops_iv_c(
            d, self.eng.M_k, self.eng.N_box, self.eng.Sxy, self.eng.Sz, self.zero_idx,
            self.eng.n_tail_orb, 1 if add_identity else 0,
            self.P_arr.ctypes.data_as(c_dp), self.P_f_base.ctypes.data_as(c_ip),
            self.K_box.ctypes.data_as(c_dp), self.K2_box_pos.ctypes.data_as(c_dp),
            self.tail_orb_flat.ctypes.data_as(c_ip),
            self.w_lo.ctypes.data_as(c_dp), self.w_hi.ctypes.data_as(c_dp),
            self.orb_off.ctypes.data_as(c_ip), self.orb_k2.ctypes.data_as(c_ip),
            self.orb_m.ctypes.data_as(c_ip), self.orb_q.ctypes.data_as(c_ip),
            self.orb_clo.ctypes.data_as(c_dp), self.orb_chi.ctypes.data_as(c_dp),
            B_lo.ctypes.data_as(c_dp), B_hi.ctypes.data_as(c_dp),
            A11_lo.ctypes.data_as(c_dp), A11_hi.ctypes.data_as(c_dp),
            A11a_lo.ctypes.data_as(c_dp), A11a_hi.ctypes.data_as(c_dp),
            L21_lo.ctypes.data_as(c_dp), L21_hi.ctypes.data_as(c_dp),
            L12s_lo.ctypes.data_as(c_dp), L12s_hi.ctypes.data_as(c_dp),
            self._wG_lo.ctypes.data_as(c_dp), self._wG_hi.ctypes.data_as(c_dp),
            self._wGs_lo.ctypes.data_as(c_dp), self._wGs_hi.ctypes.data_as(c_dp),
            self._wH_lo.ctypes.data_as(c_dp), self._wH_hi.ctypes.data_as(c_dp),
            self._wc_lo.ctypes.data_as(c_dp), self._wc_hi.ctypes.data_as(c_dp),
        )
        adj_ok = bool(np.all(A11_lo.T <= A11a_hi) and np.all(A11a_lo <= A11_hi.T))
        assert adj_ok, "Interval adjoint check A11^T vs A11_adj FAILED!"
        return A11_lo, A11_hi, L21_lo, L21_hi, L12s_lo, L12s_hi, adj_ok


# =============================================================================
# 2. Rigorous Subinterval Continuation + Infinite-Dim Lyapunov Stability CAP
# =============================================================================

def verify_exact_dyadic(frac: Fraction):
    f_iv = iv.mpf(frac.numerator) / iv.mpf(frac.denominator)
    f_fp = float(frac)
    assert iv.mpf(f_fp).a == f_iv.a and iv.mpf(f_fp).b == f_iv.b, f"Not exact dyadic: {frac}"
    return f_iv, f_fp


def symmetrize_iv_half(PA_lo, PA_hi):
    """Exact outward-rounded H = 0.5 * (PA + PA^T)."""
    sum_lo, sum_hi = su.iv_add(PA_lo, PA_hi, PA_lo.T, PA_hi.T)
    H_lo = np.nextafter(0.5 * sum_lo, -np.inf)
    H_hi = np.nextafter(0.5 * sum_hi, np.inf)
    # Enforce exact symmetry after rounding:
    H_lo = np.minimum(H_lo, H_lo.T)
    H_hi = np.maximum(H_hi, H_hi.T)
    return H_lo, H_hi


def compute_field_inf_norms_150bit(eng: su.G16SparseFourierCAP, B_lo, B_hi):
    """
    Rigorous 150-bit upper bounds on:
      V_inf = sum_p |b_p| >= ||u||_{L^infty},
      G_inf = sum_p |p| |b_p| >= ||grad u||_{L^infty},
      S_inf = (1/2) G_inf (exact rank-2 mode strain bound, Lean Theorem 38).
    """
    V_inf_iv = iv.mpf("0")
    G_inf_iv = iv.mpf("0")
    for m in range(eng.M_k):
        p2_iv = iv.mpf(int(eng.P_k2_int[m]))
        b_sq_hi = iv.mpf("0")
        for r in range(3):
            mag = max(abs(float(B_lo[m, r])), abs(float(B_hi[m, r])))
            b_sq_hi += iv.mpf(mag) ** 2
        b_norm = iv.sqrt(b_sq_hi)
        V_inf_iv += b_norm
        G_inf_iv += iv.sqrt(p2_iv) * b_norm
    S_inf_iv = iv.mpf("0.5") * G_inf_iv
    return V_inf_iv, G_inf_iv, S_inf_iv


def block_residual_norm_thm36(r1_pre_iv, r_tail_iv, c12_iv, d21_iv, M_tail_iv, delta_pre_iv, gamma_iv):
    """Sharp block-preconditioned ||L_m^{-1} r|| bound from Lean Theorem 36."""
    one_m_g = iv.mpf("1") - gamma_iv
    one_m_d = iv.mpf("1") - delta_pre_iv
    b1 = (r1_pre_iv + c12_iv * M_tail_iv * r_tail_iv) / one_m_g
    b2 = (M_tail_iv * d21_iv * r1_pre_iv + one_m_d * M_tail_iv * r_tail_iv) / one_m_g
    return iv.sqrt(b1 * b1 + b2 * b2)


def certify_subinterval(
    fast: FastZeroBlasIV,
    Re_a: Fraction,
    Re_b: Fraction,
    a_init: np.ndarray,
    K_quad_iv,
    run_150bit_audit: bool = False,
):
    """
    Attempts full rigorous certification of:
      (a) Parameter-uniform chord branch existence, uniqueness (r*, R_uniq) & Lipschitz continuity,
      (b) Parameter-uniform infinite-dimensional Lyapunov spectral & exponential stability, and
      (c) Parameter-uniform qualitative 3D multiplicity & nonzero 3D vortex stretching
    over the exact dyadic interval [Re_a, Re_b].

    Returns (certified: bool, result_dict: dict, a_mid: np.ndarray, v_mid: np.ndarray).
    If certified is False (margin too tight), caller bisects [Re_a, Re_b] into two exact dyadic halves.
    """
    t0 = time.time()
    eng = fast.eng
    d = fast.d

    Re_m = (Re_a + Re_b) / 2
    delta = (Re_b - Re_a) / 2
    Re_a_iv, Re_a_fp = verify_exact_dyadic(Re_a)
    Re_b_iv, Re_b_fp = verify_exact_dyadic(Re_b)
    Re_m_iv, Re_m_fp = verify_exact_dyadic(Re_m)
    delta_iv, delta_fp = verify_exact_dyadic(delta)

    # Locate midpoint approximation a_m and tangent v_m in float64, then FREEZE as exact binary64 vectors:
    a_m = eng.solve_branch_point_fp(Re_m_fp, a_init)
    B_m_lo, B_m_hi = eng.coeffs_to_B_iv(a_m)

    # ------------------------------------------------------------------
    # Step 1: Midpoint operator DF(a_m) = I + B_{a_m} & inverse L_m^{-1}
    # ------------------------------------------------------------------
    A11_lo, A11_hi, L21_lo, L21_hi, L12s_lo, L12s_hi, adj_u_ok = fast.eval_linear_ops_iv(
        B_m_lo, B_m_hi, add_identity=True
    )
    Hq0_lo, Hq0_hi = fast.eval_Q_iv(B_m_lo, B_m_hi, B_m_lo, B_m_hi)

    audit_150_ok = False
    if run_150bit_audit:
        audit_150_ok = eng.audit_against_150bit_mpiv(
            a_m, B_m_lo, B_m_hi, A11_lo, A11_hi, Hq0_lo, Hq0_hi, n_checks=10
        )

    A11_mid = 0.5 * (A11_lo + A11_hi)
    R11 = np.ascontiguousarray(np.linalg.inv(A11_mid), dtype=np.float64)
    I_d = np.eye(d, dtype=np.float64)

    # Preconditioner defects delta_L, delta_R (ZERO-BLAS):
    RA_lo, RA_hi = fast.matmul_pt_left(R11, A11_lo, A11_hi)
    EL_lo, EL_hi = su.iv_sub(I_d, I_d, RA_lo, RA_hi)
    AR_lo, AR_hi = fast.matmul_pt_right(A11_lo, A11_hi, R11)
    ER_lo, ER_hi = su.iv_sub(I_d, I_d, AR_lo, AR_hi)
    _, EL_sq_hi = su.iv_sq(EL_lo, EL_hi)
    _, ER_sq_hi = su.iv_sq(ER_lo, ER_hi)
    delta_L_iv = iv.sqrt(su.iv_sum_nonneg_to_mpiv(EL_sq_hi))
    delta_R_iv = iv.sqrt(su.iv_sum_nonneg_to_mpiv(ER_sq_hi))
    delta_pre_iv = iv.mpf(max(su.iv_hi_f(delta_L_iv), su.iv_hi_f(delta_R_iv)))
    assert su.iv_hi_f(delta_pre_iv) < 1e-6

    # M_R, d_21, c_12 via ZERO-BLAS Gram + Interval Cholesky:
    GR_lo, GR_hi = fast.gram_pt_ata(R11)
    lamR_ub, _, _ = fast.certify_lambda_max_ub(GR_lo, GR_hi, "R11^T R11")
    M_R_iv = iv.sqrt(lamR_ub)

    G21_lo, G21_hi = fast.gram_ata(L21_lo, L21_hi)
    lam21_ub, _, _ = fast.certify_lambda_max_ub(G21_lo, G21_hi, "L21^T L21")
    d21_iv = iv.sqrt(lam21_ub)

    G12_raw_lo, G12_raw_hi = fast.gram_ata(L12s_lo, L12s_hi)
    T12_lo, T12_hi = fast.matmul_pt_left(R11, G12_raw_lo, G12_raw_hi)
    G12_lo, G12_hi = fast.matmul_pt_right(T12_lo, T12_hi, R11.T)
    lam12_ub, _, _ = fast.certify_lambda_max_ub(G12_lo, G12_hi, "R11 L12 L12* R11^T")
    c12_iv = iv.sqrt(lam12_ub)

    # Lax-Milgram tail coercivity M_tail (Lean Theorems 37 & 38):
    _, _, S_inf_iv = compute_field_inf_norms_150bit(eng, B_m_lo, B_m_hi)
    Kmin2_iv = iv.mpf(eng.K_min_sq_int)
    assert su.iv_hi_f(S_inf_iv) < float(eng.K_min_sq_int)
    M_tail_iv = iv.mpf("1") / (iv.mpf("1") - S_inf_iv / Kmin2_iv)

    # Schur-Neumann contraction gamma & Hilbert Frobenius bound M_tot (Lean Theorem 36):
    gamma_iv = delta_pre_iv + c12_iv * M_tail_iv * d21_iv
    if su.iv_hi_f(gamma_iv) >= 0.95:
        return False, {"reason": f"gamma={su.iv_hi_f(gamma_iv):.4f}"}, a_m, np.zeros(d)
    one_m_g = iv.mpf("1") - gamma_iv
    one_m_d = iv.mpf("1") - delta_pre_iv
    B11 = M_R_iv / one_m_g
    B12 = (c12_iv * M_tail_iv) / one_m_g
    B21 = (M_tail_iv * d21_iv * M_R_iv) / one_m_g
    B22 = (one_m_d * M_tail_iv) / one_m_g
    M_tot_iv = iv.sqrt(B11 * B11 + B12 * B12 + B21 * B21 + B22 * B22)

    # ------------------------------------------------------------------
    # Step 2: Frozen tangent v_m & sharp tangent operator bound W1 (Thm 43)
    # ------------------------------------------------------------------
    g_f_vec = np.zeros(d, dtype=np.float64)
    g_f_vec[eng.lam_idx] = float(eng.a_lam1_val_exact_int)
    v_m = np.ascontiguousarray(R11 @ g_f_vec, dtype=np.float64)
    Bv_lo, Bv_hi = eng.coeffs_to_B_iv(v_m)

    Bv11_lo, Bv11_hi, Bv21_lo, Bv21_hi, Bv12s_lo, Bv12s_hi, adj_v_ok = fast.eval_linear_ops_iv(
        Bv_lo, Bv_hi, add_identity=False
    )

    # beta11 = ||R11 Bv11||_2:
    RBv11_lo, RBv11_hi = fast.matmul_pt_left(R11, Bv11_lo, Bv11_hi)
    Gb11_lo, Gb11_hi = fast.gram_ata(RBv11_lo, RBv11_hi)
    lam_b11, _, _ = fast.certify_lambda_max_ub(Gb11_lo, Gb11_hi, "(R11 Bv11)^T (R11 Bv11)")
    beta11_iv = iv.sqrt(lam_b11)

    # beta21 = ||Bv21||_2:
    Gb21_lo, Gb21_hi = fast.gram_ata(Bv21_lo, Bv21_hi)
    lam_b21, _, _ = fast.certify_lambda_max_ub(Gb21_lo, Gb21_hi, "Bv21^T Bv21")
    beta21_iv = iv.sqrt(lam_b21)

    # beta12 = ||R11 Bv12||_2 = sqrt(lam_max(R11 (Bv12s^T Bv12s) R11^T)):
    Gb12_raw_lo, Gb12_raw_hi = fast.gram_ata(Bv12s_lo, Bv12s_hi)
    Tb12_lo, Tb12_hi = fast.matmul_pt_left(R11, Gb12_raw_lo, Gb12_raw_hi)
    Gb12_lo, Gb12_hi = fast.matmul_pt_right(Tb12_lo, Tb12_hi, R11.T)
    lam_b12, _, _ = fast.certify_lambda_max_ub(Gb12_lo, Gb12_hi, "R11 Bv12 Bv12* R11^T")
    beta12_iv = iv.sqrt(lam_b12)

    # beta22 = V_inf(v_m) / K_min + G_inf(v_m) / K_min^2 (exact tail operator norm bound):
    Vv_inf_iv, Gv_inf_iv, Sv_inf_iv = compute_field_inf_norms_150bit(eng, Bv_lo, Bv_hi)
    beta22_iv = Vv_inf_iv / eng.K_min_iv + Gv_inf_iv / Kmin2_iv

    # Lean Theorem 43 sharp W1 = ||L_m^{-1} B_v||:
    C11 = (beta11_iv + c12_iv * M_tail_iv * beta21_iv) / one_m_g
    C12 = (beta12_iv + c12_iv * M_tail_iv * beta22_iv) / one_m_g
    C21 = (M_tail_iv * d21_iv * beta11_iv + one_m_d * M_tail_iv * beta21_iv) / one_m_g
    C22 = (M_tail_iv * d21_iv * beta12_iv + one_m_d * M_tail_iv * beta22_iv) / one_m_g
    W1_iv = iv.sqrt(C11 * C11 + C12 * C12 + C21 * C21 + C22 * C22)
    Z1_iv = delta_iv * W1_iv

    if su.iv_hi_f(Z1_iv) >= 0.45:
        return False, {"reason": f"Z1={su.iv_hi_f(Z1_iv):.4f} >= 0.45"}, a_m, v_m

    # ------------------------------------------------------------------
    # Step 3: Exact chord residual bounds y0, y1, y2 & Uniform Kantorovich (Thm 41)
    # ------------------------------------------------------------------
    # r0 = F(a_m; Re_m) = a_m + Q(a_m, a_m) - Re_m g_f:
    q0_fin_lo, q0_fin_hi = eng.project_H_iv(Hq0_lo, Hq0_hi)
    lam_m_vec = np.zeros(d, dtype=np.float64)
    lam_m_vec[eng.lam_idx] = Re_m_fp * float(eng.a_lam1_val_exact_int)
    rtmp_lo, rtmp_hi = su.iv_add(a_m, a_m, q0_fin_lo, q0_fin_hi)
    r0_fin_lo, r0_fin_hi = su.iv_sub(rtmp_lo, rtmp_hi, lam_m_vec, lam_m_vec)
    r0_pre_lo, r0_pre_hi = fast.matmul_pt_left(R11, r0_fin_lo[:, None], r0_fin_hi[:, None])
    _, r0_pre_sq = su.iv_sq(r0_pre_lo, r0_pre_hi)
    r0_pre_iv = iv.sqrt(su.iv_sum_nonneg_to_mpiv(r0_pre_sq))

    ht0_lo, ht0_hi = Hq0_lo[eng.tail_indices], Hq0_hi[eng.tail_indices]
    _, ht0_sq = su.iv_sq(ht0_lo, ht0_hi)
    r0_tail_iv = iv.sqrt(su.iv_sum_nonneg_to_mpiv(np.nextafter(eng.K2_box[eng.tail_indices, None] * ht0_sq, np.inf)))
    y0_iv = block_residual_norm_thm36(r0_pre_iv, r0_tail_iv, c12_iv, d21_iv, M_tail_iv, delta_pre_iv, gamma_iv)

    # r1 = DF(a_m) v_m - g_f: finite = A11 v_m - g_f, tail = L21 v_m:
    Av_lo, Av_hi = fast.matmul_pt_right(A11_lo, A11_hi, v_m[:, None])
    r1_fin_lo, r1_fin_hi = su.iv_sub(Av_lo[:, 0], Av_hi[:, 0], g_f_vec, g_f_vec)
    r1_pre_lo, r1_pre_hi = fast.matmul_pt_left(R11, r1_fin_lo[:, None], r1_fin_hi[:, None])
    _, r1_pre_sq = su.iv_sq(r1_pre_lo, r1_pre_hi)
    r1_pre_iv = iv.sqrt(su.iv_sum_nonneg_to_mpiv(r1_pre_sq))

    r1_t_lo, r1_t_hi = fast.matmul_pt_right(L21_lo, L21_hi, v_m[:, None])
    _, r1_t_sq = su.iv_sq(r1_t_lo, r1_t_hi)
    r1_tail_iv = iv.sqrt(su.iv_sum_nonneg_to_mpiv(r1_t_sq))
    y1_iv = block_residual_norm_thm36(r1_pre_iv, r1_tail_iv, c12_iv, d21_iv, M_tail_iv, delta_pre_iv, gamma_iv)

    # r2 = Q(v_m, v_m):
    Hq2_lo, Hq2_hi = fast.eval_Q_iv(Bv_lo, Bv_hi, Bv_lo, Bv_hi)
    r2_fin_lo, r2_fin_hi = eng.project_H_iv(Hq2_lo, Hq2_hi)
    r2_pre_lo, r2_pre_hi = fast.matmul_pt_left(R11, r2_fin_lo[:, None], r2_fin_hi[:, None])
    _, r2_pre_sq = su.iv_sq(r2_pre_lo, r2_pre_hi)
    r2_pre_iv = iv.sqrt(su.iv_sum_nonneg_to_mpiv(r2_pre_sq))

    ht2_lo, ht2_hi = Hq2_lo[eng.tail_indices], Hq2_hi[eng.tail_indices]
    _, ht2_sq = su.iv_sq(ht2_lo, ht2_hi)
    r2_tail_iv = iv.sqrt(su.iv_sum_nonneg_to_mpiv(np.nextafter(eng.K2_box[eng.tail_indices, None] * ht2_sq, np.inf)))
    y2_iv = block_residual_norm_thm36(r2_pre_iv, r2_tail_iv, c12_iv, d21_iv, M_tail_iv, delta_pre_iv, gamma_iv)

    Y0_iv = y0_iv + delta_iv * y1_iv + (delta_iv ** 2) * y2_iv
    one_m_Z1 = iv.mpf("1") - Z1_iv
    kappa_cont_iv = iv.mpf(4) * M_tot_iv * K_quad_iv * Y0_iv / (one_m_Z1 ** 2)

    if su.iv_hi_f(kappa_cont_iv) >= 0.55:
        return False, {"reason": f"kappa_cont={su.iv_hi_f(kappa_cont_iv):.4f} >= 0.55"}, a_m, v_m

    r_star_iv = iv.mpf(2) * Y0_iv / one_m_Z1
    R_uniq_iv = one_m_Z1 / (iv.mpf(2) * M_tot_iv * K_quad_iv)
    q_contr_iv = Z1_iv + one_m_Z1 * kappa_cont_iv
    L_lip_iv = (y1_iv + iv.mpf(2) * delta_iv * y2_iv + W1_iv * r_star_iv) / (iv.mpf("1") - q_contr_iv)

    # ------------------------------------------------------------------
    # Step 4: Infinite-Dimensional Lyapunov Stability Certificate (Lean Theorem 44)
    # ------------------------------------------------------------------
    # Exact dyadic tail Lyapunov weight alpha = 5/4 = 1.25:
    alpha_frac = Fraction(5, 4)
    alpha_iv, alpha_fp = verify_exact_dyadic(alpha_frac)

    # Build candidate S11 = S11^T > 0 from continuous Lyapunov equation on L^2 operator N11 = D^{-1/2} A11 D^{-1/2}:
    N11_mid = fast.sqrt_k2[:, None] * A11_mid * fast.sqrt_k2[None, :]
    W11_fp = solve_continuous_lyapunov(N11_mid.T, np.diag(2.0 * fast.k2_orb_fp))
    W11_fp = 0.5 * (W11_fp + W11_fp.T)
    S11_raw = fast.inv_sqrt_k2[:, None] * W11_fp * fast.inv_sqrt_k2[None, :]
    # FREEZE S11 as an exact symmetric binary64 matrix:
    S11 = np.ascontiguousarray(0.5 * (S11_raw + S11_raw.T), dtype=np.float64)
    assert np.array_equal(S11, S11.T)

    # Certify S11 strictly SPD (S_min_lb > 0) and S_max_ub:
    S_min_lb_iv, _, _ = fast.certify_lambda_min_lb(S11, S11, "S11 > 0")
    S_max_ub_iv, _, _ = fast.certify_lambda_max_ub(S11, S11, "S11 max")
    V_max_iv = iv.mpf(max(su.iv_hi_f(S_max_ub_iv), su.iv_hi_f(alpha_iv / Kmin2_iv)))

    # Also certify W11 = D^{-1/2} S11 D^{-1/2} L^2-equivalence bounds (exact intervals):
    k_sqrt_lo = np.empty(d, dtype=np.float64)
    k_sqrt_hi = np.empty(d, dtype=np.float64)
    for i in range(d):
        k_sqrt_lo[i], k_sqrt_hi[i] = su.mpiv_enclose_f64(iv.sqrt(iv.mpf(int(fast.k2_orb_int[i]))))
    W11_t_lo, W11_t_hi = su.iv_mul_pt(k_sqrt_lo[:, None], k_sqrt_hi[:, None], S11)
    W11_iv_lo, W11_iv_hi = su.iv_mul(W11_t_lo, W11_t_hi, k_sqrt_lo[None, :], k_sqrt_hi[None, :])
    W11_iv_lo = np.minimum(W11_iv_lo, W11_iv_lo.T)
    W11_iv_hi = np.maximum(W11_iv_hi, W11_iv_hi.T)
    W_min_lb_iv, _, _ = fast.certify_lambda_min_lb(W11_iv_lo, W11_iv_hi, "W11 > 0")
    W_max_ub_iv, _, _ = fast.certify_lambda_max_ub(W11_iv_lo, W11_iv_hi, "W11 max")
    l2_equiv_cond_iv = iv.sqrt(
        iv.mpf(max(su.iv_hi_f(W_max_ub_iv), alpha_fp))
        / iv.mpf(min(su.iv_lo_f(W_min_lb_iv), alpha_fp))
    )

    # Exact P11 = D11^{-1} S11 (exact integer k2_orb[i] * S11[i, j] in outward intervals):
    P11_lo, P11_hi = su.iv_mul_pt(S11, S11, fast.k2_orb_fp[:, None])
    # Certify ||P11||_2 <= P_op:
    GP_lo, GP_hi = fast.gram_ata(P11_lo, P11_hi)
    lamP_ub, _, _ = fast.certify_lambda_max_ub(GP_lo, GP_hi, "P11^T P11")
    P_op_iv = iv.sqrt(lamP_ub)

    # Midpoint finite Lyapunov block H11 = 0.5 * (P11^T A11 + A11^T P11):
    PA_lo, PA_hi = fast.matmul(P11_lo.T, P11_hi.T, A11_lo, A11_hi)
    H11_lo, H11_hi = symmetrize_iv_half(PA_lo, PA_hi)
    h_min_iv, _, _ = fast.certify_lambda_min_lb(H11_lo, H11_hi, "H11")

    # Midpoint cross-coupling Gram M_cross^T M_cross = (L12s P11 + alpha L21)^T (L12s P11 + alpha L21)
    # Exact algebraic expansion reusing ALREADY computed G12_raw = L12s^T L12s and G21 = L21^T L21:
    #   Gcr = P11^T G12_raw P11 + alpha (P11^T Gmix + Gmix^T P11) + alpha^2 G21,  Gmix = L12s^T L21
    alpha2_fp = float(alpha_frac * alpha_frac)  # exact dyadic 25/16 = 1.5625
    Gmix_lo, Gmix_hi = fast.cross_atb(L12s_lo, L12s_hi, L21_lo, L21_hi)
    PG12_lo, PG12_hi = fast.matmul(P11_lo.T, P11_hi.T, G12_raw_lo, G12_raw_hi)
    Term1_lo, Term1_hi = fast.matmul(PG12_lo, PG12_hi, P11_lo, P11_hi)
    PGm_lo, PGm_hi = fast.matmul(P11_lo.T, P11_hi.T, Gmix_lo, Gmix_hi)
    SymPGm_lo, SymPGm_hi = su.iv_add(PGm_lo, PGm_hi, PGm_lo.T, PGm_hi.T)
    Term2_lo, Term2_hi = su.iv_mul_pt(SymPGm_lo, SymPGm_hi, alpha_fp)
    Term3_lo, Term3_hi = su.iv_mul_pt(G21_lo, G21_hi, alpha2_fp)
    T12s_lo, T12s_hi = su.iv_add(Term1_lo, Term1_hi, Term2_lo, Term2_hi)
    Gcr_lo, Gcr_hi = su.iv_add(T12s_lo, T12s_hi, Term3_lo, Term3_hi)
    Gcr_lo = np.minimum(Gcr_lo, Gcr_lo.T)
    Gcr_hi = np.maximum(Gcr_hi, Gcr_hi.T)
    lam_cr, _, _ = fast.certify_lambda_max_ub(Gcr_lo, Gcr_hi, "M_cross^T M_cross")
    C_lyap_0_iv = iv.sqrt(lam_cr)

    # Linear tangent Lyapunov perturbation over |s| <= delta:
    PBv_lo, PBv_hi = fast.matmul(P11_lo.T, P11_hi.T, Bv11_lo, Bv11_hi)
    Hv11_lo, Hv11_hi = symmetrize_iv_half(PBv_lo, PBv_hi)
    GHv_lo, GHv_hi = fast.gram_ata(Hv11_lo, Hv11_hi)
    lam_Hv, _, _ = fast.certify_lambda_max_ub(GHv_lo, GHv_hi, "Hv11^T Hv11")
    h_v11_iv = iv.sqrt(lam_Hv)

    # Exact Gram expansion for Mv_cross = Bv12s P11 + alpha Bv21 reusing Gb12_raw and Gb21:
    Gvmix_lo, Gvmix_hi = fast.cross_atb(Bv12s_lo, Bv12s_hi, Bv21_lo, Bv21_hi)
    PvG12_lo, PvG12_hi = fast.matmul(P11_lo.T, P11_hi.T, Gb12_raw_lo, Gb12_raw_hi)
    vTerm1_lo, vTerm1_hi = fast.matmul(PvG12_lo, PvG12_hi, P11_lo, P11_hi)
    PvGm_lo, PvGm_hi = fast.matmul(P11_lo.T, P11_hi.T, Gvmix_lo, Gvmix_hi)
    SymPvGm_lo, SymPvGm_hi = su.iv_add(PvGm_lo, PvGm_hi, PvGm_lo.T, PvGm_hi.T)
    vTerm2_lo, vTerm2_hi = su.iv_mul_pt(SymPvGm_lo, SymPvGm_hi, alpha_fp)
    vTerm3_lo, vTerm3_hi = su.iv_mul_pt(Gb21_lo, Gb21_hi, alpha2_fp)
    vT12s_lo, vT12s_hi = su.iv_add(vTerm1_lo, vTerm1_hi, vTerm2_lo, vTerm2_hi)
    Gcrv_lo, Gcrv_hi = su.iv_add(vT12s_lo, vT12s_hi, vTerm3_lo, vTerm3_hi)
    Gcrv_lo = np.minimum(Gcrv_lo, Gcrv_lo.T)
    Gcrv_hi = np.maximum(Gcrv_hi, Gcrv_hi.T)
    lam_crv, _, _ = fast.certify_lambda_max_ub(Gcrv_lo, Gcrv_hi, "Mv_cross^T Mv_cross")
    C_lyap_v_iv = iv.sqrt(lam_crv)

    # Combine uniform-in-s Lyapunov coercivity bounds (Lean Theorem 44):
    h_min_eff_iv = h_min_iv - delta_iv * h_v11_iv
    h_tail_eff_iv = alpha_iv / M_tail_iv - delta_iv * alpha_iv * Sv_inf_iv / Kmin2_iv
    C_lyap_eff_iv = C_lyap_0_iv + delta_iv * C_lyap_v_iv
    P_max_iv = iv.mpf(max(su.iv_hi_f(P_op_iv), alpha_fp))
    eps_rem_iv = iv.mpf(2) * K_quad_iv * r_star_iv * P_max_iv

    a_eff_iv = h_min_eff_iv - eps_rem_iv
    b_eff_iv = h_tail_eff_iv - eps_rem_iv
    if su.iv_lo_f(a_eff_iv) <= 0.05 or su.iv_lo_f(b_eff_iv) <= 0.05:
        return False, {"reason": f"Lyapunov diagonal too small: a={su.iv_lo_f(a_eff_iv):.4f}, b={su.iv_lo_f(b_eff_iv):.4f}"}, a_m, v_m

    sylv_ratio_iv = (C_lyap_eff_iv ** 2) / (iv.mpf(4) * a_eff_iv * b_eff_iv)
    if su.iv_hi_f(sylv_ratio_iv) >= 0.50:
        return False, {"reason": f"Lyapunov Sylvester ratio={su.iv_hi_f(sylv_ratio_iv):.4f} >= 0.50"}, a_m, v_m

    # Certified coercivity constant c_stab and certified spectral/exponential decay rate mu_cert > 0:
    a_lb = iv.mpf(su.iv_lo_f(a_eff_iv))
    b_lb = iv.mpf(su.iv_lo_f(b_eff_iv))
    C_ub = iv.mpf(su.iv_hi_f(C_lyap_eff_iv))
    c_stab_iv = (a_lb + b_lb - iv.sqrt((a_lb - b_lb) ** 2 + C_ub ** 2)) / iv.mpf(2)
    assert su.iv_lo_f(c_stab_iv) > 0.0
    mu_cert_iv = c_stab_iv / V_max_iv
    assert su.iv_lo_f(mu_cert_iv) > 0.0

    # Diagnostic float64 leading eigenvalue of L_{a_m} on H_fin for comparison with mu_cert:
    top_eig_diag = float(np.max(np.linalg.eigvals(-N11_mid).real))

    # ------------------------------------------------------------------
    # Step 5: Uniform-in-s Qualitative 3D Proofs Across [Re_a, Re_b] (Lean Theorem 45)
    # ------------------------------------------------------------------
    U_m_iv = iv.sqrt(sum(iv.mpf(float(a_m[i])) ** 2 for i in range(d)))
    V_m_h1_iv = iv.sqrt(sum(iv.mpf(float(v_m[i])) ** 2 for i in range(d)))
    vg_diff_h1_iv = iv.sqrt(sum(
        (iv.mpf(float(v_m[i])) - (iv.mpf(eng.a_lam1_val_exact_int) if i == eng.lam_idx else iv.mpf("0"))) ** 2
        for i in range(d)
    ))
    R_tot_iv = delta_iv * V_m_h1_iv + r_star_iv
    R_lam_iv = delta_iv * vg_diff_h1_iv + r_star_iv

    # Non-laminar separation uniformly for ALL Re in [Re_a, Re_b]:
    sep_lam_m_iv = iv.sqrt(sum(
        (iv.mpf(float(a_m[i])) - (Re_m_iv * iv.mpf(eng.a_lam1_val_exact_int) if i == eng.lam_idx else iv.mpf("0"))) ** 2
        for i in range(d)
    ))
    assert su.iv_hi_f(R_lam_iv) < su.iv_lo_f(sep_lam_m_iv)

    # Pitchfork twin separation uniformly for ALL Re in [Re_a, Re_b]:
    odd_sq_iv = iv.mpf("0")
    for i in range(d):
        k0 = eng.orbits[i]["k0"]
        if (k0[0] + k0[1]) % 2 != 0:
            odd_sq_iv += iv.mpf(float(a_m[i])) ** 2
    sep_twin_m_iv = iv.mpf(2) * iv.sqrt(odd_sq_iv)
    assert su.iv_hi_f(iv.mpf(2) * R_tot_iv) < su.iv_lo_f(sep_twin_m_iv)

    # Non-planarity (u_z != 0 and dx, dy, dz != 0) uniformly for ALL Re in [Re_a, Re_b]:
    uz_sq_lo = iv.mpf("0")
    dx_sq_lo = iv.mpf("0")
    dy_sq_lo = iv.mpf("0")
    dz_sq_lo = iv.mpf("0")
    for m in range(eng.M_k):
        p = eng.k_list[m]
        p2 = int(eng.P_k2_int[m])
        b_sq_lo_vec = []
        for r in range(3):
            lo_r, hi_r = float(B_m_lo[m, r]), float(B_m_hi[m, r])
            if lo_r <= 0.0 <= hi_r:
                b_sq_lo_vec.append(iv.mpf("0"))
            else:
                b_sq_lo_vec.append(iv.mpf(min(abs(lo_r), abs(hi_r))) ** 2)
        tot_b_sq = b_sq_lo_vec[0] + b_sq_lo_vec[1] + b_sq_lo_vec[2]
        uz_sq_lo += iv.mpf(p2) * b_sq_lo_vec[2]
        dx_sq_lo += iv.mpf(p[0] * p[0]) * tot_b_sq
        dy_sq_lo += iv.mpf(p[1] * p[1]) * tot_b_sq
        dz_sq_lo += iv.mpf(p[2] * p[2]) * tot_b_sq
    uz_lb_iv = iv.sqrt(uz_sq_lo)
    dx_lb_iv = iv.sqrt(dx_sq_lo)
    dy_lb_iv = iv.sqrt(dy_sq_lo)
    dz_lb_iv = iv.sqrt(dz_sq_lo)
    assert su.iv_hi_f(R_tot_iv) < su.iv_lo_f(uz_lb_iv)
    assert su.iv_hi_f(R_tot_iv) < min(su.iv_lo_f(dx_lb_iv), su.iv_lo_f(dy_lb_iv), su.iv_lo_f(dz_lb_iv))

    # Nonzero 3D vortex stretching uniformly for ALL Re in [Re_a, Re_b] (using R_tot_iv!):
    vs_cert = eng.certify_vortex_stretching_witness_150bit(a_m, B_m_lo, B_m_hi, U_m_iv, R_tot_iv)
    if not vs_cert["certified_nonzero_3d_vortex_stretching"]:
        return False, {"reason": f"VS uniform margin < 1 ({vs_cert['safety_margin_ratio']:.3f})"}, a_m, v_m

    elapsed = time.time() - t0
    rec = {
        "Re_a_exact": f"{Re_a.numerator}/{Re_a.denominator}",
        "Re_b_exact": f"{Re_b.numerator}/{Re_b.denominator}",
        "Re_m_exact": f"{Re_m.numerator}/{Re_m.denominator}",
        "delta_exact": f"{delta.numerator}/{delta.denominator}",
        "Re_a": Re_a_fp,
        "Re_b": Re_b_fp,
        "Re_m": Re_m_fp,
        "delta": delta_fp,
        "runtime_seconds": round(elapsed, 2),
        "audits": {
            "adjoint_overlap_A11": adj_u_ok,
            "adjoint_overlap_Bv11": adj_v_ok,
            "independent_150bit_mpiv_audit": audit_150_ok,
        },
        "continuation_bounds": {
            "M_R_ub": su.iv_hi_f(M_R_iv),
            "M_tail_ub": su.iv_hi_f(M_tail_iv),
            "gamma_ub": su.iv_hi_f(gamma_iv),
            "M_tot_ub": su.iv_hi_f(M_tot_iv),
            "beta11_ub": su.iv_hi_f(beta11_iv),
            "beta12_ub": su.iv_hi_f(beta12_iv),
            "beta21_ub": su.iv_hi_f(beta21_iv),
            "beta22_ub": su.iv_hi_f(beta22_iv),
            "W1_ub": su.iv_hi_f(W1_iv),
            "Z1_ub": su.iv_hi_f(Z1_iv),
            "y0_ub": su.iv_hi_f(y0_iv),
            "y1_ub": su.iv_hi_f(y1_iv),
            "y2_ub": su.iv_hi_f(y2_iv),
            "Y0_ub": su.iv_hi_f(Y0_iv),
            "r_star_ub": su.iv_hi_f(r_star_iv),
            "R_uniq_lb": su.iv_lo_f(R_uniq_iv),
            "kappa_cont_ub": su.iv_hi_f(kappa_cont_iv),
            "kappa_cont_margin": 1.0 / su.iv_hi_f(kappa_cont_iv),
            "q_contraction_ub": su.iv_hi_f(q_contr_iv),
            "lipschitz_w_ub": su.iv_hi_f(L_lip_iv),
            "certified_continuous_subinterval": True,
        },
        "lyapunov_stability_bounds": {
            "alpha_exact": f"{alpha_frac.numerator}/{alpha_frac.denominator}",
            "S_min_lb": su.iv_lo_f(S_min_lb_iv),
            "S_max_ub": su.iv_hi_f(S_max_ub_iv),
            "V_max_ub": su.iv_hi_f(V_max_iv),
            "W_min_lb": su.iv_lo_f(W_min_lb_iv),
            "W_max_ub": su.iv_hi_f(W_max_ub_iv),
            "l2_equiv_cond_ub": su.iv_hi_f(l2_equiv_cond_iv),
            "P_op_ub": su.iv_hi_f(P_op_iv),
            "h_min_lb": su.iv_lo_f(h_min_iv),
            "h_v11_ub": su.iv_hi_f(h_v11_iv),
            "C_lyap_0_ub": su.iv_hi_f(C_lyap_0_iv),
            "C_lyap_v_ub": su.iv_hi_f(C_lyap_v_iv),
            "eps_rem_ub": su.iv_hi_f(eps_rem_iv),
            "a_eff_lb": su.iv_lo_f(a_eff_iv),
            "b_eff_lb": su.iv_lo_f(b_eff_iv),
            "C_lyap_eff_ub": su.iv_hi_f(C_lyap_eff_iv),
            "sylvester_ratio_ub": su.iv_hi_f(sylv_ratio_iv),
            "sylvester_safety_margin": 1.0 / su.iv_hi_f(sylv_ratio_iv),
            "c_stab_lb": su.iv_lo_f(c_stab_iv),
            "mu_cert_decay_rate_lb": su.iv_lo_f(mu_cert_iv),
            "diagnostic_top_eig_Re": top_eig_diag,
            "certified_infinite_dim_spectral_and_lyapunov_stability": True,
        },
        "uniform_qualitative_proofs": {
            "U_m_H1": su.iv_hi_f(U_m_iv),
            "sep_lam_m_lb": su.iv_lo_f(sep_lam_m_iv),
            "R_lam_ub": su.iv_hi_f(R_lam_iv),
            "non_laminar_uniform_margin": su.iv_lo_f(sep_lam_m_iv) / su.iv_hi_f(R_lam_iv),
            "sep_twin_m_lb": su.iv_lo_f(sep_twin_m_iv),
            "R_tot_ub": su.iv_hi_f(R_tot_iv),
            "twin_uniform_margin": su.iv_lo_f(sep_twin_m_iv) / (2.0 * su.iv_hi_f(R_tot_iv)),
            "uz_uniform_lb": su.iv_lo_f(uz_lb_iv) - su.iv_hi_f(R_tot_iv),
            "dx_dy_dz_uniform_lb": [
                su.iv_lo_f(dx_lb_iv) - su.iv_hi_f(R_tot_iv),
                su.iv_lo_f(dy_lb_iv) - su.iv_hi_f(R_tot_iv),
                su.iv_lo_f(dz_lb_iv) - su.iv_hi_f(R_tot_iv),
            ],
            "vortex_stretching_uniform_witness": vs_cert,
            "certified_uniform_3d_multiplicity_and_stretching": True,
        },
    }
    return True, rec, a_m, v_m


def certify_boundary_gluing(rec_L, a_L, v_L, rec_R, a_R, v_R):
    """
    Rigorous 150-bit boundary gluing check (Lean Theorem 42) between adjacent
    subintervals I_L = [a_L, b] and I_R = [b, c_R] at shared exact dyadic boundary b.
    """
    assert rec_L["Re_b_exact"] == rec_R["Re_a_exact"]
    dL = Fraction(rec_L["delta_exact"])
    dR = Fraction(rec_R["delta_exact"])
    dL_iv, _ = verify_exact_dyadic(dL)
    dR_iv, _ = verify_exact_dyadic(dR)

    diff_sq_iv = iv.mpf("0")
    for i in range(len(a_L)):
        uL_b = iv.mpf(float(a_L[i])) + dL_iv * iv.mpf(float(v_L[i]))
        uR_b = iv.mpf(float(a_R[i])) - dR_iv * iv.mpf(float(v_R[i]))
        diff_sq_iv += (uL_b - uR_b) ** 2
    d_glue_iv = iv.sqrt(diff_sq_iv)

    rL_iv = iv.mpf(rec_L["continuation_bounds"]["r_star_ub"])
    rR_iv = iv.mpf(rec_R["continuation_bounds"]["r_star_ub"])
    RuL_iv = iv.mpf(rec_L["continuation_bounds"]["R_uniq_lb"])
    RuR_iv = iv.mpf(rec_R["continuation_bounds"]["R_uniq_lb"])

    lhs_LR = su.iv_hi_f(d_glue_iv + rR_iv)
    lhs_RL = su.iv_hi_f(d_glue_iv + rL_iv)
    rhs_L = su.iv_lo_f(RuL_iv)
    rhs_R = su.iv_lo_f(RuR_iv)
    assert lhs_LR < rhs_L and lhs_RL < rhs_R, (
        f"Boundary gluing FAILED at Re={rec_L['Re_b_exact']}: "
        f"d+rR={lhs_LR:.3e} vs RuL={rhs_L:.3e}, d+rL={lhs_RL:.3e} vs RuR={rhs_R:.3e}"
    )
    return {
        "boundary_Re_exact": rec_L["Re_b_exact"],
        "boundary_Re_float": rec_L["Re_b"],
        "center_discrepancy_d_glue_ub": su.iv_hi_f(d_glue_iv),
        "d_glue_plus_rR_ub": lhs_LR,
        "R_uniq_L_lb": rhs_L,
        "margin_L": rhs_L / lhs_LR,
        "d_glue_plus_rL_ub": lhs_RL,
        "R_uniq_R_lb": rhs_R,
        "margin_R": rhs_R / lhs_RL,
        "certified_glued_unique": True,
    }


# =============================================================================
# 3. Publication 6-Panel Figure (`V_continuous_branch_stability_cap.png`)
# =============================================================================

def generate_stage_v_figure(sub_records, glue_records, Re_c_mid, sigma_lam_mid):
    fig, axes = plt.subplots(2, 3, figsize=(18, 10.5), dpi=160)
    plt.subplots_adjust(hspace=0.35, wspace=0.28, top=0.90, bottom=0.07, left=0.06, right=0.97)
    fig.suptitle(
        "Stage V (v6.0): Rigorous Continuous-Branch & Infinite-Dimensional Lyapunov Stability CAP on $\\mathbb{T}^3$ ($\\mathrm{Re} \\in [17/4, 5]$)",
        fontsize=14, fontweight="bold", y=0.965,
    )

    Re_ms = np.array([r["Re_m"] for r in sub_records])
    Re_as = np.array([r["Re_a"] for r in sub_records])
    Re_bs = np.array([r["Re_b"] for r in sub_records])
    seps = np.array([r["uniform_qualitative_proofs"]["sep_lam_m_lb"] for r in sub_records])
    r_stars = np.array([r["continuation_bounds"]["r_star_ub"] for r in sub_records])
    R_uniqs = np.array([r["continuation_bounds"]["R_uniq_lb"] for r in sub_records])
    kappas = np.array([r["continuation_bounds"]["kappa_cont_ub"] for r in sub_records])
    Z1s = np.array([r["continuation_bounds"]["Z1_ub"] for r in sub_records])
    mu_certs = np.array([r["lyapunov_stability_bounds"]["mu_cert_decay_rate_lb"] for r in sub_records])
    top_eigs = np.array([r["lyapunov_stability_bounds"]["diagnostic_top_eig_Re"] for r in sub_records])
    sylv_ratios = np.array([r["lyapunov_stability_bounds"]["sylvester_ratio_ub"] for r in sub_records])
    vs_margins = np.array([r["uniform_qualitative_proofs"]["vortex_stretching_uniform_witness"]["safety_margin_ratio"] for r in sub_records])

    # Panel V1: Certified Continuous 3D Pitchfork Branch & Dyadic Cover [17/4, 5]
    ax = axes[0, 0]
    for j, r in enumerate(sub_records):
        color = "#dbeafe" if j % 2 == 0 else "#eff6ff"
        ax.axvspan(r["Re_a"], r["Re_b"], color=color, alpha=0.85, zorder=0)
    ax.axvline(Re_c_mid, color="#dc2626", ls="--", lw=1.6, label=f"Certified $\\mathrm{{Re}}_c \\approx {Re_c_mid:.4f}$")
    ax.plot([4.0, Re_c_mid], [0.0, 0.0], color="#15803d", lw=2.5, label="$\\mathbf{u}_{\\mathrm{lam}}$ (stable)")
    ax.plot([Re_c_mid, 5.05], [0.0, 0.0], color="#dc2626", lw=2.2, ls=":", label="$\\mathbf{u}_{\\mathrm{lam}}$ (certified unstable)")
    ax.plot(Re_ms, seps, color="#1d4ed8", lw=2.6, label="Certified continuous $\\mathbf{u}^*_+(\\mathrm{Re})$")
    ax.plot(Re_ms, -seps, color="#7c3aed", lw=2.6, label="Certified twin $\\mathbf{u}^*_- = T_{\\pi,\\pi}\\mathbf{u}^*_+$")
    ax.scatter(Re_ms, seps, color="#1d4ed8", s=24, zorder=4)
    ax.scatter(Re_ms, -seps, color="#7c3aed", s=24, zorder=4)
    ax.set_xlim(4.02, 5.05)
    ax.set_xlabel("Reynolds Number $\\mathrm{Re}$")
    ax.set_ylabel("Signed $\\dot{H}^1$ Separation $\\pm \\|\\mathbf{u}^* - \\mathbf{u}_{\\mathrm{lam}}\\|_{\\dot{H}^1}$")
    ax.set_title(f"(V1) Certified Continuous 3D Branch ({len(sub_records)} Glued Dyadic Subintervals)")
    ax.grid(True, alpha=0.25)
    ax.legend(fontsize=8, loc="upper left")

    # Panel V2: Parameter-Uniform Contraction (kappa_cont & Z1 < 1)
    ax = axes[0, 1]
    ax.semilogy(Re_ms, kappas, "o-", color="#1d4ed8", lw=2.0, ms=5, label="$\\kappa_{\\mathrm{cont}} < 1$ (Chord Kantorovich)")
    ax.semilogy(Re_ms, Z1s, "s-", color="#0f766e", lw=2.0, ms=5, label="$Z_1 = \\delta W_1 < 1$ (Tangent bound)")
    ax.axhline(1.0, color="#dc2626", ls="--", lw=1.6, label="Certification Threshold ($= 1$)")
    ax.fill_between([4.23, 5.02], 1.0, 2.5, color="#fee2e2", alpha=0.5)
    ax.set_xlim(4.23, 5.02)
    ax.set_ylim(1e-2, 2.0)
    ax.set_xlabel("Reynolds Number $\\mathrm{Re}$")
    ax.set_ylabel("Certified Upper Bound (log scale)")
    ax.set_title(f"(V2) Uniform Chord Contraction ($\\max\\,\\kappa_{{\\mathrm{{cont}}}} = {np.max(kappas):.3f} < 1$)")
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(fontsize=8.5, loc="lower right")

    # Panel V3: Certified Ball Radius r* vs Uniqueness Radius R_uniq & Boundary Gluing
    ax = axes[0, 2]
    b_Res = np.array([g["boundary_Re_float"] for g in glue_records])
    d_glues = np.array([g["center_discrepancy_d_glue_ub"] for g in glue_records])
    ax.semilogy(Re_ms, R_uniqs, "^-", color="#15803d", lw=2.0, ms=5, label="Uniqueness radius $R_{\\mathrm{uniq}}$ (lower bd)")
    ax.semilogy(Re_ms, r_stars, "o-", color="#1d4ed8", lw=2.0, ms=5, label="Existence ball $r^*$ (upper bd)")
    ax.semilogy(b_Res, d_glues, "D-", color="#d97706", lw=1.8, ms=4.5, label="Junction discrepancy $d_{\\mathrm{glue}}$")
    ax.set_xlim(4.23, 5.02)
    ax.set_xlabel("Reynolds Number $\\mathrm{Re}$")
    ax.set_ylabel("$\\dot{H}^1$ Radius / Discrepancy (log scale)")
    min_glue_m = min(min(g["margin_L"], g["margin_R"]) for g in glue_records)
    ax.set_title(f"(V3) Exact Boundary Gluing (Min Margin $= {min_glue_m:.1f}\\times$, Zero Jumps)")
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(fontsize=8.5, loc="best")

    # Panel V4: Infinite-Dimensional Exchange of Stability (Spectral Bound Re(lambda) <= -mu_cert < 0)
    ax = axes[1, 0]
    ax.axhline(0.0, color="black", lw=1.2)
    ax.fill_between([4.23, 5.02], 0.0, 0.14, color="#fee2e2", alpha=0.55, label="Unstable Half-Plane $\\mathrm{Re}(\\lambda) > 0$")
    ax.scatter([4.25], [sigma_lam_mid], color="#dc2626", s=95, marker="*", zorder=6,
               label=f"Laminar $\\sigma^*(17/4) = +{sigma_lam_mid:.4f}$ (certified)")
    # Step plot of uniform certified bound -mu_cert on each subinterval [Re_a, Re_b]
    for j, r in enumerate(sub_records):
        lbl = "Certified $\\sup\\,\\mathrm{Re}\\,\\sigma(\\mathcal{L}_{u^*}) \\leq -\\mu_{\\mathrm{cert}}$" if j == 0 else None
        ax.plot([r["Re_a"], r["Re_b"]], [-mu_certs[j], -mu_certs[j]], color="#15803d", lw=3.0, label=lbl)
        ax.fill_between([r["Re_a"], r["Re_b"]], -0.82, -mu_certs[j], color="#dcfce7", alpha=0.55)
    ax.plot(Re_ms, top_eigs, "o--", color="#1d4ed8", lw=1.6, ms=4.5, label="Leading finite eig $\\lambda_1(\\mathcal{L}_{\\bar{u}})$ (diag.)")
    ax.set_xlim(4.23, 5.02)
    ax.set_ylim(-0.80, 0.12)
    ax.set_xlabel("Reynolds Number $\\mathrm{Re}$")
    ax.set_ylabel("Spectral Real Part $\\mathrm{Re}(\\lambda)$")
    ax.set_title(f"(V4) Infinite-Dim Exchange of Stability ($\\min\\,\\mu_{{\\mathrm{{cert}}}} = {np.min(mu_certs):.4f} > 0$)")
    ax.grid(True, alpha=0.25)
    ax.legend(fontsize=8, loc="lower left")

    # Panel V5: Block Lyapunov Sylvester Ratio C_eff^2 / (4 a_eff b_eff) << 1
    ax = axes[1, 1]
    ax.semilogy(Re_ms, sylv_ratios, "s-", color="#7c3aed", lw=2.0, ms=5,
                label="Sylvester ratio $C_{\\mathrm{eff}}^2 / (4 a_{\\mathrm{eff}} b_{\\mathrm{eff}})$")
    ax.axhline(1.0, color="#dc2626", ls="--", lw=1.6, label="Lyapunov Stability Threshold ($= 1$)")
    ax.fill_between([4.23, 5.02], 1.0, 3.0, color="#fee2e2", alpha=0.5)
    ax.set_xlim(4.23, 5.02)
    ax.set_ylim(1e-3, 2.5)
    ax.set_xlabel("Reynolds Number $\\mathrm{Re}$")
    ax.set_ylabel("Sylvester Coercivity Ratio (log scale)")
    ax.set_title(f"(V5) Block Lyapunov Coercivity (Min Margin $= {1.0/np.max(sylv_ratios):.1f}\\times$)")
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(fontsize=8.5, loc="center right")

    # Panel V6: Uniform-in-Re Qualitative 3D Multiplicity & Vortex Stretching Margins
    ax = axes[1, 2]
    nonlam_m = np.array([r["uniform_qualitative_proofs"]["non_laminar_uniform_margin"] for r in sub_records])
    twin_m = np.array([r["uniform_qualitative_proofs"]["twin_uniform_margin"] for r in sub_records])
    ax.semilogy(Re_ms, nonlam_m, "o-", color="#0f766e", lw=2.0, ms=4.5, label="Non-laminar margin ($\\forall\\,\\mathrm{Re}\\in I_j$)")
    ax.semilogy(Re_ms, twin_m, "^-", color="#1d4ed8", lw=2.0, ms=4.5, label="Pitchfork twin margin ($\\forall\\,\\mathrm{Re}\\in I_j$)")
    ax.semilogy(Re_ms, vs_margins, "D-", color="#b45309", lw=2.0, ms=4.5, label="3D Vortex-stretching witness margin")
    ax.axhline(1.0, color="#dc2626", ls="--", lw=1.4, label="Strict Positivity Threshold ($= 1$)")
    ax.set_xlim(4.23, 5.02)
    ax.set_xlabel("Reynolds Number $\\mathrm{Re}$")
    ax.set_ylabel("Certified Safety Margin (log scale)")
    ax.set_title(f"(V6) Uniform 3D Multiplicity & Stretching (Min VS $= {np.min(vs_margins):.1f}\\times$)")
    ax.grid(True, which="both", alpha=0.25)
    ax.legend(fontsize=8, loc="best")

    out_path = os.path.join(OUT_DIR, "V_continuous_branch_stability_cap.png")
    fig.savefig(out_path, dpi=160)
    plt.close(fig)
    if os.path.isdir(ART_DIR):
        import shutil
        shutil.copy2(out_path, os.path.join(ART_DIR, "V_continuous_branch_stability_cap.png"))
    return out_path


# =============================================================================
# 4. Main Execution Driver
# =============================================================================

_GLOBAL_FAST = None
_GLOBAL_KQUAD = None


def _worker_certify_subinterval(job):
    j, Re_a, Re_b, a_init, run_audit = job
    ok, rec, a_m, v_m = certify_subinterval(
        _GLOBAL_FAST, Re_a, Re_b, a_init, _GLOBAL_KQUAD, run_150bit_audit=run_audit
    )
    if ok:
        cb = rec["continuation_bounds"]
        lb = rec["lyapunov_stability_bounds"]
        print(
            f"   (done #{j+1:2d}) [{float(Re_a):7.5f}, {float(Re_b):7.5f}] "
            f"kap={cb['kappa_cont_ub']:.3f} sylv={lb['sylvester_ratio_ub']:.4f} "
            f"mu>={lb['mu_cert_decay_rate_lb']:.4f} ({rec['runtime_seconds']:.1f}s)",
            flush=True,
        )
    return ok, rec, a_m, v_m


def main():
    t_all = time.time()
    print("=" * 80)
    print("STAGE V (v6.0): CONTINUOUS-BRANCH & INFINITE-DIM LYAPUNOV STABILITY CAP")
    print("=" * 80)

    # 1) Rigorous 150-bit Sobolev-Epstein constant K_quad (Lean Theorem 40):
    K_quad_res = su.certify_epstein_zeta_K_quad_150bit(R_box=80)
    K_quad_iv = K_quad_res.pop("K_quad_iv")
    print(f"[1/5] Rigorous Epstein-Zeta K_quad <= {su.iv_hi_f(K_quad_iv):.8f}")

    # 2) Rigorous 150-bit laminar pitchfork threshold Re_c & instability at 17/4:
    lam_res = su.certify_laminar_bifurcation_and_instability_150bit(Re_target_frac=Fraction(17, 4), Kz_cut=16)
    Re_c_mid = lam_res["Re_c_mid"]
    sigma_lam_mid = lam_res["sigma_star_mid"]
    print(f"[2/5] Laminar Re_c ~ {Re_c_mid:.10f}, unstable eig sigma*(17/4) ~ +{sigma_lam_mid:.10f}")

    # 3) Build G16 sparse Fourier engine & audited ZERO-BLAS C kernel wrapper:
    eng = su.G16SparseFourierCAP(K_cut=8.5)
    fast = FastZeroBlasIV(eng)
    print(f"[3/5] G16 Engine + ZERO-BLAS C Kernels ready: d={eng.d}, M_k={eng.M_k}, n_tail_orb={eng.n_tail_orb}")

    # Initial 3D branch point at Re = 4.25:
    a_lam = 4.25 * eng.a_lam1_fp
    A_lam = eng.eval_A11_fp(eng.coeffs_to_B_fp(a_lam))
    M_lam = -(fast.sqrt_k2[:, None] * A_lam * fast.sqrt_k2[None, :])
    vals, vecs = np.linalg.eig(M_lam)
    v_unst = vecs[:, np.argmax(vals.real)].real * fast.sqrt_k2
    v_unst /= np.linalg.norm(v_unst)
    a_curr = eng.solve_branch_point_fp(4.25, a_lam + 1.5 * v_unst)
    assert np.linalg.norm(a_curr - a_lam) > 1.0

    # Exact dyadic cover of [17/4, 5] = [4.25, 5.00]:
    intervals = []
    # [4.25, 4.375]: 8 subintervals of width 1/64
    for i in range(8):
        intervals.append((Fraction(17, 4) + Fraction(i, 64), Fraction(17, 4) + Fraction(i + 1, 64)))
    # [4.375, 4.625]: 8 subintervals of width 1/32
    for i in range(8):
        intervals.append((Fraction(35, 8) + Fraction(i, 32), Fraction(35, 8) + Fraction(i + 1, 32)))
    # [4.625, 5.000]: 6 subintervals of width 1/16
    for i in range(6):
        intervals.append((Fraction(37, 8) + Fraction(i, 16), Fraction(37, 8) + Fraction(i + 1, 16)))
    assert intervals[0][0] == Fraction(17, 4) and intervals[-1][1] == Fraction(5, 1)

    # Fast float64 branch pre-trace so all subintervals can be certified in parallel:
    a_inits = []
    a_trace = a_curr.copy()
    for Re_a, Re_b in intervals:
        Re_m_fp = float((Re_a + Re_b) / 2)
        a_trace = eng.solve_branch_point_fp(Re_m_fp, a_trace)
        a_inits.append(a_trace.copy())

    n_workers = min(os.cpu_count() or 1, 2)
    print(f"[4/5] Certifying ENTIRE continuum Re in [17/4, 5] ({len(intervals)} exact dyadic subintervals across {n_workers} workers)...")

    import multiprocessing as mp
    global _GLOBAL_FAST, _GLOBAL_KQUAD
    _GLOBAL_FAST = fast
    _GLOBAL_KQUAD = K_quad_iv

    jobs = [
        (j, intervals[j][0], intervals[j][1], a_inits[j], (j == 0 or j == len(intervals) - 1))
        for j in range(len(intervals))
    ]
    ctx = mp.get_context("fork")
    with ctx.Pool(processes=n_workers) as pool:
        raw_results = pool.map(_worker_certify_subinterval, jobs)

    # Assemble ordered records (with sequential exact dyadic bisection fallback if any subinterval needed it):
    sub_records = []
    sub_centers = []
    sub_tangents = []
    for j, (ok, rec, a_m, v_m) in enumerate(raw_results):
        Re_a, Re_b = intervals[j]
        if ok:
            sub_records.append(rec)
            sub_centers.append(a_m)
            sub_tangents.append(v_m)
            cb = rec["continuation_bounds"]
            lb = rec["lyapunov_stability_bounds"]
            vq = rec["uniform_qualitative_proofs"]["vortex_stretching_uniform_witness"]
            print(
                f"   [{len(sub_records):2d}] [{float(Re_a):7.5f}, {float(Re_b):7.5f}] "
                f"Z1={cb['Z1_ub']:.3f} kap={cb['kappa_cont_ub']:.3f} "
                f"r*={cb['r_star_ub']:.2e} Ru={cb['R_uniq_lb']:.2e} | "
                f"sylv={lb['sylvester_ratio_ub']:.4f} mu>={lb['mu_cert_decay_rate_lb']:.4f} "
                f"VS={vq['safety_margin_ratio']:.1f}x ({rec['runtime_seconds']:.1f}s)"
            )
        else:
            q_sub = [(Re_a, (Re_a + Re_b) / 2), ((Re_a + Re_b) / 2, Re_b)]
            a_loc = a_inits[j].copy()
            while q_sub:
                ra, rb = q_sub.pop(0)
                ok2, rec2, am2, vm2 = certify_subinterval(
                    fast, ra, rb, a_loc, K_quad_iv, run_150bit_audit=(ra == Fraction(17, 4) or rb == Fraction(5, 1))
                )
                if not ok2:
                    rm = (ra + rb) / 2
                    q_sub.insert(0, (rm, rb))
                    q_sub.insert(0, (ra, rm))
                    continue
                sub_records.append(rec2)
                sub_centers.append(am2)
                sub_tangents.append(vm2)
                a_loc = am2.copy()

    # Verify exact partition coverage of [17/4, 5]:
    assert sub_records[0]["Re_a_exact"] == "17/4"
    assert sub_records[-1]["Re_b_exact"] == "5/1"
    for j in range(len(sub_records) - 1):
        assert sub_records[j]["Re_b_exact"] == sub_records[j + 1]["Re_a_exact"]

    # 5) Exact boundary gluing across all interior junctions (Lean Theorem 42):
    print(f"[5/5] Certifying exact boundary gluing across all {len(sub_records) - 1} interior junctions...")
    glue_records = []
    for j in range(len(sub_records) - 1):
        g = certify_boundary_gluing(
            sub_records[j], sub_centers[j], sub_tangents[j],
            sub_records[j + 1], sub_centers[j + 1], sub_tangents[j + 1],
        )
        glue_records.append(g)

    min_glue_margin = min(min(g["margin_L"], g["margin_R"]) for g in glue_records)
    max_kappa = max(r["continuation_bounds"]["kappa_cont_ub"] for r in sub_records)
    max_Z1 = max(r["continuation_bounds"]["Z1_ub"] for r in sub_records)
    max_sylv = max(r["lyapunov_stability_bounds"]["sylvester_ratio_ub"] for r in sub_records)
    min_mu = min(r["lyapunov_stability_bounds"]["mu_cert_decay_rate_lb"] for r in sub_records)
    max_mu = max(r["lyapunov_stability_bounds"]["mu_cert_decay_rate_lb"] for r in sub_records)
    min_vs_margin = min(
        r["uniform_qualitative_proofs"]["vortex_stretching_uniform_witness"]["safety_margin_ratio"]
        for r in sub_records
    )
    min_nonlam_margin = min(r["uniform_qualitative_proofs"]["non_laminar_uniform_margin"] for r in sub_records)
    min_twin_margin = min(r["uniform_qualitative_proofs"]["twin_uniform_margin"] for r in sub_records)
    total_runtime = round(time.time() - t_all, 2)

    cert_payload = {
        "stage": "V",
        "title": "Rigorous Continuous-Branch & Infinite-Dimensional Lyapunov Stability CAP for Forced 3D Steady Navier-Stokes on T^3",
        "pde": "-Delta u + P((u . grad) u) = 4 Re (sin 2z, -sin 2z, 0) on T^3 = [0, 2*pi]^3, dmu = dx/(2*pi)^3, nu = 1",
        "symmetry_group": "G_16 = <P_inv, S_180, Q_bridge90> (order 16, D_4 x C_2); T_{pi,pi} gives unitarily similar pitchfork twin",
        "continuum_interval_exact": ["17/4", "5/1"],
        "continuum_interval_float": [4.25, 5.0],
        "lean4_theorems_bridged": [
            "Theorem 36: preconditioned_schur_neumann_block_invertibility",
            "Theorem 37: lax_milgram_tail_coercivity_resolvent_bound",
            "Theorem 38: g16_symmetry_group_leray_equivariance_and_laminar_exactness",
            "Theorem 40: epstein_zeta_3d_shell_tail_bound",
            "Theorem 41: parameter_uniform_chord_kantorovich_branch_certificate",
            "Theorem 42: certified_branch_subinterval_gluing_uniqueness",
            "Theorem 43: preconditioned_tangent_operator_block_norm_bound",
            "Theorem 44: infinite_dim_lyapunov_spectral_stability_and_decay",
            "Theorem 45: uniform_interval_qualitative_branch_properties",
        ],
        "honest_scope_disclaimer": (
            "Certifies a continuous smooth (C^infty in space and Re) 3D branch u^*_+(Re) and twin u^*_-(Re), "
            "three pairwise distinct smooth solutions in H_{G16}, nonzero 3D vortex stretching, and "
            "infinite-dimensional asymptotic linear/Lyapunov stability (Re(lambda) <= -mu_cert(Re) < 0, "
            "ruling out both steady and Hopf instabilities inside H_{G16}) for ALL Re in [17/4, 5] for the "
            "forced steady 3D Navier-Stokes PDE on T^3. Does NOT address the unforced Clay Millennium Problem."
        ),
        "K_quad_150bit": K_quad_res,
        "laminar_instability_150bit": lam_res,
        "global_summary": {
            "num_certified_dyadic_subintervals": len(sub_records),
            "num_certified_boundary_gluings": len(glue_records),
            "max_Z1_across_continuum": max_Z1,
            "max_kappa_cont_across_continuum": max_kappa,
            "min_kantorovich_margin_across_continuum": 1.0 / max_kappa,
            "min_gluing_margin_across_continuum": min_glue_margin,
            "max_lyapunov_sylvester_ratio_across_continuum": max_sylv,
            "min_lyapunov_safety_margin_across_continuum": 1.0 / max_sylv,
            "min_certified_spectral_decay_rate_mu_cert": min_mu,
            "max_certified_spectral_decay_rate_mu_cert": max_mu,
            "min_uniform_non_laminar_margin": min_nonlam_margin,
            "min_uniform_twin_margin": min_twin_margin,
            "min_uniform_3d_vortex_stretching_margin": min_vs_margin,
            "all_continuum_subintervals_certified": True,
            "all_boundary_gluings_certified": True,
            "infinite_dim_exchange_of_stability_certified": True,
            "total_runtime_seconds": total_runtime,
        },
        "certified_subintervals": sub_records,
        "certified_boundary_gluings": glue_records,
    }

    # Sign JSON payload with SHA-256 BEFORE plotting:
    canonical = json.dumps(cert_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    sha256_hex = hashlib.sha256(canonical).hexdigest()
    cert_payload["sha256_fingerprint"] = sha256_hex

    cert_path = os.path.join(OUT_DIR, "g16_3d_ns_continuous_branch_stability_cert_128bit.json")
    with open(cert_path, "w", encoding="utf-8") as f:
        json.dump(cert_payload, f, indent=2)
    print(f"\nSAVED SHA-256 CERTIFICATE: {cert_path}")
    print(f"SHA-256: {sha256_hex}")

    # Generate 6-panel publication figure:
    fig_path = generate_stage_v_figure(sub_records, glue_records, Re_c_mid, sigma_lam_mid)
    print(f"SAVED 6-PANEL FIGURE:      {fig_path}")
    print("=" * 80)
    print(f"ALL {len(sub_records)} DYADIC SUBINTERVALS + {len(glue_records)} GLUINGS + INFINITE-DIM LYAPUNOV STABILITY PASSED!")
    print(f"  max kappa_cont = {max_kappa:.4f} (min margin {1.0/max_kappa:.2f}x)")
    print(f"  min glue margin = {min_glue_margin:.2f}x")
    print(f"  max Sylvester ratio = {max_sylv:.5f} (min margin {1.0/max_sylv:.1f}x)")
    print(f"  certified decay rate mu_cert(Re) in [{min_mu:.5f}, {max_mu:.5f}] > 0 across ALL Re in [4.25, 5.00]")
    print(f"  min uniform 3D vortex stretching margin = {min_vs_margin:.1f}x")
    print(f"  total runtime = {total_runtime:.1f}s")
    print("=" * 80)


if __name__ == "__main__":
    main()
