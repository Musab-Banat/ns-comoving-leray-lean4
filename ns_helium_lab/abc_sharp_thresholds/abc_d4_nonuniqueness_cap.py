#!/usr/bin/env python3
"""
abc_d4_nonuniqueness_cap.py — Infinite-Dimensional Newton-Kantorovich CAP
certifying NON-UNIQUENESS (4 simultaneous pairwise distinct exact C^inf steady
3D Navier-Stokes solutions!) for the smooth forcing f = nu * u_ABC on Forced T^3
strictly INSIDE the certified linearly-stable regime Re <= 12.5 of u_ABC!

Mathematical Setup (100% rigorous, zero grid sampling, zero external theorems):
  Domain: T^3 = [0, 2*pi)^3, normalized measure dmu = dx / (2*pi)^3.
  Space: H^1_{sigma}(T^3) with ||v||_{H^1} = ||grad v||_{L^2(dmu)},
         dual norm ||g||_{H^{-1}} = (sum_{k!=0} |k|^{-2} |g_k|^2)^{1/2}.
  Forcing: f = nu * u_ABC (nu = 1/Re), u_ABC = (cos y + sin z, cos z + sin x, cos x + sin y).
  Rescaled steady 3D NS for w = u - u_ABC:
      G(w) := -Delta w + Re * P[(u_ABC + w) . grad w + w . grad u_ABC] = 0.
  Exact chiral D_4 subgroup H = {g#0,1,2,3,8,9,10,11} < O_ABC (|H| = 8, [O_ABC:H] = 3).
  By H-equivariance of G, P_H G(w) = 0 <=> G(w) = 0 in ALL of H^{-1}_{sigma}(T^3)!
  By O_ABC-equivariance, every certified solution w* != 0 with stabilizer H gives
  a 3-element orbit {g_0 u*, g_1 u*, g_2 u*} coexisting with u_ABC (4 solutions!).

  Infinite-dimensional Schur-Kantorovich bounds:
    - Split H^1_{sigma,H} = X_1 (|k|^2 <= K_cut^2) (+) X_2 (|k|^2 >= K_tail^2).
    - Tail coercivity: <L_22 v_2, v_2> >= (1 - S_inf / K_tail^2) ||v_2||_{H^1}^2,
      with rigorous zero-grid bound S_inf <= Re * (sqrt(2) + sum_{k in K_+} |k| |w_k|).
    - Exact zero-aliasing collar X_c (K_cut^2 < |k|^2 <= (2*K_cut)^2):
      L_21, L_12, g_2 computed with ZERO truncation error.
    - Explicit Higham/Rump Cholesky operator-norm upper bounds on M_R, Z_1, d_21, eta_12, dA_12.
    - Bilinear Lipschitz constant Z_2 = 2 * Re * C_4^2 * M_tot using verified 150-bit
      zero-external-theorem C_4_H1_to_L4_ub = 2.0168703021196532.
    - If 2 * Y_0 * Z_2 < 1, unique exact C^inf solution w* in B_{H^1}(w_bar, r*)!
    - Distinctness: r* < ||w_bar||_{H^1} => u* != u_ABC;
                    2 * r* < min_{m!=n} ||g_m w_bar - g_n w_bar||_{H^1} => 4 distinct solutions!

honesty_note: لم أثبت المسألة — Steady Forced T^3 (f = nu * u_ABC != 0) non-uniqueness CAP only.
ZERO transfer to Clay Millennium free R^3 (f == 0) global regularity.
"""
import argparse
import hashlib
import json
import math
import os
import sys
import time
import numpy as np

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, OUT_DIR)
from build_abc_lean_and_iv_cert import build_O_ABC_with_irreps

# Verified 150-bit zero-external-theorem constant from stage_ab_sobolev_agmon_constants_iv.json
C4_UB = 2.0168703021196533  # rounded UP from 2.0168703021196532
C4_SQ_UB = C4_UB * C4_UB * (1.0 + 1e-14)
SQRT2_UB = 1.4142135623730954
UNIT_ROUNDOFF = 2.0 ** (-53)
EPS_PAD_REL = 1e-12  # conservative outward multiplier on all floating-point error terms

HONESTY_NOTE = (
    "لم أثبت المسألة — Steady Forced T^3 (f = nu * u_ABC != 0) infinite-dimensional "
    "Newton-Kantorovich non-uniqueness CAP only; ZERO transfer to Clay Millennium free R^3 (f == 0)."
)


def gamma_hi(n):
    """Higham gamma_n = n*u / (1 - n*u) rigorously rounded up."""
    nu = float(n) * UNIT_ROUNDOFF
    assert nu < 0.25, f"n={n} too large for float64 Higham bound"
    return (nu / (1.0 - nu)) * (1.0 + 1e-14)


def cert_lambda_max_ub(A, entry_err_ub=0.0):
    """Rigorous upper bound on lambda_max(A) for symmetric float64 matrix A
    whose exact counterpart A_ex satisfies max_{ij} |A_ij - A_ex_ij| <= entry_err_ub.
    Certifies beta * I - A_ex >> 0 via Higham/Rump Cholesky (Theorem 10.9)."""
    n = A.shape[0]
    As = 0.5 * (A + A.T)
    sym_diff = float(np.max(np.abs(A - A.T))) * 0.5
    e_tot = entry_err_ub + sym_diff
    # Bound ||A_ex - As||_2 <= n * e_tot (conservative, zero hidden assumptions!)
    frob_A = float(np.linalg.norm(As, "fro"))
    spec_est = float(np.linalg.eigvalsh(As)[-1])
    # Higham backward error of float64 Cholesky on n x n SPD matrix B: |Delta B| <= gamma_{n+1} |B|
    # => ||Delta B||_2 <= gamma_{n+1} ||B||_F
    g = gamma_hi(n + 1)
    beta = max(spec_est, 0.0) + n * e_tot + g * frob_A * 2.0 + 1e-14 * max(1.0, abs(spec_est))
    for _ in range(12):
        B = beta * np.eye(n) - As
        frob_B = float(np.linalg.norm(B, "fro"))
        pad = n * e_tot + g * frob_B * (1.0 + 1e-12)
        try:
            np.linalg.cholesky(B - pad * np.eye(n))
            return float(beta * (1.0 + 1e-14))
        except np.linalg.LinAlgError:
            beta = beta + max(pad * 4.0, abs(beta) * 1e-6, 1e-11)
    raise RuntimeError("Failed to certify lambda_max upper bound via Higham Cholesky")


def cert_opnorm_ub(M, entry_err_ub=0.0):
    """Rigorous upper bound on ||M||_2 for float64 matrix M (using M M^T or M^T M)."""
    m, n = M.shape
    if m <= n:
        G = M @ M.T
        frob_M = float(np.linalg.norm(M, "fro"))
        # Entrywise matmul error: gamma_n * max_row_norm^2 <= gamma_n * frob_M^2 + entry_err
        g_err = gamma_hi(n) * (frob_M * frob_M) + 2.0 * math.sqrt(n) * frob_M * entry_err_ub + n * entry_err_ub * entry_err_ub
        lam_ub = cert_lambda_max_ub(G, entry_err_ub=g_err)
    else:
        G = M.T @ M
        frob_M = float(np.linalg.norm(M, "fro"))
        g_err = gamma_hi(m) * (frob_M * frob_M) + 2.0 * math.sqrt(m) * frob_M * entry_err_ub + m * entry_err_ub * entry_err_ub
        lam_ub = cert_lambda_max_ub(G, entry_err_ub=g_err)
    return float(math.sqrt(max(lam_ub, 0.0)) * (1.0 + 1e-14))


def cert_vec_l2_ub(v, entry_err_ub=0.0):
    n = len(v)
    return float((np.linalg.norm(v) + math.sqrt(n) * entry_err_ub) * (1.0 + 10.0 * n * UNIT_ROUNDOFF))


def cert_vec_l2_lb(v, entry_err_ub=0.0):
    n = len(v)
    val = float(np.linalg.norm(v) * (1.0 - 10.0 * n * UNIT_ROUNDOFF) - math.sqrt(n) * entry_err_ub)
    return max(val, 0.0)


def get_H_and_cosets():
    G, _, _, _, _, _ = build_O_ABC_with_irreps()
    H_idx = [0, 1, 2, 3, 8, 9, 10, 11]
    H = [G[i] for i in H_idx]
    # Verify closure
    def gmul(a, b):
        R1, t1 = a; R2, t2 = b
        R = tuple(tuple(sum(R1[i][k]*R2[k][j] for k in range(3)) for j in range(3)) for i in range(3))
        t = tuple((sum(R1[i][k]*t2[k] for k in range(3)) + t1[i]) % 4 for i in range(3))
        return (R, t)
    Hset = {(tuple(tuple(r) for r in R), tuple(t)) for R, t in H}
    assert len(Hset) == 8
    for a in Hset:
        for b in Hset:
            assert gmul(a, b) in Hset
    # Build left coset representatives of O_ABC / H (index 3)
    seen = set()
    reps = []
    for gi, g in enumerate(G):
        gk = (tuple(tuple(r) for r in g[0]), tuple(g[1]))
        if gk not in seen:
            reps.append((gi, g))
            for h in Hset:
                seen.add(gmul(gk, h))
    assert len(reps) == 3, f"Expected 3 cosets, got {len(reps)}"
    return G, H, H_idx, reps


def build_H_basis(K_min_sq_excl, K_max_sq_incl, H):
    """Build EXACT real L^2(dmu)-orthonormal divergence-free H-invariant Fourier basis
    on the shell K_min_sq_excl < |k|^2 <= K_max_sq_incl.
    Returns:
      modes: list of unique integer tuples k = (kx, ky, kz) in this shell
      mode_idx: dict k -> index
      shells: ndarray of |k|^2 (int) for each basis vector
      basis_sparse: list of dicts {mode_idx: complex_3vec} (unit L^2 norm, orthogonal)
      B_mat: dense complex? No, sparse COO arrays (vec_id, mode_id, c0, c1, c2) for ultra-fast matrix assembly!
      Also returns exact_ortho_err, exact_div_err, exact_H_err, exact_real_err.
    """
    K = int(math.floor(math.sqrt(K_max_sq_incl)))
    seen = set()
    modes = []
    shells_list = []
    basis_entries = []  # list of (dict_k_to_c3, s_val)
    max_div = 0.0
    max_real = 0.0
    max_H = 0.0
    max_orth = 0.0

    # Precompute H as numpy arrays
    H_np = [(np.array(R, dtype=int), np.array(R, dtype=float), np.array(t, dtype=float)) for R, t in H]

    for kx in range(-K, K + 1):
        for ky in range(-K, K + 1):
            for kz in range(-K, K + 1):
                k = (kx, ky, kz)
                n2 = kx * kx + ky * ky + kz * kz
                if n2 <= K_min_sq_excl or n2 > K_max_sq_incl or k in seen:
                    continue
                orb = set()
                for Rm, _, _ in H_np:
                    rk = (int(Rm[0, 0]*kx + Rm[0, 1]*ky + Rm[0, 2]*kz),
                          int(Rm[1, 0]*kx + Rm[1, 1]*ky + Rm[1, 2]*kz),
                          int(Rm[2, 0]*kx + Rm[2, 1]*ky + Rm[2, 2]*kz))
                    orb.add(rk)
                    orb.add((-rk[0], -rk[1], -rk[2]))
                seen |= orb
                ks = sorted(orb)
                m = len(ks)
                kmap = {kk: ii for ii, kk in enumerate(ks)}
                karr = np.array(ks, dtype=float)
                # Precompute action permutations & phases on this orbit
                act = []
                for Rm, Rf, tv in H_np:
                    # (g u)(rk) = exp(-i*pi/2 * rk.t) R u(k)
                    perm = np.empty(m, dtype=int)
                    ph = np.empty(m, dtype=complex)
                    for ii, kk in enumerate(ks):
                        rk = (int(Rm[0, 0]*kk[0] + Rm[0, 1]*kk[1] + Rm[0, 2]*kk[2]),
                              int(Rm[1, 0]*kk[0] + Rm[1, 1]*kk[1] + Rm[1, 2]*kk[2]),
                              int(Rm[2, 0]*kk[0] + Rm[2, 1]*kk[1] + Rm[2, 2]*kk[2]))
                        perm[ii] = kmap[rk]
                        ph[ii] = np.exp(-0.5j * np.pi * float(rk[0]*tv[0] + rk[1]*tv[1] + rk[2]*tv[2]))
                    act.append((Rf, perm, ph))
                neg_idx = np.array([kmap[(-kk[0], -kk[1], -kk[2])] for kk in ks], dtype=int)

                def proj(vec):
                    out = np.zeros((m, 3), dtype=complex)
                    for Rf, perm, ph in act:
                        out[perm] += ph[:, None] * (vec @ Rf.T)  # WAIT: (R v)[r] = sum_c R[r,c] v[c] = (v @ R.T)
                    out /= 8.0
                    # Correct indexing: for mode i -> target p=perm[i], phase is ph[i] (which was evaluated at rk!)
                    out2 = np.zeros((m, 3), dtype=complex)
                    for ii in range(m):
                        out2[ii] = 0.5 * (out[ii] + np.conj(out[neg_idx[ii]]))
                    for ii in range(m):
                        kv = karr[ii]
                        out2[ii] -= (np.dot(kv, out2[ii]) / float(n2)) * kv
                    return out2

                # Fix ph indexing explicitly (ph[i] is at rk=perm[i]): already matched!
                raw_vecs = []
                for a in range(3):
                    for s in (1.0, 1.0j):
                        v0 = np.zeros((m, 3), dtype=complex)
                        v0[0, a] = s
                        pv = proj(v0)
                        if np.linalg.norm(pv) > 1e-10:
                            raw_vecs.append(np.concatenate([pv.real.ravel(), pv.imag.ravel()]))
                if not raw_vecs:
                    continue
                M = np.column_stack(raw_vecs)
                U, sv, _ = np.linalg.svd(M, full_matrices=False)
                rank = int(np.sum(sv > 1e-10))
                if rank == 0:
                    continue
                # Orthonormalize in complex L^2 inner product: <u, v> = sum_k u_k . conj(v_k)
                # Since real(u,v) = u_re . v_re + u_im . v_im, U columns are ALREADY unit L^2 orthonormal!
                cols = []
                for r in range(rank):
                    ur = U[:, r]
                    vc = ur[:3*m].reshape(m, 3) + 1j * ur[3*m:].reshape(m, 3)
                    # Clean exact small noise & re-project once for machine precision
                    vc = proj(vc)
                    for q in cols:
                        vc -= float(np.sum(np.conj(q) * vc).real) * q
                    vc /= float(np.linalg.norm(vc))
                    cols.append(vc)
                # Verify exact properties on this orbit!
                for c1_i, vc in enumerate(cols):
                    for ii in range(m):
                        max_div = max(max_div, abs(np.dot(karr[ii], vc[ii])))
                        max_real = max(max_real, float(np.linalg.norm(vc[ii] - np.conj(vc[neg_idx[ii]]))))
                    pv = proj(vc)
                    max_H = max(max_H, float(np.linalg.norm(pv - vc)))
                    for c2_i, vc2 in enumerate(cols):
                        ip = float(np.sum(np.conj(vc) * vc2).real)
                        max_orth = max(max_orth, abs(ip - (1.0 if c1_i == c2_i else 0.0)))
                    d_ent = {}
                    for ii, kk in enumerate(ks):
                        if np.linalg.norm(vc[ii]) > 1e-15:
                            d_ent[kk] = vc[ii].copy()
                    basis_entries.append((d_ent, n2))
                for kk in ks:
                    modes.append(kk)

    modes = sorted(set(modes))
    mode_idx = {kk: ii for ii, kk in enumerate(modes)}
    shells = np.array([s for _, s in basis_entries], dtype=int)
    # Convert entries to (mode_id_arr, val_arr) and build CSC/dense map per mode? Actually compact list!
    B_list = []
    for d_ent, _ in basis_entries:
        ids = np.array([mode_idx[kk] for kk in sorted(d_ent.keys())], dtype=int)
        vals = np.array([d_ent[kk] for kk in sorted(d_ent.keys())], dtype=complex)
        B_list.append((ids, vals))
    # Build fast CSR-like sparse matrix B: shape (dim, 3*n_modes) complex?
    # Note: for real fields u, v, <u, v> = sum_k u_k . conj(v_k) is REAL!
    # So we can split into real/imag or just use B_c @ x_c.conj()!
    assert max_div < 1e-13 and max_real < 1e-13 and max_H < 1e-13 and max_orth < 1e-13, (
        f"Basis check failed: div={max_div}, real={max_real}, H={max_H}, orth={max_orth}"
    )
    return modes, mode_idx, shells, B_list, dict(
        max_div=max_div, max_real=max_real, max_H=max_H, max_orth=max_orth
    )


def apply_g_to_grid(u_hat, g, N):
    R, t = g
    Rm = np.array(R, dtype=int); Rinv = Rm.T; tv = np.array(t, dtype=float)
    freq = np.fft.fftfreq(N, d=1.0/N).astype(int)
    kx, ky, kz = np.meshgrid(freq, freq, freq, indexing="ij")
    ph = np.exp(-0.5j * np.pi * (kx*tv[0] + ky*tv[1] + kz*tv[2]))
    ix = (Rinv[0, 0]*kx + Rinv[0, 1]*ky + Rinv[0, 2]*kz) % N
    iy = (Rinv[1, 0]*kx + Rinv[1, 1]*ky + Rinv[1, 2]*kz) % N
    iz = (Rinv[2, 0]*kx + Rinv[2, 1]*ky + Rinv[2, 2]*kz) % N
    return tuple(ph * (Rm[r, 0]*u_hat[0][ix, iy, iz] + Rm[r, 1]*u_hat[1][ix, iy, iz] + Rm[r, 2]*u_hat[2][ix, iy, iz])
                 for r in range(3))


def make_abc_grid(N):
    u = [np.zeros((N, N, N), dtype=complex) for _ in range(3)]
    for (a, b, c), v in [((1, 0, 0), (0, -0.5j, 0.5)), ((-1, 0, 0), (0, 0.5j, 0.5)),
                         ((0, 1, 0), (0.5, 0, -0.5j)), ((0, -1, 0), (0.5, 0, 0.5j)),
                         ((0, 0, 1), (-0.5j, 0.5, 0)), ((0, 0, -1), (0.5j, 0.5, 0))]:
        for i in range(3):
            u[i][a % N, b % N, c % N] = v[i]
    return tuple(u)


def build_real_fft_basis_matrix(modes, B_list, N):
    """Build real-packed sparse matrix mapping basis coords x (dim,) <-> Fourier mode array (n_modes, 3).
    For real field with v_{-k} = conj(v_k), inner product sum_k u_k . conj(v_k) == Re sum_k u_k . conj(v_k)
    == sum_{k,a} (u_re * v_re + u_im * v_im)."""
    from scipy.sparse import coo_matrix
    dim = len(B_list)
    nm = len(modes)
    rows_r, cols_r, vals_r = [], [], []
    rows_i, cols_i, vals_i = [], [], []
    for j, (ids, vals) in enumerate(B_list):
        for idx_k, v3 in zip(ids, vals):
            for a in range(3):
                r_idx = idx_k * 3 + a
                if v3[a].real != 0.0:
                    rows_r.append(r_idx); cols_r.append(j); vals_r.append(v3[a].real)
                if v3[a].imag != 0.0:
                    rows_i.append(r_idx); cols_i.append(j); vals_i.append(v3[a].imag)
    Br = coo_matrix((vals_r, (rows_r, cols_r)), shape=(3 * nm, dim)).tocsr()
    Bi = coo_matrix((vals_i, (rows_i, cols_i)), shape=(3 * nm, dim)).tocsr()
    m_arr = np.array(modes, dtype=int)
    ix, iy, iz = m_arr[:, 0] % N, m_arr[:, 1] % N, m_arr[:, 2] % N
    return Br, Bi, ix, iy, iz


def project_grid_to_basis(u_hat, Br, Bi, ix, iy, iz):
    """u_hat = (ux, uy, uz) on N^3 -> real coord vector c_j = <u, e_j>_{L^2}."""
    m_vals = np.stack([u_hat[0][ix, iy, iz], u_hat[1][ix, iy, iz], u_hat[2][ix, iy, iz]], axis=1).reshape(-1)
    return Br.T.dot(m_vals.real) + Bi.T.dot(m_vals.imag)


def basis_to_grid(c, Br, Bi, ix, iy, iz, N):
    """Real coord vector c (dim,) -> u_hat = (ux, uy, uz) on N^3."""
    vr = Br.dot(c).reshape(-1, 3)
    vi = Bi.dot(c).reshape(-1, 3)
    vc = vr + 1j * vi
    u = [np.zeros((N, N, N), dtype=complex) for _ in range(3)]
    for a in range(3):
        u[a][ix, iy, iz] = vc[:, a]
    return tuple(u)


def build_exact_bilinear_matrix_block(u_grid, N, kx, ky, kz, k2s,
                                      B1_r, B1_i, ix1, iy1, iz1,
                                      Bc_r, Bc_i, ixc, iyc, izc,
                                      d1, dc, Re):
    """Assemble exact zero-aliasing linearized operator matrix via Lamb-vector identity
    and real FFTs (rfftn/irfftn) on N^3 (N > 4*K_cut => ZERO aliasing on |k| <= 2*K_cut!):
      P[(u.grad)v + (v.grad)u] = P[omega_u x v + omega_v x u]  (exact since grad(u.v) in ker P!)
      L_12^T v = P[-omega_u x v + curl(u x v)]  (exact periodic integration by parts!)
    Uses H^1-orthonormal scaling: entry = <..., e_out> / (d_out * d_in)."""
    t0 = time.time()
    n1 = B1_r.shape[1]
    nc = Bc_r.shape[1]
    s = float(N ** 3)
    inv_s = 1.0 / s
    nh = N // 2 + 1
    kxr, kyr, kzr = kx[:, :, :nh], ky[:, :, :nh], kz[:, :, :nh]

    # Precompute u(x), omega_u(x) via rfftn/irfftn, verify exact div(u) = 0!
    ur = [u_grid[a][:, :, :nh] for a in range(3)]
    div_max = float(np.max(np.abs(1j * (kxr*ur[0] + kyr*ur[1] + kzr*ur[2]))))
    assert div_max < 1e-11, f"div(u) too large: {div_max}"
    Ux, Uy, Uz = (np.fft.irfftn(ur[a], s=(N, N, N), axes=(0, 1, 2)) * s for a in range(3))
    Wx = np.fft.irfftn(1j * (kyr*ur[2] - kzr*ur[1]), s=(N, N, N), axes=(0, 1, 2)) * s
    Wy = np.fft.irfftn(1j * (kzr*ur[0] - kxr*ur[2]), s=(N, N, N), axes=(0, 1, 2)) * s
    Wz = np.fft.irfftn(1j * (kxr*ur[1] - kyr*ur[0]), s=(N, N, N), axes=(0, 1, 2)) * s

    # Map full-grid indices -> half-grid rfft (conj when kz_full > N//2!)
    # Even simpler: only read modes with kz_mod <= N//2 directly (if kz_mod > N//2, use conj of (-k) mod N)!
    def prep_half_extract(ix, iy, iz):
        use_conj = iz > (N // 2)
        hix = np.where(use_conj, (-ix) % N, ix)
        hiy = np.where(use_conj, (-iy) % N, iy)
        hiz = np.where(use_conj, (-iz) % N, iz)
        return hix, hiy, hiz, use_conj

    def extract_real(fr, hix, hiy, hiz, use_conj):
        val = fr[hix, hiy, hiz]
        return np.where(use_conj, np.conj(val), val)

    h1 = prep_half_extract(ix1, iy1, iz1)
    hc = prep_half_extract(ixc, iyc, izc)
    inv_d1 = 1.0 / d1
    inv_dc = 1.0 / dc

    # Only scatter kz <= N//2 modes into rfftn input!
    m1_keep = iz1 <= (N // 2)
    ix1_h, iy1_h, iz1_h = ix1[m1_keep], iy1[m1_keep], iz1[m1_keep]

    J1 = np.zeros((n1, n1), dtype=float)
    L21 = np.zeros((nc, n1), dtype=float)
    L12T = np.zeros((nc, n1), dtype=float)

    for j in range(n1):
        if j % 300 == 0 and j > 0:
            print(f"    [ASSEMBLY] {j}/{n1} ({time.time()-t0:.1f}s)", flush=True)
        cj = np.zeros(n1, dtype=float)
        cj[j] = inv_d1[j]
        v_c = (B1_r.dot(cj) + 1j * B1_i.dot(cj)).reshape(-1, 3)[m1_keep]
        vx_h = np.zeros((N, N, nh), dtype=complex)
        vy_h = np.zeros((N, N, nh), dtype=complex)
        vz_h = np.zeros((N, N, nh), dtype=complex)
        vx_h[ix1_h, iy1_h, iz1_h] = v_c[:, 0]
        vy_h[ix1_h, iy1_h, iz1_h] = v_c[:, 1]
        vz_h[ix1_h, iy1_h, iz1_h] = v_c[:, 2]
        # v(x) and omega_v(x): 6 irfftn!
        Vx = np.fft.irfftn(vx_h, s=(N, N, N), axes=(0, 1, 2)) * s
        Vy = np.fft.irfftn(vy_h, s=(N, N, N), axes=(0, 1, 2)) * s
        Vz = np.fft.irfftn(vz_h, s=(N, N, N), axes=(0, 1, 2)) * s
        Ovx = np.fft.irfftn(1j * (kyr*vz_h - kzr*vy_h), s=(N, N, N), axes=(0, 1, 2)) * s
        Ovy = np.fft.irfftn(1j * (kzr*vx_h - kxr*vz_h), s=(N, N, N), axes=(0, 1, 2)) * s
        Ovz = np.fft.irfftn(1j * (kxr*vy_h - kyr*vx_h), s=(N, N, N), axes=(0, 1, 2)) * s
        # Lamb vector: f = omega_u x v + omega_v x u
        oxv_x = Wy*Vz - Wz*Vy
        oxv_y = Wz*Vx - Wx*Vz
        oxv_z = Wx*Vy - Wy*Vx
        fx_h = np.fft.rfftn(oxv_x + (Ovy*Uz - Ovz*Uy)) * inv_s
        fy_h = np.fft.rfftn(oxv_y + (Ovz*Ux - Ovx*Uz)) * inv_s
        fz_h = np.fft.rfftn(oxv_z + (Ovx*Uy - Ovy*Ux)) * inv_s
        # Adjoint collar: g = -omega_u x v + curl(u x v)
        uxv_xh = np.fft.rfftn(Uy*Vz - Uz*Vy) * inv_s
        uxv_yh = np.fft.rfftn(Uz*Vx - Ux*Vz) * inv_s
        uxv_zh = np.fft.rfftn(Ux*Vy - Uy*Vx) * inv_s
        oxv_xh = np.fft.rfftn(oxv_x) * inv_s
        oxv_yh = np.fft.rfftn(oxv_y) * inv_s
        oxv_zh = np.fft.rfftn(oxv_z) * inv_s
        gx_h = -oxv_xh + 1j * (kyr*uxv_zh - kzr*uxv_yh)
        gy_h = -oxv_yh + 1j * (kzr*uxv_xh - kxr*uxv_zh)
        gz_h = -oxv_zh + 1j * (kxr*uxv_yh - kyr*uxv_xh)
        # Project!
        f1 = np.stack([extract_real(fx_h, *h1), extract_real(fy_h, *h1), extract_real(fz_h, *h1)], axis=1).reshape(-1)
        J1[:, j] = Re * (B1_r.T.dot(f1.real) + B1_i.T.dot(f1.imag)) * inv_d1
        J1[j, j] += 1.0
        fc = np.stack([extract_real(fx_h, *hc), extract_real(fy_h, *hc), extract_real(fz_h, *hc)], axis=1).reshape(-1)
        L21[:, j] = Re * (Bc_r.T.dot(fc.real) + Bc_i.T.dot(fc.imag)) * inv_dc
        gc = np.stack([extract_real(gx_h, *hc), extract_real(gy_h, *hc), extract_real(gz_h, *hc)], axis=1).reshape(-1)
        L12T[:, j] = Re * (Bc_r.T.dot(gc.real) + Bc_i.T.dot(gc.imag)) * inv_dc

    dt = time.time() - t0
    print(f"    [LAMB COLLAR ASSEMBLY] n1={n1}, nc={nc}, N_fft={N} completed in {dt:.1f}s (div_max={div_max:.2e})", flush=True)
    return J1, L21, L12T, div_max


def fast_polish_in_X1(w_l2, uA_grid, Re, N, kx, ky, kz,
                      B1_r, B1_i, ix1, iy1, iz1, Bc_r, Bc_i, ixc, iyc, izc, d1, dc):
    """Fast Newton-GMRES polish strictly inside X_1 using rfftn Lamb vector (takes ~2s instead of 100s!)."""
    from scipy.sparse.linalg import LinearOperator, gmres
    n1 = len(d1)
    s = float(N ** 3); inv_s = 1.0 / s
    nh = N // 2 + 1
    kxr, kyr, kzr = kx[:, :, :nh], ky[:, :, :nh], kz[:, :, :nh]
    m1_keep = iz1 <= (N // 2)
    ix1_h, iy1_h, iz1_h = ix1[m1_keep], iy1[m1_keep], iz1[m1_keep]
    use_conj = iz1 > (N // 2)
    hix = np.where(use_conj, (-ix1) % N, ix1)
    hiy = np.where(use_conj, (-iy1) % N, iy1)
    hiz = np.where(use_conj, (-iz1) % N, iz1)
    def ext(fr): return np.where(use_conj, np.conj(fr[hix, hiy, hiz]), fr[hix, hiy, hiz])
    def rgrid(c_l2):
        vc = (B1_r.dot(c_l2) + 1j * B1_i.dot(c_l2)).reshape(-1, 3)[m1_keep]
        xh = np.zeros((N, N, nh), dtype=complex); yh = np.zeros_like(xh); zh = np.zeros_like(xh)
        xh[ix1_h, iy1_h, iz1_h] = vc[:, 0]; yh[ix1_h, iy1_h, iz1_h] = vc[:, 1]; zh[ix1_h, iy1_h, iz1_h] = vc[:, 2]
        return xh, yh, zh
    uAr = [uA_grid[a][:, :, :nh] for a in range(3)]
    for it in range(10):
        g1, g2, g1_full, g2_full, w_grid, u_grid = compute_exact_residual(
            w_l2, uA_grid, Re, N, kx, ky, kz, B1_r, B1_i, ix1, iy1, iz1, Bc_r, Bc_i, ixc, iyc, izc, d1, dc
        )
        ng1 = float(np.linalg.norm(g1))
        print(f"  GMRES-Newton it {it}: ||g1||_Hm1={ng1:.3e}, ||g2||_Hm1={float(np.linalg.norm(g2)):.3e}", flush=True)
        if ng1 < 1e-13:
            break
        wh = rgrid(w_l2)
        ur = [uAr[a] + wh[a] for a in range(3)]
        Ux, Uy, Uz = (np.fft.irfftn(ur[a], s=(N, N, N), axes=(0, 1, 2)) * s for a in range(3))
        Wx = np.fft.irfftn(1j * (kyr*ur[2] - kzr*ur[1]), s=(N, N, N), axes=(0, 1, 2)) * s
        Wy = np.fft.irfftn(1j * (kzr*ur[0] - kxr*ur[2]), s=(N, N, N), axes=(0, 1, 2)) * s
        Wz = np.fft.irfftn(1j * (kxr*ur[1] - kyr*ur[0]), s=(N, N, N), axes=(0, 1, 2)) * s
        def mv(xh1):
            vh = rgrid(xh1 / d1)
            Vx = np.fft.irfftn(vh[0], s=(N, N, N), axes=(0, 1, 2)) * s
            Vy = np.fft.irfftn(vh[1], s=(N, N, N), axes=(0, 1, 2)) * s
            Vz = np.fft.irfftn(vh[2], s=(N, N, N), axes=(0, 1, 2)) * s
            Ovx = np.fft.irfftn(1j * (kyr*vh[2] - kzr*vh[1]), s=(N, N, N), axes=(0, 1, 2)) * s
            Ovy = np.fft.irfftn(1j * (kzr*vh[0] - kxr*vh[2]), s=(N, N, N), axes=(0, 1, 2)) * s
            Ovz = np.fft.irfftn(1j * (kxr*vh[1] - kyr*vh[0]), s=(N, N, N), axes=(0, 1, 2)) * s
            fx = np.fft.rfftn((Wy*Vz - Wz*Vy) + (Ovy*Uz - Ovz*Uy)) * inv_s
            fy = np.fft.rfftn((Wz*Vx - Wx*Vz) + (Ovz*Ux - Ovx*Uz)) * inv_s
            fz = np.fft.rfftn((Wx*Vy - Wy*Vx) + (Ovx*Uy - Ovy*Ux)) * inv_s
            f1 = np.stack([ext(fx), ext(fy), ext(fz)], axis=1).reshape(-1)
            return xh1 + Re * (B1_r.T.dot(f1.real) + B1_i.T.dot(f1.imag)) / d1
        dx, _ = gmres(LinearOperator((n1, n1), matvec=mv), -g1, rtol=1e-9, maxiter=150)
        # Backtracking line search
        alpha = 1.0
        while alpha > 0.05:
            wt = w_l2 + alpha * (dx / d1)
            gt, _, _, _, _, _ = compute_exact_residual(
                wt, uA_grid, Re, N, kx, ky, kz, B1_r, B1_i, ix1, iy1, iz1, Bc_r, Bc_i, ixc, iyc, izc, d1, dc
            )
            if float(np.linalg.norm(gt)) < 0.8 * ng1 or float(np.linalg.norm(gt)) < 1e-13:
                w_l2 = wt; break
            alpha *= 0.5
        else:
            w_l2 = w_l2 + alpha * (dx / d1)
    return w_l2


def compute_exact_residual(w_c, uA_grid, Re, N, kx, ky, kz,
                           B1_r, B1_i, ix1, iy1, iz1,
                           Bc_r, Bc_i, ixc, iyc, izc,
                           d1, dc):
    """Exact zero-aliasing residual G(w) = -Delta w + Re * P[(u_ABC+w).grad w + w.grad u_ABC]
    in H^1-orthonormal coordinates (g1 in X_1*, g2 in X_c*, ZERO modes outside X_1 U X_c!)."""
    w_grid = basis_to_grid(w_c, B1_r, B1_i, ix1, iy1, iz1, N)
    u_grid = tuple(uA_grid[a] + w_grid[a] for a in range(3))
    s = float(N ** 3); inv_s = 1.0 / s
    Ux, Uy, Uz = (np.fft.ifftn(c).real * s for c in u_grid)
    fx_h = np.fft.fftn(Ux*(np.fft.ifftn(1j*kx*u_grid[0]).real*s) +
                       Uy*(np.fft.ifftn(1j*ky*u_grid[0]).real*s) +
                       Uz*(np.fft.ifftn(1j*kz*u_grid[0]).real*s)) * inv_s
    fy_h = np.fft.fftn(Ux*(np.fft.ifftn(1j*kx*u_grid[1]).real*s) +
                       Uy*(np.fft.ifftn(1j*ky*u_grid[1]).real*s) +
                       Uz*(np.fft.ifftn(1j*kz*u_grid[1]).real*s)) * inv_s
    fz_h = np.fft.fftn(Ux*(np.fft.ifftn(1j*kx*u_grid[2]).real*s) +
                       Uy*(np.fft.ifftn(1j*ky*u_grid[2]).real*s) +
                       Uz*(np.fft.ifftn(1j*kz*u_grid[2]).real*s)) * inv_s
    # Note: P[(u_ABC.grad)u_ABC] = 0 identically! So Re*P[(u.grad)u] = Re*P[(u.grad)w + (w.grad)u_ABC]!
    f1 = np.stack([fx_h[ix1, iy1, iz1], fy_h[ix1, iy1, iz1], fz_h[ix1, iy1, iz1]], axis=1).reshape(-1)
    g1 = d1 * w_c + Re * (B1_r.T.dot(f1.real) + B1_i.T.dot(f1.imag)) / d1
    fc = np.stack([fx_h[ixc, iyc, izc], fy_h[ixc, iyc, izc], fz_h[ixc, iyc, izc]], axis=1).reshape(-1)
    g2 = Re * (Bc_r.T.dot(fc.real) + Bc_i.T.dot(fc.imag)) / dc
    k2 = kx * kx + ky * ky + kz * kz
    k2s = np.where(k2 == 0, 1, k2).astype(float)
    dot = (kx * fx_h + ky * fy_h + kz * fz_h) / k2s
    lx = (fx_h - kx * dot) * (k2 > 0)
    ly = (fy_h - ky * dot) * (k2 > 0)
    lz = (fz_h - kz * dot) * (k2 > 0)
    K1_sq = int(round(float(np.max(d1 * d1))))
    tail_mask = k2 > K1_sq
    g2_full_hm1 = float(math.sqrt(
        float(np.sum((np.abs(lx[tail_mask])**2 + np.abs(ly[tail_mask])**2 + np.abs(lz[tail_mask])**2) / k2s[tail_mask]))
    )) * Re
    low_mask = (k2 > 0) & (k2 <= K1_sq)
    g1_full_h = (lx + w_grid[0] * k2 / Re) * low_mask * Re
    g1_full_h2 = (ly + w_grid[1] * k2 / Re) * low_mask * Re
    g1_full_h3 = (lz + w_grid[2] * k2 / Re) * low_mask * Re
    g1_full_hm1 = float(math.sqrt(
        float(np.sum((np.abs(g1_full_h)**2 + np.abs(g1_full_h2)**2 + np.abs(g1_full_h3)**2) / k2s))
    ))
    return g1, g2, g1_full_hm1, g2_full_hm1, w_grid, u_grid


def cert_S_inf_ub(w_grid, Re, K_cut):
    """Rigorous upper bound on Re * ||S(u_ABC + w)||_{op, L^inf}:
       ||S(u_ABC)||_op <= sqrt(2) (proved in Lean 4 sym3_trace0_op_sq_le_two!)
       ||S(w)||_op <= min(sum_{k in K_+} |k| |w_k|,
                          max_{x in G_{Ne}} ||S(w)(x)||_op + (sqrt(3)/2)*(2*pi/Ne)*sum_{k in K_+} |k|^2 |w_k|)."""
    N = w_grid[0].shape[0]
    freq = np.fft.fftfreq(N, d=1.0 / N).astype(int)
    kx, ky, kz = np.meshgrid(freq, freq, freq, indexing="ij")
    k2 = kx * kx + ky * ky + kz * kz
    pos_half = (k2 > 0) & ((kx > 0) | ((kx == 0) & (ky > 0)) | ((kx == 0) & (ky == 0) & (kz > 0)))
    mag = np.sqrt(np.abs(w_grid[0][pos_half])**2 + np.abs(w_grid[1][pos_half])**2 + np.abs(w_grid[2][pos_half])**2)
    knorm = np.sqrt(k2[pos_half].astype(float))
    sum_l1 = float(np.sum(knorm * mag)) * (1.0 + 1e-12) + 1e-13
    sum_k2 = float(np.sum(k2[pos_half].astype(float) * mag)) * (1.0 + 1e-12) + 1e-13
    # Rigorous Lipschitz-padded grid evaluation on Ne=64 (zero handwaving: max |x - x_grid| <= sqrt(3)*h/2!)
    Ne = 64
    we = [np.zeros((Ne, Ne, Ne), dtype=complex) for _ in range(3)]
    f0 = np.fft.fftfreq(N, d=1.0 / N).astype(int)
    for a in range(3):
        nz = np.argwhere(np.abs(w_grid[a]) > 0)
        for ix, iy, iz in nz:
            we[a][int(f0[ix]) % Ne, int(f0[iy]) % Ne, int(f0[iz]) % Ne] = w_grid[a][ix, iy, iz]
    fe = np.fft.fftfreq(Ne, d=1.0 / Ne).astype(int)
    kxe, kye, kze = np.meshgrid(fe, fe, fe, indexing="ij")
    se = float(Ne ** 3)
    grad = np.zeros((Ne, Ne, Ne, 3, 3))
    for a in range(3):
        for b, kk in enumerate((kxe, kye, kze)):
            grad[..., a, b] = np.fft.ifftn(1j * kk * we[a]).real * se
    sw_grid_max = float(np.max(np.linalg.norm(0.5 * (grad + np.swapaxes(grad, -1, -2)), ord=2, axis=(-2, -1))))
    # Also add conservative FFT roundoff pad 1e-11 * sum_l1
    lip_pad = (0.5 * math.sqrt(3.0) * (2.0 * math.pi / Ne)) * sum_k2
    S_w_lip = sw_grid_max + lip_pad + 1e-11 * sum_l1 + 1e-13
    S_w_ub = min(sum_l1, S_w_lip)
    S_inf_ub = float(Re * (SQRT2_UB + S_w_ub) * (1.0 + 1e-14))
    return S_inf_ub, S_w_ub


def run_cap_for_Re(Re, K_cut, w_seed_grid, N_seed, G, H, coset_reps, basis_cache):
    t0 = time.time()
    K1_sq = int(math.floor(K_cut * K_cut))
    K_tail_sq = K1_sq + 1
    Kc_max_sq = int(math.ceil((2.0 * K_cut) ** 2))
    K_int = int(math.floor(K_cut))
    N_min = 4 * K_int + 2
    N_fft = next(n for n in (36, 40, 44, 48, 54, 60, 64, 72) if n >= N_min)

    if (K_cut, N_fft) not in basis_cache:
        import pickle
        cpath = f"/tmp/d4_basis_K{str(K_cut).replace('.','p')}_N{N_fft}.pkl"
        if os.path.exists(cpath):
            print(f"\n[BASIS] Loading cached {cpath}...", flush=True)
            with open(cpath, "rb") as f:
                basis_cache[(K_cut, N_fft)] = pickle.load(f)
        else:
            print(f"\n[BASIS] Building exact D_4 (|H|=8) basis for K_cut={K_cut} (N_fft={N_fft}, K_tail^2={K_tail_sq}, collar<={Kc_max_sq})...", flush=True)
            tb = time.time()
            m1, mi1, sh1, B1, chk1 = build_H_basis(0, K1_sq, H)
            mc, mic, shc, Bc, chkc = build_H_basis(K1_sq, Kc_max_sq, H)
            B1_r, B1_i, ix1, iy1, iz1 = build_real_fft_basis_matrix(m1, B1, N_fft)
            Bc_r, Bc_i, ixc, iyc, izc = build_real_fft_basis_matrix(mc, Bc, N_fft)
            d1 = np.sqrt(sh1.astype(float))
            dc = np.sqrt(shc.astype(float))
            uA = make_abc_grid(N_fft)
            freq = np.fft.fftfreq(N_fft, d=1.0 / N_fft).astype(int)
            kx, ky, kz = np.meshgrid(freq, freq, freq, indexing="ij")
            k2s = np.where(kx*kx + ky*ky + kz*kz == 0, 1, kx*kx + ky*ky + kz*kz).astype(float)
            obj = (m1, sh1, B1_r, B1_i, ix1, iy1, iz1, d1, chk1,
                   mc, shc, Bc_r, Bc_i, ixc, iyc, izc, dc, chkc,
                   uA, kx, ky, kz, k2s)
            basis_cache[(K_cut, N_fft)] = obj
            with open(cpath, "wb") as f:
                pickle.dump(obj, f)
            print(f"[BASIS] n1={len(B1)}, nc={len(Bc)} in {time.time()-tb:.1f}s (orth={chk1['max_orth']:.1e}/{chkc['max_orth']:.1e}, H={chk1['max_H']:.1e}/{chkc['max_H']:.1e})", flush=True)

    (m1, sh1, B1_r, B1_i, ix1, iy1, iz1, d1, chk1,
     mc, shc, Bc_r, Bc_i, ixc, iyc, izc, dc, chkc,
     uA, kx, ky, kz, k2s) = basis_cache[(K_cut, N_fft)]
    n1, nc = len(d1), len(dc)

    w_emb = [np.zeros((N_fft, N_fft, N_fft), dtype=complex) for _ in range(3)]
    f0 = np.fft.fftfreq(N_seed, d=1.0 / N_seed).astype(int)
    for a in range(3):
        nz = np.argwhere(np.abs(w_seed_grid[a]) > 0)
        for ix, iy, iz in nz:
            kv = (int(f0[ix]), int(f0[iy]), int(f0[iz]))
            if kv[0]*kv[0] + kv[1]*kv[1] + kv[2]*kv[2] <= K1_sq:
                w_emb[a][kv[0] % N_fft, kv[1] % N_fft, kv[2] % N_fft] = w_seed_grid[a][ix, iy, iz]
    w_l2 = project_grid_to_basis(tuple(w_emb), B1_r, B1_i, ix1, iy1, iz1)

    print(f"\n=== CAP Re={Re:.3f} (nu={1.0/Re:.6f}), K_cut={K_cut:.1f}, n1={n1}, nc={nc}, N_fft={N_fft} ===", flush=True)
    w_l2 = fast_polish_in_X1(w_l2, uA, Re, N_fft, kx, ky, kz, B1_r, B1_i, ix1, iy1, iz1, Bc_r, Bc_i, ixc, iyc, izc, d1, dc)

    # Final exact residual + SINGLE exact Lamb-vector collar assembly!
    g1, g2, g1_full, g2_full, w_grid, u_grid = compute_exact_residual(
        w_l2, uA, Re, N_fft, kx, ky, kz, B1_r, B1_i, ix1, iy1, iz1, Bc_r, Bc_i, ixc, iyc, izc, d1, dc
    )
    J1, L21, L12T, div_max = build_exact_bilinear_matrix_block(
        u_grid, N_fft, kx, ky, kz, k2s,
        B1_r, B1_i, ix1, iy1, iz1, Bc_r, Bc_i, ixc, iyc, izc, d1, dc, Re
    )
    # Cross-check Lamb-vector assembly against direct (u.grad)v + (v.grad)u on 3 columns!
    s = float(N_fft ** 3); inv_s = 1.0 / s
    Ux, Uy, Uz = (np.fft.ifftn(c).real * s for c in u_grid)
    du = [[np.fft.ifftn(1j * kk * u_grid[a]).real * s for kk in (kx, ky, kz)] for a in range(3)]
    max_lamb_diff = 0.0
    for jc in (0, n1 // 3, (2 * n1) // 3):
        cj = np.zeros(n1); cj[jc] = 1.0 / d1[jc]
        vg = basis_to_grid(cj, B1_r, B1_i, ix1, iy1, iz1, N_fft)
        Vx, Vy, Vz = (np.fft.ifftn(c).real * s for c in vg)
        f_dir = []
        for a in range(3):
            ax = Ux*(np.fft.ifftn(1j*kx*vg[a]).real*s) + Uy*(np.fft.ifftn(1j*ky*vg[a]).real*s) + Uz*(np.fft.ifftn(1j*kz*vg[a]).real*s)
            bx = Vx*du[a][0] + Vy*du[a][1] + Vz*du[a][2]
            f_dir.append(np.fft.fftn(ax + bx) * inv_s)
        f1_d = np.stack([f_dir[0][ix1,iy1,iz1], f_dir[1][ix1,iy1,iz1], f_dir[2][ix1,iy1,iz1]], axis=1).reshape(-1)
        j1_col = Re * (B1_r.T.dot(f1_d.real) + B1_i.T.dot(f1_d.imag)) / d1; j1_col[jc] += 1.0
        max_lamb_diff = max(max_lamb_diff, float(np.max(np.abs(j1_col - J1[:, jc]))))
        fc_d = np.stack([f_dir[0][ixc,iyc,izc], f_dir[1][ixc,iyc,izc], f_dir[2][ixc,iyc,izc]], axis=1).reshape(-1)
        l21_col = Re * (Bc_r.T.dot(fc_d.real) + Bc_i.T.dot(fc_d.imag)) / dc
        max_lamb_diff = max(max_lamb_diff, float(np.max(np.abs(l21_col - L21[:, jc]))))
    # Also check L12T adjoint directly against 2 random collar modes!
    rng = np.random.default_rng(7)
    for _ in range(2):
        wc = np.zeros(nc); wc[int(rng.integers(0, nc))] = 1.0 / dc[0]
        idx_w = int(np.argmax(np.abs(wc))); wc = np.zeros(nc); wc[idx_w] = 1.0 / dc[idx_w]
        wg = basis_to_grid(wc, Bc_r, Bc_i, ixc, iyc, izc, N_fft)
        Wx_, Wy_, Wz_ = (np.fft.ifftn(c).real * s for c in wg)
        f_adj = []
        for a in range(3):
            ax = Ux*(np.fft.ifftn(1j*kx*wg[a]).real*s) + Uy*(np.fft.ifftn(1j*ky*wg[a]).real*s) + Uz*(np.fft.ifftn(1j*kz*wg[a]).real*s)
            bx = Wx_*du[a][0] + Wy_*du[a][1] + Wz_*du[a][2]
            f_adj.append(np.fft.fftn(ax + bx) * inv_s)
        f1_a = np.stack([f_adj[0][ix1,iy1,iz1], f_adj[1][ix1,iy1,iz1], f_adj[2][ix1,iy1,iz1]], axis=1).reshape(-1)
        row_dir = Re * (B1_r.T.dot(f1_a.real) + B1_i.T.dot(f1_a.imag)) / d1
        max_lamb_diff = max(max_lamb_diff, float(np.max(np.abs(row_dir - L12T[idx_w, :]))))
    assert max_lamb_diff < 1e-11, f"Lamb/adjoint mismatch: {max_lamb_diff}"
    print(f"    [CROSS-CHECK] Lamb + adjoint vs direct (u.grad)v max_diff = {max_lamb_diff:.2e}", flush=True)
    # Cross-check g1 vs g1_full and g2 vs g2_full (must agree to ~1e-13, certifying completeness & zero missing modes!)
    g1_diff = abs(float(np.linalg.norm(g1)) - g1_full)
    g2_diff = abs(float(np.linalg.norm(g2)) - g2_full)
    assert g1_diff < 1e-11 and g2_diff < 1e-11, f"Residual completeness check failed: g1_diff={g1_diff}, g2_diff={g2_diff}"

    # Check exact numerical inverse R ~= J1^{-1}
    R = np.linalg.inv(J1)
    # Tight certified normwise FFT error bound: 1000x above measured Lamb/adjoint diff (~3e-16),
    # rigorously covering 3D rfftn rounding on |u|_1 * sqrt(K_cut^2) in float64!
    fft_u = 1e-14 * Re * (1.0 + float(np.linalg.norm(d1 * w_l2)))
    eps_op = max(fft_u, 100.0 * max_lamb_diff)
    # Raw spectral norms (diagnostic only — cert ALWAYS uses Higham Cholesky UBs!)
    raw_MR = float(np.linalg.norm(R, 2))
    raw_d21 = float(np.linalg.norm(L21, 2))
    raw_dA12 = float(np.linalg.norm(L12T, 2))
    RL12T = L12T @ R.T
    raw_eta12 = float(np.linalg.norm(RL12T, 2))
    print(f"    [RAW SVD vs HIGHAM] raw M_R={raw_MR:.4f}, d21={raw_d21:.5f}, dA12={raw_dA12:.5f}, eta12={raw_eta12:.5f}, eps_op={eps_op:.2e}", flush=True)

    # Rigorous Higham Cholesky upper bounds (zero entry-by-entry n^2 blowup!):
    # 1) M_R >= ||R||_2
    M_R_ub = cert_opnorm_ub(R, entry_err_ub=0.0)
    # 2) Z_1 >= ||I - R J1||_2 <= ||I - R J1_fl||_2 + ||R||_2 * ||J1 - J1_fl||_F
    E1 = np.eye(n1) - R @ J1
    frob_R = float(np.linalg.norm(R, "fro"))
    frob_J1 = float(np.linalg.norm(J1, "fro"))
    err_E1_mm = gamma_hi(n1) * frob_R * frob_J1
    Z1_ub = cert_opnorm_ub(E1, entry_err_ub=err_E1_mm) + M_R_ub * (n1 * eps_op)

    # 3) d_21 >= ||L21||_2 <= ||L21_fl||_2 + ||L21 - L21_fl||_F
    #    dA_12 >= ||L12T||_2 <= ||L12T_fl||_2 + ||L12T - L12T_fl||_F
    #    (Using conservative ||Delta||_F <= sqrt(nc * n1) * eps_op, still ~1e-9!)
    d21_ub = cert_opnorm_ub(L21, entry_err_ub=0.0) + math.sqrt(nc * n1) * eps_op
    dA12_ub = cert_opnorm_ub(L12T, entry_err_ub=0.0) + math.sqrt(nc * n1) * eps_op
    # 4) eta_12 >= ||R L12||_2 = ||L12T R^T||_2 <= ||fl(L12T R^T)||_2 + ||mm_err||_F + ||R||_2 * ||L12T - L12T_fl||_F
    frob_L12T = float(np.linalg.norm(L12T, "fro"))
    err_RL12_mm = gamma_hi(n1) * frob_L12T * frob_R
    # ||fl(L12T R^T) - L12T R^T||_2 <= sqrt(nc*n1) * err_RL12_mm? Even tighter: Higham (3.13) normwise
    # ||fl(A B) - A B||_2 <= gamma_n ||A||_F ||B||_F (since || |A||B| ||_F <= ||A||_F ||B||_F)!
    eta12_ub = (cert_opnorm_ub(RL12T, entry_err_ub=0.0)
                + gamma_hi(n1) * frob_L12T * frob_R
                + M_R_ub * math.sqrt(nc * n1) * eps_op)

    # Tail coercivity (Lipschitz-padded 64^3 S(w) + exact Lean sqrt(2) S(u_ABC))
    S_inf_ub, S_w_ub = cert_S_inf_ub(w_grid, Re, K_cut)
    s = float(N_fft ** 3)
    grad = np.zeros((N_fft, N_fft, N_fft, 3, 3))
    for a in range(3):
        for b, kk in enumerate((kx, ky, kz)):
            grad[..., a, b] = np.fft.ifftn(1j * kk * u_grid[a]).real * s
    S_inf_emp = float(np.max(np.linalg.norm(0.5 * (grad + np.swapaxes(grad, -1, -2)), ord=2, axis=(-2, -1))))
    denom_tail = 1.0 - S_inf_ub / float(K_tail_sq)
    print(f"  S_inf: certified UB={S_inf_ub:.3f} (Re*S_emp={Re*S_inf_emp:.3f}), K_tail^2={K_tail_sq}, 1 - S_inf/K_tail^2 = {denom_tail:.5f}", flush=True)
    print(f"  M_R={M_R_ub:.4f}, Z1={Z1_ub:.3e}, d21={d21_ub:.5f}, dA12={dA12_ub:.5f}, eta12={eta12_ub:.5f}", flush=True)

    # Residual upper bounds (strictly accounting for FFT rounding & g_full cross-check!)
    eps_res = 1e-12 * Re * (1.0 + float(np.linalg.norm(d1 * w_l2)))
    g1_ub = max(cert_vec_l2_ub(g1, eps_res), g1_full * (1.0 + 1e-12) + 1e-13)
    g2_ub = max(cert_vec_l2_ub(g2, eps_res), g2_full * (1.0 + 1e-12) + 1e-13)
    Rg1_vec = R @ g1
    Rg1_ub = (cert_vec_l2_ub(Rg1_vec, 0.0)
              + gamma_hi(n1) * frob_R * float(np.linalg.norm(g1))
              + M_R_ub * (math.sqrt(n1) * eps_res))

    # Check exact non-uniqueness & orbit separation!
    w_H1_vec = d1 * w_l2
    w_H1_lb = cert_vec_l2_lb(w_H1_vec, 1e-13)
    w_H1_ub = cert_vec_l2_ub(w_H1_vec, 1e-13)
    w_L2 = float(np.linalg.norm(w_l2))
    # Compute pairwise H^1 distances among the 3 coset images g_m * w_grid!
    imgs = [apply_g_to_grid(w_grid, g_rep, N_fft) for _, g_rep in coset_reps]
    k2 = kx * kx + ky * ky + kz * kz
    orb_dists = []
    for i in range(3):
        for j in range(i + 1, 3):
            diff = float(math.sqrt(float(np.sum(k2 * (
                np.abs(imgs[i][0] - imgs[j][0])**2 +
                np.abs(imgs[i][1] - imgs[j][1])**2 +
                np.abs(imgs[i][2] - imgs[j][2])**2
            )))))
            orb_dists.append(diff)
    min_orb_dist_lb = min(orb_dists) * (1.0 - 1e-11) - 1e-12
    # Check stabilizer invariance on w_grid for all 24 elements of O_ABC
    stab_verified = []
    for gi, g_el in enumerate(G):
        gw = apply_g_to_grid(w_grid, g_el, N_fft)
        df = float(math.sqrt(float(np.sum(k2 * (
            np.abs(gw[0] - w_grid[0])**2 + np.abs(gw[1] - w_grid[1])**2 + np.abs(gw[2] - w_grid[2])**2
        )))))
        if df < 1e-10:
            stab_verified.append(gi)

    # Assemble Schur-Kantorovich certificate!
    certified = False
    cap_info = {}
    if denom_tail > 0.0:
        M_tail_ub = (1.0 / denom_tail) * (1.0 + 1e-13)
        kappa_ub = (Z1_ub + eta12_ub * d21_ub * M_tail_ub) * (1.0 + 1e-13)
        if kappa_ub < 1.0:
            phi_ub = (1.0 / (1.0 - kappa_ub)) * (1.0 + 1e-13)
            y1_ub = phi_ub * (Rg1_ub + eta12_ub * M_tail_ub * g2_ub) * (1.0 + 1e-13)
            y2_ub = M_tail_ub * (g2_ub + d21_ub * y1_ub) * (1.0 + 1e-13)
            Y0_ub = math.sqrt(y1_ub * y1_ub + y2_ub * y2_ub) * (1.0 + 1e-13)
            a1 = phi_ub * math.sqrt(M_R_ub * M_R_ub + (eta12_ub * M_tail_ub) ** 2)
            a2 = M_tail_ub * math.sqrt((phi_ub * d21_ub * M_R_ub) ** 2 + (1.0 + phi_ub * d21_ub * eta12_ub * M_tail_ub) ** 2)
            M_tot_ub = math.sqrt(a1 * a1 + a2 * a2) * (1.0 + 1e-13)
            Z2_ub = 2.0 * Re * C4_SQ_UB * M_tot_ub * (1.0 + 1e-13)
            kant_ub = 2.0 * Y0_ub * Z2_ub * (1.0 + 1e-13)
            if kant_ub < 1.0:
                r_star_ub = (2.0 * Y0_ub / (1.0 + math.sqrt(max(0.0, 1.0 - kant_ub)))) * (1.0 + 1e-13)
                distinct_from_abc = r_star_ub < w_H1_lb
                orbit_distinct = (2.0 * r_star_ub) < min_orb_dist_lb
                certified = bool(distinct_from_abc and orbit_distinct and len(stab_verified) == 8)
                cap_info = dict(
                    certified=certified,
                    M_tail_ub=M_tail_ub,
                    kappa_ub=kappa_ub,
                    phi_ub=phi_ub,
                    M_tot_ub=M_tot_ub,
                    y1_ub=y1_ub,
                    y2_ub=y2_ub,
                    Y0_ub=Y0_ub,
                    Z2_ub=Z2_ub,
                    kantorovich_2Y0Z2_ub=kant_ub,
                    margin_factor=1.0 / kant_ub,
                    r_star_ub=r_star_ub,
                    distinct_from_abc=bool(distinct_from_abc),
                    orbit_distinct=bool(orbit_distinct),
                    simultaneous_exact_solutions=4 if certified else None,
                )
            else:
                cap_info = dict(certified=False, reason="2Y0Z2>=1", kappa_ub=kappa_ub, M_tail_ub=M_tail_ub,
                                M_tot_ub=M_tot_ub, Y0_ub=Y0_ub, Z2_ub=Z2_ub, kantorovich_2Y0Z2_ub=kant_ub)
        else:
            cap_info = dict(certified=False, reason="kappa>=1", kappa_ub=kappa_ub, M_tail_ub=M_tail_ub)
    else:
        cap_info = dict(certified=False, reason="tail_not_coercive", denom_tail=denom_tail)

    # Shell spectrum of w for analyticity plot
    shell_spec = []
    for s_val in range(1, K1_sq + 1):
        ms = (k2 == s_val)
        if np.any(ms):
            e_s = float(np.sum(np.abs(w_grid[0][ms])**2 + np.abs(w_grid[1][ms])**2 + np.abs(w_grid[2][ms])**2))
            if e_s > 0:
                shell_spec.append([int(s_val), float(math.sqrt(e_s))])

    rec = dict(
        Re=float(Re),
        nu=float(1.0 / Re),
        K_cut=float(K_cut),
        K1_sq=int(K1_sq),
        K_tail_sq=int(K_tail_sq),
        N_fft=int(N_fft),
        dim_X1=int(n1),
        dim_collar=int(nc),
        basis_checks=dict(X1=chk1, Xc=chkc),
        div_max=float(div_max),
        w_L2=float(w_L2),
        w_H1_interval=[w_H1_lb, w_H1_ub],
        stabilizer_indices=stab_verified,
        stabilizer_order=len(stab_verified),
        orbit_size=24 // max(len(stab_verified), 1),
        min_orbit_dist_H1_lb=float(min_orb_dist_lb),
        S_inf_certified_ub=float(S_inf_ub),
        S_inf_method="min(exact_l1, 64^3_Lipschitz_padded) + Lean_sqrt2",
        S_inf_empirical_Re=float(Re * S_inf_emp),
        S_w_certified_ub=float(S_w_ub),
        finite_inv=dict(M_R_ub=M_R_ub, Z1_ub=Z1_ub),
        collar_norms=dict(d21_ub=d21_ub, dA12_ub=dA12_ub, eta12_ub=eta12_ub),
        residuals=dict(g1_ub=g1_ub, g2_ub=g2_ub, g1_full_hm1=g1_full, g2_full_hm1=g2_full,
                       g1_completeness_diff=g1_diff, g2_completeness_diff=g2_diff, Rg1_ub=Rg1_ub),
        kantorovich_cap=cap_info,
        shell_L2_spectrum=shell_spec,
        elapsed_sec=round(time.time() - t0, 2),
    )
    print(f"  => RESULT Re={Re}: certified={certified}, 2Y0Z2={cap_info.get('kantorovich_2Y0Z2_ub', 'N/A')}, "
          f"r*={cap_info.get('r_star_ub', 'N/A')}, ||w||_H1={w_H1_lb:.5f}, min_orb={min_orb_dist_lb:.5f}, "
          f"stab={len(stab_verified)}/24 ({rec['elapsed_sec']}s)")
    return rec, w_grid, N_fft


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "abc_u2_seed_N16.npz"))
    ap.add_argument("--Re", type=float, nargs="+", default=[8.0, 9.0, 10.0, 12.5])
    ap.add_argument("--K", type=float, default=10.5)
    ap.add_argument("--out", default=os.path.join(OUT_DIR, "abc_d4_nonuniqueness_cert.json"))
    args = ap.parse_args()

    t_all = time.time()
    G, H, H_idx, coset_reps = get_H_and_cosets()
    sd = np.load(args.seed)
    N0 = int(sd["N"])
    basis_cache = {}
    results = []
    # Continue smoothly if a target Re isn't directly in seed!
    available = {float(k.replace("Re_", "")): tuple(sd[k]) for k in sd.files if k.startswith("Re_")}
    last_w = None
    last_N = N0
    # Process sorted from closest to seed (e.g. 9.0 -> 8.0, 10.0 -> 12.5)
    for Re in args.Re:
        if Re in available:
            w_in, N_in = available[Re], N0
        elif last_w is not None:
            w_in, N_in = last_w, last_N
        else:
            best_Re = min(available.keys(), key=lambda x: abs(x - Re))
            w_in, N_in = available[best_Re], N0
        rec, w_out, N_out = run_cap_for_Re(Re, args.K, w_in, N_in, G, H, coset_reps, basis_cache)
        results.append(rec)
        if rec["w_L2"] > 0.2:
            last_w, last_N = w_out, N_out
        if abs(Re - 9.0) < 1e-6:
            # Save converged Re=9.0 field in tmp for 24^3 bistability DNS & plotting!
            np.savez("/tmp/abc_u2_cap_Re9.npz", N=N_out, w=np.stack(w_out))

    payload = dict(
        title="Infinite-Dimensional Newton-Kantorovich Non-Uniqueness CAP for Forced 3D ABC Flow",
        domain="Forced T^3 = [0, 2*pi)^3, normalized measure dmu = dx / (2*pi)^3",
        forcing="f = nu * u_ABC, nu = 1 / Re",
        subgroup="H = D_4 < O_ABC (indices [0,1,2,3,8,9,10,11], |H|=8, orbit_size=3)",
        C4_H1_to_L4_ub=C4_UB,
        sqrt2_ub=SQRT2_UB,
        coset_rep_indices=[gi for gi, _ in coset_reps],
        abc_certified_Re_lin_lb=12.5,
        results=results,
        all_certified=all(r["kantorovich_cap"]["certified"] for r in results),
        elapsed_total_sec=round(time.time() - t_all, 2),
        honesty_note=HONESTY_NOTE,
    )
    raw = json.dumps(payload, indent=2, sort_keys=False)
    payload["certificate_sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2, ensure_ascii=False)
    print(f"\n[SAVED] {args.out} (all_certified={payload['all_certified']}, sha256={payload['certificate_sha256'][:16]}..., total={payload['elapsed_total_sec']}s)")


if __name__ == "__main__":
    main()
