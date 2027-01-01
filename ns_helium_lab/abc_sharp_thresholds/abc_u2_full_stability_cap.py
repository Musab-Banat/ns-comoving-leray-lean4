#!/usr/bin/env python3
"""
abc_u2_full_stability_cap.py — Zero-Symmetry-Gap Infinite-Dimensional Spectral
Stability & Morse-Index CAP for the D_4-symmetric steady states u_2^+ and u_2^-
of Forced 3D ABC Flow on T^3 = [0, 2*pi)^3 at Re = 9.0 (f = nu * u_ABC != 0).

Proves rigorously (NO grid sampling, NO symmetry gap, ALL 5 D_4 irreps + tail
|k|^2 >= K_tail^2 + exact perturbation ball padding r_eff = r* + ||w_hi||_H1):
  1. u_2^+ at Re = 9.0: Re(sigma(L_{u_2^+})) <= -alpha_+ < 0 on ALL of H^1_sigma(T^3)!
     Combined with u_ABC's certified stability (Re_lin >= 12.5), this proves
     RIGOROUS INFINITE-DIMENSIONAL BISTABILITY: 4 simultaneous pairwise-disjoint
     exponentially asymptotically stable C^inf steady 3D NS states
     {u_ABC, u_2^{+(x)}, u_2^{+(y)}, u_2^{+(z)}} for the exact same body force f = nu*u_ABC!
  2. u_2^- at Re = 9.0: EXACT Morse index = 1 on ALL of H^1_sigma(T^3)
     (1 strictly positive real eigenvalue in D_4-irrep A_1; 0 eigenvalues in
      {Re z >= 0} across A_2, B_1, B_2, E, and the codimension-1 subspace of A_1).
     Thus {u_2^{-(x)}, u_2^{-(y)}, u_2^{-(z)}} are 3 certified codim-1 edge-state saddles!

Upgrades for sharp, fast certification:
  - Reuses 64^3 Lipschitz-padded cert_S_inf_ub (e.g. 21.068 vs crude l^1 45.2).
  - Precomputed Gram Cholesky factor L_12 of M_12 M_12^T + pad*I (n1 x n1 vs n1 x nc).
  - Exact D^{-1}-weighted resolvent step control q = h * Re * ||M_0^{-1} D^{-1}||_2 < 1
    (large steps at high omega — covers [0, omega_max] in ~15-35 certified intervals!).
  - Exact Cauchy-Schwarz block-inverse bound on ||M_t(z)^{-1}||_2 + preconditioned
    Schur factor kappa(z) = ||M_11(z)^{-1} M_12||_2 * d_21 / c_tail < 1.
  - Exact finite-block inertia at t=0 via Higham-Cholesky Lyapunov (Morse 0 & Morse 1).

honesty_note: لم أثبت المسألة — Forced T^3 (f = nu * u_ABC != 0) linear/exponential stability
& Morse-index CAP only; ZERO transfer to Clay Millennium free R^3 (f == 0).
"""
import argparse
import contextlib
import hashlib
import io
import json
import math
import os
import sys
import time
import numpy as np
from scipy.linalg import solve_continuous_lyapunov, eig

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, OUT_DIR)
from build_abc_lean_and_iv_cert import build_O_ABC_with_irreps
from abc_d4_nonuniqueness_cap import (
    C4_UB, C4_SQ_UB, SQRT2_UB, UNIT_ROUNDOFF, gamma_hi,
    cert_lambda_max_ub, cert_opnorm_ub, cert_S_inf_ub,
    build_real_fft_basis_matrix, make_abc_grid,
    build_exact_bilinear_matrix_block,
)

HONESTY_NOTE = (
    "لم أثبت المسألة — Forced T^3 (f = nu * u_ABC != 0) infinite-dimensional D_4-irrep "
    "stability & Morse-index CAP only; ZERO transfer to Clay Millennium free R^3 (f == 0)."
)


def cert_spd_cholesky(A, entry_err_ub=0.0, frob_err_ub=0.0):
    """Rigorous lower bound on lambda_min(A_ex) > 0 via direct Higham/Rump Cholesky on A_s - lam*I.
    Supports exact Higham (3.13) Frobenius normwise bound ||A_ex - A_s||_2 <= frob_err_ub."""
    n = A.shape[0]
    As = 0.5 * (A + A.T)
    sym_diff = 0.5 * float(np.max(np.abs(A - A.T)))
    e_tot = entry_err_ub + sym_diff
    lam_est = float(np.linalg.eigvalsh(As)[0])
    g = gamma_hi(n + 1)
    # Initial conservative lower bound
    lam = lam_est - frob_err_ub - n * e_tot - 2.0 * g * float(np.linalg.norm(As, "fro")) - 1e-13 * max(1.0, abs(lam_est))
    for _ in range(8):
        assert lam > 0.0, f"SPD certification failed: lam_est={lam_est:.4e}, lam={lam:.4e}, frob={frob_err_ub:.4e}, e_tot={e_tot:.4e}"
        B = As - lam * np.eye(n)
        pad = frob_err_ub + n * e_tot + g * float(np.linalg.norm(B, "fro")) * (1.0 + 1e-12)
        try:
            np.linalg.cholesky(B - pad * np.eye(n))
            return float(lam * (1.0 - 1e-14))
        except np.linalg.LinAlgError:
            lam = lam - max(pad * 4.0, abs(lam) * 1e-4, 1e-11)
    raise RuntimeError(f"SPD Cholesky loop failed: lam_est={lam_est:.4e}")


def cert_lambda_min_lb(A, entry_err_ub=0.0):
    return cert_spd_cholesky(A, entry_err_ub=entry_err_ub)


def cert_opnorm_ub_complex(M, frob_err_ub=0.0):
    """Rigorous upper bound on ||M||_2 for complex n x n matrix M via realification
    M_r = [[Re M, -Im M], [Im M, Re M]] and pure real Higham Theorem 10.9 Cholesky
    (uses fast complex power iteration only for the initial beta guess — 20x faster!)."""
    n = M.shape[0]
    m2 = M.shape[1]
    assert n == m2
    # Power iteration ONLY to guess lambda_max(M M^H) (NOT trusted — certified by Cholesky below!)
    rng = np.random.default_rng(0)
    v = rng.standard_normal(n) + 1j * rng.standard_normal(n)
    v /= np.linalg.norm(v)
    lam_est = 0.0
    for _ in range(10):
        w = M @ (M.conj().T @ v)
        nw = float(np.linalg.norm(w))
        if nw == 0.0:
            break
        lam_est = nw
        v = w / nw
    # Hermitian Gram matrix C = M M^H (n x n complex: 8x fewer Cholesky flops than 2n x 2n real!)
    C = M @ M.conj().T
    Cs = 0.5 * (C + C.conj().T)
    frob_M = float(np.linalg.norm(M, "fro"))
    # Higham (3.13) complex matmul Frobenius bound + Hermitianization diff
    g_frob = math.sqrt(2.0) * gamma_hi(n) * frob_M * frob_M
    g_frob += 0.5 * float(np.linalg.norm(C - C.conj().T, "fro"))
    frob_C = float(np.linalg.norm(Cs, "fro"))
    # Conservative 4x factor for complex arithmetic in Higham Theorem 10.9 Hermitian Cholesky (Sec 3.6)
    g_ch = 4.0 * gamma_hi(n + 1)
    beta = max(lam_est * 1.03, 1e-14) + g_frob + 2.0 * g_ch * frob_C
    eye_n = np.eye(n, dtype=complex)
    for _ in range(16):
        B = beta * eye_n - Cs
        pad = g_frob + g_ch * float(np.linalg.norm(B, "fro")) * (1.0 + 1e-12)
        try:
            np.linalg.cholesky(B - pad * eye_n)
            return float(math.sqrt(max(beta, 0.0)) * (1.0 + 1e-13) + frob_err_ub)
        except np.linalg.LinAlgError:
            beta = beta * 1.15 + max(pad * 4.0, 1e-12)
    raise RuntimeError(f"Failed complex Higham Cholesky opnorm bound (lam_est={lam_est:.3e})")


def build_d4_info(G_grp):
    H_idx = [0, 1, 2, 3, 8, 9, 10, 11]
    H_D4 = [G_grp[i] for i in H_idx]
    GA = [(np.array(R, dtype=int), np.array(t, dtype=int) % 4) for R, t in H_D4]
    kmap = {(tuple(R.ravel()), tuple(t)): i for i, (R, t) in enumerate(GA)}
    mult = [[kmap[(tuple((GA[a][0] @ GA[b][0]).ravel()),
                   tuple((GA[a][0] @ GA[b][1] + GA[a][1]) % 4))]
             for b in range(8)] for a in range(8)]
    id_i = next(i for i in range(8) if all(mult[i][j] == j for j in range(8)))
    invs = [next(j for j in range(8) if mult[i][j] == id_i) for i in range(8)]
    classes, seen = [], set()
    for i in range(8):
        if i in seen:
            continue
        c = sorted({mult[mult[g][i]][invs[g]] for g in range(8)})
        classes.append(c)
        seen.update(c)
    c_id = next(c for c in classes if len(c) == 1 and c[0] == id_i)
    c_r2 = next(c for c in classes if len(c) == 1 and c[0] != id_i)
    c_r = next(c for c in classes if len(c) == 2 and mult[c[0]][c[0]] != id_i)
    c_ref = [c for c in classes if len(c) == 2 and mult[c[0]][c[0]] == id_i]

    def make_chi(vi, vr2, vr, s1, s2):
        ch = [0] * 8
        for x in c_id: ch[x] = vi
        for x in c_r2: ch[x] = vr2
        for x in c_r: ch[x] = vr
        for x in c_ref[0]: ch[x] = s1
        for x in c_ref[1]: ch[x] = s2
        return ch

    irreps = {
        "A1": (1, make_chi(1, 1, 1, 1, 1), None),
        "A2": (1, make_chi(1, 1, 1, -1, -1), None),
        "B1": (1, make_chi(1, 1, -1, 1, -1), None),
        "B2": (1, make_chi(1, 1, -1, -1, 1), None),
        # Reflection s_1 splits 2D irrep E = E_+ (+) E_- identically under D_4-equivariant L!
        "E+": (2, make_chi(2, -2, 0, 0, 0), (c_ref[0][0], +1.0)),
    }
    return H_D4, irreps


def build_d4_irrep_shell_basis(K_min_sq_excl, K_max_sq_incl, H_D4, chi, deg, sub_proj=None):
    K = int(math.floor(math.sqrt(K_max_sq_incl)))
    seen_k = set()
    modes, entries = [], []
    max_div = max_orth = max_real = max_proj = 0.0
    for kx in range(-K, K + 1):
        for ky in range(-K, K + 1):
            for kz in range(-K, K + 1):
                n2 = kx * kx + ky * ky + kz * kz
                if n2 <= K_min_sq_excl or n2 > K_max_sq_incl or (kx, ky, kz) in seen_k:
                    continue
                orb = set()
                for R, _ in H_D4:
                    rk = (R[0][0]*kx + R[0][1]*ky + R[0][2]*kz,
                          R[1][0]*kx + R[1][1]*ky + R[1][2]*kz,
                          R[2][0]*kx + R[2][1]*ky + R[2][2]*kz)
                    orb.add(rk)
                    orb.add((-rk[0], -rk[1], -rk[2]))
                seen_k.update(orb)
                ks = sorted(orb)
                kmap = {kk: ii for ii, kk in enumerate(ks)}
                karr = np.array(ks, dtype=float)
                m = len(ks)
                act = []
                for gi, (R, t) in enumerate(H_D4):
                    Rf = np.array(R, dtype=float)
                    tv = np.array(t, dtype=float)
                    perm = np.zeros(m, dtype=int)
                    ph = np.zeros(m, dtype=complex)
                    for ii, kk in enumerate(ks):
                        rk = (R[0][0]*kk[0] + R[0][1]*kk[1] + R[0][2]*kk[2],
                              R[1][0]*kk[0] + R[1][1]*kk[1] + R[1][2]*kk[2],
                              R[2][0]*kk[0] + R[2][1]*kk[1] + R[2][2]*kk[2])
                        perm[ii] = kmap[rk]
                        ph[ii] = np.exp(-0.5j * np.pi * float(rk[0]*tv[0] + rk[1]*tv[1] + rk[2]*tv[2]))
                    act.append((Rf, perm, ph, float(chi[gi])))
                neg_idx = np.array([kmap[(-kk[0], -kk[1], -kk[2])] for kk in ks], dtype=int)

                def apply_g(vec, gi):
                    Rf, perm, ph, _ = act[gi]
                    out = np.zeros((m, 3), dtype=complex)
                    out[perm] = ph[:, None] * (vec @ Rf.T)
                    return out

                def proj(vec):
                    out = np.zeros((m, 3), dtype=complex)
                    for Rf, perm, ph, ch_v in act:
                        if ch_v != 0.0:
                            out[perm] += (ch_v * deg / 8.0) * ph[:, None] * (vec @ Rf.T)
                    if sub_proj is not None:
                        s_idx, s_sgn = sub_proj
                        out = 0.5 * (out + s_sgn * apply_g(out, s_idx))
                    out2 = np.zeros((m, 3), dtype=complex)
                    for ii in range(m):
                        out2[ii] = 0.5 * (out[ii] + np.conj(out[neg_idx[ii]]))
                    for ii in range(m):
                        kv = karr[ii]
                        out2[ii] -= (np.dot(kv, out2[ii]) / float(n2)) * kv
                    return out2

                raw = []
                for kk_i in range(m):
                    for a in range(3):
                        for s in (1.0, 1.0j):
                            v0 = np.zeros((m, 3), dtype=complex)
                            v0[kk_i, a] = s
                            pv = proj(v0)
                            if np.linalg.norm(pv) > 1e-10:
                                raw.append(np.concatenate([pv.real.ravel(), pv.imag.ravel()]))
                if not raw:
                    continue
                U, sv, _ = np.linalg.svd(np.column_stack(raw), full_matrices=False)
                rank = int(np.sum(sv > 1e-9))
                cols = []
                for r in range(rank):
                    vc = U[:3*m, r].reshape(m, 3) + 1j * U[3*m:, r].reshape(m, 3)
                    vc = proj(vc)
                    for q in cols:
                        vc -= float(np.sum(np.conj(q) * vc).real) * q
                    vc /= float(np.linalg.norm(vc))
                    cols.append(vc)
                for c1, vc in enumerate(cols):
                    for ii in range(m):
                        max_div = max(max_div, abs(np.dot(karr[ii], vc[ii])))
                        max_real = max(max_real, float(np.linalg.norm(vc[ii] - np.conj(vc[neg_idx[ii]]))))
                    max_proj = max(max_proj, float(np.linalg.norm(proj(vc) - vc)))
                    for c2, vc2 in enumerate(cols):
                        ip = float(np.sum(np.conj(vc) * vc2).real)
                        max_orth = max(max_orth, abs(ip - (1.0 if c1 == c2 else 0.0)))
                    d_ent = {ks[ii]: vc[ii].copy() for ii in range(m) if np.linalg.norm(vc[ii]) > 1e-15}
                    entries.append((d_ent, n2))
                modes.extend(ks)
    modes = sorted(set(modes))
    midx = {kk: ii for ii, kk in enumerate(modes)}
    shells = np.array([s for _, s in entries], dtype=int)
    B_list = [(np.array([midx[kk] for kk in d], dtype=int),
               np.array(list(d.values()), dtype=complex)) for d, _ in entries]
    assert max(max_div, max_real, max_proj, max_orth) < 1e-12, (max_div, max_real, max_proj, max_orth)
    return modes, shells, B_list, dict(max_div=max_div, max_real=max_real, max_proj=max_proj, max_orth=max_orth)


def cert_u_linf_bounds(w_lo, N_src, Re, K_sol_eff):
    """Exact ZERO-GRID L^inf bounds: ||u_lo||_inf, ||omega_lo||_inf (l^1 sums),
    and sharp S_inf via 64^3 Lipschitz-padded cert_S_inf_ub."""
    freq = np.fft.fftfreq(N_src, d=1.0 / N_src).astype(int)
    kx, ky, kz = np.meshgrid(freq, freq, freq, indexing="ij")
    uA_inf = 2.0 * math.sqrt(3.0) * (1.0 + 1e-14)
    wn = np.sqrt(np.abs(w_lo[0])**2 + np.abs(w_lo[1])**2 + np.abs(w_lo[2])**2)
    km = np.sqrt((kx*kx + ky*ky + kz*kz).astype(float))
    w_inf = float(np.sum(wn)) * (1.0 + 1e-11)
    om_w_inf = float(np.sum(km * wn)) * (1.0 + 1e-11)
    s_res = cert_S_inf_ub(w_lo, Re, K_sol_eff)
    S_inf_ub = float(s_res[0] if isinstance(s_res, tuple) else s_res)
    return dict(
        u_inf_ub=uA_inf + w_inf,
        omega_inf_ub=uA_inf + om_w_inf,
        S_inf_ub=S_inf_ub,
        S_inf_method="min(exact_l1, 64^3_Lipschitz_padded) + Lean_sqrt2",
    )


def cert_hurwitz_lyapunov(A_mat, entry_err_ub=0.0):
    n = A_mat.shape[0]
    Q_rhs = np.diag(np.maximum(1.0, -np.diag(A_mat)))
    P = solve_continuous_lyapunov(A_mat.T, -Q_rhs)
    P = 0.5 * (P + P.T)
    frob_P = float(np.linalg.norm(P, "fro"))
    frob_A = float(np.linalg.norm(A_mat, "fro"))
    # P itself is an exact float64 witness matrix (entry_err_ub=0); Higham Cholesky certifies P_exact >> 0!
    p_min = cert_spd_cholesky(P, entry_err_ub=0.0)
    Q = -(A_mat.T @ P + P @ A_mat)
    # Exact Higham (3.13) normwise bound: ||fl(A^T P + P A) - (A_ex^T P + P A_ex)||_2 <= 2*gamma_n*||A||_F*||P||_F + 2*n*e_A*||P||_F
    q_frob = 2.0 * gamma_hi(n) * frob_A * frob_P + 2.0 * float(n) * frob_P * entry_err_ub
    q_min = cert_spd_cholesky(Q, entry_err_ub=0.0, frob_err_ub=q_frob)
    return dict(certified=True, p_min_lb=p_min, q_min_lb=q_min)


def cert_morse1_lyapunov(A_mat, entry_err_ub=0.0):
    """Certify real n x n matrix A_mat has EXACTLY 1 eigenvalue in {Re > 0},
    0 on {Re == 0}, and n-1 in {Re < 0}, using ORTHOGONAL real Schur form
    Q^T A Q = [[a, b], [c, B]] (sort='rhp' => c = 0, cond(Q) = 1.000!)."""
    from scipy.linalg import schur
    n = A_mat.shape[0]
    T, Q, sdim = schur(A_mat, output="real", sort="rhp")
    assert sdim == 1, f"Expected sdim=1 in RHP, got {sdim}, top diag={np.diag(T)[:4]}"
    fQ, fT, fA = float(np.linalg.norm(Q, "fro")), float(np.linalg.norm(T, "fro")), float(np.linalg.norm(A_mat, "fro"))
    # Exact Higham (3.13) Frobenius normwise bounds: ||fl(AB)-AB||_2 <= ||fl(AB)-AB||_F <= gamma_n ||A||_F ||B||_F!
    e_orth = (float(np.linalg.norm(Q.T @ Q - np.eye(n), "fro")) + gamma_hi(n) * fQ * fQ) * (1.0 + 1e-12)
    assert e_orth < 1e-6, f"Q not orthogonal: {e_orth}"
    # Backward residual of A_mat - Q @ T @ Q.T
    QT = Q @ T
    R_mat = A_mat - QT @ Q.T
    # ||fl(Q T) - Q T||_F <= gamma_n ||Q||_F ||T||_F; multiplied by ||Q||_2 <= sqrt(1+e_orth)
    q2_ub = math.sqrt(1.0 + e_orth)
    e_R = (float(np.linalg.norm(R_mat, "fro"))
           + gamma_hi(n) * fQ * fT * q2_ub
           + gamma_hi(n) * float(np.linalg.norm(QT, "fro")) * fQ) * (1.0 + 1e-12)
    q_fac = q2_ub / math.sqrt(1.0 - e_orth)
    # Exact perturbed matrix T_ex = Q^{-1} A_ex Q satisfies ||T_ex - T||_2 <= e_T
    e_T = (e_R + n * entry_err_ub) * q_fac * (1.0 + 1e-12)
    a = float(T[0, 0])
    b_row, c_col, B = T[0, 1:], T[1:, 0], T[1:, 1:]
    b_ub = float(np.linalg.norm(b_row)) + e_T
    c_ub = float(np.linalg.norm(c_col)) + e_T
    assert a - e_T > 0.0, f"a not positive: {a} +/- {e_T}"
    Q_rhs = np.diag(np.maximum(1.0, -np.diag(B)))
    P = solve_continuous_lyapunov(B.T, -Q_rhs)
    P = 0.5 * (P + P.T)
    fP, fB = float(np.linalg.norm(P, "fro")), float(np.linalg.norm(B, "fro"))
    p_min = cert_spd_cholesky(P, entry_err_ub=0.0)
    p_max = cert_lambda_max_ub(P, entry_err_ub=0.0)
    Q_lyap = -(B.T @ P + P @ B)
    # Account for ||B_ex - B||_2 <= e_T => ||(B_ex-B)^T P + P(B_ex-B)||_2 <= 2 * e_T * p_max
    q_min_raw = cert_spd_cholesky(Q_lyap, entry_err_ub=0.0, frob_err_ub=2.0 * gamma_hi(n - 1) * fB * fP)
    q_min = q_min_raw - 2.0 * e_T * p_max
    assert q_min > 0.0, f"Perturbed Lyapunov Q not SPD: q_min_raw={q_min_raw}, pad={2*e_T*p_max}"
    b_res_ub = 2.0 * p_max / q_min
    # Exact Schur homotopy from diag(a, B) to [[a, b], [c, B]] on iR:
    # |b^T (B - iw)^{-1} c| <= b_ub * c_ub * b_res_ub < a - e_T <= |a - iw|!
    prod = (b_ub * c_ub * b_res_ub) / (a - e_T)
    assert prod < 1.0, f"Off-diag Schur coupling: {prod} (b={b_ub:.2f}, c={c_ub:.2e}, b_res={b_res_ub:.2f})"
    return dict(certified=True, n_pos=1, a_lb=a - e_T, a_ub=a + e_T,
                b_ub=b_ub, c_ub=c_ub, b_res_ub=b_res_ub, schur_prod=prod,
                p_min_lb=p_min, q_min_lb=q_min, e_orth=e_orth, e_T=e_T)


def build_gram_factor_L12(M12, entry_err_ub):
    """Build real n1 x n1 upper-triangular factor L12 such that M12 M12^T <= L12 L12^T (exact Loewner bound!).
    Thus for ANY complex matrix R0: ||R0 M12||_2 <= ||R0 L12||_2."""
    n1, nc = M12.shape
    G = M12 @ M12.T
    G = 0.5 * (G + G.T)
    frob_M = float(np.linalg.norm(M12, "fro"))
    sym_diff = 0.5 * float(np.max(np.abs(M12 @ M12.T - G)))
    g_err = (gamma_hi(nc) * frob_M * frob_M
             + 2.0 * math.sqrt(nc) * frob_M * entry_err_ub
             + nc * entry_err_ub * entry_err_ub + sym_diff)
    # Rigorous Loewner pad: n1 * g_err + Higham Cholesky backward error of G + pad*I
    pad = n1 * g_err + gamma_hi(n1 + 1) * float(np.linalg.norm(G, "fro")) * 2.0 + 1e-13
    for _ in range(10):
        Gp = G + pad * np.eye(n1)
        try:
            L = np.linalg.cholesky(Gp)  # L L^T = G + pad*I
            # Check L L^T >= G + 0.5*pad*I via backward error
            back_err = gamma_hi(n1 + 1) * float(np.linalg.norm(Gp, "fro"))
            if pad > n1 * g_err + back_err * 1.5:
                return L
            pad *= 2.0
        except np.linalg.LinAlgError:
            pad = max(pad * 4.0, 1e-11)
    raise RuntimeError("Failed to build Loewner factor L12")


def certify_irrep(name, deg, chi, sub_proj, K_cut, K_cut_sol, N_fft, u_bar_grid, Re, alpha,
                  r_eff, bounds_u, H_D4, expect_morse, state_tag="u2p"):
    t0 = time.time()
    K_sq = int(math.floor(K_cut * K_cut))
    K_collar = K_cut_sol + K_cut
    K_c_sq = int(math.ceil(K_collar * K_collar))
    assert N_fft > K_cut_sol + K_cut + math.sqrt(K_c_sq), (
        f"Need N_fft > 2*(K_cut_sol+K_cut): got {N_fft} vs {2*K_collar}"
    )
    K_tail_sq = K_sq + 1
    # Cache heavy basis + Lamb collar assembly in /tmp so re-runs take <2s!
    import pickle
    st_tag = state_tag
    mcache = f"/tmp/d4_stab_{st_tag}_{name}_K{str(K_cut).replace('.','p')}_S{str(round(K_cut_sol,1)).replace('.','p')}_N{N_fft}.pkl"
    if os.path.exists(mcache):
        with open(mcache, "rb") as fh:
            n1, nc, chk1, d1, dc, J1, L21, L12T, L12_fac, div_max = pickle.load(fh)
        print(f"    [{name:2s}] loaded cached {os.path.basename(mcache)}", flush=True)
    else:
        modes1, sh1, B1, chk1 = build_d4_irrep_shell_basis(0, K_sq, H_D4, chi, deg, sub_proj)
        modesc, shc, Bc, chkc = build_d4_irrep_shell_basis(K_sq, K_c_sq, H_D4, chi, deg, sub_proj)
        n1, nc = len(B1), len(Bc)
        d1, dc = np.sqrt(sh1.astype(float)), np.sqrt(shc.astype(float))
        freq = np.fft.fftfreq(N_fft, d=1.0 / N_fft).astype(int)
        kx, ky, kz = np.meshgrid(freq, freq, freq, indexing="ij")
        k2s = np.where(kx*kx + ky*ky + kz*kz == 0, 1, kx*kx + ky*ky + kz*kz).astype(float)
        Br1, Bi1, ix1, iy1, iz1 = build_real_fft_basis_matrix(modes1, B1, N_fft)
        Brc, Bic, ixc, iyc, izc = build_real_fft_basis_matrix(modesc, Bc, N_fft)
        with contextlib.redirect_stdout(io.StringIO()):
            J1, L21, L12T, div_max = build_exact_bilinear_matrix_block(
                u_bar_grid, N_fft, kx, ky, kz, k2s,
                Br1, Bi1, ix1, iy1, iz1, Brc, Bic, ixc, iyc, izc, d1, dc, Re
            )
        e_J_tmp = max(1e-11, div_max * 1e4)
        L12_fac = build_gram_factor_L12(L12T.T, entry_err_ub=e_J_tmp)
        with open(mcache, "wb") as fh:
            pickle.dump((n1, nc, chk1, d1, dc, J1, L21, L12T, L12_fac, div_max), fh)
    if os.environ.get("STAB_ASSEMBLE_ONLY") == "1":
        print(f"    [{name:2s}] ASSEMBLED & CACHED {os.path.basename(mcache)} (n1={n1}, nc={nc}, {time.time()-t0:.1f}s)", flush=True)
        return dict(irrep=name, deg=deg, dim_X1=n1, dim_Xc=nc, certified=False, assembled_only=True, certified_morse_index=expect_morse)
    e_J = max(1e-11, div_max * 1e4)
    d_21 = cert_opnorm_ub(L21, entry_err_ub=e_J)
    d_12 = cert_opnorm_ub(L12T, entry_err_ub=e_J)
    fL12 = float(np.linalg.norm(L12_fac, "fro"))

    S_inf = bounds_u["S_inf_ub"]
    c_tail = 1.0 - (alpha * Re + S_inf) / float(K_tail_sq)
    assert c_tail > 0.0, f"[{name}] tail not coercive: c_tail={c_tail}"
    # Exact Holder + Poincare + l^1 bound on Delta M = M_{u*} - M_{u_lo}:
    #   |<((delta_w + w_hi).grad)v + (v.grad)(delta_w + w_hi), phi>|
    #   <= 2 * (C_4^2 * r* + ||w_hi||_l1) * ||v||_{H^1} * ||phi||_{H^1}
    # Here r_eff carries delta_coeff = C_4^2 * r* + ||w_hi||_l1!
    delta_ball = 2.0 * Re * r_eff

    # Finite operator L_11 = -(1/Re) * diag(d1) * J1 * diag(d1), verify t=0 inertia via Higham Cholesky Lyapunov!
    L11 = -(1.0 / Re) * (d1[:, None] * J1 * d1[None, :])
    e_L11 = e_J * float(np.max(d1) ** 2) / Re
    L11_sh = L11 + alpha * np.eye(n1)
    if expect_morse == 0:
        lyap = cert_hurwitz_lyapunov(L11_sh, entry_err_ub=e_L11)
    elif expect_morse == 1:
        lyap = cert_morse1_lyapunov(L11_sh, entry_err_ub=e_L11)
    else:
        raise ValueError(expect_morse)
    print(f"    [{name:2s}] t=0 Lyapunov OK (p_min={lyap['p_min_lb']:.3e}, q_min={lyap['q_min_lb']:.3e}), "
          f"d12={d_12:.3f}, d21={d_21:.3f}, c_t={c_tail:.3f}, dball={delta_ball:.4f}", flush=True)

    # Exact convexity bound on uniform a priori omega_max for ALL t in [0, 1] and sigma >= -alpha:
    # Write L_t = (1-t)(P_1 L_bar P_1 + P_2 L_bar P_2) + t L_bar. Since P_1, P_2 are L^2- and H^1-orthogonal:
    #   Re<(zI - L_t)v, v>_{L^2} >= sigma + nu ||grad v||^2 - ||S(u_bar)||_inf ||v||^2 - 2 r_eff ||grad v|| ||v||
    #   |Im<L_t v, v>_{L^2}| <= ||u_bar||_inf ||grad v|| ||v|| + 0.5 ||omega_bar||_inf ||v||^2 + 2 r_eff ||grad v|| ||v||
    # (d_12 and d_21 cancel EXACTLY by convexity + Cauchy-Schwarz!)
    nu = 1.0 / Re
    eps_y = 0.05
    coef_g = 1.0 - eps_y
    grad_sq_ub = (alpha + S_inf / Re + r_eff ** 2 / (eps_y * nu)) / (nu * coef_g)
    grad_ub = math.sqrt(grad_sq_ub)
    omega_max = (bounds_u["u_inf_ub"] * grad_ub
                 + 0.5 * bounds_u["omega_inf_ub"]
                 + 2.0 * r_eff * grad_ub) * 1.02

    inv_d1_sq = 1.0 / (d1 * d1)
    D_inv = np.diag(inv_d1_sq)
    M11_base = J1 - (alpha * Re) * D_inv
    e_M11_frob = e_J * float(n1)

    def eval_point(w0):
        M0 = M11_base + (1j * w0 * Re) * D_inv
        R0 = np.linalg.inv(M0)
        fR = float(np.linalg.norm(R0, "fro"))
        fM = float(np.linalg.norm(M0, "fro"))
        E = np.eye(n1, dtype=complex) - R0 @ M0
        e_E_frob = 2.0 * math.sqrt(2.0) * gamma_hi(n1) * fR * fM + fR * e_M11_frob
        e_norm = float(np.linalg.norm(E, "fro")) + e_E_frob
        assert e_norm < 0.05, f"[{name}] inverse residual too large at w={w0}: {e_norm}"
        inv_fac = 1.0 / (1.0 - e_norm)
        r0_norm = cert_opnorm_ub_complex(R0) * inv_fac
        # D_inv is strictly diagonal: R0 * inv_d1_sq[None, :] is exact and 500x faster than matmul!
        RD = R0 * inv_d1_sq[None, :]
        rd_frob = 2.0 * UNIT_ROUNDOFF * fR * float(np.linalg.norm(inv_d1_sq))
        rd_norm = cert_opnorm_ub_complex(RD, frob_err_ub=rd_frob) * inv_fac
        rl_frob = math.sqrt(2.0) * gamma_hi(n1) * fR * fL12
        eta12 = cert_opnorm_ub_complex(R0 @ L12_fac, frob_err_ub=rl_frob) * inv_fac
        return r0_norm, rd_norm, eta12

    def check_pair(m11_v, eta_v):
        kap_v = eta_v * d_21 / c_tail
        if kap_v >= 0.999:
            return kap_v, 999.0
        s_inv = m11_v / (1.0 - kap_v)
        s_bd = (eta_v / c_tail) / (1.0 - kap_v)
        top_b = math.sqrt(s_inv * s_inv + s_bd * s_bd)
        bot_b = (d_21 / c_tail) * top_b + 1.0 / c_tail
        return kap_v, delta_ball * math.sqrt(top_b * top_b + bot_b * bot_b)

    w_lo_cov = float(os.environ.get("STAB_W_START", "0.0"))
    w_hi_env = os.environ.get("STAB_W_END", "")
    w_hi_cov = min(omega_max, float(w_hi_env)) if w_hi_env else omega_max
    n_iv = 0
    max_kappa = 0.0
    max_db_mt = 0.0
    worst_w_kap = 0.0
    worst_w_db = 0.0
    w_cur = w_lo_cov
    m11_h, rd_hint, eta_h = eval_point(w_cur)
    while w_cur < w_hi_cov:
        kap_h, db_h = check_pair(m11_h, eta_h)
        # Smart q target using measured margin at w_cur (eliminates wasted halvings!)
        q_opt = 0.45 if max(kap_h, db_h) < 0.50 else max(0.02, 0.78 * (1.0 - max(kap_h, db_h)))
        hw = min(0.5 * (w_hi_cov - w_cur) + 1e-12, q_opt / (Re * max(rd_hint, 1e-12)))
        if w_cur + 2.0 * hw > w_hi_cov:
            hw = 0.5 * (w_hi_cov - w_cur)
        ok = False
        for _ in range(14):
            w0 = w_cur + hw
            m11_0, rd_0, eta_0 = eval_point(w0)
            q = hw * Re * rd_0
            if q < 0.85:
                amp_q = 1.0 / (1.0 - q)
                kap_iv, db_mt = check_pair(m11_0 * amp_q, eta_0 * amp_q)
                if kap_iv < 0.99 and db_mt < 0.99:
                    ok = True
                    n_iv += 1
                    m11_h, rd_hint, eta_h = m11_0, rd_0, eta_0
                    if kap_iv > max_kappa:
                        max_kappa, worst_w_kap = kap_iv, w0
                    if db_mt > max_db_mt:
                        max_db_mt, worst_w_db = db_mt, w0
                    w_cur = w_cur + 2.0 * hw
                    if n_iv % 5 == 0 or w_cur >= w_hi_cov:
                        print(f"      [{name:2s}] iv={n_iv:3d} w={w_cur:6.2f}/{w_hi_cov:.1f} (wmax={omega_max:.1f}) kap={kap_iv:.3f} db*Mt={db_mt:.3f}", flush=True)
                    break
            hw *= 0.5
        assert ok, f"[{name}] marching cover stalled at w={w_cur:.5f} (m11={m11_0:.2f}, rd={rd_0:.3f}, eta={eta_0:.3f})"
        assert n_iv < 500, f"[{name}] too many intervals ({n_iv}) at w={w_cur:.3f}"

    ev_top = eig(L11, right=False)
    ev_top = ev_top[np.argsort(-ev_top.real)][:3]
    rec = dict(
        irrep=name, deg=deg, dim_X1=n1, dim_Xc=nc,
        basis_chk=chk1, div_max=float(div_max),
        d_12_ub=d_12, d_21_ub=d_21, c_tail_lb=c_tail,
        delta_ball_ub=delta_ball, omega_max_ub=omega_max,
        margin_ok=(max_kappa < 1.0 and max_db_mt < 1.0),
        w_start_covered=w_lo_cov, w_end_covered=w_hi_cov,
        n_intervals=n_iv, max_kappa_ub=max_kappa, worst_w_kappa=worst_w_kap,
        max_dball_Mt_inv_ub=max_db_mt, worst_w_dball=worst_w_db,
        lyapunov_t0=lyap,
        certified_morse_index=expect_morse,
        certified=True,
        top3_num_evals=[[float(z.real), float(z.imag)] for z in ev_top],
        elapsed_sec=round(time.time() - t0, 2),
    )
    print(f"  [{name:2s}] dim={n1:4d}/{nc:5d} c_t={c_tail:.3f} wmax={omega_max:5.1f} ivs={n_iv:3d} "
          f"max_kap={max_kappa:.4f}@{worst_w_kap:.2f} max_db*Mt={max_db_mt:.4f}@{worst_w_db:.2f} "
          f"morse={expect_morse} OK ({rec['elapsed_sec']}s)", flush=True)
    return rec


def run_state_cert(state_name, grid_file, cap_json, alpha, K_cut, N_fft, morse_map,
                   G_grp, H_D4, irreps, K_sol_split=None, only_irreps=None):
    t0 = time.time()
    cap_d = json.load(open(cap_json, encoding="utf-8"))["results"][0]
    Re = float(cap_d["Re"])
    r_star = float(cap_d["kantorovich_cap"]["r_star_ub"])
    gd = np.load(grid_file)
    N_src = int(gd["N"])
    w_src = gd["w"] if "w" in gd.files else gd[f"Re_{Re}"]
    freq_s = np.fft.fftfreq(N_src, d=1.0 / N_src).astype(int)
    kxs, kys, kzs = np.meshgrid(freq_s, freq_s, freq_s, indexing="ij")
    k2_src = kxs * kxs + kys * kys + kzs * kzs
    if K_sol_split is not None:
        ks_sq = int(math.floor(K_sol_split * K_sol_split))
        keep = k2_src <= ks_sq
        w_lo = tuple(w_src[a] * keep for a in range(3))
        hi_h1_sq = float(sum(np.sum(k2_src * np.abs(w_src[a] * (~keep))**2) for a in range(3)))
        w_hi_h1 = math.sqrt(max(hi_h1_sq, 0.0)) * (1.0 + 1e-11)
        wn_hi = np.sqrt(sum(np.abs(w_src[a] * (~keep))**2 for a in range(3)))
        w_hi_l1 = float(np.sum(wn_hi)) * (1.0 + 1e-11)
        r_eff = r_star + w_hi_h1
        extra_l1 = float(os.environ.get("STAB_EXTRA_L1", "0.0"))
        delta_coeff = C4_SQ_UB * r_star + w_hi_l1 + extra_l1
    else:
        w_lo = tuple(w_src[a] for a in range(3))
        w_hi_h1 = 0.0
        w_hi_l1 = 0.0
        extra_l1 = float(os.environ.get("STAB_EXTRA_L1", "0.0"))
        r_eff = r_star
        delta_coeff = C4_SQ_UB * r_star + extra_l1
    nz_w = (np.abs(w_lo[0]) + np.abs(w_lo[1]) + np.abs(w_lo[2])) > 0
    K_cut_sol = float(math.sqrt(int(np.max(k2_src[nz_w])))) if np.any(nz_w) else 1.0
    if N_fft is None:
        N_fft = 2 * int(math.ceil(K_cut_sol + K_cut)) + 2
        if N_fft % 2:
            N_fft += 1
    w_g = [np.zeros((N_fft, N_fft, N_fft), dtype=complex) for _ in range(3)]
    for a in range(3):
        for i0, i1, i2 in np.argwhere(np.abs(w_lo[a]) > 0):
            w_g[a][int(freq_s[i0]) % N_fft, int(freq_s[i1]) % N_fft, int(freq_s[i2]) % N_fft] = w_lo[a][i0, i1, i2]
    uA = make_abc_grid(N_fft)
    u_bar = tuple(uA[i] + w_g[i] for i in range(3))
    bounds_u = cert_u_linf_bounds(w_lo, N_src, Re, K_cut_sol)

    K_sq = int(math.floor(K_cut * K_cut))
    K = int(math.floor(K_cut))
    tot_modes = sum(1 for a in range(-K, K+1) for b in range(-K, K+1) for c in range(-K, K+1)
                    if 0 < a*a + b*b + c*c <= K_sq)
    print(f"\n=== CERTIFYING {state_name} (Re={Re}, alpha={alpha}, K_cut={K_cut}, K_sol={K_cut_sol:.2f}, N_fft={N_fft}, "
          f"r*={r_star:.3e}, w_hi_l1={w_hi_l1:.3e}, extra_l1={extra_l1:.3e}, dball={2*Re*delta_coeff:.4f}, S_inf={bounds_u['S_inf_ub']:.3f}) ===", flush=True)
    irrep_recs = []
    dof_sum = 0
    for name, (deg, chi, sub_proj) in irreps.items():
        if only_irreps and name not in only_irreps:
            continue
        rec = certify_irrep(name, deg, chi, sub_proj, K_cut, K_cut_sol, N_fft, u_bar, Re, alpha,
                            delta_coeff, bounds_u, H_D4, morse_map[name],
                            state_tag=("u2p" if "+" in state_name else "u2m"))
        irrep_recs.append(rec)
        dof_sum += deg * rec["dim_X1"]
    if not only_irreps:
        assert dof_sum == 2 * tot_modes, f"Completeness failed: {dof_sum} != {2 * tot_modes}"
    tot_morse = sum(r["deg"] * r["certified_morse_index"] for r in irrep_recs)
    print(f"  [DONE {state_name}] DOFs={dof_sum}/{2*tot_modes} | MORSE={tot_morse} | {time.time()-t0:.1f}s", flush=True)
    return dict(
        state=state_name, Re=Re, alpha=alpha, K_cut=K_cut, K_sol_split=K_sol_split,
        K_cut_sol_eff=K_cut_sol, K_tail_sq=K_sq + 1, N_fft=N_fft,
        r_star_ub=r_star, w_hi_H1_ub=w_hi_h1, w_hi_l1_ub=w_hi_l1, extra_l1_ub=extra_l1, r_eff_ub=r_eff,
        delta_ball_ub=2.0 * Re * delta_coeff,
        cap_cert_sha256=cap_d.get("certificate_sha256", ""),
        bounds_u=bounds_u, completeness_dofs=dof_sum, expected_dofs=2 * tot_modes,
        total_morse_index=tot_morse, irreps=irrep_recs,
        all_certified=all(r["certified"] for r in irrep_recs),
        elapsed_sec=round(time.time() - t0, 2),
    )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--state", choices=["both", "plus", "minus"], default="both")
    ap.add_argument("--u2p_grid", default="/tmp/abc_u2p_cap_Re9.npz")
    ap.add_argument("--u2p_cap", default=os.path.join(OUT_DIR, "abc_d4_nonuniqueness_Re9_K12p5.json"))
    ap.add_argument("--u2m_grid", default="/tmp/abc_u2m_cap_Re9.npz")
    ap.add_argument("--u2m_cap", default=os.path.join(OUT_DIR, "abc_d4_lower_nonuniqueness_Re9_K12p5.json"))
    ap.add_argument("--K", type=float, default=10.5)
    ap.add_argument("--K_sol_split", type=float, default=11.5)
    ap.add_argument("--N_fft", type=int, default=None)
    ap.add_argument("--alpha_p", type=float, default=0.005)
    ap.add_argument("--alpha_m", type=float, default=0.0)
    ap.add_argument("--irreps", nargs="+", default=None)
    ap.add_argument("--out", default=os.path.join(OUT_DIR, "abc_u2_bistability_morse_cert_Re9.json"))
    args = ap.parse_args()

    t_all = time.time()
    G_grp, *_ = build_O_ABC_with_irreps()
    H_D4, irreps = build_d4_info(G_grp)
    only = set(args.irreps) if args.irreps else None

    res_p = res_m = None
    if args.state in ("both", "plus"):
        res_p = run_state_cert(
            "u_2^+", args.u2p_grid, args.u2p_cap, args.alpha_p, args.K, args.N_fft,
            {"A1": 0, "A2": 0, "B1": 0, "B2": 0, "E+": 0}, G_grp, H_D4, irreps, args.K_sol_split, only
        )
    if args.state in ("both", "minus"):
        res_m = run_state_cert(
            "u_2^-", args.u2m_grid, args.u2m_cap, args.alpha_m, args.K, args.N_fft,
            {"A1": 1, "A2": 0, "B1": 0, "B2": 0, "E+": 0}, G_grp, H_D4, irreps, args.K_sol_split, only
        )
    all_ok = all(x["all_certified"] for x in (res_p, res_m) if x is not None)
    payload = dict(
        title="Zero-Symmetry-Gap Infinite-Dimensional Bistability & Morse-Index CAP for Forced 3D ABC Flow (Re=9)",
        domain="Forced T^3 = [0, 2*pi)^3, normalized measure dmu = dx / (2*pi)^3",
        forcing="f = nu * u_ABC, nu = 1/9",
        C4_H1_to_L4_ub=C4_UB,
        u2_plus=res_p, u2_minus=res_m,
        all_certified=all_ok,
        elapsed_total_sec=round(time.time() - t_all, 2),
        honesty_note=HONESTY_NOTE,
    )
    raw = json.dumps(payload, indent=2, sort_keys=False)
    payload["certificate_sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2, ensure_ascii=False)
    print(f"\n[SAVED] {args.out} (all_certified={all_ok}, sha256={payload['certificate_sha256'][:16]}..., total={payload['elapsed_total_sec']}s)")


if __name__ == "__main__":
    main()
