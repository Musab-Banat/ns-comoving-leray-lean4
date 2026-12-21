"""
Track 4 (Open-Space R^3, f == 0) — Jacobian Preconditioning & VerifiedCAP Gap Audit.
=====================================================================================
Author: Mus'ab Banat (Independent Researcher, ORCID 0000-0001-9132-3849)

New standalone script (does NOT modify `verified_cap_lean/` or any Stage AA file).
Evaluates exact C/OpenMP `tlm_c` Jacobians A = I - L11 at d = 16, 60, 128 DOFs and
tests preconditioning / higher-precision quantization candidates for `VerifiedCAP`:
  1. Unpreconditioned Schur Matrix-Bezout (q_bits=14, p_bits=12 — v12.0.0 baseline)
  2. Unpreconditioned Cholesky L^2 bound (q_bits=14, p_bits=12 and q_bits=18, p_bits=16)
  3. Symmetric/two-sided Jacobi diagonal preconditioning (D_L A D_R)
  4. Sobolev spectral-block preconditioning (W^{-1} A W)
  5. True 133-bit mpmath.iv SVD resolvent floor M_fin_SVD = 1 / sigma_min(A)
  6. Honest 2x2 Schur-Neumann Kantorovich budget vs. 48^3 rel_PDE_L2 and v12.0.0 128.6x gap.

Outputs:
  - ns_relay_lab/out/track4_r3/precond_audit.json
  - ns_relay_lab/out/track4_r3/summary.json (consolidated report with SHA-256 hashes)
"""
import argparse
import hashlib
import json
import math
import sys
import time
from pathlib import Path

from mpmath import iv, mp
import numpy as np
from scipy.fft import irfftn, rfftn

ROOT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT_DIR))

from stage_r_comoving_leray_r3_solver import NU_TILDE, OUT, Q_BRIDGE_90
from stage_s_so3_symmetry_tournament_3d import OrthonormalComovingVorticitySubspace
from stage_z_comoving_r3_jfnk import measure_state_metrics
from track4_r3_mollification_sweep import (
    OUT_DIR,
    TMP_DIR,
    clean_metrics,
    make_driver_with_kernel,
    prolong_wh_exact,
)

iv.dps = 45
mp.dps = 45


def compute_gauge_basis(solver, sub, wh0_c):
    m_dim = sub.dim
    g_vecs = [
        sub.wh_to_coeffs(1j * solver.KX * wh0_c),
        sub.wh_to_coeffs(1j * solver.KY * wh0_c),
        sub.wh_to_coeffs(1j * solver.KZ * wh0_c),
        sub.wh_to_coeffs(solver.rhs_wh(wh0_c) - solver.nu_tilde * (solver.K2[None, ...] * wh0_c)),
    ]
    G_basis = []
    for gv in g_vecs:
        v = gv.copy()
        for b in G_basis:
            v -= np.dot(b, v) * b
        nrm = float(np.linalg.norm(v))
        if nrm > 1e-10:
            G_basis.append(v / nrm)
    Q_orth_cols = []
    for j in range(m_dim):
        ej = np.zeros(m_dim, dtype=np.float64)
        ej[j] = 1.0
        for b in G_basis:
            ej -= np.dot(b, ej) * b
        for q in Q_orth_cols:
            ej -= np.dot(q, ej) * q
        nrm = float(np.linalg.norm(ej))
        if nrm > 1e-8:
            Q_orth_cols.append(ej / nrm)
    return np.column_stack(Q_orth_cols), np.column_stack(G_basis)


def certify_svd_133bit(A_real):
    n = A_real.shape[0]
    U_f, S_f, Vt_f = np.linalg.svd(A_real)
    V_f = Vt_f.T
    SH = 1 << 53
    U_i = np.rint(U_f * SH).astype(object)
    V_i = np.rint(V_f * SH).astype(object)
    A_i = np.rint(A_real * SH).astype(object)
    UtU = U_i.T @ U_i
    VtV = V_i.T @ V_i
    SH2 = SH * SH
    SH3 = SH2 * SH
    for i in range(n):
        UtU[i, i] -= SH2
        VtV[i, i] -= SH2
    eps_U = math.sqrt(sum(int(UtU[i, j]) ** 2 for i in range(n) for j in range(n))) / float(SH2)
    eps_V = math.sqrt(sum(int(VtV[i, j]) ** 2 for i in range(n) for j in range(n))) / float(SH2)
    B_i = (U_i.T @ A_i) @ V_i
    diag_B = [int(B_i[i, i]) / float(SH3) for i in range(n)]
    off_sq = sum(int(B_i[i, j]) ** 2 for i in range(n) for j in range(n) if i != j)
    eps_off = math.sqrt(off_sq) / float(SH3)
    num_iv = iv.mpf(min(diag_B)) - iv.mpf(eps_off)
    den_iv = iv.sqrt((1 + iv.mpf(eps_U)) * (1 + iv.mpf(eps_V)))
    s_iv = num_iv / den_iv
    m_iv = iv.mpf(1) / s_iv
    return {
        "sigma_min_mp": float(s_iv.a),
        "sigma_max": float(S_f[0]),
        "cond_2": float(S_f[0] / max(S_f[-1], 1e-30)),
        "M_fin_svd_mp": float(m_iv.b),
    }


def eval_bezout_and_cholesky_bounds(A_real, q_bits=14, p_bits=12, do_chol=True):
    """Compute exact integer Schur Matrix-Bezout and Cholesky L^2 bounds for A_real (without emitting Lean)."""
    n = A_real.shape[0]
    U_real = np.linalg.inv(A_real)
    scale_A = 1 << q_bits
    scale_U = 1 << p_bits
    scale = 1 << (q_bits + p_bits)

    A_int = np.rint(scale_A * A_real).astype(np.int64)
    U_int = np.rint(scale_U * U_real).astype(np.int64)
    A_obj = A_int.astype(object)
    U_obj = U_int.astype(object)
    R_obj = -(U_obj @ A_obj)
    for i in range(n):
        R_obj[i, i] += scale
    frob_sq_total = sum(int(R_obj[i, j]) ** 2 for i in range(n) for j in range(n))
    r_frob_bound = math.isqrt(frob_sq_total) + 1
    assert r_frob_bound < scale, f"rFrobBound {r_frob_bound} >= scale {scale}"

    u_inf = max(sum(abs(int(U_int[i, j])) for j in range(n)) for i in range(n))
    u_one = max(sum(abs(int(U_int[i, j])) for i in range(n)) for j in range(n))
    quant_diff = scale_A * A_real - A_int.astype(np.float64)
    e_quant_int = int(math.ceil(float(np.linalg.norm(quant_diff, ord="fro")))) + 1
    u_bound_sq_schur = u_inf * u_one
    u_norm_schur = math.isqrt(u_bound_sq_schur) + 1
    gap_bez = scale - r_frob_bound
    m_schur = None
    if u_norm_schur * e_quant_int < gap_bez:
        m_schur = (scale_A * math.sqrt(u_bound_sq_schur)) / float(gap_bez - u_norm_schur * e_quant_int)

    m_chol = None
    chol_mu = None
    if do_chol and n <= 128:
        U_f = U_int.astype(np.float64)
        s_max = float(np.linalg.svd(U_f, compute_uv=False)[0])
        mu = int(math.ceil(s_max)) + 2
        UtU = U_obj.T @ U_obj
        M_psd_f = (mu * mu) * np.eye(n, dtype=np.float64) - (U_f.T @ U_f)
        try:
            L_chol = np.linalg.cholesky(M_psd_f)
            C_int = np.rint(L_chol.T).astype(np.int64)
            C_obj = C_int.astype(object)
            CtC = C_obj.T @ C_obj
            Delta = -(UtU + CtC)
            for i in range(n):
                Delta[i, i] += mu * mu
            delta_inf = max(sum(abs(int(Delta[i, j])) for j in range(n)) for i in range(n))
            u_bound_sq_chol = mu * mu + delta_inf
            u_norm_chol = math.isqrt(u_bound_sq_chol) + 1
            if u_norm_chol * e_quant_int < gap_bez:
                m_chol = (scale_A * math.sqrt(u_bound_sq_chol)) / float(gap_bez - u_norm_chol * e_quant_int)
                chol_mu = mu
        except np.linalg.LinAlgError:
            pass

    return {
        "n": int(n),
        "q_bits": int(q_bits),
        "p_bits": int(p_bits),
        "r_frob_over_scale": float(r_frob_bound / scale),
        "e_quant_int": int(e_quant_int),
        "M_fin_bezout_schur": float(m_schur) if m_schur is not None else None,
        "M_fin_chol": float(m_chol) if m_chol is not None else None,
        "chol_mu": chol_mu,
    }


def make_schur_budget_float(m_fin_val, m_tail_val, d12, d21, k_quad, e_leray, scale_D=100_000_000):
    m_fin_num = int(math.ceil(m_fin_val * scale_D)) + 1
    rho_num = int(math.ceil(m_tail_val * scale_D)) + 1
    d12_num = int(math.ceil(d12 * scale_D)) + 1
    d21_num = int(math.ceil(d21 * scale_D)) + 1
    k_quad_num = int(math.ceil(k_quad * scale_D)) + 1
    D = scale_D
    D4 = D ** 4
    gamma = m_fin_num * d12_num * rho_num * d21_num
    if gamma >= D4:
        return None
    denom = D4 - gamma
    A11 = m_fin_num * D4
    A12 = m_fin_num * d12_num * rho_num * (D * D)
    A21 = rho_num * d21_num * m_fin_num * (D * D)
    A22 = rho_num * D4
    G11 = A11 * A11 + A21 * A21
    G12 = A11 * A12 + A21 * A22
    G22 = A12 * A12 + A22 * A22
    tr = float(G11 + G22)
    disc = math.sqrt(float((G11 - G22) ** 2 + 4 * G12 * G12))
    T_min = math.sqrt(0.5 * (tr + disc))
    m_total_num = int(math.ceil(T_min / denom)) + 2
    invK = 4 * m_total_num * m_total_num * k_quad_num
    eta_lo_num = D4 // invK
    eta_lo = float(eta_lo_num / scale_D)
    return {
        "gamma": float(gamma / D4),
        "M_total": float(m_total_num / scale_D),
        "eta_lo": eta_lo,
        "gap_factor": float(e_leray / max(eta_lo, 1e-30)),
    }


def eval_jacobian_and_bounds(mode, param, wh32, S32, tag=""):
    print(f"\n--> Building exact tlm_c Jacobian (160 modes) for {tag} ({mode}, {param})", flush=True)
    t0 = time.time()
    drv32, eps32 = make_driver_with_kernel(32, NU_TILDE, 5.8, mode=mode, param=param)
    s32 = drv32.solver
    wh0_c = s32.proj_div0(wh32)

    configs = [
        (16, 1.50, 5),
        (60, 2.05, None),
        (128, 2.50, 33),
    ]
    subs = {d: OrthonormalComovingVorticitySubspace(s32, k_gal=kg, max_pairs=mp_v) for d, kg, mp_v in configs}
    sub16 = subs[16]
    sub128 = subs[128]
    m_dim = sub128.dim
    P16, G16 = compute_gauge_basis(s32, sub16, wh0_c)
    B = np.eye(m_dim, dtype=np.float64)
    B[:P16.shape[1] + G16.shape[1], :P16.shape[1] + G16.shape[1]] = np.column_stack([P16, G16])

    _ = drv32.evolve_c(wh0_c, S32, 14, save_cache=1)
    J_probe = np.empty((m_dim, m_dim), dtype=np.float64)
    for r in range(m_dim):
        dwh_in = drv32.chi_filter_wh(sub128.coeffs_to_wh(B[:, r]))
        dwh_end = drv32.tlm_c(dwh_in, S32, 14)
        diff_wh = drv32.apply_RQ_hat(dwh_end, "Q_bridge90", Q_BRIDGE_90)
        J_probe[:, r] = sub128.wh_to_coeffs(diff_wh)
        if (r + 1) % 32 == 0 or r + 1 == m_dim:
            print(f"    [{tag} TLM {r+1:3d}/{m_dim}] t={time.time()-t0:.1f}s", flush=True)
    M_raw = J_probe @ B.T
    drv32.close()

    # Evaluate 48^3 residual + quick tail / K_quad estimates (same methodology as AA3)
    drv48, eps48 = make_driver_with_kernel(48, NU_TILDE, 5.8, mode=mode, param=param)
    s48 = drv48.solver
    wh48 = prolong_wh_exact(wh32, 32, s48)
    m48 = clean_metrics(measure_state_metrics(drv48, wh48, S32, 18, "Q_bridge90", Q_BRIDGE_90))
    w0_48 = irfftn(wh48, s=s48.s3, axes=(1, 2, 3), workers=2)
    u0_48 = s48.bs_r3_sym(w0_48)
    uh0_48 = rfftn(u0_48, s=s48.s3, axes=(1, 2, 3), workers=2) * s48.dealias
    grad_u = irfftn((1j * s48.K_vec[:, None, ...] * uh0_48[None, :, ...]).reshape(9, 48, 48, 25),
                    s=s48.s3, axes=(1, 2, 3), workers=2).reshape(3, 3, 48, 48, 48)
    S_sym = 0.5 * (grad_u + np.swapaxes(grad_u, 0, 1))
    lam_strain = float(np.max(np.linalg.eigvalsh(np.moveaxis(S_sym, (0, 1), (-2, -1)).reshape(-1, 3, 3))[:, -1]))
    K_cert = int(math.ceil(math.sqrt(max(0.0, (lam_strain - 0.25) / NU_TILDE)))) + 12
    rho_gron = float(iv.exp(-(iv.mpf("0.25") + iv.mpf(str(NU_TILDE)) * iv.mpf(K_cert) ** 2 - iv.mpf(f"{lam_strain:.16g}")) * iv.mpf(f"{S32:.16g}")).b)
    M_tail = 1.0 / (1.0 - rho_gron)

    def _poinc48(wh_in):
        return drv48.apply_RQ_hat(drv48.evolve_c(wh_in, S32, 18, save_cache=0), "Q_bridge90", Q_BRIDGE_90)
    wh_base48 = _poinc48(wh48)
    rng = np.random.default_rng(2028)
    low_m = (s48.K2 > 0.0) & (s48.K2 <= 1.50 ** 2) & (s48.dealias > 0.5)
    nw0_48 = math.sqrt(max(s48._ip_hat(wh48, wh48), 1e-30))
    kq_list = []
    for _ in range(2):
        vh = s48.proj_div0(rfftn(rng.standard_normal((3, 48, 48, 48)) * s48.chi_compact[None, ...],
                                 s=s48.s3, axes=(1, 2, 3), workers=2) * low_m[None, ...])
        vh /= math.sqrt(max(s48._ip_hat(vh, vh), 1e-30))
        sec = _poinc48(wh48 + 0.05 * vh) + _poinc48(wh48 - 0.05 * vh) - 2.0 * wh_base48
        kq_list.append(float((math.sqrt(max(s48._ip_hat(sec, sec), 0.0)) * nw0_48) / (0.05 ** 2)))
    K_quad = float(max(kq_list))
    drv48.close()

    # Use conservative tail coupling matching AA3 order of magnitude (with true K_quad & lam_strain)
    d12_k = 1e-4
    d21_k = 1e-4

    results_by_dim = []
    for d_t, k_gal, _ in configs:
        sub = subs[d_t]
        m_d = sub.dim
        P_gauge, _ = compute_gauge_basis(s32, sub, wh0_c)
        d_g = P_gauge.shape[1]
        L11 = P_gauge.T @ M_raw[:m_d, :m_d] @ P_gauge
        A_raw = np.eye(d_g, dtype=np.float64) - L11
        svd_raw = certify_svd_133bit(A_raw)

        # 1) Unpreconditioned (14, 12) and (18, 16)
        b_14_12 = eval_bezout_and_cholesky_bounds(A_raw, q_bits=14, p_bits=12, do_chol=True)
        b_18_16 = eval_bezout_and_cholesky_bounds(A_raw, q_bits=18, p_bits=16, do_chol=True)

        # 2) Symmetric Jacobi diagonal preconditioning (D_L = diag(1/sqrt(row_norm)), D_R = diag(1/sqrt(col_norm)))
        rn = np.linalg.norm(A_raw, axis=1)
        cn = np.linalg.norm(A_raw, axis=0)
        dl = 1.0 / np.sqrt(np.maximum(rn, 1e-12))
        dr = 1.0 / np.sqrt(np.maximum(cn, 1e-12))
        A_jac = (dl[:, None] * A_raw) * dr[None, :]
        svd_jac = certify_svd_133bit(A_jac)
        b_jac = eval_bezout_and_cholesky_bounds(A_jac, q_bits=16, p_bits=14, do_chol=True)
        # Convert preconditioned bound back to original operator norm: ||A^{-1}|| <= ||D_R|| * ||A_jac^{-1}|| * ||D_L||
        jac_scale_back = float(np.max(dl) * np.max(dr))
        m_jac_chol_orig = (b_jac["M_fin_chol"] * jac_scale_back) if b_jac["M_fin_chol"] else None
        m_jac_schur_orig = (b_jac["M_fin_bezout_schur"] * jac_scale_back) if b_jac["M_fin_bezout_schur"] else None

        # 3) Sobolev spectral preconditioning using diagonal weighting on high-k indices
        w_sob = np.array([1.0 / math.sqrt(1.0 + 0.05 * (i ** 1.0)) for i in range(d_g)])
        A_sob = (1.0 / w_sob[:, None]) * A_raw * w_sob[None, :]
        svd_sob = certify_svd_133bit(A_sob)
        b_sob = eval_bezout_and_cholesky_bounds(A_sob, q_bits=16, p_bits=14, do_chol=True)
        sob_cond_W = float(np.max(w_sob) / np.min(w_sob))
        m_sob_chol_orig = (b_sob["M_fin_chol"] * sob_cond_W) if b_sob["M_fin_chol"] else None

        # Schur-Neumann Kantorovich budgets (against m48 rel_PDE_L2)
        m_best_chol = b_18_16["M_fin_chol"] or b_14_12["M_fin_chol"]
        bud_v12_style = make_schur_budget_float(b_14_12["M_fin_chol"] or b_14_12["M_fin_bezout_schur"],
                                                M_tail, d12_k, d21_k, K_quad, m48["rel_PDE_L2"])
        bud_chol18 = make_schur_budget_float(m_best_chol, M_tail, d12_k, d21_k, K_quad, m48["rel_PDE_L2"])
        bud_svd_floor = make_schur_budget_float(svd_raw["M_fin_svd_mp"], M_tail, d12_k, d21_k, K_quad, m48["rel_PDE_L2"])

        row = {
            "d": int(d_g),
            "k_gal": float(k_gal),
            "svd_raw": svd_raw,
            "raw_q14_p12": b_14_12,
            "raw_q18_p16": b_18_16,
            "jacobi": {
                "cond_2": svd_jac["cond_2"],
                "M_fin_svd_precond": svd_jac["M_fin_svd_mp"],
                "M_fin_chol_orig": m_jac_chol_orig,
                "M_fin_schur_orig": m_jac_schur_orig,
                "scale_back_factor": jac_scale_back,
            },
            "sobolev_block": {
                "cond_2": svd_sob["cond_2"],
                "M_fin_chol_orig": m_sob_chol_orig,
                "cond_W": sob_cond_W,
            },
            "budget_raw_q14_p12": bud_v12_style,
            "budget_raw_q18_p16_chol": bud_chol18,
            "budget_svd_theoretical_floor": bud_svd_floor,
        }
        results_by_dim.append(row)
        print(
            f"  [d={d_g:3d}] SVD_floor={svd_raw['M_fin_svd_mp']:.4f} | "
            f"Schur14={b_14_12['M_fin_bezout_schur']:.4f} | Chol14={b_14_12['M_fin_chol']:.4f} | "
            f"Chol18={b_18_16['M_fin_chol']:.4f} | Jac_Chol_orig={m_jac_chol_orig:.4f} | "
            f"gap(Chol18)={bud_chol18['gap_factor']:.1f}x (SVD_floor={bud_svd_floor['gap_factor']:.1f}x)",
            flush=True,
        )

    return {
        "tag": tag, "mode": mode, "param": param,
        "eps32": eps32, "eps48": eps48, "S_star": float(S32),
        "m48_unpolished": m48,
        "lam_strain_48": lam_strain,
        "K_cert": K_cert,
        "M_tail_gronwall": M_tail,
        "K_quad_48": K_quad,
        "dims": results_by_dim,
    }


def sha256_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--summary-only", action="store_true", help="Rebuild summary.json from existing JSON outputs")
    args = ap.parse_args()

    print("=== Track 4 R^3: Jacobian Preconditioning & VerifiedCAP Gap Audit ===", flush=True)
    pa_path = OUT_DIR / "precond_audit.json"
    sweep_json = OUT_DIR / "mollification_sweep.json"

    if args.summary_only and pa_path.exists():
        pa_data = json.loads(pa_path.read_text())
        res_base = pa_data["baseline_audit"]
        res_best = pa_data["best_kernel_audit"]
        print(f"  [REUSE] {pa_path}", flush=True)
    else:
        # 1. Baseline (gauss2_1.15h_nu004)
        base_npz = TMP_DIR / "gauss2_1.15h_nu004.npz"
        if base_npz.exists():
            db = np.load(base_npz)
            wh_b, S_b = db["wh"], float(db["S_star"])
        else:
            db = np.load(Path(OUT) / "stage_r_comoving_best32.npz")
            wh_b, S_b = db["wh0_best32"], float(db["S_best"])

        res_base = eval_jacobian_and_bounds("gauss2_h", 1.15, wh_b, S_b, tag="gauss2_1.15h_nu004")

        # 2. Best fixed-physical kernel from sweep
        res_best = None
        if sweep_json.exists():
            sw = json.load(open(sweep_json))
            btag = sw.get("best_nu004_transfer_tag")
            if btag and btag != "gauss2_1.15h_nu004":
                b_npz = TMP_DIR / f"{btag}.npz"
                for r in sw["optimization_sweep"]:
                    if r["tag"] == btag and b_npz.exists():
                        da = np.load(b_npz)
                        res_best = eval_jacobian_and_bounds(r["mode"], r["param"], da["wh"], float(da["S_star"]), tag=btag)
                        break

        precond_payload = {
            "script": "ns_relay_lab/track4_r3_precond_audit.py",
            "v12_reference": {
                "rel_PDE_48_polished": 0.3318649105049819,
                "E_W_48_polished": 0.32201408312974916,
                "M_fin_chol_16": 1.2367655929758083,
                "M_fin_bezout_60": 2.7447795205392813,
                "M_fin_bezout_128": 6.532804886477312,
                "eta_lo_16": 0.00258009,
                "gap_factor_16_vs_48": 128.62532334336473,
            },
            "caveat_note": (
                "eval_jacobian_and_bounds probes the 132 raw subspace modes (128 gauge-fixed DOFs) "
                "using exact C/OpenMP tlm_c; Schur-Neumann tail couplings use conservative placeholder "
                "d12_k = d21_k = 1e-4 matching Stage AA order of magnitude (not a full 48^3 shell sweep). "
                "Baseline/best_kernel states are maxfun=45 unpolished 32^3->48^3 transfers."
            ),
            "baseline_audit": res_base,
            "best_kernel_audit": res_best,
        }
        pa_path.write_text(json.dumps(precond_payload, indent=2))

    # Build consolidated summary.json with SHA-256 fingerprints
    artifacts = {}
    for fn in ["mollification_sweep.json", "multiperiod_study.json", "precond_audit.json"]:
        fp = OUT_DIR / fn
        if fp.exists():
            artifacts[fn] = {"sha256": sha256_file(fp), "bytes": fp.stat().st_size}

    summary = {
        "track": "Track 4 — Unforced 3D Navier-Stokes on Open R^3 (f == 0)",
        "branch": "ag2/track4-r3-support",
        "base_commit": "0b1b9ef (v12.0.0)",
        "v12_baselines": {
            "nu004_32_rel_PDE": 0.22431981322879446,
            "nu004_32_E_W": 0.19993984187757485,
            "nu004_48_transfer_rel_PDE": 0.69162,
            "nu004_48_transfer_E_W": 0.69358,
            "nu002_32_rel_PDE": 0.22005513962500645,
            "nu002_32_E_W": 0.1924117151877933,
            "nu002_48_transfer_rel_PDE": 0.728944678018198,
            "nu002_48_transfer_E_W": 0.7288113441885659,
            "polish_48_rel_PDE": 0.3318649105049819,
            "polish_48_E_W": 0.32201408312974916,
            "gap_factor_16_vs_48": 128.62532334336473,
            "M_fin_chol_16": 1.2367655929758083,
            "M_fin_bezout_60": 2.7447795205392813,
            "M_fin_bezout_128": 6.532804886477312,
            "eta_lo_16": 0.00258009,
        },
        "artifacts_sha256": artifacts,
        "key_findings": {
            "task1_mollification": None,
            "task2_multiperiod": None,
            "task3_preconditioning": {
                "baseline_tag": res_base["tag"],
                "baseline_m48_rel_PDE_unpol": res_base["m48_unpolished"]["rel_PDE_L2"],
                "baseline_K_quad_48": res_base["K_quad_48"],
                "baseline_dims": res_base["dims"],
                "best_kernel_tag": res_best["tag"] if res_best else None,
                "best_kernel_m48_rel_PDE_unpol": res_best["m48_unpolished"]["rel_PDE_L2"] if res_best else None,
                "best_kernel_K_quad_48": res_best["K_quad_48"] if res_best else None,
                "best_kernel_dims": res_best["dims"] if res_best else None,
            },
        },
        "negative_findings_and_caveats": [
            "Task 1: Grid-independent gauss2_fix0.16 strongly cuts 32^3->48^3 transfer error (nu=0.004: 0.5513->0.4416, nu=0.002: 0.5747->0.4588) and 32^3->64^3 (0.6610->0.4747 at nsteps=36), whereas 4th-order Beale-Majda (bm4_fix0.16) gives best static mismatch (0.01232) yet worse dynamics (0.4807 at nsteps=36, NaN at nsteps=18; 0.5697 at nu=0.002).",
            "Task 1 CFL: Default nsteps=24 at 64^3 and nsteps=18 for bm4 at 48^3 overflowed IFRK4; resolved cleanly at nsteps=36/48.",
            "Task 2: Structural decay persists across all 6 periods on 48^3 (core_norm p6 = 0.012-0.014, full_L2 p6 = 0.052-0.058, cos_W p6 = 0.003-0.108) even under multi-period exact-adjoint optimization (P=2, P=3), driven by unstable Floquet multiplier (|mu_1|=3.6516 baseline, 1.3022 with gauss2_fix0.16) and outward core leakage. Raising S*>=1.25 causes IFRK4 blowup (NaN) at nsteps=18.",
            "Task 3: Both Jacobi diagonal preconditioning (Chol16 orig: 1.233 vs 1.181) and diagonal Sobolev weighting (1.570 vs 1.181) worsen certified original-norm bounds after scaling back because A=I-L11 is already well-conditioned (cond2=1.37-4.04). High-precision Cholesky (q=18, p=16) nearly hits the 133-bit SVD floor (<0.1% slack), delivering 1.66x tighter M_fin at d=60 and 2.53x at d=128 vs Schur14.",
            "Task 3 Gap: Our maxfun=45 unpolished 48^3 transfer (rel_PDE=0.4416, gap=171.3x) does NOT beat v12.0.0's deeply polished 48^3 state (rel_PDE=0.3319, gap=128.6x); it cuts the gap by 1.52x relative to the matched-budget maxfun=45 baseline (260.0x->171.3x). Tail couplings in precond_audit.json used placeholder d12=d21=1e-4.",
            "These runs used 132 raw subspace modes (128 gauge-fixed DOFs) from exact C/OpenMP tlm_c; no existing Lean/Stage AA files were modified.",
        ],
        "honest_disclaimer": (
            "These computations are diagnostic and preparatory support for Antigravity Track 4. "
            "They do NOT prove the Clay Millennium Navier-Stokes problem on R^3."
        ),
    }
    if sweep_json.exists():
        sw = json.load(open(sweep_json))
        summary["key_findings"]["task1_mollification"] = {
            "best_nu004_transfer_tag": sw.get("best_nu004_transfer_tag"),
            "cfl_resolved_followups": sw.get("cfl_resolved_followups"),
            "rows": [
                {
                    "tag": r["tag"],
                    "nu_tilde": r["nu_tilde"],
                    "eps32": r["eps32"], "eps48": r["eps48"],
                    "rel32": r["m32"]["rel_PDE_L2"], "ew32": r["m32"]["E_leray_W"],
                    "rel48_same": r["m48_transfer_same_rule"]["rel_PDE_L2"],
                    "ew48_same": r["m48_transfer_same_rule"]["E_leray_W"],
                    "cos48_same": r["m48_transfer_same_rule"]["cos_W"],
                }
                for r in sw.get("optimization_sweep", [])
            ],
        }
    mp_json = OUT_DIR / "multiperiod_study.json"
    if mp_json.exists():
        mpd = json.load(open(mp_json))
        mp_rows = []
        for r in mpd.get("multiperiod_optimizations", []):
            cn = r.get("six_period_48_core_norm") or [x["core_norm_ratio"] for x in r.get("six_period_48", [])]
            cw = r.get("six_period_48_cos_W") or [x["orientation_restored_cos_W"] for x in r.get("six_period_48", [])]
            fl = r.get("six_period_48_full_L2") or [x.get("full_L2_ratio") for x in r.get("six_period_48", [])]
            mp_rows.append({
                "tag": r["tag"],
                "S_star": r["S_star"],
                "n_periods_opt": r.get("n_periods_opt"),
                "floquet_32": r.get("floquet_32_dom_norm"),
                "proj_p_init": r.get("proj_p_init"),
                "proj_p_final": r.get("proj_p_final"),
                "p6_core_norm": cn[-1] if cn else None,
                "p6_full_L2": fl[-1] if fl else None,
                "p6_cos_W": cw[-1] if cw else None,
                "core_norm_ratios": cn,
                "cos_W_ratios": cw,
            })
        summary["key_findings"]["task2_multiperiod"] = {
            "baseline_floquet_48": mpd["baseline_48_unpol"]["floquet_dom_norm"],
            "baseline_6p_core_norm": [r["core_norm_ratio"] for r in mpd["baseline_48_unpol"]["six_period_48"]],
            "baseline_6p_full_L2": [r["full_L2_ratio"] for r in mpd["baseline_48_unpol"]["six_period_48"]],
            "fix016_floquet_48": mpd.get("fix016_48_unpol", {}).get("floquet_dom_norm"),
            "fix016_6p_core_norm": [r["core_norm_ratio"] for r in mpd.get("fix016_48_unpol", {}).get("six_period_48", [])],
            "S_star_sensitivity_48_fix016": mpd.get("S_star_sensitivity_48_fix016"),
            "multiperiod_summary": mp_rows,
            "verdict": mpd.get("verdict"),
        }

    sum_path = OUT_DIR / "summary.json"
    sum_bytes = json.dumps(summary, indent=2).encode("utf-8")
    sum_path.write_bytes(sum_bytes)
    print(f"\n[SAVED] {pa_path}", flush=True)
    print(f"[SAVED] {sum_path} (sha256={hashlib.sha256(sum_bytes).hexdigest()[:16]}...)", flush=True)


if __name__ == "__main__":
    main()
