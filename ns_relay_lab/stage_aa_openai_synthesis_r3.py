"""
Stage AA Laboratory (v11.0.0 — Unified Open-Space R^3 Synthesis):
Combining `Musab-Banat/ns-comoving-leray-lean4` (v10.0.0 C/OpenMP exact-adjoint JFNK
+ v5.0.0 pure Lean 4.36.0 `VerifiedCAP` Kronecker Matrix-Bezout) with insights from
`openai/NavierStokesAndEuler` (`SimilarityCoordinates.lean`, `R3EnergyNorms.lean`,
arXiv:2612.09131v1) and an honest audit of `tristanbuckmaster/navier-stokes`.

Phases:
  --phase aa1a  : Deep Sobolev-preconditioned L-BFGS-B + right-preconditioned GN-LSMR
                  on unforced Q_bridge90 (N=32, k_max=10.6, nu_tilde=0.004, f == 0).
  --phase aa1b  : Viscosity continuation test (nu_tilde: 0.004 -> 0.002, N=32, f == 0).
  --phase aa1c  : Direct 48^3/96^3 polish + 6-period cascade + independent 64^3/128^3
                  verification + apples-to-apples 48^3 test of nu_tilde=0.002 candidate.
  --phase aa2   : OpenAI / Lei-Ren anisotropic concentrating swirl core + strictly zero-mean
                  non-axisymmetric annular oscillations (m=2,4, zero germ at r=0) on exact R^3:
                  forwardScalar(a=2h,z,q) verification, kinetic energy exponent 1/2 - 3h,
                  viscous anisotropy tau^{2h}, vorticity-residual cancellation, forced power
                  injection ratio |<f,u>|/(nu||grad u||^2), and free f == 0 evolution test.
  --phase aa3   : Exact TLM 160-mode multiscale Galerkin Jacobian (16,32,60,128,156 DOFs),
                  48^3 Schur-Neumann tail/Kantorovich budget, Kronecker Bezout + Cholesky
                  quantization, and emission of `NSStageAACertificates.lean` (Theorems 26-30).
  --phase plot  : 4-panel publication figure `out/AA_openai_anisotropic_jfnk_and_cap.png`.
  --phase all   : Run all phases sequentially.
"""
import argparse
import hashlib
import json
import math
import os
import time
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from mpmath import iv, mp
import numpy as np
from scipy.fft import irfftn, rfftn
from scipy.optimize import least_squares, minimize
from scipy.sparse.linalg import LinearOperator, lsmr

from stage_r_comoving_leray_r3_solver import (
    NU_TILDE,
    OUT,
    Q_BRIDGE_90,
    Q_IDENTITY,
)
from stage_s_so3_symmetry_tournament_3d import OrthonormalComovingVorticitySubspace
from stage_z_comoving_r3_jfnk import FastComovingR3Driver, measure_state_metrics

iv.dps = 45
mp.dps = 45

ROOT_DIR = Path(__file__).resolve().parent
REPO_DIR = ROOT_DIR.parent
OUT_DIR = Path(OUT)
CKPT_DIR = OUT_DIR / "stage_aa_checkpoints"
CKPT_DIR.mkdir(parents=True, exist_ok=True)
LEAN_CERT_PATH = REPO_DIR / "verified_cap_lean" / "VerifiedCAP" / "NSStageAACertificates.lean"


def _clean_metrics(m):
    return {k: v for k, v in m.items() if k not in ("wh0", "w0", "Rw", "alpha")}


def prolong_wh_exact(wh_lo, N_lo, s_hi):
    N_hi = s_hi.N
    wh_hi = np.zeros((3, N_hi, N_hi, N_hi // 2 + 1), dtype=np.complex128)
    h_lo = N_lo // 2
    scale = (float(N_hi) / float(N_lo)) ** 3
    wh_hi[:, :h_lo, :h_lo, :h_lo] = wh_lo[:, :h_lo, :h_lo, :h_lo] * scale
    wh_hi[:, :h_lo, -h_lo + 1:, :h_lo] = wh_lo[:, :h_lo, -h_lo + 1:, :h_lo] * scale
    wh_hi[:, -h_lo + 1:, :h_lo, :h_lo] = wh_lo[:, -h_lo + 1:, :h_lo, :h_lo] * scale
    wh_hi[:, -h_lo + 1:, -h_lo + 1:, :h_lo] = wh_lo[:, -h_lo + 1:, -h_lo + 1:, :h_lo] * scale
    return s_hi.proj_div0(wh_hi)


def build_sobolev_weights(drv, c_sob=2.0):
    k2_4 = np.repeat(drv.k2_modes, 4)
    return 1.0 / np.sqrt(1.0 + c_sob * drv.solver.nu_tilde * k2_4)


def optimize_sobolev_jfnk(
    drv,
    wh_init,
    S_init,
    sym_name,
    Q_mat,
    nsteps=14,
    lbfgs_maxfun=120,
    gn_steps=2,
    lsmr_iters=22,
    c_sob=2.0,
    a_core_min=3.2,
    loc_min=0.40,
    s_bounds=(0.65, 1.80),
    damp_init=0.010,
    alpha_init=None,
    ckpt_path=None,
    label="AA1",
):
    """
    Sobolev-preconditioned exact-adjoint L-BFGS-B + right-preconditioned matrix-free GN-LSMR.
    Optimizes alpha = w_pre * z where w_pre = (1 + c_sob * nu * |k|^2)^{-1/2}.
    """
    s = drv.solver
    w_pre = build_sobolev_weights(drv, c_sob=c_sob)
    alpha0 = drv.wh_to_coeffs(wh_init) if alpha_init is None else np.array(alpha_init, dtype=np.float64).copy()
    z0 = np.concatenate([alpha0 / w_pre, [float(S_init)]])
    t0 = time.time()

    lbfgs_history = []
    best = [1e9, np.concatenate([alpha0, [float(S_init)]])]
    eval_cnt = [0]

    def _fg_z(x_z):
        eval_cnt[0] += 1
        alpha = w_pre * x_z[:-1]
        S_star = float(x_z[-1])

        wh_b = drv.coeffs_to_wh(alpha)
        w_b = irfftn(wh_b, s=s.s3, axes=(1, 2, 3), workers=2)
        wh_in = s.proj_div0(rfftn(s.chi_compact[None, ...] * w_b, s=s.s3, axes=(1, 2, 3), workers=2))
        w_in_p = irfftn(wh_in, s=s.s3, axes=(1, 2, 3), workers=2)

        with np.errstate(over="ignore", invalid="ignore"):
            wh_end = drv.evolve_c(wh_in, S_star, nsteps, save_cache=1)
            if not np.all(np.isfinite(wh_end)):
                return 1.0e4, np.zeros_like(x_z)
            w_end_p = irfftn(wh_end, s=s.s3, axes=(1, 2, 3), workers=2)
            Rw_p = s.apply_RQ(w_end_p, sym_name, Q_mat) * s.chi_compact[None, ...]
            wh_ret = s.proj_div0(rfftn(Rw_p, s=s.s3, axes=(1, 2, 3), workers=2))
            F_wh = wh_ret - wh_in
            n2_in = max(float(s._ip_hat(wh_in, wh_in)), 1e-30)
            n2_F = float(s._ip_hat(F_wh, F_wh))
        if not (np.isfinite(n2_F) and np.isfinite(n2_in)):
            return 1.0e4, np.zeros_like(x_z)
        L_pde = 0.5 * n2_F / n2_in

        w2_in = np.sum(w_in_p ** 2, axis=0)
        a0_sq = float(np.mean(s.W_core * w2_in))
        a0 = math.sqrt(max(a0_sq, 1e-30))
        viol_a = max(0.0, a_core_min - a0)
        L_amp = 0.6 * (viol_a ** 2)

        num_loc = float(np.mean(drv.W_raw * w2_in))
        den_loc = max(float(np.mean(w2_in)), 1e-30)
        loc = num_loc / den_loc
        viol_loc = max(0.0, loc_min - loc)
        L_loc = 2.0 * (viol_loc ** 2)

        J_tot = L_pde + L_amp + L_loc

        g_F = F_wh / n2_in
        gh_ret = drv.apply_RQ_vjp_hat(g_F, sym_name, Q_mat)
        gh_end, g_S = drv.adjoint_with_dS_c(gh_ret, S_star, nsteps)
        g_wh_in = gh_end - g_F - (n2_F / (n2_in ** 2)) * wh_in

        if viol_a > 0.0 or viol_loc > 0.0:
            g_w_in_p = np.zeros_like(w_in_p)
            if viol_a > 0.0:
                g_w_in_p += (-1.2 * viol_a / a0) * (s.W_core[None, ...] * w_in_p)
            if viol_loc > 0.0:
                g_w_in_p += (-4.0 * viol_loc) * ((drv.W_raw[None, ...] * den_loc - num_loc) / (den_loc ** 2)) * w_in_p
            g_wh_in = g_wh_in + s.proj_div0(rfftn(g_w_in_p, s=s.s3, axes=(1, 2, 3), workers=2))

        g_alpha = drv.wh_to_coeffs(drv.chi_filter_wh(g_wh_in))
        grad_z = np.concatenate([w_pre * g_alpha, [g_S]])

        rel_pde_proj = math.sqrt(n2_F / n2_in)
        rel_pde_phys = math.sqrt(float(np.mean(np.sum((Rw_p - w_in_p) ** 2, axis=0))) / max(float(np.mean(w2_in)), 1e-30))
        w_rw_2 = np.sum(Rw_p ** 2, axis=0)
        e_w = math.sqrt(float(np.mean(s.W_core * np.sum((Rw_p - w_in_p) ** 2, axis=0)))) / max(a0, 1e-30)
        cos_w = float(np.mean(s.W_core * np.sum(Rw_p * w_in_p, axis=0))) / max(a0 * math.sqrt(float(np.mean(s.W_core * w_rw_2))), 1e-30)
        gnorm = float(np.linalg.norm(grad_z))

        lbfgs_history.append({
            "eval": eval_cnt[0],
            "elapsed_s": time.time() - t0,
            "J": float(J_tot),
            "rel_PDE_proj": rel_pde_proj,
            "rel_PDE_phys": rel_pde_phys,
            "E_leray_W": e_w,
            "cos_W": cos_w,
            "S_star": S_star,
            "A0": a0,
            "loc": loc,
            "grad_norm_sob": gnorm,
        })
        if J_tot < best[0]:
            best[0] = float(J_tot)
            best[1] = np.concatenate([alpha, [S_star]])
        if ckpt_path is not None and (eval_cnt[0] == 1 or eval_cnt[0] % 10 == 0):
            np.savez_compressed(ckpt_path, alpha=best[1][:-1], S_star=float(best[1][-1]))
        if eval_cnt[0] in (1, 5, 10, 20, 40, 60, 80, 100, 120, 150) or eval_cnt[0] % 25 == 0:
            print(
                f"  [{label} L-BFGS {eval_cnt[0]:3d}] t={time.time()-t0:5.1f}s | S*={S_star:.4f} | "
                f"proj={rel_pde_proj:.5f} phys={rel_pde_phys:.5f} | E_W={e_w:.5f} | cos_W={cos_w:.4f} | "
                f"A0={a0:.2f} | loc={loc:.3f} | |g_sob|={gnorm:.2e}",
                flush=True,
            )
        return J_tot, grad_z

    bounds = [(None, None)] * drv.dim + [s_bounds]
    if lbfgs_maxfun > 0:
        minimize(
            _fg_z,
            z0,
            method="L-BFGS-B",
            jac=True,
            bounds=bounds,
            options={"maxiter": lbfgs_maxfun, "maxfun": lbfgs_maxfun, "ftol": 1e-12, "gtol": 1e-8},
        )
    alpha = best[1][:-1].copy()
    S_star = float(best[1][-1])

    gn_history = []
    for step in range(gn_steps):
        wh_in = drv.chi_filter_wh(drv.coeffs_to_wh(alpha))
        wh_end = drv.evolve_c(wh_in, S_star, nsteps, save_cache=1)
        wh_ret = drv.apply_RQ_hat(wh_end, sym_name, Q_mat)
        F_vec = drv.wh_to_coeffs(wh_ret) - alpha
        F_pde = wh_ret - wh_in
        n2_in = max(s._ip_hat(wh_in, wh_in), 1e-30)
        rel_pde_proj = math.sqrt(s._ip_hat(F_pde, F_pde) / n2_in)

        w_in_p = irfftn(wh_in, s=s.s3, axes=(1, 2, 3), workers=2)
        Rw_p = s.apply_RQ(irfftn(wh_end, s=s.s3, axes=(1, 2, 3), workers=2), sym_name, Q_mat) * s.chi_compact[None, ...]
        w2_in = np.sum(w_in_p ** 2, axis=0)
        a0 = math.sqrt(max(float(np.mean(s.W_core * w2_in)), 1e-30))
        rel_pde_phys = math.sqrt(float(np.mean(np.sum((Rw_p - w_in_p) ** 2, axis=0))) / max(float(np.mean(w2_in)), 1e-30))
        e_w = math.sqrt(float(np.mean(s.W_core * np.sum((Rw_p - w_in_p) ** 2, axis=0)))) / a0
        gn_history.append({
            "step": step,
            "elapsed_s": time.time() - t0,
            "rel_PDE_proj": rel_pde_proj,
            "rel_PDE_L2": rel_pde_phys,
            "E_leray_W": e_w,
            "S_star": S_star,
            "A0": a0,
        })
        print(
            f"  [{label} GN-LSMR {step}] t={time.time()-t0:5.1f}s | S*={S_star:.4f} | "
            f"proj={rel_pde_proj:.5f} phys={rel_pde_phys:.5f} | E_W={e_w:.5f} | A0={a0:.2f}",
            flush=True,
        )

        # Central FD column for dF/dS (re-caching forward state afterwards):
        eps_s = 1e-5
        we_p = drv.evolve_c(wh_in, S_star + eps_s, nsteps, save_cache=0)
        we_m = drv.evolve_c(wh_in, S_star - eps_s, nsteps, save_cache=0)
        dF_dS = drv.wh_to_coeffs((drv.apply_RQ_hat(we_p, sym_name, Q_mat) - drv.apply_RQ_hat(we_m, sym_name, Q_mat)) / (2.0 * eps_s))
        _ = drv.evolve_c(wh_in, S_star, nsteps, save_cache=1)

        # Right-preconditioned Jacobian J_pre = J @ diag(w_pre, 1):
        def _mv(y):
            va = w_pre * y[:-1]
            vs = float(y[-1])
            dwh_in = drv.chi_filter_wh(drv.coeffs_to_wh(va))
            dwh_end = drv.tlm_c(dwh_in, S_star, nsteps)
            return drv.wh_to_coeffs(drv.apply_RQ_hat(dwh_end, sym_name, Q_mat)) - va + vs * dF_dS

        def _rmv(wt):
            gh_ret = drv.coeffs_to_wh(wt)
            gh_end = drv.apply_RQ_vjp_hat(gh_ret, sym_name, Q_mat)
            gh_in, _ = drv.adjoint_with_dS_c(gh_end, S_star, nsteps)
            jt_a = drv.wh_to_coeffs(drv.chi_filter_wh(gh_in)) - wt
            jt_s = float(np.dot(dF_dS, wt))
            return np.concatenate([w_pre * jt_a, [jt_s]])

        J_op = LinearOperator((drv.dim, drv.dim + 1), matvec=_mv, rmatvec=_rmv, dtype=np.float64)
        damp_cur = max(0.002, damp_init * (0.65 ** step))
        dy = lsmr(J_op, -F_vec, damp=damp_cur, atol=1e-3, btol=1e-3, maxiter=lsmr_iters)[0]
        da = w_pre * dy[:-1]
        dS = float(np.clip(dy[-1], -0.10, 0.10))

        accepted = False
        for ls in [1.0, 0.5, 0.25, 0.125, 0.04]:
            a_t = alpha + ls * da
            S_t = float(np.clip(S_star + ls * dS, s_bounds[0], s_bounds[1]))
            wh_t = drv.chi_filter_wh(drv.coeffs_to_wh(a_t))
            w_tp = irfftn(wh_t, s=s.s3, axes=(1, 2, 3), workers=2)
            w2_t = np.sum(w_tp ** 2, axis=0)
            a0_t = math.sqrt(max(float(np.mean(s.W_core * w2_t)), 1e-30))
            loc_t = float(np.mean(drv.W_raw * w2_t)) / max(float(np.mean(w2_t)), 1e-30)
            if a0_t < a_core_min or loc_t < loc_min * 0.96:
                continue
            we_t = drv.evolve_c(wh_t, S_t, nsteps, save_cache=0)
            Ft = drv.apply_RQ_hat(we_t, sym_name, Q_mat) - wh_t
            rp_t = math.sqrt(s._ip_hat(Ft, Ft) / max(s._ip_hat(wh_t, wh_t), 1e-30))
            if rp_t < rel_pde_proj - 1e-6:
                alpha = a_t
                S_star = S_t
                accepted = True
                print(f"    [GN accept ls={ls}] proj: {rel_pde_proj:.5f} -> {rp_t:.5f} | S*={S_star:.4f}", flush=True)
                break
        if not accepted:
            print(f"  [{label}] GN converged/stalled cleanly at proj={rel_pde_proj:.5f}", flush=True)
            break

    wh_final = drv.chi_filter_wh(drv.coeffs_to_wh(alpha))
    metrics = measure_state_metrics(drv, wh_final, S_star, nsteps, sym_name, Q_mat)
    # Also record projected residual for exact traceability:
    wh_end_f = drv.evolve_c(wh_final, S_star, nsteps, save_cache=0)
    F_proj_f = drv.apply_RQ_hat(wh_end_f, sym_name, Q_mat) - wh_final
    metrics["rel_PDE_proj"] = float(math.sqrt(s._ip_hat(F_proj_f, F_proj_f) / max(s._ip_hat(wh_final, wh_final), 1e-30)))
    metrics["alpha"] = alpha
    return wh_final, S_star, metrics, lbfgs_history, gn_history


def run_phase_aa1a():
    print("=== Phase AA1a: Deep Sobolev-Preconditioned Exact-Adjoint JFNK on Q_bridge90 (N=32, nu=0.004) ===", flush=True)
    drv = FastComovingR3Driver(N=32, nu_tilde=NU_TILDE, k_max=10.6)
    print(f"[AA1a] Full div-free modes dim = {drv.dim} + 1 (S*) = {drv.dim + 1}", flush=True)
    d = np.load(OUT_DIR / "stage_r_comoving_best32.npz")
    wh_r = drv.solver.proj_div0(d["wh0_best32"])
    S_r = float(d["S_best"])

    m_r = measure_state_metrics(drv, wh_r, S_r, 14, "Q_bridge90", Q_BRIDGE_90)
    print(f"[AA1a Baseline Stage R] S*={S_r:.4f} | rel_PDE={m_r['rel_PDE_L2']:.5f} | E_W={m_r['E_leray_W']:.5f} | cos_W={m_r['cos_W']:.5f}", flush=True)

    live_ckpt = CKPT_DIR / "aa1_q90_nu004_live.npz"
    best_ckpt = CKPT_DIR / "aa1_q90_best32.npz"
    rep_path = CKPT_DIR / "aa1a_report.json"
    prior_lbfgs, prior_gn = [], []
    eval_offset = 0
    alpha_start, S_start = None, S_r
    if best_ckpt.exists() and rep_path.exists():
        bc = np.load(best_ckpt)
        alpha_start, S_start = bc["alpha"], float(bc["S_star"])
        old_rep = json.load(open(rep_path))
        prior_lbfgs = old_rep.get("lbfgs_trace", [])
        prior_gn = old_rep.get("gn_trace", [])
        eval_offset = len(prior_lbfgs)
        print(f"[AA1a] Deepening from {best_ckpt} (S*={S_start:.4f}, prior_evals={eval_offset})", flush=True)
    elif live_ckpt.exists():
        lc = np.load(live_ckpt)
        alpha_start, S_start = lc["alpha"], float(lc["S_star"])
        print(f"[AA1a] Resuming from {live_ckpt} (S*={S_start:.4f})", flush=True)

    wh_aa, S_aa, m_aa, lbfgs_h, gn_h = optimize_sobolev_jfnk(
        drv,
        wh_r,
        S_start,
        "Q_bridge90",
        Q_BRIDGE_90,
        nsteps=14,
        lbfgs_maxfun=220,
        gn_steps=2,
        lsmr_iters=20,
        c_sob=2.5,
        a_core_min=3.2,
        loc_min=0.40,
        s_bounds=(0.65, 1.80),
        damp_init=0.008,
        alpha_init=alpha_start,
        ckpt_path=live_ckpt,
        label="AA1a-deep",
    )
    for row in lbfgs_h:
        row["eval"] += eval_offset
    print(
        f"[AA1a Champion nu=0.004] S*={S_aa:.4f} | rel_PDE={m_aa['rel_PDE_L2']:.5f} | "
        f"proj={m_aa['rel_PDE_proj']:.5f} | E_W={m_aa['E_leray_W']:.5f} | cos_W={m_aa['cos_W']:.5f} | "
        f"A0={m_aa['A0_core_norm']:.2f} | loc={m_aa['core_loc_frac']:.4f} | dE/dtau={m_aa['dE_dtau']:+.4f}",
        flush=True,
    )
    drv.close()

    alpha_aa = m_aa.pop("alpha")
    np.savez_compressed(best_ckpt, wh=wh_aa, S_star=S_aa, alpha=alpha_aa, nu_tilde=NU_TILDE)
    rep = {
        "stage_r_baseline": _clean_metrics(m_r),
        "aa1a_q90_nu004": _clean_metrics(m_aa),
        "dim_full_div0": drv.dim + 1,
        "c_sob": 2.5,
        "lbfgs_trace": prior_lbfgs + lbfgs_h,
        "gn_trace": prior_gn + gn_h,
    }
    with open(rep_path, "w") as f:
        json.dump(rep, f, indent=2)
    return rep


def run_phase_aa1b():
    print("\n=== Phase AA1b: Lower-Viscosity Continuation (nu_tilde: 0.004 -> 0.002, N=32, f == 0) ===", flush=True)
    src = np.load(CKPT_DIR / "aa1_q90_best32.npz")
    nu_low = 0.002
    drv = FastComovingR3Driver(N=32, nu_tilde=nu_low, k_max=10.6)
    wh_init = drv.solver.proj_div0(src["wh"])
    S_init = float(src["S_star"])

    m_init = measure_state_metrics(drv, wh_init, S_init, 14, "Q_bridge90", Q_BRIDGE_90)
    print(f"[AA1b Init at nu=0.002] rel_PDE={m_init['rel_PDE_L2']:.5f} | E_W={m_init['E_leray_W']:.5f} | dE/dtau={m_init['dE_dtau']:+.4f}", flush=True)

    wh_low, S_low, m_low, lbfgs_h, gn_h = optimize_sobolev_jfnk(
        drv,
        wh_init,
        S_init,
        "Q_bridge90",
        Q_BRIDGE_90,
        nsteps=14,
        lbfgs_maxfun=55,
        gn_steps=1,
        lsmr_iters=16,
        c_sob=3.0,
        a_core_min=3.2,
        loc_min=0.40,
        s_bounds=(0.65, 1.80),
        damp_init=0.012,
        alpha_init=src["alpha"],
        label="AA1b-nu002",
    )
    print(
        f"[AA1b Result nu=0.002] S*={S_low:.4f} | rel_PDE={m_low['rel_PDE_L2']:.5f} | "
        f"E_W={m_low['E_leray_W']:.5f} | cos_W={m_low['cos_W']:.5f} | A0={m_low['A0_core_norm']:.2f} | "
        f"loc={m_low['core_loc_frac']:.4f} | dE/dtau={m_low['dE_dtau']:+.4f}",
        flush=True,
    )
    drv.close()

    alpha_low = m_low.pop("alpha")
    np.savez_compressed(CKPT_DIR / "aa1_q90_nu002_32.npz", wh=wh_low, S_star=S_low, alpha=alpha_low, nu_tilde=nu_low)
    rep = {
        "nu_tilde": nu_low,
        "init_from_nu004": _clean_metrics(m_init),
        "aa1b_q90_nu002": _clean_metrics(m_low),
        "lbfgs_trace": lbfgs_h,
        "gn_trace": gn_h,
    }
    with open(CKPT_DIR / "aa1b_report.json", "w") as f:
        json.dump(rep, f, indent=2)
    return rep


def run_phase_aa1c():
    print("\n=== Phase AA1c: Direct 48^3/96^3 Polish + 6-Period Cascade + Independent 64^3/128^3 Verification ===", flush=True)
    src = np.load(CKPT_DIR / "aa1_q90_best32.npz")
    wh32 = src["wh"]
    S32 = float(src["S_star"])

    drv48 = FastComovingR3Driver(N=48, nu_tilde=NU_TILDE, k_max=11.0)
    s48 = drv48.solver
    nsteps48 = 18
    wh48_init = prolong_wh_exact(wh32, 32, s48)

    m48_init = measure_state_metrics(drv48, wh48_init, S32, nsteps48, "Q_bridge90", Q_BRIDGE_90)
    print(f"[AA1c 48^3 Pre-Polish] S*={S32:.4f} | rel_PDE={m48_init['rel_PDE_L2']:.5f} | E_W={m48_init['E_leray_W']:.5f} | cos_W={m48_init['cos_W']:.5f}", flush=True)

    live48 = CKPT_DIR / "aa1c_48_live.npz"
    wh48_opt, S48_opt, m48_opt, lbfgs48, gn48 = optimize_sobolev_jfnk(
        drv48,
        wh48_init,
        S32,
        "Q_bridge90",
        Q_BRIDGE_90,
        nsteps=nsteps48,
        lbfgs_maxfun=36,
        gn_steps=0,
        lsmr_iters=8,
        c_sob=2.5,
        a_core_min=3.2,
        loc_min=0.40,
        s_bounds=(0.65, 1.80),
        damp_init=0.014,
        ckpt_path=live48,
        label="AA1c-48cubed",
    )
    print(
        f"[AA1c 48^3 Direct Polish] S*={S48_opt:.4f} | rel_PDE={m48_opt['rel_PDE_L2']:.5f} | "
        f"E_W={m48_opt['E_leray_W']:.5f} | cos_W={m48_opt['cos_W']:.5f} | dE/dtau={m48_opt['dE_dtau']:+.4f}",
        flush=True,
    )

    # 6-period uninterrupted co-moving cascade on 48^3/96^3:
    n_periods = 6
    cascade = []
    wh_cur = wh48_opt.copy()
    w0_ref = m48_opt["w0"]
    nw0_ref = m48_opt["A0_core_norm"]
    winf0_ref = math.sqrt(float(np.max(np.sum(w0_ref ** 2, axis=0))))
    for p_idx in range(1, n_periods + 1):
        wh_cur = drv48.evolve_c(wh_cur, S48_opt, nsteps48, save_cache=0)
        tau_now = p_idx * S48_opt
        w_p = irfftn(wh_cur, s=s48.s3, axes=(1, 2, 3), workers=2)
        w_al = s48.apply_RQ(w_p, "Q_bridge90", Q_BRIDGE_90) if (p_idx % 2 == 1) else w_p
        w_al_c = w_al * s48.chi_compact[None, ...]
        na_w = math.sqrt(max(float(np.mean(s48.W_core * np.sum(w_al_c ** 2, axis=0))), 1e-30))
        cos_p = float(np.mean(s48.W_core * np.sum(w_al_c * w0_ref, axis=0))) / max(nw0_ref * na_w, 1e-30)
        winf_p = math.sqrt(float(np.max(np.sum(w_p ** 2, axis=0))))
        cascade.append({
            "period": p_idx,
            "tau": tau_now,
            "spatial_zoom": math.exp(0.5 * tau_now),
            "core_norm_ratio": na_w / nw0_ref,
            "orientation_restored_cos_W": cos_p,
            "implied_phys_vort_amp": math.exp(tau_now) * winf_p / max(winf0_ref, 1e-30),
        })
    print(
        f"[AA1c 6-Period 48^3] cos={[round(c['orientation_restored_cos_W'], 4) for c in cascade]} | "
        f"norm={[round(c['core_norm_ratio'], 3) for c in cascade]}",
        flush=True,
    )

    # Apples-to-apples 48^3 check of nu_tilde = 0.002 candidate (if present):
    m48_nu002 = None
    nu002_path = CKPT_DIR / "aa1_q90_nu002_32.npz"
    if nu002_path.exists():
        d_low = np.load(nu002_path)
        drv48.set_nu(0.002)
        wh48_low = prolong_wh_exact(d_low["wh"], 32, s48)
        m48_nu002 = _clean_metrics(measure_state_metrics(drv48, wh48_low, float(d_low["S_star"]), nsteps48, "Q_bridge90", Q_BRIDGE_90))
        print(f"[AA1c 48^3 nu=0.002 Check] rel_PDE={m48_nu002['rel_PDE_L2']:.5f} | E_W={m48_nu002['E_leray_W']:.5f} | cos_W={m48_nu002['cos_W']:.5f}", flush=True)
    drv48.close()

    # Independent 64^3/128^3 Open-Space R^3 (2,097,152-point) verification:
    drv64 = FastComovingR3Driver(N=64, nu_tilde=NU_TILDE, k_max=6.0)
    wh0_64 = prolong_wh_exact(wh48_opt, 48, drv64.solver)
    m64 = measure_state_metrics(drv64, wh0_64, S48_opt, 36, "Q_bridge90", Q_BRIDGE_90)
    drv64.close()
    print(
        f"[AA1c 64^3/128^3-R3] rel_PDE={m64['rel_PDE_L2']:.5f} | E_W={m64['E_leray_W']:.5f} | "
        f"cos_W={m64['cos_W']:.5f} | phys_amp={m64['implied_phys_vort_amp']:.2f}x",
        flush=True,
    )

    np.savez_compressed(CKPT_DIR / "aa1_q90_best48.npz", wh48=wh48_opt, S48=S48_opt, wh0_64=wh0_64)
    rep = {
        "aa1c_48_pre_polish": _clean_metrics(m48_init),
        "aa1c_48_direct_polish": _clean_metrics(m48_opt),
        "aa1c_48_nu002_transfer": m48_nu002,
        "aa1c_64_128_independent": _clean_metrics(m64),
        "six_period_48cubed_cascade": cascade,
        "lbfgs48_trace": lbfgs48,
        "gn48_trace": gn48,
    }
    with open(CKPT_DIR / "aa1c_report.json", "w") as f:
        json.dump(rep, f, indent=2)
    return rep


# ---------------------------------------------------------------------------
# Phase AA2: OpenAI / Lei-Ren Anisotropic Core + Annular Cancellation on R^3
# ---------------------------------------------------------------------------

def lei_ren_forward_scalar(a, z, q):
    """Exact definition from openai/NavierStokesAndEuler/NavierStokes/SimilarityCoordinates.lean."""
    return q - (z * z) * (q ** a)


def solve_lei_ren_q(a, z, tau, tol=1e-14, maxit=60):
    q = max(tau, (z * z) ** (1.0 / (1.0 - a))) + 0.5
    for _ in range(maxit):
        f = lei_ren_forward_scalar(a, z, q) - tau
        df = 1.0 - a * (z * z) * (q ** (a - 1.0))
        if abs(df) < 1e-14:
            q *= 1.5
            continue
        dq = f / df
        q_new = max(1e-15, q - dq)
        if abs(f) < tol and abs(q_new - q) < tol * max(1.0, q):
            return q_new, abs(lei_ren_forward_scalar(a, z, q_new) - tau)
        q = q_new
    return q, abs(lei_ren_forward_scalar(a, z, q) - tau)


def _smooth_annulus_bump(rho, r_L=0.55, r_R=2.05):
    """C^infty compact bump supported strictly on (r_L, r_R) — exact zero germ at r = 0."""
    out = np.zeros_like(rho)
    m = (rho > r_L) & (rho < r_R)
    t1 = rho[m] - r_L
    t2 = r_R - rho[m]
    # Normalized so peak ≈ 1:
    mid = 0.5 * (r_L + r_R)
    peak = math.exp(-1.0 / (mid - r_L) - 1.0 / (r_R - mid))
    out[m] = np.exp(-1.0 / t1 - 1.0 / t2) / peak
    return out


def _eval_anisotropic_core_u(X, Y, Z, tau, h, er0=0.85, ez0=0.95):
    """
    Exact analytic divergence-free anisotropic concentrating swirl core on R^3:
      ell_r = er0 * tau^{1/2},  ell_z = ez0 * tau^{1/2 - h}
      u_theta ~ tau^{-1/2},  u_r ~ tau^{-1/2},  u_z ~ tau^{-1/2 - h}.
    Verified exact div u = 0 via Stokes streamfunction psi(r,z) + toroidal swirl.
    """
    lr = er0 * (tau ** 0.5)
    lz = ez0 * (tau ** (0.5 - h))
    r2 = X * X + Y * Y
    rr2 = r2 / (lr * lr)
    zz = Z / lz
    E = np.exp(-rr2 - zz * zz)

    # Toroidal swirl: u_theta = A_sw * tau^{-1/2} * (r/lr) * E -> (ux, uy) = A_sw * tau^{-1/2} * (-Y/lr, X/lr) * E
    A_sw = 1.8
    sw_pref = A_sw * (tau ** -0.5) / lr
    ux_sw = -sw_pref * Y * E
    uy_sw = sw_pref * X * E

    # Poloidal Stokes streamfunction: psi = A_p * (er0^2 * ez0) * tau^{1 - h} * rr2 * zz * E
    # u_r = -(1/r) d_z psi = -A_p * (er0^2*ez0) * tau^{1-h} / (lr^2 * lz) * (1 - 2 zz^2) * r * E
    #                      = -A_p * tau^{-1/2} * (1 - 2 zz^2) * (r / lr) * E
    # Wait: check exact factor! lr^2 * lz = er0^2 * ez0 * tau^{1.5 - h}, so tau^{1-h}/(lr^2*lz) = tau^{-1/2}/(er0^2*ez0).
    # u_z = +(1/r) d_r psi = A_p * tau^{-1/2 - h} * (ez0/er0) * (2/lr^2)? Actually:
    # d_r(rr2 * E) = (2r / lr^2) * (1 - rr2) * E, so (1/r) d_r psi = 2 * A_p * tau^{-1/2 - h} * (ez0/er0) * (1 - rr2) * zz * E.
    A_p = 1.15
    ur_over_r = -A_p * (tau ** -0.5) * (1.0 - 2.0 * zz * zz) * E / lr
    # Wait: ux_pol = (X/r) u_r = X * ur_over_r! Check div:
    # d_x(X * ur_over_r) + d_y(Y * ur_over_r) = 2*ur_over_r + r*d_r(ur_over_r) = (1/r) d_r(r^2 ur_over_r)
    # r^2 ur_over_r = -A_p * tau^{-0.5} * lr * rr2 * (1 - 2 zz^2) * E
    # (1/r) d_r(r^2 ur_over_r) = -A_p * tau^{-0.5} * (2/lr) * (1 - rr2) * (1 - 2 zz^2) * E
    # So we need d_z(u_z) = +A_p * tau^{-0.5} * (2/lr) * (1 - rr2) * (1 - 2 zz^2) * E.
    # Since d_z(zz * E) = (1/lz) * (1 - 2 zz^2) * E, take:
    # u_z = +A_p * (2 * lz / lr) * tau^{-0.5} * (1 - rr2) * zz * E
    # Note: lz / lr = (ez0 / er0) * tau^{-h}, so u_z ~ tau^{-1/2 - h} EXACTLY!
    ux_pol = X * ur_over_r
    uy_pol = Y * ur_over_r
    uz_pol = A_p * (2.0 * lz / lr) * (tau ** -0.5) * (1.0 - rr2) * zz * E
    return np.stack([ux_sw + ux_pol, uy_sw + uy_pol, uz_pol], axis=0)


def _spec_diff_ops(s_ref, u_phys):
    uh = rfftn(u_phys, s=s_ref.s3, axes=(1, 2, 3), workers=2)
    div_h = 1j * (s_ref.KX * uh[0] + s_ref.KY * uh[1] + s_ref.KZ * uh[2])
    div_p = irfftn(div_h, s=s_ref.s3, axes=(0, 1, 2), workers=2)
    wh = s_ref.curl_hat(uh)
    w_p = irfftn(wh, s=s_ref.s3, axes=(1, 2, 3), workers=2)
    lap_u = irfftn(-s_ref.K2[None, ...] * uh, s=s_ref.s3, axes=(1, 2, 3), workers=2)
    lap_w = irfftn(-s_ref.K2[None, ...] * wh, s=s_ref.s3, axes=(1, 2, 3), workers=2)
    dzz_u = irfftn(-(s_ref.KZ ** 2)[None, ...] * uh, s=s_ref.s3, axes=(1, 2, 3), workers=2)
    dperp_u = irfftn(-((s_ref.KX ** 2 + s_ref.KY ** 2)[None, ...]) * uh, s=s_ref.s3, axes=(1, 2, 3), workers=2)
    return uh, wh, w_p, div_p, lap_u, lap_w, dzz_u, dperp_u


def _advect_u_dot_grad_f(s_ref, u_phys, f_phys):
    fh = rfftn(f_phys, s=s_ref.s3, axes=(1, 2, 3), workers=2)
    out = np.zeros_like(f_phys)
    for d, Kd in enumerate((s_ref.KX, s_ref.KY, s_ref.KZ)):
        df = irfftn(1j * Kd[None, ...] * fh, s=s_ref.s3, axes=(1, 2, 3), workers=2)
        out += u_phys[d : d + 1] * df
    return out


def _eval_annular_mode_u(s_ref, tau, h, m_az, n_z, use_sin_phi, use_sin_z, er0=0.85, ez0=0.95):
    """Divergence-free zero-mean non-axisymmetric annular mode supported strictly on r/lr in [0.55, 2.05]."""
    X, Y, Z = s_ref.Y0, s_ref.Y1, s_ref.Y2
    lr = er0 * (tau ** 0.5)
    lz = ez0 * (tau ** (0.5 - h))
    r = np.sqrt(X * X + Y * Y)
    rho = r / lr
    zz = Z / lz
    bump = _smooth_annulus_bump(rho, r_L=0.55, r_R=2.05) * np.exp(-zz * zz)
    phi = np.arctan2(Y, X)
    ang = np.sin(m_az * phi) if use_sin_phi else np.cos(m_az * phi)
    zosc = np.sin(n_z * zz) if use_sin_z else np.cos(n_z * zz)
    # Vector potential A = (0, 0, lr * tau^{-0.5} * bump * ang * zosc); u = curl A is strictly div-free & r>=0.55*lr!
    Az = lr * (tau ** -0.5) * bump * ang * zosc
    Az_h = rfftn(Az, s=s_ref.s3, axes=(0, 1, 2), workers=2)
    ux = irfftn(1j * s_ref.KY * Az_h, s=s_ref.s3, axes=(0, 1, 2), workers=2)
    uy = irfftn(-1j * s_ref.KX * Az_h, s=s_ref.s3, axes=(0, 1, 2), workers=2)
    uz = np.zeros_like(ux)
    return np.stack([ux, uy, uz], axis=0)


def run_phase_aa2():
    print("\n=== Phase AA2: OpenAI / Lei-Ren Anisotropic Core + Annular Cancellation Audit (Exact R^3) ===", flush=True)
    # 1) Verify SimilarityCoordinates.lean forwardScalar(a=2h, z, q) = tau:
    sim_checks = []
    for h in [0.04, 0.08, 0.12, 0.16, 0.20]:
        a = 2.0 * h
        for z_val, tau_val in [(0.5, 1.0), (1.2, 0.25), (2.0, 0.05)]:
            q_sol, res = solve_lei_ren_q(a, z_val, tau_val)
            q_lo = (z_val * z_val) ** (1.0 / (1.0 - a))
            assert res < 1e-12 and q_sol > q_lo
            sim_checks.append({"h": h, "a": a, "z": z_val, "tau": tau_val, "q": q_sol, "q_min": q_lo, "residual": res})
    print(f"[AA2-SimCoord] Verified {len(sim_checks)} Lei-Ren forwardScalar(a=2h,z,q)=tau roots (max_res={max(c['residual'] for c in sim_checks):.2e})", flush=True)

    # 2) Anisotropic core energy scaling across h in [0.00..0.20] on N=48 exact R^3:
    drv48 = FastComovingR3Driver(N=48, nu_tilde=NU_TILDE, k_max=5.8)
    s48 = drv48.solver
    dV = s48.h ** 3
    taus = [1.0, 0.70, 0.49]
    h_grid = [0.00, 0.04, 0.08, 0.12, 0.16, 0.20]
    scaling_rows = []
    max_div_rel = 0.0

    for h in h_grid:
        ek_tot, ek_th, ek_z, visc_ratio = [], [], [], []
        for tau in taus:
            u = _eval_anisotropic_core_u(s48.Y0, s48.Y1, s48.Y2, tau, h)
            uh, _, _, div_p, lap_u, _, dzz_u, dperp_u = _spec_diff_ops(s48, u)
            div_rel = float(np.max(np.abs(div_p))) / max(float(np.max(np.abs(lap_u))), 1e-30)
            max_div_rel = max(max_div_rel, div_rel)
            e_xy = 0.5 * float(np.sum(u[0] ** 2 + u[1] ** 2) * dV)
            e_z = 0.5 * float(np.sum(u[2] ** 2) * dV)
            ek_tot.append(e_xy + e_z)
            ek_th.append(e_xy)
            ek_z.append(e_z)
            vr = math.sqrt(float(np.sum(dzz_u ** 2)) / max(float(np.sum(dperp_u ** 2)), 1e-30))
            visc_ratio.append(vr)
        lt = np.log(np.array(taus))
        beta_z = float(np.polyfit(lt, np.log(np.array(ek_z)), 1)[0])
        beta_xy = float(np.polyfit(lt, np.log(np.array(ek_th)), 1)[0])
        beta_visc = float(np.polyfit(lt, np.log(np.array(visc_ratio)), 1)[0])
        scaling_rows.append({
            "h": h,
            "a_2h": 2.0 * h,
            "theory_beta_z": 0.5 - 3.0 * h,
            "measured_beta_z": beta_z,
            "theory_beta_xy": 0.5 - h,
            "measured_beta_xy": beta_xy,
            "theory_visc_aniso_exp": 2.0 * h,
            "measured_visc_aniso_exp": beta_visc,
            "finite_energy_regime": bool(h < 1.0 / 6.0),
            "E_K_total_tau": ek_tot,
            "E_K_z_tau": ek_z,
            "visc_ratio_tau": visc_ratio,
        })
        print(
            f"  [AA2 h={h:.2f}] beta_z={beta_z:+.4f} (th={0.5-3*h:+.4f}) | "
            f"beta_xy={beta_xy:+.4f} (th={0.5-h:+.4f}) | visc_exp={beta_visc:+.4f} (th={2*h:+.4f})",
            flush=True,
        )
    drv48.close()

    # 3) Annular non-axisymmetric oscillatory cancellation & forced power-injection audit (N=32 exact R^3):
    drv32 = FastComovingR3Driver(N=32, nu_tilde=NU_TILDE, k_max=5.8)
    s32 = drv32.solver
    dV32 = s32.h ** 3
    dt_tau = 1e-4
    ann_specs = [
        (2, 1, False, True),
        (2, 1, True, True),
        (2, 2, False, False),
        (2, 2, True, False),
        (4, 1, False, True),
        (4, 1, True, True),
        (4, 2, False, False),
        (4, 2, True, False),
    ]
    nu = NU_TILDE
    cancellation_rows = []
    free_evol_rows = []

    for h in [0.00, 0.08, 0.12, 0.16]:
        u0 = _eval_anisotropic_core_u(s32.Y0, s32.Y1, s32.Y2, 1.0, h)
        u0_p = _eval_anisotropic_core_u(s32.Y0, s32.Y1, s32.Y2, 1.0 + dt_tau, h)
        u0_m = _eval_anisotropic_core_u(s32.Y0, s32.Y1, s32.Y2, 1.0 - dt_tau, h)
        # Physical time t = 1 - tau => du/dt = -du/dtau
        du0_dt = -(u0_p - u0_m) / (2.0 * dt_tau)
        _, _, w0, _, lap_u0, lap_w0, _, _ = _spec_diff_ops(s32, u0)
        _, _, dw0_dt, _, _, _, _, _ = _spec_diff_ops(s32, du0_dt)

        # Build 8 strictly zero-mean annular modes:
        U_modes, W_modes, dUdt_modes, dWdt_modes, lapU_modes, lapW_modes = [], [], [], [], [], []
        for (m_az, n_z, sp, sz) in ann_specs:
            uj = _eval_annular_mode_u(s32, 1.0, h, m_az, n_z, sp, sz)
            uj_p = _eval_annular_mode_u(s32, 1.0 + dt_tau, h, m_az, n_z, sp, sz)
            uj_m = _eval_annular_mode_u(s32, 1.0 - dt_tau, h, m_az, n_z, sp, sz)
            duj_dt = -(uj_p - uj_m) / (2.0 * dt_tau)
            _, _, wj, _, lap_uj, lap_wj, _, _ = _spec_diff_ops(s32, uj)
            _, _, dwj_dt, _, _, _, _, _ = _spec_diff_ops(s32, duj_dt)
            nrm = math.sqrt(max(float(np.sum(uj ** 2) * dV32), 1e-30))
            U_modes.append(uj / nrm)
            W_modes.append(wj / nrm)
            dUdt_modes.append(duj_dt / nrm)
            dWdt_modes.append(dwj_dt / nrm)
            lapU_modes.append(lap_uj / nrm)
            lapW_modes.append(lap_wj / nrm)

        def _assemble_fields(c_vec):
            u = u0.copy(); w = w0.copy(); du = du0_dt.copy(); dw = dw0_dt.copy()
            lu = lap_u0.copy(); lw = lap_w0.copy()
            for j, cj in enumerate(c_vec):
                if abs(cj) > 0.0:
                    u += cj * U_modes[j]; w += cj * W_modes[j]
                    du += cj * dUdt_modes[j]; dw += cj * dWdt_modes[j]
                    lu += cj * lapU_modes[j]; lw += cj * lapW_modes[j]
            return u, w, du, dw, lu, lw

        def _res_metrics(c_vec):
            u, w, du, dw, lu, lw = _assemble_fields(c_vec)
            # Pressure-free vorticity residual: curl R[u,p] = dw/dt + (u·grad)w - (w·grad)u - nu lap w
            R_w = dw + _advect_u_dot_grad_f(s32, u, w) - _advect_u_dot_grad_f(s32, w, u) - nu * lw
            # Exact Leray-projected manufactured forcing f = P(du/dt + (u·grad)u - nu lap u):
            f_raw = du + _advect_u_dot_grad_f(s32, u, u) - nu * lu
            f_proj_h = s32.proj_div0(rfftn(f_raw, s=s32.s3, axes=(1, 2, 3), workers=2))
            f_proj = irfftn(f_proj_h, s=s32.s3, axes=(1, 2, 3), workers=2)
            Rw_l2 = math.sqrt(float(np.sum(R_w ** 2) * dV32))
            f_l2 = math.sqrt(float(np.sum(f_proj ** 2) * dV32))
            u_l2 = math.sqrt(float(np.sum(u ** 2) * dV32))
            power = abs(float(np.sum(f_proj * u) * dV32))
            visc_diss = max(nu * float(-np.sum(u * lu) * dV32), 1e-30)
            return R_w, {
                "R_omega_L2": Rw_l2,
                "f_Leray_L2": f_l2,
                "u_L2": u_l2,
                "power_injection_abs": power,
                "visc_dissipation": visc_diss,
                "power_over_visc_diss": power / visc_diss,
                "cauchy_schwarz_eff": power / max(f_l2 * u_l2, 1e-30),
            }

        sub_mask = (np.sqrt(s32.Y0 ** 2 + s32.Y1 ** 2) <= 2.5) & (np.abs(s32.Y2) <= 2.2)
        r_cyl = np.sqrt(s32.Y0 ** 2 + s32.Y1 ** 2)
        er_0, ez_0 = 0.85, 0.95
        ann_mask = (r_cyl >= 0.55 * er_0) & (r_cyl <= 2.05 * er_0) & (np.abs(s32.Y2) <= 2.0 * ez_0)
        R_w0, base_m = _res_metrics(np.zeros(len(ann_specs)))
        base_m["R_omega_annular_shell_L2"] = math.sqrt(float(np.sum(R_w0[:, ann_mask] ** 2) * dV32))
        base_m["R_omega_inner_core_L2"] = math.sqrt(float(np.sum(R_w0[:, r_cyl < 0.55 * er_0] ** 2) * dV32))

        def _ls_res(c_vec):
            R_w, _ = _res_metrics(c_vec)
            return np.concatenate([R_w[:, sub_mask].ravel() * math.sqrt(dV32), 0.005 * c_vec])

        # Multi-start: linear gradient at c=0 vanishes identically by cos(m*phi) orthogonality,
        # so test nonzero annular amplitudes to measure true quadratic Reynolds-stress cancellation!
        c_best = np.zeros(len(ann_specs))
        best_cost = float(np.sum(_ls_res(c_best) ** 2))
        rng_aa = np.random.default_rng(1100 + int(round(100 * h)))
        inits = [
            np.array([0.35, -0.35, 0.25, -0.25, 0.15, -0.15, 0.10, -0.10]),
            rng_aa.uniform(-0.6, 0.6, size=len(ann_specs)),
        ]
        for c_init in inits:
            ls_out = least_squares(_ls_res, c_init, bounds=(-4.0, 4.0), max_nfev=35)
            if ls_out.cost * 2.0 < best_cost:
                best_cost = float(ls_out.cost * 2.0)
                c_best = ls_out.x.copy()
        c_opt = c_best
        R_w_opt, opt_m = _res_metrics(c_opt)
        opt_m["R_omega_annular_shell_L2"] = math.sqrt(float(np.sum(R_w_opt[:, ann_mask] ** 2) * dV32))
        opt_m["R_omega_inner_core_L2"] = math.sqrt(float(np.sum(R_w_opt[:, r_cyl < 0.55 * er_0] ** 2) * dV32))
        red_factor = base_m["R_omega_L2"] / max(opt_m["R_omega_L2"], 1e-30)
        ann_red_factor = base_m["R_omega_annular_shell_L2"] / max(opt_m["R_omega_annular_shell_L2"], 1e-30)
        cancellation_rows.append({
            "h": h,
            "core_only": base_m,
            "core_plus_annular": opt_m,
            "R_omega_reduction_factor": red_factor,
            "R_omega_annular_shell_reduction_factor": ann_red_factor,
            "annular_coeff_norm": float(np.linalg.norm(c_opt)),
            "unforced_Q90_f_L2": 0.0,
            "unforced_Q90_power_over_visc_diss": 0.0,
        })
        print(
            f"  [AA2-Force h={h:.2f}] ||R_w||: {base_m['R_omega_L2']:.3f} -> {opt_m['R_omega_L2']:.3f} ({red_factor:.3f}x; shell {ann_red_factor:.3f}x) | "
            f"|c|={np.linalg.norm(c_opt):.3f} | |<f,u>|/diss={opt_m['power_over_visc_diss']:.2f}x (core {base_m['power_over_visc_diss']:.2f}x vs unforced 0.00x!)",
            flush=True,
        )

        # Free unforced evolution (f == 0) in libstage_z_r3.so at tau = 0.49 (so ell_z/ell_r ~ tau^{-h} genuinely varies with h!):
        if h in (0.00, 0.08, 0.12, 0.16):
            tau_free = 0.49
            aspect_r = (0.95 / 0.85) * (tau_free ** (-h))
            u_free = _eval_anisotropic_core_u(s32.Y0, s32.Y1, s32.Y2, tau_free, h)
            _, _, w_free, _, _, _, _, _ = _spec_diff_ops(s32, u_free)
            wh_in = drv32.chi_filter_wh(rfftn(w_free, s=s32.s3, axes=(1, 2, 3), workers=2))
            w_p = irfftn(wh_in, s=s32.s3, axes=(1, 2, 3), workers=2)
            a0_cur = math.sqrt(max(float(np.mean(s32.W_core * np.sum(w_p ** 2, axis=0))), 1e-30))
            wh_in *= 5.5 / a0_cur
            mf = measure_state_metrics(drv32, wh_in, 1.0, 14, "I_3", Q_IDENTITY)
            free_evol_rows.append({
                "h": h,
                "tau_eval": tau_free,
                "aspect_ratio_lz_over_lr": aspect_r,
                "variant": "core_only_tau049",
                "rel_PDE_L2": mf["rel_PDE_L2"],
                "E_leray_W": mf["E_leray_W"],
                "cos_W": mf["cos_W"],
                "norm_ratio_end": mf["norm_ratio_end"],
                "dE_dtau": mf["dE_dtau"],
            })
            print(
                f"    [AA2 Free f==0 tau=0.49 h={h:.2f} lz/lr={aspect_r:.3f}] rel_PDE={mf['rel_PDE_L2']:.4f} | "
                f"E_W={mf['E_leray_W']:.4f} | cos_W={mf['cos_W']:.4f} | dE/dtau={mf['dE_dtau']:+.3f}",
                flush=True,
            )

    drv32.close()
    rep = {
        "similarity_coordinate_checks": sim_checks,
        "max_divergence_relative": max_div_rel,
        "anisotropic_energy_scaling": scaling_rows,
        "annular_cancellation_and_power_audit": cancellation_rows,
        "free_unforced_evolution_f_zero": free_evol_rows,
        "note": (
            "Demonstrates that Lei-Ren / OpenAI anisotropic cores (ell_r=tau^{1/2}, ell_z=tau^{1/2-h}) "
            "achieve vanishing kinetic energy iff h < 1/6 and viscous anisotropy tau^{2h} -> 0, "
            "and rely on substantial manufactured forcing f = P(R[u,p]) (power injection >> 0) rather "
            "than free f == 0 self-similarity. Annular modes are strictly zero-mean with zero germ at r=0."
        ),
    }
    with open(CKPT_DIR / "aa2_openai_anisotropic.json", "w") as f:
        json.dump(rep, f, indent=2)
    return rep


# ---------------------------------------------------------------------------
# Phase AA3: Exact-TLM Multiscale Galerkin + VerifiedCAP Lean 4.36.0 Codegen
# ---------------------------------------------------------------------------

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


def fast_certify_svd_133bit(A_real):
    n = A_real.shape[0]
    U_f, S_f, Vt_f = np.linalg.svd(A_real)
    V_f = Vt_f.T
    SH = 1 << 53
    U_i = np.empty((n, n), dtype=object)
    V_i = np.empty((n, n), dtype=object)
    A_i = np.empty((n, n), dtype=object)
    for i in range(n):
        for j in range(n):
            U_i[i, j] = int(round(float(U_f[i, j]) * SH))
            V_i[i, j] = int(round(float(V_f[i, j]) * SH))
            A_i[i, j] = int(round(float(A_real[i, j]) * SH))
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
        "sigma_max_mp": float(S_f[0]),
        "M_fin_svd_mp": float(m_iv.b),
        "singular_values": [float(s) for s in S_f],
    }


def pack_fwd_digits(digits, base_B):
    acc = 0
    for d in reversed(digits):
        acc = acc * base_B + int(d)
    return acc


def build_kronecker_cert(label, A_real, U_real, chunk_size, q_bits=14, p_bits=12):
    n = A_real.shape[0]
    scale_A = 1 << q_bits
    scale_U = 1 << p_bits
    scale_bits = q_bits + p_bits
    scale = 1 << scale_bits

    A_int = np.rint(scale_A * A_real).astype(np.int64)
    U_int = np.rint(scale_U * U_real).astype(np.int64)
    max_abs = int(max(np.max(np.abs(A_int)), np.max(np.abs(U_int))))
    offset_bits = (max_abs + 4).bit_length()
    offset_M = 1 << offset_bits
    assert max_abs < offset_M

    min_slot_val = n * (2 * offset_M) * (2 * offset_M)
    slot_bits_W = min_slot_val.bit_length()
    while (1 << (slot_bits_W - 1)) >= min_slot_val:
        slot_bits_W -= 1
    assert n * (2 * offset_M) * (2 * offset_M) <= (1 << slot_bits_W)
    assert slot_bits_W <= 128 and scale_bits <= 128
    base_B = 1 << slot_bits_W

    A_obj = A_int.astype(object)
    U_obj = U_int.astype(object)
    R_obj = -(U_obj @ A_obj)
    for i in range(n):
        R_obj[i, i] += scale

    frob_sq_rows = [sum(int(R_obj[i, j]) ** 2 for j in range(n)) for i in range(n)]
    frob_sq_total = sum(frob_sq_rows)
    r_frob_bound = math.isqrt(frob_sq_total) + 1
    assert r_frob_bound * r_frob_bound >= frob_sq_total and r_frob_bound < scale

    # Exact Schur row-sum (u_inf) and column-sum (u_one) norms:
    u_inf = max(sum(abs(int(U_int[i, j])) for j in range(n)) for i in range(n))
    u_one = max(sum(abs(int(U_int[i, j])) for i in range(n)) for j in range(n))

    u_packed = [pack_fwd_digits([int(U_int[i, k]) + offset_M for k in range(n)], base_B) for i in range(n)]
    a_packed = [pack_fwd_digits([int(A_int[n - 1 - k, j]) + offset_M for k in range(n)], base_B) for j in range(n)]

    assert n % chunk_size == 0
    num_chunks = n // chunk_size
    u_chunks = [u_packed[c * chunk_size:(c + 1) * chunk_size] for c in range(num_chunks)]
    a_chunks = [a_packed[c * chunk_size:(c + 1) * chunk_size] for c in range(num_chunks)]
    batch_frob_vals = [sum(frob_sq_rows[c * chunk_size:(c + 1) * chunk_size]) for c in range(num_chunks)]

    quant_diff = scale_A * A_real - A_int.astype(np.float64)
    err_frob_float = float(np.linalg.norm(quant_diff, ord="fro"))
    e_quant_int = int(math.ceil(err_frob_float)) + 1

    u_bound_sq_schur = u_inf * u_one
    u_norm_schur = math.isqrt(u_bound_sq_schur) + 1
    gap_bez = scale - r_frob_bound
    assert u_norm_schur * e_quant_int < gap_bez
    m_fin_bezout_schur = (scale_A * math.sqrt(u_bound_sq_schur)) / float(gap_bez - u_norm_schur * e_quant_int)

    return {
        "label": label,
        "n": int(n),
        "q_bits": int(q_bits),
        "p_bits": int(p_bits),
        "slotBitsW": int(slot_bits_W),
        "scaleBitsS": int(scale_bits),
        "offsetM": int(offset_M),
        "scale_A": int(scale_A),
        "scale_U": int(scale_U),
        "scale": int(scale),
        "uInf": int(u_inf),
        "uOne": int(u_one),
        "uBoundSqSchur": int(u_bound_sq_schur),
        "uNormSchur": int(u_norm_schur),
        "frobSqTotal": int(frob_sq_total),
        "rFrobBound": int(r_frob_bound),
        "eQuantInt": int(e_quant_int),
        "errFrobFloat": float(err_frob_float),
        "u_chunks": u_chunks,
        "a_chunks": a_chunks,
        "batch_frob_vals": batch_frob_vals,
        "chunk_size": int(chunk_size),
        "M_fin_bezout_schur": float(m_fin_bezout_schur),
        "U_int": U_int,
        "A_int": A_int,
    }


def build_cholesky_cert_16(U_int, A_int, cert16_info):
    n = U_int.shape[0]
    assert n == 16
    U_f = U_int.astype(np.float64)
    s_max = float(np.linalg.svd(U_f, compute_uv=False)[0])
    mu = int(math.ceil(s_max)) + 2
    U_obj = U_int.astype(object)
    UtU = U_obj.T @ U_obj
    M_psd_f = (mu * mu) * np.eye(n, dtype=np.float64) - (U_f.T @ U_f)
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
    gap_chol = cert16_info["scale"] - cert16_info["rFrobBound"]
    assert u_norm_chol * cert16_info["eQuantInt"] < gap_chol
    m_fin_chol = (cert16_info["scale_A"] * math.sqrt(u_bound_sq_chol)) / float(gap_chol - u_norm_chol * cert16_info["eQuantInt"])
    return {
        "n": int(n),
        "mu": int(mu),
        "deltaInf": int(delta_inf),
        "uBoundSqChol": int(u_bound_sq_chol),
        "uNormChol": int(u_norm_chol),
        "uRows": [[int(U_int[i, j]) for j in range(n)] for i in range(n)],
        "aRows": [[int(A_int[i, j]) for j in range(n)] for i in range(n)],
        "cRows": [[int(C_int[i, j]) for j in range(n)] for i in range(n)],
        "M_fin_chol": float(m_fin_chol),
    }


def make_schur_budget(dim, k_cut, m_fin_val, m_tail_val, d12, d21, k_quad, e_leray, scale_D=100_000_000):
    m_fin_num = int(math.ceil(m_fin_val * scale_D)) + 1
    rho_num = int(math.ceil(m_tail_val * scale_D)) + 1
    d12_num = int(math.ceil(d12 * scale_D)) + 1
    d21_num = int(math.ceil(d21 * scale_D)) + 1
    k_quad_num = int(math.ceil(k_quad * scale_D)) + 1
    e_leray_num = int(math.floor(e_leray * scale_D))

    D = scale_D
    D4 = D ** 4
    gamma = m_fin_num * d12_num * rho_num * d21_num
    assert gamma < D4, f"gamma >= D^4 at d={dim}"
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

    def sylvester_ok(mt):
        T = mt * denom
        T2 = T * T
        return (G11 <= T2) and (G22 <= T2) and (G12 * G12 <= (T2 - G11) * (T2 - G22))

    while not sylvester_ok(m_total_num):
        m_total_num += 1

    invK = 4 * m_total_num * m_total_num * k_quad_num
    eta_lo_num = D4 // invK
    assert eta_lo_num >= 1 and eta_lo_num < e_leray_num and D4 < e_leray_num * invK
    return {
        "galerkinDim": int(dim),
        "kCut": int(k_cut),
        "scaleD": int(scale_D),
        "mFinNum": int(m_fin_num),
        "rhoTailNum": int(rho_num),
        "d12Num": int(d12_num),
        "d21Num": int(d21_num),
        "mTotalNum": int(m_total_num),
        "kQuadNum": int(k_quad_num),
        "etaCertLoNum": int(eta_lo_num),
        "eLerayResNum": int(e_leray_num),
        "M_total_float": float(m_total_num / scale_D),
        "eta_cert_lo_float": float(eta_lo_num / scale_D),
        "gamma_exact_float": float(gamma / D4),
    }


def _fmt_nat_list(vals):
    return "[" + ", ".join(str(int(v)) for v in vals) + "]"


def _fmt_int_rows(rows):
    return "[\n    " + ",\n    ".join("[" + ", ".join(str(int(v)) for v in row) + "]" for row in rows) + "\n  ]"


def emit_lean_stage_aa_file(certs, chol16, budgets, rel_pde_48):
    L = []
    L.append("/-")
    L.append("  VerifiedCAP/NSStageAACertificates.lean")
    L.append("  ======================================")
    L.append("  AUTO-GENERATED by `ns_relay_lab/stage_aa_openai_synthesis_r3.py --phase aa3`.")
    L.append("  Pure Lean 4.36.0 Core (zero Mathlib4 dependencies, zero custom axioms, zero sorry).")
    L.append("  Kernel-certified Kronecker Matrix-Bezout & 2x2 Schur-Neumann certificates for the")
    L.append("  Stage AA (v11.0.0) unforced Q_bridge90 R^3 champion at d = 16, 60, and 128 DOFs.")
    L.append("-/")
    L.append("import VerifiedCAP.SchurNeumannBridge")
    L.append("")
    L.append("set_option maxHeartbeats 800000")
    L.append("")
    L.append("namespace VerifiedCAP")
    L.append("")

    for d_c in [16, 60, 128]:
        c = certs[d_c]
        n_chunks = len(c["u_chunks"])
        for ci in range(n_chunks):
            L.append(f"def certAA{d_c}_uChunk{ci} : List Nat := {_fmt_nat_list(c['u_chunks'][ci])}")
        for ci in range(n_chunks):
            L.append(f"def certAA{d_c}_aChunk{ci} : List Nat := {_fmt_nat_list(c['a_chunks'][ci])}")
        L.append(f"def certAA{d_c}_uChunks : List (List Nat) := [{', '.join(f'certAA{d_c}_uChunk{ci}' for ci in range(n_chunks))}]")
        L.append(f"def certAA{d_c}_aChunks : List (List Nat) := [{', '.join(f'certAA{d_c}_aChunk{ci}' for ci in range(n_chunks))}]")
        L.append("")
        L.append(f"def certAA{d_c} : KroneckerBezoutCert where")
        L.append(f'  label         := "{c["label"]}"')
        L.append(f"  n             := {c['n']}")
        L.append(f"  slotBitsW     := {c['slotBitsW']}")
        L.append(f"  scaleBitsS    := {c['scaleBitsS']}")
        L.append(f"  offsetM       := {c['offsetM']}")
        L.append(f"  uPackedChunks := certAA{d_c}_uChunks")
        L.append(f"  aPackedChunks := certAA{d_c}_aChunks")
        L.append(f"  uInf          := {c['uInf']}")
        L.append(f"  uOne          := {c['uOne']}")
        L.append(f"  rFrobBound    := {c['rFrobBound']}")
        L.append("")
        if d_c == 128:
            L.append("section CertAA128KernelDepth")
            L.append("set_option maxRecDepth 8192")
        L.append(f"private theorem certAA{d_c}_meta_ok : certAA{d_c}.checkMeta = true := by decide")
        base_expr = f"(2 ^ {c['slotBitsW']})"
        divK_expr = f"(natPow {base_expr} {c['n'] - 1})"
        nM2_val = c["n"] * c["offsetM"] * c["offsetM"]
        scale_val = c["scale"]
        batch_names, batch_terms = [], []
        for ci, bval in enumerate(c["batch_frob_vals"]):
            ibase = ci * c["chunk_size"]
            bname = f"certAA{d_c}_batch{ci}"
            batch_names.append(bname)
            term = (
                f"batchFrobSqRows {divK_expr} {base_expr} {scale_val} {nM2_val} "
                f"{c['offsetM']} {c['n']} certAA{d_c}_aChunks {ibase} certAA{d_c}_uChunk{ci}"
            )
            batch_terms.append(term)
            L.append(f"private theorem {bname} :")
            L.append(f"    {term} = {bval} := by decide")
        nested = " + (".join(batch_terms) + " + 0" + ")" * (len(batch_terms) - 1)
        L.append(f"private theorem certAA{d_c}_frob_ok : totalFrobSqChunks certAA{d_c} ≤ certAA{d_c}.rFrobBound * certAA{d_c}.rFrobBound := by")
        L.append(f"  change {nested} ≤ {c['rFrobBound']} * {c['rFrobBound']}")
        L.append(f"  rw [{', '.join(batch_names)}]")
        L.append("  decide")
        if d_c == 128:
            L.append("end CertAA128KernelDepth")
        L.append("")

    # Theorem 26: 16-DOF Stage AA Kronecker Bezout
    L.append("/-- **Theorem 26 (`certAA16_kronecker_bezout_certified`):**")
    L.append("    Kernel-verified 16-DOF Stage AA (`Q_bridge90` v11.0.0) Kronecker Matrix-Bezout bound and injectivity. -/")
    L.append("theorem certAA16_kronecker_bezout_certified :")
    L.append("    ∀ x : Fin 16 → Int,")
    L.append("      (certAA16.scale - certAA16.rFrobBound) * (certAA16.scale - certAA16.rFrobBound) * l2Sq 16 x ≤")
    L.append("      (certAA16.uInf * certAA16.uOne) * l2Sq 16 (matVec 16 certAA16.matA x) ∧")
    L.append("      (matVec 16 certAA16.matA x = (fun _ => 0) → ∀ i : Fin 16, x i = 0) :=")
    L.append("  valid_kronecker_bezout_cert_sound certAA16 certAA16_meta_ok certAA16_frob_ok")
    L.append("")

    # Theorem 27: Sharp 16-DOF Cholesky + Quantization Transfer
    L.append("def certAA16Chol : CholeskySpectralCert where")
    L.append(f"  n        := {chol16['n']}")
    L.append(f"  mu       := {chol16['mu']}")
    L.append(f"  deltaInf := {chol16['deltaInf']}")
    L.append(f"  uRows    := {_fmt_int_rows(chol16['uRows'])}")
    L.append(f"  cRows    := {_fmt_int_rows(chol16['cRows'])}")
    L.append("")
    L.append("def certAA16A_rows : List (List Int) := " + _fmt_int_rows(chol16["aRows"]))
    L.append("")
    L.append("private theorem certAA16Chol_valid : certAA16Chol.isValid = true := by decide")
    L.append("private theorem certAA16Chol_matches_matU :")
    L.append("    ∀ i k : Fin 16, matFromRows 16 certAA16Chol.uRows i k = certAA16.matU i k := by")
    L.append("  have hAll : allFinBool 16 (fun i => allFinBool 16 (fun k =>")
    L.append("      decide (matFromRows 16 certAA16Chol.uRows i k == certAA16.matU i k))) = true := by decide")
    L.append("  rw [allFinBool_iff] at hAll; intro i k")
    L.append("  have hi := hAll i; rw [allFinBool_iff] at hi")
    L.append("  exact beq_iff_eq.mp (decide_eq_true_eq.mp (hi k))")
    L.append("private theorem certAA16A_matches_matA :")
    L.append("    ∀ i k : Fin 16, matFromRows 16 certAA16A_rows i k = certAA16.matA i k := by")
    L.append("  have hAll : allFinBool 16 (fun i => allFinBool 16 (fun k =>")
    L.append("      decide (matFromRows 16 certAA16A_rows i k == certAA16.matA i k))) = true := by decide")
    L.append("  rw [allFinBool_iff] at hAll; intro i k")
    L.append("  have hi := hAll i; rw [allFinBool_iff] at hi")
    L.append("  exact beq_iff_eq.mp (decide_eq_true_eq.mp (hi k))")
    L.append("private theorem certAA16_rFrob_rows_le :")
    L.append("    frobSq 16 (fun i j => (if i = j then Int.ofNat certAA16.scale else 0) -")
    L.append("      matMul 16 (matFromRows 16 certAA16Chol.uRows) (matFromRows 16 certAA16A_rows) i j) ≤")
    L.append("    certAA16.rFrobBound * certAA16.rFrobBound := by decide")
    L.append("private theorem certAA16_chol_res_le (v : Fin 16 → Int) :")
    L.append("    l2Sq 16 (matVec 16 (fun i j => (if i = j then Int.ofNat certAA16.scale else 0) -")
    L.append("      matMul 16 certAA16.matU certAA16.matA i j) v) ≤")
    L.append("    (certAA16.rFrobBound * certAA16.rFrobBound) * l2Sq 16 v := by")
    L.append("  have hf := frobenius_matrix_l2_sq_bound 16")
    L.append("    (fun i j => (if i = j then Int.ofNat certAA16.scale else 0) - matMul 16 certAA16.matU certAA16.matA i j) v")
    L.append("  have hEq : (fun i j => (if i = j then Int.ofNat certAA16.scale else 0) - matMul 16 certAA16.matU certAA16.matA i j) =")
    L.append("      (fun i j => (if i = j then Int.ofNat certAA16.scale else 0) -")
    L.append("        matMul 16 (matFromRows 16 certAA16Chol.uRows) (matFromRows 16 certAA16A_rows) i j) := by")
    L.append("    funext i j; congr 1; unfold matMul; congr 1; funext k")
    L.append("    rw [certAA16Chol_matches_matU i k, certAA16A_matches_matA k j]")
    L.append("  have hle : frobSq 16 (fun i j => (if i = j then Int.ofNat certAA16.scale else 0) -")
    L.append("      matMul 16 certAA16.matU certAA16.matA i j) ≤ certAA16.rFrobBound * certAA16.rFrobBound := by")
    L.append("    rw [hEq]; exact certAA16_rFrob_rows_le")
    L.append("  exact Nat.le_trans hf (Nat.mul_le_mul_right _ hle)")
    L.append("private theorem certAA16_sharp_u_l2 (v : Fin 16 → Int) :")
    L.append("    l2Sq 16 (matVec 16 certAA16.matU v) ≤ (certAA16Chol.mu * certAA16Chol.mu + certAA16Chol.deltaInf) * l2Sq 16 v := by")
    L.append("  have hs := valid_cholesky_cert_sound certAA16Chol certAA16Chol_valid v")
    L.append("  have hs' : l2Sq 16 (matVec 16 (matFromRows 16 certAA16Chol.uRows) v) ≤")
    L.append("      (certAA16Chol.mu * certAA16Chol.mu + certAA16Chol.deltaInf) * l2Sq 16 v := hs")
    L.append("  have hm : matVec 16 certAA16.matU v = matVec 16 (matFromRows 16 certAA16Chol.uRows) v := by")
    L.append("    funext i; unfold matVec; congr 1; funext k; rw [certAA16Chol_matches_matU i k]")
    L.append("  rw [hm]; exact hs'")
    L.append("private theorem certAA16_chol_gap_lt : certAA16.rFrobBound < certAA16.scale := by decide")
    L.append(f"private theorem certAA16_chol_uNorm_sq : certAA16Chol.mu * certAA16Chol.mu + certAA16Chol.deltaInf ≤ {chol16['uNormChol']} * {chol16['uNormChol']} := by decide")
    L.append(f"private theorem certAA16_chol_quant_margin : {chol16['uNormChol']} * {certs[16]['eQuantInt']} < certAA16.scale - certAA16.rFrobBound := by decide")
    L.append("")
    L.append("/-- **Theorem 27 (`certAA16_cholesky_sharp_l2_certified`):**")
    L.append(f"    Sharp 16-DOF Stage AA Cholesky L^2 resolvent (`M_fin_chol = {chol16['M_fin_chol']:.6f}`) + quantization transfer. -/")
    L.append("theorem certAA16_cholesky_sharp_l2_certified :")
    L.append("    (∀ x : Fin 16 → Int,")
    L.append("      (certAA16.scale - certAA16.rFrobBound) * (certAA16.scale - certAA16.rFrobBound) * l2Sq 16 x ≤")
    L.append("      (certAA16Chol.mu * certAA16Chol.mu + certAA16Chol.deltaInf) * l2Sq 16 (matVec 16 certAA16.matA x) ∧")
    L.append("      (matVec 16 certAA16.matA x = (fun _ => 0) → ∀ i : Fin 16, x i = 0)) ∧")
    L.append("    (∀ (A_cont : Fin 16 → Fin 16 → Int),")
    L.append(f"      (∀ x : Fin 16 → Int, l2Sq 16 (fun i => matVec 16 A_cont x i - matVec 16 certAA16.matA x i) ≤ ({certs[16]['eQuantInt']} * {certs[16]['eQuantInt']}) * l2Sq 16 x) →")
    L.append("      ∀ x : Fin 16 → Int,")
    L.append(f"        (certAA16.scale - certAA16.rFrobBound - {chol16['uNormChol']} * {certs[16]['eQuantInt']}) *")
    L.append(f"        (certAA16.scale - certAA16.rFrobBound - {chol16['uNormChol']} * {certs[16]['eQuantInt']}) * l2Sq 16 x ≤")
    L.append("        (certAA16Chol.mu * certAA16Chol.mu + certAA16Chol.deltaInf) * l2Sq 16 (matVec 16 A_cont x)) := by")
    L.append("  have hBez := dyadic_bezout_l2_resolvent_and_injective 16 certAA16.scale certAA16.rFrobBound")
    L.append("    (certAA16Chol.mu * certAA16Chol.mu + certAA16Chol.deltaInf) certAA16.matU certAA16.matA")
    L.append("    certAA16_chol_gap_lt certAA16_chol_res_le certAA16_sharp_u_l2")
    L.append("  refine ⟨hBez, ?_⟩")
    L.append("  intro A_cont hErr")
    L.append("  exact quantized_operator_perturbation_bound 16 certAA16.scale certAA16.rFrobBound")
    L.append(f"    (certAA16Chol.mu * certAA16Chol.mu + certAA16Chol.deltaInf) {chol16['uNormChol']} {certs[16]['eQuantInt']}")
    L.append("    certAA16.matA A_cont certAA16_chol_gap_lt certAA16_chol_uNorm_sq certAA16_chol_quant_margin")
    L.append("    (fun x => (hBez x).1) hErr")
    L.append("")

    # Theorem 28 & Theorem 29: 60-DOF and 128-DOF Stage AA Kronecker Bezout
    L.append("/-- **Theorem 28 (`certAA60_kronecker_bezout_certified`):**")
    L.append("    Kernel-verified 60-DOF Stage AA Kronecker Matrix-Bezout resolvent bound and injectivity (2x30 chunks). -/")
    L.append("theorem certAA60_kronecker_bezout_certified :")
    L.append("    ∀ x : Fin 60 → Int,")
    L.append("      (certAA60.scale - certAA60.rFrobBound) * (certAA60.scale - certAA60.rFrobBound) * l2Sq 60 x ≤")
    L.append("      (certAA60.uInf * certAA60.uOne) * l2Sq 60 (matVec 60 certAA60.matA x) ∧")
    L.append("      (matVec 60 certAA60.matA x = (fun _ => 0) → ∀ i : Fin 60, x i = 0) :=")
    L.append("  valid_kronecker_bezout_cert_sound certAA60 certAA60_meta_ok certAA60_frob_ok")
    L.append("")

    L.append("/-- **Theorem 29 (`certAA128_kronecker_bezout_certified`):**")
    L.append("    Kernel-verified 128-DOF Stage AA Kronecker Matrix-Bezout resolvent bound and injectivity (4x32 chunks). -/")
    L.append("theorem certAA128_kronecker_bezout_certified :")
    L.append("    ∀ x : Fin 128 → Int,")
    L.append("      (certAA128.scale - certAA128.rFrobBound) * (certAA128.scale - certAA128.rFrobBound) * l2Sq 128 x ≤")
    L.append("      (certAA128.uInf * certAA128.uOne) * l2Sq 128 (matVec 128 certAA128.matA x) ∧")
    L.append("      (matVec 128 certAA128.matA x = (fun _ => 0) → ∀ i : Fin 128, x i = 0) :=")
    L.append("  valid_kronecker_bezout_cert_sound certAA128 certAA128_meta_ok certAA128_frob_ok")
    L.append("")

    # Theorem 30: All three Stage AA Schur-Neumann budgets + honest gap audit
    for d_c in [16, 60, 128]:
        b = budgets[d_c]
        L.append(f"def budgetAA{d_c} : SchurTailBudgetCert where")
        L.append(f"  galerkinDim  := {b['galerkinDim']}")
        L.append(f"  kCut         := {b['kCut']}")
        L.append(f"  scaleD       := {b['scaleD']}")
        L.append(f"  mFinNum      := {b['mFinNum']}")
        L.append(f"  rhoTailNum   := {b['rhoTailNum']}")
        L.append(f"  d12Num       := {b['d12Num']}")
        L.append(f"  d21Num       := {b['d21Num']}")
        L.append(f"  mTotalNum    := {b['mTotalNum']}")
        L.append(f"  kQuadNum     := {b['kQuadNum']}")
        L.append(f"  etaCertLoNum := {b['etaCertLoNum']}")
        L.append(f"  eLerayResNum := {b['eLerayResNum']}")
        L.append(f"private theorem budgetAA{d_c}_valid : budgetAA{d_c}.isValid = true := by decide")
        L.append("")

    L.append("/-- **Theorem 30 (`stage_aa_multiscale_schur_and_honest_gap_master`):**")
    L.append(f"    Kernel-verified 2x2 Schur-Neumann small-gain + Kantorovich threshold + honest gap audit")
    L.append(f"    at `d = 16, 60, 128` against Stage AA 48^3 `rel_PDE_L2 = {rel_pde_48:.6f}` (unforced `f == 0`). -/")
    L.append("theorem stage_aa_multiscale_schur_and_honest_gap_master :")
    L.append("    (0 < budgetAA16.scaleD ∧")
    L.append("     schurSmallGainProd budgetAA16.mFinNum budgetAA16.d12Num budgetAA16.rhoTailNum budgetAA16.d21Num <")
    L.append("       budgetAA16.scaleD * budgetAA16.scaleD * budgetAA16.scaleD * budgetAA16.scaleD ∧")
    L.append("     budgetAA16.etaCertLoNum < budgetAA16.eLerayResNum) ∧")
    L.append("    (0 < budgetAA60.scaleD ∧")
    L.append("     schurSmallGainProd budgetAA60.mFinNum budgetAA60.d12Num budgetAA60.rhoTailNum budgetAA60.d21Num <")
    L.append("       budgetAA60.scaleD * budgetAA60.scaleD * budgetAA60.scaleD * budgetAA60.scaleD ∧")
    L.append("     budgetAA60.etaCertLoNum < budgetAA60.eLerayResNum) ∧")
    L.append("    (0 < budgetAA128.scaleD ∧")
    L.append("     schurSmallGainProd budgetAA128.mFinNum budgetAA128.d12Num budgetAA128.rhoTailNum budgetAA128.d21Num <")
    L.append("       budgetAA128.scaleD * budgetAA128.scaleD * budgetAA128.scaleD * budgetAA128.scaleD ∧")
    L.append("     budgetAA128.etaCertLoNum < budgetAA128.eLerayResNum) ∧")
    L.append("    (∀ (rho' d12' d21' : Nat),")
    L.append("      rho' ≤ budgetAA128.rhoTailNum → d12' ≤ budgetAA128.d12Num → d21' ≤ budgetAA128.d21Num →")
    L.append("      isValidSchurBound budgetAA128.scaleD budgetAA128.mFinNum rho' d12' d21' budgetAA128.mTotalNum = true) := by")
    L.append("  have h16 := rational_kantorovich_and_honest_gap_audit budgetAA16 budgetAA16_valid")
    L.append("  have h60 := rational_kantorovich_and_honest_gap_audit budgetAA60 budgetAA60_valid")
    L.append("  have h128 := rational_kantorovich_and_honest_gap_audit budgetAA128 budgetAA128_valid")
    L.append("  refine ⟨⟨h16.1, h16.2.1, h16.2.2.2.2.1⟩, ⟨h60.1, h60.2.1, h60.2.2.2.2.1⟩, ⟨h128.1, h128.2.1, h128.2.2.2.2.1⟩, ?_⟩")
    L.append("  intro rho' d12' d21' hr hd1 hd2")
    L.append("  exact monotone_tail_cutoff_preserves_small_gain budgetAA128.scaleD budgetAA128.mFinNum")
    L.append("    budgetAA128.rhoTailNum rho' budgetAA128.d12Num d12' budgetAA128.d21Num d21' budgetAA128.mTotalNum")
    L.append("    hr hd1 hd2 (by decide)")
    L.append("")
    L.append("end VerifiedCAP")
    L.append("")
    return "\n".join(L)


def run_phase_aa3():
    print("\n=== Phase AA3: Exact-TLM 160-Mode Multiscale Galerkin + VerifiedCAP Codegen ===", flush=True)
    src32 = np.load(CKPT_DIR / "aa1_q90_best32.npz")
    wh32 = src32["wh"]
    S32 = float(src32["S_star"])
    src48 = np.load(CKPT_DIR / "aa1_q90_best48.npz")
    wh48 = src48["wh48"]
    S48 = float(src48["S48"])
    aa1c_rep = json.load(open(CKPT_DIR / "aa1c_report.json"))
    rel_pde_48 = float(aa1c_rep["aa1c_48_direct_polish"]["rel_PDE_L2"])
    e_leray_48 = float(aa1c_rep["aa1c_48_direct_polish"]["E_leray_W"])

    drv32 = FastComovingR3Driver(N=32, nu_tilde=NU_TILDE, k_max=5.8)
    s32 = drv32.solver
    wh0_c = s32.proj_div0(wh32)
    configs = [
        (16, 1.50, 5, True, "certAA16"),
        (32, 1.50, None, False, "empAA32"),
        (60, 2.05, None, True, "certAA60"),
        (128, 2.50, 33, True, "certAA128"),
        (156, 2.50, None, False, "empAA156"),
    ]
    subs = {d_t: OrthonormalComovingVorticitySubspace(s32, k_gal=kg, max_pairs=mp_v) for d_t, kg, mp_v, _, _ in configs}
    sub16, sub156 = subs[16], subs[156]
    m_dim = sub156.dim
    assert m_dim == 160, f"Expected 160 raw modes, got {m_dim}"

    cache_p = CKPT_DIR / "aa3_shared_galerkin160.npz"
    if cache_p.exists() and abs(float(np.load(cache_p)["S_star"]) - S32) < 1e-12:
        zc = np.load(cache_p)
        M_raw = zc["M_raw"]
        G_raw_150, G_raw_205, G_raw_250 = zc["G_raw_150"], zc["G_raw_205"], zc["G_raw_250"]
        print(f"  [Cache Hit] {cache_p}", flush=True)
    else:
        t_j = time.time()
        P16, G16 = compute_gauge_basis(s32, sub16, wh0_c)
        B = np.eye(m_dim, dtype=np.float64)
        B[:20, :20] = np.column_stack([P16, G16])
        # Cache forward state once for exact C/OpenMP tangent-linear propagation!
        _ = drv32.evolve_c(wh0_c, S32, 14, save_cache=1)
        mult_grid = np.ones((1, 32, 32, 17), dtype=np.float64)
        mult_grid[..., 1:16] = 2.0
        tail_ix, tail_iy, tail_iz = np.where((s32.K2 > 1.50 ** 2) & (s32.dealias > 0.5))
        k2_tail = s32.K2[tail_ix, tail_iy, tail_iz]
        w_tail = mult_grid[0, tail_ix, tail_iy, tail_iz] / float(32 ** 6)

        J_probe = np.empty((m_dim, m_dim), dtype=np.float64)
        tail_mat = np.empty((m_dim, 3 * len(tail_ix)), dtype=np.complex128)
        for r in range(m_dim):
            dwh_in = drv32.chi_filter_wh(sub156.coeffs_to_wh(B[:, r]))
            dwh_end = drv32.tlm_c(dwh_in, S32, 14)
            diff_wh = drv32.apply_RQ_hat(dwh_end, "Q_bridge90", Q_BRIDGE_90)
            J_probe[:, r] = sub156.wh_to_coeffs(diff_wh)
            tail_mat[r, :] = diff_wh[:, tail_ix, tail_iy, tail_iz].reshape(-1)
            if (r + 1) % 32 == 0 or r + 1 == m_dim:
                print(f"    [TLM probe {r+1:3d}/{m_dim}] elapsed={time.time()-t_j:.1f}s", flush=True)
        M_raw = J_probe @ B.T
        w3 = np.tile(w_tail, 3)
        grams = {}
        for gname, kcut in [("G_raw_150", 1.50), ("G_raw_205", 2.05), ("G_raw_250", 2.50)]:
            mk = np.tile(k2_tail > kcut ** 2, 3)
            Tw = tail_mat[:, mk]
            G_probe = (np.conj(Tw) @ (Tw * w3[mk][None, :]).T).real
            grams[gname] = B @ G_probe @ B.T
        G_raw_150, G_raw_205, G_raw_250 = grams["G_raw_150"], grams["G_raw_205"], grams["G_raw_250"]
        np.savez_compressed(cache_p, S_star=S32, M_raw=M_raw, **grams)
        print(f"  [Cache Saved] {cache_p} in {time.time()-t_j:.1f}s", flush=True)

    rows, matrices = [], {}
    for d_target, k_gal, max_p, is_cert, tag in configs:
        sub = subs[d_target]
        m_d = sub.dim
        P_gauge, _ = compute_gauge_basis(s32, sub, wh0_c)
        d_gauge = P_gauge.shape[1]
        assert d_gauge == d_target
        L11 = P_gauge.T @ M_raw[:m_d, :m_d] @ P_gauge
        P_pad = np.zeros((m_dim, d_gauge), dtype=np.float64)
        P_pad[:m_d, :] = P_gauge
        d21_205 = float(np.sqrt(max(float(np.max(np.einsum("ij,ik,kj->j", P_pad, G_raw_205, P_pad))), 0.0)))
        G_k = G_raw_150 if abs(k_gal - 1.50) < 1e-9 else (G_raw_205 if abs(k_gal - 2.05) < 1e-9 else G_raw_250)
        d21_k = float(np.sqrt(max(float(np.max(np.einsum("ij,ik,kj->j", P_pad, G_k, P_pad))), 0.0)))
        A_real = np.eye(d_gauge, dtype=np.float64) - L11
        U_real = np.linalg.inv(A_real)
        svd_s = fast_certify_svd_133bit(A_real)
        rows.append({
            "tag": tag,
            "d_raw": int(m_d),
            "d_gauge": int(d_gauge),
            "k_gal": float(k_gal),
            "lean_kernel_certified": bool(is_cert),
            "sigma_min_mp": svd_s["sigma_min_mp"],
            "sigma_max_mp": svd_s["sigma_max_mp"],
            "M_fin_svd_mp": svd_s["M_fin_svd_mp"],
            "singular_values": svd_s["singular_values"],
            "d21_max_above_205": d21_205,
            "d21_max_above_kgal": d21_k,
        })
        matrices[d_gauge] = (A_real, U_real, svd_s)
        print(f"  [AA3 d={d_gauge:3d}] sigma_min={svd_s['sigma_min_mp']:.6f} | M_fin_SVD={svd_s['M_fin_svd_mp']:.6f} | d21(kgal)={d21_k:.5f}", flush=True)
    drv32.close()

    # 48^3 strain, tail contraction, couplings & K_quad (for honest Stage AA Schur-Neumann budgets):
    drv48 = FastComovingR3Driver(N=48, nu_tilde=NU_TILDE, k_max=5.8)
    s48 = drv48.solver
    w0_48 = irfftn(wh48, s=s48.s3, axes=(1, 2, 3), workers=2)
    u0_48 = s48.bs_r3_sym(w0_48)
    uh0_48 = rfftn(u0_48, s=s48.s3, axes=(1, 2, 3), workers=2) * s48.dealias
    grad_u = irfftn((1j * s48.K_vec[:, None, ...] * uh0_48[None, :, ...]).reshape(9, 48, 48, 25), s=s48.s3, axes=(1, 2, 3), workers=2).reshape(3, 3, 48, 48, 48)
    S_sym = 0.5 * (grad_u + np.swapaxes(grad_u, 0, 1))
    lam_strain = float(np.max(np.linalg.eigvalsh(np.moveaxis(S_sym, (0, 1), (-2, -1)).reshape(-1, 3, 3))[:, -1]))
    nsteps48 = 18

    def _poinc48(wh_in):
        return drv48.apply_RQ_hat(drv48.evolve_c(wh_in, S48, nsteps48, save_cache=0), "Q_bridge90", Q_BRIDGE_90)

    wh_base48 = _poinc48(wh48)
    rng = np.random.default_rng(2028)
    low_m = (s48.K2 > 0.0) & (s48.K2 <= 1.50 ** 2) & (s48.dealias > 0.5)
    K_grid = [3.0, 4.5, 6.0, 8.5, 11.5]
    eps_t = 1e-5
    low_probes = []
    for _ in range(2):
        lh = s48.proj_div0(rfftn(rng.standard_normal((3, 48, 48, 48)) * s48.chi_compact[None, ...], s=s48.s3, axes=(1, 2, 3), workers=2) * low_m[None, ...])
        lh /= math.sqrt(max(s48._ip_hat(lh, lh), 1e-30))
        low_probes.append((_poinc48(wh48 + eps_t * lh) - wh_base48) / eps_t)
    d12_emp, d21_emp = [], []
    for Kv in K_grid:
        tail_m = (s48.K2 >= Kv ** 2) & (s48.dealias > 0.5)
        shell_m = (s48.K2 >= Kv ** 2) & (s48.K2 <= (Kv + 1.8) ** 2) & (s48.dealias > 0.5)
        d12_l = []
        for _ in range(2):
            ph = s48.proj_div0(rfftn(rng.standard_normal((3, 48, 48, 48)) * s48.chi_compact[None, ...], s=s48.s3, axes=(1, 2, 3), workers=2) * shell_m[None, ...])
            ph /= math.sqrt(max(s48._ip_hat(ph, ph), 1e-30))
            df = (_poinc48(wh48 + eps_t * ph) - wh_base48) / eps_t
            d12_l.append(math.sqrt(max(s48._ip_hat(df * low_m[None, ...], df * low_m[None, ...]), 0.0)))
        d12_emp.append(float(max(d12_l)))
        d21_emp.append(float(max(math.sqrt(max(s48._ip_hat(lp * tail_m[None, ...], lp * tail_m[None, ...]), 0.0)) for lp in low_probes)))
    nw0_48 = math.sqrt(max(s48._ip_hat(wh48, wh48), 1e-30))
    kq_list = []
    for _ in range(2):
        vh = s48.proj_div0(rfftn(rng.standard_normal((3, 48, 48, 48)) * s48.chi_compact[None, ...], s=s48.s3, axes=(1, 2, 3), workers=2) * low_m[None, ...])
        vh /= math.sqrt(max(s48._ip_hat(vh, vh), 1e-30))
        sec = _poinc48(wh48 + 0.05 * vh) + _poinc48(wh48 - 0.05 * vh) - 2.0 * wh_base48
        kq_list.append(float((math.sqrt(max(s48._ip_hat(sec, sec), 0.0)) * nw0_48) / (0.05 ** 2)))
    K_quad = float(max(kq_list))
    drv48.close()

    K_arr = np.array(K_grid)
    d12_arr, d21_arr = np.maximum(np.array(d12_emp), 1e-8), np.maximum(np.array(d21_emp), 1e-8)
    a12 = max(-float(np.polyfit(K_arr, np.log(d12_arr), 1)[0]), 0.18)
    a21 = max(-float(np.polyfit(K_arr, np.log(d21_arr), 1)[0]), 0.18)
    C12 = 1.25 * float(np.max(d12_arr * np.exp(a12 * K_arr)))
    C21 = 1.25 * float(np.max(d21_arr * np.exp(a21 * K_arr)))
    K_cert = int(math.ceil(math.sqrt(max(0.0, (lam_strain - 0.25) / NU_TILDE)))) + 12
    rho_gron = float(iv.exp(-(iv.mpf("0.25") + iv.mpf(str(NU_TILDE)) * iv.mpf(K_cert) ** 2 - iv.mpf(f"{lam_strain:.16g}")) * iv.mpf(f"{S48:.16g}")).b)
    M_tail = 1.0 / (1.0 - rho_gron)
    d12_k = C12 * math.exp(-a12 * K_cert)
    d21_k = C21 * math.exp(-a21 * K_cert)

    spec_params = {16: (16, 12, 16), 60: (14, 12, 30), 128: (14, 12, 32)}
    certs = {}
    for d_c, (qb, pb, csize) in spec_params.items():
        A_r, U_r, _ = matrices[d_c]
        c = build_kronecker_cert(f"NS_StageAA_{d_c}DOF_Qbridge90", A_r, U_r, csize, q_bits=qb, p_bits=pb)
        certs[d_c] = c
        print(f"  [AA3 Kronecker d={d_c:3d}] slotW={c['slotBitsW']} scaleS={c['scaleBitsS']} rFrob/scale={c['rFrobBound']/c['scale']:.2e} M_fin_Schur={c['M_fin_bezout_schur']:.4f}", flush=True)
    chol16 = build_cholesky_cert_16(certs[16]["U_int"], certs[16]["A_int"], certs[16])
    print(f"  [AA3 Cholesky 16] mu={chol16['mu']} deltaInf={chol16['deltaInf']} M_fin_chol={chol16['M_fin_chol']:.6f}", flush=True)

    # Use strict rel_PDE_L2 (larger/more conservative than E_leray_W) for honest gap budgets:
    scale_D = 100_000_000
    budgets = {
        16: make_schur_budget(16, K_cert, chol16["M_fin_chol"], M_tail, d12_k, d21_k, K_quad, rel_pde_48, scale_D),
        60: make_schur_budget(60, K_cert, certs[60]["M_fin_bezout_schur"], M_tail, d12_k, d21_k, K_quad, rel_pde_48, scale_D),
        128: make_schur_budget(128, K_cert, certs[128]["M_fin_bezout_schur"], M_tail, d12_k, d21_k, K_quad, rel_pde_48, scale_D),
    }
    for d_c in [16, 60, 128]:
        b = budgets[d_c]
        print(f"  [AA3 Budget d={d_c:3d}] M_total={b['M_total_float']:.4f} | eta_lo={b['eta_cert_lo_float']:.4e} | gap={rel_pde_48/b['eta_cert_lo_float']:,.1f}x", flush=True)

    lean_text = emit_lean_stage_aa_file(certs, chol16, budgets, rel_pde_48)
    LEAN_CERT_PATH.write_text(lean_text)
    print(f"  [Lean Emitted] {LEAN_CERT_PATH} ({len(lean_text):,} bytes)", flush=True)

    cert_json = {
        "stage": "AA",
        "version": "v11.0.0",
        "nu_tilde": NU_TILDE,
        "S_star_32": S32,
        "S_star_48": S48,
        "rel_PDE_L2_48": rel_pde_48,
        "E_leray_W_48": e_leray_48,
        "lam_strain_48": lam_strain,
        "K_quad_48": K_quad,
        "K_cert": K_cert,
        "rho_tail_gronwall": rho_gron,
        "M_tail_gronwall": M_tail,
        "d12_at_K_cert": d12_k,
        "d21_at_K_cert": d21_k,
        "multiscale_sweep": rows,
        "kronecker_certs_summary": {
            str(d_c): {k: v for k, v in certs[d_c].items() if k not in ("u_chunks", "a_chunks", "U_int", "A_int")}
            for d_c in [16, 60, 128]
        },
        "cholesky_16_summary": {k: v for k, v in chol16.items() if k not in ("uRows", "aRows", "cRows")},
        "schur_budgets": {str(d_c): budgets[d_c] for d_c in [16, 60, 128]},
    }
    sha = hashlib.sha256(json.dumps(cert_json, sort_keys=True).encode()).hexdigest()
    cert_json["sha256_fingerprint"] = sha
    with open(OUT_DIR / "stage_aa_bezout_certificate.json", "w") as f:
        json.dump(cert_json, f, indent=2)

    # Assemble master stage_aa_report.json:
    aa1a = json.load(open(CKPT_DIR / "aa1a_report.json"))
    aa1b = json.load(open(CKPT_DIR / "aa1b_report.json")) if (CKPT_DIR / "aa1b_report.json").exists() else None
    aa1c = json.load(open(CKPT_DIR / "aa1c_report.json"))
    aa2 = json.load(open(CKPT_DIR / "aa2_openai_anisotropic.json"))
    master = {
        "stage": "AA",
        "version": "v11.0.0",
        "z_baseline_ref": {
            "rel_PDE_L2_32": 0.2618536107776189,
            "E_leray_W_32": 0.24627268521405474,
            "rel_PDE_L2_48": 0.3592808087148369,
            "E_leray_W_48": 0.35155730060383994,
            "rel_PDE_L2_64": 0.4163311462539894,
            "eta_kantorovich_16": 0.001679580578479908,
            "gap_factor_48": 213.91102833542013,
        },
        "aa1_unforced_jfnk": {
            "nu004_32": aa1a["aa1a_q90_nu004"],
            "nu002_32": aa1b["aa1b_q90_nu002"] if aa1b else None,
            "polish_48": aa1c["aa1c_48_direct_polish"],
            "transfer_48_nu002": aa1c["aa1c_48_nu002_transfer"],
            "independent_64_128": aa1c["aa1c_64_128_independent"],
            "six_period_48cubed_cascade": aa1c["six_period_48cubed_cascade"],
        },
        "aa2_openai_lei_ren_audit": {
            "max_divergence_relative": aa2["max_divergence_relative"],
            "scaling_summary": [
                {k: r[k] for k in ("h", "theory_beta_z", "measured_beta_z", "theory_visc_aniso_exp", "measured_visc_aniso_exp", "finite_energy_regime")}
                for r in aa2["anisotropic_energy_scaling"]
            ],
            "cancellation_and_power": aa2["annular_cancellation_and_power_audit"],
            "free_unforced_evolution": aa2["free_unforced_evolution_f_zero"],
        },
        "aa3_verified_cap": {
            "sha256_fingerprint": sha,
            "M_fin_chol_16": chol16["M_fin_chol"],
            "M_fin_bezout_60": certs[60]["M_fin_bezout_schur"],
            "M_fin_bezout_128": certs[128]["M_fin_bezout_schur"],
            "eta_lo_16": budgets[16]["eta_cert_lo_float"],
            "gap_factor_16_vs_48_rel_PDE": rel_pde_48 / budgets[16]["eta_cert_lo_float"],
            "eta_lo_60": budgets[60]["eta_cert_lo_float"],
            "eta_lo_128": budgets[128]["eta_cert_lo_float"],
        },
    }
    with open(OUT_DIR / "stage_aa_report.json", "w") as f:
        json.dump(master, f, indent=2)
    return cert_json


def run_phase_plot():
    print("\n=== Phase Plot: Generating AA_openai_anisotropic_jfnk_and_cap.png ===", flush=True)
    aa1a = json.load(open(CKPT_DIR / "aa1a_report.json"))
    aa1c = json.load(open(CKPT_DIR / "aa1c_report.json"))
    aa2 = json.load(open(CKPT_DIR / "aa2_openai_anisotropic.json"))
    cert = json.load(open(OUT_DIR / "stage_aa_bezout_certificate.json"))
    z_rep = json.load(open(OUT_DIR / "stage_z_report.json"))

    fig, axes = plt.subplots(2, 2, figsize=(14.0, 10.2), dpi=160)
    fig.patch.set_facecolor("#0b1020")
    for ax in axes.ravel():
        ax.set_facecolor("#121a30")
        ax.tick_params(colors="#dbe7ff", labelsize=9.2)
        for sp in ax.spines.values():
            sp.set_color("#334776")

    # Panel A: Unforced Q_bridge90 (f == 0) progress from Stage R -> Stage Z -> Stage AA
    ax = axes[0, 0]
    ev = [r["eval"] for r in aa1a["lbfgs_trace"]]
    rp_phys = [r["rel_PDE_phys"] for r in aa1a["lbfgs_trace"]]
    ew_tr = [r["E_leray_W"] for r in aa1a["lbfgs_trace"]]
    ax.plot(ev, rp_phys, color="#38bdf8", lw=2.2, label="AA1a rel_PDE_L2 trace (Sobolev L-BFGS, ν=0.004)")
    ax.plot(ev, ew_tr, color="#10b981", lw=2.0, linestyle="--", label="AA1a E_Leray(W) trace (ν=0.004)")
    aa1a_fin = aa1a["aa1a_q90_nu004"]
    x_fin = max(ev) + 20
    ax.scatter([x_fin], [aa1a_fin["rel_PDE_L2"]], color="#38bdf8", marker="*", s=140, edgecolors="#f8fafc", zorder=6,
               label=f"AA1a Champion (32³) rel={aa1a_fin['rel_PDE_L2']:.4f}")
    ax.scatter([x_fin], [aa1a_fin["E_leray_W"]], color="#10b981", marker="*", s=140, edgecolors="#f8fafc", zorder=6,
               label=f"AA1a Champion (32³) E_W={aa1a_fin['E_leray_W']:.4f}")
    aa1b_p = CKPT_DIR / "aa1b_report.json"
    if aa1b_p.exists():
        aa1b_fin = json.load(open(aa1b_p))["aa1b_q90_nu002"]
        ax.axhline(aa1b_fin["E_leray_W"], color="#2dd4bf", ls=":", lw=1.6,
                   label=f"AA1b (ν=0.002, 32³) E_W={aa1b_fin['E_leray_W']:.4f}")
    ax.axhline(z_rep["z1_full_dim_jfnk_breakthrough"]["stage_z1_rel_PDE_L2"], color="#f59e0b", ls=":", lw=1.8,
               label=f"Stage Z v10 (32³) rel_PDE={z_rep['z1_full_dim_jfnk_breakthrough']['stage_z1_rel_PDE_L2']:.4f}")
    ax.axhline(aa1c["aa1c_48_direct_polish"]["rel_PDE_L2"], color="#a855f7", ls="-.", lw=1.7,
               label=f"AA1c (48³/96³) rel_PDE={aa1c['aa1c_48_direct_polish']['rel_PDE_L2']:.4f}")
    ax.axhline(aa1c["aa1c_64_128_independent"]["rel_PDE_L2"], color="#f43f5e", ls="--", lw=1.4,
               label=f"AA1c (64³/128³) rel_PDE={aa1c['aa1c_64_128_independent']['rel_PDE_L2']:.4f}")
    ax.set_ylim(0.15, 0.80)
    ax.set_xlabel("Exact-Adjoint Evaluation Count (N = 32, f ≡ 0)", color="#e2e8f0", fontsize=9.8)
    ax.set_ylabel("Dimensionless Co-Moving Residual", color="#e2e8f0", fontsize=9.8)
    ax.set_title("A. Unforced Q_bridge90 (f ≡ 0) Sobolev-Preconditioned JFNK", color="#f8fafc", fontsize=10.8, fontweight="bold")
    ax.legend(facecolor="#0f172a", edgecolor="#334776", labelcolor="#f1f5f9", fontsize=7.0, loc="upper right")
    ax.grid(True, color="#26365c", ls="--", alpha=0.55)

    # Panel B: OpenAI / Lei-Ren Anisotropic Scaling Exponents
    ax = axes[0, 1]
    hs = [r["h"] for r in aa2["anisotropic_energy_scaling"]]
    bz_m = [r["measured_beta_z"] for r in aa2["anisotropic_energy_scaling"]]
    bz_t = [r["theory_beta_z"] for r in aa2["anisotropic_energy_scaling"]]
    va_m = [r["measured_visc_aniso_exp"] for r in aa2["anisotropic_energy_scaling"]]
    va_t = [r["theory_visc_aniso_exp"] for r in aa2["anisotropic_energy_scaling"]]
    ax.plot(hs, bz_t, "-", color="#38bdf8", lw=2.0, label="Theory: β_z = 1/2 - 3h")
    ax.scatter(hs, bz_m, color="#38bdf8", edgecolor="#f8fafc", s=65, zorder=5, label="Measured E_{K,z}(τ) exponent (exact R³)")
    ax.plot(hs, va_t, "--", color="#f59e0b", lw=2.0, label="Theory: viscous ratio ~ τ^{2h}")
    ax.scatter(hs, va_m, color="#f59e0b", marker="s", edgecolor="#f8fafc", s=55, zorder=5, label="Measured ||∂_zz u||/||Δ_⊥ u|| exponent")
    ax.axhline(0.0, color="#ef4444", ls=":", lw=1.4)
    ax.axvline(1.0 / 6.0, color="#ef4444", ls="--", lw=1.5, label="Energy cliff h = 1/6 (a = 1/3)")
    ax.set_xlabel("Anisotropy Parameter h  (a = 2h, ℓ_z ~ τ^{1/2-h})", color="#e2e8f0", fontsize=9.8)
    ax.set_ylabel("Log-Log Scaling Exponent vs τ", color="#e2e8f0", fontsize=9.8)
    ax.set_title("B. OpenAI / Lei–Ren Anisotropic Core Scaling on Exact R³", color="#f8fafc", fontsize=10.8, fontweight="bold")
    ax.legend(facecolor="#0f172a", edgecolor="#334776", labelcolor="#f1f5f9", fontsize=7.8, loc="center left")
    ax.grid(True, color="#26365c", ls="--", alpha=0.55)

    # Panel C: Forced Annular Cancellation vs Unforced f == 0 Honesty Audit
    ax = axes[1, 0]
    cr = aa2["annular_cancellation_and_power_audit"]
    h_labels = [f"h={r['h']:.2f}" for r in cr] + ["Q90\n(f≡0)"]
    xp = np.arange(len(h_labels))
    p_core = [r["core_only"]["power_over_visc_diss"] for r in cr] + [0.0]
    p_ann = [r["core_plus_annular"]["power_over_visc_diss"] for r in cr] + [0.0]
    w = 0.34
    b1 = ax.bar(xp - w / 2, p_core, width=w, color="#f43f5e", edgecolor="#f8fafc", label="Forced core only |<f,u>|/(ν‖∇u‖²)")
    b2 = ax.bar(xp + w / 2, p_ann, width=w, color="#f59e0b", edgecolor="#f8fafc", label="Forced core + annular (m=2,4)")
    for b, r in zip(b2[:-1], cr):
        ax.text(b.get_x() + b.get_width() / 2, b.get_height() + 0.03 * max(p_core),
                f"{r['R_omega_reduction_factor']:.2f}×\n‖R_ω‖↓", ha="center", va="bottom", color="#fef08a", fontsize=7.4)
    ax.text(xp[-1], 0.03 * max(p_core), "0.00×\n(exact f≡0)", ha="center", va="bottom", color="#6ee7b7", fontsize=7.8, fontweight="bold")
    ax.set_ylim(0.0, max(p_core) * 1.24)
    ax.set_xticks(xp)
    ax.set_xticklabels(h_labels, color="#e2e8f0")
    ax.set_ylabel("Power Injection / Viscous Dissipation", color="#e2e8f0", fontsize=9.8)
    ax.set_title("C. Forced Manufactured-Residual Audit vs Unforced Q_bridge90", color="#f8fafc", fontsize=10.8, fontweight="bold")
    ax.legend(facecolor="#0f172a", edgecolor="#334776", labelcolor="#f1f5f9", fontsize=7.8, loc="upper right")
    ax.grid(axis="y", color="#26365c", ls="--", alpha=0.55)

    # Panel D: VerifiedCAP v11.0.0 Multiscale Resolvent Bounds + Honest Gap Audit
    ax = axes[1, 1]
    rows = cert["multiscale_sweep"]
    dims = [r["d_gauge"] for r in rows]
    m_svd = [r["M_fin_svd_mp"] for r in rows]
    cdims = [16, 60, 128]
    m_bez = [cert["kronecker_certs_summary"][str(d)]["M_fin_bezout_schur"] for d in cdims]
    m_chol = cert["cholesky_16_summary"]["M_fin_chol"]
    ax.plot(dims, m_svd, "-o", color="#38bdf8", lw=2.3, ms=7, label="133-bit Weyl SVD M_fin(d) = 1/σ_min")
    ax.plot(cdims, m_bez, "--s", color="#f59e0b", lw=2.0, ms=7, label="Lean 4 Kronecker Bezout Upper Bound")
    ax.scatter([16], [m_chol], color="#10b981", marker="*", s=220, edgecolors="#f8fafc", zorder=6,
               label=f"16-DOF Cholesky + Bezout ({m_chol:.4f})")
    for d_v, y_v in zip(dims, m_svd):
        ax.annotate(f"{y_v:.3f}", (d_v, y_v), textcoords="offset points", xytext=(0, -13), ha="center", color="#7dd3fc", fontsize=8.0)
    eta16 = cert["schur_budgets"]["16"]["eta_cert_lo_float"]
    rp48 = cert["rel_PDE_L2_48"]
    ax.text(
        0.97, 0.06,
        f"Honest 16-DOF Kantorovich Margin:\nη_cert_lo = {eta16:.2e}\n48³ rel_PDE = {rp48:.4f} ({rp48/eta16:,.1f}× gap)",
        transform=ax.transAxes, ha="right", va="bottom", color="#fde68a", fontsize=8.0,
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#0f172a", edgecolor="#f59e0b", alpha=0.92),
    )
    ax.set_xticks(dims)
    ax.set_xlabel("Gauge-Fixed Galerkin Dimension d_gauge", color="#e2e8f0", fontsize=9.8)
    ax.set_ylabel("Finite Resolvent Bound M_fin", color="#e2e8f0", fontsize=9.8)
    ax.set_title("D. VerifiedCAP v11.0.0 Multiscale Bezout Bounds (16–156 DOFs)", color="#f8fafc", fontsize=10.8, fontweight="bold")
    ax.legend(facecolor="#0f172a", edgecolor="#334776", labelcolor="#f1f5f9", fontsize=7.8, loc="upper left")
    ax.grid(True, color="#26365c", ls="--", alpha=0.55)

    fig.suptitle(
        "Stage AA (v11.0.0): Unforced R³ JFNK × OpenAI/Lei–Ren Anisotropic Audit × Pure Lean 4.36.0 VerifiedCAP",
        color="#f8fafc", fontsize=11.8, fontweight="bold", y=0.985,
    )
    fig.tight_layout(rect=[0, 0, 1, 0.965])
    out_png = OUT_DIR / "AA_openai_anisotropic_jfnk_and_cap.png"
    fig.savefig(out_png, facecolor=fig.get_facecolor())
    plt.close(fig)
    print(f"  [Saved] {out_png}", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--phase", default="all", choices=["aa1a", "aa1b", "aa1c", "aa2", "aa3", "plot", "all"])
    args = parser.parse_args()
    if args.phase in ("aa1a", "all"):
        run_phase_aa1a()
    if args.phase in ("aa1b", "all"):
        run_phase_aa1b()
    if args.phase in ("aa1c", "all"):
        run_phase_aa1c()
    if args.phase in ("aa2", "all"):
        run_phase_aa2()
    if args.phase in ("aa3", "all"):
        run_phase_aa3()
    if args.phase in ("plot", "all"):
        run_phase_plot()


if __name__ == "__main__":
    main()
