"""
Track 4 (Open-Space R^3, f == 0) — Biot-Savart Mollification Sweep & Stability Study.
=====================================================================================
Author: Mus'ab Banat (Independent Researcher, ORCID 0000-0001-9132-3849)

New standalone script (does NOT modify any existing Stage Z / Stage AA / Lean file).
Investigates why unpolished 32^3 -> 48^3 transfer jumped to rel_PDE_L2 = 0.6916 (nu=0.004)
and 0.7289 (nu=0.002) in v12.0.0 when using grid-locked Gaussian radius eps_g = 1.15 * h.

Tests:
  1. Controlled Biot-Savart kernel error ||u_32 - u_48|| / ||u_48|| and ||u_48 - u_64|| / ||u_64||
     for:
       - gauss2_h   : 2nd-order Gaussian, grid-locked eps_g = c * h  (c in {1.15, 0.80, 0.55, 0.35})
       - gauss2_abs : 2nd-order Gaussian, grid-independent fixed eps_g = eps_phys (in {0.10, 0.14, 0.18, 0.22})
       - bm4_h      : 4th-order Beale-Majda (vanishing 2nd moment), eps_g = c * h (c in {1.15, 0.80})
       - bm4_abs    : 4th-order Beale-Majda, grid-independent fixed eps_g = eps_phys (in {0.12, 0.16, 0.20})
  2. Controlled Sobolev-JFNK optimizations on 32^3/64^3 (nu=0.004 and nu=0.002) starting from
     the committed `out/stage_r_comoving_best32.npz` seed, measuring unpolished transfer to
     48^3/96^3 and 64^3/128^3.

Outputs:
  - ns_relay_lab/out/track4_r3/mollification_sweep.json
  - temporary .npz checkpoints kept under /tmp/track4_r3/ (never committed)
"""
import argparse
import hashlib
import json
import math
import os
import sys
import time
from pathlib import Path

import numpy as np
from scipy.fft import irfftn, rfftn
from scipy.optimize import minimize
from scipy.special import erf

ROOT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT_DIR))

from stage_r_comoving_leray_r3_solver import NU_TILDE, OUT, Q_BRIDGE_90
from stage_z_comoving_r3_jfnk import FastComovingR3Driver, _LIB, measure_state_metrics

OUT_DIR = Path(OUT) / "track4_r3"
OUT_DIR.mkdir(parents=True, exist_ok=True)
TMP_DIR = Path("/tmp/track4_r3")
TMP_DIR.mkdir(parents=True, exist_ok=True)


def compute_custom_kh_bs(N, h, mode="gauss2_h", param=1.15):
    """
    Build open-space R^3 Hockney-Eastwood Biot-Savart kernel Kh_BS on (2N)^3.
    mode:
      - 'gauss2_h'   : 2nd-order Gaussian, eps_g = param * h
      - 'gauss2_abs' : 2nd-order Gaussian, eps_g = param (fixed physical radius)
      - 'bm4_h'      : 4th-order Beale-Majda, eps_g = param * h
      - 'bm4_abs'    : 4th-order Beale-Majda, eps_g = param (fixed physical radius)
    """
    M = 2 * N
    m_idx = np.arange(M)
    m_signed = np.where(m_idx < N, m_idx, m_idx - M)
    rx1d = m_signed * h
    RX, RY, RZ = np.meshgrid(rx1d, rx1d, rx1d, indexing="ij")
    R_dist = np.sqrt(RX ** 2 + RY ** 2 + RZ ** 2)
    R_safe = np.where(R_dist < 1e-14, 1.0, R_dist)

    if mode == "gauss2_h":
        eps_g = param * h
        order = 2
    elif mode == "gauss2_abs":
        eps_g = param
        order = 2
    elif mode == "bm4_h":
        eps_g = param * h
        order = 4
    elif mode == "bm4_abs":
        eps_g = param
        order = 4
    else:
        raise ValueError(f"Unknown kernel mode: {mode}")

    rho = R_safe / eps_g
    if order == 2:
        mass = erf(rho / math.sqrt(2.0)) - math.sqrt(2.0 / math.pi) * rho * np.exp(-0.5 * rho * rho)
    else:
        # 4th-order Beale-Majda blob: zeta_4(r) = (5/2 - rho^2/2) * zeta_2(r)
        # Fourier transform: (1 + 0.5*eps^2*k^2) * exp(-0.5*eps^2*k^2) = 1 - O(eps^4 k^4)
        mass = erf(rho / math.sqrt(2.0)) + math.sqrt(2.0 / math.pi) * rho * (0.5 * rho * rho - 1.0) * np.exp(-0.5 * rho * rho)

    shape_fac = mass / (4.0 * math.pi * (R_safe ** 3))
    shape_fac = np.where(R_dist < 1e-14, 0.0, shape_fac)
    nyq_mask = (
        (m_signed[:, None, None] != -N)
        & (m_signed[None, :, None] != -N)
        & (m_signed[None, None, :] != -N)
    )
    shape_fac *= nyq_mask * (h ** 3)
    K_bs = np.stack([-RX * shape_fac, -RY * shape_fac, -RZ * shape_fac], axis=0)
    Kh_BS = rfftn(K_bs, s=(M, M, M), axes=(1, 2, 3), workers=-1)
    return Kh_BS, float(eps_g)


def make_driver_with_kernel(N, nu_tilde, k_max, mode="gauss2_h", param=1.15):
    drv = FastComovingR3Driver(N=N, nu_tilde=nu_tilde, k_max=k_max)
    s = drv.solver
    Kh_BS, eps_g = compute_custom_kh_bs(N, s.h, mode=mode, param=param)
    s.Kh_BS = Kh_BS
    _LIB.r3_plan_free(drv.plan)
    drv.plan = _LIB.r3_plan_create(
        N, float(nu_tilde),
        np.ascontiguousarray(s.chi_compact),
        np.ascontiguousarray(s.c_diag),
        np.ascontiguousarray(s.b_zoom),
        np.ascontiguousarray(s.dealias),
        np.ascontiguousarray(s.KX),
        np.ascontiguousarray(s.KY),
        np.ascontiguousarray(s.KZ),
        np.ascontiguousarray(s.K2),
        np.ascontiguousarray(s.K2_safe),
        np.ascontiguousarray(s.Kh_BS.real),
        np.ascontiguousarray(s.Kh_BS.imag),
    )
    return drv, eps_g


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


def restrict_phys_to_grid(u_hi, N_lo, s_lo):
    """Exact spectral restriction from N_hi to N_lo for apples-to-apples velocity comparison."""
    uh_hi = rfftn(u_hi, axes=(1, 2, 3), workers=2)
    N_hi = u_hi.shape[1]
    h_lo = N_lo // 2
    uh_lo = np.zeros((3, N_lo, N_lo, h_lo + 1), dtype=np.complex128)
    scale = (float(N_lo) / float(N_hi)) ** 3
    uh_lo[:, :h_lo, :h_lo, :h_lo] = uh_hi[:, :h_lo, :h_lo, :h_lo] * scale
    uh_lo[:, :h_lo, -h_lo + 1:, :h_lo] = uh_hi[:, :h_lo, -h_lo + 1:, :h_lo] * scale
    uh_lo[:, -h_lo + 1:, :h_lo, :h_lo] = uh_hi[:, -h_lo + 1:, :h_lo, :h_lo] * scale
    uh_lo[:, -h_lo + 1:, -h_lo + 1:, :h_lo] = uh_hi[:, -h_lo + 1:, -h_lo + 1:, :h_lo] * scale
    return irfftn(uh_lo, s=s_lo.s3, axes=(1, 2, 3), workers=2)


def clean_metrics(m):
    return {k: float(v) if isinstance(v, (np.floating, float)) else v
            for k, v in m.items() if k not in ("wh0", "w0", "Rw", "alpha")}


def sobolev_lbfgs_optimize(drv, wh_init, S_init, nsteps=14, maxfun=70, c_sob=2.5,
                           a_core_min=3.2, loc_min=0.40, s_bounds=(0.65, 1.80), label=""):
    s = drv.solver
    k2_4 = np.repeat(drv.k2_modes, 4)
    w_pre = 1.0 / np.sqrt(1.0 + c_sob * s.nu_tilde * k2_4)
    alpha0 = drv.wh_to_coeffs(wh_init)
    z0 = np.concatenate([alpha0 / w_pre, [float(S_init)]])
    best = [1e9, np.concatenate([alpha0, [float(S_init)]])]
    cnt = [0]
    t0 = time.time()

    def _fg(x_z):
        cnt[0] += 1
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
            Rw_p = s.apply_RQ(w_end_p, "Q_bridge90", Q_BRIDGE_90) * s.chi_compact[None, ...]
            wh_ret = s.proj_div0(rfftn(Rw_p, s=s.s3, axes=(1, 2, 3), workers=2))
            F_wh = wh_ret - wh_in
            n2_in = max(float(s._ip_hat(wh_in, wh_in)), 1e-30)
            n2_F = float(s._ip_hat(F_wh, F_wh))
        if not (np.isfinite(n2_F) and np.isfinite(n2_in)):
            return 1.0e4, np.zeros_like(x_z)
        L_pde = 0.5 * n2_F / n2_in
        w2_in = np.sum(w_in_p ** 2, axis=0)
        a0 = math.sqrt(max(float(np.mean(s.W_core * w2_in)), 1e-30))
        viol_a = max(0.0, a_core_min - a0)
        num_loc = float(np.mean(drv.W_raw * w2_in))
        den_loc = max(float(np.mean(w2_in)), 1e-30)
        loc = num_loc / den_loc
        viol_loc = max(0.0, loc_min - loc)
        J_tot = L_pde + 0.6 * viol_a * viol_a + 2.0 * viol_loc * viol_loc

        g_F = F_wh / n2_in
        gh_ret = drv.apply_RQ_vjp_hat(g_F, "Q_bridge90", Q_BRIDGE_90)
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
        if J_tot < best[0]:
            best[0] = float(J_tot)
            best[1] = np.concatenate([alpha, [S_star]])
        if cnt[0] in (1, 15, 35, maxfun):
            print(f"    [{label} ev={cnt[0]:3d} t={time.time()-t0:4.1f}s] proj={math.sqrt(n2_F/n2_in):.5f} S*={S_star:.4f} A0={a0:.2f} loc={loc:.3f}", flush=True)
        return J_tot, grad_z

    bounds = [(None, None)] * drv.dim + [s_bounds]
    minimize(_fg, z0, method="L-BFGS-B", jac=True, bounds=bounds,
             options={"maxiter": maxfun, "maxfun": maxfun, "ftol": 1e-12, "gtol": 1e-8})
    alpha_b = best[1][:-1]
    S_b = float(best[1][-1])
    wh_b = drv.chi_filter_wh(drv.coeffs_to_wh(alpha_b))
    return wh_b, S_b, alpha_b, cnt[0], time.time() - t0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--maxfun", type=int, default=70)
    ap.add_argument("--save-best", action="store_true", default=True)
    args = ap.parse_args()

    print("=== Track 4 R^3: Biot-Savart Mollification Sweep ===", flush=True)
    seed_d = np.load(Path(OUT) / "stage_r_comoving_best32.npz")
    wh_seed32 = seed_d["wh0_best32"]
    S_seed = float(seed_d["S_best"])

    # Part 1: Static Biot-Savart operator transfer discrepancy across N=32, 48, 64
    kernel_specs = [
        ("gauss2_h",   1.15, "gauss2_1.15h (v12 baseline)"),
        ("gauss2_h",   0.80, "gauss2_0.80h"),
        ("gauss2_h",   0.55, "gauss2_0.55h"),
        ("gauss2_h",   0.35, "gauss2_0.35h"),
        ("gauss2_abs", 0.22, "gauss2_fixed_0.22"),
        ("gauss2_abs", 0.16, "gauss2_fixed_0.16"),
        ("gauss2_abs", 0.12, "gauss2_fixed_0.12"),
        ("bm4_h",      1.15, "bm4_1.15h"),
        ("bm4_h",      0.80, "bm4_0.80h"),
        ("bm4_abs",    0.20, "bm4_fixed_0.20"),
        ("bm4_abs",    0.16, "bm4_fixed_0.16"),
    ]

    print("\n[Part 1] Static Biot-Savart kernel velocity mismatch (32^3 vs 48^3) on seed:", flush=True)
    kernel_mismatch = []
    for mode, param, tag in kernel_specs:
        d32, eps32 = make_driver_with_kernel(32, NU_TILDE, 5.8, mode=mode, param=param)
        d48, eps48 = make_driver_with_kernel(48, NU_TILDE, 5.8, mode=mode, param=param)
        w32 = irfftn(d32.solver.proj_div0(wh_seed32), s=d32.solver.s3, axes=(1, 2, 3), workers=2)
        u32 = d32.solver.bs_r3_sym(w32)
        wh48 = prolong_wh_exact(d32.solver.proj_div0(wh_seed32), 32, d48.solver)
        w48 = irfftn(wh48, s=d48.solver.s3, axes=(1, 2, 3), workers=2)
        u48 = d48.solver.bs_r3_sym(w48)
        u48_r = restrict_phys_to_grid(u48, 32, d32.solver)
        rel_u = float(np.linalg.norm(u32 - u48_r) / max(np.linalg.norm(u48_r), 1e-30))
        d32.close()
        d48.close()
        kernel_mismatch.append({
            "tag": tag, "mode": mode, "param": param,
            "eps32": eps32, "eps48": eps48,
            "eps_ratio_32_over_48": eps32 / eps48,
            "rel_u_32_vs_48": rel_u,
        })
        print(f"  {tag:28s} eps32={eps32:.4f} eps48={eps48:.4f} rel_u(32 vs 48)={rel_u:.5f}", flush=True)

    # Part 2: Controlled 32^3 Sobolev-JFNK optimization + unpolished 32^3 -> 48^3 & 64^3 transfer
    opt_specs = [
        ("gauss2_h",   1.15, 0.004, "gauss2_1.15h_nu004"),
        ("gauss2_h",   0.55, 0.004, "gauss2_0.55h_nu004"),
        ("gauss2_abs", 0.16, 0.004, "gauss2_fix0.16_nu004"),
        ("gauss2_abs", 0.12, 0.004, "gauss2_fix0.12_nu004"),
        ("bm4_h",      1.15, 0.004, "bm4_1.15h_nu004"),
        ("bm4_abs",    0.16, 0.004, "bm4_fix0.16_nu004"),
        ("gauss2_h",   1.15, 0.002, "gauss2_1.15h_nu002"),
        ("gauss2_abs", 0.16, 0.002, "gauss2_fix0.16_nu002"),
        ("bm4_abs",    0.16, 0.002, "bm4_fix0.16_nu002"),
    ]

    print(f"\n[Part 2] Controlled 32^3 Sobolev-JFNK (maxfun={args.maxfun}) + unpolished 32^3->48^3 transfer:", flush=True)
    sweep_rows = []
    best_transfer_row = None
    best_wh32_nu004, best_S_nu004, best_spec_nu004 = None, None, None

    for mode, param, nu_v, tag in opt_specs:
        print(f"\n  --> {tag} (mode={mode}, param={param}, nu={nu_v})", flush=True)
        drv32, eps32 = make_driver_with_kernel(32, nu_v, 10.6, mode=mode, param=param)
        ckpt_tag = TMP_DIR / f"{tag}.npz"
        if ckpt_tag.exists():
            dc = np.load(ckpt_tag)
            wh_opt = drv32.solver.proj_div0(dc["wh"])
            S_opt = float(dc["S_star"])
            alpha_opt = dc["alpha"]
            neval, dt_s = args.maxfun, 0.0
            print(f"    [REUSE ckpt] {ckpt_tag.name} (S*={S_opt:.4f})", flush=True)
        else:
            wh_in = drv32.solver.proj_div0(wh_seed32)
            wh_opt, S_opt, alpha_opt, neval, dt_s = sobolev_lbfgs_optimize(
                drv32, wh_in, S_seed, nsteps=14, maxfun=args.maxfun, c_sob=2.5 if nu_v == 0.004 else 3.0, label=tag
            )
            if args.save_best:
                np.savez_compressed(ckpt_tag, wh=wh_opt, S_star=S_opt, alpha=alpha_opt, nu_tilde=nu_v, mode=mode, param=param)
        m32 = clean_metrics(measure_state_metrics(drv32, wh_opt, S_opt, 14, "Q_bridge90", Q_BRIDGE_90))
        drv32.close()

        # Unpolished transfer to 48^3/96^3 with the SAME kernel rule
        drv48, eps48 = make_driver_with_kernel(48, nu_v, 5.8, mode=mode, param=param)
        wh48_tr = prolong_wh_exact(wh_opt, 32, drv48.solver)
        m48_same = clean_metrics(measure_state_metrics(drv48, wh48_tr, S_opt, 18, "Q_bridge90", Q_BRIDGE_90))
        drv48.close()

        # Also evaluate unpolished 48^3 under the v12.0.0 baseline kernel (gauss2, eps=1.15*h_48) for full honesty!
        drv48_b, _ = make_driver_with_kernel(48, nu_v, 5.8, mode="gauss2_h", param=1.15)
        wh48_b = prolong_wh_exact(wh_opt, 32, drv48_b.solver)
        m48_base = clean_metrics(measure_state_metrics(drv48_b, wh48_b, S_opt, 18, "Q_bridge90", Q_BRIDGE_90))
        drv48_b.close()

        row = {
            "tag": tag,
            "mode": mode,
            "param": param,
            "nu_tilde": nu_v,
            "eps32": eps32,
            "eps48": eps48,
            "n_evals": neval,
            "elapsed_s": dt_s,
            "S_star": float(S_opt),
            "m32": m32,
            "m48_transfer_same_rule": m48_same,
            "m48_transfer_v12_baseline_kernel": m48_base,
        }
        sweep_rows.append(row)
        print(
            f"  [DONE {tag}] 32^3: rel_PDE={m32['rel_PDE_L2']:.4f} E_W={m32['E_leray_W']:.4f} | "
            f"48^3(same): rel_PDE={m48_same['rel_PDE_L2']:.4f} E_W={m48_same['E_leray_W']:.4f} cos_W={m48_same['cos_W']:.4f} | "
            f"48^3(v12k): rel_PDE={m48_base['rel_PDE_L2']:.4f}",
            flush=True,
        )
        if nu_v == 0.004 and (best_transfer_row is None or m48_same["rel_PDE_L2"] < best_transfer_row["m48_transfer_same_rule"]["rel_PDE_L2"]):
            best_transfer_row = row
            best_wh32_nu004, best_S_nu004, best_spec_nu004 = wh_opt.copy(), S_opt, (mode, param)
        if args.save_best:
            np.savez_compressed(TMP_DIR / f"{tag}.npz", wh=wh_opt, S_star=S_opt, alpha=alpha_opt, nu_tilde=nu_v, mode=mode, param=param)

    # Also evaluate our best nu=0.004 candidate at 64^3/128^3
    m64_best = None
    if best_wh32_nu004 is not None:
        bmode, bparam = best_spec_nu004
        drv64, eps64 = make_driver_with_kernel(64, 0.004, 5.8, mode=bmode, param=bparam)
        wh64_tr = prolong_wh_exact(best_wh32_nu004, 32, drv64.solver)
        m64_best = clean_metrics(measure_state_metrics(drv64, wh64_tr, best_S_nu004, 24, "Q_bridge90", Q_BRIDGE_90))
        drv64.close()
        print(f"\n  [Best 32^3->64^3 unpolished] {best_transfer_row['tag']} eps64={eps64:.4f}: rel_PDE={m64_best['rel_PDE_L2']:.4f} E_W={m64_best['E_leray_W']:.4f} cos_W={m64_best['cos_W']:.4f}", flush=True)

    payload = {
        "script": "ns_relay_lab/track4_r3_mollification_sweep.py",
        "v12_reference": {
            "nu004_32_rel_PDE": 0.22431981322879446,
            "nu004_32_E_W": 0.19993984187757485,
            "nu004_48_transfer_rel_PDE": 0.69162,
            "nu004_48_transfer_E_W": 0.69358,
            "nu002_32_rel_PDE": 0.22005513962500645,
            "nu002_32_E_W": 0.1924117151877933,
            "nu002_48_transfer_rel_PDE": 0.728944678018198,
            "nu002_48_transfer_E_W": 0.7288113441885659,
        },
        "maxfun": args.maxfun,
        "static_kernel_mismatch_32_vs_48": kernel_mismatch,
        "optimization_sweep": sweep_rows,
        "best_nu004_transfer_tag": best_transfer_row["tag"] if best_transfer_row else None,
        "best_nu004_unpolished_64_128": m64_best,
    }
    out_path = OUT_DIR / "mollification_sweep.json"
    out_bytes = json.dumps(payload, indent=2).encode("utf-8")
    out_path.write_bytes(out_bytes)
    sha = hashlib.sha256(out_bytes).hexdigest()
    print(f"\n[SAVED] {out_path} (sha256={sha[:16]}...)", flush=True)


if __name__ == "__main__":
    main()
