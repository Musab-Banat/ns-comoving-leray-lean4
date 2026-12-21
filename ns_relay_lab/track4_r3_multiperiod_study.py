"""
Track 4 (Open-Space R^3, f == 0) — Multi-Period Cascade & Structural Decay Study on 48^3/96^3.
================================================================================================
Author: Mus'ab Banat (Independent Researcher, ORCID 0000-0001-9132-3849)

New standalone script (does NOT modify any existing Stage Z / Stage AA / Lean file).
Investigates why the v12.0.0 6-period 48^3 cascade core_norm_ratio decayed monotonically:
  [0.820, 0.530, 0.291, 0.142, 0.061, 0.026]
despite orientation_restored_cos_W remaining positive throughout.

Performs:
  1. Single-period (P=1) vs. Multi-period (P=2, 3) exact-adjoint Sobolev-L-BFGS optimization
     on Q_bridge90 (f == 0) comparing baseline (gauss2_1.15h) and best mollification kernel.
  2. Exact decomposition of 6-period 48^3/96^3 cascade norm decay into:
       - core_norm_ratio   (||w_p||_W / ||w_0||_W)
       - full_L2_ratio     (||w_p||_L2 / ||w_0||_L2)
       - core_loc_frac     (fraction of L2 enstrophy inside Gaussian core)
       - spectral_centroid (mean |k| of enstrophy spectrum)
       - implied_phys_vort_amp
       - orientation_restored_cos_W
  3. Power-iteration estimate of the dominant Floquet multiplier |mu_1| of the linearized
     return map D(R_Q o Phi_{S*}) using exact C/OpenMP `tlm_c`.
  4. Tests whether spectral/Sobolev rescaling (forcing A0 >= A0_target or boosting S*) arrests
     or slows decay — reporting negative results honestly if decay persists.

Outputs:
  - ns_relay_lab/out/track4_r3/multiperiod_study.json
"""
import argparse
import hashlib
import json
import math
import sys
import time
from pathlib import Path

import numpy as np
from scipy.fft import irfftn, rfftn
from scipy.optimize import minimize

ROOT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT_DIR))

from stage_r_comoving_leray_r3_solver import NU_TILDE, OUT, Q_BRIDGE_90
from stage_z_comoving_r3_jfnk import measure_state_metrics
from track4_r3_mollification_sweep import (
    OUT_DIR,
    TMP_DIR,
    clean_metrics,
    make_driver_with_kernel,
    prolong_wh_exact,
)


def apply_RQ_p_hat(drv, wh_end, p_idx):
    if p_idx % 2 == 1:
        return drv.apply_RQ_hat(wh_end, "Q_bridge90", Q_BRIDGE_90)
    return drv.chi_filter_wh(wh_end)


def apply_RQ_p_vjp_hat(drv, g_hat, p_idx):
    if p_idx % 2 == 1:
        return drv.apply_RQ_vjp_hat(g_hat, "Q_bridge90", Q_BRIDGE_90)
    return drv.chi_filter_wh(g_hat)


def run_6period_cascade(drv, wh0, S_star, nsteps, label=""):
    s = drv.solver
    w0 = irfftn(wh0, s=s.s3, axes=(1, 2, 3), workers=2)
    w2_0 = np.sum(w0 ** 2, axis=0)
    nw0_W = math.sqrt(max(float(np.mean(s.W_core * w2_0)), 1e-30))
    nw0_L2 = math.sqrt(max(float(np.mean(w2_0)), 1e-30))
    winf0 = math.sqrt(max(float(np.max(w2_0)), 1e-30))
    k_mag = np.sqrt(s.K2)

    rows = []
    wh_cur = wh0.copy()
    for p_idx in range(1, 7):
        wh_cur = drv.evolve_c(wh_cur, S_star, nsteps, save_cache=0)
        tau_now = p_idx * S_star
        w_p = irfftn(wh_cur, s=s.s3, axes=(1, 2, 3), workers=2)
        w_al = s.apply_RQ(w_p, "Q_bridge90", Q_BRIDGE_90) if (p_idx % 2 == 1) else w_p
        w_al_c = w_al * s.chi_compact[None, ...]
        w2_al = np.sum(w_al_c ** 2, axis=0)
        nw_W = math.sqrt(max(float(np.mean(s.W_core * w2_al)), 1e-30))
        nw_L2 = math.sqrt(max(float(np.mean(np.sum(w_p ** 2, axis=0))), 1e-30))
        cos_W = float(np.mean(s.W_core * np.sum(w_al_c * w0, axis=0))) / max(nw0_W * nw_W, 1e-30)
        loc = float(np.mean(drv.W_raw * w2_al)) / max(float(np.mean(w2_al)), 1e-30)
        winf_p = math.sqrt(max(float(np.max(np.sum(w_p ** 2, axis=0))), 1e-30))

        # Spectral centroid of vorticity enstrophy
        e_spec = np.sum(np.abs(wh_cur) ** 2, axis=0)
        k_cent = float(np.sum(k_mag * e_spec) / max(float(np.sum(e_spec)), 1e-30))

        rows.append({
            "period": p_idx,
            "tau": float(tau_now),
            "spatial_zoom": float(math.exp(0.5 * tau_now)),
            "core_norm_ratio": float(nw_W / nw0_W),
            "full_L2_ratio": float(nw_L2 / nw0_L2),
            "orientation_restored_cos_W": float(cos_W),
            "core_loc_frac": float(loc),
            "k_centroid": float(k_cent),
            "implied_phys_vort_amp": float(math.exp(tau_now) * winf_p / winf0),
        })
    if label:
        print(
            f"  [{label} 6P] norm={[round(r['core_norm_ratio'], 3) for r in rows]} | "
            f"L2={[round(r['full_L2_ratio'], 3) for r in rows]} | "
            f"cos={[round(r['orientation_restored_cos_W'], 3) for r in rows]}",
            flush=True,
        )
    return rows


def estimate_dominant_floquet(drv, wh0, S_star, nsteps, n_iters=6):
    """Power iteration on D(R_Q o Phi_{S*}) using exact C/OpenMP `tlm_c`."""
    s = drv.solver
    _ = drv.evolve_c(wh0, S_star, nsteps, save_cache=1)
    rng = np.random.default_rng(404)
    v = s.proj_div0(rfftn(rng.standard_normal((3, s.N, s.N, s.N)) * s.chi_compact[None, ...],
                          s=s.s3, axes=(1, 2, 3), workers=2))
    v /= math.sqrt(max(float(s._ip_hat(v, v)), 1e-30))
    history = []
    for it in range(1, n_iters + 1):
        dv_end = drv.tlm_c(v, S_star, nsteps)
        dv_ret = drv.apply_RQ_hat(dv_end, "Q_bridge90", Q_BRIDGE_90)
        nrm = math.sqrt(max(float(s._ip_hat(dv_ret, dv_ret)), 1e-30))
        ray = float(s._ip_hat(v, dv_ret))
        v = dv_ret / nrm
        history.append({"iter": it, "norm_ratio": float(nrm), "rayleigh": float(ray)})
    return history[-1]["norm_ratio"], history[-1]["rayleigh"], history


def multiperiod_optimize(drv, wh_init, S_init, n_periods=2, nsteps=14, maxfun=40,
                         c_sob=2.5, a_core_min=3.2, loc_min=0.40, s_bounds=(0.65, 1.80),
                         label="MP"):
    """
    Minimize average multi-period return residual across p = 1..n_periods simultaneously
    using exact discrete reverse-mode adjoint (checkpointing each period separately).
    """
    s = drv.solver
    k2_4 = np.repeat(drv.k2_modes, 4)
    w_pre = 1.0 / np.sqrt(1.0 + c_sob * s.nu_tilde * k2_4)
    alpha0 = drv.wh_to_coeffs(wh_init)
    z0 = np.concatenate([alpha0 / w_pre, [float(S_init)]])
    weights = [1.0 / float(n_periods)] * n_periods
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
        n2_in = max(float(s._ip_hat(wh_in, wh_in)), 1e-30)

        # Forward rollout across periods 1..n_periods
        states_in = [wh_in]
        rets = []
        F_list = []
        n2_F_list = []
        wh_cur = wh_in
        with np.errstate(over="ignore", invalid="ignore"):
            for p_idx in range(1, n_periods + 1):
                wh_end = drv.evolve_c(wh_cur, S_star, nsteps, save_cache=0)
                if not np.all(np.isfinite(wh_end)):
                    return 1.0e4, np.zeros_like(x_z)
                wh_ret = apply_RQ_p_hat(drv, wh_end, p_idx)
                F_p = wh_ret - wh_in
                n2_Fp = float(s._ip_hat(F_p, F_p))
                if not np.isfinite(n2_Fp):
                    return 1.0e4, np.zeros_like(x_z)
                rets.append(wh_ret)
                F_list.append(F_p)
                n2_F_list.append(n2_Fp)
                wh_cur = wh_end
                if p_idx < n_periods:
                    states_in.append(wh_end)

        L_pde = sum(weights[p - 1] * 0.5 * n2_F_list[p - 1] / n2_in for p in range(1, n_periods + 1))

        w2_in = np.sum(w_in_p ** 2, axis=0)
        a0 = math.sqrt(max(float(np.mean(s.W_core * w2_in)), 1e-30))
        viol_a = max(0.0, a_core_min - a0)
        num_loc = float(np.mean(drv.W_raw * w2_in))
        den_loc = max(float(np.mean(w2_in)), 1e-30)
        loc = num_loc / den_loc
        viol_loc = max(0.0, loc_min - loc)
        J_tot = L_pde + 0.6 * viol_a * viol_a + 2.0 * viol_loc * viol_loc

        # Exact reverse-mode adjoint across periods p = n_periods .. 1
        g_wh_in = np.zeros_like(wh_in)
        g_S_tot = 0.0
        adj_next = np.zeros_like(wh_in)
        for p_idx in range(n_periods, 0, -1):
            wp = weights[p_idx - 1]
            g_Fp = wp * F_list[p_idx - 1] / n2_in
            g_wh_in = g_wh_in - g_Fp - wp * (n2_F_list[p_idx - 1] / (n2_in ** 2)) * wh_in
            gh_end = adj_next + apply_RQ_p_vjp_hat(drv, g_Fp, p_idx)
            # Re-cache forward trajectory for period p_idx
            _ = drv.evolve_c(states_in[p_idx - 1], S_star, nsteps, save_cache=1)
            gh_prev, g_Sp = drv.adjoint_with_dS_c(gh_end, S_star, nsteps)
            g_S_tot += g_Sp
            adj_next = gh_prev
        g_wh_in = g_wh_in + adj_next

        if viol_a > 0.0 or viol_loc > 0.0:
            g_w_in_p = np.zeros_like(w_in_p)
            if viol_a > 0.0:
                g_w_in_p += (-1.2 * viol_a / a0) * (s.W_core[None, ...] * w_in_p)
            if viol_loc > 0.0:
                g_w_in_p += (-4.0 * viol_loc) * ((drv.W_raw[None, ...] * den_loc - num_loc) / (den_loc ** 2)) * w_in_p
            g_wh_in = g_wh_in + s.proj_div0(rfftn(g_w_in_p, s=s.s3, axes=(1, 2, 3), workers=2))

        g_alpha = drv.wh_to_coeffs(drv.chi_filter_wh(g_wh_in))
        grad_z = np.concatenate([w_pre * g_alpha, [g_S_tot]])
        if J_tot < best[0]:
            best[0] = float(J_tot)
            best[1] = np.concatenate([alpha, [S_star]])
        if cnt[0] in (1, 10, 20, maxfun):
            ps = [round(math.sqrt(nf / n2_in), 4) for nf in n2_F_list]
            print(f"    [{label} ev={cnt[0]:2d} t={time.time()-t0:4.1f}s] proj_p={ps} S*={S_star:.4f} A0={a0:.2f} loc={loc:.3f}", flush=True)
        return J_tot, grad_z

    bounds = [(None, None)] * drv.dim + [s_bounds]
    minimize(_fg, z0, method="L-BFGS-B", jac=True, bounds=bounds,
             options={"maxiter": maxfun, "maxfun": maxfun, "ftol": 1e-12, "gtol": 1e-8})
    alpha_b = best[1][:-1]
    S_b = float(best[1][-1])
    wh_b = drv.chi_filter_wh(drv.coeffs_to_wh(alpha_b))
    return wh_b, S_b, time.time() - t0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--maxfun", type=int, default=30)
    args = ap.parse_args()

    print("=== Track 4 R^3: Multi-Period Cascade & Structural Decay Study ===", flush=True)
    seed_path = TMP_DIR / "gauss2_1.15h_nu004.npz"
    if seed_path.exists():
        d0 = np.load(seed_path)
        wh_base32, S_base = d0["wh"], float(d0["S_star"])
        base_src = str(seed_path.name)
    else:
        d0 = np.load(Path(OUT) / "stage_r_comoving_best32.npz")
        wh_base32, S_base = d0["wh0_best32"], float(d0["S_best"])
        base_src = "stage_r_comoving_best32.npz"

    # Also load best fixed-physical kernel from sweep if available
    sweep_json = OUT_DIR / "mollification_sweep.json"
    alt_spec = ("gauss2_abs", 0.16, "gauss2_fix0.16_nu004")
    if sweep_json.exists():
        sw = json.load(open(sweep_json))
        best_tag = sw.get("best_nu004_transfer_tag")
        for r in sw.get("optimization_sweep", []):
            if r["tag"] == best_tag:
                alt_spec = (r["mode"], r["param"], r["tag"])
                break

    print(f"[Init] Baseline from {base_src} (S*={S_base:.4f}); alt kernel = {alt_spec}", flush=True)

    # 1. Baseline 48^3 6-period cascade + Floquet multiplier
    drv48_b, eps48_b = make_driver_with_kernel(48, NU_TILDE, 5.8, mode="gauss2_h", param=1.15)
    wh48_b = prolong_wh_exact(wh_base32, 32, drv48_b.solver)
    m48_b = clean_metrics(measure_state_metrics(drv48_b, wh48_b, S_base, 18, "Q_bridge90", Q_BRIDGE_90))
    casc_48_b = run_6period_cascade(drv48_b, wh48_b, S_base, 18, label="48-base-unpol")
    mu1_b, ray1_b, fl_hist_b = estimate_dominant_floquet(drv48_b, wh48_b, S_base, 18, n_iters=6)
    print(f"  [Floquet 48-base] |mu_1|={mu1_b:.4f}, rayleigh={ray1_b:.4f}", flush=True)
    drv48_b.close()

    # 2. Multi-period optimization on 32^3 (P=1, P=2, P=3) using baseline & alt kernel
    mp_results = []
    for (mode, param, tag, n_per) in [
        ("gauss2_h", 1.15, "base_P2", 2),
        ("gauss2_h", 1.15, "base_P3", 3),
        (alt_spec[0], alt_spec[1], "alt_P1", 1),
        (alt_spec[0], alt_spec[1], "alt_P2", 2),
    ]:
        print(f"\n--> Multi-period opt: {tag} (mode={mode}, param={param}, P={n_per}, maxfun={args.maxfun})", flush=True)
        drv32, eps32 = make_driver_with_kernel(32, NU_TILDE, 10.6, mode=mode, param=param)
        alt_npz = TMP_DIR / f"{alt_spec[2]}.npz"
        if tag.startswith("alt") and alt_npz.exists():
            da = np.load(alt_npz)
            wh_init32, S_init32 = drv32.solver.proj_div0(da["wh"]), float(da["S_star"])
        else:
            wh_init32, S_init32 = drv32.solver.proj_div0(wh_base32), S_base

        wh_mp, S_mp, dt_mp = multiperiod_optimize(
            drv32, wh_init32, S_init32, n_periods=n_per, nsteps=14, maxfun=args.maxfun, label=tag
        )
        m32_mp = clean_metrics(measure_state_metrics(drv32, wh_mp, S_mp, 14, "Q_bridge90", Q_BRIDGE_90))
        mu1_32, ray1_32, _ = estimate_dominant_floquet(drv32, wh_mp, S_mp, 14, n_iters=6)
        drv32.close()

        # Evaluate 6-period cascade on 48^3/96^3
        drv48, eps48 = make_driver_with_kernel(48, NU_TILDE, 5.8, mode=mode, param=param)
        wh48_mp = prolong_wh_exact(wh_mp, 32, drv48.solver)
        m48_mp = clean_metrics(measure_state_metrics(drv48, wh48_mp, S_mp, 18, "Q_bridge90", Q_BRIDGE_90))
        casc48 = run_6period_cascade(drv48, wh48_mp, S_mp, 18, label=f"48-{tag}")
        drv48.close()

        mp_results.append({
            "tag": tag, "mode": mode, "param": param, "n_periods_opt": n_per,
            "S_star": float(S_mp), "elapsed_s": dt_mp,
            "m32": m32_mp, "m48_unpolished": m48_mp,
            "floquet_32_dom_norm": float(mu1_32), "floquet_32_rayleigh": float(ray1_32),
            "six_period_48": casc48,
        })
        if tag in ("base_P2", "alt_P2"):
            np.savez_compressed(TMP_DIR / f"mp_{tag}.npz", wh=wh_mp, S_star=S_mp, mode=mode, param=param)

    # 3. Direct S*-sensitivity check on 48^3 (can raising S* arrest norm decay?)
    print("\n[S* sensitivity scan on 48^3, f == 0]", flush=True)
    s_scan = []
    drv48_s, _ = make_driver_with_kernel(48, NU_TILDE, 5.8, mode=alt_spec[0], param=alt_spec[1])
    alt_npz = TMP_DIR / f"{alt_spec[2]}.npz"
    wh_s32 = np.load(alt_npz)["wh"] if alt_npz.exists() else wh_base32
    wh_s48 = prolong_wh_exact(wh_s32, 32, drv48_s.solver)
    for Sv in [0.75, 0.90, 1.05, 1.25, 1.50]:
        ms = clean_metrics(measure_state_metrics(drv48_s, wh_s48, Sv, 18, "Q_bridge90", Q_BRIDGE_90))
        c_s = run_6period_cascade(drv48_s, wh_s48, Sv, 18)
        s_scan.append({
            "S_star": Sv,
            "rel_PDE_L2": ms["rel_PDE_L2"],
            "E_leray_W": ms["E_leray_W"],
            "cos_W": ms["cos_W"],
            "norm_p6": c_s[-1]["core_norm_ratio"],
            "cos_p6": c_s[-1]["orientation_restored_cos_W"],
            "core_norm_ratios": [r["core_norm_ratio"] for r in c_s],
        })
        print(f"  S*={Sv:.2f}: rel_PDE={ms['rel_PDE_L2']:.4f} cos_W={ms['cos_W']:.4f} p6_norm={c_s[-1]['core_norm_ratio']:.4f} p6_cos={c_s[-1]['orientation_restored_cos_W']:.4f}", flush=True)
    drv48_s.close()

    payload = {
        "script": "ns_relay_lab/track4_r3_multiperiod_study.py",
        "v12_reference_6p_core_norm": [0.819753, 0.529826, 0.291038, 0.141888, 0.060891, 0.025903],
        "v12_reference_6p_cos_W": [0.956570, 0.642064, 0.063760, 0.043087, 0.146986, 0.066187],
        "baseline_48_unpol": {
            "m48": m48_b, "floquet_dom_norm": float(mu1_b),
            "floquet_rayleigh": float(ray1_b), "floquet_history": fl_hist_b,
            "six_period_48": casc_48_b,
        },
        "multiperiod_optimizations": mp_results,
        "S_star_sensitivity_48": s_scan,
    }
    out_path = OUT_DIR / "multiperiod_study.json"
    out_bytes = json.dumps(payload, indent=2).encode("utf-8")
    out_path.write_bytes(out_bytes)
    sha = hashlib.sha256(out_bytes).hexdigest()
    print(f"\n[SAVED] {out_path} (sha256={sha[:16]}...)", flush=True)


if __name__ == "__main__":
    main()
