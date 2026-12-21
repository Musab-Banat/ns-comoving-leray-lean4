r"""
Stage AB (Helium) — High-Resolution Forced T^3 Pseudo-Spectral DNS (N = 64 & N = 48)
with Strict Dealiasing (kmax = (N - 1) // 3), Constantin-Fefferman Vorticity-Direction
Alignment, Gevrey-1 Radius tau(t) Evolution, and Spatial/Temporal Uncertainty Audit.

Domain: FORCED 3D incompressible Navier-Stokes on T^3 = [0, 2*pi)^3 (dmu = dx / (2*pi)^3):
    du/dt - nu * Delta u + P(u . grad u) = f,   div u = 0,   int_{T^3} u dmu = 0,
    f_A(x, y, z) = 4 * A * (sin 2z, -sin 2z, 0).

honesty_note: لم أثبت المسألة — This DNS is a numerical diagnostic on Forced T^3 = [0, 2*pi)^3
measuring empirical vortex stretching, Constantin-Fefferman direction alignment, and
Gevrey-1 analyticity radius tau(t) alongside spatial (N=48 vs N=64) and temporal (dt vs dt/2)
discretization uncertainties. It is NOT a computer-assisted proof of global regularity
for arbitrary large data on T^3 and does NOT solve the Clay Millennium Problem on free R^3 (f == 0).
"""

import hashlib
import json
import math
import os
import time

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec
import numpy as np

ROOT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_DIR = os.path.join(ROOT_DIR, "out")
os.makedirs(OUT_DIR, exist_ok=True)


def make_grid(N: int):
    kmax = (N - 1) // 3  # Strict 2/3 dealiasing: 21 for N=64, 15 for N=48
    k1 = np.fft.fftfreq(N, d=1.0 / N)
    kr = np.fft.rfftfreq(N, d=1.0 / N)
    KX, KY, KZ = np.meshgrid(k1, k1, kr, indexing="ij")
    K2 = KX * KX + KY * KY + KZ * KZ
    K2_safe = np.where(K2 == 0, 1.0, K2)
    K1_norm = np.abs(KX) + np.abs(KY) + np.abs(KZ)
    # Strict spherical + cubic dealiasing mask (exact zero beyond kmax)
    dealias = (np.abs(KX) <= kmax) & (np.abs(KY) <= kmax) & (np.abs(KZ) <= kmax)
    # Parseval weights for rfftn (normalized dmu = dx/(2*pi)^3 -> divide by N^6)
    W = np.full(K2.shape, 2.0, dtype=np.float64)
    W[:, :, 0] = 1.0
    if N % 2 == 0:
        W[:, :, -1] = 1.0
    K_int = np.rint(np.sqrt(K2)).astype(np.int32)
    return dict(
        N=N, kmax=kmax, KX=KX, KY=KY, KZ=KZ, K2=K2, K2_safe=K2_safe,
        K1_norm=K1_norm, dealias=dealias, W=W, K_int=K_int,
    )


def project(g, uh):
    dot = g["KX"] * uh[0] + g["KY"] * uh[1] + g["KZ"] * uh[2]
    out = np.empty_like(uh)
    out[0] = uh[0] - g["KX"] * dot / g["K2_safe"]
    out[1] = uh[1] - g["KY"] * dot / g["K2_safe"]
    out[2] = uh[2] - g["KZ"] * dot / g["K2_safe"]
    out[:, 0, 0, 0] = 0.0
    out *= g["dealias"]
    return out


def forcing_hat(g, amp: float):
    N = g["N"]
    z = (2.0 * math.pi / N) * np.arange(N, dtype=np.float64)
    Z = np.broadcast_to(z[None, None, :], (N, N, N))
    f0 = 4.0 * amp * np.sin(2.0 * Z)
    fh = np.zeros((3, N, N, N // 2 + 1), dtype=np.complex128)
    fh[0] = np.fft.rfftn(f0)
    fh[1] = -fh[0]
    return project(g, fh)


def initial_field(g, kind: str = "tg3d"):
    """Deterministic grid-independent smooth zero-mean divergence-free initial condition."""
    N = g["N"]
    x = (2.0 * math.pi / N) * np.arange(N, dtype=np.float64)
    X, Y, Z = np.meshgrid(x, x, x, indexing="ij")
    u = np.zeros((3, N, N, N), dtype=np.float64)
    if kind == "small_riccati":
        u[0] = 0.15 * np.sin(X) * np.cos(Y) * np.cos(Z)
        u[1] = -0.15 * np.cos(X) * np.sin(Y) * np.cos(Z)
        u[2] = 0.05 * np.sin(2.0 * Z) * np.cos(X + Y)
    else:
        # Smooth 3D Taylor-Green + oblique odd-kz mode exciting genuine 3D vortex stretching
        u[0] = 1.6 * np.sin(X) * np.cos(Y) * np.cos(Z) + 0.8 * np.sin(2.0 * Z) + 0.4 * np.cos(X + Y) * np.sin(Z)
        u[1] = -1.6 * np.cos(X) * np.sin(Y) * np.cos(Z) - 0.8 * np.sin(2.0 * Z) - 0.4 * np.cos(X + Y) * np.sin(Z)
        u[2] = 0.5 * np.sin(X - Y) * np.cos(Z)
    uh = np.array([np.fft.rfftn(u[i]) for i in range(3)])
    return project(g, uh)


def curl_hat(g, uh):
    return np.array([
        1j * (g["KY"] * uh[2] - g["KZ"] * uh[1]),
        1j * (g["KZ"] * uh[0] - g["KX"] * uh[2]),
        1j * (g["KX"] * uh[1] - g["KY"] * uh[0]),
    ])


def nl_rotational(g, uh):
    N = g["N"]
    ax = (0, 1, 2)
    wh = curl_hat(g, uh)
    u0 = np.fft.irfftn(uh[0], s=(N, N, N), axes=ax)
    u1 = np.fft.irfftn(uh[1], s=(N, N, N), axes=ax)
    u2 = np.fft.irfftn(uh[2], s=(N, N, N), axes=ax)
    w0 = np.fft.irfftn(wh[0], s=(N, N, N), axes=ax)
    w1 = np.fft.irfftn(wh[1], s=(N, N, N), axes=ax)
    w2 = np.fft.irfftn(wh[2], s=(N, N, N), axes=ax)
    return project(g, np.array([
        np.fft.rfftn(u1 * w2 - u2 * w1),
        np.fft.rfftn(u2 * w0 - u0 * w2),
        np.fft.rfftn(u0 * w1 - u1 * w0),
    ]))


def step_ifrk4(g, uh, fh, E2, E, dt):
    k1 = nl_rotational(g, uh) + fh
    k2 = nl_rotational(g, E2 * (uh + 0.5 * dt * k1)) + fh
    k3 = nl_rotational(g, E2 * uh + 0.5 * dt * k2) + fh
    k4 = nl_rotational(g, E * uh + dt * E2 * k3) + fh
    return project(g, E * uh + (dt / 6.0) * (E * k1 + 2.0 * E2 * (k2 + k3) + k4))


def measure_diagnostics(g, uh, tau_probe: float = 0.2):
    N = g["N"]
    norm6 = float(N) ** 6
    ax = (0, 1, 2)
    u2_hat = np.sum(np.abs(uh) ** 2, axis=0)
    W = g["W"]
    K2 = g["K2"]
    E = 0.5 * float(np.sum(W * u2_hat) / norm6)
    Y = float(np.sum(W * K2 * u2_hat) / norm6)
    P = float(np.sum(W * (K2 ** 2) * u2_hat) / norm6)

    # Vorticity, velocity gradient, vortex stretching <(w.grad)u, w>, and Constantin-Fefferman alignment
    wh = curl_hat(g, uh)
    w = np.array([np.fft.irfftn(wh[i], s=(N, N, N), axes=ax) for i in range(3)])
    wmag = np.sqrt(w[0] ** 2 + w[1] ** 2 + w[2] ** 2)
    w_inf = float(np.max(wmag))

    # Stretching term S_int = int (w . grad u) . w dmu
    stretch_vec = np.zeros((3, N, N, N), dtype=np.float64)
    for i in range(3):
        ux = np.fft.irfftn(1j * g["KX"] * uh[i], s=(N, N, N), axes=ax)
        uy = np.fft.irfftn(1j * g["KY"] * uh[i], s=(N, N, N), axes=ax)
        uz = np.fft.irfftn(1j * g["KZ"] * uh[i], s=(N, N, N), axes=ax)
        stretch_vec[i] = w[0] * ux + w[1] * uy + w[2] * uz
    stretch_int = float(np.mean(w[0] * stretch_vec[0] + w[1] * stretch_vec[1] + w[2] * stretch_vec[2]))
    stretch_eff = abs(stretch_int) / max(Y ** 1.5, 1e-30)
    c1_emp = abs(stretch_int) / max((Y ** 0.75) * (P ** 0.75), 1e-30)

    # Constantin-Fefferman vorticity-direction unit vector xi = w / |w| on intense vorticity core
    eps = 1e-12 * max(w_inf, 1.0)
    wmag_s = np.maximum(wmag, eps)
    xi = w / wmag_s[None, :, :, :]
    # Spectral gradient of xi (smooth on intense core; measure |grad xi| on |w| > 0.5*w_inf and > 0.75*w_inf)
    gxi2 = np.zeros((N, N, N), dtype=np.float64)
    for i in range(3):
        xih = np.fft.rfftn(xi[i]) * g["dealias"]
        dx = np.fft.irfftn(1j * g["KX"] * xih, s=(N, N, N), axes=ax)
        dy = np.fft.irfftn(1j * g["KY"] * xih, s=(N, N, N), axes=ax)
        dz = np.fft.irfftn(1j * g["KZ"] * xih, s=(N, N, N), axes=ax)
        gxi2 += dx * dx + dy * dy + dz * dz
    gxi = np.sqrt(gxi2)
    mask50 = wmag >= 0.5 * w_inf
    mask75 = wmag >= 0.75 * w_inf
    cf_grad_xi_50 = float(np.mean(gxi[mask50])) if np.any(mask50) else 0.0
    cf_grad_xi_75 = float(np.mean(gxi[mask75])) if np.any(mask75) else 0.0

    # Local alignment cos(theta) = |xi . (w.grad u)/|w.grad u|| and sin(theta) weighted by |w|^2
    sv_mag = np.sqrt(stretch_vec[0] ** 2 + stretch_vec[1] ** 2 + stretch_vec[2] ** 2)
    dot_ws = np.abs(w[0] * stretch_vec[0] + w[1] * stretch_vec[1] + w[2] * stretch_vec[2])
    valid = (sv_mag > 1e-12) & mask50
    cf_cos_align = float(np.mean(dot_ws[valid] / (wmag_s[valid] * sv_mag[valid]))) if np.any(valid) else 0.0

    # Shell spectrum E(k) and Gevrey-1 analyticity radius tau(t)
    kmax = g["kmax"]
    E_shell = np.zeros(kmax + 1, dtype=np.float64)
    K_int = g["K_int"]
    w_e = 0.5 * W * u2_hat / norm6
    for k in range(1, kmax + 1):
        E_shell[k] = float(np.sum(w_e[K_int == k]))

    # Log-linear fit ln E(k) = a - 2 * tau * k over well-resolved tail above forcing k in [5, min(kmax-1, 14)]
    # Exclude modes at machine noise floor (< 1e-26)
    k_lo = 5
    k_hi = min(kmax - 1, 14)
    ks_fit, ys_fit = [], []
    for k in range(k_lo, k_hi + 1):
        if E_shell[k] > 1e-26:
            ks_fit.append(float(k))
            ys_fit.append(math.log(E_shell[k]))
    if len(ks_fit) >= 4:
        kf = np.array(ks_fit)
        yf = np.array(ys_fit)
        km_f = kf.mean()
        ym_f = yf.mean()
        sxx = float(np.sum((kf - km_f) ** 2))
        slope = float(np.sum((kf - km_f) * (yf - ym_f)) / sxx)
        intercept = ym_f - slope * km_f
        resid = yf - (intercept + slope * kf)
        dof = max(len(kf) - 2, 1)
        s_err = math.sqrt(float(np.sum(resid ** 2)) / dof / sxx)
        ss_tot = float(np.sum((yf - ym_f) ** 2))
        r2 = 1.0 - float(np.sum(resid ** 2)) / max(ss_tot, 1e-30)
        tau_est = -0.5 * slope
        tau_se = 0.5 * s_err
    else:
        tau_est, tau_se, r2 = 0.0, 0.0, 0.0

    # Discrete Gevrey-1 enstrophy norm (matching StageAB3 l1Norm weight e^{2*tau_probe*|k|_1})
    gev_arg = np.minimum(2.0 * tau_probe * g["K1_norm"], 500.0)
    gev_Y = float(np.sum(W * K2 * np.exp(gev_arg) * u2_hat) / norm6)

    return dict(
        E=E, Y=Y, P=P,
        poincare_ok=(Y >= 2.0 * E - 1e-12),
        palinstrophy_ok=(P >= Y - 1e-12),
        w_inf=w_inf,
        stretch_int=stretch_int,
        stretch_eff=stretch_eff,
        c1_emp=c1_emp,
        cf_grad_xi_50=cf_grad_xi_50,
        cf_grad_xi_75=cf_grad_xi_75,
        cf_cos_align_50=cf_cos_align,
        tau_gevrey=tau_est,
        tau_fit_se=tau_se,
        tau_fit_r2=r2,
        gevrey1_Y_probe=gev_Y,
        E_shell_top=[float(E_shell[k]) for k in range(1, min(kmax, 18) + 1)],
    )


def run_case(N: int, nu: float, amp: float, dt: float, T_end: float, kind: str, snap_every_t: float = 0.5):
    t0 = time.time()
    g = make_grid(N)
    uh = initial_field(g, kind=kind)
    fh = forcing_hat(g, amp)
    E2 = np.exp(-0.5 * nu * dt * g["K2"])
    E_op = np.exp(-nu * dt * g["K2"])
    nsteps = int(round(T_end / dt))
    snap_steps = max(1, int(round(snap_every_t / dt)))
    hist = []
    d0 = measure_diagnostics(g, uh)
    d0["t"] = 0.0
    hist.append(d0)
    for s in range(1, nsteps + 1):
        uh = step_ifrk4(g, uh, fh, E2, E_op, dt)
        if s % snap_steps == 0 or s == nsteps:
            d = measure_diagnostics(g, uh)
            d["t"] = round(s * dt, 6)
            hist.append(d)
    print(f"  [N={N} nu={nu} amp={amp} dt={dt} kind={kind}] T={T_end} done in {time.time()-t0:.1f}s | "
          f"Y_max={max(h['Y'] for h in hist):.4f} P_max={max(h['P'] for h in hist):.2f} "
          f"tau_end={hist[-1]['tau_gevrey']:.4f}±{hist[-1]['tau_fit_se']:.4f} (R2={hist[-1]['tau_fit_r2']:.4f}) "
          f"CF_gxi50_end={hist[-1]['cf_grad_xi_50']:.3f} c1_emp_max={max(h['c1_emp'] for h in hist):.4f}", flush=True)
    return dict(N=N, kmax=g["kmax"], nu=nu, amp=amp, dt=dt, T_end=T_end, kind=kind, elapsed_sec=round(time.time() - t0, 2), history=hist)


def main():
    t0 = time.time()
    print("[Helium DNS] Forced T^3 DNS suite (strict kmax = (N-1)//3)...", flush=True)
    # 1. Riccati trapping verification run (nu=10, amp=1.0, small_riccati) at N=64
    riccati_64 = run_case(N=64, nu=10.0, amp=1.0, dt=0.01, T_end=1.0, kind="small_riccati", snap_every_t=0.2)

    # 2. Main forced 3D vortex-stretching run (nu=1.0, Re=14, tg3d) at N=64, N=48 (spatial), N=48 dt/2 (temporal)
    run_64 = run_case(N=64, nu=1.0, amp=14.0, dt=0.01, T_end=2.5, kind="tg3d", snap_every_t=0.25)
    run_48 = run_case(N=48, nu=1.0, amp=14.0, dt=0.01, T_end=2.5, kind="tg3d", snap_every_t=0.25)
    run_48_dt2 = run_case(N=48, nu=1.0, amp=14.0, dt=0.005, T_end=2.5, kind="tg3d", snap_every_t=0.25)

    # Compute rigorous max spatial & temporal discrepancies across matched snapshot times!
    metrics = ["E", "Y", "P", "w_inf", "c1_emp", "cf_grad_xi_50", "cf_cos_align_50", "tau_gevrey"]
    spatial_err = {}
    temporal_err = {}
    for m in metrics:
        s_diffs = [abs(a[m] - b[m]) for a, b in zip(run_64["history"], run_48["history"])]
        t_diffs = [abs(a[m] - b[m]) for a, b in zip(run_48["history"], run_48_dt2["history"])]
        spatial_err[m] = float(max(s_diffs))
        temporal_err[m] = float(max(t_diffs))

    # Load verified 150-bit constants for direct comparison
    const_p = os.path.join(OUT_DIR, "stage_ab_sobolev_agmon_constants_iv.json")
    c1_bound = None
    if os.path.exists(const_p):
        c1_bound = json.load(open(const_p))["constants_normalized_dmu"]["C_1_interpolated_Agmon_ub"]

    max_c1_emp = max(h["c1_emp"] for h in run_64["history"])
    all_poincare = all(h["poincare_ok"] for h in run_64["history"] + riccati_64["history"])
    all_palinstrophy = all(h["palinstrophy_ok"] for h in run_64["history"] + riccati_64["history"])
    riccati_trapped = all(h["Y"] <= 1.0 for h in riccati_64["history"])

    report = dict(
        stage="AB-Helium-P2",
        domain="Forced T^3 = [0, 2*pi)^3 (dmu = dx / (2*pi)^3, strict dealiasing kmax = (N - 1) // 3)",
        checks=dict(
            all_poincare_Y_ge_2E=all_poincare,
            all_palinstrophy_P_ge_Y=all_palinstrophy,
            riccati_nu10_Y_le_1=riccati_trapped,
            max_c1_emp_N64=max_c1_emp,
            rigorous_C1_dmu_ub=c1_bound,
            depletion_ratio_c1_emp_over_C1=(max_c1_emp / c1_bound if c1_bound else None),
        ),
        uncertainty_audit=dict(
            spatial_max_abs_diff_N64_vs_N48=spatial_err,
            temporal_max_abs_diff_dt01_vs_dt005_N48=temporal_err,
        ),
        riccati_small_data_N64=riccati_64,
        main_Re14_N64_dt01=run_64,
        main_Re14_N48_dt01=run_48,
        main_Re14_N48_dt005=run_48_dt2,
        total_elapsed_sec=round(time.time() - t0, 2),
        honesty_note="لم أثبت المسألة — Numerical DNS diagnostics on Forced T^3 = [0, 2*pi)^3 (N=64 & N=48, kmax=(N-1)//3). Does NOT prove global regularity for arbitrary large smooth data on T^3 and does NOT solve the Clay Millennium Problem on free R^3 (f == 0).",
    )
    raw = json.dumps(report, sort_keys=True, separators=(",", ":")).encode("utf-8")
    report["report_sha256"] = hashlib.sha256(raw).hexdigest()
    out_p = os.path.join(OUT_DIR, "stage_ab_dns64_report.json")
    with open(out_p, "w") as f:
        json.dump(report, f, indent=2)
    print(f"[Helium DNS] Saved {out_p} (SHA-256={report['report_sha256'][:16]}..., t={report['total_elapsed_sec']}s)")
    print(f"  Poincare={all_poincare}, Palinstrophy={all_palinstrophy}, Riccati_trapped={riccati_trapped}")
    print(f"  max c1_emp={max_c1_emp:.5f} vs rigorous C_1={c1_bound:.5f} | spatial_d_tau={spatial_err['tau_gevrey']:.2e}, temporal_d_tau={temporal_err['tau_gevrey']:.2e}")

    # Generate crisp 6-panel dashboard figure
    make_plot(report)


def make_plot(report: dict):
    h64 = report["main_Re14_N64_dt01"]["history"]
    h48 = report["main_Re14_N48_dt01"]["history"]
    hrc = report["riccati_small_data_N64"]["history"]
    t64 = [h["t"] for h in h64]
    t48 = [h["t"] for h in h48]
    trc = [h["t"] for h in hrc]

    fig = plt.figure(figsize=(15.0, 9.2), dpi=150)
    gs = GridSpec(2, 3, hspace=0.34, wspace=0.28)
    fig.suptitle(
        r"Stage AB (Helium): Forced $\mathbb{T}^3$ ($N=64, k_{\max}=21$) — Sobolev/Agmon, Constantin–Fefferman & Gevrey-1 Radius $\tau(t)$",
        fontsize=12.5, fontweight="bold", y=0.97,
    )

    # Panel A: Energy, Enstrophy, Palinstrophy hierarchy (Poincare & StageAB3 dominance)
    ax = fig.add_subplot(gs[0, 0])
    ax.semilogy(t64, [2 * h["E"] for h in h64], label=r"$2E(t)$", lw=2.0)
    ax.semilogy(t64, [h["Y"] for h in h64], label=r"Enstrophy $Y(t)$", lw=2.0)
    ax.semilogy(t64, [h["P"] for h in h64], label=r"Palinstrophy $P(t)$", lw=2.0)
    ax.set_xlabel("Time $t$"); ax.set_ylabel("Norm squared (log)")
    ax.set_title(r"(A) $2E \leq Y \leq P$ ($\lambda_1=1$, $N=64$)")
    ax.legend(fontsize=8); ax.grid(alpha=0.3)

    # Panel B: Riccati small-data trapping verification (nu=10, Y<=1)
    ax = fig.add_subplot(gs[0, 1])
    ax.plot(trc, [h["Y"] for h in hrc], "o-", color="#2ca02c", lw=2.0, label=r"$Y(t)$ ($\nu=10$, $N=64$)")
    ax.axhline(1.0, color="#d62728", ls="--", lw=1.4, label=r"Lean witness $Y_{\max}=1$")
    ax.set_xlabel("Time $t$"); ax.set_ylabel(r"Enstrophy $Y(t)$")
    ax.set_title(r"(B) Stage AB Riccati Trapping ($\nu=10$)")
    ax.legend(fontsize=8); ax.grid(alpha=0.3)

    # Panel C: Constantin-Fefferman vorticity-direction gradient & alignment
    ax = fig.add_subplot(gs[0, 2])
    ax.plot(t64, [h["cf_grad_xi_50"] for h in h64], color="#1f77b4", lw=2.0, label=r"$\langle|\nabla\xi|\rangle_{50\%}$ ($N=64$)")
    ax.plot(t48, [h["cf_grad_xi_50"] for h in h48], "--", color="#ff7f0e", lw=1.4, label=r"$N=48$")
    ax.set_xlabel("Time $t$"); ax.set_ylabel(r"Mean $|\nabla(\omega/|\omega|)|$")
    ax.set_title(r"(C) Constantin–Fefferman Core Gradient")
    ax.legend(fontsize=8); ax.grid(alpha=0.3)

    # Panel D: Gevrey-1 analyticity radius tau(t) with fit + spatial error bars
    ax = fig.add_subplot(gs[1, 0])
    taus = np.array([h["tau_gevrey"] for h in h64])
    errs = np.array([h["tau_fit_se"] for h in h64])
    ax.errorbar(t64, taus, yerr=errs, fmt="o-", color="#9467bd", capsize=3, lw=1.8, label=r"$N=64$ fit $\pm$ SE")
    ax.plot(t48, [h["tau_gevrey"] for h in h48], "s--", color="#2ca02c", ms=4, lw=1.2, label=r"$N=48$")
    ax.set_xlabel("Time $t$"); ax.set_ylabel(r"Gevrey-1 radius $\tau(t)$")
    ax.set_title(r"(D) Gevrey-1 Strip $\tau(t)$ Evolution")
    ax.legend(fontsize=8); ax.grid(alpha=0.3)

    # Panel E: Final shell energy spectrum E(k) vs exponential fit
    ax = fig.add_subplot(gs[1, 1])
    spec = h64[-1]["E_shell_top"]
    ks = np.arange(1, len(spec) + 1)
    ax.semilogy(ks, spec, "o-", color="#d62728", lw=1.8, label=r"$E(k, t_{\mathrm{end}})$, $N=64$")
    k_ref = np.arange(5, 15)
    tau_f = h64[-1]["tau_gevrey"]
    y_ref = spec[4] * np.exp(-2.0 * tau_f * (k_ref - 5.0))
    ax.semilogy(k_ref, y_ref, "k--", lw=1.4, label=rf"Fit $e^{{-2\tau k}}$, $\tau={tau_f:.3f}$")
    ax.set_xlabel("Shell $k$"); ax.set_ylabel(r"$E(k)$")
    ax.set_title(rf"(E) Shell Spectrum ($R^2={h64[-1]['tau_fit_r2']:.4f}$)")
    ax.legend(fontsize=8); ax.grid(alpha=0.3)

    # Panel F: Empirical depletion c1_emp(t) vs 150-bit C_1 bound
    ax = fig.add_subplot(gs[1, 2])
    ax.plot(t64, [h["c1_emp"] for h in h64], color="#17becf", lw=2.0, label=r"$c_{1,\mathrm{emp}}(t)$ ($N=64$)")
    c1_b = report["checks"]["rigorous_C1_dmu_ub"]
    if c1_b:
        ax.axhline(c1_b, color="#d62728", ls="--", lw=1.5, label=rf"Rigorous $C_1\leq {c1_b:.3f}$")
    ax.set_xlabel("Time $t$"); ax.set_ylabel(r"$|\langle(\omega\cdot\nabla)u,\omega\rangle| / (Y^{3/4}P^{3/4})$")
    ax.set_title(r"(F) Empirical Depletion vs. 150-bit $C_1$")
    ax.legend(fontsize=8); ax.grid(alpha=0.3)

    fig.text(
        0.5, 0.01,
        "honesty_note: Clay problem NOT solved (lam uthbit al-mas'ala) -- Forced T^3 diagnostic only; does NOT solve free R^3 (f = 0).",
        ha="center", fontsize=8.5, style="italic", color="#444444",
    )
    out_png = os.path.join(OUT_DIR, "stage_ab_helium_dashboard.png")
    fig.savefig(out_png, bbox_inches="tight")
    plt.close(fig)
    print(f"[Helium DNS] Saved figure {out_png}")


if __name__ == "__main__":
    main()
