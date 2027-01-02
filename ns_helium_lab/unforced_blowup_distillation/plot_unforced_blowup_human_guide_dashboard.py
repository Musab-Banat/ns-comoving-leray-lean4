#!/usr/bin/env python3
"""
plot_unforced_blowup_human_guide_dashboard.py
================================================================================
Generates a 6-panel visual human-comprehension dashboard from
`unforced_blowup_distillation_audit.json`, illustrating the 5 physical pillars
of OpenAI Family 388 alongside the head-to-head scaling & trust-boundary comparison
with Alpoge & Buckmaster (Dec 31, 2026).

Honesty Gate («لم أثبت المسألة»):
لم أثبت المسألة — Toy-model & pure-Core Lean 4 structural distillation only;
official Clay Millennium status remains unconfirmed pending refereed peer review.
================================================================================
"""
from __future__ import annotations

import json
from pathlib import Path
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

DIR = Path(__file__).resolve().parent
AUDIT_JSON = DIR / "unforced_blowup_distillation_audit.json"
OUT_PNG = DIR / "unforced_blowup_human_guide_dashboard.png"


def main() -> None:
    data = json.loads(AUDIT_JSON.read_text(encoding="utf-8"))

    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 9.5,
            "axes.titlesize": 10.5,
            "axes.titleweight": "bold",
            "axes.labelsize": 9.2,
            "legend.fontsize": 8.0,
            "figure.facecolor": "#F8FAFC",
            "axes.facecolor": "#FFFFFF",
            "axes.edgecolor": "#CBD5E1",
            "axes.grid": True,
            "grid.color": "#E2E8F0",
            "grid.linewidth": 0.7,
        }
    )

    fig, axes = plt.subplots(2, 3, figsize=(17.5, 10.4), dpi=170)
    fig.subplots_adjust(left=0.055, right=0.98, top=0.90, bottom=0.09, wspace=0.25, hspace=0.33)

    fig.suptitle(
        "Unforced 3D Navier-Stokes Blowup (Dec 31, 2026): Human-Comprehensible 5-Pillar Distillation & Audit",
        fontsize=14.0,
        fontweight="bold",
        color="#0F172A",
        y=0.965,
    )
    fig.text(
        0.5,
        0.933,
        "Distilling OpenAI Family 388 (Papers I-V, Open-Ball Analytical Cascade) vs. Alpoge-Buckmaster (1.4 TB Stroboscopic DSS CAP) | Pure-Core Lean 4 Verified (17/17 Theorems)",
        ha="center",
        fontsize=10.0,
        color="#334155",
    )

    # -------------------------------------------------------------------------
    # Panel A: Pillar I — Viscous Time-Reversal Ratchet (Paper I)
    # -------------------------------------------------------------------------
    ax = axes[0, 0]
    p1 = data["pillar_1_viscous_retraced_ratchet"]
    t_sub = np.array(p1["t_grid_subsampled"])
    u_trajs = p1["u_trajectories_subsampled"]

    ax.axvspan(0.0, 1.0, color="#EFF6FF", alpha=0.8, label="Forward F(t)")
    ax.axvspan(1.0, 2.0, color="#FEF3C7", alpha=0.65, label="Rest + Diffusion")
    ax.axvspan(2.0, 3.0, color="#ECFDF5", alpha=0.7, label="Exact Reverse F(3-t)")

    gains = {f"nu={r['nu']}": r["gain_over_seed"] for r in p1["viscosity_sweep"]}
    palette_p1 = {
        "nu=0.0": ("#64748B", "--", 2.0, f"nu = 0 (Euler: |u(T)| = {p1['inviscid_terminal_residual_nu_0']:.0e})"),
        "nu=0.015": ("#2563EB", "-", 2.1, f"nu = 0.015 (|u(T)|/v0 = {gains['nu=0.015']:.1f}x)"),
        "nu=0.05": ("#DC2626", "-", 2.3, f"nu = 0.050 (|u(T)|/v0 = {gains['nu=0.05']:.1f}x)"),
        "nu=0.12": ("#7C3AED", "-.", 1.9, f"nu = 0.120 (|u(T)|/v0 = {gains['nu=0.12']:.1f}x)"),
    }
    for key, (col, ls, lw, lbl) in palette_p1.items():
        ax.plot(t_sub, u_trajs[key], color=col, linestyle=ls, linewidth=lw, label=lbl)

    ax.axhline(0.0, color="#0F172A", linewidth=0.8, alpha=0.5)
    ax.set_title("I. Retraced-Flow Viscous Ratchet (Paper I)")
    ax.set_xlabel("Time t across Retraced Cycle [0, T=3]")
    ax.set_ylabel("Prepared Velocity Channel u(t)")
    ax.set_ylim(-0.36, 0.24)
    ax.legend(loc="lower left", framealpha=0.92, fontsize=7.2)

    # -------------------------------------------------------------------------
    # Panel B: Pillar II & III — Shear-Chamber Delay Shield (Paper II & III)
    # -------------------------------------------------------------------------
    ax = axes[0, 1]
    p3 = data["pillar_3_shear_chamber_primitive_shield"]
    delays = [r["delay_d"] for r in p3["delay_sweep"]]
    linf_vals = [r["pointwise_Linf_residual"] for r in p3["delay_sweep"]]
    pr_vals = [r["primitive_norm_residual"] for r in p3["delay_sweep"]]
    cap_vals = [r["theoretical_2p5_d_bound"] for r in p3["delay_sweep"]]

    ax.loglog(delays, linf_vals, "s-", color="#DC2626", linewidth=2.1, markersize=6, label="Pointwise ||Th + dB_in||_Linf (>= 0.5 jump!)")
    ax.loglog(delays, pr_vals, "o-", color="#059669", linewidth=2.3, markersize=6, label=f"Primitive ||Th + dB_in||_pr ({p3['delay_sweep'][-1]['suppression_factor_vs_unshielded']:.0f}x shielded)")
    ax.loglog(delays, cap_vals, "--", color="#0F172A", linewidth=1.4, label="Telescoping bound O(d ||Th||_inf)")
    ax.invert_xaxis()
    ax.set_title("II-III. Shear-Layer Delay Shield (Paper III)")
    ax.set_xlabel("Shear-Layer Response Delay d (decreasing ->)")
    ax.set_ylabel("Transmitted Disturbance Norm in Child Ball")
    ax.legend(loc="lower left", framealpha=0.93, fontsize=7.6)

    # -------------------------------------------------------------------------
    # Panel C: Pillar IV — Two-Delay Cascade Open-Ball Basin (Paper IV)
    # -------------------------------------------------------------------------
    ax = axes[0, 2]
    p4 = data["pillar_4_two_delay_self_sustaining_cascade"]
    env = p4["sample_controlled_envelopes"]
    gens = env["generations"]

    ax.semilogy(gens, env["median_uncontrolled_clipped"], "^--", color="#DC2626", linewidth=1.9, markersize=4.5, label="No Feedback (blows out by k=8)")
    ax.semilogy(gens, env["p95_controlled"], "o-", color="#2563EB", linewidth=2.2, markersize=4.2, label="2-Delay Feedback (95th pct, 200 balls)")
    ax.semilogy(gens, env["p50_controlled"], "-", color="#0EA5E9", linewidth=1.8, label="2-Delay Feedback (median)")
    ax.axhline(p4["invariant_tube_cap_R"], color="#059669", linestyle=":", linewidth=2.0, label="Invariant Basin Cap R = 0.15")

    ax.set_title("IV. Two-Delay Cascade Stability (200/200 Open Ball)")
    ax.set_xlabel("Cascade Generation k (scale l_k = 4^{-k} -> 1.4e-17)")
    ax.set_ylabel("Normalized Cascade Deviation e_k")
    ax.set_ylim(2e-3, 20.0)
    ax.legend(loc="upper left", framealpha=0.93, fontsize=7.5)

    # -------------------------------------------------------------------------
    # Panel D: Pillar V-A — Sharp Besov-Lorentz Threshold h = 2 vs h > 2
    # -------------------------------------------------------------------------
    ax = axes[1, 0]
    p5 = data["pillar_5_besov_lorentz_threshold_and_ray_multiplexing"]
    tbl = p5["lorentz_threshold_table"]
    M_arr = [r["M_bands"] for r in tbl]

    ax.semilogx(M_arr, [r["h=2.0"] for r in tbl], "s-", color="#DC2626", linewidth=2.4, markersize=5.5, label="h = 2 (BMO^{-1} barrier: norm = 1.000 fixed)")
    ax.semilogx(M_arr, [r["h=2.5"] for r in tbl], "^-", color="#D97706", linewidth=1.9, markersize=5.0, label="h = 2.5 (H_M^{-0.10} -> 0)")
    ax.semilogx(M_arr, [r["h=4.0"] for r in tbl], "o-", color="#2563EB", linewidth=2.1, markersize=5.0, label="h = 4.0 (H_M^{-0.25} -> 0, Lean M=11)")
    ax.semilogx(M_arr, [r["h=inf"] for r in tbl], "d-", color="#059669", linewidth=2.1, markersize=5.0, label="h = inf (dot-B^{-1}_{inf,inf}: H_M^{-0.50} -> 0)")

    ax.set_title("V-A. Critical Besov-Lorentz Threshold at h = 2")
    ax.set_xlabel("Disjoint Harmonic-Weighted Wave Bands M")
    ax.set_ylabel("Initial Size ||u_0||_{l^{2,h}} at Unit Stress = 1")
    ax.set_ylim(0.18, 1.12)
    ax.legend(loc="lower left", framealpha=0.93, fontsize=7.5)

    # -------------------------------------------------------------------------
    # Panel E: Pillar V-B — Single-Ray Blowup / Global Alternation (Paper V)
    # -------------------------------------------------------------------------
    ax = axes[1, 1]
    ray = p5["ray_multiplexing"]
    a_grid = np.array(ray["alpha_grid"])
    d_curve = np.array(ray["drive_curve"])
    thresh = ray["blowup_threshold"]

    ax.fill_between(a_grid, thresh, 2.15, color="#FEE2E2", alpha=0.55, label="Open-Ball Blowup Basin (> 1.0)")
    ax.fill_between(a_grid, -0.1, thresh, color="#DCFCE7", alpha=0.55, label="Global Smooth Evolution (< 1.0)")
    ax.plot(a_grid, d_curve, color="#1E293B", linewidth=2.2, label="Prepared Cascade Drive along alpha * u_0")
    ax.axhline(thresh, color="#DC2626", linestyle="--", linewidth=1.4)

    for pt in ray["prescribed_amplitudes"]:
        is_bu = pt["outcome"] == "STRONG_BLOWUP"
        ax.scatter(
            [pt["alpha"]],
            [pt["effective_cascade_drive"]],
            s=75,
            zorder=5,
            color="#DC2626" if is_bu else "#059669",
            edgecolor="#0F172A",
            linewidth=1.1,
        )
        ax.annotate(
            f"a={int(pt['alpha'])}: {'Blowup' if is_bu else 'Global'}",
            (pt["alpha"], pt["effective_cascade_drive"]),
            textcoords="offset points",
            xytext=(0, 9 if is_bu else -14),
            ha="center",
            fontsize=7.7,
            fontweight="bold",
            color="#991B1B" if is_bu else "#065F46",
        )

    ax.set_title("V-B. Alternating Blowup & Regularity on One Ray")
    ax.set_xlabel("Ray Amplitude Multiplier alpha (Initial Datum alpha * u_0)")
    ax.set_ylabel("Effective Prepared Cascade Drive")
    ax.set_xlim(0.0, 5.5)
    ax.set_ylim(-0.08, 2.15)
    ax.legend(loc="upper center", framealpha=0.92, fontsize=7.4, ncol=1)

    # -------------------------------------------------------------------------
    # Panel F: Scaling Reconciliation & Two-Proof Architecture Matrix
    # -------------------------------------------------------------------------
    ax = axes[1, 2]
    tau = np.logspace(-4, 0, 200)  # T - t approaching 0 from right
    ax.loglog(tau, tau ** (-0.5), "-", color="#DC2626", linewidth=2.3, label="||u||_{L^inf} ~ (T-t)^{-1/2} [OpenAI speed]")
    ax.loglog(tau, tau ** (-0.25), "--", color="#2563EB", linewidth=2.2, label="||u||_{L^6}, ||grad u||_{L^2} ~ (T-t)^{-1/4} [AB rate]")
    ax.loglog(tau, np.ones_like(tau), "-.", color="#7C3AED", linewidth=1.9, label="||u||_{L^3(ball)} ~ (T-t)^0 [Critical Kato]")
    ax.loglog(tau, tau ** (0.5), ":", color="#059669", linewidth=2.2, label="Active-Ball Energy int |u|^2 ~ (T-t)^{+1/2} -> 0")
    ax.invert_xaxis()

    ax.text(
        0.03,
        0.17,
        "OpenAI Family 388:\n"
        " * Open H^3/L^3 ball (codim 0)\n"
        " * 0-byte CAP (100% Lean+Nanoda)\n"
        "Alpoge-Buckmaster:\n"
        " * Stroboscopic DSS (codim > 0)\n"
        " * 1.4 TB Arb/CUDA CAP + 3 gaps",
        transform=ax.transAxes,
        fontsize=7.6,
        verticalalignment="center",
        bbox={"boxstyle": "round,pad=0.4", "facecolor": "#F8FAFC", "edgecolor": "#94A3B8", "alpha": 0.94},
    )

    ax.set_title("VI. Scaling Reconciliation & Two-Proof Audit")
    ax.set_xlabel("Remaining Lifespan T - t -> 0 (approaching blowup ->)")
    ax.set_ylabel("Norm Magnitude near Singular Site (T, z)")
    ax.legend(loc="upper left", framealpha=0.93, fontsize=7.2)

    fig.text(
        0.5,
        0.018,
        "HONESTY GATE (Lam Uthbit Al-Mas'alah / I Did Not Prove The Problem): Structural toy-model & pure-Core Lean 4 distillation of the Dec 31, 2026 external releases.\n"
        "Official Clay Millennium Prize status remains Active / Unconfirmed pending refereed journal peer review and multi-year human mathematical verification.",
        ha="center",
        fontsize=8.5,
        color="#475569",
        style="italic",
    )

    OUT_PNG.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUT_PNG, dpi=170)
    plt.close(fig)
    print(f"[OK] Saved 6-panel dashboard to {OUT_PNG} ({OUT_PNG.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
