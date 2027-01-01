#!/usr/bin/env python3
"""
abc_plot_7sol_bistability_morse_dashboard.py — Generate crisp 6-panel publication
dashboard for Breakthroughs C & D on Forced T^3 (f = nu * u_ABC != 0):
  - Panel A: Bifurcation diagram Re in [7, 20] (u_ABC, u_2^+, u_2^-, Re_SN, Re_TC, CAPs)
  - Panel B: Kantorovich 2*Y0*Z2 & r* tightness (K12p5 vs K14p5 + 21-pair separation)
  - Panel C: Zero-gap D_4 5-irrep max kappa & max dball*||M_t^{-1}|| (u_2^+ & u_2^-, 9,888 DOFs)
  - Panel D: Certified Morse index & leading spectrum across all 5 D_4 irreps at Re=9
  - Panel E: Unconstrained 24^3 IF-RK4 heteroclinic edge-state shooting (numerical only)
  - Panel F: Lower branch u_2^- approaching transcritical Re_TC vs Re(lam_1(L_uABC, E))

Output: ns_helium_lab/abc_sharp_thresholds/abc_7sol_bistability_morse_dashboard.png
honesty_note: لم أثبت المسألة — Forced T^3 (f = nu * u_ABC != 0) only;
ZERO transfer to Clay Millennium free R^3 (f == 0).
"""
import glob
import json
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.gridspec as gridspec
import numpy as np

OUT_DIR = os.path.dirname(os.path.abspath(__file__))


def main():
    summ = json.load(open(os.path.join(OUT_DIR, "abc_u2_bistability_morse_summary_Re9.json"), encoding="utf-8"))
    pair12 = json.load(open(os.path.join(OUT_DIR, "abc_d4_7sol_summary_cert.json"), encoding="utf-8"))["rows"][0]
    lower_curve = json.load(open(os.path.join(OUT_DIR, "abc_d4_lower_branch_curve_K30.json"), encoding="utf-8"))
    upper_dns = json.load(open(os.path.join(OUT_DIR, "abc_d4_bistability_dns24.json"), encoding="utf-8"))
    het = json.load(open(os.path.join(OUT_DIR, "abc_d4_7sol_heteroclinic_dns24.json"), encoding="utf-8"))
    cap_m12 = json.load(open(os.path.join(OUT_DIR, "abc_d4_lower_nonuniqueness_Re9_K12p5.json"), encoding="utf-8"))["results"][0]
    cap_m14 = json.load(open(os.path.join(OUT_DIR, "abc_d4_lower_nonuniqueness_Re9_K14p5.json"), encoding="utf-8"))["results"][0]
    cap_p = {
        r["Re"]: r
        for p in glob.glob(os.path.join(OUT_DIR, "abc_d4_nonuniqueness_Re*_K12p5.json"))
        for r in [json.load(open(p, encoding="utf-8"))["results"][0]]
    }

    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 8.9,
        "axes.titlesize": 10.0,
        "axes.titleweight": "bold",
        "axes.grid": True,
        "grid.alpha": 0.25,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    c_navy = "#16324f"
    c_teal = "#0f766e"
    c_amber = "#d97706"
    c_crimson = "#b91c1c"
    c_indigo = "#4338ca"
    c_slate = "#64748b"

    fig = plt.figure(figsize=(18.2, 10.6), dpi=160)
    fig.patch.set_facecolor("#fbfcfe")
    outer = gridspec.GridSpec(
        2, 3, figure=fig, hspace=0.34, wspace=0.30,
        left=0.052, right=0.942, top=0.912, bottom=0.095,
    )

    # ------------------------------------------------------------------
    # Panel A: Bifurcation Diagram Re in [7, 20.5]
    # ------------------------------------------------------------------
    ax = fig.add_subplot(outer[0, 0])
    ax.set_title("A. Forced 3D ABC $D_4$ Bifurcation Diagram", pad=8)

    # Shaded certified u_ABC linearly stable regime
    ax.axvspan(7.0, 12.5, color="#e0f2fe", alpha=0.55, label=r"$u_{\mathrm{ABC}}$ cert. stable ($Re \leq 12.5$)")
    ax.axvspan(12.5, 13.5, color="#fef3c7", alpha=0.55, label=r"$Re_{\mathrm{lin}} \in [12.5, 13.5]$ (Hopf $T_1$)")

    # u_ABC trivial branch
    ax.plot([7.0, 12.5], [0, 0], color=c_navy, lw=2.6, label=r"$u_{\mathrm{ABC}}$ (Morse 0, cert.)")
    ax.plot([12.5, 20.5], [0, 0], color=c_navy, lw=1.8, ls="--", alpha=0.75)

    # Upper branch continuation (numerical 16^3: [Re, w_L2, w_H1, res_L2])
    ub_pts = upper_dns["branch_points_N16"]
    re_u = [p[0] for p in ub_pts]
    h1_u = [p[2] for p in ub_pts]
    ax.plot(re_u, h1_u, color=c_teal, lw=1.9, alpha=0.85, label=r"$u_2^+$ ($16^3$ cont., num.)")

    # Lower branch continuation (numerical K^2<=30)
    lb_pts = lower_curve["branch_points_Re_h1"]
    re_l = [p[0] for p in lb_pts]
    h1_l = [p[1] for p in lb_pts]
    ax.plot(re_l, h1_l, color=c_crimson, lw=1.9, ls="--", alpha=0.88, label=r"$u_2^-$ ($K^2\!\leq\!30$ cont., num.)")

    # Certified CAP points
    for r_val in sorted(cap_p.keys()):
        h_v = 0.5 * sum(cap_p[r_val]["w_H1_interval"])
        ax.scatter([r_val], [h_v], s=56, color=c_teal, edgecolor="white", lw=0.8, zorder=5)
    ax.scatter([9.0], [0.5 * sum(cap_m14["w_H1_interval"])], s=78, marker="D",
               color=c_crimson, edgecolor="white", lw=0.9, zorder=6,
               label=r"CAP $u_2^-$ ($K_{14.5}$, Morse 1)")
    ax.scatter([9.0], [0.5 * sum(cap_p[9.0]["w_H1_interval"])], s=78, marker="o",
               color=c_teal, edgecolor="black", lw=0.8, zorder=6,
               label=r"CAP $u_2^+$ ($K_{12.5}$, Morse 0)")

    # Vertical callouts
    ax.axvline(9.0, color=c_indigo, lw=1.0, ls=":", alpha=0.8)
    ax.annotate("Re=9: 7 exact solns\n4 attractors + 3 saddles", xy=(9.0, 0.289), xytext=(9.6, 0.12),
                fontsize=7.3, fontweight="bold", color=c_indigo,
                bbox=dict(boxstyle="round,pad=0.22", fc="white", ec=c_indigo, alpha=0.92),
                arrowprops=dict(arrowstyle="->", color=c_indigo, lw=1.0))
    ax.annotate(r"$Re_{\mathrm{SN}}\approx 7.82$", xy=(7.85, 0.452), xytext=(7.08, 0.87),
                fontsize=7.3, color=c_slate,
                arrowprops=dict(arrowstyle="->", color=c_slate, lw=0.9))
    ax.annotate(r"$Re_{\mathrm{TC}}\approx 19.0$" + "\n(num.)", xy=(19.0, 0.0), xytext=(16.5, 0.25),
                fontsize=7.2, color=c_slate,
                arrowprops=dict(arrowstyle="->", color=c_slate, lw=0.9))

    ax.set_xlim(7.0, 20.5)
    ax.set_ylim(-0.05, 0.98)
    ax.set_xlabel("Reynolds number Re")
    ax.set_ylabel(r"$\|u - u_{\mathrm{ABC}}\|_{\dot{H}^1}$")
    ax.legend(loc="upper right", fontsize=6.7, framealpha=0.92, ncol=1)

    # ------------------------------------------------------------------
    # Panel B: Kantorovich Margins (K12p5 vs K14p5) & 21-Pair Separation
    # ------------------------------------------------------------------
    ax = fig.add_subplot(outer[0, 1])
    ax.set_title("B. Kantorovich CAP Tightness & 21-Pair Disjointness (Re=9)", pad=8)

    ps = summ.get("sharp_21_pair_separation") or pair12
    cats = [
        r"$u_2^+$" + "\n" + r"$K_{12.5}$",
        r"$u_2^-$" + "\n" + r"$K_{12.5}$",
        r"$u_2^-$" + "\n" + r"$K_{14.5}$",
    ]
    k2yz_vals = [
        cap_p[9.0]["kantorovich_cap"]["kantorovich_2Y0Z2_ub"],
        cap_m12["kantorovich_cap"]["kantorovich_2Y0Z2_ub"],
        cap_m14["kantorovich_cap"]["kantorovich_2Y0Z2_ub"],
    ]
    rstar_vals = [
        cap_p[9.0]["kantorovich_cap"]["r_star_ub"],
        cap_m12["kantorovich_cap"]["r_star_ub"],
        cap_m14["kantorovich_cap"]["r_star_ub"],
    ]
    x = np.arange(len(cats))
    w = 0.36
    b1 = ax.bar(x - w / 2, k2yz_vals, width=w, color=[c_teal, c_amber, c_crimson], edgecolor="white", label=r"$2 Y_0 Z_2$ (req. $< 1$)")
    ax.axhline(1.0, color="#0f172a", ls="--", lw=1.2, label="Kantorovich threshold 1.0")
    for rect, v in zip(b1, k2yz_vals):
        ax.text(rect.get_x() + rect.get_width() / 2, v * 1.15, f"{v:.3f}\n({1/v:.1f}x)",
                ha="center", va="bottom", fontsize=7.5, fontweight="bold", color="#1e293b")
    ax.set_yscale("log")
    ax.set_ylim(0.015, 3.0)
    ax.set_xticks(x)
    ax.set_xticklabels(cats, fontsize=8.5)
    ax.set_ylabel(r"Kantorovich product $2 Y_0 Z_2$ (log)")

    ax2 = ax.twinx()
    ax2.spines["top"].set_visible(False)
    ax2.plot(x + w / 2, rstar_vals, "o-", color=c_indigo, lw=1.8, ms=7, label=r"$r^*$ ball radius ($\dot{H}^1$)")
    ax2.set_yscale("log")
    ax2.set_ylim(1e-6, 4.5e-4)
    ax2.set_ylabel(r"Certified enclosure radius $r^*$ (log)", color=c_indigo)
    ax2.tick_params(axis="y", labelcolor=c_indigo)
    offsets_b = [(0.0, 1.35, "bottom"), (0.04, 0.56, "top"), (0.0, 1.48, "bottom")]
    for xi, rv, (dx, mult, va) in zip(x + w / 2, rstar_vals, offsets_b):
        ax2.text(xi + dx, rv * mult, f"{rv:.2e}", ha="center", va=va, fontsize=7.0,
                 color=c_indigo, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.12", fc="white", ec="none", alpha=0.82))

    ax.text(0.5, 0.04,
            f"7/7 exact solutions, 21/21 disjoint H^1 balls\n"
            f"min_cross_d = {ps['min_cross_branch_d_H1_lb']:.4f} ({ps['min_cross_sep_ratio']:,.0f}x) | "
            f"min_all_21 = {ps['min_all_21_pairs_sep_ratio']:,.0f}x",
            transform=ax.transAxes, ha="center", va="bottom", fontsize=7.0,
            bbox=dict(boxstyle="round,pad=0.25", fc="#f0fdfa", ec=c_teal, alpha=0.95))
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = ax2.get_legend_handles_labels()
    ax.legend(h1 + h2, l1 + l2, loc="upper left", fontsize=6.7, framealpha=0.92)

    # ------------------------------------------------------------------
    # Panel C: Zero-Gap D_4 5-Irrep Spectral CAP Margins (9,888 DOFs)
    # ------------------------------------------------------------------
    ax = fig.add_subplot(outer[0, 2])
    ax.set_title(r"C. All 5 $D_4$ Irreps: $\kappa$ & $\delta\|M_t^{-1}\|$ (9,888 DOFs)", pad=8)

    names = [r["irrep"] for r in summ["u2_plus"]["irreps"]]
    xp = np.arange(len(names))
    bw = 0.19
    kp = [r["max_kappa_ub"] for r in summ["u2_plus"]["irreps"]]
    dp = [r["max_dball_Mt_inv_ub"] for r in summ["u2_plus"]["irreps"]]
    km = [r["max_kappa_ub"] for r in summ["u2_minus"]["irreps"]]
    dm = [r["max_dball_Mt_inv_ub"] for r in summ["u2_minus"]["irreps"]]

    ax.bar(xp - 1.5 * bw, kp, width=bw, color=c_teal, label=r"$u_2^+$ $\max\,\kappa$")
    ax.bar(xp - 0.5 * bw, dp, width=bw, color="#5eead4", edgecolor=c_teal, lw=0.6, label=r"$u_2^+$ $\max\,\delta\|M_t^{-1}\|$")
    ax.bar(xp + 0.5 * bw, km, width=bw, color=c_crimson, label=r"$u_2^-$ $\max\,\kappa$")
    ax.bar(xp + 1.5 * bw, dm, width=bw, color="#fca5a5", edgecolor=c_crimson, lw=0.6, label=r"$u_2^-$ $\max\,\delta\|M_t^{-1}\|$")
    ax.axhline(1.0, color="#0f172a", ls="--", lw=1.25, label="Limit 1.0")

    dims_lbl = [f"{r['irrep']}\n({r['deg']}x{r['dim_X1']})" for r in summ["u2_plus"]["irreps"]]
    ax.set_xticks(xp)
    ax.set_xticklabels(dims_lbl, fontsize=7.8)
    ax.set_ylim(0, 1.33)
    ax.set_ylabel("Certified upper bound (< 1 required)")
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, 0.99), fontsize=6.4, ncol=3, framealpha=0.95)
    ax.text(0.5, 0.80,
            f"Tail $|k|^2 \\geq 111$ | Total ivs: $u_2^+$={summ['u2_plus']['total_intervals']}, "
            f"$u_2^-$={summ['u2_minus']['total_intervals']} | 100% certified",
            transform=ax.transAxes, ha="center", va="bottom", fontsize=6.9,
            bbox=dict(boxstyle="round,pad=0.18", fc="white", ec=c_slate, alpha=0.92))

    # ------------------------------------------------------------------
    # Panel D: Leading Eigenvalue Real Part & Certified Morse Index
    # ------------------------------------------------------------------
    ax = fig.add_subplot(outer[1, 0])
    ax.set_title(r"D. Leading $\mathrm{Re}(\lambda)$ & Certified Morse Index (Re=9)", pad=8)

    ep = [r["top3_num_evals"][0][0] for r in summ["u2_plus"]["irreps"]]
    em = [r["top3_num_evals"][0][0] for r in summ["u2_minus"]["irreps"]]
    xd = np.arange(len(names))
    w_d = 0.34
    bars_p = ax.bar(xd - w_d / 2, ep, width=w_d, color=c_teal, edgecolor="white", label=r"$u_2^+$ (cert. Morse = 0)")
    bars_m = ax.bar(xd + w_d / 2, em, width=w_d, color=c_crimson, edgecolor="white", label=r"$u_2^-$ (cert. Morse = 1)")
    ax.axhline(0.0, color="#0f172a", lw=1.1)

    for b, val, r in zip(bars_p, ep, summ["u2_plus"]["irreps"]):
        ax.text(b.get_x() + b.get_width() / 2, val - 0.008, f"{val:.3f}\nM=0",
                ha="center", va="top", fontsize=6.6, color=c_teal, fontweight="bold")
    for b, val, r in zip(bars_m, em, summ["u2_minus"]["irreps"]):
        m_idx = r["certified_morse_index"]
        if val >= 0:
            ax.text(b.get_x() + b.get_width() / 2, val + 0.005, f"+{val:.4f}\nM={m_idx}",
                    ha="center", va="bottom", fontsize=6.9, color=c_crimson, fontweight="bold")
        else:
            ax.text(b.get_x() + b.get_width() / 2, val - 0.008, f"{val:.3f}\nM={m_idx}",
                    ha="center", va="top", fontsize=6.6, color=c_crimson, fontweight="bold")

    ax.set_xticks(xd)
    ax.set_xticklabels(names, fontsize=8.5)
    ax.set_ylim(-0.275, 0.105)
    ax.set_ylabel(r"Top eigenvalue $\mathrm{Re}(\lambda_1)$ (L11)")
    ax.legend(loc="lower left", fontsize=7.4, framealpha=0.92)
    ax.text(0.98, 0.96,
            r"4 attractors: $\{u_{\mathrm{ABC}}, u_2^{+(x,y,z)}\}$" + "\n" + r"3 saddles: $\{u_2^{-(x,y,z)}\}$",
            transform=ax.transAxes, ha="right", va="top", fontsize=7.2,
            bbox=dict(boxstyle="round,pad=0.24", fc="#fef2f2", ec=c_crimson, alpha=0.92))

    # ------------------------------------------------------------------
    # Panel E: Unconstrained 24^3 IF-RK4 Heteroclinic Shooting (num.)
    # ------------------------------------------------------------------
    ax = fig.add_subplot(outer[1, 1])
    ax.set_title(r"E. $24^3$ IF-RK4 Heteroclinic Shooting from $u_2^-$ (num. only)", pad=8)

    tr_p, tr_a = het["trajectories"][0], het["trajectories"][1]
    tp = np.array(tr_p["t"])
    ta = np.array(tr_a["t"])
    ax.semilogy(tp, tr_p["dist_u2p_H1"], color=c_teal, lw=2.1, label=r"$u_2^- + 0.01 v_1$: $\|u-u_2^+\|_{\dot{H}^1}$")
    ax.semilogy(ta, tr_a["dist_abc_H1"], color=c_navy, lw=2.1, label=r"$u_2^- - 0.01 v_1$: $\|u-u_{\mathrm{ABC}}\|_{\dot{H}^1}$")
    ax.semilogy(tp, tr_p["dist_u2m_H1"], color=c_crimson, lw=1.2, ls=":", alpha=0.75, label=r"$+0.01 v_1$: $\|u-u_2^-\|_{\dot{H}^1}$")
    ax.semilogy(ta, tr_a["dist_u2m_H1"], color=c_amber, lw=1.2, ls="--", alpha=0.75, label=r"$-0.01 v_1$: $\|u-u_2^-\|_{\dot{H}^1}$")

    ax.annotate(f"end={tr_p['dist_u2p_H1'][-1]:.2e}", xy=(tp[-1], tr_p["dist_u2p_H1"][-1]),
                xytext=(tp[-1] - 58, 0.055), fontsize=7.1, color=c_teal, fontweight="bold",
                arrowprops=dict(arrowstyle="->", color=c_teal, lw=0.9))
    ax.annotate(f"end={tr_a['dist_abc_H1'][-1]:.2e}", xy=(ta[-1], tr_a["dist_abc_H1"][-1]),
                xytext=(ta[-1] - 62, 1.3e-3), fontsize=7.1, color=c_navy, fontweight="bold",
                arrowprops=dict(arrowstyle="->", color=c_navy, lw=0.9))
    ax.set_xlabel("Time t (unconstrained DNS, kmax=7, dt=0.04)")
    ax.set_ylabel(r"$\dot{H}^1$ distance (log)")
    ax.set_ylim(1.5e-4, 1.5)
    ax.legend(loc="center left", fontsize=6.7, framealpha=0.92)
    ax.text(0.98, 0.96, rf"$\lambda_1(u_2^-, A_1) \approx +{het['lam1_u2m_A1']:.5f}$" + "\n(not certified DNS)",
            transform=ax.transAxes, ha="right", va="top", fontsize=6.9,
            bbox=dict(boxstyle="round,pad=0.22", fc="#fffbeb", ec=c_amber, alpha=0.93))

    # ------------------------------------------------------------------
    # Panel F: u_2^- approaching Re_TC vs Re(lambda_1(L_uABC, E))
    # ------------------------------------------------------------------
    ax = fig.add_subplot(outer[1, 2])
    ax.set_title(r"F. Lower Branch $u_2^-$ vs $u_{\mathrm{ABC}}$ $E$-Mode Crossing (num.)", pad=8)

    ax.plot(re_l, h1_l, "o-", color=c_crimson, ms=3.4, lw=1.9, label=r"$\|u_2^- - u_{\mathrm{ABC}}\|_{\dot{H}^1}$ ($K^2\!\leq\!30$)")
    ax.scatter([9.0], [0.5 * sum(cap_m14["w_H1_interval"])], s=76, marker="D", color=c_crimson,
               edgecolor="black", lw=0.8, zorder=6, label=r"CAP $u_2^-$ (Re=9, $K_{14.5}$)")
    ax.set_xlabel("Reynolds number Re")
    ax.set_ylabel(r"$\|u_2^- - u_{\mathrm{ABC}}\|_{\dot{H}^1}$", color=c_crimson)
    ax.tick_params(axis="y", labelcolor=c_crimson)
    ax.set_xlim(7.5, 20.6)
    ax.set_ylim(-0.02, 0.50)

    ev_probe = lower_curve["uABC_real_eval_D4_A1_probe"]
    re_e = [p[0] for p in ev_probe]
    lam_e = [p[1] for p in ev_probe]
    ax3 = ax.twinx()
    ax3.spines["top"].set_visible(False)
    ax3.plot(re_e, lam_e, "s--", color=c_indigo, ms=5.5, lw=1.8, label=r"$\lambda_{\mathrm{real}}(L_{u_{\mathrm{ABC}}}, D_4\text{-}A_1)$")
    ax3.axhline(0.0, color=c_indigo, ls=":", lw=1.0, alpha=0.8)
    ax3.set_ylabel(r"Real eigenvalue $\lambda$ in $E \downarrow D_4\text{-}A_1$", color=c_indigo)
    ax3.tick_params(axis="y", labelcolor=c_indigo)
    ax3.set_ylim(-0.032, 0.008)
    ax3.annotate("sign flip\nRe ∈ (18, 20)", xy=(19.0, 0.0), xytext=(15.4, 0.0032),
                 fontsize=7.0, fontweight="bold", color=c_indigo,
                 arrowprops=dict(arrowstyle="->", color=c_indigo, lw=0.9))

    hf1, lf1 = ax.get_legend_handles_labels()
    hf2, lf2 = ax3.get_legend_handles_labels()
    ax.legend(hf1 + hf2, lf1 + lf2, loc="lower left", fontsize=6.7, framealpha=0.92)

    # ------------------------------------------------------------------
    # Title & ASCII Honesty Footer
    # ------------------------------------------------------------------
    fig.suptitle(
        "Breakthroughs C & D — Forced 3D ABC Flow on T^3 at Re=9.0: Certified 7 Exact Smooth Solutions, "
        "4 Attractors & 3 Codim-1 Edge-State Saddles (Zero Symmetry Gap, 9,888 DOFs + Tail |k|^2 >= 111)",
        fontsize=11.4, fontweight="bold", color=c_navy, y=0.968,
    )
    fig.text(
        0.5, 0.026,
        "HONESTY GATE (lam uthbit al-mas'ala): Forced T^3 = [0, 2pi)^3 ONLY (f = nu * u_ABC != 0). "
        "Does NOT solve the Clay Millennium Navier-Stokes problem on free R^3 (f == 0).\n"
        "Panels A curves, E (24^3 IF-RK4), and F (K^2<=30) are numerical only; "
        "CAP markers & Panels B/C/D (9,888/9,888 DOFs + tail |k|^2>=111) are interval-certified.",
        ha="center", va="center", fontsize=7.6, color="#7f1d1d", fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.32", fc="#fef2f2", ec="#b91c1c", lw=1.0),
    )

    out_png = os.path.join(OUT_DIR, "abc_7sol_bistability_morse_dashboard.png")
    fig.savefig(out_png, dpi=160)
    plt.close(fig)
    print(f"[SAVED] {out_png}")


if __name__ == "__main__":
    main()
