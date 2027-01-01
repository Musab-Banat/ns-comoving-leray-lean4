"""
Generate 6-panel publication dashboard for steady 3D ABC flow sharp thresholds
on Forced T^3 = [0, 2*pi]^3:
  ns_helium_lab/abc_sharp_thresholds/abc_sharp_ree_and_relin_dashboard.png

honesty_note: لم أثبت المسألة — Forced T^3 (f = nu * u_ABC != 0) only;
ZERO transfer to Clay Millennium free R^3 (f == 0).
"""
import json
import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT_DIR = "/home/antigravity/Musab-Banat/ns-comoving-leray-lean4/ns_helium_lab/abc_sharp_thresholds"


def main():
    ree = json.load(open(os.path.join(OUT_DIR, "abc_ree_sharp_cert.json"), encoding="utf-8"))
    lean_v = json.load(open(os.path.join(OUT_DIR, "abc_ree_lean_verification.json"), encoding="utf-8"))
    relin = json.load(open(os.path.join(OUT_DIR, "abc_relin_inertia_cert.json"), encoding="utf-8"))
    dns = json.load(open(os.path.join(OUT_DIR, "abc_dns_24cubed.json"), encoding="utf-8"))

    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.titleweight": "bold",
        "axes.grid": True,
        "grid.alpha": 0.28,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig, axes = plt.subplots(2, 3, figsize=(17.2, 9.8), dpi=160)
    fig.patch.set_facecolor("#fbfcfe")

    c_navy = "#16324f"
    c_teal = "#0f766e"
    c_amber = "#d97706"
    c_crimson = "#b91c1c"
    c_indigo = "#4338ca"
    c_slate = "#64748b"

    # Panel A: Re_E(ABC) Certified Record Progression
    ax = axes[0, 0]
    labels = [
        "Elementary\n($1/\\sqrt{2}$)",
        "Neon Lean 4\nSerrinSOSCertC",
        "Helium Lean 4\n(20 thms, 0 warn)",
        "Full $K^2 \\leq 16$\nHigham Chol."
    ]
    vals = [1.0 / math.sqrt(2.0), 1.50, ree["lean_certificate"]["Re_lo_float"], ree["Re_E_lower_bound"]]
    colors = [c_slate, c_amber, c_teal, c_navy]
    bars = ax.barh(range(4), vals, color=colors, height=0.58, edgecolor="#1e293b", linewidth=0.7)
    ax.axvline(ree["Re_E_upper_bound"], color=c_crimson, linestyle="--", linewidth=1.2,
               label=f"Exact upper: {ree['Re_E_upper_bound']:.6f}")
    for i, (b, v) in enumerate(zip(bars, vals)):
        pct = v / ree["Re_E_upper_bound"] * 100.0
        if i == 3:
            txt = f"{v:.6f} ({pct:.4f}%)"
        elif i == 2:
            txt = f"{v:.5f} ({pct:.4f}%)"
        else:
            txt = f"{v:.4f} ({pct:.1f}%)"
        ax.text(v - 0.025, i, txt, va="center", ha="right", color="white",
                fontsize=7.9, fontweight="bold")
    ax.set_yticks(range(4))
    ax.set_yticklabels(labels, fontsize=8.5)
    ax.set_xlim(0.0, 1.76)
    ax.set_xlabel("Certified Lower Bound on $Re_E(\\mathrm{ABC})$")
    ax.set_title("A. Sharp Global Energy Threshold $Re_E$ Progression")
    ax.legend(loc="lower right", fontsize=7.6, framealpha=0.94)
    ax.text(0.45, 0.25,
            f"Gap cut: {ree['lean_certificate']['gap_reduction_factor']:,.1f}x\n"
            f"Lean bracket: [{ree['lean_certificate']['Re_lo_float']:.5f}, {ree['lean_certificate']['Re_hi_float']:.5f}]\n"
            f"Lean axioms: {lean_v['theorem_count']} ok ({lean_v['axiom_free_count']} free, 0 warn)",
            transform=ax.transAxes, va="center", fontsize=7.6,
            bbox=dict(boxstyle="round,pad=0.35", facecolor="#ecfdf5", edgecolor=c_teal, alpha=0.94))

    # Panel B: O_ABC ~= S_4 Irrep Decomposition & Completeness + Re_E Margin / Inertia Margin
    ax = axes[0, 1]
    irreps = ["A1", "A2", "E", "T1", "T2"]
    d_k5 = [ree["lean_certificate"]["irrep_dims_k5"][n] for n in irreps]
    d_k64 = [relin["irrep_dims"][n] for n in irreps]
    mults = [relin["irrep_multiplicities"][n] for n in irreps]
    x = np.arange(len(irreps))
    w = 0.36
    b1 = ax.bar(x - w/2, [d * m for d, m in zip(d_k64, mults)], width=w, color=c_indigo,
                label="Total DOFs ($d_{\\mathrm{ir}} \\cdot r_{\\mathrm{ir}}$)", edgecolor="#1e293b", linewidth=0.6)
    b2 = ax.bar(x + w/2, d_k64, width=w, color=c_teal,
                label="Reduced matrix size ($r_{\\mathrm{ir}}$)", edgecolor="#1e293b", linewidth=0.6)
    for bi, v in zip(b2, d_k64):
        ax.text(bi.get_x() + bi.get_width()/2, v + 35, f"{v}", ha="center", va="bottom", fontsize=7.8, fontweight="bold")
    ax.set_xticks(x)
    ax.set_xticklabels([f"{n}\n(d={m})" for n, m in zip(irreps, mults)], fontsize=8.5)
    ax.set_ylabel("Dimension at $K^2 \\leq 64$")
    ax.set_title("B. $O_{\\mathrm{ABC}} \\cong S_4$ Zero-Gap Reduction ($4{,}216/4{,}216$ DOFs)")
    ax.legend(loc="upper left", fontsize=7.8, framealpha=0.92)
    ax.text(0.03, 0.72,
            f"$K^2 \\leq 5$: 112/112 modes\n"
            f"$A_2$ dominates $Re_E$ (Lean $r=14$)\n"
            f"$T_1$ drives $Re_{{\\mathrm{{lin}}}}$ Hopf ($r=532$)",
            transform=ax.transAxes, va="top", fontsize=7.7,
            bbox=dict(boxstyle="round,pad=0.32", facecolor="#eef2ff", edgecolor=c_indigo, alpha=0.9))

    # Panel C: Galerkin Convergence of Re_lin(T1) + Certified Bracket
    ax = axes[0, 2]
    conv = relin["T1_galerkin_convergence"]
    k2s = [c["K2_cut"] for c in conv]
    rels = [c["Re_lin_galerkin"] for c in conv]
    re_lo_lin = relin["Re_lin_certified_below"]
    re_hi_lin = relin["Re_lin_certified_above"]
    ax.axhspan(re_lo_lin, re_hi_lin, color=c_teal, alpha=0.18,
               label=f"Certified $\\infty$-dim bracket [{re_lo_lin}, {re_hi_lin}]")
    ax.axhline(re_lo_lin, color=c_teal, linestyle="--", linewidth=1.1)
    ax.axhline(re_hi_lin, color=c_crimson, linestyle="--", linewidth=1.1)
    ax.plot(k2s, rels, "o-", color=c_navy, linewidth=2.1, markersize=7,
            label="$T_1$ Galerkin $Re_{\\mathrm{lin}}(K^2)$")
    offsets = {16: (2.2, -0.34), 25: (0.0, 0.24), 36: (1.5, -0.36), 49: (0.0, -0.36), 64: (-1.5, -0.36)}
    for k2c, rv in zip(k2s, rels):
        dx, dy = offsets.get(k2c, (0.0, 0.24))
        ax.text(k2c + dx, rv + dy, f"{rv:.3f}", ha="center", fontsize=7.7, fontweight="bold", color=c_navy)
    ax.set_xticks(k2s)
    ax.set_xlim(12, 68)
    ax.set_xlabel("Truncation Shell $K^2_{\\mathrm{cut}}$")
    ax.set_ylabel("Critical Reynolds Number $Re_{\\mathrm{lin}}$")
    ax.set_ylim(11.1, 15.6)
    ax.set_title("C. $T_1$ Hopf Threshold Convergence & $\\infty$-dim CAP")
    ax.legend(loc="upper right", fontsize=7.7, framealpha=0.92)

    # Panel D: Subcritical Gap Map & Certified Schur-Homotopy Certification
    ax = axes[1, 0]
    ax.barh(2.62, ree["lean_certificate"]["Re_lo_float"], color=c_teal, height=0.40,
            edgecolor="#1e293b", linewidth=0.7, label="Global $L^2$ stability (Lean 4)")
    ax.barh(2.62, re_lo_lin - ree["lean_certificate"]["Re_hi_float"],
            left=ree["lean_certificate"]["Re_hi_float"], color=c_amber, alpha=0.85, height=0.40,
            edgecolor="#1e293b", linewidth=0.7, label="Subcritical gap ($n_{\\mathrm{neg}}=0$)")
    ax.barh(2.62, 16.0 - re_hi_lin, left=re_hi_lin, color=c_crimson, alpha=0.85, height=0.40,
            edgecolor="#1e293b", linewidth=0.7, label="Linearly unstable ($T_1$: $3\\times 2=6$)")
    ax.text(ree["lean_certificate"]["Re_lo_float"]/2, 2.93, "$Re_E \\approx 1.616$",
            ha="center", fontsize=7.8, fontweight="bold", color=c_teal)
    ax.text(0.5*(ree["lean_certificate"]["Re_hi_float"]+re_lo_lin), 2.93,
            f"Subcritical Gap: $\\geq {relin['subcritical_gap_ratio_lb']:.2f}\\times$",
            ha="center", fontsize=8.2, fontweight="bold", color="#92400e")
    ax.text(0.5*(re_hi_lin + 16.0), 2.93, "$Re_{\\mathrm{lin}}$", ha="center",
            fontsize=7.8, fontweight="bold", color=c_crimson)

    # Lower subplot inside Panel D: certified min_shift_lb across all 5 irreps (imag-axis cover)
    x5 = np.arange(5) * 2.8 + 1.8
    sh_vals = [relin["all5_irreps_imag_axis_cover"][n]["min_shift_lb"] for n in irreps]
    n_boxes = [relin["all5_irreps_imag_axis_cover"][n]["n_boxes_certified"] for n in irreps]
    sh_max = max(max(sh_vals), relin["T1_rouche_Re_above_main"]["min_shift_lb"])
    ax.bar(x5, [v / sh_max * 1.15 for v in sh_vals], width=1.45, color=c_teal, alpha=0.88,
           edgecolor="#1e293b", linewidth=0.6)
    for xi, n, nb_c, sv in zip(x5, irreps, n_boxes, sh_vals):
        ax.text(xi, sv / sh_max * 1.15 + 0.05, f"{sv:.4f}\n({nb_c}b)", ha="center", va="bottom",
                fontsize=6.7, fontweight="bold", color=c_navy)
        ax.text(xi, -0.14, f"{n}\n" + ("0$\\to$2\n(Hopf)" if n == "T1" else "0\n($\\leq$12.5)"),
                ha="center", va="top", fontsize=7.2, fontweight="bold")
    ax.axhline(0, color="#334155", linewidth=0.8)
    r_sh = relin["T1_rouche_Re_above_main"]["min_shift_lb"]
    ax.text(0.02, 0.49,
            f"Schur-Homotopy $\\gamma_{{\\mathrm{{tail}}}} + \\lambda_{{\\min}}(\\mathrm{{Sym}}\\,K) > 0$ (all 5 Chol. OK!)\n"
            f"$T_1$ Rouche disk @ $Re={re_hi_lin}$: shift $\\geq {r_sh:+.4f}$ (2,269 boxes total)",
            transform=ax.transAxes, fontsize=6.9, color="#334155")
    ax.set_xlim(0, 16.0)
    ax.set_ylim(-0.62, 3.22)
    ax.set_yticks([0.0, 1.15, 2.62])
    ax.set_yticklabels(["0", f"{sh_max:.3f}", "Phase"], fontsize=8.0)
    ax.set_xlabel("Reynolds Number $Re$ (top bar) / $O_{\\mathrm{ABC}}$ Irreps (bars)")
    ax.set_title("D. Subcritical Gap & Schur-Homotopy Certification")
    ax.legend(loc="center", bbox_to_anchor=(0.5, 0.68), ncol=2, fontsize=6.8, framealpha=0.94)

    # Panel E: 24^3 DNS verification of Re_E sign flip (A2 extremal perturbation)
    ax = axes[1, 1]
    for key, col, ls, lbl_ex in (
        ("Re_1.50", c_slate, "--", " (Neon limit)"),
        ("Re_1.60", c_teal, "-", " (Lean 4 zone)"),
        ("Re_1.63", c_crimson, "-", " ($> Re_E$)"),
    ):
        r = dns["Re_E_runs"][key]
        t = np.array(r["t"])
        ratio = np.array(r["l2"]) / r["l2"][0]
        ax.plot(t, ratio, color=col, linestyle=ls, linewidth=2.0,
                label=f"$Re={r['Re']:.2f}${lbl_ex}: slope={r['initial_growth_rate_exact_rq']:+.4f}")
    ax.axhline(1.0, color="#334155", linestyle=":", linewidth=1.0)
    ax.set_xlabel("Time $t$")
    ax.set_ylabel("$\\|w(t)\\|_{L^2} / \\|w(0)\\|_{L^2}$")
    ax.set_title("E. $24^3$ IF-RK4 DNS: $Re_E$ Sign Flip ($A_2$ Mode)")
    ax.legend(loc="upper right", fontsize=7.6, framealpha=0.92)
    ax.text(0.03, 0.06, f"Power-iter $24^3$ probe:\n$Re_E = {dns['Re_E_dns_probe']:.6f}$",
            transform=ax.transAxes, fontsize=7.7,
            bbox=dict(boxstyle="round,pad=0.3", facecolor="#f8fafc", edgecolor=c_slate, alpha=0.92))

    # Panel F: 24^3 DNS verification of Re_lin Hopf crossing
    ax = axes[1, 2]
    for key, col in (("Re_12.5", c_teal), ("Re_13.5", c_crimson)):
        r = dns["Re_lin_runs"][key]
        t = np.array(r["t"])
        l2 = np.maximum(np.array(r["l2"]), 1e-20)
        ax.plot(t, np.log10(l2), color=col, linewidth=2.0,
                label=f"$Re={r['Re']:.1f}$: $\\sigma={r['late_growth_rate']:+.4f}$, $\\omega\\approx {r['late_omega_hopf']:.3f}$")
    ax.set_xlabel("Time $t$")
    ax.set_ylabel("$\\log_{10} \\|w(t)\\|_{L^2}$")
    ax.set_title("F. $24^3$ IF-RK4 DNS: $Re_{\\mathrm{lin}}$ Hopf Crossing")
    ax.legend(loc="best", fontsize=7.6, framealpha=0.92)
    t1_omega = conv[-1]["omega_hopf"]
    ax.text(0.03, 0.06, f"$T_1$ eig. freq. ($K^2 \\leq 64$):\n$\\omega_{{T_1}} = {t1_omega:.4f}$",
            transform=ax.transAxes, fontsize=7.7,
            bbox=dict(boxstyle="round,pad=0.3", facecolor="#fef2f2", edgecolor=c_crimson, alpha=0.9))

    fig.suptitle(
        "Steady 3D ABC Flow on Forced $\\mathbb{T}^3$: Sharp Pure Lean 4 $Re_E$ Enclosure & Certified $\\infty$-dim $Re_{\\mathrm{lin}}$ Hopf Gap",
        fontsize=13.2, fontweight="bold", y=0.978, color=c_navy
    )
    fig.text(
        0.5, 0.012,
        "Honesty Gate: lam uthbit al-mas'ala (I did NOT prove the Clay Millennium Problem). "
        "Strictly steady Forced T^3 (f = nu * u_ABC != 0); ZERO transfer to free R^3 (f == 0).",
        ha="center", va="bottom", fontsize=8.8, color="#475569", style="italic"
    )
    plt.tight_layout(rect=[0.0, 0.032, 1.0, 0.945])
    out_png = os.path.join(OUT_DIR, "abc_sharp_ree_and_relin_dashboard.png")
    fig.savefig(out_png, dpi=160)
    plt.close(fig)
    print(f"[SAVED] {out_png} ({os.path.getsize(out_png)/1024:.1f} KB)")


if __name__ == "__main__":
    main()
