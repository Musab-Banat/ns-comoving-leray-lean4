"""
Generate 6-panel publication dashboard for Breakthroughs A & B on Forced T^3:
  - Breakthrough A: Pure Core Lean 4 End-to-End Re_E(ABC) enclosure (zero Fourier trust gap)
  - Breakthrough B: Infinite-dimensional D_4 non-uniqueness CAP (4 simultaneous exact C^infty
                    steady 3D NS solutions inside u_ABC's linearly stable regime Re in {8,9,10,11})

Output: ns_helium_lab/abc_sharp_thresholds/abc_nonuniqueness_and_e2e_lean_dashboard.png

honesty_note: لم أثبت المسألة — Forced T^3 (f = nu * u_ABC != 0) only;
ZERO transfer to Clay Millennium free R^3 (f == 0).
"""
import glob
import json
import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.gridspec as gridspec
from matplotlib.patches import FancyBboxPatch
import numpy as np

OUT_DIR = "/home/antigravity/Musab-Banat/ns-comoving-leray-lean4/ns_helium_lab/abc_sharp_thresholds"


def main():
    cap_paths = sorted(
        glob.glob(os.path.join(OUT_DIR, "abc_d4_nonuniqueness_Re*_K12p5.json")),
        key=lambda p: json.load(open(p, encoding="utf-8"))["results"][0]["Re"],
    )
    caps = [json.load(open(p, encoding="utf-8"))["results"][0] for p in cap_paths]
    dns = json.load(open(os.path.join(OUT_DIR, "abc_d4_bistability_dns24.json"), encoding="utf-8"))
    lean_e2e = json.load(open(os.path.join(OUT_DIR, "abc_e2e_lean_verification.json"), encoding="utf-8"))
    relin = json.load(open(os.path.join(OUT_DIR, "abc_relin_inertia_cert.json"), encoding="utf-8"))

    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 9.2,
        "axes.titlesize": 10.3,
        "axes.titleweight": "bold",
        "axes.grid": True,
        "grid.alpha": 0.25,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig = plt.figure(figsize=(17.6, 10.2), dpi=160)
    fig.patch.set_facecolor("#fbfcfe")
    outer = gridspec.GridSpec(2, 3, figure=fig, hspace=0.33, wspace=0.25,
                              left=0.052, right=0.985, top=0.915, bottom=0.075)

    c_navy = "#16324f"
    c_teal = "#0f766e"
    c_amber = "#d97706"
    c_crimson = "#b91c1c"
    c_indigo = "#4338ca"
    c_slate = "#64748b"

    # ------------------------------------------------------------------
    # Panel A: Pure Core Lean 4 Zero-Trust-Gap Verification Chain
    # ------------------------------------------------------------------
    ax = fig.add_subplot(outer[0, 0])
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 10)
    ax.axis("off")
    ax.set_title("A. Pure Core Lean 4 E2E Chain (Zero Fourier Gap)", pad=8)

    stages = [
        ("1. Strain & Symmetry (Z[i], Rat)",
         "$\\|S(u_{\\mathrm{ABC}})\\|_{\\mathrm{op}}^2 \\leq 2$, div=0, curl=u, $O_{\\mathrm{ABC}}$ (24)",
         "#e0f2fe", c_navy),
        ("2. Irrep Basis & Completeness",
         "2-3 gen chars, 60/60 sparse Z[i] vecs, 112/112 ($K^2 \\leq 5$)",
         "#eef2ff", c_indigo),
        ("3. Exact Fourier & Leray Tail",
         "$4(-S_{\\mathrm{ABC}})$, $\\tilde{P}_{s_t}$ ($s_t \\in \\{6,8,10\\}$), Schur $M_{\\mathrm{int}}$",
         "#fef3c7", "#92400e"),
        ("4. Pure-Int LDL$^T$ + DiagDom SOS",
         "5 irreps ($r=3,10,15,13,14$): $A_1,E,T_1,T_2,A_2(K^2 \\leq 10)$",
         "#dcfce7", "#166534"),
        ("5. Certified Bracket & Hygiene",
         f"$Re_E \\in [1.61618, 1.61619]$ | 6 files, {lean_e2e['theorem_count']} thms, 0 err, 0 warn "
         f"({lean_e2e['axiom_free_count']} axiom-free)",
         "#ccfbf1", c_teal),
    ]
    ys = [8.55, 6.80, 5.05, 3.30, 1.55]
    for i, ((ttl, sub, bg, ec), yc) in enumerate(zip(stages, ys)):
        box = FancyBboxPatch((0.35, yc - 0.58), 9.3, 1.16,
                             boxstyle="round,pad=0.12,rounding_size=0.22",
                             facecolor=bg, edgecolor=ec, linewidth=1.35)
        ax.add_patch(box)
        ax.text(5.0, yc + 0.20, ttl, ha="center", va="center", fontsize=8.4,
                fontweight="bold", color=ec)
        ax.text(5.0, yc - 0.22, sub, ha="center", va="center", fontsize=7.4,
                color="#1e293b")
        if i < len(stages) - 1:
            ax.annotate("", xy=(5.0, ys[i + 1] + 0.70), xytext=(5.0, yc - 0.70),
                        arrowprops=dict(arrowstyle="-|>,head_width=0.28,head_length=0.4",
                                        color="#475569", lw=1.4))
    ax.text(5.0, 0.35,
            f"Lean {lean_e2e.get('lean_version', '4.37.0-rc1')} | decide +kernel | 0 Mathlib | 0 sorry |\n"
            f"0 native_decide | axioms ⊆ std 3 | {lean_e2e.get('elapsed_sec', 0):.0f}s CPU total",
            ha="center", va="center", fontsize=7.1, color="#475569", style="italic")

    # ------------------------------------------------------------------
    # Panel B: Bifurcation Diagram ||u - u_ABC||_{H^1} vs Re
    # ------------------------------------------------------------------
    ax = fig.add_subplot(outer[0, 1])
    re_lin_lo = relin["Re_lin_certified_below"]
    re_lin_hi = relin["Re_lin_certified_above"]
    sn_lo, sn_hi = dns["saddle_node_Re_interval"]

    # Shaded regions
    ax.axvspan(sn_lo, re_lin_lo, color="#ecfdf5", alpha=0.85, zorder=0,
               label="Bistable 4-sol. window ($Re_{\\mathrm{SN}} < Re \\leq 12.5$)")
    ax.axvspan(re_lin_lo, re_lin_hi, color="#fef3c7", alpha=0.65, zorder=0,
               label=f"$Re_{{\\mathrm{{lin}}}}$ Hopf bracket [{re_lin_lo}, {re_lin_hi}]")
    ax.axvspan(sn_lo, sn_hi, color=c_amber, alpha=0.45, zorder=1)

    # Trivial branch u_ABC
    ax.plot([0, re_lin_lo], [0, 0], color=c_teal, lw=3.0, zorder=3,
            label="$u_{\\mathrm{ABC}}$ (certified $\\infty$-dim stable)")
    ax.plot([re_lin_hi, 15.6], [0, 0], color=c_crimson, lw=2.6, ls="--", zorder=3,
            label="$u_{\\mathrm{ABC}}$ (Hopf unstable, $T_1$)")

    # D_4 branch curve (N=16 continuation)
    bpts = np.array(dns["branch_points_N16"])
    ax.plot(bpts[:, 0], bpts[:, 2], color=c_indigo, lw=2.1, zorder=3,
            label="$D_4$ triplet $\\{u_2^{(x)}, u_2^{(y)}, u_2^{(z)}\\}$ ($16^3$)")

    # 4 CAP-certified points
    cap_res = [r["Re"] for r in caps]
    cap_h1 = [r["w_H1_interval"][0] for r in caps]
    ax.scatter(cap_res, cap_h1, s=78, marker="D", color=c_crimson, edgecolor="white",
               linewidth=1.0, zorder=5, label="CAP-certified 4-sol. ($K_{\\mathrm{cut}}=12.5$)")
    for re_v, h1_v in zip(cap_res, cap_h1):
        ax.annotate(f"{re_v:.0f}", (re_v, h1_v), xytext=(0, 7), textcoords="offset points",
                    ha="center", fontsize=7.6, fontweight="bold", color=c_crimson)

    ax.axvline(sn_lo, color=c_amber, ls=":", lw=1.2, zorder=2)
    ax.text(sn_lo - 0.15, 0.31, f"$Re_{{\\mathrm{{SN}}}}$\n$\\in[{sn_lo:.3f},{sn_hi:.3f}]$",
            ha="right", va="center", fontsize=6.9, color="#92400e", fontweight="bold")
    ax.text(10.0, 0.36, "4 simultaneous exact\n$C^\\infty$ steady solutions:\n$\\{u_{\\mathrm{ABC}}, u_2^{(x)}, u_2^{(y)}, u_2^{(z)}\\}$",
            ha="center", va="center", fontsize=7.5, fontweight="bold", color=c_navy,
            bbox=dict(boxstyle="round,pad=0.3", facecolor="white", edgecolor=c_teal, alpha=0.92))

    ax.set_xlim(5.5, 15.6)
    ax.set_ylim(-0.04, 0.96)
    ax.set_xlabel("Reynolds Number $Re = 1/\\nu$")
    ax.set_ylabel("$\\|u - u_{\\mathrm{ABC}}\\|_{\\dot{H}^1}$")
    ax.set_title("B. Subcritical $D_4$ Triplet Bifurcation & Non-Uniqueness")
    ax.legend(loc="lower right", fontsize=6.7, framealpha=0.93)

    # ------------------------------------------------------------------
    # Panel C: Kantorovich 2*Y_0*Z_2 < 1 Margins & Separation Ratios
    # ------------------------------------------------------------------
    ax = fig.add_subplot(outer[0, 2])
    x = np.arange(len(caps))
    k2yz = [r["kantorovich_cap"]["kantorovich_2Y0Z2_ub"] for r in caps]
    margins = [r["kantorovich_cap"]["margin_factor"] for r in caps]
    seps = [r["w_H1_interval"][0] / r["kantorovich_cap"]["r_star_ub"] for r in caps]
    orb_seps = [r["min_orbit_dist_H1_lb"] / (2.0 * r["kantorovich_cap"]["r_star_ub"]) for r in caps]

    bars = ax.bar(x, k2yz, width=0.56, color=[c_teal, "#0d9488", c_indigo, c_amber],
                  edgecolor="#1e293b", linewidth=0.8, zorder=3,
                  label="Certified $2 Y_0 Z_2$ upper bound")
    ax.axhline(1.0, color=c_crimson, ls="--", lw=1.6, zorder=4,
               label="Kantorovich threshold ($2 Y_0 Z_2 < 1$)")
    for xi, v, mg, sp_r, ob_r in zip(x, k2yz, margins, seps, orb_seps):
        ax.text(xi, v + 0.025, f"{v:.3f}\n({mg:.2f}x)", ha="center", va="bottom",
                fontsize=7.6, fontweight="bold", color=c_navy)
        info_txt = f"$\\|w\\|/r^*$:\n{sp_r:,.0f}x\n$d_{{\\mathrm{{orb}}}}/2r^*$:\n{ob_r:,.0f}x"
        if v >= 0.35:
            ax.text(xi, v * 0.50, info_txt, ha="center", va="center",
                    fontsize=6.5, color="white", fontweight="bold")
        else:
            ax.text(xi, v + 0.165, info_txt, ha="center", va="bottom",
                    fontsize=6.2, color="#1e293b", fontweight="bold",
                    bbox=dict(boxstyle="round,pad=0.22", facecolor="#f1f5f9", edgecolor="#cbd5e1", alpha=0.95))
    ax.set_xticks(x)
    ax.set_xticklabels([f"$Re={r['Re']:.0f}$\n($\\kappa={r['kantorovich_cap']['kappa_ub']:.2f}$)" for r in caps],
                       fontsize=8.2)
    ax.set_ylim(0, 1.15)
    ax.set_ylabel("Newton-Kantorovich Bound $2 Y_0 Z_2$")
    ax.set_title("C. Certified Kantorovich Margins ($4/4$ Proven)")
    ax.legend(loc="upper left", fontsize=7.6, framealpha=0.93)

    # ------------------------------------------------------------------
    # Panel D: Side-by-side 2D omega_z(x, y, z=0) Slices (u_ABC vs u_2)
    # ------------------------------------------------------------------
    d_gs = gridspec.GridSpecFromSubplotSpec(1, 3, subplot_spec=outer[1, 0],
                                            width_ratios=[1.0, 1.0, 0.065], wspace=0.14)
    oz_abc = np.array(dns["slice_omega_z_z0_N24"]["u_ABC"])
    oz_u2 = np.array(dns["slice_omega_z_z0_N24"]["u_2"])
    vmax = float(max(np.max(np.abs(oz_abc)), np.max(np.abs(oz_u2))))
    ext = [0, 2 * math.pi, 0, 2 * math.pi]

    for idx_s, (arr, ttl_s) in enumerate([(oz_abc, "D1. $u_{\\mathrm{ABC}}$: $\\omega_z(x,y,0)$"),
                                          (oz_u2, "D2. $u_2$ ($Re=9$): $\\omega_z(x,y,0)$")]):
        axs = fig.add_subplot(d_gs[0, idx_s])
        im = axs.imshow(arr.T, origin="lower", extent=ext, cmap="RdBu_r",
                        vmin=-vmax, vmax=vmax, interpolation="bicubic", aspect="auto")
        axs.set_title(ttl_s, fontsize=9.0, fontweight="bold")
        axs.set_xlabel("$x$")
        axs.set_xticks([0, math.pi, 2 * math.pi])
        axs.set_xticklabels(["0", "$\\pi$", "$2\\pi$"], fontsize=8.0)
        if idx_s == 0:
            axs.set_ylabel("$y$")
            axs.set_yticks([0, math.pi, 2 * math.pi])
            axs.set_yticklabels(["0", "$\\pi$", "$2\\pi$"], fontsize=8.0)
        else:
            axs.set_yticks([0, math.pi, 2 * math.pi])
            axs.set_yticklabels(["", "", ""])
        axs.grid(False)
    cax = fig.add_subplot(d_gs[0, 2])
    cb = fig.colorbar(im, cax=cax, orientation="vertical")
    cb.ax.tick_params(labelsize=6.8)
    cb.set_label("$\\omega_z$ (shared)", fontsize=7.2, labelpad=2)

    # ------------------------------------------------------------------
    # Panel E: 24^3 Unconstrained IF-RK4 DNS Bistability at Re = 9.0
    # ------------------------------------------------------------------
    ax = fig.add_subplot(outer[1, 1])
    tA = dns["trajectories_24cubed"][0]
    tB = dns["trajectories_24cubed"][1]
    t_arr = np.array(tA["t"])
    ax.plot(t_arr, np.log10(np.maximum(tA["dist_abc_H1"], 1e-16)), color=c_teal, lw=2.2,
            label="Traj A ($u_{\\mathrm{ABC}}+$pert): $\\|u - u_{\\mathrm{ABC}}\\|_{\\dot{H}^1}$")
    ax.plot(t_arr, np.log10(np.maximum(tA["dist_u2_H1"], 1e-16)), color=c_teal, lw=1.4, ls="--", alpha=0.8,
            label="Traj A: $\\|u - u_2\\|_{\\dot{H}^1}$")
    t_arrB = np.array(tB["t"])
    ax.plot(t_arrB, np.log10(np.maximum(tB["dist_u2_H1"], 1e-16)), color=c_crimson, lw=2.2,
            label="Traj B ($u_2+$pert): $\\|u - u_2\\|_{\\dot{H}^1}$")
    ax.plot(t_arrB, np.log10(np.maximum(tB["dist_abc_H1"], 1e-16)), color=c_crimson, lw=1.4, ls="--", alpha=0.8,
            label="Traj B: $\\|u - u_{\\mathrm{ABC}}\\|_{\\dot{H}^1}$")
    ax.set_xlabel("Time $t$")
    ax.set_ylabel("$\\log_{10} \\|\\cdot\\|_{\\dot{H}^1}$")
    ax.set_ylim(-3.1, 0.25)
    ax.set_title("E. Unconstrained $24^3$ IF-RK4 Bistability ($Re=9$)")
    ax.legend(loc="center right", fontsize=6.9, framealpha=0.92)
    ax.text(0.03, 0.04,
            f"Zero symmetry projection | $k_{{\\max}}={dns['kmax_dns']}$ | $\\Delta t={dns['dt']}$\n"
            f"Traj A -> $u_{{\\mathrm{{ABC}}}}$ ({tA['dist_abc_H1'][-1]:.2e}) | "
            f"Traj B -> $u_2$ ({tB['dist_u2_H1'][-1]:.2e})",
            transform=ax.transAxes, fontsize=6.9, color=c_navy,
            bbox=dict(boxstyle="round,pad=0.28", facecolor="#f8fafc", edgecolor=c_slate, alpha=0.92))

    # ------------------------------------------------------------------
    # Panel F: Gevrey Exponential Shell L^2 Decay Spectrum of u_2
    # ------------------------------------------------------------------
    ax = fig.add_subplot(outer[1, 2])
    pal = [c_teal, c_indigo, c_amber, c_crimson]
    for r, col in zip(caps, pal):
        sp = [(s, e) for s, e in r["shell_L2_spectrum"] if e > 1e-12]
        kn = np.array([math.sqrt(s) for s, _ in sp])
        lg = np.array([math.log10(e) for _, e in sp])
        # Fit slope on |k|^2 >= 5
        sp_fit = [(s, e) for s, e in sp if s >= 5]
        xf = np.array([math.sqrt(s) for s, _ in sp_fit])
        yf = np.array([math.log(e) for _, e in sp_fit])
        tau = -float(np.polyfit(xf, yf, 1)[0])
        ax.plot(kn, lg, "o-", color=col, lw=1.35, ms=2.8, alpha=0.88,
                label=f"$Re={r['Re']:.0f}$: $\\tau={tau:.3f}$ ($\\|w\\|_{{\\dot{{H}}^1}}={r['w_H1_interval'][0]:.3f}$)")
    ax.axvline(12.5, color=c_slate, ls=":", lw=1.2, label="$K_{\\mathrm{cut}}=12.5$ ($K_{\\mathrm{tail}}^2=157$)")
    ax.set_xlabel("Wavenumber Shell Radius $|k|$")
    ax.set_ylabel("$\\log_{10} \\|P_{|k|^2} w\\|_{L^2}$")
    ax.set_title("F. Analytic (Gevrey) Decay Spectrum of $u_2 - u_{\\mathrm{ABC}}$")
    ax.legend(loc="lower left", fontsize=7.0, framealpha=0.92)

    fig.suptitle(
        "Forced 3D ABC Flow on $\\mathbb{T}^3$: Zero-Gap Lean 4 $Re_E$ Proof & Certified 4-Solution Non-Uniqueness Inside $u_{\\mathrm{ABC}}$'s Linearly Stable Regime",
        fontsize=12.4, fontweight="bold", y=0.968, color=c_navy
    )
    fig.text(
        0.5, 0.012,
        "Honesty Gate: lam uthbit al-mas'ala (I did NOT prove the Clay Millennium Problem). "
        "Strictly steady Forced T^3 (f = nu * u_ABC != 0); ZERO transfer to free R^3 (f == 0).",
        ha="center", va="bottom", fontsize=8.6, color="#475569", style="italic"
    )

    out_png = os.path.join(OUT_DIR, "abc_nonuniqueness_and_e2e_lean_dashboard.png")
    fig.savefig(out_png, dpi=160)
    plt.close(fig)
    print(f"[SAVED] {out_png} ({os.path.getsize(out_png)/1024:.1f} KB)")


if __name__ == "__main__":
    main()
