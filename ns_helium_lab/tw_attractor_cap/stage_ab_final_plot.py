"""
Stage AB (Helium): 6-Panel Publication Figure Generator for Forced T^3
Travelling-Wave CAPs (AB1), Zero-Symmetry-Gap Full-H^1_sigma(T^3)/T^2 Nonlinear
Orbital Attractor (AB2), Lyapunov-Ostrowski-Chetaev Inertia Crossing (AB3),
and 24^3 Dealiased IF-RK4 DNS Cross-Validation.

honesty_note: لم أثبت المسألة — Forced T^3 (nu=1) CAP & DNS only;
does NOT solve the Clay Millennium Problem on free R^3 (f == 0).
"""
import json, os, shutil
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec

LAB_DIR = "/home/antigravity/ns_relay_lab"
OUT_DIR = os.path.join(LAB_DIR, "out")
ART_DIR = "/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347"


def main():
    ab2 = json.load(open(os.path.join(OUT_DIR, "stage_ab2_full_t3_orbital_attractor_Re9_K15p5.json")))
    ab3 = json.load(open(os.path.join(OUT_DIR, "stage_ab3_ruelle_takens_inertia_Re12_Re14.json")))
    dns = json.load(open(os.path.join(OUT_DIR, "stage_ab_dns_24cubed.json")))

    fig = plt.figure(figsize=(16.0, 9.8), dpi=160)
    gs = GridSpec(2, 3, hspace=0.38, wspace=0.29)
    fig.suptitle(
        r"Stage AB (Forced $\mathbb{T}^3$): Zero-Symmetry-Gap Full-$\dot{H}^1_\sigma(\mathbb{T}^3)/\mathbb{T}^2$ Travelling-Wave Attractor & Ruelle–Takens Inertia Crossing",
        fontsize=12.4, fontweight="bold", y=0.972,
    )

    # Panel A: All 5 D_4 sectors (7,388 real DOFs + tail |k|^2 >= 91)
    ax = fig.add_subplot(gs[0, 0])
    secs = ab2["sectors_summary"]
    names = [s["label"] for s in secs]
    mus = [s["mu_fin_lb"] for s in secs]
    dofs = [s["real_dofs_covered"] for s in secs]
    pmaxs = [s["p_max_ub"] for s in secs]
    cols = ["#1f77b4", "#2ca02c", "#d62728", "#9467bd", "#ff7f0e"]
    bars = ax.bar(range(len(secs)), mus, color=cols, alpha=0.88, edgecolor="black", lw=0.7)
    for b, d, pm in zip(bars, dofs, pmaxs):
        ax.text(b.get_x() + b.get_width() / 2, b.get_height() + 0.012,
                f"{d}\nDOFs\n$P_{{\\max}}\\leq${pm:.0f}", ha="center", va="bottom", fontsize=6.6)
    ax.set_xticks(range(len(secs)))
    ax.set_xticklabels(names, rotation=18, fontsize=8.3)
    ax.set_ylabel(r"Certified $\mu_{\mathrm{fin}}$ (vs $2W_q$)")
    ax.set_ylim(0, max(mus) * 1.42)
    ax.set_title(f"(A) All 5 $D_4$ Sectors ({ab2['total_real_dofs_covered']:,} DOFs + $|k|^2\\geq {ab2['K_tail_sq']}$)")
    ax.grid(axis="y", alpha=0.3)

    # Panel B: Global linear vs nonlinear orbital decay rates across sectors (log scale)
    ax = fig.add_subplot(gs[0, 1])
    x = np.arange(len(secs))
    w = 0.36
    lin_r = [s["mu_rate_lb"] for s in ab2["linear_budget"]["sectors"]]
    nl_r = [s["mu_rate_lb"] for s in ab2["nonlinear_budget"]["sectors"]]
    ax.bar(x - w / 2, lin_r, width=w, color="#4e79a7", edgecolor="black", lw=0.6, label=r"Linear ($\rho=0$)")
    ax.bar(x + w / 2, nl_r, width=w, color="#e15759", edgecolor="black", lw=0.6, label=rf"Nonlinear ($\rho_{{\max}}={ab2['rho_max_H1_lb']:.2e}$)")
    ax.axhline(ab2["mu_nl_glob_lb"], color="#b22222", ls="--", lw=1.0, label=rf"Global $\mu_{{\mathrm{{nl}}}}\geq {ab2['mu_nl_glob_lb']:.2e}$")
    ax.set_yscale("log")
    ax.set_xticks(x)
    ax.set_xticklabels(names, rotation=18, fontsize=8.1)
    ax.set_ylabel(r"Certified Decay Rate Lower Bound (log)")
    ax.set_title(rf"(B) $\mathrm{{Re}}=9$ Basin: $\rho_{{\mathrm{{init}}}}\geq {ab2['rho_init_H1_lb']:.2e}$")
    ax.legend(fontsize=7.1, loc="lower left")
    ax.grid(axis="y", alpha=0.3)

    # Panel C: Full T^3 unconstrained 24^3 DNS decay of non-FCC energy at Re=9
    ax = fig.add_subplot(gs[0, 2])
    d9 = dns["Re9_full_t3_decay"]
    t9 = np.array(d9["t"])
    nf9 = np.array(d9["non_fcc_H1"])
    emp_r = float(d9["empirical_non_fcc_decay_rate"])
    ax.semilogy(t9, nf9, color="#ff7f0e", lw=2.0, label=r"$24^3$ DNS $\|\mathbf{u}_{\Lambda_1}\|_{\dot{H}^1}$")
    i0 = int(len(t9) * 0.25)
    fit_y = nf9[i0] * np.exp(-emp_r * (t9 - t9[i0]))
    ax.semilogy(t9, fit_y, "k--", lw=1.2, label=rf"Fit $e^{{-{emp_r:.3f}t}}$ (emp. rate)")
    ax.set_xlabel("Time $t$")
    ax.set_ylabel(r"Non-FCC $\|\mathbf{u}_{\Lambda_1}\|_{\dot{H}^1}$")
    ax.set_title(r"(C) Full-$\mathbb{T}^3$ Noise Decay at $\mathrm{Re}=9$")
    ax.legend(fontsize=7.8)
    ax.grid(alpha=0.3)

    # Panel D: Certified Lyapunov-Ostrowski-Chetaev Inertia Crossing in L0(+,-)
    ax = fig.add_subplot(gs[1, 0])
    r12 = ab3["Re_below"]
    r14 = ab3["Re_above"]
    ax.axvline(0.0, color="k", lw=1.2, ls="--")
    # Shade half-planes qualitatively & mark diagnostic leading complex pairs (open markers)
    ax.axvspan(-0.55, 0.0, color="#1f77b4", alpha=0.07)
    ax.axvspan(0.0, 0.55, color="#d62728", alpha=0.07)
    ax.plot(r12["diag_complex_eig"][0], r12["diag_complex_eig"][1], "o", mfc="white", mec="#1f77b4", mew=2.0, ms=8.5,
            label=rf"$\mathrm{{Re}}=12$: $n_-=0$ certified (all $\mathrm{{Re}}\,\lambda<0$)")
    ax.plot(r14["diag_complex_eig"][0], r14["diag_complex_eig"][1], "s", mfc="white", mec="#d62728", mew=2.0, ms=8.5,
            label=rf"$\mathrm{{Re}}=14$: $n_-=2$ certified (pair in $\mathrm{{Re}}\,\lambda>0$)")
    ax.plot([r12["diag_complex_eig"][0], r14["diag_complex_eig"][0]],
            [r12["diag_complex_eig"][1], r14["diag_complex_eig"][1]], ":", color="#555555", lw=1.1)
    # Annotate certified real-axis exclusion & inertia margins
    re14_ex = r14["real_axis_exclusion"]
    ax.text(-0.51, 10.65, f"Certified $n_-=0$\nCholesky $P_s>0$\n($K_s={r12['K_stab']}$)", fontsize=7.0, color="#1f77b4", va="top")
    ax.text(0.03, 7.62,
            f"Certified $n_-=2$\nWeyl err $\\leq {r14['inertia']['weyl_err_ub']:.1e}$\nReal $[0,{re14_ex['s_interval'][1]:.0f}]$ excl.\n({re14_ex['n_steps']} balls)",
            fontsize=6.9, color="#b22222", va="bottom")
    ax.text(0.0, 7.12, r"$\leftarrow$ open markers = diagnostic $\lambda_{\mathrm{diag}}$", ha="center", fontsize=6.5, color="#444444", style="italic")
    ax.set_xlim(-0.55, 0.55)
    ax.set_ylim(7.0, 11.2)
    ax.set_xlabel(r"$\mathrm{Re}(\lambda)$ (diagnostic coord.)")
    ax.set_ylabel(r"$\omega_2 = \mathrm{Im}(\lambda)$")
    ax.set_title(r"(D) Certified $\Lambda_0^{(+,-)}$ Inertia Crossing ($0 \to 2$)")
    ax.legend(fontsize=7.0, loc="upper right")
    ax.grid(alpha=0.3)

    # Panel E: Re=14 modulated travelling wave (3D 2-torus T^2) time series
    ax = fig.add_subplot(gs[1, 1])
    d14 = dns["Re14_modulated_tw_2torus"]
    t_l = np.array(d14["t_late"])
    h_l = np.array(d14["H1_late"])
    win = t_l >= t_l[-1] - 4.0
    ax.plot(t_l[win], h_l[win], color="#d62728", lw=1.5)
    ax.set_xlabel("Time $t$")
    ax.set_ylabel(r"$\|\mathbf{u}(t)\|_{\dot{H}^1}$")
    ax.set_title(rf"(E) $\mathrm{{Re}}=14$ 2-Torus $\mathbb{{T}}^2$ ($\Delta H^1={d14['H1_late_span']:.3f}$, $\omega_{{\mathrm{{mod}}}}={d14['f_mod_H1']:.2f}$)")
    ax.grid(alpha=0.3)

    # Panel F: Re=14 phase portrait (Re u_z(1,0,1) vs ||u||_H1)
    ax = fig.add_subplot(gs[1, 2])
    u_l = np.array(d14["u101_real_late"])
    w2 = t_l >= t_l[-1] - 12.0
    ax.plot(u_l[w2], h_l[w2], color="#6a3d9a", lw=0.72, alpha=0.85)
    ax.set_xlabel(r"$\mathrm{Re}\,\hat{u}_z(1,0,1)$")
    ax.set_ylabel(r"$\|\mathbf{u}(t)\|_{\dot{H}^1}$")
    ax.set_title(r"(F) $\mathrm{Re}=14$ Modulated Travelling-Wave $\mathbb{T}^2$ Projection")
    ax.grid(alpha=0.3)

    fig.text(
        0.5, 0.012,
        "honesty_note: Clay problem NOT solved (lam uthbit al-mas'ala) -- Forced T^3 (nu=1) CAP & DNS only; does NOT solve free R^3 (f = 0).",
        ha="center", fontsize=8.4, style="italic", color="#444444",
    )
    out_png = os.path.join(OUT_DIR, "AB_full_t3_tw_attractor_and_ruelle_takens_cap.png")
    fig.savefig(out_png, bbox_inches="tight")
    plt.close(fig)
    if os.path.isdir(ART_DIR):
        shutil.copy2(out_png, os.path.join(ART_DIR, os.path.basename(out_png)))
    print(f"[AB-plot] Saved {out_png} and copied to artifact dir.", flush=True)


if __name__ == "__main__":
    main()
