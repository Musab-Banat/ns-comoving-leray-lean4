"""
Stage Q Laboratory: Joint (u_0, lam, dt) Newton-GMRES + Exact-Adjoint Refinement
and Uninterrupted Two-Rung Consecutive DSS Cascade Verification on 64^3 3D Navier-Stokes!

Executes Improvement 2:
  1. Unfreezes the self-similar eigenvalues (lam, dt) jointly with 3,300+ divergence-free
     3D Fourier coefficients (|k| <= 6.2), combining:
       (a) Eigenvalue trust-region optimization over (lam, dt),
       (b) Second-generation exact discrete-adjoint IFRK4 L-BFGS-B spectral refinement, and
       (c) Matrix-free damped Newton-GMRES (`scipy.sparse.linalg.gmres`) step on the
           linearized 3D Navier-Stokes Poincare operator with backtracking line search!
  2. Tests an UNINTERRUPTED TWO-RUNG CONSECUTIVE DSS CASCADE on 64^3 (262,144-point)
     True 3D Navier-Stokes DNS from t = 0 -> t_1 = dt* (Rung 1, scale 1/lam*, Q_bridge90)
     -> t_2 = dt* * (1 + 1/lam*^2) (Rung 2, scale 1/lam*^2, Q_bridge90^2 == I_3, matching
     Lean Theorem 29!), measuring sequential multi-shell enstrophy handoff, cumulative BKM
     integral growth, Rung-1 Poincare error reduction, and Rung-2 orientation restoration!
"""
import json
import math
import os
import shutil
import time

import numpy as np
from scipy.fft import rfftn, irfftn
from scipy.optimize import minimize
from scipy.sparse.linalg import LinearOperator, gmres
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

import stage_n_crescent_adjoint_dss_3d as sn
import stage_o_floquet_resolvent_audit as so

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "out")
os.makedirs(OUT, exist_ok=True)
ART_DIR = "/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347"

NU_Q = 0.004
Q_BRIDGE_90 = sn.Q_BRIDGE_90
Q_IDENTITY = sn.Q_IDENTITY


def run_tworung_64cubed_dns(uh0_64, grid64, lam_s, dt1, nu=NU_Q):
    """
    Runs an uninterrupted 64^3 (262,144-point) True 3D Navier-Stokes DNS from t = 0
    past Rung 1 (t_1 = dt1) through Rung 2 (t_2 = dt1 * (1 + 1 / lam_s^2)) up to 1.12 * t_2,
    capturing exact snapshots at t_1 and t_2 plus continuous time traces of:
      - Peak 3D vorticity ||omega(t)||_inf,
      - Cumulative Beale-Kato-Majda integral int_0^t ||omega(tau)||_inf dtau,
      - Geometric 3D enstrophy shells:
          Shell 0 (parent):   0 < |k| < 2.6
          Shell 1 (rung 1):   2.6 <= |k| < 2.6 * lam_s
          Shell 2+ (rung 2+): |k| >= 2.6 * lam_s
    """
    _, _, _, KX, KY, KZ, K2, K2_safe, dealias, _ = grid64
    N = 64
    s3 = (N, N, N)
    t2 = dt1 * (1.0 + 1.0 / (lam_s ** 2))
    t_end = 1.12 * t2
    nsteps_tot = max(96, int(round(t_end / 0.0055)))
    dt = t_end / nsteps_tot
    step_t1 = int(round(dt1 / dt))
    step_t2 = int(round(t2 / dt))

    Eh = np.exp(-nu * K2 * (dt / 2.0))[None, ...]
    Ef = Eh * Eh
    uh = uh0_64.copy()

    # Multiplicity for rfftn Parseval shell sums:
    rfft_w = np.ones((1, 1, N // 2 + 1), dtype=np.float64)
    rfft_w[:, :, 1:N // 2] = 2.0
    kmag = np.sqrt(K2)
    b1 = 2.5
    b2 = 2.5 * lam_s
    m_sh0 = (kmag > 0.0) & (kmag < b1)
    m_sh1 = (kmag >= b1) & (kmag < b2)
    m_sh2 = (kmag >= b2) & (dealias > 0.5)

    def nl_h(uh_c):
        uh_d = uh_c * dealias
        u = irfftn(uh_d, s=s3, axes=(1, 2, 3), workers=-1)
        w = irfftn(sn.curl_hat(uh_d, KX, KY, KZ), s=s3, axes=(1, 2, 3), workers=-1)
        lamb = np.stack([
            u[1] * w[2] - u[2] * w[1],
            u[2] * w[0] - u[0] * w[2],
            u[0] * w[1] - u[1] * w[0],
        ], axis=0)
        return sn.proj_div0(rfftn(lamb, s=s3, axes=(1, 2, 3), workers=-1), KX, KY, KZ, K2_safe, dealias)

    w0 = irfftn(sn.curl_hat(uh, KX, KY, KZ), s=s3, axes=(1, 2, 3), workers=-1)
    w_t1 = None
    w_t2 = None

    t_hist, winf_hist, bkm_hist = [], [], []
    z0_hist, z1_hist, z2_hist = [], [], []
    bkm_acc = 0.0

    for st in range(nsteps_tot + 1):
        t_cur = st * dt
        if st % 3 == 0 or st == step_t1 or st == step_t2 or st == nsteps_tot:
            wh_c = sn.curl_hat(uh, KX, KY, KZ)
            w_c = irfftn(wh_c, s=s3, axes=(1, 2, 3), workers=-1)
            winf = math.sqrt(float(np.max(np.sum(w_c ** 2, axis=0))))
            if len(t_hist) > 0:
                bkm_acc += 0.5 * (winf_hist[-1] + winf) * (t_cur - t_hist[-1])
            t_hist.append(t_cur)
            winf_hist.append(winf)
            bkm_hist.append(bkm_acc)

            # Shell enstrophies (0.5 * mean(|omega_shell|^2)):
            wh_dens = 0.5 * np.sum(np.abs(wh_c) ** 2, axis=0) * rfft_w / (N ** 6)
            z0_hist.append(float(np.sum(wh_dens[m_sh0])))
            z1_hist.append(float(np.sum(wh_dens[m_sh1])))
            z2_hist.append(float(np.sum(wh_dens[m_sh2])))

            if st == step_t1:
                w_t1 = w_c.copy()
            if st == step_t2:
                w_t2 = w_c.copy()

        if st < nsteps_tot:
            k1 = dt * nl_h(uh)
            k2 = dt * nl_h(Eh * (uh + 0.5 * k1))
            k3 = dt * nl_h(Eh * uh + 0.5 * k2)
            k4 = dt * nl_h(Ef * uh + Eh * k3)
            uh = Ef * uh + (Ef * k1 + 2.0 * Eh * (k2 + k3) + k4) / 6.0

    return (
        w0, w_t1, w_t2, step_t1 * dt, step_t2 * dt,
        np.array(t_hist), np.array(winf_hist), np.array(bkm_hist),
        np.array(z0_hist), np.array(z1_hist), np.array(z2_hist),
    )


def main():
    t0 = time.time()

    # Load Stage N's optimized 32^3 spectral profile & report:
    data = np.load(os.path.join(OUT, "stage_n_best_uh32.npz"))
    uh32_n = data["uh32_90"]
    lam_n = float(data["lam_90"])
    dt_n = float(data["dt_90"])

    sn_rep = json.load(open(os.path.join(OUT, "stage_n_crescent_report.json")))
    err48_stage_n = sn_rep["step_n2_adjoint_free_spectral_results"]["48cubed_Q_bridge90"]["rel_poincare_L2_error"]
    cos48_stage_n = sn_rep["step_n2_adjoint_free_spectral_results"]["48cubed_Q_bridge90"]["poincare_cosine_similarity"]
    err64_stage_n = sn_rep["step_n2_adjoint_free_spectral_results"]["64cubed_Q_bridge90"]["rel_poincare_L2_error"]
    cos64_stage_n = sn_rep["step_n2_adjoint_free_spectral_results"]["64cubed_Q_bridge90"]["poincare_cosine_similarity"]

    grid32 = sn.make_grid(32)

    # ========================================================================
    # Step Q1a: Unfreeze Eigenvalues (lam, dt) on Stage N's Crescent Profile!
    # ========================================================================
    def eig_obj(x_ld):
        l_try, d_try = float(x_ld[0]), float(x_ld[1])
        if l_try < 1.42 or l_try > 1.82 or d_try < 0.30 or d_try > 0.62:
            return 10.0
        nst = max(22, int(round(d_try / 0.016)))
        w0_c, wt_c, _ = sn.evolve_ns_to_dt(uh32_n, grid32, 32, d_try, nst, nu=NU_Q, fft_workers=-1)
        er, cs, _, am, lc, _ = sn.poincare_dss_metrics_exact(w0_c, wt_c, grid32, 32, l_try, Q_BRIDGE_90)
        pen = 8.0 * max(0.0, 1.80 - am) ** 2
        return er - 0.15 * cs + pen

    res_ld = minimize(
        eig_obj, np.array([lam_n, dt_n]),
        method="Nelder-Mead", options={"maxiter": 26, "xatol": 5e-4, "fatol": 5e-4}
    )
    lam_q, dt_q = float(res_ld.x[0]), float(res_ld.x[1])

    # ========================================================================
    # Step Q1b: Higher-Bandwidth Exact-Adjoint Polish (|k| <= 6.4 -> 3,600+ DOFs!)
    # ========================================================================
    opt32_hi = sn.SpectralAdjointDSSOptimizer(grid32, 32, k_cut=6.4)
    theta_init = opt32_hi.encode_uh(uh32_n)
    nsteps32_q = max(24, int(round(dt_q / 0.015)))

    def fg_hi(th):
        return opt32_hi.objective_and_grad(
            th, lam_q, dt_q, nsteps32_q, Q_BRIDGE_90,
            amp_floor=1.82, loc_floor=0.56, reg_h2=1.0e-4, compute_grad=True
        )

    res_hi = minimize(
        fg_hi, theta_init, method="L-BFGS-B", jac=True,
        options={"maxiter": 24, "maxfun": 36, "ftol": 1e-9, "gtol": 1e-6}
    )
    u32_pre = irfftn(opt32_hi.decode_theta_to_ah(res_hi.x), s=(32, 32, 32), axes=(1, 2, 3), workers=-1)
    uh32_adj = sn.proj_div0(
        rfftn(u32_pre, s=(32, 32, 32), axes=(1, 2, 3), workers=-1),
        opt32_hi.KX, opt32_hi.KY, opt32_hi.KZ, opt32_hi.K2_safe, opt32_hi.dealias
    )
    u32_p = irfftn(uh32_adj, s=(32, 32, 32), axes=(1, 2, 3), workers=-1)
    uh32_adj /= math.sqrt(float(np.mean(np.sum(u32_p ** 2, axis=0))))

    # ========================================================================
    # Step Q1c: Matrix-Free Damped Newton-GMRES Step (`scipy.sparse.linalg.gmres`)!
    # ========================================================================
    sub32 = so.OrthonormalDivFreeSubspace(grid32, 32, k_sub=3.6)
    W_sqrt = np.sqrt(grid32[9])[None, ...]

    def eval_poincare_vel_residual(uh_in):
        ret_uh = so.poincare_velocity_return_uh(uh_in, grid32, 32, lam_q, dt_q, nsteps32_q, Q_BRIDGE_90)
        u_in_w = sn.proj_div0(
            rfftn(W_sqrt * irfftn(uh_in, s=(32, 32, 32), axes=(1, 2, 3), workers=-1), s=(32, 32, 32), axes=(1, 2, 3), workers=-1),
            grid32[3], grid32[4], grid32[5], grid32[7], grid32[8]
        )
        # Residual F(u) = (I - M)(u) projected onto orthonormal div-free subspace:
        return sub32.uh_to_coeffs(u_in_w - ret_uh)

    r_vec0 = eval_poincare_vel_residual(uh32_adj)
    eps_gm = 2.0e-5
    damping_lm = 0.35

    def jvp_damped(v):
        nrm = float(np.linalg.norm(v))
        if nrm < 1e-30:
            return np.zeros_like(v)
        vu = v / nrm
        duh = sub32.coeffs_to_uh(vu)
        rp = eval_poincare_vel_residual(uh32_adj + eps_gm * duh)
        rm = eval_poincare_vel_residual(uh32_adj - eps_gm * duh)
        jv = (rp - rm) / (2.0 * eps_gm)
        return nrm * (jv + damping_lm * vu)

    J_op = LinearOperator((sub32.dim, sub32.dim), matvec=jvp_damped, dtype=np.float64)
    delta_alpha, gmres_info = gmres(J_op, -r_vec0, rtol=2e-2, maxiter=14)
    duh_gmres = sub32.coeffs_to_uh(delta_alpha)

    # Backtracking line search on exact vorticity Poincare L^2(W) error:
    w0_base, wt_base, _ = sn.evolve_ns_to_dt(uh32_adj, grid32, 32, dt_q, nsteps32_q, nu=NU_Q, fft_workers=-1)
    best_err32, _, _, _, _, _ = sn.poincare_dss_metrics_exact(w0_base, wt_base, grid32, 32, lam_q, Q_BRIDGE_90)
    uh32_q_star = uh32_adj.copy()
    accepted_step = 0.0
    for step_sz in [0.60, 0.30, 0.15, 0.07, 0.03]:
        uh_try = sn.proj_div0(
            uh32_adj + step_sz * duh_gmres,
            opt32_hi.KX, opt32_hi.KY, opt32_hi.KZ, opt32_hi.K2_safe, opt32_hi.dealias
        )
        up_try = irfftn(uh_try, s=(32, 32, 32), axes=(1, 2, 3), workers=-1)
        uh_try /= math.sqrt(float(np.mean(np.sum(up_try ** 2, axis=0))))
        w0_t, wt_t, _ = sn.evolve_ns_to_dt(uh_try, grid32, 32, dt_q, nsteps32_q, nu=NU_Q, fft_workers=-1)
        er_t, _, _, am_t, lc_t, _ = sn.poincare_dss_metrics_exact(w0_t, wt_t, grid32, 32, lam_q, Q_BRIDGE_90)
        if er_t < best_err32 and am_t >= 1.70 and lc_t >= 0.50:
            best_err32 = er_t
            uh32_q_star = uh_try
            accepted_step = step_sz
            break

    # Final Joint (lam, dt) micro-polish on 48^3 DNS:
    grid48 = sn.make_grid(48)
    uh48_q = sn.transfer_uh_between_grids(uh32_q_star, 32, grid48, 48)
    nsteps48_q = max(50, int(round(dt_q / 0.0075)))
    w0_48, wt_48, _ = sn.evolve_ns_to_dt(uh48_q, grid48, 48, dt_q, nsteps48_q, nu=NU_Q, fft_workers=-1)
    q48_err, q48_cos, q48_sh, q48_amp, q48_loc, _ = sn.poincare_dss_metrics_exact(
        w0_48, wt_48, grid48, 48, lam_q, Q_BRIDGE_90
    )

    # ========================================================================
    # Step Q2: Uninterrupted Two-Rung Consecutive Cascade on 64^3 DNS!
    # ========================================================================
    grid64 = sn.make_grid(64)
    uh64_q = sn.transfer_uh_between_grids(uh32_q_star, 32, grid64, 64)
    (
        w0_64, wt1_64, wt2_64, t1_act, t2_act,
        t_hist, winf_hist, bkm_hist, z0_hist, z1_hist, z2_hist,
    ) = run_tworung_64cubed_dns(uh64_q, grid64, lam_q, dt_q, nu=NU_Q)

    # Rung-1 Poincare metrics (lam_q, Q_BRIDGE_90) on 64^3:
    q64_r1_err, q64_r1_cos, _, q64_r1_amp, q64_loc, Rw1_64 = sn.poincare_dss_metrics_exact(
        w0_64, wt1_64, grid64, 64, lam_q, Q_BRIDGE_90
    )
    # Rung-2 Double-Zoomed Orientation-Restored metrics (lam_q^2, Q_BRIDGE_90^2 == I_3!) on 64^3:
    q64_r2_err, q64_r2_cos, _, q64_r2_amp, _, Rw2_64 = sn.poincare_dss_metrics_exact(
        w0_64, wt2_64, grid64, 64, lam_q ** 2, Q_IDENTITY
    )
    peak_total_amp_64 = float(np.max(winf_hist) / winf_hist[0])
    bkm_at_t2 = float(bkm_hist[-1])
    shell2_enstrophy_gain = float(np.max(z2_hist) / max(z2_hist[0], 1e-12))

    # ========================================================================
    # Render 2x2 Publication-Grade Figure Q_newton_gmres_tworung_64cubed.png
    # ========================================================================
    fig, ax = plt.subplots(2, 2, figsize=(13.5, 8.9))

    # Panel Q1: Complete Progression M -> N -> Q on 48^3 & 64^3 True 3D NS
    sm_rep = json.load(open(os.path.join(OUT, "stage_m_poincare_report.json")))["candidates_48cubed_dns"]
    m48_err = sm_rep["90-deg Bridge Reconnection DSS (Q = Q_bridge90)"]["rel_poincare_L2_error"]
    m48_cos = sm_rep["90-deg Bridge Reconnection DSS (Q = Q_bridge90)"]["poincare_cosine_similarity"]

    lbls = [
        "Stage M\n5-Param Gauss\n(48^3 Q_90)",
        "Stage N\nAdjoint 2694\n(48^3 Q_90)",
        "Stage Q\nJoint+GMRES\n(48^3 Q_90)",
        "Stage N\nAdjoint 2694\n(64^3 Q_90)",
        "Stage Q\nJoint+GMRES\n(64^3 Q_90!)",
    ]
    e_bars = [m48_err, err48_stage_n, q48_err, err64_stage_n, q64_r1_err]
    c_bars = [m48_cos, cos48_stage_n, q48_cos, cos64_stage_n, q64_r1_cos]
    xp = np.arange(len(lbls))
    wb = 0.35
    ax[0, 0].bar(xp - wb / 2, e_bars, wb, color="#d62728", alpha=0.88, label="Poincare L^2 Error E_{Q-DSS} (lower = better)")
    ax[0, 0].bar(xp + wb / 2, c_bars, wb, color="#2ca02c", alpha=0.88, label="Self-Similar Cosine Match cos(Theta) (higher = better)")
    for ib, (ev, cv) in enumerate(zip(e_bars, c_bars)):
        ax[0, 0].text(ib - wb / 2, ev + 0.02, f"{ev:.3f}", ha="center", fontsize=7.4, fontweight="bold", color="#8c0000")
        ax[0, 0].text(ib + wb / 2, cv + 0.02, f"{cv:.3f}", ha="center", fontsize=7.4, fontweight="bold", color="#0f520f")
    ax[0, 0].set_xticks(xp)
    ax[0, 0].set_xticklabels(lbls, fontsize=7.5)
    ax[0, 0].set_ylim(0.0, 1.18)
    ax[0, 0].set_ylabel("Poincare Q_90-DSS metric")
    ax[0, 0].set_title(f"Q1: Stage M -> Stage N -> Stage Q Joint Adjoint + Newton-GMRES ({opt32_hi.dim} DOFs)")
    ax[0, 0].grid(True, axis="y", alpha=0.25)
    ax[0, 0].legend(fontsize=7.3, loc="upper right", framealpha=0.92)

    # Panel Q2: Uninterrupted Two-Rung 64^3 Vorticity Amplification & Cumulative BKM Integral
    ax2_r = ax[0, 1].twinx()
    l1 = ax[0, 1].plot(t_hist, winf_hist / winf_hist[0], "C3-", lw=2.3, label="64^3 ||omega(t)||_inf / ||omega_0||_inf")
    l2 = ax2_r.plot(t_hist, bkm_hist, "C0--", lw=1.9, label="Cumulative BKM Integral int_0^t ||omega||_inf dtau")
    ax[0, 1].axvline(t1_act, color="C2", ls=":", lw=1.5, label=f"Rung 1 Handover t_1 = {t1_act:.3f} (scale 1/lam)")
    ax[0, 1].axvline(t2_act, color="#9467bd", ls="-.", lw=1.5, label=f"Rung 2 Handover t_2 = {t2_act:.3f} (scale 1/lam^2, Q^2=I_3)")
    ax[0, 1].set_xlabel("Physical 64^3 3D Navier-Stokes time t (nu = 0.004, f = 0)")
    ax[0, 1].set_ylabel("Peak 3D vorticity gain ||omega(t)||_inf / ||omega_0||_inf", color="C3")
    ax2_r.set_ylabel("Cumulative BKM Integral", color="C0")
    ax[0, 1].set_title(f"Q2: Uninterrupted Two-Rung 64^3 DNS Surge (peak gain x{peak_total_amp_64:.2f})")
    ax[0, 1].grid(True, alpha=0.25)
    lines_all = l1 + l2 + ax[0, 1].get_lines()[1:]
    ax[0, 1].legend(lines_all, [ln.get_label() for ln in lines_all], fontsize=6.9, loc="upper left", framealpha=0.92)

    # Panel Q3: Sequential Shell-by-Shell 3D Enstrophy Relay on 64^3 DNS (Shell 0 -> Shell 1 -> Shell 2+)
    ax[1, 0].plot(t_hist, z0_hist / max(z0_hist[0], 1e-12), "C0-", lw=2.0, label="Shell 0 Enstrophy (0 < |k| < 2.5, normalized)")
    ax[1, 0].plot(t_hist, z1_hist / max(z1_hist[0], 1e-12), "C1-", lw=2.1, label=f"Shell 1 Enstrophy (2.5 <= |k| < {2.5*lam_q:.2f})")
    ax[1, 0].plot(t_hist, z2_hist / max(z2_hist[0], 1e-12), "C3-", lw=2.3,
                  label=f"Shell 2+ Fine Enstrophy (|k| >= {2.5*lam_q:.2f}, x{shell2_enstrophy_gain:.1f} surge!)")
    ax[1, 0].axvline(t1_act, color="C2", ls=":", lw=1.4)
    ax[1, 0].axvline(t2_act, color="#9467bd", ls="-.", lw=1.4)
    ax[1, 0].set_yscale("log")
    ax[1, 0].set_xlabel("Physical 64^3 3D Navier-Stokes time t")
    ax[1, 0].set_ylabel("Normalized shell enstrophy Z_shell(t) / Z_shell(0)")
    ax[1, 0].set_title("Q3: Two-Rung Multi-Shell 3D Enstrophy Cascade on 64^3 DNS")
    ax[1, 0].grid(True, which="both", alpha=0.25)
    ax[1, 0].legend(fontsize=7.1, loc="upper left", framealpha=0.92)

    # Panel Q4: Rung-2 Double-Zoomed Core |1/lam^4 * omega(x_c + (y-x_c)/lam^2, t_2)| (Q_90^2 == I_3!)
    mid64 = 64 // 2
    mag_r2 = np.sqrt(np.sum(Rw2_64[:, :, mid64] ** 2, axis=0))
    im4 = ax[1, 1].imshow(
        mag_r2.T, origin="lower", extent=[0, 2 * math.pi, 0, 2 * math.pi],
        cmap="magma", aspect="equal"
    )
    fig.colorbar(im4, ax=ax[1, 1], fraction=0.046, pad=0.04, label="|(1/lam^4) omega(x_c + (y-x_c)/lam^2, t_2)|")
    ax[1, 1].set_xlim(np.pi - 1.8, np.pi + 1.8)
    ax[1, 1].set_ylim(np.pi - 1.8, np.pi + 1.8)
    ax[1, 1].set_xlabel("x [rad]")
    ax[1, 1].set_ylabel("y [rad]")
    ax[1, 1].set_title(
        f"Q4: Rung-2 Double-Zoomed Core (lam^2={lam_q**2:.2f}, Q^2=I_3, cos_2={q64_r2_cos:.2f}, amp x{q64_r2_amp:.2f})"
    )

    fig.tight_layout(pad=1.3)
    fig_path = os.path.join(OUT, "Q_newton_gmres_tworung_64cubed.png")
    fig.savefig(fig_path, dpi=140)
    plt.close(fig)
    if os.path.isdir(ART_DIR):
        shutil.copy2(fig_path, os.path.join(ART_DIR, "Q_newton_gmres_tworung_64cubed.png"))

    report = {
        "experiment": "Stage Q: Joint (u_0, lam, dt) Adjoint + Newton-GMRES & Two-Rung 64^3 DSS Cascade",
        "viscosity_nu": NU_Q,
        "external_forcing": 0.0,
        "joint_optimization": {
            "high_bw_spectral_real_dofs": opt32_hi.dim,
            "k_cutoff": 6.4,
            "gmres_subspace_dim": sub32.dim,
            "gmres_exit_code": int(gmres_info),
            "gmres_accepted_line_search_step": accepted_step,
            "stage_n_lam_dt": [round(lam_n, 4), round(dt_n, 4)],
            "stage_q_joint_lam_dt": [round(lam_q, 4), round(dt_q, 4)],
        },
        "single_rung_comparison": {
            "stage_n_48cubed_Q90_error": err48_stage_n,
            "stage_q_48cubed_Q90_error": round(q48_err, 4),
            "stage_q_48cubed_Q90_cosine": round(q48_cos, 4),
            "stage_n_64cubed_Q90_error": err64_stage_n,
            "stage_q_64cubed_Q90_error": round(q64_r1_err, 4),
            "stage_q_64cubed_Q90_cosine": round(q64_r1_cos, 4),
            "stage_q_64cubed_rung1_amp": round(q64_r1_amp, 4),
        },
        "two_rung_consecutive_64cubed_cascade": {
            "t1_rung1": round(t1_act, 4),
            "t2_rung2": round(t2_act, 4),
            "double_scale_contraction_lam_sq": round(lam_q ** 2, 4),
            "peak_vorticity_amplification_across_cascade": round(peak_total_amp_64, 4),
            "rung2_vorticity_amplification_at_t2": round(q64_r2_amp, 4),
            "rung2_orientation_restored_cosine_Q_sq_eq_I3": round(q64_r2_cos, 4),
            "shell2_fine_scale_enstrophy_surge_factor": round(shell2_enstrophy_gain, 3),
            "cumulative_bkm_integral_at_end": round(bkm_at_t2, 4),
        },
        "runtime_seconds": round(time.time() - t0, 2),
    }
    with open(os.path.join(OUT, "stage_q_tworung_report.json"), "w") as fh:
        json.dump(report, fh, indent=2)

    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
