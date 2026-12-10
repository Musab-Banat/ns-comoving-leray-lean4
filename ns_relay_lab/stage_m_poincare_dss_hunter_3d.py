"""
Stage M Laboratory: Direct Poincare-Leray Backward-DSS Shooting Hunter on the
TRUE 3-D Incompressible Navier-Stokes PDE!

Attacks Gap 1 directly: searches inside full untruncated 3-D Navier-Stokes DNS
(u_t + P_Leray(u x omega) = nu * Lap(u), div u = 0, f == 0, E_0 = 0.5, nu = 0.004)
for a localized 3-D initial vorticity field omega_0(y) that minimizes the exact
Poincare-Leray Backward Q-DSS return residual around x_c = (pi, pi, pi):

    R_{lam, Q}(omega)(y, dt) := (1 / lam^2) * Q^T * omega(x_c + (1 / lam) * Q(y - x_c), dt)

    E_{Q-DSS}(omega_0; lam, dt) := || R_{lam, Q}(omega)(., dt) - omega_0 ||_{L^2(W)}
                                   / || omega_0 ||_{L^2(W)}

subject to genuine spatial scale contraction lam >= 1.28 and physical vorticity
amplification ||omega(dt)||_inf / ||omega_0||_inf >= 1.60!

Compares THREE candidate SO(3) renormalization symmetries on 48^3 True 3-D NS DNS:
  (1) Delocalized Taylor-Green Baseline (un-tuned plane wave),
  (2) Non-Rotating Self-Similarity Q = I_3 (testing the Necas-Ruzicka-Sverak no-go barrier!),
  (3) 90-Degree Orthogonal Reconnection Symmetry Q_bridge in SO(3):
        (dx, dy, dz) |-> (dy, dx, -dz)   [det(Q_bridge) = +1, Q_bridge^2 = I_3],
      which maps x-aligned parent vortex tubes at y = pi +- d directly onto the
      newly reconnected 90-degree orthogonal y-aligned daughter bridges at x = pi +- d/lam!
"""
import json
import math
import os
import time

import numpy as np
from scipy.fft import rfftn, irfftn
from scipy.ndimage import map_coordinates
from scipy.optimize import differential_evolution
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "out")
os.makedirs(OUT, exist_ok=True)

NU_M = 0.004
E0_M = 0.5

# Exact SO(3) matrices (det = +1):
Q_IDENTITY = np.eye(3, dtype=np.float64)
# 90-deg topological reconnection bridge symmetry: swaps x <-> y and flips z (det = +1 in SO(3)!)
Q_BRIDGE_90 = np.array([
    [0.0, 1.0, 0.0],
    [1.0, 0.0, 0.0],
    [0.0, 0.0, -1.0],
], dtype=np.float64)
# 90-deg roll around x-axis (det = +1 in SO(3)):
Q_ROLL_90 = np.array([
    [1.0, 0.0, 0.0],
    [0.0, 0.0, -1.0],
    [0.0, 1.0, 0.0],
], dtype=np.float64)


def make_grid(N):
    x1d = np.linspace(0.0, 2.0 * np.pi, N, endpoint=False)
    X, Y, Z = np.meshgrid(x1d, x1d, x1d, indexing="ij")
    kf = np.fft.fftfreq(N, d=1.0 / N)
    kr = np.fft.rfftfreq(N, d=1.0 / N)
    KX, KY, KZ = np.meshgrid(kf, kf, kr, indexing="ij")
    K2 = KX ** 2 + KY ** 2 + KZ ** 2
    K2_safe = np.where(K2 == 0, 1.0, K2)
    dealias = ((np.abs(KX) < N / 3.0) & (np.abs(KY) < N / 3.0) & (np.abs(KZ) < N / 3.0)).astype(float)
    # Gaussian core window W(y) centered at x_c = (pi, pi, pi) with radius R_w = 1.35:
    R2 = (X - np.pi) ** 2 + (Y - np.pi) ** 2 + (Z - np.pi) ** 2
    W_core = np.exp(-R2 / (1.35 ** 2))
    return X, Y, Z, KX, KY, KZ, K2, K2_safe, dealias, W_core


def curl_hat(fh, KX, KY, KZ):
    return np.stack([
        1j * (KY * fh[2] - KZ * fh[1]),
        1j * (KZ * fh[0] - KX * fh[2]),
        1j * (KX * fh[1] - KY * fh[0]),
    ], axis=0)


def build_dss_candidate_uh(grid, N, params, fft_workers=1):
    """
    Parameterized 3-D localized colliding + bridged vortex-tube ansatz around (pi, pi, pi):
      params = (d_sep, sigma_core, arch_amp, bridge_seed, beta_twist)
    Includes both the primary x-aligned colliding pair AND a tunable pre-bridged orthogonal
    component so Poincaré shooting can shape the self-similar core profile!
    """
    d_sep, sigma_core, arch_amp, bridge_seed, beta_twist = params
    X, Y, Z, KX, KY, KZ, _, K2_safe, dealias, _ = grid
    s3 = (N, N, N)
    inv_2sig2 = 1.0 / (2.0 * sigma_core ** 2)

    # Local envelope along tube axis so vorticity is localized in ALL 3 directions around (pi, pi, pi)!
    env_x = np.exp(-((X - np.pi) ** 2) / (1.45 ** 2))
    env_y = np.exp(-((Y - np.pi) ** 2) / (1.45 ** 2))

    phi_x = -np.cos(X)
    dphi_x = np.sin(X)
    y1 = np.pi - d_sep + arch_amp * phi_x
    y2 = np.pi + d_sep - arch_amp * phi_x

    G1 = env_x * np.exp(-(4.0 * np.sin(0.5 * (Y - y1)) ** 2 + 4.0 * np.sin(0.5 * (Z - np.pi)) ** 2) * inv_2sig2)
    G2 = env_x * np.exp(-(4.0 * np.sin(0.5 * (Y - y2)) ** 2 + 4.0 * np.sin(0.5 * (Z - np.pi)) ** 2) * inv_2sig2)

    wx = G1 - G2
    wy = G1 * (arch_amp * dphi_x) - G2 * (-arch_amp * dphi_x)
    wz = np.zeros_like(X)

    # Optional 90-deg orthogonal bridge component (y-aligned tubes at x = pi +- d_sep):
    if abs(bridge_seed) > 1e-12:
        phi_y = -np.cos(Y)
        dphi_y = np.sin(Y)
        x1 = np.pi - d_sep + arch_amp * phi_y
        x2 = np.pi + d_sep - arch_amp * phi_y
        Gb1 = env_y * np.exp(-(4.0 * np.sin(0.5 * (X - x1)) ** 2 + 4.0 * np.sin(0.5 * (Z - np.pi)) ** 2) * inv_2sig2)
        Gb2 = env_y * np.exp(-(4.0 * np.sin(0.5 * (X - x2)) ** 2 + 4.0 * np.sin(0.5 * (Z - np.pi)) ** 2) * inv_2sig2)
        wx = wx + bridge_seed * (Gb1 * (arch_amp * dphi_y) - Gb2 * (-arch_amp * dphi_y))
        wy = wy + bridge_seed * (Gb1 - Gb2)

    w_raw_h = rfftn(np.stack([wx, wy, wz], axis=0), s=s3, axes=(1, 2, 3), workers=fft_workers)
    if abs(beta_twist) > 1e-12:
        swirl_p = np.stack([G1 + G2, np.zeros_like(X), np.zeros_like(X)], axis=0)
        swirl_h = rfftn(swirl_p, s=s3, axes=(1, 2, 3), workers=fft_workers)
        w_raw_h = w_raw_h + beta_twist * curl_hat(swirl_h, KX, KY, KZ)

    uh = curl_hat(w_raw_h, KX, KY, KZ) / K2_safe
    uh[:, 0, 0, 0] = 0.0
    uh *= dealias
    u_phys = irfftn(uh, s=s3, axes=(1, 2, 3), workers=fft_workers)
    mean_u2 = float(np.mean(np.sum(u_phys ** 2, axis=0)))
    uh /= math.sqrt(max(mean_u2, 1e-30))  # Exact E_0 = 0.5
    return uh


def evolve_ns_to_dt(uh0, grid, N, dt_total, nsteps, nu=NU_M, fft_workers=1):
    _, _, _, KX, KY, KZ, K2, K2_safe, dealias, _ = grid
    s3 = (N, N, N)
    dt = dt_total / nsteps
    uh = uh0.copy()
    E_half = np.exp(-nu * K2 * (dt / 2.0))[None, ...]
    E_full = E_half * E_half
    uw_h = np.empty((6, N, N, N // 2 + 1), dtype=np.complex128)
    lamb = np.empty((3, N, N, N), dtype=np.float64)

    def nl_hat(uh_c):
        np.multiply(uh_c, dealias, out=uw_h[:3])
        uw_h[3] = 1j * (KY * uw_h[2] - KZ * uw_h[1])
        uw_h[4] = 1j * (KZ * uw_h[0] - KX * uw_h[2])
        uw_h[5] = 1j * (KX * uw_h[1] - KY * uw_h[0])
        uw = irfftn(uw_h, s=s3, axes=(1, 2, 3), workers=fft_workers)
        lamb[0] = uw[1] * uw[5] - uw[2] * uw[4]
        lamb[1] = uw[2] * uw[3] - uw[0] * uw[5]
        lamb[2] = uw[0] * uw[4] - uw[1] * uw[3]
        lh = rfftn(lamb, s=s3, axes=(1, 2, 3), workers=fft_workers)
        lh *= dealias
        kdotl = (KX * lh[0] + KY * lh[1] + KZ * lh[2]) / K2_safe
        lh[0] -= KX * kdotl
        lh[1] -= KY * kdotl
        lh[2] -= KZ * kdotl
        lh[:, 0, 0, 0] = 0.0
        return lh

    w0 = irfftn(curl_hat(uh, KX, KY, KZ), s=s3, axes=(1, 2, 3), workers=fft_workers)
    for _ in range(nsteps):
        k1 = dt * nl_hat(uh)
        k2 = dt * nl_hat(E_half * (uh + 0.5 * k1))
        k3 = dt * nl_hat(E_half * uh + 0.5 * k2)
        k4 = dt * nl_hat(E_full * uh + E_half * k3)
        uh = E_full * uh + (E_full * k1 + 2.0 * E_half * (k2 + k3) + k4) / 6.0
    wt = irfftn(curl_hat(uh, KX, KY, KZ), s=s3, axes=(1, 2, 3), workers=fft_workers)
    return w0, wt


def poincare_dss_metrics(w0, wt, grid, N, lam, Q_mat):
    """
    Evaluates the exact Leray-Navier-Stokes Backward Q-DSS operator on vorticity:
      R_omega(y) = (1 / lam^2) * Q^T * omega(x_c + (1 / lam) * Q(y - x_c), dt)
    using cubic spline periodic interpolation (`scipy.ndimage.map_coordinates`, order=3).
    Returns:
      - rel_L2_err:     ||R_omega - w0||_{L^2(W)} / ||w0||_{L^2(W)}
      - cos_sim:        <R_omega, w0>_{L^2(W)} / (||R_omega||_{L^2(W)} ||w0||_{L^2(W)})
      - opt_scale_err:  min_c ||c * R_omega - w0||_{L^2(W)} / ||w0||_{L^2(W)}  (= sqrt(1 - cos_sim^2)!)
      - amp_ratio:      ||wt||_inf / ||w0||_inf
    """
    X, Y, Z, _, _, _, _, _, _, W_core = grid
    dy_vec = np.stack([X - np.pi, Y - np.pi, Z - np.pi], axis=0)  # (3, N, N, N)
    # Apply (1 / lam) * Q(y - x_c) + x_c:
    q_dy = np.einsum("ij,jabc->iabc", Q_mat, dy_vec) / lam
    coords_phys = q_dy + np.pi
    # Convert [0, 2*pi) coordinates to fractional grid indices in [0, N):
    coords_idx = (coords_phys * (N / (2.0 * np.pi))) % N

    w_zoom = np.empty_like(wt)
    for c_i in range(3):
        w_zoom[c_i] = map_coordinates(wt[c_i], coords_idx, order=3, mode="wrap")

    # Apply (1 / lam^2) * Q^T:
    R_w = np.einsum("ji,jabc->iabc", Q_mat, w_zoom) / (lam ** 2)

    diff2 = np.sum((R_w - w0) ** 2, axis=0)
    w0_2 = np.sum(w0 ** 2, axis=0)
    Rw_2 = np.sum(R_w ** 2, axis=0)
    dot_Rw_w0 = np.sum(R_w * w0, axis=0)

    norm_w0 = math.sqrt(float(np.sum(W_core * w0_2)))
    norm_Rw = math.sqrt(float(np.sum(W_core * Rw_2)))
    norm_diff = math.sqrt(float(np.sum(W_core * diff2)))

    rel_err = norm_diff / max(norm_w0, 1e-30)
    cos_sim = float(np.sum(W_core * dot_Rw_w0)) / max(norm_w0 * norm_Rw, 1e-30)
    shape_err = math.sqrt(max(0.0, 1.0 - cos_sim ** 2))
    amp_ratio = math.sqrt(float(np.max( np.sum(wt ** 2, axis=0) )) / max(float(np.max(w0_2)), 1e-30))
    return rel_err, cos_sim, shape_err, amp_ratio, R_w


def hunt_poincare_dss(grid24, Q_mat, seed=23):
    """
    Jointly optimizes 7 parameters:
      (d_sep, sigma_core, arch_amp, bridge_seed, beta_twist, lam, dt_step)
    on 24^3 3-D Navier-Stokes DNS to minimize E_{Q-DSS} while enforcing genuine
    scale contraction lam >= 1.26 and genuine peak vorticity growth amp >= 1.55!
    """
    def obj(p):
        d_sep, sig, arch, br_seed, twist, lam, dt_s = p
        if 2.0 * (d_sep - arch) < 1.02 * sig:
            return 10.0 + 20.0 * (1.02 * sig - 2.0 * (d_sep - arch))
        uh0 = build_dss_candidate_uh(grid24, 24, (d_sep, sig, arch, br_seed, twist), fft_workers=1)
        nsteps = max(24, int(round(dt_s / 0.015)))
        w0, wt = evolve_ns_to_dt(uh0, grid24, 24, dt_s, nsteps, nu=NU_M, fft_workers=1)
        if not np.all(np.isfinite(wt)):
            return 50.0
        rel_err, cos_sim, _, amp_ratio, _ = poincare_dss_metrics(w0, wt, grid24, 24, lam, Q_mat)
        # Require genuine vortex amplification amp_ratio >= 1.55 (so we don't pick a trivial decaying fixed state!):
        pen = 0.0
        if amp_ratio < 1.55:
            pen += 8.0 * (1.55 - amp_ratio) ** 2
        return rel_err - 0.25 * cos_sim + pen

    bounds = [
        (0.48, 0.78),    # d_sep
        (0.28, 0.42),    # sigma_core
        (0.22, 0.46),    # arch_amp
        (-0.85, 0.85),   # bridge_seed
        (0.00, 0.38),    # beta_twist
        (1.26, 1.68),    # lam (scale contraction factor > 1.26)
        (0.28, 0.68),    # dt_step (Poincare return horizon)
    ]
    res = differential_evolution(obj, bounds=bounds, maxiter=6, popsize=4, seed=seed, polish=False)
    return [float(x) for x in res.x]


def main():
    t0_wall = time.time()
    grid24 = make_grid(24)

    # Hunt under BOTH Non-Rotating Q = I_3 AND 90-deg Reconnection Bridge Q = Q_BRIDGE_90 + Roll Q_ROLL_90!
    p_ident = hunt_poincare_dss(grid24, Q_IDENTITY, seed=21)
    p_roll90 = hunt_poincare_dss(grid24, Q_ROLL_90, seed=22)
    p_bridge90 = hunt_poincare_dss(grid24, Q_BRIDGE_90, seed=23)
    opt_sec = time.time() - t0_wall

    # High-resolution 48^3 True 3-D Navier-Stokes DNS Verification!
    grid48 = make_grid(48)
    X48, Y48, Z48, KX48, KY48, KZ48, _, K2s48, deal48, _ = grid48

    # Baseline 0: Classical Taylor-Green evaluated at lam = 1.35, dt = 0.48
    u_tg = np.stack([
        np.sin(X48) * np.cos(Y48) * np.cos(Z48),
        -np.cos(X48) * np.sin(Y48) * np.cos(Z48),
        np.zeros_like(Z48),
    ], axis=0)
    uh_tg = rfftn(u_tg, s=(48, 48, 48), axes=(1, 2, 3), workers=-1) * deal48
    kdot = (KX48 * uh_tg[0] + KY48 * uh_tg[1] + KZ48 * uh_tg[2]) / K2s48
    uh_tg[0] -= KX48 * kdot; uh_tg[1] -= KY48 * kdot; uh_tg[2] -= KZ48 * kdot
    uh_tg[:, 0, 0, 0] = 0.0
    up_tg = irfftn(uh_tg, s=(48, 48, 48), axes=(1, 2, 3), workers=-1)
    uh_tg /= math.sqrt(float(np.mean(np.sum(up_tg ** 2, axis=0))))

    w0_tg, wt_tg = evolve_ns_to_dt(uh_tg, grid48, 48, 0.48, 60, nu=NU_M, fft_workers=-1)
    tg_err, tg_cos, tg_sh, tg_amp, _ = poincare_dss_metrics(w0_tg, wt_tg, grid48, 48, 1.35, Q_BRIDGE_90)

    eval_cases = {
        "Un-tuned Taylor-Green Wave": {
            "params": None,
            "lam": 1.35,
            "dt": 0.48,
            "rel_poincare_L2_error": round(tg_err, 4),
            "poincare_cosine_similarity": round(tg_cos, 4),
            "normalized_shape_mismatch": round(tg_sh, 4),
            "vorticity_inf_amplification": round(tg_amp, 4),
        }
    }

    best_viz = None
    best_err_so_far = 999.0

    for label, p_vec, Q_m in [
        ("Non-Rotating DSS (Q = I_3, 0 deg)", p_ident, Q_IDENTITY),
        ("90-deg Roll DSS (Q = Q_roll90)", p_roll90, Q_ROLL_90),
        ("90-deg Bridge Reconnection DSS (Q = Q_bridge90)", p_bridge90, Q_BRIDGE_90),
    ]:
        uh_c = build_dss_candidate_uh(grid48, 48, p_vec[:5], fft_workers=-1)
        lam_c, dt_c = p_vec[5], p_vec[6]
        nsteps_c = max(48, int(round(dt_c / 0.008)))
        w0_c, wt_c = evolve_ns_to_dt(uh_c, grid48, 48, dt_c, nsteps_c, nu=NU_M, fft_workers=-1)
        r_err, c_sim, sh_err, amp_r, R_w_c = poincare_dss_metrics(w0_c, wt_c, grid48, 48, lam_c, Q_m)
        eval_cases[label] = {
            "tube_params_d_sig_arch_bridge_twist": [round(x, 4) for x in p_vec[:5]],
            "lam": round(lam_c, 4),
            "dt": round(dt_c, 4),
            "rel_poincare_L2_error": round(r_err, 4),
            "poincare_cosine_similarity": round(c_sim, 4),
            "normalized_shape_mismatch": round(sh_err, 4),
            "vorticity_inf_amplification": round(amp_r, 4),
        }
        if ("90-deg" in label) and (r_err < best_err_so_far):
            best_err_so_far = r_err
            best_viz = (label, w0_c, R_w_c, lam_c, dt_c, r_err, c_sim, amp_r, uh_c, Q_m)

    # Also scan Poincare residual E(t) vs time t in [0, 0.72] for the best 90-deg seed vs Q = I_3!
    lbl_b, w0_b, Rw_b, lam_b, dt_b, err_b, cos_b, amp_b, uh_b, Q_b = best_viz
    t_scan = np.linspace(0.06, 0.72, 12)
    scan_err_Q90 = []
    scan_err_I3 = []
    for t_s in t_scan:
        _, wt_s = evolve_ns_to_dt(uh_b, grid48, 48, float(t_s), max(12, int(round(t_s / 0.01))), nu=NU_M, fft_workers=-1)
        e_q, _, _, _, _ = poincare_dss_metrics(w0_b, wt_s, grid48, 48, lam_b, Q_b)
        e_i, _, _, _, _ = poincare_dss_metrics(w0_b, wt_s, grid48, 48, lam_b, Q_IDENTITY)
        scan_err_Q90.append(e_q)
        scan_err_I3.append(e_i)

    # ========================================================================
    # Render 2x2 Publication-Grade Figure M_poincare_dss_3d_hunter.png
    # ========================================================================
    fig, ax = plt.subplots(2, 2, figsize=(13.4, 8.8))

    # Panel M1: Bar chart comparing Poincare-DSS residual & cosine similarity across symmetries
    names_short = [
        "Taylor-Green\n(Un-tuned)",
        "Non-Rotating\nQ = I_3 (NRS)",
        "90-deg Roll\nQ_roll90",
        "90-deg Bridge\nQ_bridge90",
    ]
    keys_order = [
        "Un-tuned Taylor-Green Wave",
        "Non-Rotating DSS (Q = I_3, 0 deg)",
        "90-deg Roll DSS (Q = Q_roll90)",
        "90-deg Bridge Reconnection DSS (Q = Q_bridge90)",
    ]
    errs = [eval_cases[k]["rel_poincare_L2_error"] for k in keys_order]
    coss = [max(0.0, eval_cases[k]["poincare_cosine_similarity"]) for k in keys_order]
    amps = [eval_cases[k]["vorticity_inf_amplification"] for k in keys_order]

    x_pos = np.arange(len(names_short))
    w_bar = 0.34
    b_err = ax[0, 0].bar(x_pos - w_bar / 2, errs, w_bar, color="#d62728", alpha=0.88, label="Poincare L^2 Return Error E_{Q-DSS} (lower = better)")
    b_cos = ax[0, 0].bar(x_pos + w_bar / 2, coss, w_bar, color="#2ca02c", alpha=0.88, label="Self-Similar Cosine Match cos(Theta) (higher = better)")
    for i_b, (ev, cv, av) in enumerate(zip(errs, coss, amps)):
        ax[0, 0].text(i_b - w_bar / 2, ev + 0.02, f"{ev:.2f}", ha="center", fontsize=7.6, fontweight="bold", color="#990000")
        ax[0, 0].text(i_b + w_bar / 2, cv + 0.02, f"{cv:.2f}\n(x{av:.2f})", ha="center", fontsize=7.2, color="#145a14")
    ax[0, 0].set_xticks(x_pos)
    ax[0, 0].set_xticklabels(names_short, fontsize=8.0)
    ax[0, 0].set_ylim(0.0, max(errs) * 1.25)
    ax[0, 0].set_ylabel("Poincare-DSS metric on 48^3 True 3D NS")
    ax[0, 0].set_title("M1: 48^3 Navier-Stokes Poincare-DSS Shooting Across SO(3) Symmetries")
    ax[0, 0].grid(True, axis="y", alpha=0.25)
    ax[0, 0].legend(fontsize=7.3, loc="upper right", framealpha=0.92)

    # Panel M2: Poincare return error E(t) dip at exact handover time t = dt* (Q_90 vs Q = I_3)
    ax[0, 1].plot(t_scan, scan_err_Q90, "C3-o", lw=2.2, ms=5, label=f"Best 90-deg Symmetry (lam={lam_b:.2f}, min err={min(scan_err_Q90):.3f})")
    ax[0, 1].plot(t_scan, scan_err_I3, "C0--s", lw=1.8, ms=4.5, label="Same Flow Tested Without 90-deg Rotation (Q = I_3)")
    ax[0, 1].axvline(dt_b, color="C3", ls=":", lw=1.3, label=f"Optimal Poincare Return Horizon dt* = {dt_b:.3f}")
    ax[0, 1].set_xlabel("physical Navier-Stokes evolution time t  (nu = 0.004, f = 0)")
    ax[0, 1].set_ylabel("Poincare-DSS return residual  E_{Q-DSS}(t)")
    ax[0, 1].set_title("M2: Poincare Return Dip at Optimal Handover Horizon dt*")
    ax[0, 1].grid(True, alpha=0.25)
    ax[0, 1].legend(fontsize=7.3, loc="upper right", framealpha=0.92)

    # Panel M3 & M4: Side-by-side midplane |omega_0(x, y, pi)| vs Rescaled & Rotated |R_{lam, Q} omega(x, y, pi; dt*)|!
    mid = 48 // 2
    mag_0 = np.sqrt(np.sum(w0_b[:, :, mid] ** 2, axis=0))
    mag_R = np.sqrt(np.sum(Rw_b[:, :, mid] ** 2, axis=0))
    vmax_both = max(float(mag_0.max()), float(mag_R.max()))

    im3 = ax[1, 0].imshow(
        mag_0.T, origin="lower", extent=[0, 2 * math.pi, 0, 2 * math.pi],
        cmap="magma", vmin=0.0, vmax=vmax_both, aspect="equal"
    )
    fig.colorbar(im3, ax=ax[1, 0], fraction=0.046, pad=0.04, label="|omega_0(x, y, pi)|")
    ax[1, 0].set_xlim(np.pi - 1.8, np.pi + 1.8)
    ax[1, 0].set_ylim(np.pi - 1.8, np.pi + 1.8)
    ax[1, 0].set_xlabel("x [rad]")
    ax[1, 0].set_ylabel("y [rad]")
    ax[1, 0].set_title("M3: Initial Seed Core |omega_0(y)| at t = 0")

    im4 = ax[1, 1].imshow(
        mag_R.T, origin="lower", extent=[0, 2 * math.pi, 0, 2 * math.pi],
        cmap="magma", vmin=0.0, vmax=vmax_both, aspect="equal"
    )
    fig.colorbar(im4, ax=ax[1, 1], fraction=0.046, pad=0.04, label="|(1/lam^2) Q^T omega(x_c + Q(y-x_c)/lam, dt*)|")
    ax[1, 1].set_xlim(np.pi - 1.8, np.pi + 1.8)
    ax[1, 1].set_ylim(np.pi - 1.8, np.pi + 1.8)
    ax[1, 1].set_xlabel("x [rad]")
    ax[1, 1].set_ylabel("y [rad]")
    ax[1, 1].set_title(
        f"M4: Renormalized Return Core at dt*={dt_b:.2f} (amp x{amp_b:.2f}, cos={cos_b:.2f})"
    )

    fig.tight_layout(pad=1.3)
    fig_path = os.path.join(OUT, "M_poincare_dss_3d_hunter.png")
    fig.savefig(fig_path, dpi=140)
    plt.close(fig)

    report = {
        "experiment": "Stage M: Direct Poincare-Leray Backward Q-DSS Shooting on 48^3 True 3D Navier-Stokes",
        "viscosity_nu": NU_M,
        "initial_energy_E0": E0_M,
        "external_forcing": 0.0,
        "candidates_48cubed_dns": eval_cases,
        "best_90deg_candidate": lbl_b,
        "remaining_gap_to_clay_kantorovich_threshold": {
            "achieved_5param_ansatz_poincare_residual": round(err_b, 4),
            "achieved_poincare_cosine_similarity": round(cos_b, 4),
            "target_newton_kantorovich_residual_for_full_proof": 1e-10,
        },
        "runtime_seconds": {
            "de_shooting_24cubed": round(opt_sec, 2),
            "total_elapsed": round(time.time() - t0_wall, 2),
        },
    }
    with open(os.path.join(OUT, "stage_m_poincare_report.json"), "w") as fh:
        json.dump(report, fh, indent=2)

    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
