"""
Stage J1 Laboratory: 3-D Spatial Vortex-Tube Reconnection & Helical Twist AI Hunter!

Tests whether spatially localized 3-D colliding Gaussian vortex tubes on T^3 = [0, 2*pi]^3
overcome the Stage I global plane-wave Bessel dispersion ceiling (||omega||_inf <= 14.26)
at the EXACT SAME initial total kinetic energy E_0 = 0.5 (mean(|u|^2) = 1.0), viscosity
nu = 0.005, and zero external forcing (f == 0).

  1. Exact divergence-free 3-D Biot-Savart construction of periodic arched, tilted, and
     helically twisted Gaussian vortex tubes near collision center (pi, pi, pi):
       omega_ax,j(x,y,z) = gamma_j * G_j(x,y,z) * T_j(x),   T_j(x) = (1, dy_j/dx, dz_j/dx)
       omega_raw = (omega_ax,1 + omega_ax,2) + beta_twist * curl(G_1 T_1 + G_2 T_2)
       u_hat = i * (K x omega_raw_hat) / |K|^2   (2/3 dealiased, rescaled to E_0 = 0.5).
     Note: mirror-symmetric opposite-helicity swirl (H_1 = -H_2, net helicity H = 0)
     preserves the impermeable collision midplane y = pi while injecting intense local
     azimuthal-axial Catalyst-Payload vortex stretching during reconnection!

  2. Fast AI Differential Evolution search (24^3 surrogate DNS, dt=0.015, tmax=0.9)
     over (d_sep, sigma_core, arch_amp, theta_tilt, beta_twist) with sigma_core >= 0.30.

  3. Full 48^3 3-D pseudo-spectral Navier-Stokes DNS (nu=0.005, dt=0.008, tmax=1.0)
     comparing 4 benchmark 3-D geometries at identical E_0 = 0.5:
       (a) Delocalized Classical Taylor-Green Plane-Wave Collision (Stage I baseline),
       (b) Co-Rotating Parallel Gaussian Vortex Tubes (2-D-like viscous merging),
       (c) Classical Anti-Parallel Arched Vortex Tubes (beta_twist = 0, Crow/Kerr),
       (d) AI-Optimized Tilted & Opposite-Helicity Twisted 3-D Vortex-Tube Collider!
"""
import json
import math
import os
import time

import numpy as np
from scipy.fft import rfftn, irfftn
from scipy.optimize import differential_evolution
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "out")
os.makedirs(OUT, exist_ok=True)

NU_DNS = 0.005
E0_TARGET = 0.5  # 0.5 * mean(|u|^2) == 0.5  <=>  mean(|u|^2) == 1.0


# ============================================================================
# 1. 3-D Spectral Grid & Exact Solenoidal Biot-Savart Vortex-Tube Builder
# ============================================================================
def make_3d_dns_grid(N, dtype_real=np.float64):
    x1d = np.linspace(0.0, 2.0 * np.pi, N, endpoint=False, dtype=dtype_real)
    X, Y, Z = np.meshgrid(x1d, x1d, x1d, indexing="ij")
    kf = np.fft.fftfreq(N, d=1.0 / N).astype(dtype_real)
    kr = np.fft.rfftfreq(N, d=1.0 / N).astype(dtype_real)
    KX, KY, KZ = np.meshgrid(kf, kf, kr, indexing="ij")
    K2 = KX ** 2 + KY ** 2 + KZ ** 2
    K2_safe = np.where(K2 == 0, dtype_real(1.0), K2)
    dealias = (
        (np.abs(KX) < N / 3.0) & (np.abs(KY) < N / 3.0) & (np.abs(KZ) < N / 3.0)
    ).astype(dtype_real)
    r_weight = np.full(kr.shape, 2.0, dtype=dtype_real)
    r_weight[0] = 1.0
    if N % 2 == 0:
        r_weight[-1] = 1.0
    r_weight = r_weight[None, None, :]
    return X, Y, Z, KX, KY, KZ, K2, K2_safe, dealias, r_weight, x1d


def curl_hat(fh, KX, KY, KZ):
    c1j = np.complex64(1j) if KX.dtype == np.float32 else 1j
    return np.stack([
        c1j * (KY * fh[2] - KZ * fh[1]),
        c1j * (KZ * fh[0] - KX * fh[2]),
        c1j * (KX * fh[1] - KY * fh[0]),
    ], axis=0)


def build_vortex_tubes_uh(
    grid,
    N,
    d_sep,
    sigma_core,
    arch_amp,
    theta_tilt,
    beta_twist,
    gamma2=-1.0,
    opposite_helicity=True,
    fft_workers=-1,
):
    """
    Constructs two periodic 3-D Gaussian vortex tubes C_1(x), C_2(x) near (pi, pi, pi),
    applies optional helical swirl beta_twist * curl(G * T), projects via exact 3-D
    Biot-Savart uh = i * (K x omega_raw_hat) / |K|^2 with 2/3 dealiasing, and rescales
    to exact initial kinetic energy E_0 = 0.5 (mean(|u|^2) == 1.0).
    """
    X, Y, Z, KX, KY, KZ, _, K2_safe, dealias, _, _ = grid
    rt = KX.dtype
    s3 = (N, N, N)
    # Periodic arch centered at collision plane x = pi: phi(pi) = +1, phi(0) = -1
    phi = -np.cos(X)
    dphi = np.sin(X)

    ct = rt.type(math.cos(float(theta_tilt)))
    st = rt.type(math.sin(float(theta_tilt)))
    d_s = rt.type(d_sep)
    amp_s = rt.type(arch_amp)
    pi_t = rt.type(np.pi)
    half_t = rt.type(0.5)
    two_t = rt.type(2.0)

    # Tube 1 centerline & tangent T_1(x) = (1, dy_1/dx, dz_1/dx)
    y1 = pi_t - d_s + (amp_s * ct) * phi
    z1 = pi_t + (amp_s * st) * phi
    dy1 = (amp_s * ct) * dphi
    dz1 = (amp_s * st) * dphi

    # Tube 2 centerline & tangent T_2(x) = (1, dy_2/dx, dz_2/dx)
    y2 = pi_t + d_s - (amp_s * ct) * phi
    z2 = pi_t + (amp_s * st) * phi
    dy2 = -(amp_s * ct) * dphi
    dz2 = (amp_s * st) * dphi

    # Smooth C^inf periodic chordal distance 2*sin((coord - center)/2) on T^3
    inv_2sig2 = rt.type(1.0 / (2.0 * float(sigma_core) ** 2))
    dy_1 = two_t * np.sin(half_t * (Y - y1))
    dz_1 = two_t * np.sin(half_t * (Z - z1))
    G1 = np.exp(-(dy_1 ** 2 + dz_1 ** 2) * inv_2sig2)

    dy_2 = two_t * np.sin(half_t * (Y - y2))
    dz_2 = two_t * np.sin(half_t * (Z - z2))
    G2 = np.exp(-(dy_2 ** 2 + dz_2 ** 2) * inv_2sig2)

    # Unoriented tube tangent fields G_j * T_j(x) (each identically div-free in continuum!)
    gT_both = np.stack([
        G1, G1 * dy1, G1 * dz1,
        G2, G2 * dy2, G2 * dz2,
    ], axis=0)
    gT_both_h = rfftn(gT_both, s=s3, axes=(1, 2, 3), workers=fft_workers)
    gT1_h, gT2_h = gT_both_h[:3], gT_both_h[3:]

    # Axial vorticity: gamma1 = +1, gamma2 = -1 (anti-parallel) or +1 (co-rotating)
    w_ax_h = gT1_h + rt.type(gamma2) * gT2_h

    if abs(float(beta_twist)) > 1e-14:
        # For anti-parallel tubes (gamma2 = -1), gT1 + gT2 gives opposite helicity H_1 = -H_2
        # (mirror-symmetric across y = pi), whereas gT1 - gT2 gives same-helicity chiral swirl.
        w_swirl_src = (gT1_h + gT2_h) if opposite_helicity else w_ax_h
        wh_raw = w_ax_h + rt.type(beta_twist) * curl_hat(w_swirl_src, KX, KY, KZ)
    else:
        wh_raw = w_ax_h

    # Exact Fourier Biot-Savart: uh = i * (K x omega_raw_hat) / K2_safe
    uh = curl_hat(wh_raw, KX, KY, KZ) / K2_safe
    uh[:, 0, 0, 0] = 0.0
    uh *= dealias

    u_phys = irfftn(uh, s=s3, axes=(1, 2, 3), workers=fft_workers)
    mean_u2 = float(np.mean(np.sum(u_phys ** 2, axis=0)))
    uh /= rt.type(math.sqrt(mean_u2))  # Enforces 0.5 * mean(|u|^2) == 0.5 EXACTLY
    return uh


def build_taylor_green_uh(grid, N, fft_workers=-1):
    X, Y, Z, KX, KY, KZ, _, K2_safe, dealias, _, _ = grid
    s3 = (N, N, N)
    u_tg = np.stack([
        np.sin(X) * np.cos(Y) * np.cos(Z),
        -np.cos(X) * np.sin(Y) * np.cos(Z),
        np.zeros_like(Z),
    ], axis=0)
    uh = rfftn(u_tg, s=s3, axes=(1, 2, 3), workers=fft_workers)
    uh[:, 0, 0, 0] = 0.0
    kdotu = (KX * uh[0] + KY * uh[1] + KZ * uh[2]) / K2_safe
    uh[0] -= KX * kdotu
    uh[1] -= KY * kdotu
    uh[2] -= KZ * kdotu
    uh *= dealias
    u_phys = irfftn(uh, s=s3, axes=(1, 2, 3), workers=fft_workers)
    uh /= math.sqrt(float(np.mean(np.sum(u_phys ** 2, axis=0))))
    return uh


# ============================================================================
# 2. Fast Surrogate DNS (24^3) & Full Diagnostic 3-D Navier-Stokes DNS (48^3)
# ============================================================================
def run_surrogate_24_dns(uh0, grid, nu=NU_DNS, dt=0.015, tmax=0.9):
    """Fast 24^3 integrating-factor RK4 DNS returning (w_inf(0), max_t w_inf(t))."""
    _, _, _, KX, KY, KZ, K2, K2_safe, dealias, _, _ = grid
    rt = KX.dtype
    c1j = np.complex64(1j) if rt == np.float32 else 1j
    dt_t = rt.type(dt)
    half_t = rt.type(0.5)
    two_t = rt.type(2.0)
    inv6_t = rt.type(1.0 / 6.0)
    N = 24
    s3 = (N, N, N)
    uh = uh0.copy()
    E_half = np.exp(rt.type(-nu * (dt / 2.0)) * K2)[None, ...]
    E_full = E_half * E_half
    uw_h = np.empty((6, N, N, N // 2 + 1), dtype=uh.dtype)
    lamb = np.empty((3, N, N, N), dtype=rt)

    def nl_hat(uh_c):
        np.multiply(uh_c, dealias, out=uw_h[:3])
        uw_h[3] = c1j * (KY * uw_h[2] - KZ * uw_h[1])
        uw_h[4] = c1j * (KZ * uw_h[0] - KX * uw_h[2])
        uw_h[5] = c1j * (KX * uw_h[1] - KY * uw_h[0])
        uw = irfftn(uw_h, s=s3, axes=(1, 2, 3), workers=1)
        lamb[0] = uw[1] * uw[5] - uw[2] * uw[4]
        lamb[1] = uw[2] * uw[3] - uw[0] * uw[5]
        lamb[2] = uw[0] * uw[4] - uw[1] * uw[3]
        lh = rfftn(lamb, s=s3, axes=(1, 2, 3), workers=1)
        lh *= dealias
        kdotl = (KX * lh[0] + KY * lh[1] + KZ * lh[2]) / K2_safe
        lh[0] -= KX * kdotl
        lh[1] -= KY * kdotl
        lh[2] -= KZ * kdotl
        lh[:, 0, 0, 0] = 0.0
        return lh

    w0_p = irfftn(curl_hat(uh, KX, KY, KZ), s=s3, axes=(1, 2, 3), workers=1)
    winf0 = math.sqrt(float(np.max(np.sum(w0_p ** 2, axis=0))))
    winf_max = winf0
    nsteps = int(round(tmax / dt))
    for step in range(1, nsteps + 1):
        k1 = dt_t * nl_hat(uh)
        k2 = dt_t * nl_hat(E_half * (uh + half_t * k1))
        k3 = dt_t * nl_hat(E_half * uh + half_t * k2)
        k4 = dt_t * nl_hat(E_full * uh + E_half * k3)
        uh = E_full * uh + (E_full * k1 + two_t * E_half * (k2 + k3) + k4) * inv6_t
        if step % 5 == 0 or step == nsteps:
            wp = irfftn(curl_hat(uh, KX, KY, KZ), s=s3, axes=(1, 2, 3), workers=1)
            wi = math.sqrt(float(np.max(np.sum(wp ** 2, axis=0))))
            if not math.isfinite(wi):
                return winf0, winf0
            if wi > winf_max:
                winf_max = wi
    return winf0, winf_max


def run_full_diagnostics_3d_dns(
    uh0, grid, N=48, nu=NU_DNS, dt=0.008, tmax=1.0, diag_every=3, capture_peak_slice=False
):
    """
    Full 64-bit 3-D incompressible Navier-Stokes pseudo-spectral DNS on T^3 (f == 0):
      u_t = P_Leray(u x omega) + nu * Lap(u),  div(u) == 0.
    Tracks:
      - ||omega(t)||_inf and relative gain ||omega(t)||_inf / ||omega(0)||_inf
      - Enstrophy Omega(t) = 0.5 * mean(|omega|^2)
      - Spatial localization IPR_omega(t) = mean(|omega|^4) / (mean(|omega|^2)^2)
      - Normalized 3-D vortex stretching S_stretch(t) = mean(omega . (omega . grad) u) / mean(|omega|^2)
      - Effective smallest vortex scale l_eff(t) = sqrt(mean(|omega|^2) / mean(|curl(omega)|^2))
    """
    _, _, _, KX, KY, KZ, K2, K2_safe, dealias, r_weight, _ = grid
    s3 = (N, N, N)
    uh = uh0.copy()
    assert np.all(np.isfinite(uh)), "Initial state contains non-finite values!"

    # Verify exact E_0 and solenoidal condition at t = 0
    u0_p = irfftn(uh, s=s3, axes=(1, 2, 3), workers=-1)
    E0_check = 0.5 * float(np.mean(np.sum(u0_p ** 2, axis=0)))
    div_u0_h = 1j * (KX * uh[0] + KY * uh[1] + KZ * uh[2])
    max_div_u0 = float(np.max(np.abs(irfftn(div_u0_h, s=s3, axes=(0, 1, 2), workers=-1))))

    E_half = np.exp(-nu * K2 * (dt / 2.0))[None, ...]
    E_full = E_half * E_half
    uw_h = np.empty((6, N, N, N // 2 + 1), dtype=np.complex128)
    ws_h = np.empty((8, N, N, N // 2 + 1), dtype=np.complex128)
    lamb = np.empty((3, N, N, N), dtype=np.float64)

    def nl_hat(uh_c):
        np.multiply(uh_c, dealias, out=uw_h[:3])
        uw_h[3] = 1j * (KY * uw_h[2] - KZ * uw_h[1])
        uw_h[4] = 1j * (KZ * uw_h[0] - KX * uw_h[2])
        uw_h[5] = 1j * (KX * uw_h[1] - KY * uw_h[0])
        uw = irfftn(uw_h, s=s3, axes=(1, 2, 3), workers=-1)
        lamb[0] = uw[1] * uw[5] - uw[2] * uw[4]
        lamb[1] = uw[2] * uw[3] - uw[0] * uw[5]
        lamb[2] = uw[0] * uw[4] - uw[1] * uw[3]
        lh = rfftn(lamb, s=s3, axes=(1, 2, 3), workers=-1)
        lh *= dealias
        kdotl = (KX * lh[0] + KY * lh[1] + KZ * lh[2]) / K2_safe
        lh[0] -= KX * kdotl
        lh[1] -= KY * kdotl
        lh[2] -= KZ * kdotl
        lh[:, 0, 0, 0] = 0.0
        return lh

    def compute_diag(uh_c):
        # Batch vorticity omega (3) + symmetric strain S_ij (5 independent components, Szz = -Sxx - Syy)
        wh = curl_hat(uh_c, KX, KY, KZ)
        ws_h[0:3] = wh
        ws_h[3] = 1j * KX * uh_c[0]                      # S_xx
        ws_h[4] = 1j * KY * uh_c[1]                      # S_yy
        ws_h[5] = 0.5j * (KY * uh_c[0] + KX * uh_c[1])   # S_xy
        ws_h[6] = 0.5j * (KZ * uh_c[0] + KX * uh_c[2])   # S_xz
        ws_h[7] = 0.5j * (KZ * uh_c[1] + KY * uh_c[2])   # S_yz
        ws = irfftn(ws_h, s=s3, axes=(1, 2, 3), workers=-1)
        wx, wy, wz = ws[0], ws[1], ws[2]
        Sxx, Syy, Sxy, Sxz, Syz = ws[3], ws[4], ws[5], ws[6], ws[7]
        Szz = -(Sxx + Syy)

        w2 = wx ** 2 + wy ** 2 + wz ** 2
        if not np.all(np.isfinite(w2)):
            raise FloatingPointError("Non-finite vorticity encountered in 3D DNS!")

        mean_w2 = float(np.mean(w2))
        ens = 0.5 * mean_w2
        w_inf = math.sqrt(float(np.max(w2)))
        ipr = float(np.mean(w2 ** 2)) / max(mean_w2 ** 2, 1e-30)

        # Exact quadratic stretching omega . (omega . grad) u == omega^T S omega
        stretch_density = (
            wx ** 2 * Sxx + wy ** 2 * Syy + wz ** 2 * Szz
            + 2.0 * (wx * wy * Sxy + wx * wz * Sxz + wy * wz * Syz)
        )
        s_stretch = float(np.mean(stretch_density)) / max(mean_w2, 1e-30)

        # Parseval identity for div-free vorticity: mean(|curl(omega)|^2) == sum(r_weight * K^2 * |wh|^2) / N^6
        mean_curl_w2 = float(
            np.sum(r_weight * K2 * (np.abs(wh[0]) ** 2 + np.abs(wh[1]) ** 2 + np.abs(wh[2]) ** 2))
        ) / (N ** 6)
        l_eff = math.sqrt(mean_w2 / max(mean_curl_w2, 1e-30))

        Emode = 0.5 * r_weight * (
            np.abs(uh_c[0]) ** 2 + np.abs(uh_c[1]) ** 2 + np.abs(uh_c[2]) ** 2
        ) / (N ** 6)
        E_tot = float(np.sum(Emode))
        return w_inf, ens, ipr, s_stretch, l_eff, E_tot, w2

    ts = [0.0]
    w0, ens0, ipr0, s0, leff0, et0, w2_0 = compute_diag(uh)
    winf_h, ens_h, ipr_h, stretch_h, leff_h, etot_h = [w0], [ens0], [ipr0], [s0], [leff0], [et0]

    peak_info = None
    if capture_peak_slice:
        idx0 = np.unravel_index(int(np.argmax(w2_0)), w2_0.shape)
        peak_info = {
            "t_peak": 0.0,
            "w_inf_peak": w0,
            "peak_ijk": idx0,
            "slice_xy_wmag": np.sqrt(w2_0[:, :, idx0[2]]).copy(),
        }

    nsteps = int(round(tmax / dt))
    for step in range(1, nsteps + 1):
        k1 = dt * nl_hat(uh)
        k2 = dt * nl_hat(E_half * (uh + 0.5 * k1))
        k3 = dt * nl_hat(E_half * uh + 0.5 * k2)
        k4 = dt * nl_hat(E_full * uh + E_half * k3)
        uh = E_full * uh + (E_full * k1 + 2.0 * E_half * (k2 + k3) + k4) / 6.0

        if step % diag_every == 0 or step == nsteps:
            t_cur = round(step * dt, 6)
            wi, es, ip, st_r, le, et, w2_cur = compute_diag(uh)
            ts.append(t_cur)
            winf_h.append(wi)
            ens_h.append(es)
            ipr_h.append(ip)
            stretch_h.append(st_r)
            leff_h.append(le)
            etot_h.append(et)
            if capture_peak_slice and wi > peak_info["w_inf_peak"]:
                idx_p = np.unravel_index(int(np.argmax(w2_cur)), w2_cur.shape)
                peak_info = {
                    "t_peak": t_cur,
                    "w_inf_peak": wi,
                    "peak_ijk": idx_p,
                    "slice_xy_wmag": np.sqrt(w2_cur[:, :, idx_p[2]]).copy(),
                }

    out = {
        "t": np.array(ts),
        "w_inf": np.array(winf_h),
        "enstrophy": np.array(ens_h),
        "ipr_omega": np.array(ipr_h),
        "s_stretch": np.array(stretch_h),
        "l_eff": np.array(leff_h),
        "energy": np.array(etot_h),
        "E0_verified": E0_check,
        "max_div_u0": max_div_u0,
        "peak_info": peak_info,
    }
    return out


# ============================================================================
# 3. AI Differential Evolution Hunter on 24^3 Surrogate Grid
# ============================================================================
grid24_f32 = make_3d_dns_grid(24, dtype_real=np.float32)


def _surrogate_objective(params):
    d_sep, sigma_core, arch_amp, theta_tilt, beta_twist = params
    # Enforce cleanly separated distinct vortex cores at t = 0 even at arch apex x = pi:
    apex_sep = 2.0 * (d_sep - arch_amp * math.cos(theta_tilt))
    min_allowed_sep = 1.08 * sigma_core
    if apex_sep < min_allowed_sep:
        return 100.0 * (min_allowed_sep - apex_sep)
    uh0 = build_vortex_tubes_uh(
        grid24_f32, 24, d_sep, sigma_core, arch_amp, theta_tilt, beta_twist,
        gamma2=-1.0, opposite_helicity=True, fft_workers=1,
    )
    w0, wmax = run_surrogate_24_dns(uh0, grid24_f32, nu=NU_DNS, dt=0.015, tmax=0.9)
    gain = wmax / max(w0, 1e-12)
    # Maximize both peak 3D vorticity ||omega(t)||_inf and relative amplification gain!
    return -(wmax + 6.0 * gain)


def main():
    t_start = time.time()

    # Step 1: Fast AI optimization over (d_sep, sigma_core, arch_amp, theta_tilt, beta_twist)
    t_opt0 = time.time()
    bounds = [
        (0.52, 0.85),   # d_sep: half-separation between tube baselines
        (0.30, 0.44),   # sigma_core >= 0.30 (well-resolved on 48^3!)
        (0.20, 0.50),   # arch_amp: periodic cos(x) arch amplitude toward collision center
        (0.00, 1.30),   # theta_tilt: tent/inclination angle in (y, z) plane [rad]
        (-0.32, 0.32),  # beta_twist: axial/helical swirl strength
    ]
    opt_res = differential_evolution(
        _surrogate_objective,
        bounds=bounds,
        maxiter=5,
        popsize=4,
        seed=11,
        polish=False,
    )
    best_params = [float(x) for x in opt_res.x]
    t_opt_elapsed = time.time() - t_opt0

    # Step 2: High-resolution 48^3 full 3-D Navier-Stokes DNS across the 4 benchmark configurations
    grid48 = make_3d_dns_grid(48, dtype_real=np.float64)
    x1d_48 = grid48[10]

    # (a) Delocalized Classical Taylor-Green Plane-Wave Collision (Stage I baseline)
    uh_tg = build_taylor_green_uh(grid48, 48)

    # (b) Co-Rotating Parallel Gaussian Vortex Tubes (gamma1 = gamma2 = +1, 2D-like merging)
    params_corot = [0.65, 0.35, 0.0, 0.0, 0.0]
    uh_corot = build_vortex_tubes_uh(
        grid48, 48, *params_corot, gamma2=+1.0, opposite_helicity=True
    )

    # (c) Classical Anti-Parallel Arched Vortex Tubes (beta_twist = 0, Crow/Kerr reconnection)
    params_crow = [0.62, 0.34, 0.42, 0.65, 0.0]
    uh_crow = build_vortex_tubes_uh(
        grid48, 48, *params_crow, gamma2=-1.0, opposite_helicity=True
    )

    # (d) AI-Optimized Tilted & Twisted 3-D Vortex-Tube Collider
    uh_ai = build_vortex_tubes_uh(
        grid48, 48, *best_params, gamma2=-1.0, opposite_helicity=True
    )

    benchmarks = [
        ("Delocalized Taylor-Green Plane Waves", uh_tg, "C0", ":", False),
        ("Co-Rotating Parallel Vortex Tubes", uh_corot, "C2", "-.", False),
        ("Classical Anti-Parallel Arched Tubes (twist=0)", uh_crow, "C1", "--", False),
        ("AI-Optimized Tilted & Twisted 3D Tubes", uh_ai, "C3", "-", True),
    ]

    results = {}
    summary_json = {}
    for label, uh_init, _, _, cap_slice in benchmarks:
        res = run_full_diagnostics_3d_dns(
            uh_init, grid48, N=48, nu=NU_DNS, dt=0.008, tmax=1.0,
            diag_every=3, capture_peak_slice=cap_slice,
        )
        results[label] = res
        idx_wmax = int(np.argmax(res["w_inf"]))
        idx_emax = int(np.argmax(res["enstrophy"]))
        summary_json[label] = {
            "E0_verified": round(float(res["E0_verified"]), 10),
            "final_energy": round(float(res["energy"][-1]), 6),
            "max_initial_div_u": float(res["max_div_u0"]),
            "initial_vorticity_inf": round(float(res["w_inf"][0]), 4),
            "peak_vorticity_inf": round(float(res["w_inf"][idx_wmax]), 4),
            "t_at_peak_vorticity": round(float(res["t"][idx_wmax]), 4),
            "vorticity_inf_amplification": round(
                float(res["w_inf"][idx_wmax] / res["w_inf"][0]), 4
            ),
            "initial_enstrophy": round(float(res["enstrophy"][0]), 4),
            "peak_enstrophy": round(float(res["enstrophy"][idx_emax]), 4),
            "t_at_peak_enstrophy": round(float(res["t"][idx_emax]), 4),
            "enstrophy_amplification": round(
                float(res["enstrophy"][idx_emax] / res["enstrophy"][0]), 4
            ),
            "initial_IPR_omega": round(float(res["ipr_omega"][0]), 4),
            "peak_IPR_omega": round(float(np.max(res["ipr_omega"])), 4),
            "peak_stretching_rate_S": round(float(np.max(res["s_stretch"])), 4),
            "initial_l_eff": round(float(res["l_eff"][0]), 4),
            "min_l_eff": round(float(np.min(res["l_eff"])), 4),
            "scale_contraction_ratio_l0_over_lmin": round(
                float(res["l_eff"][0] / np.min(res["l_eff"])), 4
            ),
        }

    # Fast 32^3 ablation check isolating opposite-helicity swirl vs untwisted & same-helicity chiral swirl
    grid32 = make_3d_dns_grid(32, dtype_real=np.float64)
    params_ai_untwisted = best_params[:4] + [0.0]
    uh32_opp = build_vortex_tubes_uh(grid32, 32, *best_params, gamma2=-1.0, opposite_helicity=True)
    uh32_untwist = build_vortex_tubes_uh(grid32, 32, *params_ai_untwisted, gamma2=-1.0, opposite_helicity=True)
    uh32_samehel = build_vortex_tubes_uh(grid32, 32, *best_params, gamma2=-1.0, opposite_helicity=False)
    res_opp32 = run_full_diagnostics_3d_dns(uh32_opp, grid32, N=32, nu=NU_DNS, dt=0.010, tmax=1.0, diag_every=5)
    res_untwist_ablation = run_full_diagnostics_3d_dns(uh32_untwist, grid32, N=32, nu=NU_DNS, dt=0.010, tmax=1.0, diag_every=5)
    res_samehel_ablation = run_full_diagnostics_3d_dns(uh32_samehel, grid32, N=32, nu=NU_DNS, dt=0.010, tmax=1.0, diag_every=5)

    stage_i_tg_alltime_ceiling = 12.5665
    stage_i_ai_planewave_ceiling = 14.2586
    ai_res = results["AI-Optimized Tilted & Twisted 3D Tubes"]
    ai_wmax = float(np.max(ai_res["w_inf"]))
    ai_gain = float(ai_wmax / ai_res["w_inf"][0])

    # ============================================================================
    # 4. Publication-Grade 2x2 Figure (out/J1_3d_vortex_reconnection.png)
    # ============================================================================
    fig, ax = plt.subplots(2, 2, figsize=(13.2, 8.6))

    # Panel J1a: Peak 3D Vorticity ||omega(t)||_inf vs t at Matched E_0 = 0.5
    for label, _, col, ls, _ in benchmarks:
        r = results[label]
        w_pk = float(np.max(r["w_inf"]))
        ax[0, 0].plot(
            r["t"], r["w_inf"], color=col, ls=ls, lw=2.2,
            label=f"{label} (peak {w_pk:.1f})",
        )
    ax[0, 0].axhline(
        stage_i_ai_planewave_ceiling, color="0.35", ls="--", lw=1.2,
        label=f"Stage I Plane-Wave AI Ceiling ({stage_i_ai_planewave_ceiling:.2f})",
    )
    ax[0, 0].set_xlim(0.0, 1.0)
    ax[0, 0].set_ylim(0.0, ai_wmax * 1.34)
    ax[0, 0].set_xlabel("time t (48^3 True 3D Navier-Stokes DNS, nu=0.005, E_0=0.5)")
    ax[0, 0].set_ylabel(r"peak 3D vorticity $||\omega(t)||_\infty$")
    ax[0, 0].set_title("J1a: Spatial Localization Crushes the Plane-Wave Ceiling!")
    ax[0, 0].grid(True, alpha=0.22)
    ax[0, 0].legend(fontsize=7.2, loc="upper left", framealpha=0.93)

    # Panel J1b: Vorticity Amplification Gain ||omega(t)||_inf / ||omega(0)||_inf & Stretching Inset
    for label, _, col, ls, _ in benchmarks:
        r = results[label]
        gain_curve = r["w_inf"] / r["w_inf"][0]
        ax[0, 1].plot(
            r["t"], gain_curve, color=col, ls=ls, lw=2.2,
            label=f"{label} (x{np.max(gain_curve):.2f}, S_max={np.max(r['s_stretch']):.2f})",
        )
    ax[0, 1].axhline(1.0, color="0.5", ls=":", lw=1.0)
    ax[0, 1].set_xlim(0.0, 1.0)
    ax[0, 1].set_ylim(0.55, max(ai_gain * 1.52, 6.2))
    ax[0, 1].set_xlabel("time t (matched initial kinetic energy E_0 = 0.5)")
    ax[0, 1].set_ylabel(r"vorticity amplification $||\omega(t)||_\infty / ||\omega(0)||_\infty$")
    ax[0, 1].set_title("J1b: 3D Reconnection Gain & Normalized Vortex Stretching")
    ax[0, 1].grid(True, alpha=0.22)
    ax[0, 1].legend(fontsize=6.7, loc="upper right", framealpha=0.93)

    # Clean inset in upper-left empty region of J1b showing S_stretch(t) vs viscous cutoff nu / l_eff^2
    ax_ins = ax[0, 1].inset_axes([0.07, 0.54, 0.34, 0.39])
    for label, _, col, ls, _ in benchmarks:
        r = results[label]
        ax_ins.plot(r["t"], r["s_stretch"], color=col, ls=ls, lw=1.35)
    visc_cut_ai = NU_DNS / (ai_res["l_eff"] ** 2)
    ax_ins.plot(ai_res["t"], visc_cut_ai, "k:", lw=1.15, label=r"$\nu/\ell_{\mathrm{eff}}^2$ (AI)")
    ax_ins.set_xlim(0.0, 1.0)
    ax_ins.set_title(r"$S_{\mathrm{stretch}}(t)$ vs $\nu/\ell_{\mathrm{eff}}^2$", fontsize=6.6, pad=2)
    ax_ins.tick_params(labelsize=6.0)
    ax_ins.grid(True, alpha=0.2)
    ax_ins.legend(fontsize=5.8, loc="upper left", framealpha=0.85)

    # Panel J1c: Spatial Localization IPR_omega(t) & Effective Vortex Scale Contraction l_eff(t)
    ax_c = ax[1, 0]
    for label, _, col, ls, _ in benchmarks:
        r = results[label]
        ax_c.plot(
            r["t"], r["ipr_omega"], color=col, ls=ls, lw=2.1,
            label=(
                f"{label}\n"
                f"  IPR_max={np.max(r['ipr_omega']):.1f}, l_eff: {r['l_eff'][0]:.2f}->{np.min(r['l_eff']):.2f}"
            ),
        )
    ax_c.set_xlim(0.0, 1.0)
    ax_c.set_ylim(0.0, float(np.max(ai_res["ipr_omega"])) * 1.28)
    ax_c.set_xlabel("time t (core pinching increases IPR and shrinks scale l_eff)")
    ax_c.set_ylabel(r"spatial localization $\mathrm{IPR}_\omega(t) = \langle|\omega|^4\rangle / \langle|\omega|^2\rangle^2$")
    ax_c.set_title(r"J1c: 3D Core Localization $\mathrm{IPR}_\omega(t)$ & Scale Contraction $\ell_{\mathrm{eff}}$")
    ax_c.grid(True, alpha=0.22)
    ax_c.legend(fontsize=6.6, loc="upper left", framealpha=0.92)

    # Panel J1d: Collision-Plane 2D Cross-Section |omega(x, y, z*)| at Peak Reconnection t*
    pk = ai_res["peak_info"]
    slice_xy = pk["slice_xy_wmag"]
    iz_star = pk["peak_ijk"][2]
    z_star = float(x1d_48[iz_star])
    t_star = float(pk["t_peak"])
    x_star = float(x1d_48[pk["peak_ijk"][0]])
    y_star = float(x1d_48[pk["peak_ijk"][1]])

    # Periodic wrap endpoint (2*pi) for seamless contour/heatmap plotting
    x_plot = np.append(x1d_48, 2.0 * np.pi)
    slice_wrapped = np.pad(slice_xy, ((0, 1), (0, 1)), mode="wrap")

    im = ax[1, 1].imshow(
        slice_wrapped.T,
        origin="lower",
        extent=[0.0, 2.0 * np.pi, 0.0, 2.0 * np.pi],
        cmap="inferno",
        interpolation="bicubic",
        aspect="equal",
    )
    # Subtle contour lines of |omega|
    Xg_p, Yg_p = np.meshgrid(x_plot, x_plot, indexing="ij")
    levels_c = np.linspace(0.22 * pk["w_inf_peak"], 0.90 * pk["w_inf_peak"], 5)
    ax[1, 1].contour(Xg_p, Yg_p, slice_wrapped, levels=levels_c, colors="white", linewidths=0.65, alpha=0.65)

    # Overlay t=0 tube centerlines y_1(x), y_2(x) to show inward arch collision onto y = pi!
    d_s, sig_s, amp_s, th_s, bt_s = best_params
    phi_line = -np.cos(x_plot)
    y1_line = np.pi - d_s + amp_s * math.cos(th_s) * phi_line
    y2_line = np.pi + d_s - amp_s * math.cos(th_s) * phi_line
    ax[1, 1].plot(x_plot, y1_line, "c--", lw=1.35, label="t=0 tube centerlines y_1(x), y_2(x)")
    ax[1, 1].plot(x_plot, y2_line, "c--", lw=1.35)
    ax[1, 1].axhline(np.pi, color="white", ls=":", lw=0.9, alpha=0.75, label="collision midplane y = pi")
    ax[1, 1].plot(x_star, y_star, "w*", ms=10, mec="k", mew=0.7, label=f"peak ||omega||_inf = {pk['w_inf_peak']:.1f}")

    cbar = fig.colorbar(im, ax=ax[1, 1], fraction=0.046, pad=0.03)
    cbar.set_label(r"$|\omega(x, y, z^*)|$", fontsize=8.5)
    cbar.ax.tick_params(labelsize=7.5)

    ax[1, 1].set_xlim(0.0, 2.0 * np.pi)
    ax[1, 1].set_ylim(0.0, 2.0 * np.pi)
    ax[1, 1].set_xlabel("axial coordinate x [rad]")
    ax[1, 1].set_ylabel("transverse collision coordinate y [rad]")
    ax[1, 1].set_title(
        f"J1d: Collision Slice |omega(x, y, z*={z_star:.2f})| (t*={t_star:.2f})",
        fontsize=10.5,
    )
    ax[1, 1].legend(fontsize=6.9, loc="lower left", framealpha=0.88)

    fig.tight_layout()
    fig_path = os.path.join(OUT, "J1_3d_vortex_reconnection.png")
    fig.savefig(fig_path, dpi=140)
    plt.close(fig)

    total_elapsed = time.time() - t_start

    report = {
        "experiment": "Stage J1: 3D Spatial Vortex-Tube Reconnection & Helical Twist AI Hunter",
        "parameters": {
            "domain": "[0, 2*pi]^3",
            "initial_kinetic_energy_E0": E0_TARGET,
            "viscosity_nu": NU_DNS,
            "external_forcing": 0.0,
            "surrogate_grid": "24^3 (dt=0.015, tmax=0.9, DE maxiter=5, popsize=4, seed=11)",
            "verification_grid": "48^3 (dt=0.008, tmax=1.0, 2/3 dealiasing, IF-RK4)",
        },
        "ai_optimized_tube_parameters": {
            "d_sep": round(best_params[0], 5),
            "sigma_core": round(best_params[1], 5),
            "arch_amp": round(best_params[2], 5),
            "theta_tilt_rad": round(best_params[3], 5),
            "theta_tilt_deg": round(math.degrees(best_params[3]), 2),
            "beta_twist_opposite_helicity": round(best_params[4], 5),
            "initial_apex_core_separation_2d_min": round(
                2.0 * (best_params[0] - best_params[2] * math.cos(best_params[3])), 5
            ),
        },
        "stage_I_planewave_baselines_at_same_E0": {
            "taylor_green_alltime_peak_vorticity_inf": stage_i_tg_alltime_ceiling,
            "ai_planewave_vortex_shear_peak_vorticity_inf": stage_i_ai_planewave_ceiling,
        },
        "benchmarks_48cubed_dns": summary_json,
        "helical_twist_ablation_32cubed_on_ai_geometry": {
            "opposite_helicity_twist_peak_vorticity_inf": round(
                float(np.max(res_opp32["w_inf"])), 4
            ),
            "untwisted_beta0_same_arch_peak_vorticity_inf": round(
                float(np.max(res_untwist_ablation["w_inf"])), 4
            ),
            "same_helicity_chiral_twist_peak_vorticity_inf": round(
                float(np.max(res_samehel_ablation["w_inf"])), 4
            ),
            "opposite_vs_untwisted_boost_ratio": round(
                float(np.max(res_opp32["w_inf"]) / np.max(res_untwist_ablation["w_inf"])), 4
            ),
            "opposite_vs_same_helicity_boost_ratio": round(
                float(np.max(res_opp32["w_inf"]) / np.max(res_samehel_ablation["w_inf"])), 4
            ),
        },
        "headline_ratios": {
            "ai_tubes_vs_taylor_green_peak_vorticity_ratio_on_t1": round(
                ai_wmax
                / summary_json["Delocalized Taylor-Green Plane Waves"]["peak_vorticity_inf"],
                4,
            ),
            "ai_tubes_vs_stage_I_planewave_ceiling_ratio": round(
                ai_wmax / stage_i_ai_planewave_ceiling, 4
            ),
            "ai_tubes_relative_vorticity_gain": round(ai_gain, 4),
            "ai_tubes_peak_IPR_vs_taylor_green_initial_IPR": round(
                summary_json["AI-Optimized Tilted & Twisted 3D Tubes"]["peak_IPR_omega"]
                / summary_json["Delocalized Taylor-Green Plane Waves"]["initial_IPR_omega"],
                4,
            ),
        },
        "runtime_seconds": {
            "ai_surrogate_search_24cubed": round(t_opt_elapsed, 2),
            "total_script_elapsed": round(total_elapsed, 2),
        },
    }

    report_path = os.path.join(OUT, "j1_reconnection_report.json")
    with open(report_path, "w") as fh:
        json.dump(report, fh, indent=2)

    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
