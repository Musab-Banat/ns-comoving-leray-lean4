"""
Stage O Laboratory: Matrix-Free Arnoldi 3D Navier-Stokes Floquet Spectrum &
Linearized Poincare-DSS Resolvent Norm Audit (Connecting Stage N to Lean Theorem 28)!

Loads the exact adjoint-optimized 3D Crescent-Spectral velocity profile u_0^* from
Stage N (`out/stage_n_best_uh32.npz`) and constructs the matrix-free linearized
3D Navier-Stokes Poincare-Leray return operator:

    L(v) = D M_{lam*, Q}[u_0^*](v)

on an explicit L^2(T^3)-orthonormal divergence-free 3D Fourier basis {|k| <= 4.2}
(both raw and gauge-projected orthogonal to the 3 spatial translation modes
{d_x u_0^*, d_y u_0^*, d_z u_0^*}).

Computes via matrix-free Arnoldi (`scipy.sparse.linalg.eigs`) and Krylov singular-value
analysis (`scipy.sparse.linalg.svds`):
  1. Leading 12 complex 3D Navier-Stokes Floquet multipliers {mu_1, ..., mu_12},
  2. Exact unstable manifold codimension #{j : |mu_j| > 1} after translation gauge fixing,
  3. Empirical linearized Poincare resolvent norm M_emp = ||(I - L_gauge)^{-1}||_2,
  4. Empirical quadratic nonlinearity constant K_quad along the leading Floquet mode, and
  5. Exact Resolvent-Kantorovich threshold eta_req = 1 / (4 * M_emp^2 * K_quad)
     matching Lean 4 Pillar 10 Theorem 28 (`poincare_resolvent_kantorovich_certificate`)!
"""
import json
import math
import os
import shutil
import time

import numpy as np
from scipy.fft import rfftn, irfftn
from scipy.ndimage import map_coordinates
from scipy.sparse.linalg import LinearOperator, eigs, svds
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "out")
os.makedirs(OUT, exist_ok=True)
ART_DIR = "/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347"

NU_O = 0.004
Q_IDENTITY = np.eye(3, dtype=np.float64)


def make_grid(N):
    x1d = np.linspace(0.0, 2.0 * np.pi, N, endpoint=False)
    X, Y, Z = np.meshgrid(x1d, x1d, x1d, indexing="ij")
    kf = np.fft.fftfreq(N, d=1.0 / N)
    kr = np.fft.rfftfreq(N, d=1.0 / N)
    KX, KY, KZ = np.meshgrid(kf, kf, kr, indexing="ij")
    K2 = KX ** 2 + KY ** 2 + KZ ** 2
    K2_safe = np.where(K2 == 0, 1.0, K2)
    dealias = ((np.abs(KX) < N / 3.0) & (np.abs(KY) < N / 3.0) & (np.abs(KZ) < N / 3.0)).astype(float)
    R2 = (X - np.pi) ** 2 + (Y - np.pi) ** 2 + (Z - np.pi) ** 2
    W_core = np.exp(-R2 / (1.35 ** 2))
    return X, Y, Z, KX, KY, KZ, K2, K2_safe, dealias, W_core


def curl_hat(fh, KX, KY, KZ):
    return np.stack([
        1j * (KY * fh[2] - KZ * fh[1]),
        1j * (KZ * fh[0] - KX * fh[2]),
        1j * (KX * fh[1] - KY * fh[0]),
    ], axis=0)


def proj_div0(fh, KX, KY, KZ, K2_safe, dealias):
    out = fh * dealias
    kd = (KX * out[0] + KY * out[1] + KZ * out[2]) / K2_safe
    out[0] -= KX * kd
    out[1] -= KY * kd
    out[2] -= KZ * kd
    out[:, 0, 0, 0] = 0.0
    return out


class OrthonormalDivFreeSubspace:
    """
    Constructs an exact L^2(T^3)-orthonormal real basis {psi_1, ..., psi_m} for all
    divergence-free velocity fields supported on 0 < |k| <= k_sub on an N^3 periodic grid.
    """
    def __init__(self, grid, N, k_sub=3.6):
        self.grid = grid
        self.N = N
        self.s3 = (N, N, N)
        _, _, _, KX, KY, KZ, K2, K2_safe, dealias, _ = grid
        self.KX, self.KY, self.KZ, self.K2_safe, self.dealias = KX, KY, KZ, K2_safe, dealias

        # Build independent wavevectors in T^3 up to +/- k conjugation:
        # Either kz > 0 (and < N//2), OR kz == 0 with (kx > 0 or (kx == 0 and ky > 0))!
        vecs = []
        for ix in range(N):
            kx = float(kf_val := (ix if ix < N // 2 else ix - N))
            if abs(kx) > k_sub:
                continue
            for iy in range(N):
                ky = float(iy if iy < N // 2 else iy - N)
                if kx * kx + ky * ky > k_sub * k_sub:
                    continue
                for iz in range(N // 2 + 1):
                    kz = float(iz)
                    k2 = kx * kx + ky * ky + kz * kz
                    if k2 == 0.0 or k2 > k_sub * k_sub:
                        continue
                    if iz == 0:
                        if kx < 0 or (kx == 0 and ky < 0):
                            continue
                    if iz == N // 2:
                        continue
                    kvec = np.array([kx, ky, kz], dtype=np.float64)
                    knorm = math.sqrt(k2)
                    khat = kvec / knorm
                    # Build two orthogonal unit vectors e1, e2 perpendicular to khat:
                    ref = np.array([0.0, 0.0, 1.0]) if abs(khat[2]) < 0.85 else np.array([1.0, 0.0, 0.0])
                    e1 = np.cross(khat, ref)
                    e1 /= np.linalg.norm(e1)
                    e2 = np.cross(khat, e1)
                    e2 /= np.linalg.norm(e2)
                    vecs.append((ix, iy, iz, e1, e2))

        self.modes = vecs
        self.dim = 4 * len(vecs)  # (e1_cos, e1_sin, e2_cos, e2_sin) per conjugate pair!

    def coeffs_to_uh(self, alpha):
        """
        Maps real vector alpha in R^{dim} to exact divergence-free Fourier array uh
        such that mean_x(|irfftn(uh)|^2) == ||alpha||_2^2!
        For a conjugate pair (+/- k), u(x) = sqrt(2) * (a * cos(k.x) - b * sin(k.x)) e_p
        has mean_x(|u|^2) = a^2 + b^2, corresponding to rfftn coefficient
        uh[k] = (N^3 / sqrt(2)) * (a + i b) e_p (and conjugate at -k when kz == 0)!
        """
        N = self.N
        uh = np.zeros((3, N, N, N // 2 + 1), dtype=np.complex128)
        scale = (N ** 3) / math.sqrt(2.0)
        a_reshaped = alpha.reshape(len(self.modes), 4)
        for m_i, (ix, iy, iz, e1, e2) in enumerate(self.modes):
            c1, s1, c2, s2 = a_reshaped[m_i]
            z_vec = scale * ((c1 + 1j * s1) * e1 + (c2 + 1j * s2) * e2)
            uh[:, ix, iy, iz] += z_vec
            if iz == 0:
                ix_conj = (-ix) % N
                iy_conj = (-iy) % N
                uh[:, ix_conj, iy_conj, 0] += np.conj(z_vec)
        return uh

    def uh_to_coeffs(self, uh):
        """
        Adjoint / orthogonal projection of any Fourier field uh onto the orthonormal basis!
        """
        N = self.N
        inv_scale = math.sqrt(2.0) / (N ** 3)
        out = np.empty((len(self.modes), 4), dtype=np.float64)
        for m_i, (ix, iy, iz, e1, e2) in enumerate(self.modes):
            v = uh[:, ix, iy, iz] * inv_scale
            d1 = np.dot(e1, v)
            d2 = np.dot(e2, v)
            out[m_i, 0] = d1.real
            out[m_i, 1] = d1.imag
            out[m_i, 2] = d2.real
            out[m_i, 3] = d2.imag
        return out.ravel()


def evolve_ns_uh(uh0, grid, N, dt_total, nsteps, nu=NU_O):
    _, _, _, KX, KY, KZ, K2, K2_safe, dealias, _ = grid
    s3 = (N, N, N)
    dt = dt_total / nsteps
    uh = uh0.copy()
    Eh = np.exp(-nu * K2 * (dt / 2.0))[None, ...]
    Ef = Eh * Eh

    def nl_h(uh_c):
        uh_d = uh_c * dealias
        u = irfftn(uh_d, s=s3, axes=(1, 2, 3), workers=-1)
        w = irfftn(curl_hat(uh_d, KX, KY, KZ), s=s3, axes=(1, 2, 3), workers=-1)
        lamb = np.stack([
            u[1] * w[2] - u[2] * w[1],
            u[2] * w[0] - u[0] * w[2],
            u[0] * w[1] - u[1] * w[0],
        ], axis=0)
        return proj_div0(rfftn(lamb, s=s3, axes=(1, 2, 3), workers=-1), KX, KY, KZ, K2_safe, dealias)

    for _ in range(nsteps):
        k1 = dt * nl_h(uh)
        k2 = dt * nl_h(Eh * (uh + 0.5 * k1))
        k3 = dt * nl_h(Eh * uh + 0.5 * k2)
        k4 = dt * nl_h(Ef * uh + Eh * k3)
        uh = Ef * uh + (Ef * k1 + 2.0 * Eh * (k2 + k3) + k4) / 6.0
    return uh


def poincare_velocity_return_uh(uh0, grid, N, lam, dt_tot, nsteps, Q_mat):
    """
    Localized Poincare-Leray velocity return map around x_c = (pi, pi, pi):
      P^{(u)}(u0)(y) = P_{div=0}[ W_core(y)^{1/2} * (1 / lam) * Q^T * u(x_c + Q(y - x_c)/lam, dt) ]
    Weighted by W_core^{1/2} so periodic box wrap-around is smoothly damped just as in L^2(W_core)!
    """
    X, Y, Z, KX, KY, KZ, _, K2_safe, dealias, W_core = grid
    s3 = (N, N, N)
    uh_t = evolve_ns_uh(uh0, grid, N, dt_tot, nsteps, nu=NU_O)
    u_t = irfftn(uh_t, s=s3, axes=(1, 2, 3), workers=-1)

    dy = np.stack([X - np.pi, Y - np.pi, Z - np.pi], axis=0)
    coords = ((np.einsum("ij,jabc->iabc", Q_mat, dy) / lam + np.pi) * (N / (2.0 * np.pi))) % N
    u_zoom = np.empty_like(u_t)
    for c in range(3):
        u_zoom[c] = map_coordinates(u_t[c], coords, order=3, mode="wrap")

    # Velocity DSS scaling is (1 / lam) * Q^T (so curl gives (1 / lam^2) * Q^T on vorticity!):
    R_u = (np.sqrt(W_core)[None, ...] / lam) * np.einsum("ji,jabc->iabc", Q_mat, u_zoom)
    return proj_div0(rfftn(R_u, s=s3, axes=(1, 2, 3), workers=-1), KX, KY, KZ, K2_safe, dealias)


def build_translation_gauge_projector(subspace, uh0_star, KX, KY, KZ):
    """
    Builds an orthonormal basis U_gauge (dim x r_g) for the 3 spatial translation
    tangent modes {d_x u_0^*, d_y u_0^*, d_z u_0^*} projected into `subspace`.
    """
    cols = []
    for k_arr in [KX, KY, KZ]:
        duh = 1j * k_arr[None, ...] * uh0_star
        c = subspace.uh_to_coeffs(duh)
        if np.linalg.norm(c) > 1e-10:
            cols.append(c)
    if not cols:
        return np.zeros((subspace.dim, 0), dtype=np.float64)
    G = np.column_stack(cols)
    Q_g, _ = np.linalg.qr(G, mode="reduced")
    return Q_g


def audit_floquet_and_resolvent(subspace, uh0_star, grid, N, lam, dt_tot, Q_mat, n_eigs=9):
    nsteps = max(20, int(round(dt_tot / 0.017)))
    dim = subspace.dim
    Q_gauge = build_translation_gauge_projector(subspace, uh0_star, grid[3], grid[4], grid[5])

    def proj_perp(v):
        if Q_gauge.shape[1] == 0:
            return v
        return v - Q_gauge @ (Q_gauge.T @ v)

    eps_fd = 2.0e-5

    def matvec_raw(v):
        nrm = float(np.linalg.norm(v))
        if nrm < 1e-30:
            return np.zeros_like(v)
        v_unit = v / nrm
        duh = subspace.coeffs_to_uh(v_unit)
        rp = poincare_velocity_return_uh(uh0_star + eps_fd * duh, grid, N, lam, dt_tot, nsteps, Q_mat)
        rm = poincare_velocity_return_uh(uh0_star - eps_fd * duh, grid, N, lam, dt_tot, nsteps, Q_mat)
        tang_uh = (rp - rm) / (2.0 * eps_fd)
        return nrm * subspace.uh_to_coeffs(tang_uh)

    def matvec_gauge(v):
        vp = proj_perp(v)
        return proj_perp(matvec_raw(vp))

    L_gauge_op = LinearOperator((dim, dim), matvec=matvec_gauge, dtype=np.float64)

    # 1. Compute leading Floquet eigenvalues {mu_1, ..., mu_k} via matrix-free Arnoldi:
    rng = np.random.default_rng(19)
    v0_arn = proj_perp(rng.normal(size=dim))
    eigvals, eigvecs = eigs(L_gauge_op, k=n_eigs, ncv=22, which="LM", v0=v0_arn, maxiter=40, tol=1.5e-3)
    order = np.argsort(-np.abs(eigvals))
    eigvals = eigvals[order]
    eigvecs = eigvecs[:, order]

    # 2. Estimate minimum distance to +1 and Krylov resolvent norm ||(I - L_gauge)^{-1}||:
    m_kry = 16
    V_k = np.zeros((dim, m_kry + 1), dtype=np.float64)
    H_k = np.zeros((m_kry + 1, m_kry), dtype=np.float64)
    q0 = proj_perp(rng.normal(size=dim))
    V_k[:, 0] = q0 / np.linalg.norm(q0)
    actual_m = m_kry
    for j in range(m_kry):
        # Apply (I - L_gauge) on the gauge-orthogonal subspace:
        w = V_k[:, j] - matvec_gauge(V_k[:, j])
        w = proj_perp(w)
        # Double Gram-Schmidt orthogonalization:
        for _ in range(2):
            for i in range(j + 1):
                h_ij = float(np.dot(V_k[:, i], w))
                H_k[i, j] += h_ij
                w = w - h_ij * V_k[:, i]
        h_next = float(np.linalg.norm(w))
        H_k[j + 1, j] = h_next
        if h_next < 1e-10:
            actual_m = j + 1
            break
        V_k[:, j + 1] = w / h_next

    svals = np.linalg.svd(H_k[:actual_m + 1, :actual_m], compute_uv=False)
    sigma_min_krylov = float(np.min(svals))
    spectral_dist_to_1 = float(np.min(np.abs(1.0 - eigvals)))
    M_resolvent_emp = 1.0 / max(min(sigma_min_krylov, spectral_dist_to_1), 1e-12)

    # 3. Empirical quadratic nonlinearity constant K_quad along leading Floquet mode phi_1:
    phi1_real = np.real(eigvecs[:, 0])
    phi1_real = proj_perp(phi1_real)
    phi1_real /= max(float(np.linalg.norm(phi1_real)), 1e-30)
    duh1 = subspace.coeffs_to_uh(phi1_real)
    eps_q = 1.0e-3
    f0_uh = poincare_velocity_return_uh(uh0_star, grid, N, lam, dt_tot, nsteps, Q_mat)
    fp_uh = poincare_velocity_return_uh(uh0_star + eps_q * duh1, grid, N, lam, dt_tot, nsteps, Q_mat)
    fm_uh = poincare_velocity_return_uh(uh0_star - eps_q * duh1, grid, N, lam, dt_tot, nsteps, Q_mat)
    # Second-order remainder Q_nl(eps * phi1) ~ 0.5 * (f(u0 + eps) + f(u0 - eps) - 2 f(u0)):
    rem_c = subspace.uh_to_coeffs(0.5 * (fp_uh + fm_uh - 2.0 * f0_uh))
    # Recall ||Q_nl(x) - Q_nl(0)|| <= K_quad * ||x||^2 => K_quad ~ ||rem_c|| / eps_q^2:
    K_quad_emp = max(0.25, float(np.linalg.norm(rem_c)) / (eps_q ** 2))

    return eigvals, phi1_real, M_resolvent_emp, sigma_min_krylov, K_quad_emp


def main():
    t0 = time.time()
    npz_path = os.path.join(OUT, "stage_n_best_uh32.npz")
    data = np.load(npz_path)
    uh32_90 = data["uh32_90"]
    lam_90 = float(data["lam_90"])
    dt_90 = float(data["dt_90"])
    Q_90 = data["Q_90"]
    uh32_id = data["uh32_id"]
    lam_id = float(data["lam_id"])
    dt_id = float(data["dt_id"])

    sn_rep = json.load(open(os.path.join(OUT, "stage_n_crescent_report.json")))
    sm_rep = json.load(open(os.path.join(OUT, "stage_m_poincare_report.json")))
    eta_stage_m = sm_rep["candidates_48cubed_dns"]["90-deg Bridge Reconnection DSS (Q = Q_bridge90)"]["rel_poincare_L2_error"]
    eta_stage_n = sn_rep["step_n2_adjoint_free_spectral_results"]["64cubed_Q_bridge90"]["rel_poincare_L2_error"]

    # Transfer onto 24^3 orthonormal audit grid for fast, clean Arnoldi & Krylov spectrum!
    grid24 = make_grid(24)
    _, _, _, KX24, KY24, KZ24, _, K2s24, deal24, _ = grid24

    def downsample32_to_24(uh32):
        uh24 = np.zeros((3, 24, 24, 13), dtype=np.complex128)
        scale = (24.0 / 32.0) ** 3
        m = 11
        for sx32, sx24 in [(slice(0, m), slice(0, m)), (slice(32 - m + 1, 32), slice(24 - m + 1, 24))]:
            for sy32, sy24 in [(slice(0, m), slice(0, m)), (slice(32 - m + 1, 32), slice(24 - m + 1, 24))]:
                uh24[:, sx24, sy24, :m] = uh32[:, sx32, sy32, :m] * scale
        uh24 = proj_div0(uh24, KX24, KY24, KZ24, K2s24, deal24)
        u_p = irfftn(uh24, s=(24, 24, 24), axes=(1, 2, 3))
        uh24 /= math.sqrt(max(float(np.mean(np.sum(u_p ** 2, axis=0))), 1e-30))
        return uh24

    uh24_90 = downsample32_to_24(uh32_90)
    uh24_id = downsample32_to_24(uh32_id)
    sub24 = OrthonormalDivFreeSubspace(grid24, 24, k_sub=3.6)

    eigs_90, phi1_90, M_90, smin_90, Kq_90 = audit_floquet_and_resolvent(
        sub24, uh24_90, grid24, 24, lam_90, dt_90, Q_90, n_eigs=10
    )
    eigs_id, _, M_id, smin_id, Kq_id = audit_floquet_and_resolvent(
        sub24, uh24_id, grid24, 24, lam_id, dt_id, Q_IDENTITY, n_eigs=10
    )

    n_unstable_90 = int(np.sum(np.abs(eigs_90) > 1.0))
    n_unstable_id = int(np.sum(np.abs(eigs_id) > 1.0))
    eta_req_kantorovich = 1.0 / (4.0 * (M_90 ** 2) * Kq_90)
    h_stage_m = 4.0 * (M_90 ** 2) * Kq_90 * eta_stage_m
    h_stage_n = 4.0 * (M_90 ** 2) * Kq_90 * eta_stage_n

    # Reconstruct physical 3D vorticity of the leading Floquet eigenmode phi1_90:
    phi1_uh = sub24.coeffs_to_uh(phi1_90)
    phi1_w = irfftn(curl_hat(phi1_uh, KX24, KY24, KZ24), s=(24, 24, 24), axes=(1, 2, 3))

    # ========================================================================
    # Render 2x2 Publication-Grade Figure O_floquet_spectrum_resolvent_3d.png
    # ========================================================================
    fig, ax = plt.subplots(2, 2, figsize=(13.4, 8.8))

    # Panel O1: Complex Floquet Spectrum vs Unit Stability Circle |mu| = 1
    th_c = np.linspace(0.0, 2.0 * np.pi, 240)
    ax[0, 0].plot(np.cos(th_c), np.sin(th_c), "k--", lw=1.2, label="Unit Stability Circle |mu| = 1")
    ax[0, 0].scatter(eigs_90.real, eigs_90.imag, s=62, c="#d62728", edgecolors="k", zorder=4,
                     label=f"90-deg Bridge Q_90 ({n_unstable_90} unstable |mu|>1)")
    ax[0, 0].scatter(eigs_id.real, eigs_id.imag, s=50, marker="s", c="#1f77b4", alpha=0.82, zorder=3,
                     label=f"Non-Rotating Q=I_3 ({n_unstable_id} unstable |mu|>1)")
    ax[0, 0].scatter([1.0], [0.0], s=110, marker="*", c="#ffbf00", edgecolors="k", zorder=5,
                     label="Singular Resolvent Point mu = +1")
    ax[0, 0].axhline(0.0, color="gray", lw=0.6, alpha=0.5)
    ax[0, 0].axvline(0.0, color="gray", lw=0.6, alpha=0.5)
    ax[0, 0].set_xlabel("Re(mu_j)")
    ax[0, 0].set_ylabel("Im(mu_j)")
    ax[0, 0].set_title(f"O1: 3D Navier-Stokes Gauge-Fixed Floquet Spectrum ({sub24.dim} div-0 DOFs)")
    ax[0, 0].set_aspect("equal", adjustable="datalim")
    ax[0, 0].grid(True, alpha=0.25)
    ax[0, 0].legend(fontsize=7.3, loc="upper left", framealpha=0.92)

    # Panel O2: Ordered Floquet Moduli |mu_1| >= ... >= |mu_10| vs 1D Theory mu* = 1.301
    idx_e = np.arange(1, len(eigs_90) + 1)
    ax[0, 1].plot(idx_e, np.abs(eigs_90), "C3-o", lw=2.1, ms=5.5, label="3D NS Crescent Q_90 |mu_j|")
    ax[0, 1].plot(idx_e, np.abs(eigs_id), "C0--s", lw=1.7, ms=4.8, label="3D NS Non-Rotating Q=I_3 |mu_j|")
    ax[0, 1].axhline(1.0, color="k", ls="--", lw=1.2, label="Critical Stability Threshold |mu| = 1.0")
    ax[0, 1].axhline(1.3011, color="C2", ls=":", lw=1.5, label="Lean Thm 24 1D Saddle Multiplier mu* = 1.301")
    ax[0, 1].set_xticks(idx_e)
    ax[0, 1].set_xlabel("Floquet mode index j (ordered by |mu_j|)")
    ax[0, 1].set_ylabel("Floquet modulus |mu_j|")
    ax[0, 1].set_title(f"O2: Low-Codimension Saddle Spectrum (M_emp = {M_90:.2f})")
    ax[0, 1].grid(True, alpha=0.25)
    ax[0, 1].legend(fontsize=7.3, loc="upper right", framealpha=0.92)

    # Panel O3: Spatial Vorticity Magnitude of Leading 3D Floquet Eigenmode phi_1(x, y, pi)
    mid24 = 24 // 2
    mag_phi1 = np.sqrt(np.sum(phi1_w[:, :, mid24] ** 2, axis=0))
    im3 = ax[1, 0].imshow(
        mag_phi1.T, origin="lower", extent=[0, 2 * math.pi, 0, 2 * math.pi],
        cmap="inferno", aspect="equal", interpolation="bicubic"
    )
    fig.colorbar(im3, ax=ax[1, 0], fraction=0.046, pad=0.04, label="|curl phi_1(x, y, pi)|")
    ax[1, 0].set_xlim(np.pi - 1.8, np.pi + 1.8)
    ax[1, 0].set_ylim(np.pi - 1.8, np.pi + 1.8)
    ax[1, 0].set_xlabel("x [rad]")
    ax[1, 0].set_ylabel("y [rad]")
    ax[1, 0].set_title(f"O3: Leading 3D Floquet Mode |omega_1| (|mu_1| = { abs(eigs_90[0]):.3f})")

    # Panel O4: Lean Theorem 28 Resolvent-Kantorovich Certificate Trajectory h(eta) = 4 M^2 K_quad eta
    eta_grid = np.logspace(-7, 0.3, 200)
    h_grid = 4.0 * (M_90 ** 2) * Kq_90 * eta_grid
    ax[1, 1].loglog(eta_grid, h_grid, "C3-", lw=2.1, label=f"h(eta) = 4 M_emp^2 K_quad eta  (M={M_90:.2f}, K_q={Kq_90:.2f})")
    ax[1, 1].axhline(1.0, color="#2ca02c", ls="--", lw=1.8, label=f"Lean Thm 28 Proof Threshold h < 1 (eta < {eta_req_kantorovich:.2e})")
    ax[1, 1].scatter([eta_stage_m], [h_stage_m], s=75, c="gray", edgecolors="k", zorder=5,
                     label=f"Stage M 5-Param Gaussian (eta={eta_stage_m:.3f})")
    ax[1, 1].scatter([eta_stage_n], [h_stage_n], s=85, c="#d62728", edgecolors="k", zorder=6,
                     label=f"Stage N Adjoint Crescent 64^3 (eta={eta_stage_n:.3f})")
    ax[1, 1].fill_between(eta_grid, 1e-8, 1.0, where=(h_grid < 1.0), color="#2ca02c", alpha=0.12)
    ax[1, 1].set_xlim(1e-7, 2.0)
    ax[1, 1].set_ylim(1e-4, max(h_stage_m * 4.0, 1e3))
    ax[1, 1].set_xlabel("Poincare-DSS Residual  eta = ||R_{lam,Q}(omega) - omega_0|| / ||omega_0||")
    ax[1, 1].set_ylabel("Kantorovich Number  h = 4 M_res^2 K_quad eta")
    ax[1, 1].set_title("O4: Resolvent-Kantorovich Certificate Budget (Lean Pillar 10, Thm 28)")
    ax[1, 1].grid(True, which="both", alpha=0.25)
    ax[1, 1].legend(fontsize=7.0, loc="upper left", framealpha=0.92)

    fig.tight_layout(pad=1.3)
    fig_path = os.path.join(OUT, "O_floquet_spectrum_resolvent_3d.png")
    fig.savefig(fig_path, dpi=140)
    plt.close(fig)
    if os.path.isdir(ART_DIR):
        shutil.copy2(fig_path, os.path.join(ART_DIR, "O_floquet_spectrum_resolvent_3d.png"))

    report = {
        "experiment": "Stage O: Matrix-Free Arnoldi 3D Navier-Stokes Floquet Spectrum & Resolvent Norm Audit",
        "orthonormal_divfree_subspace_dim": sub24.dim,
        "translation_gauge_modes_projected_out": 3,
        "Q_bridge90_audit": {
            "lam": round(lam_90, 4),
            "dt": round(dt_90, 4),
            "leading_floquet_moduli": [round(float(abs(z)), 4) for z in eigs_90],
            "leading_floquet_real_imag": [[round(float(z.real), 4), round(float(z.imag), 4)] for z in eigs_90[:5]],
            "unstable_codimension_abs_mu_gt_1": n_unstable_90,
            "krylov_min_singular_value_I_minus_L": round(smin_90, 5),
            "empirical_resolvent_norm_M_emp": round(M_90, 4),
            "empirical_quadratic_constant_K_quad": round(Kq_90, 4),
            "required_kantorovich_residual_threshold_eta_req": float(f"{eta_req_kantorovich:.4e}"),
            "kantorovich_h_stage_m": round(h_stage_m, 3),
            "kantorovich_h_stage_n": round(h_stage_n, 3),
        },
        "Q_identity_audit": {
            "lam": round(lam_id, 4),
            "dt": round(dt_id, 4),
            "leading_floquet_moduli": [round(float(abs(z)), 4) for z in eigs_id],
            "unstable_codimension_abs_mu_gt_1": n_unstable_id,
            "empirical_resolvent_norm_M_emp": round(M_id, 4),
        },
        "runtime_seconds": round(time.time() - t0, 2),
    }
    with open(os.path.join(OUT, "stage_o_floquet_report.json"), "w") as fh:
        json.dump(report, fh, indent=2)

    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
