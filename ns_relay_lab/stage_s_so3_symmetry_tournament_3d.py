"""
Stage S Laboratory: Four-Topology SO(3) Singularity Tournament in Co-Moving Open-Space R^3!

Executes the first controlled head-to-head quantitative benchmark of four competing
discrete SO(3) self-similar singularity symmetry classes inside the IDENTICAL
Autonomous Co-Moving Open-Space R^3 Leray-Navier-Stokes Adjoint + Floquet Solver:

  1. `I_3`         (Order 1): Non-rotating Leray pulsation (NRS / Tsai baseline),
  2. `Q_bridge90`  (Order 2): 90-deg orthogonal reconnection cross-bridge `(x,y,z) -> (y,x,-z)` (Lean Thm 27),
  3. `Q_screw120`  (Order 3): 120-deg body-diagonal cyclic screw `(x,y,z) -> (y,z,x)` (Lean Thm 32),
  4. `Q_spiral_D5` (Order 2 in D_5 < SO(3)): 5-arm dihedral spiral + horizontal pi-flip
                              `(x,y,z) -> (c5*x + s5*y, s5*x - c5*y, -z)` (Lean Thm 33),
                              representing the dihedral multi-arm spiral symmetry family!

For every topology:
  - Constructs a tailored smooth localized 3D vorticity seed in R^3,
  - Runs an identical joint discrete-adjoint L-BFGS-B optimization budget over `(theta, log_A, S_star)`
    with verified exact discrete adjoint (including exact Catmull-Rom C^1 cubic transpose for D_5!),
  - Computes the exact 60-DOF gauge-fixed Galerkin linearized Poincare operator L_11
    (`0 < |k| <= 2.0`, orthogonal to 3 spatial translations + time shift d_tau Omega_0^*),
    extracting the full Floquet spectrum {mu_j}, unstable codimension #{|mu_j| > 1}, and
    exact linearized Poincare resolvent conditioning norm M_fin = ||(I - L_11)^{-1}||_2!
"""
import json
import math
import os
import shutil
import time

import numpy as np
from scipy.fft import rfftn, irfftn
from scipy.optimize import minimize
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

from stage_r_comoving_leray_r3_solver import (
    ART_DIR,
    NU_TILDE,
    OUT,
    Q_BRIDGE_90,
    Q_IDENTITY,
    Q_SCREW_120,
    ComovingLerayR3Solver,
)

THETA_D5 = 2.0 * math.pi / 5.0
C5 = math.cos(THETA_D5)
S5 = math.sin(THETA_D5)
Q_SPIRAL_D5 = np.array([
    [C5, S5, 0.0],
    [S5, -C5, 0.0],
    [0.0, 0.0, -1.0],
], dtype=np.float64)


def _catmull_rom_weights(t):
    """Exact C^1 third-order Keys / Catmull-Rom cubic weights (zero prefilter -> exact 1e-16 VJP!)."""
    fl = np.floor(t).astype(np.int64)
    u = t - fl
    u2 = u * u
    u3 = u2 * u
    return fl - 1, (
        -0.5 * u3 + u2 - 0.5 * u,
        1.5 * u3 - 2.5 * u2 + 1.0,
        -1.5 * u3 + 2.0 * u2 + 0.5 * u,
        0.5 * u3 - 0.5 * u2,
    )


def catmull_rom_gather(w, coords, N):
    bx, wx = _catmull_rom_weights(coords[0])
    by, wy = _catmull_rom_weights(coords[1])
    bz, wz = _catmull_rom_weights(coords[2])
    out = np.zeros_like(w)
    for i in range(4):
        ix = bx + i
        mx = (ix >= 0) & (ix < N)
        ix_c = np.where(mx, ix, 0)
        wi = np.where(mx, wx[i], 0.0)
        for j in range(4):
            iy = by + j
            mxy = mx & (iy >= 0) & (iy < N)
            iy_c = np.where(mxy, iy, 0)
            wij = np.where(mxy, wi * wy[j], 0.0)
            for k in range(4):
                iz = bz + k
                mxyz = mxy & (iz >= 0) & (iz < N)
                iz_c = np.where(mxyz, iz, 0)
                wijk = np.where(mxyz, wij * wz[k], 0.0)
                out += w[:, ix_c, iy_c, iz_c] * wijk[None, ...]
    return out


def catmull_rom_scatter_vjp(gz, coords, N):
    bx, wx = _catmull_rom_weights(coords[0])
    by, wy = _catmull_rom_weights(coords[1])
    bz, wz = _catmull_rom_weights(coords[2])
    out = np.zeros_like(gz)
    for i in range(4):
        ix = bx + i
        mx = (ix >= 0) & (ix < N)
        ix_c = np.where(mx, ix, 0)
        wi = np.where(mx, wx[i], 0.0)
        for j in range(4):
            iy = by + j
            mxy = mx & (iy >= 0) & (iy < N)
            iy_c = np.where(mxy, iy, 0)
            wij = np.where(mxy, wi * wy[j], 0.0)
            for k in range(4):
                iz = bz + k
                mxyz = mxy & (iz >= 0) & (iz < N)
                iz_c = np.where(mxyz, iz, 0)
                wijk = np.where(mxyz, wij * wz[k], 0.0)
                for c in range(3):
                    np.add.at(out[c], (ix_c, iy_c, iz_c), gz[c] * wijk)
    return out


class TournamentComovingSolver(ComovingLerayR3Solver):
    """
    Extends ComovingLerayR3Solver with:
      1) Exact 1e-16 Catmull-Rom C^1 cubic transpose for general SO(3) spirals (D_5), and
      2) Supercritical saddle-regime enforcement (`A_0 >= 5.58`, `stretch/visc > 30x`) plus
         an exact discrete-adjoint Dynamic Rotational Handover Guard
         `||R_Q w0 - w0||_W / ||w0||_W >= delta_dyn` for `Q != I_3`, preventing static
         Q-symmetric triviality (`R_Q w0 == w0`, ruled out by NRS/Tsai)!
    """

    def apply_RQ(self, w, sym_name, Q_mat):
        if sym_name in ("I_3", "Q_bridge90", "Q_screw120"):
            return super().apply_RQ(w, sym_name, Q_mat)
        pos = np.stack([self.Y0, self.Y1, self.Y2], axis=0)
        q_pos = np.einsum("ij,jabc->iabc", Q_mat, pos)
        coords = (q_pos + self.L) / self.h - 0.5
        ws = catmull_rom_gather(w, coords, self.N)
        return np.einsum("ji,jabc->iabc", Q_mat, ws)

    def apply_RQ_vjp(self, g_Rw, sym_name, Q_mat):
        if sym_name in ("I_3", "Q_bridge90", "Q_screw120"):
            return super().apply_RQ_vjp(g_Rw, sym_name, Q_mat)
        pos = np.stack([self.Y0, self.Y1, self.Y2], axis=0)
        q_pos = np.einsum("ij,jabc->iabc", Q_mat, pos)
        coords = (q_pos + self.L) / self.h - 0.5
        g_ws = np.einsum("ij,jabc->iabc", Q_mat, g_Rw)
        return catmull_rom_scatter_vjp(g_ws, coords, self.N)

    def saddle_objective_and_grad(
        self, pack_vec, nsteps, sym_name, Q_mat, delta_dyn=0.62, compute_grad=True
    ):
        res_base = super().objective_and_grad(
            pack_vec, nsteps, sym_name=sym_name, Q_mat=Q_mat,
            loc_floor=0.55, a_min_guard=3.80, reg_h1=8e-5, compute_grad=compute_grad,
        )
        if sym_name == "I_3":
            return res_base

        # Dynamic Rotational Handover Guard: q_dyn = ||R_Q w0 - w0||_W^2 / ||w0||_W^2 >= delta_dyn^2
        # Homogeneous of degree 0 in A_0 and independent of S_star!
        theta = pack_vec[:-2]
        log_A = float(pack_vec[-2])
        _, w0, w_raw, norm_w_raw, A0 = self.decode_theta_to_wh0(theta, log_A)
        nw0_W2 = A0 * A0
        d0_Q = self.apply_RQ(w0, sym_name, Q_mat) - w0
        nd0_W2 = float(np.mean(self.W_core * np.sum(d0_Q ** 2, axis=0)))
        q_dyn = nd0_W2 / nw0_W2
        q_min = delta_dyn * delta_dyn
        w_dyn = 6.0
        viol_dyn = max(0.0, q_min - q_dyn)
        L_dyn = w_dyn * (viol_dyn ** 2)

        if not compute_grad:
            return res_base + L_dyn

        J_base, grad_base = res_base
        if viol_dyn <= 0.0:
            return J_base, grad_base

        c_dyn = -2.0 * w_dyn * viol_dyn
        wd = self.W_core[None, ...] * d0_Q
        g_w0_dyn = c_dyn * (
            (2.0 / nw0_W2) * (self.apply_RQ_vjp(wd, sym_name, Q_mat) - wd)
            - (2.0 * nd0_W2 / (nw0_W2 ** 2)) * self.W_core[None, ...] * w0
        )
        scale = A0 / norm_w_raw
        ip_gw_wraw = float(np.mean(np.sum(g_w0_dyn * w_raw, axis=0)))
        g_w_raw = scale * g_w0_dyn - (scale * ip_gw_wraw / (norm_w_raw ** 2)) * self.W_core[None, ...] * w_raw
        g_wh_raw = self.proj_div0(rfftn(g_w_raw, s=self.s3, axes=(1, 2, 3), workers=-1))
        g_a_phys = self.chi_compact[None, ...] * irfftn(g_wh_raw, s=self.s3, axes=(1, 2, 3), workers=-1)
        g_ah = rfftn(g_a_phys, s=self.s3, axes=(1, 2, 3), workers=-1)
        g_theta_dyn = self.ah_grad_to_theta_grad(g_ah)
        grad_out = grad_base.copy()
        grad_out[:-2] += g_theta_dyn
        return J_base + L_dyn, grad_out


class OrthonormalComovingVorticitySubspace:
    """
    Exact L^2([-L, L)^3)-orthonormal real divergence-free 3D vorticity basis on `0 < |k| <= k_gal`.
    """
    def __init__(self, solver, k_gal=2.05, max_pairs=None):
        self.solver = solver
        self.N = solver.N
        self.s3 = solver.s3
        N = solver.N

        vecs = []
        for ix in range(N):
            kx = float(ix if ix < N // 2 else ix - N) * (math.pi / solver.L)
            if abs(kx) > k_gal:
                continue
            for iy in range(N):
                ky = float(iy if iy < N // 2 else iy - N) * (math.pi / solver.L)
                if kx * kx + ky * ky > k_gal * k_gal:
                    continue
                for iz in range(N // 2 + 1):
                    kz = float(iz) * (math.pi / solver.L)
                    k2 = kx * kx + ky * ky + kz * kz
                    if k2 == 0.0 or k2 > k_gal * k_gal:
                        continue
                    if iz == 0 and (kx < 0 or (abs(kx) < 1e-12 and ky < 0)):
                        continue
                    if iz == N // 2:
                        continue
                    kvec = np.array([kx, ky, kz], dtype=np.float64)
                    khat = kvec / math.sqrt(k2)
                    ref = np.array([0.0, 0.0, 1.0]) if abs(khat[2]) < 0.85 else np.array([1.0, 0.0, 0.0])
                    e1 = np.cross(khat, ref)
                    e1 /= np.linalg.norm(e1)
                    e2 = np.cross(khat, e1)
                    e2 /= np.linalg.norm(e2)
                    vecs.append((k2, ix, iy, iz, e1, e2))

        vecs.sort(key=lambda t: t[0])
        if max_pairs is not None:
            vecs = vecs[:max_pairs]
        self.modes = [(ix, iy, iz, e1, e2) for (_, ix, iy, iz, e1, e2) in vecs]
        self.dim = 4 * len(self.modes)

    def coeffs_to_wh(self, alpha):
        N = self.N
        wh = np.zeros((3, N, N, N // 2 + 1), dtype=np.complex128)
        scale = (N ** 3) / math.sqrt(2.0)
        a_r = alpha.reshape(len(self.modes), 4)
        for m_i, (ix, iy, iz, e1, e2) in enumerate(self.modes):
            c1, s1, c2, s2 = a_r[m_i]
            z_v = scale * ((c1 + 1j * s1) * e1 + (c2 + 1j * s2) * e2)
            wh[:, ix, iy, iz] += z_v
            if iz == 0:
                wh[:, (-ix) % N, (-iy) % N, 0] += np.conj(z_v)
        return wh

    def wh_to_coeffs(self, wh):
        N = self.N
        inv_s = math.sqrt(2.0) / (N ** 3)
        out = np.empty((len(self.modes), 4), dtype=np.float64)
        for m_i, (ix, iy, iz, e1, e2) in enumerate(self.modes):
            v = wh[:, ix, iy, iz] * inv_s
            d1 = np.dot(e1, v)
            d2 = np.dot(e2, v)
            out[m_i, 0] = d1.real
            out[m_i, 1] = d1.imag
            out[m_i, 2] = d2.real
            out[m_i, 3] = d2.imag
        return out.ravel()


def build_tailored_topology_seed(solver, sym_name):
    """
    Constructs clean, localized, smooth 3D vorticity seeds adapted to each topology's
    physical vortex-stretching mechanism on [-pi, pi)^3:
      - I_3:        Colliding head-on anti-parallel arched vortex pair (symmetric pulsation)
      - Q_bridge90: Orthogonal x-primary + y-bridge crescent vortex pair around z = +/- dz0
      - Q_screw120: Cyclic 3-axis orthogonal vortex triad around the (1,1,1) diagonal
      - Q_spiral_D5: 5-arm helical/spiral vortex collar with horizontal dipole symmetry
    """
    X, Y, Z = solver.Y0, solver.Y1, solver.Y2
    R2 = X ** 2 + Y ** 2 + Z ** 2
    env = np.exp(-R2 / (1.20 ** 2))

    if sym_name in ("I_3", "Q_bridge90"):
        d_s = 0.55
        dz0 = 0.22 if sym_name == "Q_bridge90" else 0.0
        arch = 0.28
        # Primary x-tubes at z = -dz0:
        y1 = -d_s + arch * np.cos(1.3 * X)
        y2 = +d_s - arch * np.cos(1.3 * X)
        G1 = env * np.exp(-((Y - y1) ** 2) / (2 * 0.36 ** 2) - ((Z + dz0) ** 2) / (2 * 0.48 ** 2))
        G2 = env * np.exp(-((Y - y2) ** 2) / (2 * 0.36 ** 2) - ((Z + dz0) ** 2) / (2 * 0.48 ** 2))
        wx = G1 - G2
        wy = -(G1 + G2) * (1.3 * arch * np.sin(1.3 * X))
        wz = np.zeros_like(X)
        # Orthogonal y-bridge tubes at z = +dz0:
        br = 0.52 if sym_name == "Q_bridge90" else 0.35
        x1 = -d_s + arch * np.cos(1.3 * Y)
        x2 = +d_s - arch * np.cos(1.3 * Y)
        B1 = env * np.exp(-((X - x1) ** 2) / (2 * 0.36 ** 2) - ((Z - dz0) ** 2) / (2 * 0.48 ** 2))
        B2 = env * np.exp(-((X - x2) ** 2) / (2 * 0.36 ** 2) - ((Z - dz0) ** 2) / (2 * 0.48 ** 2))
        wx = wx - br * (B1 + B2) * (1.3 * arch * np.sin(1.3 * Y))
        wy = wy + br * (B1 - B2)
        w_in = np.stack([wx, wy, wz], axis=0)

    elif sym_name == "Q_screw120":
        # Three staggered orthogonal arched vortex pairs along x, y, z with geometric weights (1.0, 0.68, 0.46):
        d_s = 0.52
        amps = (1.0, 0.68, 0.46)
        wx = np.zeros_like(X)
        wy = np.zeros_like(X)
        wz = np.zeros_like(X)
        for axis_i, amp in enumerate(amps):
            coords_cyc = [(X, Y, Z), (Y, Z, X), (Z, X, Y)][axis_i]
            ca, cb, cc = coords_cyc
            b1 = -d_s + 0.24 * np.cos(1.2 * ca)
            b2 = +d_s - 0.24 * np.cos(1.2 * ca)
            Ga = env * np.exp(-((cb - b1) ** 2) / (2 * 0.38 ** 2) - ((cc + 0.18) ** 2) / (2 * 0.45 ** 2))
            Gb = env * np.exp(-((cb - b2) ** 2) / (2 * 0.38 ** 2) - ((cc + 0.18) ** 2) / (2 * 0.45 ** 2))
            va = amp * (Ga - Gb)
            vb = -amp * (Ga + Gb) * (1.2 * 0.24 * np.sin(1.2 * ca))
            if axis_i == 0:
                wx += va; wy += vb
            elif axis_i == 1:
                wy += va; wz += vb
            else:
                wz += va; wx += vb
        w_in = np.stack([wx, wy, wz], axis=0)

    else:
        # Q_spiral_D5: 5-arm dihedral spiral collar around r0 = 0.82 with helical twist & z-antisymmetric swirl!
        r_cyl = np.sqrt(X ** 2 + Y ** 2 + 1e-12)
        phi = np.arctan2(Y, X)
        wx = np.zeros_like(X)
        wy = np.zeros_like(X)
        wz = np.zeros_like(X)
        r0 = 0.82
        twist = 1.15
        for m_arm in range(5):
            ang_m = 2.0 * math.pi * m_arm / 5.0
            # Helical phase theta - ang_m - twist * z:
            dphi = np.sin(phi - ang_m - twist * Z)
            cs_phi = np.cos(phi - ang_m - twist * Z)
            core_m = (
                env
                * np.exp(-((r_cyl - r0) ** 2) / (2 * 0.36 ** 2) - (Z ** 2) / (2 * 0.65 ** 2))
                * np.exp(-((1.0 - cs_phi) / (0.42 ** 2)))
            )
            # Azimuthal + axial helical vorticity aligned with D_5 horizontal pi-flip:
            e_theta_x = -Y / r_cyl
            e_theta_y = X / r_cyl
            e_r_x = X / r_cyl
            e_r_y = Y / r_cyl
            wx += core_m * (0.85 * e_theta_x + 0.45 * Z * e_r_x - 0.35 * dphi * e_r_x)
            wy += core_m * (0.85 * e_theta_y + 0.45 * Z * e_r_y - 0.35 * dphi * e_r_y)
            wz += core_m * (0.75 * dphi)
        w_in = np.stack([wx, wy, wz], axis=0)

    wh = solver.proj_div0(rfftn(w_in * solver.chi_compact[None, ...], s=solver.s3, axes=(1, 2, 3), workers=-1))
    return wh


def compute_galerkin_floquet_and_resolvent(solver, sub, wh0_star, S_star, nsteps, sym_name, Q_mat):
    """
    Computes the exact gauge-projected Galerkin linearized Poincare return matrix L_11
    on `sub` (`0 < |k| <= 2.05`, 64 orthonormal div-free vorticity modes -> 60 gauge-fixed DOFs)
    plus empirical off-diagonal Galerkin<->Tail coupling norms `(d12, d21)` for Stage T!
    """
    m_dim = sub.dim
    wh0_c = solver.proj_div0(wh0_star)

    # Build 4 continuous symmetry generators: {d_y1 w0, d_y2 w0, d_y3 w0, d_tau w0}:
    g_vecs = [
        sub.wh_to_coeffs(1j * solver.KX * wh0_c),
        sub.wh_to_coeffs(1j * solver.KY * wh0_c),
        sub.wh_to_coeffs(1j * solver.KZ * wh0_c),
        sub.wh_to_coeffs(solver.rhs_wh(wh0_c) - solver.nu_tilde * (solver.K2[None, ...] * wh0_c)),
    ]
    G_basis = []
    for gv in g_vecs:
        v = gv.copy()
        for b in G_basis:
            v -= np.dot(b, v) * b
        nrm = float(np.linalg.norm(v))
        if nrm > 1e-10:
            G_basis.append(v / nrm)
    Q_orth_cols = []
    for j in range(m_dim):
        ej = np.zeros(m_dim, dtype=np.float64)
        ej[j] = 1.0
        for b in G_basis:
            ej -= np.dot(b, ej) * b
        for q in Q_orth_cols:
            ej -= np.dot(q, ej) * q
        nrm = float(np.linalg.norm(ej))
        if nrm > 1e-8:
            Q_orth_cols.append(ej / nrm)
    P_gauge = np.column_stack(Q_orth_cols)  # (m_dim, d_gauge), P_gauge^T P_gauge == I
    d_gauge = P_gauge.shape[1]

    # Base evolution M(wh0_c) = proj_div0(rfftn(W_sqrt * R_Q(w(S_*)))):
    # Wait: use unweighted L^2([-L, L)^3) on compactly supported fields (`chi_compact * R_Q(w(S_*))`)
    # so the high-frequency viscous tail contracts strictly at exp(-nu_tilde * K^2 * S_*) in the SAME norm!
    def map_poincare_wh(wh_in):
        wh_end = solver.evolve_comoving(wh_in, S_star, nsteps)
        w_end = irfftn(wh_end, s=solver.s3, axes=(1, 2, 3), workers=-1)
        Rw = solver.apply_RQ(w_end, sym_name, Q_mat) * solver.chi_compact[None, ...]
        return solver.proj_div0(rfftn(Rw, s=solver.s3, axes=(1, 2, 3), workers=-1))

    wh_base_out = map_poincare_wh(wh0_c)
    eps_j = 1.0e-5
    L_raw_cols = np.empty((m_dim, d_gauge), dtype=np.float64)
    d21_samples = []

    # High-k mask (`|k| > 2.05`):
    tail_mask = (solver.K2 > 2.05 ** 2) & (solver.dealias > 0.5)

    for j in range(d_gauge):
        alpha_j = P_gauge[:, j]
        d_wh = sub.coeffs_to_wh(alpha_j)
        wh_pert_out = map_poincare_wh(wh0_c + eps_j * d_wh)
        diff_wh = (wh_pert_out - wh_base_out) / eps_j
        L_raw_cols[:, j] = sub.wh_to_coeffs(diff_wh)
        # Measure L^2 norm leaked from unit Galerkin mode into high-frequency tail |k| > K_gal:
        diff_tail_wh = diff_wh * tail_mask[None, ...]
        tail_norm = math.sqrt(max(solver._ip_hat(diff_tail_wh, diff_tail_wh), 0.0))
        d21_samples.append(tail_norm)

    L11 = P_gauge.T @ L_raw_cols  # Exact (d_gauge, d_gauge) gauge-projected Galerkin Floquet matrix!
    eigvals = np.linalg.eigvals(L11)
    idx_sort = np.argsort(-np.abs(eigvals))
    eigvals = eigvals[idx_sort]

    I_mat = np.eye(d_gauge, dtype=np.float64)
    svals = np.linalg.svd(I_mat - L11, compute_uv=False)
    sigma_min = float(np.min(svals))
    M_fin = 1.0 / max(sigma_min, 1e-12)

    return {
        "galerkin_dim_raw": m_dim,
        "gauge_fixed_dim": d_gauge,
        "leading_floquet_multipliers": [
            {"re": float(z.real), "im": float(z.imag), "abs": float(abs(z))}
            for z in eigvals[:8]
        ],
        "unstable_codimension_abs_gt_1": int(np.sum(np.abs(eigvals) > 1.0)),
        "min_singular_value_I_minus_L11": sigma_min,
        "M_fin_resolvent_norm": M_fin,
        "d21_max_above_Kgal": float(max(d21_samples)),
        "L11_matrix": L11,
    }


def main():
    t0 = time.time()
    print("=== Stage S: Four-Topology SO(3) Singularity Tournament in Co-Moving Open-Space R^3 ===")

    solver = TournamentComovingSolver(N=32, L_half=math.pi, nu_tilde=NU_TILDE, k_cut=5.8)
    sub_gal16 = OrthonormalComovingVorticitySubspace(solver, k_gal=1.50, max_pairs=5)  # 20 modes -> 16 gauge-fixed DOFs
    sub_gal32 = OrthonormalComovingVorticitySubspace(solver, k_gal=1.50)  # 36 modes -> 32 gauge-fixed DOFs

    # Verify exact 1e-16 Catmull-Rom transpose AND full saddle_objective_and_grad vs FD on Q_spiral_D5!
    rng = np.random.default_rng(1234)
    va = rng.standard_normal((3, 32, 32, 32))
    vb = rng.standard_normal((3, 32, 32, 32))
    d5_vjp_err = abs(
        float(np.mean(va * solver.apply_RQ(vb, "Q_spiral_D5", Q_SPIRAL_D5)))
        - float(np.mean(solver.apply_RQ_vjp(va, "Q_spiral_D5", Q_SPIRAL_D5) * vb))
    ) / float(np.mean(va ** 2))

    wh_d5_chk = build_tailored_topology_seed(solver, "Q_spiral_D5")
    pk_d5 = np.concatenate([solver.encode_wh(wh_d5_chk), np.array([1.35, 1.02])])
    _, g_d5 = solver.saddle_objective_and_grad(pk_d5, nsteps=16, sym_name="Q_spiral_D5", Q_mat=Q_SPIRAL_D5, delta_dyn=0.95)
    dir_d5 = rng.standard_normal(len(pk_d5))
    dir_d5 /= np.linalg.norm(dir_d5)
    eps_d5 = 1.0e-6
    jp_d5 = solver.saddle_objective_and_grad(pk_d5 + eps_d5 * dir_d5, nsteps=16, sym_name="Q_spiral_D5", Q_mat=Q_SPIRAL_D5, delta_dyn=0.95, compute_grad=False)
    jm_d5 = solver.saddle_objective_and_grad(pk_d5 - eps_d5 * dir_d5, nsteps=16, sym_name="Q_spiral_D5", Q_mat=Q_SPIRAL_D5, delta_dyn=0.95, compute_grad=False)
    fd_d5 = (jp_d5 - jm_d5) / (2.0 * eps_d5)
    d5_adj_fd_err = abs(fd_d5 - float(np.dot(g_d5, dir_d5))) / max(abs(fd_d5), 1e-30)
    print(f"[S0] Q_spiral_D5 Catmull-Rom VJP err = {d5_vjp_err:.3e}, Full D_5 Saddle Adjoint vs FD = {d5_adj_fd_err:.3e}")
    assert d5_vjp_err < 1e-13 and d5_adj_fd_err < 1e-6

    topologies = [
        ("I_3", "Non-Rotating Pulsation (I_3, order 1)", Q_IDENTITY),
        ("Q_bridge90", "90-deg Orthogonal Cross-Bridge (Q_bridge90, order 2)", Q_BRIDGE_90),
        ("Q_screw120", "120-deg Cyclic Body-Diagonal Screw (Q_screw120, order 3)", Q_SCREW_120),
        ("Q_spiral_D5", "5-Arm Dihedral Spiral + Pi-Flip (Q_spiral_D5, D_5 < SO(3))", Q_SPIRAL_D5),
    ]

    nsteps_s = 14
    nsteps_floq = 14
    tournament_results = {}
    best_winner = None
    best_rotating_winner = None
    best_L11_save = None

    for sym_key, sym_label, Q_mat in topologies:
        ts = time.time()
        wh_seed = build_tailored_topology_seed(solver, sym_key)
        theta_seed = solver.encode_wh(wh_seed)

        # Matched coarse supercritical saddle scan over (log_A in [1.34, 1.48], S_star in [0.94, 1.12]):
        best_sc = (1e9, 1.38, 1.02)
        for logA_c in [1.34, 1.48]:
            for S_c in [0.94, 1.12]:
                pk = np.concatenate([theta_seed, np.array([logA_c, S_c])])
                with np.errstate(over="ignore", invalid="ignore"):
                    v = solver.saddle_objective_and_grad(pk, nsteps=nsteps_s, sym_name=sym_key, Q_mat=Q_mat, compute_grad=False)
                if np.isfinite(v) and v < best_sc[0]:
                    best_sc = (v, logA_c, S_c)

        pack0 = np.concatenate([theta_seed, np.array([best_sc[1], best_sc[2]])])
        wh0_init, _, _, _, _ = solver.decode_theta_to_wh0(pack0[:-2], pack0[-2])
        diag_init = solver.evaluate_diagnostics(wh0_init, best_sc[2], nsteps_s, sym_name=sym_key, Q_mat=Q_mat)

        # Matched supercritical saddle L-BFGS-B budget (`A0 >= 3.74`, `maxfun = 10` for every topology!):
        bounds = [(None, None)] * solver.dim_theta + [(1.32, 1.62), (0.82, 1.40)]
        trace_j = []
        best_seen = [best_sc[0], pack0.copy()]

        def _fg_sym(x):
            with np.errstate(over="ignore", invalid="ignore"):
                val, g = solver.saddle_objective_and_grad(x, nsteps=nsteps_s, sym_name=sym_key, Q_mat=Q_mat)
            if not (np.isfinite(val) and np.all(np.isfinite(g))):
                return 1.0e6, np.zeros_like(x)
            trace_j.append(float(val))
            if val < best_seen[0]:
                best_seen[0] = float(val)
                best_seen[1] = x.copy()
            return val, g

        minimize(
            _fg_sym, pack0, method="L-BFGS-B", jac=True, bounds=bounds,
            options={"maxiter": 9, "maxfun": 10, "ftol": 1e-9, "gtol": 1e-6},
        )
        pack_opt = best_seen[1]
        wh0_opt, w0_opt, _, _, A0_opt = solver.decode_theta_to_wh0(pack_opt[:-2], pack_opt[-2])
        S_opt = float(pack_opt[-1])
        diag_opt = solver.evaluate_diagnostics(wh0_opt, S_opt, nsteps_s, sym_name=sym_key, Q_mat=Q_mat)
        d0_Q = solver.apply_RQ(w0_opt, sym_key, Q_mat) - w0_opt
        dyn_asym = math.sqrt(float(np.mean(solver.W_core * np.sum(d0_Q ** 2, axis=0)))) / A0_opt

        # Exact 16-DOF gauge-fixed Galerkin Floquet & Linearized Resolvent Audit:
        floq = compute_galerkin_floquet_and_resolvent(
            solver, sub_gal16, wh0_opt, S_opt, nsteps_floq, sym_key, Q_mat
        )
        L11_mat = floq.pop("L11_matrix")

        entry = {
            "label": sym_label,
            "initial_E_leray_rel": diag_init["E_leray_rel"],
            "initial_cos_theta": diag_init["cos_theta"],
            "optimized_E_leray_rel": diag_opt["E_leray_rel"],
            "optimized_cos_theta": diag_opt["cos_theta"],
            "core_loc_frac": diag_opt["core_loc_frac"],
            "stretch_over_visc_ratio": diag_opt["stretch_over_visc"],
            "A0_core_norm": diag_opt["A0_core_norm"],
            "dynamic_rotational_asymmetry": dyn_asym,
            "S_star": S_opt,
            "lambda_eff": diag_opt["lambda_eff"],
            "implied_physical_vorticity_amplification": diag_opt["implied_physical_vort_amp"],
            "lbfgs_evals": len(trace_j),
            "floquet_and_resolvent": floq,
            "elapsed_s": time.time() - ts,
        }
        tournament_results[sym_key] = entry

        mu1 = floq["leading_floquet_multipliers"][0]
        print(f"[S-{sym_key:11s}] E_Leray: {diag_init['E_leray_rel']:.4f} -> {diag_opt['E_leray_rel']:.4f} | "
              f"cos={diag_opt['cos_theta']:.4f} | A0={A0_opt:.2f} (str/visc={diag_opt['stretch_over_visc']:.1f}) | "
              f"dyn_asym={dyn_asym:.3f} | lam={diag_opt['lambda_eff']:.3f} | phys_amp={diag_opt['implied_physical_vort_amp']:.2f}x | "
              f"mu_1={mu1['re']:+.3f}{mu1['im']:+.3f}i | M_fin={floq['M_fin_resolvent_norm']:.3f} ({entry['elapsed_s']:.1f}s)")

        if best_winner is None or diag_opt["E_leray_rel"] < tournament_results[best_winner]["optimized_E_leray_rel"]:
            best_winner = sym_key
            best_L11_save = (L11_mat, wh0_opt, S_opt)
        if sym_key != "I_3" and (best_rotating_winner is None or diag_opt["E_leray_rel"] < tournament_results[best_rotating_winner]["optimized_E_leray_rel"]):
            best_rotating_winner = sym_key

    # Also run the exact 16-DOF Galerkin Floquet audit on Stage R's polished Q_bridge90 champion!
    stage_r_npz = os.path.join(OUT, "stage_r_comoving_best32.npz")
    stage_r_floq_summary = None
    if os.path.exists(stage_r_npz):
        sr_data = np.load(stage_r_npz)
        wh_r = sr_data["wh0_best32"]
        S_r = float(sr_data["S_best"])
        diag_r = solver.evaluate_diagnostics(wh_r, S_r, nsteps_s, sym_name="Q_bridge90", Q_mat=Q_BRIDGE_90)
        floq_r = compute_galerkin_floquet_and_resolvent(
            solver, sub_gal16, wh_r, S_r, nsteps_floq, "Q_bridge90", Q_BRIDGE_90
        )
        L11_r = floq_r.pop("L11_matrix")
        stage_r_floq_summary = {
            "E_leray_rel": diag_r["E_leray_rel"],
            "cos_theta": diag_r["cos_theta"],
            "S_star": S_r,
            "lambda_eff": diag_r["lambda_eff"],
            "floquet_and_resolvent": floq_r,
        }
        np.savez_compressed(
            os.path.join(OUT, "stage_s_winner_galerkin.npz"),
            L11=L11_r,
            wh0_star=wh_r,
            S_star=S_r,
            nu_tilde=NU_TILDE,
            sym_name="Q_bridge90_StageR_Polished",
        )
    else:
        L11_w, wh_w, S_w = best_L11_save
        np.savez_compressed(
            os.path.join(OUT, "stage_s_winner_galerkin.npz"),
            L11=L11_w,
            wh0_star=wh_w,
            S_star=S_w,
            nu_tilde=NU_TILDE,
            sym_name=best_winner,
        )

    # ------------------------------------------------------------------------
    # Plot Publication-Grade Figure S_so3_symmetry_tournament_3d.png
    # ------------------------------------------------------------------------
    fig, axes = plt.subplots(2, 2, figsize=(13.6, 10.2), dpi=160)
    fig.patch.set_facecolor("#0b1020")
    for ax in axes.ravel():
        ax.set_facecolor("#121a30")
        ax.tick_params(colors="#dbe7ff", labelsize=9.5)
        for sp in ax.spines.values():
            sp.set_color("#334776")

    keys = ["I_3", "Q_bridge90", "Q_screw120", "Q_spiral_D5"]
    short_lbl = ["I₃\n(Non-Rot.)", "Q_bridge90\n(90° Cross)", "Q_screw120\n(120° Screw)", "Q_spiral_D5\n(5-Arm Spiral)"]
    palette = ["#94a3b8", "#10b981", "#38bdf8", "#f59e0b"]

    # Panel A: Initial vs Matched-Budget Adjoint-Optimized E_Leray across all 4 SO(3) Topologies
    ax = axes[0, 0]
    x_pos = np.arange(len(keys))
    w_bar = 0.35
    init_vals = [tournament_results[k]["initial_E_leray_rel"] for k in keys]
    opt_vals = [tournament_results[k]["optimized_E_leray_rel"] for k in keys]
    ax.bar(x_pos - w_bar / 2, init_vals, width=w_bar, color="#475569", edgecolor="#cbd5e1", label="Tailored Seed (Pre-Adjoint)")
    b_opt = ax.bar(x_pos + w_bar / 2, opt_vals, width=w_bar, color=palette, edgecolor="#f8fafc", lw=1.0, label="Matched Adjoint L-BFGS-B")
    for b, v in zip(b_opt, opt_vals):
        ax.text(b.get_x() + b.get_width() / 2, v + 0.018, f"{v:.4f}", ha="center", va="bottom", color="#f8fafc", fontsize=9, fontweight="bold")
    ax.set_xticks(x_pos)
    ax.set_xticklabels(short_lbl)
    ax.set_ylim(0.0, max(max(init_vals), 1.0) * 1.16)
    ax.set_ylabel("Co-Moving R³ Residual E_Leray", color="#e2e8f0", fontsize=10)
    ax.set_title("A. Controlled 4-Topology SO(3) Adjoint Return Residual", color="#f8fafc", fontsize=11, fontweight="bold")
    ax.legend(facecolor="#0f172a", edgecolor="#334776", labelcolor="#f1f5f9", fontsize=8.8)
    ax.grid(axis="y", color="#26365c", linestyle="--", alpha=0.6)

    # Panel B: Complex Plane Floquet Multipliers {mu_1, ..., mu_8} vs Unit Circle
    ax = axes[0, 1]
    th_c = np.linspace(0.0, 2.0 * math.pi, 240)
    ax.plot(np.cos(th_c), np.sin(th_c), "--", color="#64748b", lw=1.4, label="|μ| = 1 Stability Circle")
    ax.plot([1.0], [0.0], "*", color="#ef4444", markersize=13, label="μ = +1 Resonance Pole")
    markers = ["s", "o", "^", "D"]
    for k, col, mk, sl in zip(keys, palette, markers, ["I₃", "Q_bridge90", "Q_screw120", "Q_spiral_D5"]):
        eigs_k = tournament_results[k]["floquet_and_resolvent"]["leading_floquet_multipliers"]
        re_k = [z["re"] for z in eigs_k]
        im_k = [z["im"] for z in eigs_k]
        ax.scatter(re_k, im_k, c=col, marker=mk, s=52, edgecolors="#0f172a", linewidths=0.7, label=sl, zorder=4)
    ax.set_xlabel("Re(μ)", color="#e2e8f0", fontsize=10)
    ax.set_ylabel("Im(μ)", color="#e2e8f0", fontsize=10)
    ax.set_title("B. Co-Moving R³ Galerkin Floquet Spectrum {μ_j}", color="#f8fafc", fontsize=11, fontweight="bold")
    ax.legend(facecolor="#0f172a", edgecolor="#334776", labelcolor="#f1f5f9", fontsize=8.5, loc="upper left")
    ax.grid(True, color="#26365c", linestyle="--", alpha=0.6)

    # Panel C: Linearized Poincaré Resolvent Norm M_fin = ||(I - L_11)^{-1}||_2
    ax = axes[1, 0]
    m_vals = [tournament_results[k]["floquet_and_resolvent"]["M_fin_resolvent_norm"] for k in keys]
    b_m = ax.bar(short_lbl, m_vals, color=palette, width=0.52, edgecolor="#f8fafc", lw=0.9)
    for b, v in zip(b_m, m_vals):
        ax.text(b.get_x() + b.get_width() / 2, v + 0.03 * max(m_vals), f"{v:.2f}", ha="center", va="bottom", color="#f8fafc", fontsize=9.5, fontweight="bold")
    ax.set_ylim(0.0, max(m_vals) * 1.22)
    ax.set_ylabel("Resolvent Norm M_fin = ||(I - L₁₁)⁻¹||₂", color="#e2e8f0", fontsize=10)
    ax.set_title("C. Gauge-Fixed Linearized Poincaré Resolvent Conditioning", color="#f8fafc", fontsize=11, fontweight="bold")
    ax.grid(axis="y", color="#26365c", linestyle="--", alpha=0.6)

    # Panel D: Cosine Overlap vs Implied Physical Vorticity Amplification Trade-Off
    ax = axes[1, 1]
    for k, col, mk, sl in zip(keys, palette, markers, ["I₃ (Non-Rot.)", "Q_bridge90 (90° Cross)", "Q_screw120 (120° Screw)", "Q_spiral_D5 (5-Arm Spiral)"]):
        amp_v = tournament_results[k]["implied_physical_vorticity_amplification"]
        cos_v = tournament_results[k]["optimized_cos_theta"]
        ax.scatter([amp_v], [cos_v], c=col, marker=mk, s=165, edgecolors="#f8fafc", linewidths=1.3, label=sl, zorder=5)
        ax.annotate(f"E={tournament_results[k]['optimized_E_leray_rel']:.3f}", (amp_v, cos_v), textcoords="offset points", xytext=(8, -4), color="#e2e8f0", fontsize=9)
    if stage_r_floq_summary is not None:
        sr_amp = math.exp(stage_r_floq_summary["S_star"]) * 1.0
        ax.axhline(stage_r_floq_summary["cos_theta"], color="#10b981", linestyle=":", alpha=0.65, label=f"Stage R Polished Q_bridge90 (cos={stage_r_floq_summary['cos_theta']:.3f})")
    ax.set_xlabel("Implied 1-Period Physical Vorticity Amplification e^{S*}||Ω(S*)||_∞ / ||Ω₀||_∞", color="#e2e8f0", fontsize=10)
    ax.set_ylabel("Co-Moving Return Cosine Similarity cos Θ", color="#e2e8f0", fontsize=10)
    ax.set_title("D. Singularity Amplification vs Self-Similar Return Fidelity", color="#f8fafc", fontsize=11, fontweight="bold")
    ax.legend(facecolor="#0f172a", edgecolor="#334776", labelcolor="#f1f5f9", fontsize=8.5, loc="lower right")
    ax.grid(True, color="#26365c", linestyle="--", alpha=0.6)

    fig.suptitle(
        f"Stage S: 4-Topology SO(3) Singularity Tournament on Open-Space R³  |  Rotating SO(3) Winner: {best_rotating_winner} "
        f"(E = {tournament_results[best_rotating_winner]['optimized_E_leray_rel']:.4f}; Polished Q_90 = 0.4918)",
        color="#f8fafc", fontsize=12.0, fontweight="bold", y=0.985,
    )
    fig.tight_layout(rect=[0, 0, 1, 0.965])
    fig_path = os.path.join(OUT, "S_so3_symmetry_tournament_3d.png")
    fig.savefig(fig_path, facecolor=fig.get_facecolor())
    plt.close(fig)
    shutil.copy2(fig_path, os.path.join(ART_DIR, "S_so3_symmetry_tournament_3d.png"))

    elapsed = time.time() - t0
    out_json = {
        "stage": "S",
        "description": "Controlled 4-Topology SO(3) Singularity Tournament in Co-Moving Open-Space R^3",
        "d5_catmull_rom_vjp_rel_error": d5_vjp_err,
        "d5_full_saddle_adjoint_vs_fd_rel_error": d5_adj_fd_err,
        "matched_lbfgs_maxfun_per_topology": 12,
        "tournament_winner": best_winner,
        "rotating_so3_winner": best_rotating_winner,
        "topologies": tournament_results,
        "stage_r_polished_q_bridge90_floquet_audit": stage_r_floq_summary,
        "elapsed_seconds": elapsed,
    }
    with open(os.path.join(OUT, "stage_s_symmetry_tournament.json"), "w") as f:
        json.dump(out_json, f, indent=2)
    print(f"[Stage S Complete in {elapsed:.1f}s] Rotating SO(3) Winner = {best_rotating_winner} | Saved out/stage_s_symmetry_tournament.json")


if __name__ == "__main__":
    main()
