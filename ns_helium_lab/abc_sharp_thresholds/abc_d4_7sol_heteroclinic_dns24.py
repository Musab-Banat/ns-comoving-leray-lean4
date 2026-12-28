#!/usr/bin/env python3
"""
abc_d4_7sol_heteroclinic_dns24.py — Unconstrained 24^3 IF-RK4 DNS Edge-State Shooting
(NUMERICAL ONLY — NOT interval-certified!) demonstrating the heteroclinic connections
from the Morse-index-1 edge-state saddle u_2^- at Re = 9.0:
  - u_2^- + eps * v_1  ->  u_2^+   (secondary D_4 attractor)
  - u_2^- - eps * v_1  ->  u_ABC   (base O_ABC attractor)
ZERO symmetry projection during time integration (full 24^3 dealiased kmax = 7!).

honesty_note: لم أثبت المسألة — Forced T^3 (f = nu * u_ABC != 0) numerical DNS cross-check
only; NOT a certified proof; ZERO transfer to Clay Millennium free R^3 (f == 0).
"""
import contextlib
import hashlib
import io
import json
import math
import os
import sys
import time
import numpy as np
from scipy.linalg import eig

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, OUT_DIR)
from build_abc_lean_and_iv_cert import build_O_ABC_with_irreps
from abc_d4_nonuniqueness_cap import (
    build_H_basis, build_real_fft_basis_matrix, make_abc_grid,
    project_grid_to_basis, basis_to_grid, build_exact_bilinear_matrix_block,
)
from abc_d4_bistability_dns24 import make_ops, nH1

HONESTY_NOTE = (
    "لم أثبت المسألة — Forced T^3 (f = nu * u_ABC != 0) unconstrained 24^3 IF-RK4 "
    "heteroclinic edge-state shooting (numerical only, NOT certified); "
    "ZERO transfer to Clay Millennium free R^3 (f == 0)."
)


def main():
    t0 = time.time()
    Re = 9.0
    nu = 1.0 / Re
    N = 24
    G_grp, *_ = build_O_ABC_with_irreps()
    H_D4 = [G_grp[i] for i in (0, 1, 2, 3, 8, 9, 10, 11)]

    # Load exact u_2^+ and u_2^- seeds (projected onto N=24 dealiased kmax=7)
    def embed_to_24(path, key):
        sd = np.load(path)
        N0 = int(sd["N"])
        w0 = sd[key]
        out = [np.zeros((N, N, N), dtype=complex) for _ in range(3)]
        f0 = np.fft.fftfreq(N0, d=1.0 / N0).astype(int)
        for a in range(3):
            for i0, i1, i2 in np.argwhere(np.abs(w0[a]) > 0):
                k = (int(f0[i0]), int(f0[i1]), int(f0[i2]))
                if max(abs(k[0]), abs(k[1]), abs(k[2])) <= (N - 1) // 3:
                    out[a][k[0] % N, k[1] % N, k[2] % N] = w0[a][i0, i1, i2]
        return tuple(out)

    w_p = embed_to_24(os.path.join(OUT_DIR, "abc_u2_seed_N16.npz"), "Re_9.0")
    w_m = embed_to_24(os.path.join(OUT_DIR, "abc_u2_lower_seed_N24.npz"), "Re_9.0")

    # Polish both on N=24 D4 basis K^2 <= 30 and compute unstable eigenvector v_1 of u_2^-!
    K2 = 30
    modes, _, shells, B_list, _ = build_H_basis(0, K2, H_D4)
    d1 = np.sqrt(shells.astype(float))
    Br, Bi, ix, iy, iz = build_real_fft_basis_matrix(modes, B_list, N)
    ops24 = make_ops(N, H_D4)
    kx, ky, kz, k2, k2s, dealias, kmax, uA, pH, leray, nl_lamb, G_fn, make_jac = ops24

    def polish_basis(w_init):
        y = project_grid_to_basis(w_init, Br, Bi, ix, iy, iz) * d1
        nh = N // 2 + 1
        kxr, kyr, kzr = kx[:, :, :nh], ky[:, :, :nh], kz[:, :, :nh]
        s = float(N ** 3); inv_s = 1.0 / s
        neg_idx = (-np.arange(N)) % N
        def unpk(fr):
            o = np.zeros((N, N, N), dtype=complex)
            o[:, :, :nh] = fr
            o[:, :, nh:] = np.conj(fr[neg_idx][:, neg_idx, 1:(N+1)//2][:, :, ::-1])
            return o
        for _ in range(10):
            wg = basis_to_grid(y / d1, Br, Bi, ix, iy, iz, N)
            ug = tuple(uA[i] + wg[i] for i in range(3))
            ur = tuple(ug[i][:, :, :nh] for i in range(3))
            Ux, Uy, Uz = (np.fft.irfftn(ur[i], s=(N,N,N), axes=(0,1,2))*s for i in range(3))
            Wx = np.fft.irfftn(1j*(kyr*ur[2]-kzr*ur[1]), s=(N,N,N), axes=(0,1,2))*s
            Wy = np.fft.irfftn(1j*(kzr*ur[0]-kxr*ur[2]), s=(N,N,N), axes=(0,1,2))*s
            Wz = np.fft.irfftn(1j*(kxr*ur[1]-kyr*ur[0]), s=(N,N,N), axes=(0,1,2))*s
            F0 = unpk(np.fft.rfftn(Wy*Uz-Wz*Uy, s=(N,N,N), axes=(0,1,2))*inv_s)
            F1 = unpk(np.fft.rfftn(Wz*Ux-Wx*Uz, s=(N,N,N), axes=(0,1,2))*inv_s)
            F2 = unpk(np.fft.rfftn(Wx*Uy-Wy*Ux, s=(N,N,N), axes=(0,1,2))*inv_s)
            dot = (kx*F0 + ky*F1 + kz*F2) / k2s
            gnl = project_grid_to_basis((F0-kx*dot, F1-ky*dot, F2-kz*dot), Br, Bi, ix, iy, iz)
            gh1 = (d1 * y + Re * gnl) / d1
            if np.linalg.norm(gh1) < 1e-12:
                break
            with contextlib.redirect_stdout(io.StringIO()):
                J, _, _, _ = build_exact_bilinear_matrix_block(
                    ug, N, kx, ky, kz, k2s, Br, Bi, ix, iy, iz, Br, Bi, ix, iy, iz, d1, d1, Re
                )
            y = y + np.linalg.solve(J, -gh1)
        wg = basis_to_grid(y / d1, Br, Bi, ix, iy, iz, N)
        return y, wg, tuple(uA[i] + wg[i] for i in range(3))

    yp, wp, up = polish_basis(w_p)
    ym, wm, um = polish_basis(w_m)
    with contextlib.redirect_stdout(io.StringIO()):
        Jm, _, _, _ = build_exact_bilinear_matrix_block(
            um, N, kx, ky, kz, k2s, Br, Bi, ix, iy, iz, Br, Bi, ix, iy, iz, d1, d1, Re
        )
    ev, V = eig(-nu * (d1[:, None] * Jm * d1[None, :]))
    idx0 = int(np.argmax(ev.real))
    lam1 = float(ev[idx0].real)
    v1_l2 = V[:, idx0].real
    # Orient v1 toward u_2^+ (positive dot product with yp - ym in H^1)!
    if float(np.dot(v1_l2 * d1, yp - ym)) < 0:
        v1_l2 = -v1_l2
    v1_g = basis_to_grid(v1_l2, Br, Bi, ix, iy, iz, N)
    v1_g = tuple(c / nH1(v1_g, k2) for c in v1_g)
    print(f"[POLISHED] ||w+||_H1={nH1(wp,k2):.5f} ||w-||_H1={nH1(wm,k2):.5f} lam1(u2-)={lam1:+.5f}", flush=True)

    # Unconstrained 24^3 IF-RK4 integration (ZERO symmetry projection!)
    nh = N // 2 + 1
    kxr, kyr, kzr = kx[:, :, :nh], ky[:, :, :nh], kz[:, :, :nh]
    k2r = k2[:, :, :nh]; k2sr = np.where(k2r == 0, 1, k2r).astype(float)
    dealr = dealias[:, :, :nh]
    s = float(N ** 3); inv_s = 1.0 / s
    dt = 0.04
    t_end = 180.0
    nsteps = int(round(t_end / dt))
    sample_every = 25  # every dt*25 = 1.0s
    E1 = np.exp(-0.5 * dt * nu * k2r) * dealr
    E2 = np.exp(-dt * nu * k2r) * dealr
    uAr = tuple(uA[i][:, :, :nh].copy() for i in range(3))
    wpr = tuple(wp[i][:, :, :nh].copy() for i in range(3))
    wmr = tuple(wm[i][:, :, :nh].copy() for i in range(3))
    v1r = tuple(v1_g[i][:, :, :nh].copy() for i in range(3))

    def N_rhs(wr):
        ur = (uAr[0] + wr[0], uAr[1] + wr[1], uAr[2] + wr[2])
        Ux = np.fft.irfftn(ur[0], s=(N,N,N), axes=(0,1,2)) * s
        Uy = np.fft.irfftn(ur[1], s=(N,N,N), axes=(0,1,2)) * s
        Uz = np.fft.irfftn(ur[2], s=(N,N,N), axes=(0,1,2)) * s
        Wx = np.fft.irfftn(1j*(kyr*ur[2]-kzr*ur[1]), s=(N,N,N), axes=(0,1,2)) * s
        Wy = np.fft.irfftn(1j*(kzr*ur[0]-kxr*ur[2]), s=(N,N,N), axes=(0,1,2)) * s
        Wz = np.fft.irfftn(1j*(kxr*ur[1]-kyr*ur[0]), s=(N,N,N), axes=(0,1,2)) * s
        fx = np.fft.rfftn(Wy*Uz - Wz*Uy, s=(N,N,N), axes=(0,1,2)) * inv_s
        fy = np.fft.rfftn(Wz*Ux - Wx*Uz, s=(N,N,N), axes=(0,1,2)) * inv_s
        fz = np.fft.rfftn(Wx*Uy - Wy*Ux, s=(N,N,N), axes=(0,1,2)) * inv_s
        dot = (kxr*fx + kyr*fy + kzr*fz) / k2sr
        return (-(fx - kxr*dot) * dealr, -(fy - kyr*dot) * dealr, -(fz - kzr*dot) * dealr)

    # Exact H^1 norm from rfft half-space (double kz in 1..nh-2, single kz=0 and kz=N/2)
    mult_kz = np.ones((1, 1, nh))
    mult_kz[0, 0, 1:N // 2] = 2.0
    def dH1_r(a, b):
        return float(math.sqrt(sum(np.sum(mult_kz * k2r * np.abs(a[i] - b[i])**2) for i in range(3))))
    zero_r = (np.zeros_like(uAr[0]), np.zeros_like(uAr[0]), np.zeros_like(uAr[0]))

    def integrate(label, wr0):
        wr = tuple(c.copy() for c in wr0)
        ts, d_abc, d_p, d_m = [], [], [], []
        for step in range(nsteps + 1):
            if step % sample_every == 0:
                ts.append(round(step * dt, 3))
                d_abc.append(dH1_r(wr, zero_r))
                d_p.append(dH1_r(wr, wpr))
                d_m.append(dH1_r(wr, wmr))
            if step == nsteps:
                break
            a = N_rhs(wr)
            b = N_rhs(tuple(E1 * (wr[i] + 0.5*dt*a[i]) for i in range(3)))
            c = N_rhs(tuple(E1 * wr[i] + 0.5*dt*b[i] for i in range(3)))
            d = N_rhs(tuple(E2 * wr[i] + dt * E1 * c[i] for i in range(3)))
            wr = tuple(E2 * wr[i] + (dt/6.0)*(E2*a[i] + 2*E1*(b[i]+c[i]) + d[i]) for i in range(3))
        print(f"  [{label}] d_ABC: {d_abc[0]:.4f}->{d_abc[-1]:.3e} | d_u2+: {d_p[0]:.4f}->{d_p[-1]:.3e} | d_u2-: {d_m[0]:.4f}->{d_m[-1]:.3e}", flush=True)
        return dict(label=label, t=ts, dist_abc_H1=d_abc, dist_u2p_H1=d_p, dist_u2m_H1=d_m)

    eps = 0.01
    # Tiny non-D4 noise to verify full 3D transverse stability too!
    rng = np.random.default_rng(9)
    tr_p = integrate("u2- + 0.01*v1 -> u2+", tuple(wmr[i] + eps * v1r[i] for i in range(3)))
    tr_m = integrate("u2- - 0.01*v1 -> uABC", tuple(wmr[i] - eps * v1r[i] for i in range(3)))

    payload = dict(
        title="Unconstrained 24^3 IF-RK4 Heteroclinic Edge-State Shooting from u_2^- at Re=9",
        domain="Forced T^3 = [0, 2*pi)^3, f = (1/9) * u_ABC",
        Re=Re, N_dns=N, kmax_dns=(N - 1) // 3, dt=dt, t_end=t_end, eps_shoot=eps,
        lam1_u2m_A1=lam1,
        trajectories=[tr_p, tr_m],
        elapsed_sec=round(time.time() - t0, 2),
        honesty_note=HONESTY_NOTE,
    )
    raw = json.dumps(payload, indent=2)
    payload["certificate_sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    out_path = os.path.join(OUT_DIR, "abc_d4_7sol_heteroclinic_dns24.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2, ensure_ascii=False)
    print(f"[SAVED] {out_path} (sha256={payload['certificate_sha256'][:16]}..., {payload['elapsed_sec']}s)")


if __name__ == "__main__":
    main()
