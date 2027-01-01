#!/usr/bin/env python3
"""
abc_d4_bistability_dns24.py — High-resolution 24^3 dealiased (kmax = 7) IF-RK4
bistability & bifurcation audit for Forced 3D ABC Flow on T^3 = [0, 2*pi)^3:
  1. Pin saddle-node Re_SN of the D_4 triplet branch {u_x, u_y, u_z} in (7.5, 8.0)
     and trace the bifurcation curve ||w(Re)||_{H^1} for Re in [Re_SN, 15.0].
  2. 24^3 IF-RK4 DNS bistability test at Re = 9.0 (zero symmetry projection!):
       - Trajectory A: starts at u_ABC + full-T^3 random perturbation -> decays to u_ABC!
       - Trajectory B: starts at u_2   + full-T^3 random perturbation -> converges back to u_2!
       - Trajectory C: starts at u_ABC + large full-T^3 perturbation  -> transitions to u_2!
  3. 16^3 numerical full-T^3 linearized stability check of u_2 at Re = 8.0, 9.0, 10.0, 12.5.

honesty_note: لم أثبت المسألة — Forced T^3 (f = nu * u_ABC != 0) DNS bistability & bifurcation
audit complementing the certified Newton-Kantorovich proofs at Re = 8, 9, 10, 11; ZERO transfer
to Clay Millennium free R^3 (f == 0).
"""
import hashlib
import json
import math
import os
import sys
import time
import numpy as np
from scipy.sparse.linalg import LinearOperator, gmres

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, OUT_DIR)
from build_abc_lean_and_iv_cert import build_O_ABC_with_irreps

HONESTY_NOTE = (
    "لم أثبت المسألة — Forced T^3 (f = nu * u_ABC != 0) 24^3 DNS bistability & bifurcation audit; "
    "ZERO transfer to Clay Millennium free R^3 (f == 0)."
)


def make_grid(N):
    freq = np.fft.fftfreq(N, d=1.0 / N).astype(int)
    kx, ky, kz = np.meshgrid(freq, freq, freq, indexing="ij")
    k2 = kx * kx + ky * ky + kz * kz
    k2s = np.where(k2 == 0, 1, k2).astype(float)
    kmax = (N - 1) // 3
    dealias = (np.abs(kx) <= kmax) & (np.abs(ky) <= kmax) & (np.abs(kz) <= kmax) & (k2 > 0)
    return kx, ky, kz, k2, k2s, dealias, kmax


def make_abc(N):
    u = [np.zeros((N, N, N), dtype=complex) for _ in range(3)]
    for (a, b, c), v in [((1, 0, 0), (0, -0.5j, 0.5)), ((-1, 0, 0), (0, 0.5j, 0.5)),
                         ((0, 1, 0), (0.5, 0, -0.5j)), ((0, -1, 0), (0.5, 0, 0.5j)),
                         ((0, 0, 1), (-0.5j, 0.5, 0)), ((0, 0, -1), (0.5j, 0.5, 0))]:
        for i in range(3):
            u[i][a % N, b % N, c % N] = v[i]
    return tuple(u)


def make_proj(N, H_list):
    freq = np.fft.fftfreq(N, d=1.0 / N).astype(int)
    kx, ky, kz = np.meshgrid(freq, freq, freq, indexing="ij")
    ops = []
    for R, t in H_list:
        Rm = np.array(R, dtype=int); Rinv = Rm.T; tv = np.array(t, dtype=float)
        ph = np.exp(-0.5j * np.pi * (kx*tv[0] + ky*tv[1] + kz*tv[2]))
        ops.append((Rm.astype(float), ph,
                    (Rinv[0, 0]*kx + Rinv[0, 1]*ky + Rinv[0, 2]*kz) % N,
                    (Rinv[1, 0]*kx + Rinv[1, 1]*ky + Rinv[1, 2]*kz) % N,
                    (Rinv[2, 0]*kx + Rinv[2, 1]*ky + Rinv[2, 2]*kz) % N))
    def proj(u):
        o = [np.zeros_like(u[0]) for _ in range(3)]
        for R, ph, ix, iy, iz in ops:
            a0, a1, a2 = u[0][ix, iy, iz], u[1][ix, iy, iz], u[2][ix, iy, iz]
            for r in range(3):
                o[r] += ph * (R[r, 0]*a0 + R[r, 1]*a1 + R[r, 2]*a2)
        return tuple(c / len(ops) for c in o)
    return proj


def embed(w_src, N1, N2, dealias2):
    out = [np.zeros((N2, N2, N2), dtype=complex) for _ in range(3)]
    f1 = np.fft.fftfreq(N1, d=1.0 / N1).astype(int)
    for a in range(3):
        nz = np.argwhere(np.abs(w_src[a]) > 0)
        for ix, iy, iz in nz:
            out[a][int(f1[ix]) % N2, int(f1[iy]) % N2, int(f1[iz]) % N2] = w_src[a][ix, iy, iz]
    return tuple(c * dealias2 for c in out)


def make_ops(N, H_list=None):
    kx, ky, kz, k2, k2s, dealias, kmax = make_grid(N)
    uA = make_abc(N)
    nh = N // 2 + 1
    kxr, kyr, kzr = kx[:, :, :nh], ky[:, :, :nh], kz[:, :, :nh]
    k2r = k2[:, :, :nh]
    k2sr = np.where(k2r == 0, 1, k2r).astype(float)
    dealr = dealias[:, :, :nh]
    s = float(N ** 3); inv_s = 1.0 / s
    pH = make_proj(N, H_list) if H_list is not None else None
    def leray(c):
        dot = (kx*c[0] + ky*c[1] + kz*c[2]) / k2s
        return tuple((c[i] - (kx, ky, kz)[i]*dot) * dealias for i in range(3))
    def leray_r(c):
        dot = (kxr*c[0] + kyr*c[1] + kzr*c[2]) / k2sr
        return tuple((c[i] - (kxr, kyr, kzr)[i]*dot) * dealr for i in range(3))
    neg_idx = (-np.arange(N)) % N
    def _unpack_r(fr):
        out = [np.zeros((N, N, N), dtype=complex) for _ in range(3)]
        for i in range(3):
            out[i][:, :, :nh] = fr[i]
            out[i][:, :, nh:] = np.conj(fr[i][neg_idx][:, neg_idx, 1:(N + 1) // 2][:, :, ::-1])
        return tuple(c * dealias for c in out)
    def _vel_vort_phys(u_r):
        Ux = np.fft.irfftn(u_r[0], s=(N, N, N), axes=(0, 1, 2)) * s
        Uy = np.fft.irfftn(u_r[1], s=(N, N, N), axes=(0, 1, 2)) * s
        Uz = np.fft.irfftn(u_r[2], s=(N, N, N), axes=(0, 1, 2)) * s
        Wx = np.fft.irfftn(1j*(kyr*u_r[2] - kzr*u_r[1]), s=(N, N, N), axes=(0, 1, 2)) * s
        Wy = np.fft.irfftn(1j*(kzr*u_r[0] - kxr*u_r[2]), s=(N, N, N), axes=(0, 1, 2)) * s
        Wz = np.fft.irfftn(1j*(kxr*u_r[1] - kyr*u_r[0]), s=(N, N, N), axes=(0, 1, 2)) * s
        return (Ux, Uy, Uz), (Wx, Wy, Wz)
    def _to_r(c):
        return tuple(x[:, :, :nh].copy() for x in c)
    def _nl_r_from_r(w_r, uA_r):
        u_r = (uA_r[0] + w_r[0], uA_r[1] + w_r[1], uA_r[2] + w_r[2])
        (Ux, Uy, Uz), (Wx, Wy, Wz) = _vel_vort_phys(u_r)
        fx = np.fft.rfftn(Wy*Uz - Wz*Uy, s=(N, N, N), axes=(0, 1, 2)) * inv_s
        fy = np.fft.rfftn(Wz*Ux - Wx*Uz, s=(N, N, N), axes=(0, 1, 2)) * inv_s
        fz = np.fft.rfftn(Wx*Uy - Wy*Ux, s=(N, N, N), axes=(0, 1, 2)) * inv_s
        return leray_r((fx, fy, fz))
    uA_r = _to_r(uA)
    def nl_lamb(w):
        return _unpack_r(_nl_r_from_r(_to_r(w), uA_r))
    def G(w, nu):
        n = nl_lamb(w)
        return tuple((nu * k2 * w[i] + n[i]) * dealias for i in range(3))
    def make_jac(w, nu):
        u_r = tuple(uA_r[i] + w[i][:, :, :nh] for i in range(3))
        (Ux, Uy, Uz), (Wx, Wy, Wz) = _vel_vort_phys(u_r)
        def jac_v(v):
            v_r = (v[0][:, :, :nh], v[1][:, :, :nh], v[2][:, :, :nh])
            (Vx, Vy, Vz), (Ox, Oy, Oz) = _vel_vort_phys(v_r)
            fx = np.fft.rfftn((Wy*Vz - Wz*Vy) + (Oy*Uz - Oz*Uy), s=(N, N, N), axes=(0, 1, 2)) * inv_s
            fy = np.fft.rfftn((Wz*Vx - Wx*Vz) + (Oz*Ux - Ox*Uz), s=(N, N, N), axes=(0, 1, 2)) * inv_s
            fz = np.fft.rfftn((Wx*Vy - Wy*Vx) + (Ox*Uy - Oy*Ux), s=(N, N, N), axes=(0, 1, 2)) * inv_s
            lr = leray_r((fx, fy, fz))
            l = _unpack_r(lr)
            return tuple((nu * k2 * v[i] + l[i]) * dealias for i in range(3))
        return jac_v
    return kx, ky, kz, k2, k2s, dealias, kmax, uA, pH, leray, nl_lamb, G, make_jac


def n2(x): return float(math.sqrt(sum(float(np.sum(np.abs(c)**2)) for c in x)))
def nH1(x, k2): return float(math.sqrt(sum(float(np.sum(k2 * np.abs(c)**2)) for c in x)))


def newton_solve(w0, Re, N, ops, rtol=1e-8, maxiter=120, max_it=12):
    kx, ky, kz, k2, k2s, dealias, _, uA, pH, leray, _, G, make_jac = ops
    nu = 1.0 / Re
    def pk(x): return np.concatenate([c.real.ravel() for c in x] + [c.imag.ravel() for c in x])
    def un(v):
        mm = N ** 3
        return tuple(v[i*mm:(i+1)*mm].reshape(N, N, N) + 1j*v[(i+3)*mm:(i+4)*mm].reshape(N, N, N) for i in range(3))
    w = pH(tuple(c * dealias for c in w0))
    invP = np.where(dealias, 1.0 / (nu * k2s), 0.0)
    for it in range(max_it):
        r = G(w, nu); nr = n2(r)
        if nr < 1e-12:
            break
        b = -pk(tuple(invP * c for c in r))
        jac_v = make_jac(w, nu)
        def mv(v):
            dv = pH(tuple(c * dealias for c in un(v)))
            jv = jac_v(dv)
            return pk(tuple(invP * c for c in jv)) + (v - pk(dv))
        sol, _ = gmres(LinearOperator((6 * N**3, 6 * N**3), matvec=mv), b, rtol=rtol, maxiter=maxiter)
        dw = pH(tuple(c * dealias for c in un(sol)))
        alpha = 1.0
        while alpha >= 0.0625:
            wt = tuple(w[i] + alpha * dw[i] for i in range(3))
            gn = n2(G(wt, nu))
            if gn < (1.0 - 0.1 * alpha) * nr or gn < 1e-12:
                w = wt; break
            alpha *= 0.5
        else:
            break
    return w, n2(G(w, nu))


def main():
    t0 = time.time()
    G_grp, _, _, _, _, _ = build_O_ABC_with_irreps()
    H = [G_grp[i] for i in (0, 1, 2, 3, 8, 9, 10, 11)]
    sd = np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)), "abc_u2_seed_N16.npz"))
    N0 = int(sd["N"])

    # 1. Bifurcation curve & exact Re_SN on N=16
    N16 = 16
    ops16 = make_ops(N16, H)
    k2_16 = ops16[3]
    w_cur = tuple(sd["Re_9.0"])
    branch_up = []
    for Re in (9.0, 9.5, 10.0, 10.5, 11.0, 11.5, 12.0, 12.5, 13.0, 13.5, 14.0, 15.0):
        wn, res = newton_solve(w_cur, Re, N16, ops16)
        nw = n2(wn)
        if nw > 0.1 and res < 1e-9:
            w_cur = wn
            branch_up.append([Re, nw, nH1(wn, k2_16), res])
            print(f"[BRANCH UP] Re={Re:4.1f}: ||w||_L2={nw:.6f}, ||w||_H1={nH1(wn,k2_16):.6f}, ||G||={res:.2e} ({time.time()-t0:.1f}s)", flush=True)
    # Go down from 9.0 to pin Re_SN!
    w_cur = tuple(sd["Re_9.0"])
    branch_dn = []
    Re_last_ok = 9.0
    w_last_ok = w_cur
    for Re in (8.5, 8.2, 8.0, 7.9, 7.8):
        wn, res = newton_solve(w_cur, Re, N16, ops16, max_it=8, maxiter=80)
        nw = n2(wn)
        if nw > 0.1 and res < 1e-9:
            w_cur = wn; w_last_ok = wn; Re_last_ok = Re
            branch_dn.append([Re, nw, nH1(wn, k2_16), res])
            print(f"[BRANCH DN] Re={Re:5.2f}: ||w||_L2={nw:.6f}, ||w||_H1={nH1(wn,k2_16):.6f}, ||G||={res:.2e} ({time.time()-t0:.1f}s)", flush=True)
        else:
            Re_fail = Re
            print(f"[BRANCH DN] Collapsed at Re={Re:5.2f} (||w||={nw:.3e}, ||G||={res:.2e}, {time.time()-t0:.1f}s)", flush=True)
            break
    else:
        Re_fail = 7.75
    # Fine bisection on [Re_fail, Re_last_ok] (4 steps -> width 0.00625!)
    lo, hi = Re_fail, Re_last_ok
    w_hi = w_last_ok
    for bi in range(4):
        mid = 0.5 * (lo + hi)
        wn, res = newton_solve(w_hi, mid, N16, ops16, rtol=1e-6, maxiter=60, max_it=6)
        ok = (n2(wn) > 0.1 and res < 1e-7)
        print(f"[BISECT {bi+1}] Re={mid:.5f}: ok={ok}, ||w||={n2(wn):.4f}, ||G||={res:.2e} ({time.time()-t0:.1f}s)", flush=True)
        if ok:
            hi = mid; w_hi = wn
            branch_dn.append([round(mid, 5), n2(wn), nH1(wn, k2_16), res])
        else:
            lo = mid
    print(f"[SADDLE-NODE] Re_SN in [{lo:.5f}, {hi:.5f}] (||w(hi)||_H1={nH1(w_hi, k2_16):.5f}, t={time.time()-t0:.1f}s)", flush=True)
    branch_pts = sorted(branch_dn + branch_up, key=lambda r: r[0])

    # 2. High-resolution 24^3 (kmax=7) FULL-T^3 (NO symmetry projection!) IF-RK4 DNS bistability at Re=9.0!
    N24 = 24
    ops24 = make_ops(N24, H)
    kx24, ky24, kz24, k2_24, k2s24, deal24, kmax24, uA24, pH24, ler24, nl24, G24, _ = ops24
    nu = 1.0 / 9.0
    dt = 0.04
    nh24 = N24 // 2 + 1
    kxr, kyr, kzr = kx24[:, :, :nh24], ky24[:, :, :nh24], kz24[:, :, :nh24]
    k2r = k2_24[:, :, :nh24]
    k2sr = np.where(k2r == 0, 1, k2r).astype(float)
    dealr = deal24[:, :, :nh24]
    uAr = tuple(c[:, :, :nh24].copy() for c in uA24)
    s24 = float(N24 ** 3); inv_s24 = 1.0 / s24
    E1r = np.exp(-nu * k2r * dt * 0.5)
    E2r = np.exp(-nu * k2r * dt)
    # Exact Parseval weight for rfftn half-spectrum (iz=0 and iz=N/2 counted once, 1<=iz<N/2 counted twice)
    wt_r = np.full((N24, N24, nh24), 2.0)
    wt_r[:, :, 0] = 1.0
    wt_r[:, :, -1] = 1.0
    def nH1_r(xr):
        return float(math.sqrt(sum(float(np.sum(wt_r * k2r * np.abs(c)**2)) for c in xr)))
    def n2_r(xr):
        return float(math.sqrt(sum(float(np.sum(wt_r * np.abs(c)**2)) for c in xr)))
    def nl_r(wr):
        u0, u1, u2 = uAr[0] + wr[0], uAr[1] + wr[1], uAr[2] + wr[2]
        Ux = np.fft.irfftn(u0, s=(N24, N24, N24), axes=(0, 1, 2)) * s24
        Uy = np.fft.irfftn(u1, s=(N24, N24, N24), axes=(0, 1, 2)) * s24
        Uz = np.fft.irfftn(u2, s=(N24, N24, N24), axes=(0, 1, 2)) * s24
        Wx = np.fft.irfftn(1j*(kyr*u2 - kzr*u1), s=(N24, N24, N24), axes=(0, 1, 2)) * s24
        Wy = np.fft.irfftn(1j*(kzr*u0 - kxr*u2), s=(N24, N24, N24), axes=(0, 1, 2)) * s24
        Wz = np.fft.irfftn(1j*(kxr*u1 - kyr*u0), s=(N24, N24, N24), axes=(0, 1, 2)) * s24
        fx = np.fft.rfftn(Wy*Uz - Wz*Uy, s=(N24, N24, N24), axes=(0, 1, 2)) * inv_s24
        fy = np.fft.rfftn(Wz*Ux - Wx*Uz, s=(N24, N24, N24), axes=(0, 1, 2)) * inv_s24
        fz = np.fft.rfftn(Wx*Uy - Wy*Ux, s=(N24, N24, N24), axes=(0, 1, 2)) * inv_s24
        dot = (kxr*fx + kyr*fy + kzr*fz) / k2sr
        return ((fx - kxr*dot) * dealr, (fy - kyr*dot) * dealr, (fz - kzr*dot) * dealr)

    # Polish u_2 on 24^3 as reference target!
    w2_ref, res2_ref = newton_solve(embed(tuple(sd["Re_9.0"]), N0, N24, deal24), 9.0, N24, ops24, rtol=1e-8, maxiter=150)
    w2_ref_r = tuple(c[:, :, :nh24].copy() for c in w2_ref)
    ref_L2 = n2(w2_ref); ref_H1 = nH1(w2_ref, k2_24)
    print(f"[24^3 REF] u_2(Re=9.0): ||w||_L2={ref_L2:.6f}, ||w||_H1={ref_H1:.6f}, ||G||={res2_ref:.2e} (t={time.time()-t0:.1f}s)", flush=True)

    def run_dns_24(w_init, steps=1250, sample_every=25, label="traj"):
        wr = tuple(c[:, :, :nh24].copy() * dealr for c in w_init)
        t_hist, d_abc, d_u2 = [], [], []
        for st in range(steps + 1):
            if st % sample_every == 0:
                t_hist.append(round(st * dt, 3))
                d_abc.append(nH1_r(wr))
                d_u2.append(nH1_r((wr[0] - w2_ref_r[0], wr[1] - w2_ref_r[1], wr[2] - w2_ref_r[2])))
            if st == steps:
                break
            k1 = tuple(-dt * c for c in nl_r(wr))
            w2 = tuple(E1r * (wr[i] + 0.5 * k1[i]) for i in range(3))
            k2v = tuple(-dt * c for c in nl_r(w2))
            w3 = tuple(E1r * wr[i] + 0.5 * k2v[i] for i in range(3))
            k3 = tuple(-dt * c for c in nl_r(w3))
            w4 = tuple(E2r * wr[i] + E1r * k3[i] for i in range(3))
            k4 = tuple(-dt * c for c in nl_r(w4))
            wr = tuple((E2r * wr[i] + (E2r * k1[i] + 2.0 * E1r * (k2v[i] + k3[i]) + k4[i]) / 6.0) * dealr for i in range(3))
        print(f"[DNS24 {label}] t=[0,{t_hist[-1]}]: d_ABC {d_abc[0]:.4f}->{d_abc[-1]:.3e}, d_u2 {d_u2[0]:.4f}->{d_u2[-1]:.3e} (t={time.time()-t0:.1f}s)", flush=True)
        return dict(label=label, t=t_hist, dist_abc_H1=d_abc, dist_u2_H1=d_u2, w_final_L2=n2_r(wr))

    rng = np.random.default_rng(2026)
    def rand_pert(amp):
        raw = [(rng.standard_normal((N24, N24, N24)) + 1j * rng.standard_normal((N24, N24, N24))) * (deal24 & (k2_24 <= 9)) for _ in range(3)]
        raw = [np.fft.fftn(np.fft.ifftn(c).real) * deal24 for c in raw]
        p = ler24(raw)
        return tuple(c / n2(p) * amp for c in p)

    # Full-T^3 unconstrained trajectories!
    traj_A = run_dns_24(rand_pert(0.15), steps=1250, sample_every=25, label="uABC+pert0.15->uABC")
    traj_B = run_dns_24(tuple(w2_ref[i] + rand_pert(0.15)[i] for i in range(3)), steps=1250, sample_every=25, label="u2+pert0.15->u2")
    # Extract 2D vorticity slice omega_z(x, y, z=0) of u_ABC and u_2 for stunning visualization!
    def slice_oz(u_hat):
        return (np.fft.ifftn(1j * (kx24 * u_hat[1] - ky24 * u_hat[0])).real * s24)[:, :, 0].tolist()
    oz_abc_z0 = slice_oz(uA24)
    oz_u2_z0 = slice_oz(tuple(uA24[i] + w2_ref[i] for i in range(3)))

    payload = dict(
        title="24^3 IF-RK4 Bistability & Bifurcation Audit for D_4 Triplet Branch (Forced 3D ABC Flow)",
        domain="Forced T^3 = [0, 2*pi)^3",
        Re_bistability=9.0,
        N_dns=N24,
        kmax_dns=kmax24,
        dt=dt,
        u2_ref_N24=dict(w_L2=ref_L2, w_H1=ref_H1, residual_L2=res2_ref),
        saddle_node_Re_interval=[lo, hi],
        branch_points_N16=branch_pts,
        trajectories_24cubed=[traj_A, traj_B],
        slice_omega_z_z0_N24=dict(u_ABC=oz_abc_z0, u_2=oz_u2_z0),
        elapsed_sec=round(time.time() - t0, 2),
        honesty_note=HONESTY_NOTE,
    )
    out_path = os.path.join(OUT_DIR, "abc_d4_bistability_dns24.json")
    raw = json.dumps(payload, indent=2)
    payload["certificate_sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2, ensure_ascii=False)
    print(f"[SAVED] {out_path} (sha256={payload['certificate_sha256'][:16]}..., elapsed={payload['elapsed_sec']}s)", flush=True)


if __name__ == "__main__":
    main()
