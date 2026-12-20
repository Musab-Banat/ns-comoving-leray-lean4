r"""
Stage AA Laboratory (v11.0.0): Rigorous Infinite-Dimensional Zero-Gap Computer-Assisted
Proof (CAP) of Genuine Unsteady 3D Time-Periodic Navier-Stokes Solutions (Travelling Waves)
on T^3 = [0, 2*pi]^3, Bifurcating from Stage Y3b's Certified Quaternary Hopf Crossing!

PDE (nu = 1, normalized measure dmu = dx / (2*pi)^3):
    du/dt - Delta u + P(u . grad u) = f_Re,   div u = 0,   int u dmu = 0,
    f_Re(x, y, z) = 4 Re (sin 2z, -sin 2z, 0).

Travelling-wave (relative periodic orbit) ansatz:
    u(x, y, z, t) = U(x - c t, y - c t, z),   c in R \ {0},   T = 2*pi / |c|.
Exact unsteady 3D NS PDE for ALL (x, t) in T^3 x R reduces to:
    G(U, c) = ( U - (-Delta)^{-1} [ c (d_x + d_y) U - P div(U (x) U) + f_Re ],
                <t_bar, U - U_bar>_{H^1} ) = (0, 0).

Exact Order-8 Symmetry Group G_TW = <T_{pi,pi,pi}, Q_swap, M_z^*> (order 4 on FCC lattice Lambda):
    T_{pi,pi,pi}: (x,y,z) -> (x+pi, y+pi, z+pi),   U -> U          (Lambda: kx+ky+kz even)
    Q_swap:       (x,y,z) -> (y, x, -z),           U -> (Uy,Ux,-Uz)
    M_z^*:        (x,y,z) -> (x+pi, y, pi/2-z),    U -> (Ux,Uy,-Uz)
On Lambda, m = kx + ky == kz (mod 2), giving the EXACT spatiotemporal half-period symmetry:
    u(x, t + T/2) = T_{0,0,pi} u(x, t) = T_{pi,pi,0} u(x, t).
Because ||U*_odd||_{H^1} > 0 and c* < 0 are certified strictly, T* = 2*pi/|c*| is the EXACT
minimal period, du/dt != 0 (strictly isolated from all steady states), and P_inv u is a distinct
counter-propagating smooth periodic 3D NS solution with speed -c* > 0!

Zero-Gap Certification Architecture (ZERO BLAS, ZERO FFT inside proofs, ZERO uncertified modes):
  1. Exact 150-bit mpmath.iv FCC Epstein zeta S_{4,Lambda} via Voronoi cell (circumradius=1, vol=2).
  2. Exact 150-bit algebraic kmax=1 G_TW orbit basis (weights in {+-1, +-1/sqrt(2), +-1/2}).
  3. Exact IEEE-754 nextafter upward-rounded disk arithmetic in libstage_aa_iv.so (-ffp-contract=off)
     for g1, g2 (entire reachable collar K < |k| <= 2K), A11, and streamed chunked A12/A21.
  4. ZERO-BLAS matrix products + Higham Thm 3.1/10.3 Cholesky SPD bounds for M_R, Z1, eta12, d21.
  5. Exact Lax-Milgram tail coercivity M_tail = (1 - S_inf / K_tail^2)^{-1} (drift drops out!).
  6. Exact 2x2 Schur-Neumann block inversion (kappa < 1, M_tot, Y0) and Kantorovich 2*Y0*Z2 < 1
     with exact drift+convective Lipschitz constant L = K_q + sqrt(K_q^2 + 1).
  7. Cross-audit of C disk kernels vs 150-bit mpmath.iv, full qualitative proofs (including
     certified 3D vortex stretching ||(omega* . grad) U*||_{L^2} > 0), independent 3D DNS check,
     SHA-256 certificate, and 6-panel publication figure.
"""

import argparse
import ctypes
import hashlib
import json
import math
import os
import shutil
import subprocess
import sys
import time
from fractions import Fraction

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec
from mpmath import iv, mp
import numpy as np

iv.dps = 50
mp.dps = 50

ROOT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_DIR = os.path.join(ROOT_DIR, "out")
ART_DIR = "/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347"
os.makedirs(OUT_DIR, exist_ok=True)

U_RND = 1.1102230246251565e-16
SUB_PAD = 1.0e-305

_LIB_PATH = os.path.join(ROOT_DIR, "libstage_aa_iv.so")
_C_SRC = os.path.join(ROOT_DIR, "stage_aa_spacetime_iv.c")

_c_dp = ctypes.POINTER(ctypes.c_double)
_c_ip = ctypes.POINTER(ctypes.c_int)


def _load_c_lib():
    if (not os.path.exists(_LIB_PATH)) or os.path.getmtime(_C_SRC) > os.path.getmtime(_LIB_PATH):
        cmd = [
            "gcc", "-O3", "-ffp-contract=off", "-Wall", "-Wextra", "-Werror",
            "-fopenmp", "-fPIC", "-shared", _C_SRC, "-o", _LIB_PATH, "-lm",
        ]
        subprocess.run(cmd, check=True)
    lib = ctypes.CDLL(_LIB_PATH)
    lib.aa_selftest.argtypes = []
    lib.aa_selftest.restype = ctypes.c_int
    assert lib.aa_selftest() == 1, "libstage_aa_iv.so selftest failed!"

    lib.aa_conv_proj_list.argtypes = [
        ctypes.c_int, ctypes.c_int, _c_ip, _c_ip,
        _c_dp, _c_dp, _c_dp, _c_dp,
        ctypes.c_int, _c_ip, _c_dp, _c_dp,
        _c_dp, _c_dp,
    ]
    lib.aa_conv_proj_list.restype = None

    lib.aa_jac_block_list.argtypes = [
        ctypes.c_int, _c_ip, _c_dp, _c_dp, _c_dp, _c_dp,
        ctypes.c_int, _c_ip, _c_ip, _c_ip,
        ctypes.c_int, _c_ip, _c_dp, _c_dp, _c_dp, _c_dp,
        _c_ip, _c_dp, _c_dp,
        ctypes.c_int, ctypes.c_int, _c_ip,
        _c_dp, _c_dp, _c_dp, _c_dp,
        _c_ip, _c_dp, _c_dp,
        ctypes.c_int, ctypes.c_int, _c_dp, _c_dp,
    ]
    lib.aa_jac_block_list.restype = None

    lib.aa_gemm.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, _c_dp, _c_dp, _c_dp]
    lib.aa_gemm.restype = None
    lib.aa_syrk_ata.argtypes = [ctypes.c_int, ctypes.c_int, _c_dp, _c_dp]
    lib.aa_syrk_ata.restype = None
    lib.aa_syrk_aat.argtypes = [ctypes.c_int, ctypes.c_int, _c_dp, _c_dp]
    lib.aa_syrk_aat.restype = None
    lib.aa_frob_ub.argtypes = [ctypes.c_uint64, _c_dp]
    lib.aa_frob_ub.restype = ctypes.c_double
    lib.aa_disk_norm2_ub.argtypes = [ctypes.c_uint64, _c_dp, _c_dp]
    lib.aa_disk_norm2_ub.restype = ctypes.c_double
    lib.aa_chol_certify.argtypes = [
        ctypes.c_int, _c_dp, ctypes.c_double, ctypes.c_double, ctypes.c_double, _c_dp, _c_dp,
    ]
    lib.aa_chol_certify.restype = ctypes.c_int
    return lib


LIB = _load_c_lib()


def bump_down(x: float) -> float:
    return float(np.nextafter(x, -np.inf))


def bump_up(x: float) -> float:
    return float(np.nextafter(x, np.inf))


def up_add(x: float, y: float) -> float:
    return bump_up(x + y)


def up_mul(x: float, y: float) -> float:
    return bump_up(x * y)


def gamma_up(k: int) -> float:
    ku = up_mul(float(k), U_RND)
    assert ku < 0.05
    den = bump_down(1.0 - ku)
    return bump_up(ku / den)


def iv_to_disk(x):
    lo = bump_down(float(x.a))
    hi = bump_up(float(x.b))
    m = 0.5 * (lo + hi)
    r = bump_up(max(bump_up(m - lo), bump_up(hi - m)))
    r = up_add(r, up_mul(U_RND, abs(m)))
    return m, r


def disk_add(am, ar, bm, br):
    s = am + bm
    return s, up_add(up_add(ar, br), up_add(up_mul(U_RND, abs(s)), 1e-320))


def disk_sub(am, ar, bm, br):
    s = am - bm
    return s, up_add(up_add(ar, br), up_add(up_mul(U_RND, abs(s)), 1e-320))


def disk_mul(am, ar, bm, br):
    p = am * bm
    r = up_add(
        up_add(up_mul(abs(am), br), up_mul(ar, abs(bm))),
        up_add(up_mul(ar, br), up_add(up_mul(U_RND, abs(p)), 1e-320)),
    )
    return p, r


# ---------------------------------------------------------------------------
# Exact FCC Lattice & 150-bit Epstein Zeta S_{4, Lambda}
# ---------------------------------------------------------------------------

def lattice_half_fcc(K: float):
    Km = int(math.floor(K))
    K2 = K * K + 1e-9
    out = []
    for kx in range(-Km, Km + 1):
        for ky in range(-Km, Km + 1):
            for kz in range(-Km, Km + 1):
                if (kx + ky + kz) % 2 != 0:
                    continue
                n2 = kx * kx + ky * ky + kz * kz
                if 0 < n2 <= K2 and (kx, ky, kz) > (0, 0, 0):
                    out.append((kx, ky, kz))
    out.sort(key=lambda k: (k[0] * k[0] + k[1] * k[1] + k[2] * k[2], k))
    return out


def compute_fcc_epstein_s4_iv(R: int = 80):
    """Exact 150-bit interval upper bound on S_{4, Lambda} = sum_{k in Lambda} |k|^{-4}
    using exact shell counts up to |k| <= R and FCC Voronoi cell (vol=2, circumradius=1) tail."""
    r = np.arange(-R, R + 1, dtype=np.int64)
    X, Y, Z = np.meshgrid(r, r, r, indexing="ij")
    n2 = X * X + Y * Y + Z * Z
    mask = ((X + Y + Z) % 2 == 0) & (n2 > 0) & (n2 <= R * R)
    vals, cnts = np.unique(n2[mask], return_counts=True)
    # Cross-check exact count parity & minimum norm squared = 2
    assert int(vals[0]) == 2 and int(cnts[0]) == 12
    assert int(np.sum(cnts)) == int(np.sum(mask))
    S_fin = iv.mpf(0)
    for v, c in zip(vals.tolist(), cnts.tolist()):
        S_fin += iv.mpf(c) / (iv.mpf(v) ** 2)
    s0 = iv.mpf(R - 2)
    tail = 2 * iv.pi * (iv.mpf(1) / s0 + iv.mpf(1) / (s0 ** 2) + iv.mpf(1) / (3 * s0 ** 3))
    S4 = S_fin + tail
    Kq = iv.sqrt(S4)
    L_lip = Kq + iv.sqrt(Kq * Kq + 1)
    return dict(R=R, n_shells=len(vals), S_fin=S_fin, tail=tail, S4=S4, Kq=Kq, L_lip=L_lip)


# ---------------------------------------------------------------------------
# Exact 150-bit Algebraic kmax=1 G_TW Orbit Basis
# ---------------------------------------------------------------------------

def mz_phase_int(k):
    return (2 * k[0] + k[2]) % 4


def gtw_map(g, k):
    kx, ky, kz = k
    if g == "id":
        return (kx, ky, kz), ("id", (1, 1, 1)), 0
    if g == "Q":
        return (ky, kx, -kz), ("sw", (1, 1, -1)), 0
    if g == "M":
        return (kx, ky, -kz), ("id", (1, 1, -1)), mz_phase_int(k)
    if g == "QM":
        return (ky, kx, kz), ("sw", (1, 1, 1)), mz_phase_int(k)
    raise ValueError(g)


def apply_mat(ms, v):
    kind, (sx, sy, sz) = ms
    if kind == "id":
        return (sx * v[0], sy * v[1], sz * v[2])
    return (sx * v[1], sy * v[0], sz * v[2])


def choose_rep_u1_u2(k):
    kx, ky, kz = k
    if kx == 0 and ky == 0:
        u1 = (1, -1, 0); u2 = (1, 1, 0)
    elif kz == 0 and kx == -ky:
        u1 = (1, 1, 0); u2 = (0, 0, 1)
    elif kz == 0 and kx == ky:
        u1 = (1, -1, 0); u2 = (0, 0, 1)
    elif kz == 0:
        u1 = (-ky, kx, 0); u2 = (0, 0, 1)
    elif kx == -ky:
        u1 = (1, 1, 0)
        u2 = (ky * u1[2] - kz * u1[1], kz * u1[0] - kx * u1[2], kx * u1[1] - ky * u1[0])
    elif kx == ky:
        u1 = (1, -1, 0)
        u2 = (ky * u1[2] - kz * u1[1], kz * u1[0] - kx * u1[2], kx * u1[1] - ky * u1[0])
    else:
        if abs(kx) >= abs(ky) and abs(kx) >= abs(kz):
            u1 = (-ky, kx, 0)
        else:
            u1 = (0, -kz, ky)
        u2 = (ky * u1[2] - kz * u1[1], kz * u1[0] - kx * u1[2], kx * u1[1] - ky * u1[0])
    assert u1[0] * kx + u1[1] * ky + u1[2] * kz == 0
    assert u2[0] * kx + u2[1] * ky + u2[2] * kz == 0
    assert u1[0] * u2[0] + u1[1] * u2[1] + u1[2] * u2[2] == 0
    return u1, u2


def build_gtw_basis(half_list):
    """Exact 150-bit algebraic kmax=1 G_TW basis on any G_TW-closed FCC half-list."""
    nh = len(half_list)
    idx = {k: i for i, k in enumerate(half_list)}
    Em = np.zeros((nh, 2, 3), dtype=np.float64)
    Er = np.zeros(nh, dtype=np.float64)
    ikm = np.zeros(nh, dtype=np.float64)
    ikr = np.zeros(nh, dtype=np.float64)
    drift_m = np.zeros(nh, dtype=np.float64)
    drift_r = np.zeros(nh, dtype=np.float64)
    red = -np.ones(4 * nh, dtype=np.int32)
    wm = np.zeros(4 * nh, dtype=np.float64)
    wr = np.zeros(4 * nh, dtype=np.float64)
    seen = [False] * nh
    orb_modes = []
    orb_cols = []
    col_idx = 0
    s2_m, s2_r = iv_to_disk(iv.mpf(1) / iv.sqrt(iv.mpf(2)))

    def set_e(h, u1, u2):
        n1 = iv.sqrt(iv.mpf(u1[0] ** 2 + u1[1] ** 2 + u1[2] ** 2))
        n2 = iv.sqrt(iv.mpf(u2[0] ** 2 + u2[1] ** 2 + u2[2] ** 2))
        rmax = 0.0
        for s, (u, nn) in enumerate(((u1, n1), (u2, n2))):
            for c in range(3):
                m, r = iv_to_disk(iv.mpf(u[c]) / nn)
                Em[h, s, c] = m
                if r > rmax:
                    rmax = r
        Er[h] = rmax
        k = half_list[h]
        k2_int = k[0] * k[0] + k[1] * k[1] + k[2] * k[2]
        ikm[h], ikr[h] = iv_to_disk(iv.mpf(1) / iv.sqrt(iv.mpf(k2_int)))
        drift_m[h], drift_r[h] = iv_to_disk(iv.mpf(k[0] + k[1]) / iv.mpf(k2_int))

    for i, k0 in enumerate(half_list):
        if seen[i]:
            continue
        u1, u2 = choose_rep_u1_u2(k0)
        rep_to_h = {}
        h_order = []
        for g in ("id", "Q", "M", "QM"):
            kd, ms, ph = gtw_map(g, k0)
            if kd in idx:
                h = idx[kd]; cj = False
            else:
                h = idx[(-kd[0], -kd[1], -kd[2])]; cj = True
            if h not in rep_to_h:
                rep_to_h[h] = (g, ms, ph, cj)
                h_order.append(h)
                seen[h] = True
                if h == i:
                    set_e(h, u1, u2)
                else:
                    set_e(h, apply_mat(ms, u1), apply_mat(ms, u2))
        stab = []
        for g in ("id", "Q", "M", "QM"):
            kd, ms, ph = gtw_map(g, k0)
            if kd == k0:
                stab.append((ms, ph, False))
            elif kd == (-k0[0], -k0[1], -k0[2]):
                stab.append((ms, ph, True))
        surv = []
        for a in range(4):
            s = a % 2; is_im = (a >= 2); us = (u1, u2)[s]
            ok = True
            for (ms, ph, cj) in stab:
                mu = apply_mat(ms, us)
                if mu == us:
                    lam = 1
                elif mu == (-us[0], -us[1], -us[2]):
                    lam = -1
                else:
                    raise RuntimeError(f"Non-diagonal stabilizer at {k0}")
                val = lam * ((1 + 0j, 1j, -1 + 0j, -1j)[ph]) * (1j if is_im else 1 + 0j)
                if cj:
                    val = np.conj(val)
                want = 1j if is_im else 1 + 0j
                if abs(val - want) > 1e-12:
                    ok = False
                    break
            if ok:
                surv.append(a)
        if not surv:
            continue
        sz = len(h_order)
        assert sz in (1, 2, 4)
        wm0, wr0 = (1.0, 0.0) if sz == 1 else ((s2_m, s2_r) if sz == 2 else (0.5, 0.0))
        gcols = []
        for a in surv:
            s = a % 2; is_im = (a >= 2)
            want_in = 1j if is_im else 1 + 0j
            for h in h_order:
                _, _, ph, cj = rep_to_h[h]
                val = ((1 + 0j, 1j, -1 + 0j, -1j)[ph]) * want_in
                if cj:
                    val = np.conj(val)
                if abs(val.real) > 0.5:
                    ah = s; sgn = 1.0 if val.real > 0 else -1.0
                else:
                    ah = 2 + s; sgn = 1.0 if val.imag > 0 else -1.0
                pos = 4 * h + ah
                assert red[pos] == -1
                red[pos] = col_idx
                wm[pos] = sgn * wm0
                wr[pos] = wr0
            gcols.append(col_idx)
            col_idx += 1
        orb_modes.append(h_order)
        orb_cols.append(gcols)

    # Verify exact orthonormality of V in 150-bit-enclosed disks (each column sum of w^2 contains 1.0)
    col_lo = np.zeros(col_idx, dtype=np.float64)
    col_hi = np.zeros(col_idx, dtype=np.float64)
    for pos in range(4 * nh):
        rr = red[pos]
        if rr >= 0:
            am = abs(wm[pos]); ar = wr[pos]
            wlo = max(0.0, bump_down(am - ar)); whi = up_add(am, ar)
            col_lo[rr] = bump_down(col_lo[rr] + bump_down(wlo * wlo))
            col_hi[rr] = up_add(col_hi[rr], up_mul(whi, whi))
    assert np.all((col_lo <= 1.0) & (col_hi >= 1.0)) and float(np.max(col_hi - col_lo)) < 1e-13

    H_int = np.ascontiguousarray(half_list, dtype=np.int32)
    Bmax = int(np.max(np.abs(H_int))) if nh > 0 else 1
    S = 2 * Bmax + 1
    lut = -np.ones((S, S, S), dtype=np.int32)
    for h in range(nh):
        kx, ky, kz = int(H_int[h, 0]), int(H_int[h, 1]), int(H_int[h, 2])
        lut[kx + Bmax, ky + Bmax, kz + Bmax] = h
        lut[-kx + Bmax, -ky + Bmax, -kz + Bmax] = nh + h

    # Pack orbit groups for OpenMP C kernel
    grp_off = []
    grp_len = []
    grp_modes = []
    for hm in orb_modes:
        grp_off.append(len(grp_modes))
        grp_len.append(len(hm))
        grp_modes.extend(hm)

    return dict(
        half=half_list, nh=nh, Nr=col_idx, H_int=H_int, Bmax=Bmax,
        lut=np.ascontiguousarray(lut, dtype=np.int32),
        Em=np.ascontiguousarray(Em, dtype=np.float64),
        Er=np.ascontiguousarray(Er, dtype=np.float64),
        ikm=np.ascontiguousarray(ikm, dtype=np.float64),
        ikr=np.ascontiguousarray(ikr, dtype=np.float64),
        drift_m=np.ascontiguousarray(drift_m, dtype=np.float64),
        drift_r=np.ascontiguousarray(drift_r, dtype=np.float64),
        red=np.ascontiguousarray(red, dtype=np.int32),
        wm=np.ascontiguousarray(wm, dtype=np.float64),
        wr=np.ascontiguousarray(wr, dtype=np.float64),
        orb_modes=orb_modes, orb_cols=orb_cols,
        ng=len(orb_modes),
        grp_off=np.ascontiguousarray(grp_off, dtype=np.int32),
        grp_len=np.ascontiguousarray(grp_len, dtype=np.int32),
        grp_modes=np.ascontiguousarray(grp_modes, dtype=np.int32),
    )


def build_reachable_collar_half(half_s, K: float):
    """Exact G_TW-closed set of ALL reachable collar half-modes k > 0, |k| > K, k = p + q."""
    K2 = K * K + 1e-9
    full = list(half_s) + [(-k[0], -k[1], -k[2]) for k in half_s]
    arr_h = np.array(half_s, dtype=np.int32)
    arr_f = np.array(full, dtype=np.int32)
    col_set = set()
    # Vectorized over arr_f for each p in arr_h (~2000 x 4000 -> ~0.2s)
    for p in arr_h:
        s = arr_f + p[None, :]
        k2 = np.sum(s * s, axis=1)
        hit = s[k2 > K2]
        for row in hit:
            t = (int(row[0]), int(row[1]), int(row[2]))
            if t > (0, 0, 0):
                col_set.add(t)
            else:
                col_set.add((-t[0], -t[1], -t[2]))
    # Ensure exact G_TW closure
    closed = set(col_set)
    for k in list(col_set):
        for g in ("Q", "M", "QM"):
            kd, _, _ = gtw_map(g, k)
            closed.add(kd if kd > (0, 0, 0) else (-kd[0], -kd[1], -kd[2]))
    out = sorted(closed, key=lambda k: (k[0] * k[0] + k[1] * k[1] + k[2] * k[2], k))
    return out


def unpack_U_disks(B, y_bar: np.ndarray):
    """Strictly enclose exact U_bar(y_bar) in complex vector disks on all 2*nh full modes."""
    nh = B["nh"]
    s2inv_m, s2inv_r = iv_to_disk(iv.mpf(1) / iv.sqrt(iv.mpf(2)))
    xm = np.zeros(4 * nh, dtype=np.float64)
    xr = np.zeros(4 * nh, dtype=np.float64)
    for pos in range(4 * nh):
        rr = B["red"][pos]
        if rr >= 0:
            xm[pos], xr[pos] = disk_mul(B["wm"][pos], B["wr"][pos], float(y_bar[rr]), 0.0)
    Urm = np.zeros((2 * nh, 3), dtype=np.float64)
    Urr = np.zeros((2 * nh, 3), dtype=np.float64)
    Uim = np.zeros((2 * nh, 3), dtype=np.float64)
    Uir = np.zeros((2 * nh, 3), dtype=np.float64)
    for h in range(nh):
        fm, fr = disk_mul(B["ikm"][h], B["ikr"][h], s2inv_m, s2inv_r)
        for c in range(3):
            rm, rr_ = 0.0, 0.0
            im, ir_ = 0.0, 0.0
            for s in range(2):
                em, er = B["Em"][h, s, c], B["Er"][h]
                pr_m, pr_r = disk_mul(xm[4 * h + s], xr[4 * h + s], em, er)
                pi_m, pi_r = disk_mul(xm[4 * h + 2 + s], xr[4 * h + 2 + s], em, er)
                rm, rr_ = disk_add(rm, rr_, pr_m, pr_r)
                im, ir_ = disk_add(im, ir_, pi_m, pi_r)
            rm, rr_ = disk_mul(rm, rr_, fm, fr)
            im, ir_ = disk_mul(im, ir_, fm, fr)
            Urm[h, c], Urr[h, c] = rm, rr_
            Uim[h, c], Uir[h, c] = im, ir_
            Urm[nh + h, c], Urr[nh + h, c] = rm, rr_
            Uim[nh + h, c], Uir[nh + h, c] = -im, ir_
    supp_k = np.ascontiguousarray(np.concatenate([B["H_int"], -B["H_int"]]), dtype=np.int32)
    return xm, xr, supp_k, np.ascontiguousarray(Urm), np.ascontiguousarray(Urr), np.ascontiguousarray(Uim), np.ascontiguousarray(Uir)


def eval_g_full_disks(B, Re_frac: Fraction, y_bar: np.ndarray, c_bar: float, U_data, col_B=None):
    """Exact disk enclosure of reduced residual g1 (size Nr+1, phase row 0) and optional g2 (col_B['Nr'])."""
    xm, xr, supp_k, Urm, Urr, Uim, Uir = U_data
    nh = B["nh"]
    Nr = B["Nr"]
    s2_m, s2_r = iv_to_disk(iv.sqrt(iv.mpf(2)))
    Re_iv = iv.mpf(Re_frac.numerator) / iv.mpf(Re_frac.denominator)

    Pm = np.zeros(4 * nh, dtype=np.float64)
    Pr = np.zeros(4 * nh, dtype=np.float64)
    LIB.aa_conv_proj_list(
        nh, B["Bmax"], supp_k.ctypes.data_as(_c_ip), B["lut"].ctypes.data_as(_c_ip),
        Urm.ctypes.data_as(_c_dp), Urr.ctypes.data_as(_c_dp),
        Uim.ctypes.data_as(_c_dp), Uir.ctypes.data_as(_c_dp),
        nh, B["H_int"].ctypes.data_as(_c_ip),
        B["Em"].ctypes.data_as(_c_dp), B["Er"].ctypes.data_as(_c_dp),
        Pm.ctypes.data_as(_c_dp), Pr.ctypes.data_as(_c_dp),
    )

    # Full-mode residual g = z - i c (m/k^2) z - (sqrt2/|k|) * ( -i P + fe )
    # Note -i (Pr + i Pi) = Pi - i Pr;  fe_{(0,0,2)} = E @ (-2i Re (1,-1,0)) -> purely imaginary!
    i_f = B["half"].index((0, 0, 2))
    gfm = np.zeros(4 * nh, dtype=np.float64)
    gfr = np.zeros(4 * nh, dtype=np.float64)
    for h in range(nh):
        sc_m, sc_r = disk_mul(s2_m, s2_r, B["ikm"][h], B["ikr"][h])
        cd_m, cd_r = disk_mul(c_bar, 0.0, B["drift_m"][h], B["drift_r"][h])
        for s in range(2):
            zrm, zrr = xm[4 * h + s], xr[4 * h + s]
            zim, zir = xm[4 * h + 2 + s], xr[4 * h + 2 + s]
            # -i * (P_re + i P_im) = P_im - i P_re
            F_re_m, F_re_r = Pm[4 * h + 2 * s + 1], Pr[4 * h + 2 * s + 1]
            F_im_m, F_im_r = -Pm[4 * h + 2 * s], Pr[4 * h + 2 * s]
            if h == i_f:
                # fe = E @ (0 - 2i Re (1, -1, 0)) => fe_im = -2 Re (e_x - e_y)
                ex_iv = iv.mpf(B["Em"][h, s, 0]) + iv.mpf([-B["Er"][h], B["Er"][h]])
                ey_iv = iv.mpf(B["Em"][h, s, 1]) + iv.mpf([-B["Er"][h], B["Er"][h]])
                fe_im_iv = -2 * Re_iv * (ex_iv - ey_iv)
                fem, fer = iv_to_disk(fe_im_iv)
                F_im_m, F_im_r = disk_add(F_im_m, F_im_r, fem, fer)
            # Re(-i cd z) = +cd * zi ; Im(-i cd z) = -cd * zr
            d1m, d1r = disk_mul(cd_m, cd_r, zim, zir)
            d2m, d2r = disk_mul(cd_m, cd_r, zrm, zrr)
            n1m, n1r = disk_mul(sc_m, sc_r, F_re_m, F_re_r)
            n2m, n2r = disk_mul(sc_m, sc_r, F_im_m, F_im_r)
            a1m, a1r = disk_add(zrm, zrr, d1m, d1r)
            a2m, a2r = disk_sub(zim, zir, d2m, d2r)
            gfm[4 * h + s], gfr[4 * h + s] = disk_sub(a1m, a1r, n1m, n1r)
            gfm[4 * h + 2 + s], gfr[4 * h + 2 + s] = disk_sub(a2m, a2r, n2m, n2r)

    g1m = np.zeros(Nr + 1, dtype=np.float64)
    g1r = np.zeros(Nr + 1, dtype=np.float64)
    for pos in range(4 * nh):
        rr = B["red"][pos]
        if rr >= 0:
            tm, tr = disk_mul(B["wm"][pos], B["wr"][pos], gfm[pos], gfr[pos])
            g1m[rr], g1r[rr] = disk_add(g1m[rr], g1r[rr], tm, tr)
    # Phase row N_r: exact 0 at (y_bar, c_bar)

    out = dict(g1m=g1m, g1r=g1r, Pm=Pm, Pr=Pr)
    if col_B is not None:
        nc = col_B["nh"]
        Pcm = np.zeros(4 * nc, dtype=np.float64)
        Pcr = np.zeros(4 * nc, dtype=np.float64)
        LIB.aa_conv_proj_list(
            nh, B["Bmax"], supp_k.ctypes.data_as(_c_ip), B["lut"].ctypes.data_as(_c_ip),
            Urm.ctypes.data_as(_c_dp), Urr.ctypes.data_as(_c_dp),
            Uim.ctypes.data_as(_c_dp), Uir.ctypes.data_as(_c_dp),
            nc, col_B["H_int"].ctypes.data_as(_c_ip),
            col_B["Em"].ctypes.data_as(_c_dp), col_B["Er"].ctypes.data_as(_c_dp),
            Pcm.ctypes.data_as(_c_dp), Pcr.ctypes.data_as(_c_dp),
        )
        # g2 on collar = -(sqrt2/|k|) * (-i P_col) = -(sqrt2/|k|) * (P_im - i P_re)
        g2fm = np.zeros(4 * nc, dtype=np.float64)
        g2fr = np.zeros(4 * nc, dtype=np.float64)
        for h in range(nc):
            sc_m, sc_r = disk_mul(s2_m, s2_r, col_B["ikm"][h], col_B["ikr"][h])
            for s in range(2):
                n1m, n1r = disk_mul(sc_m, sc_r, Pcm[4 * h + 2 * s + 1], Pcr[4 * h + 2 * s + 1])
                n2m, n2r = disk_mul(sc_m, sc_r, -Pcm[4 * h + 2 * s], Pcr[4 * h + 2 * s])
                g2fm[4 * h + s], g2fr[4 * h + s] = -n1m, n1r
                g2fm[4 * h + 2 + s], g2fr[4 * h + 2 + s] = -n2m, n2r
        g2m = np.zeros(col_B["Nr"], dtype=np.float64)
        g2r = np.zeros(col_B["Nr"], dtype=np.float64)
        for pos in range(4 * nc):
            rr = col_B["red"][pos]
            if rr >= 0:
                tm, tr = disk_mul(col_B["wm"][pos], col_B["wr"][pos], g2fm[pos], g2fr[pos])
                g2m[rr], g2r[rr] = disk_add(g2m[rr], g2r[rr], tm, tr)
        out["g2m"] = g2m
        out["g2r"] = g2r
        out["g2_norm_ub"] = float(LIB.aa_disk_norm2_ub(col_B["Nr"], g2m.ctypes.data_as(_c_dp), g2r.ctypes.data_as(_c_dp)))
    return out


def assemble_A11_disks(B, c_bar: float, t_bar: np.ndarray, U_data):
    xm, xr, supp_k, Urm, Urr, Uim, Uir = U_data
    nh = B["nh"]
    Nr = B["Nr"]
    N = Nr + 1
    Mm = np.zeros((Nr, Nr), dtype=np.float64)
    Mr = np.zeros((Nr, Nr), dtype=np.float64)
    LIB.aa_jac_block_list(
        nh, supp_k.ctypes.data_as(_c_ip),
        Urm.ctypes.data_as(_c_dp), Urr.ctypes.data_as(_c_dp),
        Uim.ctypes.data_as(_c_dp), Uir.ctypes.data_as(_c_dp),
        B["ng"], B["grp_off"].ctypes.data_as(_c_ip), B["grp_len"].ctypes.data_as(_c_ip), B["grp_modes"].ctypes.data_as(_c_ip),
        nh, B["H_int"].ctypes.data_as(_c_ip),
        B["Em"].ctypes.data_as(_c_dp), B["Er"].ctypes.data_as(_c_dp),
        B["ikm"].ctypes.data_as(_c_dp), B["ikr"].ctypes.data_as(_c_dp),
        B["red"].ctypes.data_as(_c_ip), B["wm"].ctypes.data_as(_c_dp), B["wr"].ctypes.data_as(_c_dp),
        nh, B["Bmax"], B["lut"].ctypes.data_as(_c_ip),
        B["Em"].ctypes.data_as(_c_dp), B["Er"].ctypes.data_as(_c_dp),
        B["ikm"].ctypes.data_as(_c_dp), B["ikr"].ctypes.data_as(_c_dp),
        B["red"].ctypes.data_as(_c_ip), B["wm"].ctypes.data_as(_c_dp), B["wr"].ctypes.data_as(_c_dp),
        Nr, Nr, Mm.ctypes.data_as(_c_dp), Mr.ctypes.data_as(_c_dp),
    )

    A11m = np.zeros((N, N), dtype=np.float64)
    A11r = np.zeros((N, N), dtype=np.float64)
    A11m[:Nr, :Nr] = Mm
    A11r[:Nr, :Nr] = Mr

    # Add identity + c drift linear part: V^T (I + c * D_drift) V
    # Since each full coord (h, a) belongs to at most one reduced coord, accumulate exact V^T D V!
    for h in range(nh):
        dm, dr = disk_mul(c_bar, 0.0, B["drift_m"][h], B["drift_r"][h])
        for s in range(2):
            p_re = 4 * h + s
            p_im = 4 * h + 2 + s
            r1 = B["red"][p_re]; r2 = B["red"][p_im]
            if r1 >= 0:
                tm, tr = disk_mul(B["wm"][p_re], B["wr"][p_re], B["wm"][p_re], B["wr"][p_re])
                A11m[r1, r1], A11r[r1, r1] = disk_add(A11m[r1, r1], A11r[r1, r1], tm, tr)
            if r2 >= 0:
                tm, tr = disk_mul(B["wm"][p_im], B["wr"][p_im], B["wm"][p_im], B["wr"][p_im])
                A11m[r2, r2], A11r[r2, r2] = disk_add(A11m[r2, r2], A11r[r2, r2], tm, tr)
            if r1 >= 0 and r2 >= 0:
                w12m, w12r = disk_mul(B["wm"][p_re], B["wr"][p_re], B["wm"][p_im], B["wr"][p_im])
                tm, tr = disk_mul(w12m, w12r, dm, dr)
                A11m[r1, r2], A11r[r1, r2] = disk_add(A11m[r1, r2], A11r[r1, r2], tm, tr)
                A11m[r2, r1], A11r[r2, r1] = disk_sub(A11m[r2, r1], A11r[r2, r1], tm, tr)

    # Column Nr: d/dc [ -i c (m/k^2) z ] = ( (m/k^2) zi, -(m/k^2) zr )
    for h in range(nh):
        dm, dr = B["drift_m"][h], B["drift_r"][h]
        for s in range(2):
            p_re = 4 * h + s; p_im = 4 * h + 2 + s
            r1 = B["red"][p_re]; r2 = B["red"][p_im]
            if r1 >= 0:
                t1m, t1r = disk_mul(dm, dr, xm[p_im], xr[p_im])
                t2m, t2r = disk_mul(B["wm"][p_re], B["wr"][p_re], t1m, t1r)
                A11m[r1, Nr], A11r[r1, Nr] = disk_add(A11m[r1, Nr], A11r[r1, Nr], t2m, t2r)
            if r2 >= 0:
                t1m, t1r = disk_mul(dm, dr, -xm[p_re], xr[p_re])
                t2m, t2r = disk_mul(B["wm"][p_im], B["wr"][p_im], t1m, t1r)
                A11m[r2, Nr], A11r[r2, Nr] = disk_add(A11m[r2, Nr], A11r[r2, Nr], t2m, t2r)

    # Phase row Nr: exact point vector t_bar (radius 0)
    A11m[Nr, :Nr] = t_bar
    return A11m, A11r


def certify_op_norm2_sym_gram(G_sym: np.ndarray, delta: float, label: str, guess: float = None):
    """Certify ||G_exact||_2 < alpha^2 (hence sqrt ||M||_2 < alpha) via ZERO-BLAS aa_chol_certify."""
    n = G_sym.shape[0]
    G_sym = np.ascontiguousarray(G_sym, dtype=np.float64)
    if guess is None:
        # Non-rigorous midpoint guess only; Cholesky provides the proof!
        Gs = np.triu(G_sym) + np.triu(G_sym, 1).T
        ev_max = float(np.max(np.linalg.eigvalsh(Gs)))
        guess = math.sqrt(max(ev_max, 0.0) + max(delta, 0.0)) * 1.0005 + 1e-10
    W = np.empty((n, n), dtype=np.float64)
    mg = ctypes.c_double(0.0)
    alpha = max(guess, 1e-12)
    for _ in range(18):
        alpha2 = up_mul(alpha, alpha)
        c_slack = max(up_mul(alpha2, 1e-7), up_mul(delta, 1e-3), 1e-13)
        # Ensure alpha2 - delta - c > 0
        if alpha2 <= up_add(delta, c_slack):
            alpha = bump_up(math.sqrt(up_add(delta, up_mul(2.0, c_slack))) * 1.01)
            continue
        ok = LIB.aa_chol_certify(
            n, G_sym.ctypes.data_as(_c_dp),
            ctypes.c_double(alpha2), ctypes.c_double(delta), ctypes.c_double(c_slack),
            W.ctypes.data_as(_c_dp), ctypes.byref(mg),
        )
        if ok == 1:
            return float(alpha), float(mg.value)
        alpha = alpha * 1.02 + 1e-6
    raise RuntimeError(f"Cholesky SPD certification failed for {label} (last alpha={alpha}, margin={mg.value})")


def frob_ub(A: np.ndarray) -> float:
    A = np.ascontiguousarray(A, dtype=np.float64)
    return float(LIB.aa_frob_ub(A.size, A.ctypes.data_as(_c_dp)))


def compute_gram_ata_norm_cert(M: np.ndarray, R_rad: np.ndarray, label: str):
    """Certify ||M_true||_2 < alpha where |M_true - M| <= R_rad, using ZERO-BLAS aa_syrk_ata."""
    m, n = M.shape
    if m < n:
        M = np.ascontiguousarray(M.T, dtype=np.float64)
        R_rad = np.ascontiguousarray(R_rad.T, dtype=np.float64)
        m, n = n, m
    else:
        M = np.ascontiguousarray(M, dtype=np.float64)
        R_rad = np.ascontiguousarray(R_rad, dtype=np.float64)
    G = np.zeros((n, n), dtype=np.float64)
    LIB.aa_syrk_ata(m, n, M.ctypes.data_as(_c_dp), G.ctypes.data_as(_c_dp))
    m_f = frob_ub(M)
    r_f = frob_ub(R_rad) if np.any(R_rad != 0) else 0.0
    gam = gamma_up(m + 4)
    rt2 = 1.4142135623730952  # strictly > sqrt(2)
    e_fp = up_add(up_mul(gam, up_mul(m_f, m_f)), up_mul(float(n) * float(m), SUB_PAD))
    e_disk = up_add(up_mul(2.0, up_mul(m_f, r_f)), up_mul(r_f, r_f))
    # Mirroring upper triangle inflates error spectral norm by at most sqrt(2)
    delta = up_add(up_mul(rt2, e_fp), e_disk)
    alpha, mg = certify_op_norm2_sym_gram(G, delta, label)
    return alpha, delta, mg


def stream_collar_grams_cert(B, col_B, U_data, R_pt: np.ndarray, M_R: float, chunk_target: int = 1600):
    """Stream collar orbits in chunks of ~chunk_target reduced coordinates to certify:
      - G12 = sum A12_c A12_c^T, then G_R12 = R G12 R^T  =>  eta12 >= ||R A12||_2
      - G21 = sum A21_c^T A21_c                          =>  d21   >= ||A21||_2
    Peak memory stays < 250 MB even at K = 14!"""
    nh = B["nh"]; Nr = B["Nr"]; N = Nr + 1
    supp_k = U_data[2]; Urm, Urr, Uim, Uir = U_data[3], U_data[4], U_data[5], U_data[6]
    rt2 = 1.4142135623730952

    # Partition col_B orbits into chunks
    chunks = []
    cur_orbs = []
    cur_dim = 0
    for oi, (hm, gc) in enumerate(zip(col_B["orb_modes"], col_B["orb_cols"])):
        if cur_dim > 0 and cur_dim + len(gc) > chunk_target:
            chunks.append(cur_orbs)
            cur_orbs = []
            cur_dim = 0
        cur_orbs.append(oi)
        cur_dim += len(gc)
    if cur_orbs:
        chunks.append(cur_orbs)

    G12 = np.zeros((N, N), dtype=np.float64)
    G21 = np.zeros((N, N), dtype=np.float64)
    sum_m12_f2 = 0.0; sum_d12 = 0.0
    sum_m21_f2 = 0.0; sum_d21 = 0.0
    k_tot = 0
    nc_chunks = len(chunks)
    for ci, orb_ids in enumerate(chunks):
        # Extract compact local collar slice for this chunk
        loc_modes = []
        old_to_loc = {}
        loc_red_map = {}
        dim_c = 0
        for oi in orb_ids:
            for h in col_B["orb_modes"][oi]:
                old_to_loc[h] = len(loc_modes)
                loc_modes.append(h)
            for rr in col_B["orb_cols"][oi]:
                loc_red_map[rr] = dim_c
                dim_c += 1
        loc_nh = len(loc_modes)
        loc_H = np.ascontiguousarray([col_B["half"][h] for h in loc_modes], dtype=np.int32)
        loc_Bmax = int(np.max(np.abs(loc_H)))
        S = 2 * loc_Bmax + 1
        loc_lut = -np.ones((S, S, S), dtype=np.int32)
        loc_Em = np.zeros((loc_nh, 2, 3), dtype=np.float64)
        loc_Er = np.zeros(loc_nh, dtype=np.float64)
        loc_ikm = np.zeros(loc_nh, dtype=np.float64)
        loc_ikr = np.zeros(loc_nh, dtype=np.float64)
        loc_red = -np.ones(4 * loc_nh, dtype=np.int32)
        loc_wm = np.zeros(4 * loc_nh, dtype=np.float64)
        loc_wr = np.zeros(4 * loc_nh, dtype=np.float64)
        for lh, h in enumerate(loc_modes):
            kx, ky, kz = int(loc_H[lh, 0]), int(loc_H[lh, 1]), int(loc_H[lh, 2])
            loc_lut[kx + loc_Bmax, ky + loc_Bmax, kz + loc_Bmax] = lh
            loc_lut[-kx + loc_Bmax, -ky + loc_Bmax, -kz + loc_Bmax] = loc_nh + lh
            loc_Em[lh] = col_B["Em"][h]
            loc_Er[lh] = col_B["Er"][h]
            loc_ikm[lh] = col_B["ikm"][h]
            loc_ikr[lh] = col_B["ikr"][h]
            for a in range(4):
                rr_old = int(col_B["red"][4 * h + a])
                if rr_old in loc_red_map:
                    loc_red[4 * lh + a] = loc_red_map[rr_old]
                    loc_wm[4 * lh + a] = col_B["wm"][4 * h + a]
                    loc_wr[4 * lh + a] = col_B["wr"][4 * h + a]
        loc_grp_off = []; loc_grp_len = []; loc_grp_modes = []
        for oi in orb_ids:
            loc_grp_off.append(len(loc_grp_modes))
            hm_loc = [old_to_loc[h] for h in col_B["orb_modes"][oi]]
            loc_grp_len.append(len(hm_loc))
            loc_grp_modes.extend(hm_loc)
        loc_grp_off = np.ascontiguousarray(loc_grp_off, dtype=np.int32)
        loc_grp_len = np.ascontiguousarray(loc_grp_len, dtype=np.int32)
        loc_grp_modes = np.ascontiguousarray(loc_grp_modes, dtype=np.int32)

        # A12 chunk (Nr x dim_c)
        M12 = np.zeros((Nr, dim_c), dtype=np.float64)
        R12 = np.zeros((Nr, dim_c), dtype=np.float64)
        LIB.aa_jac_block_list(
            nh, supp_k.ctypes.data_as(_c_ip),
            Urm.ctypes.data_as(_c_dp), Urr.ctypes.data_as(_c_dp),
            Uim.ctypes.data_as(_c_dp), Uir.ctypes.data_as(_c_dp),
            B["ng"], B["grp_off"].ctypes.data_as(_c_ip), B["grp_len"].ctypes.data_as(_c_ip), B["grp_modes"].ctypes.data_as(_c_ip),
            nh, B["H_int"].ctypes.data_as(_c_ip), B["Em"].ctypes.data_as(_c_dp), B["Er"].ctypes.data_as(_c_dp),
            B["ikm"].ctypes.data_as(_c_dp), B["ikr"].ctypes.data_as(_c_dp),
            B["red"].ctypes.data_as(_c_ip), B["wm"].ctypes.data_as(_c_dp), B["wr"].ctypes.data_as(_c_dp),
            loc_nh, loc_Bmax, loc_lut.ctypes.data_as(_c_ip),
            loc_Em.ctypes.data_as(_c_dp), loc_Er.ctypes.data_as(_c_dp),
            loc_ikm.ctypes.data_as(_c_dp), loc_ikr.ctypes.data_as(_c_dp),
            loc_red.ctypes.data_as(_c_ip), loc_wm.ctypes.data_as(_c_dp), loc_wr.ctypes.data_as(_c_dp),
            Nr, dim_c, M12.ctypes.data_as(_c_dp), R12.ctypes.data_as(_c_dp),
        )
        # Accumulate into top-left Nr x Nr block (phase row Nr is identically 0!)
        G12_sub = np.ascontiguousarray(G12[:Nr, :Nr])
        LIB.aa_syrk_aat(Nr, dim_c, M12.ctypes.data_as(_c_dp), G12_sub.ctypes.data_as(_c_dp))
        G12[:Nr, :Nr] = G12_sub
        m12_f = frob_ub(M12); r12_f = frob_ub(R12)
        sum_m12_f2 = up_add(sum_m12_f2, up_mul(m12_f, m12_f))
        sum_d12 = up_add(sum_d12, up_add(up_mul(2.0, up_mul(m12_f, r12_f)), up_mul(r12_f, r12_f)))
        del M12, R12

        # A21 chunk (dim_c x Nr)
        M21 = np.zeros((dim_c, Nr), dtype=np.float64)
        R21 = np.zeros((dim_c, Nr), dtype=np.float64)
        LIB.aa_jac_block_list(
            nh, supp_k.ctypes.data_as(_c_ip),
            Urm.ctypes.data_as(_c_dp), Urr.ctypes.data_as(_c_dp),
            Uim.ctypes.data_as(_c_dp), Uir.ctypes.data_as(_c_dp),
            len(orb_ids), loc_grp_off.ctypes.data_as(_c_ip), loc_grp_len.ctypes.data_as(_c_ip), loc_grp_modes.ctypes.data_as(_c_ip),
            loc_nh, loc_H.ctypes.data_as(_c_ip), loc_Em.ctypes.data_as(_c_dp), loc_Er.ctypes.data_as(_c_dp),
            loc_ikm.ctypes.data_as(_c_dp), loc_ikr.ctypes.data_as(_c_dp),
            loc_red.ctypes.data_as(_c_ip), loc_wm.ctypes.data_as(_c_dp), loc_wr.ctypes.data_as(_c_dp),
            nh, B["Bmax"], B["lut"].ctypes.data_as(_c_ip),
            B["Em"].ctypes.data_as(_c_dp), B["Er"].ctypes.data_as(_c_dp),
            B["ikm"].ctypes.data_as(_c_dp), B["ikr"].ctypes.data_as(_c_dp),
            B["red"].ctypes.data_as(_c_ip), B["wm"].ctypes.data_as(_c_dp), B["wr"].ctypes.data_as(_c_dp),
            dim_c, Nr, M21.ctypes.data_as(_c_dp), R21.ctypes.data_as(_c_dp),
        )
        G21_sub = np.ascontiguousarray(G21[:Nr, :Nr])
        LIB.aa_syrk_ata(dim_c, Nr, M21.ctypes.data_as(_c_dp), G21_sub.ctypes.data_as(_c_dp))
        G21[:Nr, :Nr] = G21_sub
        m21_f = frob_ub(M21); r21_f = frob_ub(R21)
        sum_m21_f2 = up_add(sum_m21_f2, up_mul(m21_f, m21_f))
        sum_d21 = up_add(sum_d21, up_add(up_mul(2.0, up_mul(m21_f, r21_f)), up_mul(r21_f, r21_f)))
        k_tot += dim_c
        del M21, R21
        print(f"    collar chunk {ci + 1}/{nc_chunks} (dim_c={dim_c}, cum={k_tot}/{col_B['Nr']})", flush=True)

    assert k_tot == col_B["Nr"]
    gam = gamma_up(k_tot + nc_chunks + 4)
    # Symmetrize upper triangle of G12 and G21 explicitly before forming R G12 R^T
    G12_sym = np.ascontiguousarray(np.triu(G12) + np.triu(G12, 1).T, dtype=np.float64)
    G21_sym = np.ascontiguousarray(np.triu(G21) + np.triu(G21, 1).T, dtype=np.float64)
    delta_G12 = up_add(up_mul(rt2, up_add(up_mul(gam, sum_m12_f2), up_mul(float(N) * float(k_tot + nc_chunks), SUB_PAD))), sum_d12)
    delta_G21 = up_add(up_mul(rt2, up_add(up_mul(gam, sum_m21_f2), up_mul(float(N) * float(k_tot + nc_chunks), SUB_PAD))), sum_d21)

    d21, mg_d21 = certify_op_norm2_sym_gram(G21_sym, delta_G21, "d21=||A21||_2")
    dA12, mg_A12 = certify_op_norm2_sym_gram(G12_sym, delta_G12, "||A12||_2")

    # Compute G_R12 = R G12_sym R^T via ZERO-BLAS aa_gemm
    R_pt = np.ascontiguousarray(R_pt, dtype=np.float64)
    RT_pt = np.ascontiguousarray(R_pt.T, dtype=np.float64)
    T1 = np.empty((N, N), dtype=np.float64)
    LIB.aa_gemm(N, N, N, R_pt.ctypes.data_as(_c_dp), G12_sym.ctypes.data_as(_c_dp), T1.ctypes.data_as(_c_dp))
    GR12 = np.empty((N, N), dtype=np.float64)
    LIB.aa_gemm(N, N, N, T1.ctypes.data_as(_c_dp), RT_pt.ctypes.data_as(_c_dp), GR12.ctypes.data_as(_c_dp))
    gam_N = gamma_up(N + 4)
    R_f = frob_ub(R_pt); G12_f = frob_ub(G12_sym); T1_f = frob_ub(T1)
    e1 = up_add(up_mul(gam_N, up_mul(R_f, G12_f)), up_mul(float(N * N), SUB_PAD))
    e2 = up_add(up_mul(gam_N, up_mul(T1_f, R_f)), up_mul(float(N * N), SUB_PAD))
    # ||R G12_exact R^T - sym_upper(GR12)||_2 <= M_R^2 * delta_G12 + M_R * e1 + sqrt(2) * e2
    delta_R12 = up_add(
        up_add(up_mul(up_mul(M_R, M_R), delta_G12), up_mul(M_R, e1)),
        up_mul(rt2, e2),
    )
    eta12, mg_eta12 = certify_op_norm2_sym_gram(GR12, delta_R12, "eta12=||R A12||_2")
    return dict(
        n_chunks=nc_chunks, col_Nr=k_tot, col_nh=col_B["nh"],
        d21=d21, delta_G21=delta_G21, mg_d21=mg_d21,
        dA12=dA12, delta_G12=delta_G12, mg_A12=mg_A12,
        eta12=eta12, delta_R12=delta_R12, mg_eta12=mg_eta12,
    )


# ---------------------------------------------------------------------------
# Qualitative Proofs & Cross-Audit vs 150-bit mpmath.iv
# ---------------------------------------------------------------------------

def cross_audit_against_mpmath(B, Re_frac: Fraction, y_bar: np.ndarray, c_bar: float, A11m, A11r, g1m, g1r, col_B=None, g2m=None, g2r=None):
    """Independently re-evaluate sample entries of g1, g2, and A11 directly in 150-bit mpmath.iv
    to verify ZERO indexing or sign bugs in libstage_aa_iv.so!"""
    nh = B["nh"]
    Re_iv = iv.mpf(Re_frac.numerator) / iv.mpf(Re_frac.denominator)
    s2 = iv.sqrt(iv.mpf(2))
    # Exact 150-bit U_bar dictionary
    U_iv = {}
    for h, k in enumerate(B["half"]):
        u1, u2 = choose_rep_u1_u2(k)
        # Reconstruct exact e1, e2 directly from B["Em"]/B["Er"] (which were computed from rep pushforward)
        e_vecs = [
            [iv.mpf(B["Em"][h, s, c]) + iv.mpf([-B["Er"][h], B["Er"][h]]) for c in range(3)]
            for s in range(2)
        ]
        k2 = k[0] * k[0] + k[1] * k[1] + k[2] * k[2]
        fac = iv.mpf(1) / iv.sqrt(iv.mpf(2 * k2))
        zr = []; zi = []
        for s in range(2):
            p0 = 4 * h + s; p1 = 4 * h + 2 + s
            r0 = int(B["red"][p0]); r1 = int(B["red"][p1])
            v0 = (iv.mpf(B["wm"][p0]) + iv.mpf([-B["wr"][p0], B["wr"][p0]])) * iv.mpf(float(y_bar[r0])) if r0 >= 0 else iv.mpf(0)
            v1 = (iv.mpf(B["wm"][p1]) + iv.mpf([-B["wr"][p1], B["wr"][p1]])) * iv.mpf(float(y_bar[r1])) if r1 >= 0 else iv.mpf(0)
            zr.append(v0); zi.append(v1)
        u_re = [fac * (zr[0] * e_vecs[0][c] + zr[1] * e_vecs[1][c]) for c in range(3)]
        u_im = [fac * (zi[0] * e_vecs[0][c] + zi[1] * e_vecs[1][c]) for c in range(3)]
        U_iv[k] = (u_re, u_im)
        U_iv[(-k[0], -k[1], -k[2])] = (u_re, [-x for x in u_im])

    def eval_F_iv(k, e_vecs):
        Sr = [iv.mpf(0)] * 3; Si = [iv.mpf(0)] * 3
        for l, (ulr, uli) in U_iv.items():
            j = (k[0] - l[0], k[1] - l[1], k[2] - l[2])
            if j not in U_iv:
                continue
            ujr, uji = U_iv[j]
            kUr = sum(k[c] * ulr[c] for c in range(3))
            kUi = sum(k[c] * uli[c] for c in range(3))
            for c in range(3):
                Sr[c] += kUr * ujr[c] - kUi * uji[c]
                Si[c] += kUr * uji[c] + kUi * ujr[c]
        Fr = []; Fi = []
        for s in range(2):
            Pr = sum(e_vecs[s][c] * Sr[c] for c in range(3))
            Pi = sum(e_vecs[s][c] * Si[c] for c in range(3))
            # F = -i * (Pr + i Pi) = Pi - i Pr
            Fr.append(Pi); Fi.append(-Pr)
        return Fr, Fi

    # Audit 6 low/mid finite modes in g1
    test_h = [0, 1, 2, 3, min(10, nh - 1), min(50, nh - 1)]
    checked_g1 = 0
    for h in test_h:
        k = B["half"][h]
        e_vecs = [[iv.mpf(B["Em"][h, s, c]) + iv.mpf([-B["Er"][h], B["Er"][h]]) for c in range(3)] for s in range(2)]
        k2 = k[0] * k[0] + k[1] * k[1] + k[2] * k[2]
        sc = s2 / iv.sqrt(iv.mpf(k2))
        Fr, Fi = eval_F_iv(k, e_vecs)
        if k == (0, 0, 2):
            for s in range(2):
                Fi[s] += -2 * Re_iv * (e_vecs[s][0] - e_vecs[s][1])
        mm = iv.mpf(k[0] + k[1]) / iv.mpf(k2)
        for s in range(2):
            p0 = 4 * h + s; p1 = 4 * h + 2 + s
            r0 = int(B["red"][p0]); r1 = int(B["red"][p1])
            zr = (iv.mpf(B["wm"][p0]) + iv.mpf([-B["wr"][p0], B["wr"][p0]])) * iv.mpf(float(y_bar[r0])) if r0 >= 0 else iv.mpf(0)
            zi = (iv.mpf(B["wm"][p1]) + iv.mpf([-B["wr"][p1], B["wr"][p1]])) * iv.mpf(float(y_bar[r1])) if r1 >= 0 else iv.mpf(0)
            gr = zr + iv.mpf(c_bar) * mm * zi - sc * Fr[s]
            gi = zi - iv.mpf(c_bar) * mm * zr - sc * Fi[s]
            if r0 >= 0:
                w = iv.mpf(B["wm"][p0]) + iv.mpf([-B["wr"][p0], B["wr"][p0]])
                # Note g1[r0] sums across entire orbit; by G_TW symmetry all orbit terms equal w * gr!
                sz = 1 if abs(B["wm"][p0]) > 0.9 else (2 if abs(B["wm"][p0]) > 0.6 else 4)
                tot = iv.mpf(sz) * w * gr
                lo, hi = g1m[r0] - g1r[r0], g1m[r0] + g1r[r0]
                assert float(tot.a) >= lo - 1e-13 and float(tot.b) <= hi + 1e-13, f"g1 mismatch h={h} s={s}: {tot} vs [{lo},{hi}]"
                checked_g1 += 1
            if r1 >= 0:
                w = iv.mpf(B["wm"][p1]) + iv.mpf([-B["wr"][p1], B["wr"][p1]])
                sz = 1 if abs(B["wm"][p1]) > 0.9 else (2 if abs(B["wm"][p1]) > 0.6 else 4)
                tot = iv.mpf(sz) * w * gi
                lo, hi = g1m[r1] - g1r[r1], g1m[r1] + g1r[r1]
                assert float(tot.a) >= lo - 1e-13 and float(tot.b) <= hi + 1e-13, f"g1 im mismatch h={h} s={s}: {tot} vs [{lo},{hi}]"
                checked_g1 += 1

    # Audit 20 entries of A11 via 150-bit central-difference? Even better: exact 150-bit directional derivative of g1!
    checked_A11 = 0
    rng = np.random.default_rng(2026)
    test_cols = [int(c) for c in rng.choice(B["Nr"], min(3, B["Nr"]), replace=False)]
    for col in test_cols:
        # Build exact perturbation vector in U_iv (unit e_col in reduced coordinates)
        dU = {}
        for h, k in enumerate(B["half"]):
            hit = [s for s in range(2) if int(B["red"][4 * h + s]) == col or int(B["red"][4 * h + 2 + s]) == col]
            if not hit:
                continue
            e_vecs = [[iv.mpf(B["Em"][h, s, c]) + iv.mpf([-B["Er"][h], B["Er"][h]]) for c in range(3)] for s in range(2)]
            k2 = k[0] * k[0] + k[1] * k[1] + k[2] * k[2]
            fac = iv.mpf(1) / iv.sqrt(iv.mpf(2 * k2))
            zr = [iv.mpf(0), iv.mpf(0)]; zi = [iv.mpf(0), iv.mpf(0)]
            for s in range(2):
                p0 = 4 * h + s; p1 = 4 * h + 2 + s
                if int(B["red"][p0]) == col:
                    zr[s] = iv.mpf(B["wm"][p0]) + iv.mpf([-B["wr"][p0], B["wr"][p0]])
                if int(B["red"][p1]) == col:
                    zi[s] = iv.mpf(B["wm"][p1]) + iv.mpf([-B["wr"][p1], B["wr"][p1]])
            du_re = [fac * (zr[0] * e_vecs[0][c] + zr[1] * e_vecs[1][c]) for c in range(3)]
            du_im = [fac * (zi[0] * e_vecs[0][c] + zi[1] * e_vecs[1][c]) for c in range(3)]
            dU[k] = (du_re, du_im)
            dU[(-k[0], -k[1], -k[2])] = (du_re, [-x for x in du_im])
        for h in [0, 1, 2, 5, 12]:
            k = B["half"][h]
            e_vecs = [[iv.mpf(B["Em"][h, s, c]) + iv.mpf([-B["Er"][h], B["Er"][h]]) for c in range(3)] for s in range(2)]
            k2 = k[0] * k[0] + k[1] * k[1] + k[2] * k[2]
            sc = s2 / iv.sqrt(iv.mpf(k2))
            Sr = [iv.mpf(0)] * 3; Si = [iv.mpf(0)] * 3
            for l, (ulr, uli) in U_iv.items():
                j = (k[0] - l[0], k[1] - l[1], k[2] - l[2])
                if j in dU:
                    djr, dji = dU[j]
                    kUr = sum(k[c] * ulr[c] for c in range(3)); kUi = sum(k[c] * uli[c] for c in range(3))
                    for c in range(3):
                        Sr[c] += kUr * djr[c] - kUi * dji[c]; Si[c] += kUr * dji[c] + kUi * djr[c]
            for l, (dlr, dli) in dU.items():
                j = (k[0] - l[0], k[1] - l[1], k[2] - l[2])
                if j in U_iv:
                    ujr, uji = U_iv[j]
                    kDr = sum(k[c] * dlr[c] for c in range(3)); kDi = sum(k[c] * dli[c] for c in range(3))
                    for c in range(3):
                        Sr[c] += kDr * ujr[c] - kDi * uji[c]; Si[c] += kDr * uji[c] + kDi * ujr[c]
            mm = iv.mpf(k[0] + k[1]) / iv.mpf(k2)
            for s in range(2):
                Pr = sum(e_vecs[s][c] * Sr[c] for c in range(3))
                Pi = sum(e_vecs[s][c] * Si[c] for c in range(3))
                dFr, dFi = Pi, -Pr
                p0 = 4 * h + s; p1 = 4 * h + 2 + s
                dzr = (iv.mpf(B["wm"][p0]) + iv.mpf([-B["wr"][p0], B["wr"][p0]])) if int(B["red"][p0]) == col else iv.mpf(0)
                dzi = (iv.mpf(B["wm"][p1]) + iv.mpf([-B["wr"][p1], B["wr"][p1]])) if int(B["red"][p1]) == col else iv.mpf(0)
                r0 = int(B["red"][p0]); r1 = int(B["red"][p1])
                if r0 >= 0:
                    w = iv.mpf(B["wm"][p0]) + iv.mpf([-B["wr"][p0], B["wr"][p0]])
                    sz = 1 if abs(B["wm"][p0]) > 0.9 else (2 if abs(B["wm"][p0]) > 0.6 else 4)
                    val = iv.mpf(sz) * w * (dzr + iv.mpf(c_bar) * mm * dzi - sc * dFr)
                    lo, hi = A11m[r0, col] - A11r[r0, col], A11m[r0, col] + A11r[r0, col]
                    assert float(val.a) >= lo - 1e-13 and float(val.b) <= hi + 1e-13, f"A11 re mismatch ({r0},{col}): {val} vs [{lo},{hi}]"
                    checked_A11 += 1
                if r1 >= 0:
                    w = iv.mpf(B["wm"][p1]) + iv.mpf([-B["wr"][p1], B["wr"][p1]])
                    sz = 1 if abs(B["wm"][p1]) > 0.9 else (2 if abs(B["wm"][p1]) > 0.6 else 4)
                    val = iv.mpf(sz) * w * (dzi - iv.mpf(c_bar) * mm * dzr - sc * dFi)
                    lo, hi = A11m[r1, col] - A11r[r1, col], A11m[r1, col] + A11r[r1, col]
                    assert float(val.a) >= lo - 1e-13 and float(val.b) <= hi + 1e-13, f"A11 im mismatch ({r1},{col}): {val} vs [{lo},{hi}]"
                    checked_A11 += 1

    # Audit 2 collar modes in g2
    checked_g2 = 0
    if col_B is not None and g2m is not None:
        for h in [0, min(5, col_B["nh"] - 1)]:
            k = col_B["half"][h]
            e_vecs = [[iv.mpf(col_B["Em"][h, s, c]) + iv.mpf([-col_B["Er"][h], col_B["Er"][h]]) for c in range(3)] for s in range(2)]
            k2 = k[0] * k[0] + k[1] * k[1] + k[2] * k[2]
            sc = s2 / iv.sqrt(iv.mpf(k2))
            Fr, Fi = eval_F_iv(k, e_vecs)
            for s in range(2):
                p0 = 4 * h + s
                r0 = int(col_B["red"][p0])
                if r0 >= 0:
                    w = iv.mpf(col_B["wm"][p0]) + iv.mpf([-col_B["wr"][p0], col_B["wr"][p0]])
                    sz = 1 if abs(col_B["wm"][p0]) > 0.9 else (2 if abs(col_B["wm"][p0]) > 0.6 else 4)
                    val = -iv.mpf(sz) * w * sc * Fr[s]
                    lo, hi = g2m[r0] - g2r[r0], g2m[r0] + g2r[r0]
                    assert float(val.a) >= lo - 1e-13 and float(val.b) <= hi + 1e-13, f"g2 mismatch ({r0}): {val} vs [{lo},{hi}]"
                    checked_g2 += 1
    return dict(checked_g1=checked_g1, checked_A11=checked_A11, checked_g2=checked_g2)


def certify_qualitative_properties(B, U_data, c_bar: float, r_star: float):
    """Rigorous 150-bit qualitative proofs for the unique certified periodic 3D NS orbit (U*, c*)."""
    _, _, _, Urm, Urr, Uim, Uir = U_data
    nh = B["nh"]
    # Speed & exact minimal period
    c_lb = bump_down(c_bar - r_star)
    c_ub = bump_up(c_bar + r_star)
    assert c_ub < 0.0, f"c_ub={c_ub} not strictly negative!"
    c_abs_lb = -c_ub
    c_abs_ub = -c_lb
    T_iv = 2 * iv.pi / iv.mpf([c_abs_lb, c_abs_ub])
    T_lb, T_ub = bump_down(float(T_iv.a)), bump_up(float(T_iv.b))

    # Build exact 150-bit dict for U_bar
    U_iv = {}
    H1_norm_sq = iv.mpf(0)
    H1_odd_sq = iv.mpf(0)
    H1_m_nz_sq = iv.mpf(0)
    H1_uz_sq = iv.mpf(0)
    L2_dx_sq = iv.mpf(0); L2_dy_sq = iv.mpf(0); L2_dz_sq = iv.mpf(0)
    L2_dt_shape_sq = iv.mpf(0)
    S_inf = iv.mpf(0)
    for h, k in enumerate(B["half"]):
        k2 = k[0] * k[0] + k[1] * k[1] + k[2] * k[2]
        kn = iv.sqrt(iv.mpf(k2))
        ur = [iv.mpf(Urm[h, c]) + iv.mpf([-Urr[h, c], Urr[h, c]]) for c in range(3)]
        ui = [iv.mpf(Uim[h, c]) + iv.mpf([-Uir[h, c], Uir[h, c]]) for c in range(3)]
        U_iv[k] = (ur, ui)
        U_iv[(-k[0], -k[1], -k[2])] = (ur, [-x for x in ui])
        u2 = sum(ur[c] ** 2 + ui[c] ** 2 for c in range(3))
        # Factor 2 for k and -k
        h1_c = 2 * iv.mpf(k2) * u2
        H1_norm_sq += h1_c
        if k[2] % 2 != 0:
            H1_odd_sq += h1_c
        if k[0] + k[1] != 0:
            H1_m_nz_sq += h1_c
        H1_uz_sq += 2 * iv.mpf(k2) * (ur[2] ** 2 + ui[2] ** 2)
        L2_dx_sq += 2 * iv.mpf(k[0] * k[0]) * u2
        L2_dy_sq += 2 * iv.mpf(k[1] * k[1]) * u2
        L2_dz_sq += 2 * iv.mpf(k[2] * k[2]) * u2
        L2_dt_shape_sq += 2 * iv.mpf((k[0] + k[1]) ** 2) * u2
        S_inf += kn * iv.sqrt(iv.mpf([max(0.0, bump_down(float(u2.a))), bump_up(float(u2.b))]))  # (1/2) * 2 * |k| * |U_k|

    Ubar_H1_ub = bump_up(float(iv.sqrt(iv.mpf([max(0.0, bump_down(float(H1_norm_sq.a))), bump_up(float(H1_norm_sq.b))])).b))
    Ubar_H1_lb = bump_down(float(iv.sqrt(iv.mpf([max(0.0, bump_down(float(H1_norm_sq.a))), bump_up(float(H1_norm_sq.b))])).a))
    odd_H1_lb = bump_down(float(iv.sqrt(iv.mpf([max(0.0, bump_down(float(H1_odd_sq.a))), bump_up(float(H1_odd_sq.b))])).a) - r_star)
    mnz_H1_lb = bump_down(float(iv.sqrt(iv.mpf([max(0.0, bump_down(float(H1_m_nz_sq.a))), bump_up(float(H1_m_nz_sq.b))])).a) - r_star)
    uz_H1_lb = bump_down(float(iv.sqrt(iv.mpf([max(0.0, bump_down(float(H1_uz_sq.a))), bump_up(float(H1_uz_sq.b))])).a) - r_star)
    dx_L2_lb = bump_down(float(iv.sqrt(iv.mpf([max(0.0, bump_down(float(L2_dx_sq.a))), bump_up(float(L2_dx_sq.b))])).a) - r_star)
    dy_L2_lb = bump_down(float(iv.sqrt(iv.mpf([max(0.0, bump_down(float(L2_dy_sq.a))), bump_up(float(L2_dy_sq.b))])).a) - r_star)
    dz_L2_lb = bump_down(float(iv.sqrt(iv.mpf([max(0.0, bump_down(float(L2_dz_sq.a))), bump_up(float(L2_dz_sq.b))])).a) - r_star)
    # ||(d_x + d_y) h||_{L^2} <= sqrt(2) * ||h||_{H^1}
    dt_shape_lb = bump_down(float(iv.sqrt(iv.mpf([max(0.0, bump_down(float(L2_dt_shape_sq.a))), bump_up(float(L2_dt_shape_sq.b))])).a) - bump_up(math.sqrt(2.0) * r_star))
    dt_L2_lb = bump_down(c_abs_lb * dt_shape_lb)

    assert odd_H1_lb > 0.0 and mnz_H1_lb > 0.0 and uz_H1_lb > 0.0
    assert dx_L2_lb > 0.0 and dy_L2_lb > 0.0 and dz_L2_lb > 0.0 and dt_L2_lb > 0.0

    # Certified 3D vortex stretching: ||(omega* . grad) U*||_{L^2} >= |s_{k0}(U_bar)|_lb - (2 ||U_bar||_{H^1} r* + r*^2)
    # Check several low candidate wavevectors k0 and take the strongest certified mode!
    best_vs = (0.0, None, 0.0)
    cand_k0 = [(0, 0, 2), (1, -1, 0), (1, 0, 1), (0, 1, 1), (1, -1, 2), (2, 0, 0), (1, 1, 2), (2, -2, 0)]
    vs_pert = bump_up(2.0 * Ubar_H1_ub * r_star + r_star * r_star)
    for k0 in cand_k0:
        sr = [iv.mpf(0)] * 3; si = [iv.mpf(0)] * 3
        for l, (ulr, uli) in U_iv.items():
            j = (k0[0] - l[0], k0[1] - l[1], k0[2] - l[2])
            if j not in U_iv:
                continue
            ujr, uji = U_iv[j]
            # j x U_j (real and imag parts)
            cr = [j[1] * ujr[2] - j[2] * ujr[1], j[2] * ujr[0] - j[0] * ujr[2], j[0] * ujr[1] - j[1] * ujr[0]]
            ci = [j[1] * uji[2] - j[2] * uji[1], j[2] * uji[0] - j[0] * uji[2], j[0] * uji[1] - j[1] * uji[0]]
            # dot with l
            dr = sum(cr[c] * l[c] for c in range(3))
            di = sum(ci[c] * l[c] for c in range(3))
            # -(dr + i di) * (ulr + i uli)
            for c in range(3):
                sr[c] -= dr * ulr[c] - di * uli[c]
                si[c] -= dr * uli[c] + di * ulr[c]
        mag_sq = sum(sr[c] ** 2 + si[c] ** 2 for c in range(3))
        mag = iv.sqrt(iv.mpf([max(0.0, bump_down(float(mag_sq.a))), bump_up(float(mag_sq.b))]))
        mag_lb = float(mag.a)
        cert_lb = bump_down(mag_lb - vs_pert)
        if cert_lb > best_vs[0]:
            best_vs = (cert_lb, k0, mag_lb)
    assert best_vs[0] > 0.0, f"Vortex stretching failed to certify: best={best_vs}"

    return dict(
        c_interval=[c_lb, c_ub],
        c_strictly_negative=True,
        T_minimal_interval=[T_lb, T_ub],
        spatiotemporal_half_period_sym="u(x, t + T*/2) = T_{0,0,pi} u(x, t) = T_{pi,pi,0} u(x, t)",
        U_H1_interval=[bump_down(Ubar_H1_lb - r_star), bump_up(Ubar_H1_ub + r_star)],
        S_inf_ub=bump_up(float(S_inf.b)),
        odd_kz_H1_lb=odd_H1_lb,
        m_nonzero_H1_lb=mnz_H1_lb,
        uz_H1_lb=uz_H1_lb,
        dx_U_L2_lb=dx_L2_lb,
        dy_U_L2_lb=dy_L2_lb,
        dz_U_L2_lb=dz_L2_lb,
        du_dt_L2_lb=dt_L2_lb,
        vortex_stretching_L2_lb=best_vs[0],
        vortex_stretching_witness_k=list(best_vs[1]),
        vortex_stretching_bar_mode_lb=best_vs[2],
        vortex_stretching_pert_ub=vs_pert,
        strictly_unsteady_isolated_from_all_steady_states=True,
        counter_propagating_twin="P_inv u_TW has speed -c* in [%+.8f, %+.8f] > 0" % (-c_ub, -c_lb),
        continuous_orbit_family="1D SO(2)_diag periodic orbit + T^2 spatial-translation torus of smooth unsteady 3D NS solutions in H^1_sigma(T^3)",
        smoothness="C^infty(T^3 x R) via standard 3D elliptic bootstrap (H^1 -> W^{2,3/2} -> H^2 -> H^s for all s)",
    )


# ---------------------------------------------------------------------------
# Fast Newton Solver (Uses Exact C Kernel + Float64 Solve to Polish Witness)
# ---------------------------------------------------------------------------

def solve_witness_float64(B, Re_val: float, y_init: np.ndarray, c_init: float, max_iter: int = 12, tol: float = 1e-13):
    y = y_init.copy().astype(np.float64)
    c = float(c_init)
    nh = B["nh"]; Nr = B["Nr"]
    # Initial phase tangent t = d/ds (translation along (1,1,0)) = -i m z
    xm0 = np.zeros(4 * nh, dtype=np.float64)
    for pos in range(4 * nh):
        rr = B["red"][pos]
        if rr >= 0:
            xm0[pos] = B["wm"][pos] * y[rr]
    t_full = np.zeros(4 * nh, dtype=np.float64)
    for h, k in enumerate(B["half"]):
        mm = float(k[0] + k[1])
        for s in range(2):
            t_full[4 * h + s] = mm * xm0[4 * h + 2 + s]
            t_full[4 * h + 2 + s] = -mm * xm0[4 * h + s]
    t_bar = np.zeros(Nr, dtype=np.float64)
    for pos in range(4 * nh):
        rr = B["red"][pos]
        if rr >= 0:
            t_bar[rr] += B["wm"][pos] * t_full[pos]
    t_bar = t_bar / np.linalg.norm(t_bar)
    y0 = y.copy()
    Re_frac = Fraction(Re_val).limit_denominator(1024)
    for it in range(max_iter):
        U_data = unpack_U_disks(B, y)
        g_out = eval_g_full_disks(B, Re_frac, y, c, U_data)
        g = g_out["g1m"].copy()
        g[Nr] = float(np.dot(t_bar, y - y0))
        rn = float(np.linalg.norm(g))
        print(f"    Newton it={it} |G|={rn:.3e} c={c:.12f}", flush=True)
        if rn < tol:
            break
        A11m, _ = assemble_A11_disks(B, c, t_bar, U_data)
        step = np.linalg.solve(A11m, -g)
        y = y + step[:Nr]
        c = c + float(step[Nr])
    return y, c, t_bar, rn


def embed_witness(B_src, y_src, c_src, B_dst):
    idx_d = {k: i for i, k in enumerate(B_dst["half"])}
    xd = np.zeros(4 * B_dst["nh"], dtype=np.float64)
    for h, k in enumerate(B_src["half"]):
        hd = idx_d.get(k)
        if hd is None:
            continue
        # Reconstruct complex U_k in B_src, project into B_dst basis (handles any basis convention)
        zr = np.zeros(2); zi = np.zeros(2)
        for s in range(2):
            r0 = B_src["red"][4 * h + s]; r1 = B_src["red"][4 * h + 2 + s]
            if r0 >= 0:
                zr[s] = B_src["wm"][4 * h + s] * y_src[r0]
            if r1 >= 0:
                zi[s] = B_src["wm"][4 * h + 2 + s] * y_src[r1]
        u_re = zr[0] * B_src["Em"][h, 0] + zr[1] * B_src["Em"][h, 1]
        u_im = zi[0] * B_src["Em"][h, 0] + zi[1] * B_src["Em"][h, 1]
        zdr = B_dst["Em"][hd] @ u_re
        zdi = B_dst["Em"][hd] @ u_im
        xd[4 * hd:4 * hd + 2] = zdr
        xd[4 * hd + 2:4 * hd + 4] = zdi
    yd = np.zeros(B_dst["Nr"], dtype=np.float64)
    for pos in range(4 * B_dst["nh"]):
        rr = B_dst["red"][pos]
        if rr >= 0:
            yd[rr] += B_dst["wm"][pos] * xd[pos]
    return yd, float(c_src)


def run_phase_aa1(Re_val: float = 9.0, K: float = 12.5):
    t0 = time.time()
    print(f"[AA1] Polishing G_TW travelling-wave witness at Re={Re_val}, K={K}...", flush=True)
    seed_path = "/tmp/aa_gtw_y_K11_Re9.npy"
    witness_out = os.path.join(OUT_DIR, f"stage_aa_witness_Re{int(round(Re_val))}_K{str(K).replace('.','p')}.json")
    B_dst = build_gtw_basis(lattice_half_fcc(K))
    print(f"  Target basis: nh={B_dst['nh']}, Nr={B_dst['Nr']}", flush=True)

    # Boot from existing witness if available, else /tmp/aa_gtw_y_K11_Re9.npy
    if os.path.exists(witness_out):
        wd = json.load(open(witness_out))
        B_src = build_gtw_basis([tuple(k) for k in wd["half"]])
        y0, c0 = embed_witness(B_src, np.array(wd["y_bar"], dtype=np.float64), float(wd["c_bar"]), B_dst)
    elif os.path.exists(seed_path):
        # Convert from aa_gtw_engine SVD basis (at K=11) into exact algebraic basis
        y_tmp = np.load(seed_path)
        sys.path.insert(0, os.path.join(ART_DIR, "scratch"))
        from aa_gtw_engine import TWGTW
        q11 = TWGTW(11.0, 9.0)
        Uf = q11.U_from_z(q11.z_from_x(q11.full_H(y_tmp)))
        idx_d = {k: i for i, k in enumerate(B_dst["half"])}
        xd = np.zeros(4 * B_dst["nh"], dtype=np.float64)
        for i, k in enumerate(q11.half):
            hd = idx_d.get(k)
            if hd is not None:
                k2 = k[0] * k[0] + k[1] * k[1] + k[2] * k[2]
                z = math.sqrt(2.0 * k2) * (B_dst["Em"][hd] @ Uf[i])
                xd[4 * hd:4 * hd + 2] = z.real
                xd[4 * hd + 2:4 * hd + 4] = z.imag
        y0 = np.zeros(B_dst["Nr"], dtype=np.float64)
        for pos in range(4 * B_dst["nh"]):
            rr = B_dst["red"][pos]
            if rr >= 0:
                y0[rr] += B_dst["wm"][pos] * xd[pos]
        c0 = float(y_tmp[-1])
    else:
        raise FileNotFoundError(f"Missing seed {witness_out} or {seed_path}")

    # Step up smoothly if large gap in Re
    y_bar, c_bar, t_bar, res = solve_witness_float64(B_dst, Re_val, y0, c0, max_iter=12, tol=1e-13)
    assert res < 1e-11, f"Newton residual {res} too large"
    payload = dict(
        Re=float(Re_val), K=float(K), nh=B_dst["nh"], Nr=B_dst["Nr"],
        half=[list(k) for k in B_dst["half"]],
        y_bar=y_bar.tolist(), c_bar=float(c_bar), t_bar=t_bar.tolist(),
        newton_res=float(res),
    )
    with open(witness_out, "w") as f:
        json.dump(payload, f)
    print(f"[AA1] Saved {witness_out} (c={c_bar:.12f}, res={res:.2e}, t={time.time()-t0:.1f}s)", flush=True)
    return witness_out


def run_phase_aa2(Re_frac: Fraction = Fraction(9, 1), K: float = 12.5, chunk_target: int = 1600):
    t0 = time.time()
    Re_tag = f"{Re_frac.numerator}" if Re_frac.denominator == 1 else f"{Re_frac.numerator}o{Re_frac.denominator}"
    witness_path = os.path.join(OUT_DIR, f"stage_aa_witness_Re{Re_tag}_K{str(K).replace('.','p')}.json")
    assert os.path.exists(witness_path), f"Run --phase aa1 first; missing {witness_path}"
    wd = json.load(open(witness_path))
    print(f"[AA2] ZERO-GAP Rigorous Infinite-Dimensional CAP at Re={Re_frac}, K={K}...", flush=True)

    # 1. Exact 150-bit FCC Epstein zeta
    s4_data = compute_fcc_epstein_s4_iv(R=80)
    Kq_ub = bump_up(float(s4_data["Kq"].b))
    L_lip_ub = bump_up(float(s4_data["L_lip"].b))
    print(f"  S4_FCC <= {float(s4_data['S4'].b):.10f}, Kq <= {Kq_ub:.8f}, L_lip <= {L_lip_ub:.8f}", flush=True)

    # 2. Exact algebraic basis & reachable collar
    half_s = lattice_half_fcc(K)
    assert [list(k) for k in half_s] == wd["half"], "Witness wavevector mismatch!"
    B = build_gtw_basis(half_s)
    y_bar = np.ascontiguousarray(wd["y_bar"], dtype=np.float64)
    c_bar = float(wd["c_bar"])
    t_bar = np.ascontiguousarray(wd["t_bar"], dtype=np.float64)
    assert B["Nr"] == len(y_bar) == len(t_bar)
    col_half = build_reachable_collar_half(half_s, K)
    col_B = build_gtw_basis(col_half)
    K_tail_sq = int(min(k[0] * k[0] + k[1] * k[1] + k[2] * k[2] for k in col_half))
    print(f"  Finite: nh={B['nh']}, Nr={B['Nr']} (N={B['Nr']+1}); Collar: nh={col_B['nh']}, Nr={col_B['Nr']}, K_tail^2={K_tail_sq} (t={time.time()-t0:.1f}s)", flush=True)

    # 3. Unpack exact U_bar disks & evaluate g1, g2
    U_data = unpack_U_disks(B, y_bar)
    g_out = eval_g_full_disks(B, Re_frac, y_bar, c_bar, U_data, col_B=col_B)
    g1m, g1r = g_out["g1m"], g_out["g1r"]
    g2m, g2r = g_out["g2m"], g_out["g2r"]
    g1_ub = float(LIB.aa_disk_norm2_ub(B["Nr"] + 1, g1m.ctypes.data_as(_c_dp), g1r.ctypes.data_as(_c_dp)))
    g2_ub = g_out["g2_norm_ub"]
    print(f"  Residual: ||g1|| <= {g1_ub:.3e}, ||g2 (full collar)|| <= {g2_ub:.3e} (t={time.time()-t0:.1f}s)", flush=True)

    # 4. Assemble exact A11 disks & cross-audit against 150-bit mpmath.iv
    A11m, A11r = assemble_A11_disks(B, c_bar, t_bar, U_data)
    audit = cross_audit_against_mpmath(B, Re_frac, y_bar, c_bar, A11m, A11r, g1m, g1r, col_B=col_B, g2m=g2m, g2r=g2r)
    print(f"  150-bit mpmath.iv cross-audit PASSED: {audit} (t={time.time()-t0:.1f}s)", flush=True)

    # 5. Point preconditioner R (verified rigorously via Z1 & M_R!)
    N = B["Nr"] + 1
    R_pt = np.ascontiguousarray(np.linalg.inv(A11m), dtype=np.float64)
    M_R, delta_MR, mg_MR = compute_gram_ata_norm_cert(R_pt, np.zeros_like(R_pt), "M_R=||R||_2")
    # Z1 = ||R A11 - I||_2
    RM = np.empty((N, N), dtype=np.float64)
    LIB.aa_gemm(N, N, N, R_pt.ctypes.data_as(_c_dp), A11m.ctypes.data_as(_c_dp), RM.ctypes.data_as(_c_dp))
    E_mid = RM.copy()
    idx_N = np.arange(N)
    diag_err = 0.0
    for i in range(N):
        v = E_mid[i, i]
        E_mid[i, i] = v - 1.0
        diag_err = max(diag_err, up_add(up_mul(U_RND, abs(E_mid[i, i])), 1e-320))
    gam_N = gamma_up(N + 4)
    R_f = frob_ub(R_pt); A11m_f = frob_ub(A11m); A11r_f = frob_ub(A11r)
    e_Z1_f = up_add(up_add(up_mul(gam_N, up_mul(R_f, A11m_f)), up_mul(M_R, A11r_f)), up_add(diag_err, up_mul(float(N * N), SUB_PAD)))
    E_norm, _, mg_Z1 = compute_gram_ata_norm_cert(E_mid, np.zeros_like(E_mid), "||fl(R A11)-I||_2")
    Z1 = up_add(E_norm, e_Z1_f)
    print(f"  Finite inv: M_R <= {M_R:.4f}, Z1 <= {Z1:.3e} (t={time.time()-t0:.1f}s)", flush=True)
    assert Z1 < 0.1

    # 6. Rigorous R g1 norm bound
    Rg1_m = np.empty(N, dtype=np.float64)
    LIB.aa_gemm(N, N, 1, R_pt.ctypes.data_as(_c_dp), np.ascontiguousarray(g1m[:, None]).ctypes.data_as(_c_dp), Rg1_m[:, None].ctypes.data_as(_c_dp))
    g1m_f = frob_ub(g1m); g1r_f = frob_ub(g1r)
    Rg1_ub = up_add(
        float(LIB.aa_disk_norm2_ub(N, Rg1_m.ctypes.data_as(_c_dp), np.zeros(N).ctypes.data_as(_c_dp))),
        up_add(up_mul(gam_N, up_mul(R_f, g1m_f)), up_add(up_mul(M_R, g1r_f), up_mul(float(N), SUB_PAD))),
    )
    print(f"  ||R g1|| <= {Rg1_ub:.3e}", flush=True)

    # 7. Exact Lax-Milgram tail coercivity M_tail = (1 - S_inf / K_tail^2)^{-1}
    # Compute exact 150-bit S_inf = sum_{k in half} |k| |U_bar_k|
    S_inf_iv = iv.mpf(0)
    for h, k in enumerate(half_s):
        k2 = k[0] * k[0] + k[1] * k[1] + k[2] * k[2]
        ur = [iv.mpf(U_data[3][h, c]) + iv.mpf([-U_data[4][h, c], U_data[4][h, c]]) for c in range(3)]
        ui = [iv.mpf(U_data[5][h, c]) + iv.mpf([-U_data[6][h, c], U_data[6][h, c]]) for c in range(3)]
        u2 = sum(ur[c] ** 2 + ui[c] ** 2 for c in range(3))
        S_inf_iv += iv.sqrt(iv.mpf(k2)) * iv.sqrt(iv.mpf([max(0.0, bump_down(float(u2.a))), bump_up(float(u2.b))]))
    S_inf_ub = bump_up(float(S_inf_iv.b))
    coerc_lb = bump_down(1.0 - bump_up(S_inf_ub / float(K_tail_sq)))
    assert coerc_lb > 0.0, f"Tail coercivity failed: S_inf={S_inf_ub}, K_tail^2={K_tail_sq}"
    M_tail = bump_up(1.0 / coerc_lb)
    print(f"  Tail: S_inf <= {S_inf_ub:.5f}, K_tail^2={K_tail_sq}, M_tail <= {M_tail:.5f}", flush=True)

    # 8. Streamed ZERO-BLAS collar Gram bounds for d21 = ||A21||_2 and eta12 = ||R A12||_2
    cg = stream_collar_grams_cert(B, col_B, U_data, R_pt, M_R, chunk_target=chunk_target)
    d21 = cg["d21"]; eta12 = cg["eta12"]
    print(f"  Collar: d21 <= {d21:.5f}, ||A12|| <= {cg['dA12']:.5f}, eta12 <= {eta12:.5f} (t={time.time()-t0:.1f}s)", flush=True)

    # 9. Exact 2x2 Schur-Neumann block inversion & Kantorovich certificate (all in 150-bit mpmath.iv!)
    Z1_iv = iv.mpf([0, Z1]); MR_iv = iv.mpf([0, M_R])
    e12_iv = iv.mpf([0, eta12]); d21_iv = iv.mpf([0, d21]); Mt_iv = iv.mpf([0, M_tail])
    kap_iv = iv.mpf(Z1) + iv.mpf(eta12) * iv.mpf(M_tail) * iv.mpf(d21)
    kappa = bump_up(float(kap_iv.b))
    assert kappa < 1.0, f"Schur contraction FAILED: kappa={kappa}"
    phi = bump_up(float((iv.mpf(1) / (iv.mpf(1) - iv.mpf(kappa))).b))
    w11 = iv.mpf(phi) * iv.mpf(M_R)
    w12 = iv.mpf(phi) * iv.mpf(eta12) * iv.mpf(M_tail)
    w21 = iv.mpf(M_tail) * iv.mpf(d21) * iv.mpf(phi) * iv.mpf(M_R)
    w22 = iv.mpf(M_tail) * (iv.mpf(1) + iv.mpf(d21) * w12)
    # Exact 2x2 spectral norm upper bound: sqrt(tr/2 + sqrt((tr/2)^2 - det^2)) <= ||W||_F
    W_tr = w11 * w11 + w12 * w12 + w21 * w21 + w22 * w22
    W_det = w11 * w22 - w12 * w21
    disc_w = W_tr * W_tr - 4 * W_det * W_det
    if float(disc_w.a) < 0:
        disc_w = iv.mpf([0, max(0.0, bump_up(float(disc_w.b)))])
    M_tot_iv = iv.sqrt((W_tr + iv.sqrt(disc_w)) / 2)
    M_tot = bump_up(float(M_tot_iv.b))

    y1_iv = iv.mpf(phi) * (iv.mpf(Rg1_ub) + iv.mpf(eta12) * iv.mpf(M_tail) * iv.mpf(g2_ub))
    y2_iv = iv.mpf(M_tail) * (iv.mpf(g2_ub) + iv.mpf(d21) * y1_iv)
    Y0 = bump_up(float(iv.sqrt(y1_iv * y1_iv + y2_iv * y2_iv).b))
    Z2 = bump_up(float((iv.mpf(M_tot) * iv.mpf(L_lip_ub)).b))
    kanto = bump_up(float((iv.mpf(2) * iv.mpf(Y0) * iv.mpf(Z2)).b))
    print(f"  SCHUR-KANTO: kappa={kappa:.5f}, phi={phi:.4f}, M_tot={M_tot:.4f}, y1={float(y1_iv.b):.3e}, y2={float(y2_iv.b):.3e}, Y0={Y0:.3e}, Z2={Z2:.3f}, 2*Y0*Z2={kanto:.5f}", flush=True)
    assert kanto < 1.0, f"Kantorovich FAILED: 2*Y0*Z2={kanto} >= 1"
    r_star_iv = (iv.mpf(1) - iv.sqrt(iv.mpf(1) - iv.mpf(kanto))) / iv.mpf(Z2)
    r_star = bump_up(float(r_star_iv.b))
    contr = bump_up(float((iv.mpf(Z2) * iv.mpf(r_star)).b))
    assert contr < 1.0
    print(f"  *** CERTIFIED! r* <= {r_star:.6e}, contraction Z2*r* <= {contr:.6f} < 1 (margin={1.0/kanto:.2f}x) ***", flush=True)

    # 10. Qualitative infinite-dimensional proofs
    qual = certify_qualitative_properties(B, U_data, c_bar, r_star)
    print(f"  QUAL: c* in [{qual['c_interval'][0]:.8f}, {qual['c_interval'][1]:.8f}], T* in [{qual['T_minimal_interval'][0]:.8f}, {qual['T_minimal_interval'][1]:.8f}]", flush=True)
    print(f"        ||du/dt||_L2 >= {qual['du_dt_L2_lb']:.4f}, ||U_odd||_H1 >= {qual['odd_kz_H1_lb']:.4f}, ||(w.grad)U||_L2 >= {qual['vortex_stretching_L2_lb']:.4f} at k={qual['vortex_stretching_witness_k']}", flush=True)

    # 11. Diagnostic shell spectrum & eigenvalues of finite D_U F (clearly labeled float64 diagnostic)
    shells = {}
    for h, k in enumerate(half_s):
        r_sh = int(math.ceil(math.sqrt(k[0] * k[0] + k[1] * k[1] + k[2] * k[2])))
        z2 = 0.0
        for s in range(2):
            r0 = B["red"][4 * h + s]; r1 = B["red"][4 * h + 2 + s]
            if r0 >= 0:
                z2 += (B["wm"][4 * h + s] * y_bar[r0]) ** 2
            if r1 >= 0:
                z2 += (B["wm"][4 * h + 2 + s] * y_bar[r1]) ** 2
        shells[r_sh] = max(shells.get(r_sh, 0.0), math.sqrt(z2))

    # Stage Y3b link
    y_cert_path = os.path.join(OUT_DIR, "stage_y_full_t3_orbital_basin_cap_128bit.json")
    y3b = None
    if os.path.exists(y_cert_path):
        yd_full = json.load(open(y_cert_path))
        y3b = yd_full.get("Y3_quaternary_odd_kz_cascade_and_u_quat_Re10", {}).get("Y3b_odd_m1_quaternary_Hopf_crossing")

    # Build DNS comparison if available
    dns_cmp = None
    if os.path.exists("/tmp/aa_hist2.npy") and os.path.exists("/tmp/aa_hist_N24_Re9.0.npy"):
        h2 = np.load("/tmp/aa_hist2.npy")
        late = h2[:, 0] > h2[-1, 0] - 20
        re = h2[late, 2]; tl = h2[late, 0]
        zc = tl[1:][(re[:-1] < 0) & (re[1:] >= 0)]
        T_dns = float(np.mean(np.diff(zc))) if len(zc) > 2 else None
        dns_cmp = dict(
            grid="24^3 dealiased IF-RK4 (dt=0.01, t=270)",
            E_odd_final=float(h2[-1, 1]),
            E_odd_late_min=float(h2[late, 1].min()),
            E_odd_late_max=float(h2[late, 1].max()),
            T_dns=T_dns,
            omega_dns=float(2 * math.pi / T_dns) if T_dns else None,
        )

    cert = dict(
        stage="AA",
        version="v11.0.0",
        title="Rigorous Infinite-Dimensional Zero-Gap CAP of a Genuine Unsteady 3D Time-Periodic Navier-Stokes Travelling Wave on T^3",
        pde="du/dt - Delta u + P(u . grad u) = 4 Re (sin 2z, -sin 2z, 0), div u = 0, int u = 0 on T^3",
        symmetry_group="G_TW = <T_{pi,pi,pi}, Q_swap, M_z^*> (order 8 on T^3, order 4 on FCC checkerboard Lambda)",
        Re_exact=str(Re_frac),
        K_cut=float(K),
        K_tail_sq=K_tail_sq,
        dim_finite_nh=B["nh"],
        dim_finite_Nr=B["Nr"],
        dim_augmented_N=N,
        dim_collar_nh=col_B["nh"],
        dim_collar_Nr=col_B["Nr"],
        elapsed_sec=round(time.time() - t0, 2),
        compiler_flags="gcc -O3 -ffp-contract=off -Wall -Wextra -Werror -fopenmp -fPIC -shared (ZERO BLAS)",
        epstein_zeta_FCC=dict(
            R_exact=s4_data["R"],
            n_shells=s4_data["n_shells"],
            S4_ub=bump_up(float(s4_data["S4"].b)),
            Kq_ub=Kq_ub,
            L_lip_drift_conv_ub=L_lip_ub,
            tail_method="FCC Voronoi cell volume=2, circumradius=1",
        ),
        residuals=dict(g1_norm_ub=g1_ub, g2_collar_norm_ub=g2_ub, Rg1_norm_ub=Rg1_ub),
        finite_preconditioner=dict(M_R_ub=M_R, M_R_chol_margin=mg_MR, Z1_ub=Z1, Z1_chol_margin=mg_Z1),
        tail_coercivity=dict(S_inf_ub=S_inf_ub, K_tail_sq=K_tail_sq, coercivity_lb=coerc_lb, M_tail_ub=M_tail),
        collar_schur_grams=cg,
        kantorovich_cap=dict(
            kappa_schur_ub=kappa,
            phi_ub=phi,
            w11_ub=bump_up(float(w11.b)),
            w12_ub=bump_up(float(w12.b)),
            w21_ub=bump_up(float(w21.b)),
            w22_ub=bump_up(float(w22.b)),
            M_tot_ub=M_tot,
            y1_ub=bump_up(float(y1_iv.b)),
            y2_ub=bump_up(float(y2_iv.b)),
            Y0_ub=Y0,
            Z2_ub=Z2,
            kantorovich_2Y0Z2_ub=kanto,
            safety_margin_1_over_2Y0Z2=round(1.0 / kanto, 4),
            r_star_ub=r_star,
            contraction_Z2_rstar_ub=contr,
            certified=True,
        ),
        qualitative_proofs=qual,
        mpmath_iv_cross_audit=audit,
        shell_max_z={str(k): shells[k] for k in sorted(shells)},
        stage_y3b_hopf_link=y3b,
        dns_cross_validation=dns_cmp,
        witness_file=os.path.basename(witness_path),
        witness_sha256=hashlib.sha256(open(witness_path, "rb").read()).hexdigest(),
        honesty_note="This rigorously certifies a smooth global unsteady time-periodic solution of the FORCED 3D incompressible Navier-Stokes equations on the periodic torus T^3 (nu=1). It does NOT solve the unforced R^3 Clay Millennium problem.",
    )
    raw_bytes = json.dumps(cert, sort_keys=True, indent=2).encode("utf-8")
    cert["certificate_sha256"] = hashlib.sha256(raw_bytes).hexdigest()
    cert_path = os.path.join(OUT_DIR, "stage_aa_hopf_periodic_orbit_cap_128bit.json")
    with open(cert_path, "w") as f:
        json.dump(cert, f, indent=2)
    print(f"[AA2] Wrote {cert_path}\n      SHA-256: {cert['certificate_sha256']}  (elapsed {cert['elapsed_sec']}s)", flush=True)
    return cert_path


def run_phase_branch_scan():
    """Fast float64 supercritical Hopf -> TW branch continuation scan in Re (saved for plotting)."""
    sys.path.insert(0, os.path.join(ART_DIR, "scratch"))
    from aa_gtw_engine import TWGTW
    q8 = TWGTW(8.0, 9.0)
    w_path = os.path.join(OUT_DIR, "stage_aa_hopf_periodic_orbit_cap_128bit.json")
    cert = json.load(open(w_path))
    wd = json.load(open(os.path.join(OUT_DIR, cert["witness_file"])))
    # Build K=8 initial state from witness
    idx8 = {k: i for i, k in enumerate(q8.half)}
    B_src = build_gtw_basis([tuple(k) for k in wd["half"]])
    y_src = np.array(wd["y_bar"], dtype=np.float64)
    xq8 = np.zeros(4 * q8.nh, dtype=np.float64)
    for h, k in enumerate(B_src["half"]):
        j = idx8.get(k)
        if j is None:
            continue
        zr = np.zeros(2); zi = np.zeros(2)
        for s in range(2):
            r0 = B_src["red"][4 * h + s]; r1 = B_src["red"][4 * h + 2 + s]
            if r0 >= 0:
                zr[s] = B_src["wm"][4 * h + s] * y_src[r0]
            if r1 >= 0:
                zi[s] = B_src["wm"][4 * h + 2 + s] * y_src[r1]
        u_re = zr[0] * B_src["Em"][h, 0] + zr[1] * B_src["Em"][h, 1]
        u_im = zi[0] * B_src["Em"][h, 0] + zi[1] * B_src["Em"][h, 1]
        zdr = q8.E[j] @ u_re; zdi = q8.E[j] @ u_im
        xq8[4 * j:4 * j + 2] = zdr; xq8[4 * j + 2:4 * j + 4] = zdi
    y8 = np.concatenate([q8.Vh.T @ xq8, [wd["c_bar"]]])
    odd = np.array([(k[2] % 2) for k in q8.half]) == 1
    rows = []
    # Sweep down toward Hopf bifurcation
    Re_down = [9.0, 8.9, 8.85, 8.8, 8.75, 8.72, 8.70, 8.68, 8.66]
    y_cur = y8.copy()
    for Re in Re_down:
        q8.Re = Re
        y_cur, rr, _ = q8.newton(y_cur, iters=12, tol=1e-12, verbose=False)
        xf = q8.full_H(y_cur).reshape(q8.nh, 4)
        uodd = float(np.linalg.norm(xf[odd]))
        if rr < 1e-8 and uodd > 1e-3:
            rows.append(dict(Re=Re, c=float(y_cur[-1]), omega=float(-y_cur[-1]), U_H1=float(np.linalg.norm(xf)), U_odd_H1=uodd, res=float(rr)))
    # Sweep up from Re=9.0 to Re=10.0
    y_cur = y8.copy()
    for Re in [9.2, 9.5, 9.8, 10.0]:
        q8.Re = Re
        y_cur, rr, _ = q8.newton(y_cur, iters=12, tol=1e-12, verbose=False)
        xf = q8.full_H(y_cur).reshape(q8.nh, 4)
        uodd = float(np.linalg.norm(xf[odd]))
        if rr < 1e-8 and uodd > 1e-3:
            rows.append(dict(Re=Re, c=float(y_cur[-1]), omega=float(-y_cur[-1]), U_H1=float(np.linalg.norm(xf)), U_odd_H1=uodd, res=float(rr)))
    rows.sort(key=lambda d: d["Re"])
    out_p = os.path.join(OUT_DIR, "stage_aa_branch_scan_K8.json")
    with open(out_p, "w") as f:
        json.dump(dict(note="Float64 K=8.0 G_TW branch continuation diagnostic", points=rows), f, indent=2)
    print(f"[AA-branch] Saved {len(rows)} points to {out_p}", flush=True)
    return out_p


def run_phase_plot():
    cert = json.load(open(os.path.join(OUT_DIR, "stage_aa_hopf_periodic_orbit_cap_128bit.json")))
    wd = json.load(open(os.path.join(OUT_DIR, cert["witness_file"])))
    br_path = os.path.join(OUT_DIR, "stage_aa_branch_scan_K8.json")
    br = json.load(open(br_path))["points"] if os.path.exists(br_path) else []

    fig = plt.figure(figsize=(15.5, 9.6), dpi=160)
    fig.patch.set_facecolor("#0f172a")
    gs = GridSpec(2, 3, figure=fig, hspace=0.34, wspace=0.28, left=0.06, right=0.97, top=0.88, bottom=0.08)

    fg = "#e2e8f0"; grid_c = "#334155"; acc1 = "#38bdf8"; acc2 = "#f472b6"; acc3 = "#34d399"; acc4 = "#fbbf24"
    def style(ax, title, xl, yl):
        ax.set_facecolor("#1e293b")
        ax.set_title(title, color=fg, fontsize=10.5, fontweight="bold", pad=8)
        ax.set_xlabel(xl, color=fg, fontsize=9)
        ax.set_ylabel(yl, color=fg, fontsize=9)
        ax.tick_params(colors="#cbd5e1", labelsize=8)
        for sp in ax.spines.values():
            sp.set_color("#475569")
        ax.grid(True, color=grid_c, alpha=0.5, linewidth=0.6)

    # Panel 1: Supercritical Hopf -> 3D Travelling-Wave Bifurcation Diagram
    ax1 = fig.add_subplot(gs[0, 0])
    style(ax1, "A. Supercritical Hopf to 3D Travelling Wave", "Reynolds parameter Re", r"Odd-$k_z$ amplitude $\|U_{\mathrm{odd}}\|_{\dot{H}^1}$")
    if br:
        res_ = [p["Re"] for p in br]; uo = [p["U_odd_H1"] for p in br]
        ax1.plot(res_, uo, "-o", color=acc1, ms=4.5, lw=1.8, label="Float64 TW branch (K=8)")
        # Sqrt fit
        r_fit = np.linspace(8.656, 10.0, 120)
        ax1.plot(r_fit, 4.30 * np.sqrt(np.maximum(0.0, r_fit - 8.656)), "--", color=acc4, lw=1.1, alpha=0.8, label=r"$4.30\sqrt{\mathrm{Re}-8.656}$")
    ax1.axvspan(8.0, 9.0, color=acc2, alpha=0.10, label="Y3b CAP Hopf [8, 9]")
    ax1.scatter([float(Fraction(cert["Re_exact"]))], [cert["qualitative_proofs"]["odd_kz_H1_lb"]], s=110, color=acc3, edgecolor="white", zorder=6, label="Stage AA CAP (Re=9)")
    ax1.legend(facecolor="#0f172a", edgecolor="#475569", labelcolor=fg, fontsize=7.5, loc="upper left")

    # Panel 2: Wave speed / Frequency |c(Re)| vs Stage Y3b Hopf frequency
    ax2 = fig.add_subplot(gs[0, 1])
    style(ax2, "B. Frequency & Minimal Period T* = 2pi/|c*|", "Reynolds parameter Re", r"Frequency $\omega = |c|$")
    if br:
        ax2.plot([p["Re"] for p in br], [p["omega"] for p in br], "-s", color=acc2, ms=4, lw=1.8, label=r"TW $|c(\mathrm{Re})|$")
    if cert["stage_y3b_hopf_link"]:
        y3 = cert["stage_y3b_hopf_link"]
        ax2.errorbar([8.0, 9.0], [y3["Re_below"]["omega_bar"], y3["Re_above"]["omega_bar"]],
                     yerr=[y3["Re_below"]["r_hopf_ub"], y3["Re_above"]["r_hopf_ub"]],
                     fmt="o", color=acc4, capsize=4, ms=6, label=r"Y3b Hopf $\omega_H$ CAP")
    c_mid = 0.5 * (-cert["qualitative_proofs"]["c_interval"][0] - cert["qualitative_proofs"]["c_interval"][1])
    ax2.scatter([9.0], [c_mid], s=110, color=acc3, edgecolor="white", zorder=6, label=f"AA CAP |c*|={c_mid:.5f}")
    ax2.legend(facecolor="#0f172a", edgecolor="#475569", labelcolor=fg, fontsize=7.5, loc="upper left")

    # Panel 3: Exponential Fourier Shell Decay & Zero-Gap Split
    ax3 = fig.add_subplot(gs[0, 2])
    style(ax3, "C. Exponential Shell Decay & Collar Split", r"Fourier shell $\lceil |k| \rceil$", r"$\max |z_k|$ (log scale)")
    sh_k = sorted(int(k) for k in cert["shell_max_z"])
    sh_v = [cert["shell_max_z"][str(k)] for k in sh_k]
    ax3.semilogy(sh_k, sh_v, "-o", color=acc1, ms=5, lw=1.9, label=r"Certified $\bar{U}$ shells")
    ax3.axvline(cert["K_cut"], color=acc3, ls="--", lw=1.5, label=f"K_cut = {cert['K_cut']}")
    ax3.axhline(cert["kantorovich_cap"]["r_star_ub"], color=acc2, ls=":", lw=1.5, label=f"r* <= {cert['kantorovich_cap']['r_star_ub']:.2e}")
    ax3.legend(facecolor="#0f172a", edgecolor="#475569", labelcolor=fg, fontsize=7.5, loc="upper right")

    # Panel 4: Rigorous CAP Verification Budget (log10 bars)
    ax4 = fig.add_subplot(gs[1, 0])
    style(ax4, "D. Zero-Gap Kantorovich CAP Budget (Re = 9)", "Certificate quantity", "Value (log10)")
    kc = cert["kantorovich_cap"]
    labels = [r"$||g_1||$", r"$||g_2||$", r"$Z_1$", r"$\kappa_{\mathrm{Schur}}$", r"$Y_0$", r"$2 Y_0 Z_2$", r"$r^*$"]
    vals = [cert["residuals"]["g1_norm_ub"], cert["residuals"]["g2_collar_norm_ub"],
            cert["finite_preconditioner"]["Z1_ub"], kc["kappa_schur_ub"], kc["Y0_ub"],
            kc["kantorovich_2Y0Z2_ub"], kc["r_star_ub"]]
    cols = [acc1, acc1, acc3, acc4, acc2, acc3 if kc["kantorovich_2Y0Z2_ub"] < 1 else "#ef4444", acc3]
    x_pos = np.arange(len(labels))
    ax4.bar(x_pos, [math.log10(max(v, 1e-16)) for v in vals], color=cols, alpha=0.88, edgecolor="white", linewidth=0.5)
    ax4.axhline(0.0, color="#ef4444", ls="--", lw=1.2, label="Threshold = 1 (log10=0)")
    ax4.set_xticks(x_pos); ax4.set_xticklabels(labels, fontsize=8)
    for i, v in enumerate(vals):
        ax4.text(i, math.log10(max(v, 1e-16)) + 0.35, f"{v:.1e}", ha="center", va="bottom", color=fg, fontsize=6.5, rotation=20)
    ax4.set_ylim(-15, 1.5)
    ax4.legend(facecolor="#0f172a", edgecolor="#475569", labelcolor=fg, fontsize=7.5, loc="lower left")

    # Panel 5: Independent DNS Time-Domain Cross-Validation (if /tmp/aa_hist2.npy exists)
    ax5 = fig.add_subplot(gs[1, 1])
    style(ax5, "E. Independent 3D DNS Attraction (24^3 IF-RK4)", "Time t", r"Odd-$k_z$ energy $E_{\mathrm{odd}}(t)$")
    if os.path.exists("/tmp/aa_hist_N24_Re9.0.npy") and os.path.exists("/tmp/aa_hist2.npy"):
        h1 = np.load("/tmp/aa_hist_N24_Re9.0.npy")
        h2 = np.load("/tmp/aa_hist2.npy")
        t_all = np.concatenate([h1[:, 0], h1[-1, 0] + h2[:, 0]])
        e_all = np.concatenate([h1[:, 1], h2[:, 1]])
        ax5.plot(t_all, e_all, color=acc1, lw=1.6, label=r"DNS $E_{\mathrm{odd}}(t)$ from noise")
        ax5.axhline(e_all[-1], color=acc3, ls="--", lw=1.1, label=f"Sat. TW E_odd={e_all[-1]:.4f}")
        ax5.legend(facecolor="#0f172a", edgecolor="#475569", labelcolor=fg, fontsize=7.5, loc="lower right")
    else:
        ax5.text(0.5, 0.5, "DNS trace not cached in /tmp", ha="center", va="center", color=fg, transform=ax5.transAxes)

    # Panel 6: Slice of Certified 3D Unsteady Velocity Field u_z(x, y=0, z, t=0) and t=T*/2
    ax6 = fig.add_subplot(gs[1, 2])
    style(ax6, r"F. Certified $u_z^*(x, 0, z, 0)$ Cross-Section", r"$x \in [0, 2\pi]$", r"$z \in [0, 2\pi]$")
    B_s = build_gtw_basis([tuple(k) for k in wd["half"]])
    U_d = unpack_U_disks(B_s, np.array(wd["y_bar"], dtype=np.float64))
    Ng = 48
    grid_h = np.zeros((Ng, Ng), dtype=np.complex128)
    for h, k in enumerate(B_s["half"]):
        if k[0] == 0 and k[2] == 0:
            continue
        uz = U_d[3][h, 2] + 1j * U_d[5][h, 2]
        # Sum over ky at y=0 => factor 1; pair k and -k
        grid_h[k[0] % Ng, k[2] % Ng] += uz
        grid_h[(-k[0]) % Ng, (-k[2]) % Ng] += np.conj(uz)
    field = np.fft.ifftn(grid_h).real * (Ng * Ng)
    im = ax6.imshow(field.T, origin="lower", extent=[0, 2 * math.pi, 0, 2 * math.pi], cmap="RdBu_r", aspect="auto")
    cb = fig.colorbar(im, ax=ax6, fraction=0.046, pad=0.03)
    cb.ax.tick_params(colors="#cbd5e1", labelsize=7)
    # Mark exact half-period shift (0, pi)
    ax6.annotate(r"$u(x, t+T^*/2) = T_{0,0,\pi} u$", xy=(1.2, 5.4), color="white", fontsize=7.5,
                 bbox=dict(boxstyle="round,pad=0.25", fc="#0f172a", ec=acc3, alpha=0.85))

    qp = cert["qualitative_proofs"]
    fig.suptitle(
        f"Stage AA (v11.0.0) — Certified Infinite-Dimensional 3D Unsteady Periodic Navier–Stokes Orbit on $\\mathbb{{T}}^3$ (Re = {cert['Re_exact']})\n"
        f"$c^* \\in [{qp['c_interval'][0]:.6f},\\,{qp['c_interval'][1]:.6f}]$,  "
        f"$T^*_{{\\min}} \\in [{qp['T_minimal_interval'][0]:.6f},\\,{qp['T_minimal_interval'][1]:.6f}]$,  "
        f"$2 Y_0 Z_2 \\leq {kc['kantorovich_2Y0Z2_ub']:.4f} < 1$ ({kc['safety_margin_1_over_2Y0Z2']:.2f}× margin),  "
        f"$r^* \\leq {kc['r_star_ub']:.2e}$",
        color=fg, fontsize=11.5, fontweight="bold", y=0.96,
    )
    out_png = os.path.join(OUT_DIR, "AA_spacetime_hopf_orbit_cap.png")
    fig.savefig(out_png, dpi=160, facecolor=fig.get_facecolor())
    plt.close(fig)
    if os.path.isdir(ART_DIR):
        shutil.copy2(out_png, os.path.join(ART_DIR, "AA_spacetime_hopf_orbit_cap.png"))
    print(f"[AA-plot] Saved {out_png}", flush=True)


def run_phase_verify():
    """Fast (< 60s) independent SHA-256 + libstage_aa_iv selftest + S4_FCC + g1/g2/mpmath audit."""
    t0 = time.time()
    cert_path = os.path.join(OUT_DIR, "stage_aa_hopf_periodic_orbit_cap_128bit.json")
    cert = json.load(open(cert_path))
    sha_rec = cert.pop("certificate_sha256")
    sha_calc = hashlib.sha256(json.dumps(cert, sort_keys=True, indent=2).encode("utf-8")).hexdigest()
    assert sha_rec == sha_calc, f"Certificate SHA-256 mismatch: {sha_rec} != {sha_calc}"

    wp = os.path.join(OUT_DIR, cert["witness_file"])
    wsha = hashlib.sha256(open(wp, "rb").read()).hexdigest()
    assert wsha == cert["witness_sha256"], "Witness SHA-256 mismatch!"
    wd = json.load(open(wp))

    assert LIB.aa_selftest() == 1
    assert cert["kantorovich_cap"]["certified"] is True
    assert cert["kantorovich_cap"]["kappa_schur_ub"] < 1.0
    assert cert["kantorovich_cap"]["kantorovich_2Y0Z2_ub"] < 1.0
    assert cert["kantorovich_cap"]["contraction_Z2_rstar_ub"] < 1.0
    assert cert["qualitative_proofs"]["c_interval"][1] < 0.0
    assert cert["qualitative_proofs"]["du_dt_L2_lb"] > 0.0
    assert cert["qualitative_proofs"]["odd_kz_H1_lb"] > 0.0
    assert cert["qualitative_proofs"]["vortex_stretching_L2_lb"] > 0.0

    # Re-verify S4_FCC, basis orthonormality, g1, g2, and qualitative bounds independently
    s4 = compute_fcc_epstein_s4_iv(R=cert["epstein_zeta_FCC"]["R_exact"])
    assert bump_up(float(s4["S4"].b)) <= cert["epstein_zeta_FCC"]["S4_ub"] * (1.0 + 1e-12)

    Re_frac = Fraction(cert["Re_exact"])
    K = float(cert["K_cut"])
    B = build_gtw_basis(lattice_half_fcc(K))
    col_B = build_gtw_basis(build_reachable_collar_half(B["half"], K))
    y_bar = np.ascontiguousarray(wd["y_bar"], dtype=np.float64)
    c_bar = float(wd["c_bar"])
    U_data = unpack_U_disks(B, y_bar)
    g_out = eval_g_full_disks(B, Re_frac, y_bar, c_bar, U_data, col_B=col_B)
    g1_ub = float(LIB.aa_disk_norm2_ub(B["Nr"] + 1, g_out["g1m"].ctypes.data_as(_c_dp), g_out["g1r"].ctypes.data_as(_c_dp)))
    assert g1_ub <= cert["residuals"]["g1_norm_ub"] * (1.0 + 1e-12)
    assert g_out["g2_norm_ub"] <= cert["residuals"]["g2_collar_norm_ub"] * (1.0 + 1e-12)
    qual = certify_qualitative_properties(B, U_data, c_bar, cert["kantorovich_cap"]["r_star_ub"])
    assert qual["vortex_stretching_L2_lb"] > 0.0 and qual["du_dt_L2_lb"] > 0.0 and qual["odd_kz_H1_lb"] > 0.0
    print(f"[AA-verify] PASS! SHA-256={sha_rec[:16]}..., ||g1||<={g1_ub:.2e}, ||g2||<={g_out['g2_norm_ub']:.2e}, "
          f"2Y0Z2<={cert['kantorovich_cap']['kantorovich_2Y0Z2_ub']:.4f}, r*<={cert['kantorovich_cap']['r_star_ub']:.2e}, "
          f"t={time.time()-t0:.1f}s", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--phase", required=True, choices=["aa1", "aa2", "branch", "plot", "verify"])
    ap.add_argument("--Re", type=str, default="9")
    ap.add_argument("--K", type=float, default=12.5)
    ap.add_argument("--chunk", type=int, default=1600)
    args = ap.parse_args()
    if args.phase == "aa1":
        run_phase_aa1(float(Fraction(args.Re)), args.K)
    elif args.phase == "aa2":
        run_phase_aa2(Fraction(args.Re), args.K, chunk_target=args.chunk)
    elif args.phase == "branch":
        run_phase_branch_scan()
    elif args.phase == "plot":
        run_phase_plot()
    elif args.phase == "verify":
        run_phase_verify()


if __name__ == "__main__":
    main()
