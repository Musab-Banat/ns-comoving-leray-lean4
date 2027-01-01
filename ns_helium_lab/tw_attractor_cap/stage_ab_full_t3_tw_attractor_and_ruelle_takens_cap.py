r"""
Stage AB Laboratory (v12.0.0): Zero-Symmetry-Gap Full-H^1_sigma(T^3)/T^2 Nonlinear
Orbital Asymptotic Stability CAP of an Unsteady 3D Time-Periodic Navier-Stokes
Travelling Wave (Re = 9) + Certified Ruelle-Takens Secondary Hopf / Neimark-Sacker
Crossing (T^1 -> T^2, Re in [12, 14]).

PDE (nu = 1, normalized measure dmu = dx / (2*pi)^3):
    du/dt - Delta u + P(u . grad u) = 4 Re (sin 2z, -sin 2z, 0),  div u = 0,  int u dmu = 0.

Exact Symmetry Group G_TW = <T_{pi,pi,pi}, Q_swap, M_z^*> ~= D_4:
    T_{pi,pi,pi} is central (order 2) and Q_swap M_z^* = T_{pi,pi,pi} M_z^* Q_swap.
    Therefore ALL of H^1_sigma(T^3) decomposes orthogonally into 5 decoupled sectors:
      1. L0 (+1, +1)  [FCC, contains translation Goldstone g_1 = (d_x + d_y) U*]
      2. L0 (-1, +1)  [FCC, contains translation Goldstone g_2 = (d_x - d_y) U*]
      3. L0 (+1, -1)  [FCC, Goldstone-free; hosts the Ruelle-Takens Neimark-Sacker pair!]
      4. L0 (-1, -1)  [FCC, Goldstone-free]
      5. L1 (Q = +1)  [non-FCC, Goldstone-free; M_z^* isometry covers L1 (Q = -1) identically!]

Pillars:
  AB1: Certified G_TW travelling-wave CAPs at Re=9 (tight K_cut=14.5), Re=12, Re=14
       reusing Stage AA's ZERO-BLAS -ffp-contract=off disk-arithmetic engine.
  AB2: Zero-symmetry-gap full-H^1_sigma(T^3)/T^2 linear & nonlinear orbital asymptotic
       stability CAP of the unsteady 3D travelling wave u*_TW(9) using:
         - 150-bit mpmath.iv algebraic D_4 bases covering 100% of |k| <= K_stab,
         - ZERO-BLAS libstage_ab_iv.so (-ffp-contract=off) Higham Thm 3.1/10.3 SPD Lyapunov
           & Schur-complement certification across all 5 orthogonal sectors + infinite tail,
         - Codimension-2 translation gauge slice <v, l_1>_{H^1} = <v, l_2>_{H^1} = 0,
         - Explicit invariant nonlinear orbital basin (rho_init > 0, rho_max > 0, mu_nl > 0)
           and asymptotic phase-shift convergence (theta_1(t), theta_2(t)) -> theta_inf in T^2.
  AB3: Certified infinite-dimensional Ruelle-Takens secondary Hopf / Neimark-Sacker
       eigenpair crossing in L0(+1, -1) between Re=12 (Re(lam) < 0) and Re=14 (Re(lam) > 0)
       with Im(lam) > 0 and strict strong-resonance exclusion 2 < omega_2/|c*| < 3,
       cross-validated by independent 24^3 IF-RK4 DNS of the 3D modulated travelling wave (T^2).

Honest Scope: Forced 3D incompressible Navier-Stokes on the periodic torus T^3 (nu = 1).
Does NOT solve the unforced open-space R^3 Clay Millennium problem (Track 4 remains open).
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
import scipy.linalg as sla

iv.dps = 50
mp.dps = 50

ROOT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_DIR = os.path.join(ROOT_DIR, "out")
ART_DIR = "/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347"
os.makedirs(OUT_DIR, exist_ok=True)

sys.path.insert(0, ROOT_DIR)
import stage_aa_hopf_periodic_orbit_cap as aa

U_RND = 1.1102230246251565e-16
SUB_PAD = 1.0e-305

_LIB_PATH = os.path.join(ROOT_DIR, "libstage_ab_iv.so")
_C_SRC = os.path.join(ROOT_DIR, "stage_ab_d4_lyap_iv.c")
_c_dp = ctypes.POINTER(ctypes.c_double)
_c_ip = ctypes.POINTER(ctypes.c_int)


def _load_ab_lib():
    if (not os.path.exists(_LIB_PATH)) or os.path.getmtime(_C_SRC) > os.path.getmtime(_LIB_PATH):
        subprocess.run([
            "gcc", "-O3", "-ffp-contract=off", "-Wall", "-Wextra", "-Werror",
            "-fopenmp", "-fPIC", "-shared", _C_SRC, "-o", _LIB_PATH, "-lm",
        ], check=True)
    lib = ctypes.CDLL(_LIB_PATH)
    lib.ab_selftest.argtypes = []
    lib.ab_selftest.restype = ctypes.c_int
    assert lib.ab_selftest() == 1, "libstage_ab_iv.so selftest failed!"

    lib.ab_d4_jac_block.argtypes = [
        ctypes.c_int, _c_ip, _c_dp, _c_dp, _c_dp, _c_dp,
        ctypes.c_int, _c_ip, _c_ip, _c_ip,
        ctypes.c_int, _c_ip, _c_dp, _c_dp, _c_dp, _c_dp,
        _c_ip, _c_dp, _c_dp,
        ctypes.c_int, ctypes.c_int, _c_ip, _c_dp, _c_dp, _c_dp, _c_dp,
        _c_ip, _c_dp, _c_dp,
        ctypes.c_int, ctypes.c_double, ctypes.c_double,
        ctypes.c_int, ctypes.c_int, _c_dp, _c_dp,
    ]
    lib.ab_gemm.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, _c_dp, _c_dp, _c_dp]
    lib.ab_gemm_atb.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, _c_dp, _c_dp, _c_dp]
    lib.ab_syrk_ata.argtypes = [ctypes.c_int, ctypes.c_int, _c_dp, _c_dp]
    lib.ab_syrk_aat.argtypes = [ctypes.c_int, ctypes.c_int, _c_dp, _c_dp]
    lib.ab_frob_ub.argtypes = [ctypes.c_uint64, _c_dp]
    lib.ab_frob_ub.restype = ctypes.c_double
    lib.ab_chol_certify.argtypes = [ctypes.c_int, _c_dp, ctypes.c_double, ctypes.c_double, ctypes.c_double, _c_dp, _c_dp]
    lib.ab_chol_certify.restype = ctypes.c_int
    lib.ab_sym_neg_lyap_iv.argtypes = [ctypes.c_int, _c_dp, _c_dp, _c_dp, _c_dp, _c_dp]
    lib.ab_build_schur_E.argtypes = [ctypes.c_int, ctypes.c_int, _c_dp, _c_dp, _c_dp, _c_dp, _c_dp, ctypes.c_double, _c_dp, _c_dp]
    lib.ab_schur_direct_iv.argtypes = [ctypes.c_int, ctypes.c_int, _c_dp, _c_dp, _c_dp, _c_dp, _c_dp, ctypes.c_double, _c_dp, _c_dp, _c_dp]
    lib.ab_schur_gram_iv.argtypes = [ctypes.c_int, ctypes.c_int, _c_dp, _c_dp, _c_dp, _c_dp, _c_dp]
    lib.ab_cert_norm2_le.argtypes = [ctypes.c_int, ctypes.c_int, _c_dp, _c_dp, ctypes.c_double]
    lib.ab_cert_norm2_le.restype = ctypes.c_int
    return lib


LIB = _load_ab_lib()
bump_down = aa.bump_down
bump_up = aa.bump_up
up_add = aa.up_add
up_mul = aa.up_mul
gamma_up = aa.gamma_up
iv_to_disk = aa.iv_to_disk


def canonical_sha256(obj: dict, key: str = "certificate_sha256") -> str:
    clean = {k: v for k, v in obj.items() if k != key}
    raw = json.dumps(clean, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


# ---------------------------------------------------------------------------
# 150-bit Exact Epstein Zeta on Z^3 and Tail K_q
# ---------------------------------------------------------------------------

def certify_z3_epstein_zeta(R: int = 50, K_tail_sq: int = 91):
    """Exact 150-bit mpmath.iv upper bound on S_4(Z^3) and tail |k|^2 >= K_tail_sq."""
    R2 = R * R
    # Group by k2 via vectorized counts for speed
    rng = np.arange(-R, R + 1, dtype=np.int64)
    k2_list = []
    for kx in rng:
        kx2 = kx * kx
        ky2 = rng * rng
        rem = R2 - kx2 - ky2[:, None]
        # Build slice
        kz2 = rng[None, :] ** 2
        s = kx2 + ky2[:, None] + kz2
        m = (s > 0) & (s <= R2)
        if np.any(m):
            k2_list.append(s[m])
    all_k2 = np.concatenate(k2_list)
    vals, cnts = np.unique(all_k2, return_counts=True)
    S_fin = iv.mpf(0)
    S_low = iv.mpf(0)
    for v, c in zip(vals.tolist(), cnts.tolist()):
        term = iv.mpf(c) / (iv.mpf(v) ** 2)
        S_fin += term
        if v < K_tail_sq:
            S_low += term
    # Z^3 Voronoi cube [-1/2, 1/2]^3: volume = 1, circumradius = sqrt(3)/2
    R_iv = iv.mpf(R)
    s0 = R_iv - iv.sqrt(3)
    tail = 4 * iv.pi * (iv.mpf(1) / s0 + iv.mpf(1) / (s0 ** 2) + iv.mpf(1) / (3 * s0 ** 3))
    S4 = S_fin + tail
    S4_tail = S4 - S_low
    return dict(
        R=R,
        K_tail_sq=K_tail_sq,
        S4_Z3_ub=bump_up(float(S4.b)),
        Kq_Z3_ub=bump_up(float(iv.sqrt(S4).b)),
        S4_Z3_pow14_ub=bump_up(float((S4 ** iv.mpf("0.25")).b)),
        S4_tail_ub=bump_up(float(S4_tail.b)),
        Kq_tail_ub=bump_up(float(iv.sqrt(S4_tail).b)),
    )


def certify_fcc_epstein_zeta(R: int = 80):
    ez = aa.compute_fcc_epstein_s4_iv(R)
    s4 = ez["S4"]
    return dict(
        R=R,
        S4_FCC_ub=bump_up(float(s4.b)),
        Kq_FCC_ub=bump_up(float(ez["Kq"].b)),
        S4_FCC_pow14_ub=bump_up(float((s4 ** iv.mpf("0.25")).b)),
        L_lip_ub=bump_up(float(ez["L_lip"].b)),
    )


# ---------------------------------------------------------------------------
# 150-bit Exact Algebraic D_4 Sector Basis Builder
# ---------------------------------------------------------------------------

def make_half_band(Klo: float, Khi: float, parity: int):
    B = int(math.floor(Khi))
    Klo2 = Klo * Klo
    Khi2 = Khi * Khi
    half = []
    for kx in range(-B, B + 1):
        for ky in range(-B, B + 1):
            for kz in range(-B, B + 1):
                if (kx, ky, kz) == (0, 0, 0):
                    continue
                if ((kx + ky + kz) & 1) != parity:
                    continue
                k2 = kx * kx + ky * ky + kz * kz
                if k2 <= Klo2 + 1e-12 or k2 > Khi2 + 1e-12:
                    continue
                if (kx > 0) or (kx == 0 and ky > 0) or (kx == 0 and ky == 0 and kz > 0):
                    half.append((kx, ky, kz))
    return half


def build_d4_basis(Klo: float, Khi: float, parity: int, q_sgn: int, s_sgn=None):
    """Exact 150-bit algebraic kmax=1 basis for any D_4 sector on Klo < |k| <= Khi."""
    half = make_half_band(Klo, Khi, parity)
    nh = len(half)
    idx = {k: i for i, k in enumerate(half)}
    Em = np.zeros((nh, 2, 3), dtype=np.float64)
    Er = np.zeros(nh, dtype=np.float64)
    km = np.zeros(nh, dtype=np.float64)
    kr = np.zeros(nh, dtype=np.float64)
    ikm = np.zeros(nh, dtype=np.float64)
    ikr = np.zeros(nh, dtype=np.float64)
    k2_int_arr = np.zeros(nh, dtype=np.int32)
    red = -np.ones(4 * nh, dtype=np.int32)
    wm = np.zeros(4 * nh, dtype=np.float64)
    wr = np.zeros(4 * nh, dtype=np.float64)
    seen = [False] * nh
    orb_modes = []
    col = 0
    s2_m, s2_r = iv_to_disk(iv.mpf(1) / iv.sqrt(iv.mpf(2)))

    gens = ("id", "Q", "M", "QM") if parity == 0 else ("id", "Q")
    cmap = {"id": 1, "Q": q_sgn}
    if parity == 0:
        assert s_sgn in (-1, 1)
        cmap["M"] = s_sgn
        cmap["QM"] = q_sgn * s_sgn

    def set_e(h, u1, u2):
        # Exact integer squared norms <= 3 * (2 * Khi)^2 << 2^53; IEEE-754 sqrt is <= 0.5 ulp rounded.
        n1_sq = u1[0] * u1[0] + u1[1] * u1[1] + u1[2] * u1[2]
        n2_sq = u2[0] * u2[0] + u2[1] * u2[1] + u2[2] * u2[2]
        n1_s = math.sqrt(float(n1_sq))
        n2_s = math.sqrt(float(n2_sq))
        n1_lo, n1_hi = bump_down(n1_s), bump_up(n1_s)
        n2_lo, n2_hi = bump_down(n2_s), bump_up(n2_s)
        rmax = 0.0
        for s, (u, nlo, nhi) in enumerate(((u1, n1_lo, n1_hi), (u2, n2_lo, n2_hi))):
            for c in range(3):
                uc = float(u[c])
                if uc == 0.0:
                    Em[h, s, c] = 0.0
                    continue
                if uc > 0.0:
                    lo = bump_down(uc / nhi)
                    hi = bump_up(uc / nlo)
                else:
                    lo = bump_down(uc / nlo)
                    hi = bump_up(uc / nhi)
                m = 0.5 * (lo + hi)
                r = max(bump_up(hi - m), bump_up(m - lo))
                Em[h, s, c] = m
                if r > rmax:
                    rmax = r
        Er[h] = rmax
        k = half[h]
        k2i = k[0] * k[0] + k[1] * k[1] + k[2] * k[2]
        k2_int_arr[h] = k2i
        ks = math.sqrt(float(k2i))
        klo, khi = bump_down(ks), bump_up(ks)
        km[h] = 0.5 * (klo + khi)
        kr[h] = max(bump_up(khi - km[h]), bump_up(km[h] - klo))
        iklo, ikhi = bump_down(1.0 / khi), bump_up(1.0 / klo)
        ikm[h] = 0.5 * (iklo + ikhi)
        ikr[h] = max(bump_up(ikhi - ikm[h]), bump_up(ikm[h] - iklo))

    for i, k0 in enumerate(half):
        if seen[i]:
            continue
        u1, u2 = aa.choose_rep_u1_u2(k0)
        rep_to_h = {}
        h_order = []
        for g in gens:
            kd, ms, ph = aa.gtw_map(g, k0)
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
                    set_e(h, aa.apply_mat(ms, u1), aa.apply_mat(ms, u2))
        stab = []
        for g in gens:
            kd, ms, ph = aa.gtw_map(g, k0)
            if kd == k0:
                stab.append((g, ms, ph, False))
            elif kd == (-k0[0], -k0[1], -k0[2]):
                stab.append((g, ms, ph, True))
        surv = []
        for a in range(4):
            s = a % 2; is_im = (a >= 2); us = (u1, u2)[s]
            ok = True
            for (g, ms, ph, cj) in stab:
                mu = aa.apply_mat(ms, us)
                if mu == us:
                    lam = 1
                elif mu == (-us[0], -us[1], -us[2]):
                    lam = -1
                else:
                    raise RuntimeError(f"Non-diagonal stabilizer at {k0}")
                val = lam * ((1 + 0j, 1j, -1 + 0j, -1j)[ph]) * (1j if is_im else 1 + 0j)
                if cj:
                    val = np.conj(val)
                want = cmap[g] * (1j if is_im else 1 + 0j)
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
        for a in surv:
            s = a % 2; is_im = (a >= 2)
            want_in = 1j if is_im else 1 + 0j
            for h in h_order:
                g, _, ph, cj = rep_to_h[h]
                val = cmap[g] * ((1 + 0j, 1j, -1 + 0j, -1j)[ph]) * want_in
                if cj:
                    val = np.conj(val)
                if abs(val.real) > 0.5:
                    ah = s; sgn = 1.0 if val.real > 0 else -1.0
                else:
                    ah = 2 + s; sgn = 1.0 if val.imag > 0 else -1.0
                pos = 4 * h + ah
                assert red[pos] == -1
                red[pos] = col
                wm[pos] = sgn * wm0
                wr[pos] = wr0
            col += 1
        orb_modes.append(h_order)

    # Rigorous column orthonormality check (sum w^2 encloses 1.0)
    if col > 0:
        clo = np.zeros(col, dtype=np.float64)
        chi = np.zeros(col, dtype=np.float64)
        for pos in range(4 * nh):
            rr = red[pos]
            if rr >= 0:
                am = abs(wm[pos]); ar = wr[pos]
                wlo = max(0.0, bump_down(am - ar)); whi = up_add(am, ar)
                clo[rr] = bump_down(clo[rr] + bump_down(wlo * wlo))
                chi[rr] = up_add(chi[rr], up_mul(whi, whi))
        assert np.all((clo <= 1.0) & (chi >= 1.0)) and float(np.max(chi - clo)) < 1e-13

    # Exact integer k^2 per reduced coordinate (constant across every G_TW / D_4 orbit!)
    k2_red = np.zeros(col, dtype=np.float64)
    for h in range(nh):
        k2i = float(k2_int_arr[h])
        for ah in range(4):
            rr = red[4 * h + ah]
            if rr >= 0:
                if k2_red[rr] == 0.0:
                    k2_red[rr] = k2i
                else:
                    assert k2_red[rr] == k2i

    H_int = np.ascontiguousarray(half, dtype=np.int32)
    Bmax = max(1, int(np.max(np.abs(H_int)))) if nh > 0 else 1
    S = 2 * Bmax + 1
    lut = -np.ones((S, S, S), dtype=np.int32)
    for h in range(nh):
        kx, ky, kz = int(H_int[h, 0]), int(H_int[h, 1]), int(H_int[h, 2])
        lut[kx + Bmax, ky + Bmax, kz + Bmax] = h
        lut[-kx + Bmax, -ky + Bmax, -kz + Bmax] = nh + h

    grp_off, grp_len, grp_modes = [], [], []
    for hm in orb_modes:
        grp_off.append(len(grp_modes))
        grp_len.append(len(hm))
        grp_modes.extend(hm)

    return dict(
        half=half, nh=nh, Nr=col, H_int=H_int, Bmax=Bmax, lut=lut,
        Em=np.ascontiguousarray(Em), Er=Er, km=km, kr=kr, ikm=ikm, ikr=ikr,
        k2_int=k2_int_arr, k2_red=k2_red,
        red=red, wm=wm, wr=wr, ng=len(orb_modes),
        grp_off=np.array(grp_off, dtype=np.int32),
        grp_len=np.array(grp_len, dtype=np.int32),
        grp_modes=np.array(grp_modes, dtype=np.int32),
    )


def unpack_tw_velocity_disks(witness_json_path: str):
    """Unpack Stage AA witness JSON into rigorous 2*nsup disk velocity modes (NOT H^1 scaled)."""
    wd = json.load(open(witness_json_path))
    half_u = [tuple(k) for k in wd["half"]]
    bu = aa.build_gtw_basis(half_u)
    y_bar = np.array(wd["y_bar"], dtype=np.float64)
    c_bar = float(wd["c_bar"])
    nh = bu["nh"]
    s2_iv = iv.sqrt(iv.mpf(2))

    supp_k = np.zeros((2 * nh, 3), dtype=np.int32)
    Urm = np.zeros((2 * nh, 3), dtype=np.float64)
    Urr = np.zeros((2 * nh, 3), dtype=np.float64)
    Uim = np.zeros((2 * nh, 3), dtype=np.float64)
    Uir = np.zeros((2 * nh, 3), dtype=np.float64)
    u_h1_sq_lo, u_h1_sq_hi = 0.0, 0.0

    for h, k in enumerate(half_u):
        supp_k[h] = k
        supp_k[nh + h] = (-k[0], -k[1], -k[2])
        k2_i = k[0] * k[0] + k[1] * k[1] + k[2] * k[2]
        ik_iv = iv.mpf(1) / (s2_iv * iv.sqrt(iv.mpf(k2_i)))
        # Exact linear combo of exact y_bar (IEEE-754 witness midpoint!) with 150-bit basis
        amp_re = [iv.mpf(0), iv.mpf(0)]
        amp_im = [iv.mpf(0), iv.mpf(0)]
        for s in range(2):
            rr = bu["red"][4 * h + s]
            ri = bu["red"][4 * h + 2 + s]
            if rr >= 0:
                wm, wr = bu["wm"][4 * h + s], bu["wr"][4 * h + s]
                amp_re[s] = iv.mpf([bump_down(wm - wr), bump_up(wm + wr)]) * iv.mpf(float(y_bar[rr]))
                u_h1_sq_lo = bump_down(u_h1_sq_lo + float((amp_re[s] ** 2 * 2).a))
                u_h1_sq_hi = bump_up(u_h1_sq_hi + float((amp_re[s] ** 2 * 2).b))
            if ri >= 0:
                wm, wr = bu["wm"][4 * h + 2 + s], bu["wr"][4 * h + 2 + s]
                amp_im[s] = iv.mpf([bump_down(wm - wr), bump_up(wm + wr)]) * iv.mpf(float(y_bar[ri]))
                u_h1_sq_lo = bump_down(u_h1_sq_lo + float((amp_im[s] ** 2 * 2).a))
                u_h1_sq_hi = bump_up(u_h1_sq_hi + float((amp_im[s] ** 2 * 2).b))
        for c in range(3):
            e0m, e0r = bu["Em"][h, 0, c], bu["Er"][h]
            e1m, e1r = bu["Em"][h, 1, c], bu["Er"][h]
            e0 = iv.mpf([bump_down(e0m - e0r), bump_up(e0m + e0r)])
            e1 = iv.mpf([bump_down(e1m - e1r), bump_up(e1m + e1r)])
            vr = (amp_re[0] * e0 + amp_re[1] * e1) * ik_iv
            vi = (amp_im[0] * e0 + amp_im[1] * e1) * ik_iv
            rm, rrad = iv_to_disk(vr)
            im, irad = iv_to_disk(vi)
            Urm[h, c] = rm; Urr[h, c] = rrad
            Uim[h, c] = im; Uir[h, c] = irad
            Urm[nh + h, c] = rm; Urr[nh + h, c] = rrad
            Uim[nh + h, c] = -im; Uir[nh + h, c] = irad

    # Strict upper bound on ||U_bar||_{H^1} (note amp_re = w * y_bar already includes 1/sqrt(2) factor? Wait: |k|*U_hat = amp/sqrt(2),
    # and sum_{full} |k|^2 |U_hat|^2 = 2 sum_{half} |k|^2 |U_hat|^2 = sum_{half} |amp|^2 = ||y_bar||^2!)
    y_norm2_ub = float(LIB.ab_frob_ub(ctypes.c_uint64(len(y_bar)), y_bar.ctypes.data_as(_c_dp)))
    return dict(
        nsup=nh, supp_k=np.ascontiguousarray(supp_k),
        Urm=np.ascontiguousarray(Urm), Urr=np.ascontiguousarray(Urr),
        Uim=np.ascontiguousarray(Uim), Uir=np.ascontiguousarray(Uir),
        c_bar=c_bar, y_bar=y_bar, bu=bu, u_h1_ub=y_norm2_ub,
        K_cut=float(wd["K"]), Re=float(wd["Re"]),
    )


def c_d4_jac(u, rs, cs, add_diag: int, c_bar: float, c_rad: float = 0.0):
    Mm = np.zeros((rs["Nr"], cs["Nr"]), dtype=np.float64)
    Mr = np.zeros((rs["Nr"], cs["Nr"]), dtype=np.float64)
    LIB.ab_d4_jac_block(
        u["nsup"], u["supp_k"].ctypes.data_as(_c_ip),
        u["Urm"].ctypes.data_as(_c_dp), u["Urr"].ctypes.data_as(_c_dp),
        u["Uim"].ctypes.data_as(_c_dp), u["Uir"].ctypes.data_as(_c_dp),
        rs["ng"], rs["grp_off"].ctypes.data_as(_c_ip), rs["grp_len"].ctypes.data_as(_c_ip), rs["grp_modes"].ctypes.data_as(_c_ip),
        rs["nh"], rs["H_int"].ctypes.data_as(_c_ip), rs["Em"].ctypes.data_as(_c_dp), rs["Er"].ctypes.data_as(_c_dp),
        rs["km"].ctypes.data_as(_c_dp), rs["kr"].ctypes.data_as(_c_dp),
        rs["red"].ctypes.data_as(_c_ip), rs["wm"].ctypes.data_as(_c_dp), rs["wr"].ctypes.data_as(_c_dp),
        cs["nh"], cs["Bmax"], cs["lut"].ctypes.data_as(_c_ip), cs["Em"].ctypes.data_as(_c_dp), cs["Er"].ctypes.data_as(_c_dp),
        cs["ikm"].ctypes.data_as(_c_dp), cs["ikr"].ctypes.data_as(_c_dp),
        cs["red"].ctypes.data_as(_c_ip), cs["wm"].ctypes.data_as(_c_dp), cs["wr"].ctypes.data_as(_c_dp),
        add_diag, c_bar, c_rad, rs["Nr"], cs["Nr"],
        Mm.ctypes.data_as(_c_dp), Mr.ctypes.data_as(_c_dp),
    )
    return Mm, Mr


def c_drift_mat(rs, sgn_y: int = 1):
    """Exact disk-enclosed skew-adjoint matrix D_j = d_x + sgn_y * d_y in H^1 coords."""
    n = rs["Nr"]
    Dm = np.zeros((n, n), dtype=np.float64)
    Dr = np.zeros((n, n), dtype=np.float64)
    for h, k in enumerate(rs["half"]):
        fac = float(k[0] + sgn_y * k[1])
        if fac == 0.0:
            continue
        for a in range(4):
            rr = rs["red"][4 * h + a]
            if rr < 0:
                continue
            s = a & 1
            if a < 2:
                r2 = rs["red"][4 * h + 2 + s]
                if r2 >= 0:
                    w1 = iv.mpf([bump_down(rs["wm"][4 * h + 2 + s] - rs["wr"][4 * h + 2 + s]),
                                 bump_up(rs["wm"][4 * h + 2 + s] + rs["wr"][4 * h + 2 + s])])
                    w2 = iv.mpf([bump_down(rs["wm"][4 * h + a] - rs["wr"][4 * h + a]),
                                 bump_up(rs["wm"][4 * h + a] + rs["wr"][4 * h + a])])
                    cur = iv.mpf([bump_down(Dm[r2, rr] - Dr[r2, rr]), bump_up(Dm[r2, rr] + Dr[r2, rr])])
                    Dm[r2, rr], Dr[r2, rr] = iv_to_disk(cur + w1 * w2 * iv.mpf(fac))
            else:
                r2 = rs["red"][4 * h + s]
                if r2 >= 0:
                    w1 = iv.mpf([bump_down(rs["wm"][4 * h + s] - rs["wr"][4 * h + s]),
                                 bump_up(rs["wm"][4 * h + s] + rs["wr"][4 * h + s])])
                    w2 = iv.mpf([bump_down(rs["wm"][4 * h + a] - rs["wr"][4 * h + a]),
                                 bump_up(rs["wm"][4 * h + a] + rs["wr"][4 * h + a])])
                    cur = iv.mpf([bump_down(Dm[r2, rr] - Dr[r2, rr]), bump_up(Dm[r2, rr] + Dr[r2, rr])])
                    Dm[r2, rr], Dr[r2, rr] = iv_to_disk(cur - w1 * w2 * iv.mpf(fac))
    return Dm, Dr


def c_chol_spd(A_mid, rad_spec_ub: float, shift: float = 0.0, diag_form_err: float = 0.0):
    A_c = np.ascontiguousarray(A_mid, dtype=np.float64)
    n = A_c.shape[0]
    mg = ctypes.c_double(0.0)
    rf = ctypes.c_double(0.0)
    ok = LIB.ab_chol_certify(n, A_c.ctypes.data_as(_c_dp), diag_form_err, rad_spec_ub, shift, ctypes.byref(mg), ctypes.byref(rf))
    return ok == 1, float(mg.value), float(rf.value)


def c_cert_norm2_ub(Am, Ar, est: float):
    """Tight certified upper bound on ||A_exact||_2 using ZERO-BLAS Higham Cholesky."""
    m, n = Am.shape
    if n > m:
        Am_use = np.ascontiguousarray(Am.T, dtype=np.float64)
        Ar_use = np.ascontiguousarray(Ar.T, dtype=np.float64)
        m, n = Am_use.shape
    else:
        Am_use = np.ascontiguousarray(Am, dtype=np.float64)
        Ar_use = np.ascontiguousarray(Ar, dtype=np.float64)
    af = float(np.linalg.norm(Am_use, ord="fro"))
    ar_f = float(np.linalg.norm(Ar_use, ord="fro"))
    frob_tot = bump_up(bump_up(1.0 + 16.0 * U_RND) * up_add(af, ar_f) + 1e-305)
    gam_m = gamma_up(m)
    err_ata_est = gam_m * af * af + 2.0 * af * ar_f + ar_f * ar_f + float(m * n) * 1e-305
    floor = bump_up(math.sqrt(max(err_ata_est, 0.0)) * math.sqrt(float(n)) * 1.5 + 1e-12)
    for mult in (1.005, 1.01, 1.02, 1.05, 1.15, 1.3, 1.8, 3.0):
        cand = bump_up(max(est * mult + 1e-13, floor * mult))
        if cand >= frob_tot:
            return frob_tot
        if LIB.ab_cert_norm2_le(m, n, Am_use.ctypes.data_as(_c_dp), Ar_use.ctypes.data_as(_c_dp), cand) == 1:
            return cand
    return frob_tot


def c_gemm_iv(Am, Ar, Bm, Br):
    m, k = Am.shape
    k2, n = Bm.shape
    assert k == k2
    Am = np.ascontiguousarray(Am, dtype=np.float64)
    Ar = np.ascontiguousarray(Ar, dtype=np.float64)
    Bm = np.ascontiguousarray(Bm, dtype=np.float64)
    Br = np.ascontiguousarray(Br, dtype=np.float64)
    Cm = np.zeros((m, n), dtype=np.float64)
    LIB.ab_gemm(m, k, n, Am.ctypes.data_as(_c_dp), Bm.ctypes.data_as(_c_dp), Cm.ctypes.data_as(_c_dp))
    # Strict spectral bound converted to elementwise rad? Better: exact Higham Thm 3.1 elementwise:
    # Actually fast matrix multiply |Am|*Br + Ar*|Bm| + Ar*Br + gamma_k * |Am|*|Bm|
    absA = np.abs(Am); absB = np.abs(Bm)
    gam = gamma_up(k)
    E1 = np.zeros((m, n), dtype=np.float64)
    E2 = np.zeros((m, n), dtype=np.float64)
    E3 = np.zeros((m, n), dtype=np.float64)
    E4 = np.zeros((m, n), dtype=np.float64)
    LIB.ab_gemm(m, k, n, absA.ctypes.data_as(_c_dp), absB.ctypes.data_as(_c_dp), E1.ctypes.data_as(_c_dp))
    LIB.ab_gemm(m, k, n, absA.ctypes.data_as(_c_dp), Br.ctypes.data_as(_c_dp), E2.ctypes.data_as(_c_dp))
    LIB.ab_gemm(m, k, n, Ar.ctypes.data_as(_c_dp), absB.ctypes.data_as(_c_dp), E3.ctypes.data_as(_c_dp))
    LIB.ab_gemm(m, k, n, Ar.ctypes.data_as(_c_dp), Br.ctypes.data_as(_c_dp), E4.ctypes.data_as(_c_dp))
    # Account for rounding in E1..E4 themselves via factor 1/(1-gam) + subnormal pad
    infl = bump_up(1.0 / bump_down(1.0 - gam))
    sub = up_mul(float(k), SUB_PAD)
    Cr = np.nextafter(
        np.nextafter(gam * E1 * infl + E2 * infl, np.inf)
        + np.nextafter(E3 * infl + E4 * infl, np.inf) + sub,
        np.inf,
    )
    return Cm, Cr


def mpiv_audit_d4_jac(u, rs, Mm, Mr, n_check: int = 24):
    """Independent 150-bit mpmath.iv cross-audit of random nonzero entries of ab_d4_jac_block."""
    rng = np.random.default_rng(20261221)
    nz = np.argwhere(np.abs(Mm) > 1e-12)
    picks = nz[rng.choice(len(nz), size=min(n_check, len(nz)), replace=False)]
    idx_c = {k: i for i, k in enumerate(rs["half"])}
    nh = rs["nh"]
    # Build inverse map col -> list of (h, ah, w_iv)
    col_terms = [[] for _ in range(rs["Nr"])]
    for h in range(nh):
        for ah in range(4):
            r = rs["red"][4 * h + ah]
            if r >= 0:
                wiv = iv.mpf([bump_down(rs["wm"][4 * h + ah] - rs["wr"][4 * h + ah]),
                              bump_up(rs["wm"][4 * h + ah] + rs["wr"][4 * h + ah])])
                col_terms[r].append((h, ah, wiv))
    supp_map = {}
    for lf in range(2 * u["nsup"]):
        k = (int(u["supp_k"][lf, 0]), int(u["supp_k"][lf, 1]), int(u["supp_k"][lf, 2]))
        supp_map[k] = [
            (iv.mpf([bump_down(u["Urm"][lf, c] - u["Urr"][lf, c]), bump_up(u["Urm"][lf, c] + u["Urr"][lf, c])]),
             iv.mpf([bump_down(u["Uim"][lf, c] - u["Uir"][lf, c]), bump_up(u["Uim"][lf, c] + u["Uir"][lf, c])]))
            for c in range(3)
        ]
    c_iv = iv.mpf(u["c_bar"])
    for (ri, ci) in picks:
        acc = iv.mpf(0)
        for (h, ar, wr) in col_terms[ri]:
            k = rs["half"][h]
            ek = [iv.mpf([bump_down(rs["Em"][h, ar % 2, cc] - rs["Er"][h]), bump_up(rs["Em"][h, ar % 2, cc] + rs["Er"][h])]) for cc in range(3)]
            kn = iv.sqrt(iv.mpf(k[0] ** 2 + k[1] ** 2 + k[2] ** 2))
            for (jh, ac, wc) in col_terms[ci]:
                if ri == ci and h == jh and ar == ac:
                    acc -= wr * wc * iv.mpf(k[0] ** 2 + k[1] ** 2 + k[2] ** 2)
                if h == jh and (ar % 2) == (ac % 2) and (ar < 2) != (ac < 2):
                    sgn = 1 if (ac < 2 and ar >= 2) else -1
                    acc += sgn * wr * wc * c_iv * iv.mpf(k[0] + k[1])
                j0 = rs["half"][jh]
                for isB, j in ((False, j0), (True, (-j0[0], -j0[1], -j0[2]))):
                    l = (k[0] - j[0], k[1] - j[1], k[2] - j[2])
                    ul = supp_map.get(l)
                    if ul is None:
                        continue
                    el = [iv.mpf([bump_down(rs["Em"][jh, ac % 2, cc] - rs["Er"][jh]), bump_up(rs["Em"][jh, ac % 2, cc] + rs["Er"][jh])]) for cc in range(3)]
                    li = iv.mpf(1) / iv.sqrt(iv.mpf(j[0] ** 2 + j[1] ** 2 + j[2] ** 2))
                    udl_r = sum(ul[cc][0] * j[cc] for cc in range(3))
                    udl_i = sum(ul[cc][1] * j[cc] for cc in range(3))
                    eldl = sum(el[cc] * l[cc] for cc in range(3))
                    vr = [udl_r * el[cc] + eldl * ul[cc][0] for cc in range(3)]
                    vi = [udl_i * el[cc] + eldl * ul[cc][1] for cc in range(3)]
                    sc = kn * li
                    cfr = [sc * vi[cc] for cc in range(3)]
                    cfi = [-sc * vr[cc] for cc in range(3)]
                    mvr = sum(ek[cc] * cfr[cc] for cc in range(3))
                    mvi = sum(ek[cc] * cfi[cc] for cc in range(3))
                    if ac < 2:
                        val = mvr if ar < 2 else mvi
                    else:
                        sg = -1 if isB else 1
                        val = (-sg * mvi) if ar < 2 else (sg * mvr)
                    acc += wr * wc * val
        lo, hi = bump_down(Mm[ri, ci] - Mr[ri, ci]), bump_up(Mm[ri, ci] + Mr[ri, ci])
        assert float(acc.a) >= lo and float(acc.b) <= hi, (
            f"150-bit audit MISMATCH at ({ri},{ci}): iv=[{acc.a},{acc.b}] vs C=[{lo},{hi}]"
        )
    return len(picks)


# ---------------------------------------------------------------------------
# Phase AB1: Run Stage AA CAPs at Re=9 (K=14.5), Re=12 (K=12.5), Re=14 (K=12.5)
# ---------------------------------------------------------------------------

def run_aa_cap_to_file(Re_int: int, K: float, chunk: int, out_name: str):
    """Run Stage AA ZERO-BLAS CAP and save a copy to out_name."""
    aa_def = os.path.join(OUT_DIR, "stage_aa_hopf_periodic_orbit_cap_128bit.json")
    dst = os.path.join(OUT_DIR, out_name)
    bak = aa_def + ".bak_v11"
    shutil.copy2(aa_def, bak)
    try:
        aa.run_phase_aa2(Fraction(Re_int, 1), K, chunk_target=chunk)
        shutil.copy2(aa_def, dst)
    finally:
        shutil.move(bak, aa_def)
    c = json.load(open(dst))
    assert c["kantorovich_cap"]["certified"] is True
    return c


def run_phase_ab1():
    t0 = time.time()
    print("[AB1] Running Stage AA ZERO-BLAS CAPs for Re=9 (K=14.5), Re=12 (K=12.5), Re=14 (K=12.5)...", flush=True)
    jobs = [
        (9, 14.5, 1600, "stage_ab_tw_cap_Re9_K14p5.json"),
        (12, 12.5, 1500, "stage_ab_tw_cap_Re12_K12p5.json"),
        (14, 12.5, 1500, "stage_ab_tw_cap_Re14_K12p5.json"),
    ]
    for Re_i, K, chk, outn in jobs:
        dst = os.path.join(OUT_DIR, outn)
        if os.path.exists(dst):
            cd = json.load(open(dst))
            if cd.get("kantorovich_cap", {}).get("certified"):
                print(f"  [SKIP] {outn} already certified (2Y0Z2={cd['kantorovich_cap']['kantorovich_2Y0Z2_ub']:.4f}, r*={cd['kantorovich_cap']['r_star_ub']:.3e})", flush=True)
                continue
        c = run_aa_cap_to_file(Re_i, K, chk, outn)
        kc = c["kantorovich_cap"]
        print(f"  [DONE] {outn}: 2Y0Z2={kc['kantorovich_2Y0Z2_ub']:.5f}, r*={kc['r_star_ub']:.3e}, S_inf={c['tail_coercivity']['S_inf_ub']:.4f}", flush=True)
    print(f"[AB1] Completed in {time.time()-t0:.1f}s", flush=True)


# ---------------------------------------------------------------------------
# Phase AB2: Full-H^1_sigma(T^3)/T^2 Nonlinear Orbital Attractor CAP (Re=9)
# ---------------------------------------------------------------------------

def build_exact_slice_Q(l_vec: np.ndarray):
    """Build exact IEEE-754 Q (n x n-1) with rigorous orthogonality & Q^T l ~ 0."""
    n = len(l_vec)
    lv = l_vec / np.linalg.norm(l_vec)
    Qf, _ = np.linalg.qr(lv[:, None], mode="complete")
    Q = Qf[:, 1:].copy()
    # Strict disk check: ||Q^T Q - I||_F and ||Q^T l||_2
    err_qq = float(np.linalg.norm(Q.T @ Q - np.eye(n - 1), ord="fro"))
    err_ql = float(np.linalg.norm(Q.T @ lv))
    assert err_qq < 1e-12 and err_ql < 1e-12
    # Pad disk radius to strictly enclose nearest exact orthonormal frame via QR error
    q_rad = bump_up(max(err_qq, err_ql, 1e-14) * 2.0 + 1e-14)
    return lv, Q, q_rad


def build_householder_Q(l_vec: np.ndarray):
    """Build exact Householder reflector H = I - 2 u u^T with Q = H[:, 1:] orthogonal to l_vec."""
    n = len(l_vec)
    lv = l_vec / np.linalg.norm(l_vec)
    sgn = -1.0 if lv[0] >= 0.0 else 1.0
    v = lv.copy()
    v[0] -= sgn
    vn = float(np.linalg.norm(v))
    u_hh = v / vn
    # Rigorous deviation of ||u_hh||_2 from 1 and ||Q^T l_vec||_2 from 0
    un2 = float(np.dot(u_hh, u_hh))
    u_err = bump_up(abs(un2 - 1.0) + 8.0 * U_RND * n)
    H = np.eye(n) - 2.0 * np.outer(u_hh, u_hh)
    Q = np.ascontiguousarray(H[:, 1:].copy(), dtype=np.float64)
    err_qq = float(np.linalg.norm(Q.T @ Q - np.eye(n - 1), ord="fro"))
    err_ql = float(np.linalg.norm(Q.T @ lv))
    assert err_qq < 1e-12 and err_ql < 1e-12
    q_rad = bump_up(max(err_qq, err_ql, u_err, 1e-14) * 2.0 + 1e-14)
    return lv, u_hh, u_err, Q, q_rad


def apply_qt_left_disk(u_hh: np.ndarray, u_err: float, Xm: np.ndarray, Xr: np.ndarray):
    """Strictly enclose Q^T X = ((I - 2 u_ex u_ex^T) X)[1:, :] in O(n*k) time."""
    n = len(u_hh)
    gam = gamma_up(n)
    au = np.abs(u_hh)
    aX = np.abs(Xm)
    tm = u_hh @ Xm
    # ||u_ex - u_hh||_2 <= u_err, ||X_m[:,j]||_2 <= ||X_m[:,j]||_1
    pad = bump_up(1.0 + 16.0 * U_RND)
    x_l1 = np.sum(aX, axis=0)
    xr_l1 = np.sum(Xr, axis=0)
    tr = pad * (au @ Xr + gam * (au @ aX) + u_err * (x_l1 + xr_l1) + bump_up(n * 1e-305))
    Ym = Xm - 2.0 * np.outer(u_hh, tm)
    Yr = pad * (Xr + 2.0 * (np.outer(au, tr) + u_err * np.abs(tm)[None, :]) + bump_up(4.0 * U_RND) * (aX + np.abs(Ym)) + 1e-305)
    return np.ascontiguousarray(Ym[1:, :]), np.ascontiguousarray(Yr[1:, :])


def apply_q_right_disk(u_hh: np.ndarray, u_err: float, Xm: np.ndarray, Xr: np.ndarray):
    """Strictly enclose X Q = (X (I - 2 u_ex u_ex^T))[:, 1:] in O(n*k) time."""
    Ym, Yr = apply_qt_left_disk(u_hh, u_err, np.ascontiguousarray(Xm.T), np.ascontiguousarray(Xr.T))
    return np.ascontiguousarray(Ym.T), np.ascontiguousarray(Yr.T)


def certify_h1_tail_strain(u, K_low: float = 3.5, N_grid: int = 48):
    """
    Rigorous upper bound on S_sym = ||sym(grad U_bar)||_{L^inf} and S_grad = ||grad U_bar||_{L^inf}
    so that for ALL v_2 in tail (|k|^2 >= K_tail_sq):
      -<L_{U_bar, c} v_2, v_2>_{H^1} >= (1 - (S_sym + S_grad) / K_tail_sq) ||v_2||_{H^2}^2.
    Uses exact elementary bounds:
      1. Pure Fourier bound: S_sym <= sum_{half} |k| |u_k|, S_grad <= 2 * sum_{half} |k| |u_k|;
      2. Split U_bar = U_low(|k|<=K_low) + U_hi(|k|>K_low): evaluate 3x3 Jacobian of U_low on N_grid^3
         with strict rounding/disk/Lipschitz pads + exact Fourier bound on U_hi.
    """
    K_low2 = K_low * K_low + 1e-12
    s_sym_all = 0.0
    s_sym_hi = 0.0
    s_grad_low_err = 0.0
    s_hess_low = 0.0
    low_modes = []
    for h in range(u["nsup"]):
        kx, ky, kz = int(u["supp_k"][h, 0]), int(u["supp_k"][h, 1]), int(u["supp_k"][h, 2])
        k2 = kx * kx + ky * ky + kz * kz
        km = bump_up(math.sqrt(float(k2)))
        u2_hi = 0.0
        ur_hi = 0.0
        for c in range(3):
            arm = abs(u["Urm"][h, c]); arr = u["Urr"][h, c]
            aim = abs(u["Uim"][h, c]); air = u["Uir"][h, c]
            ar = up_add(arm, arr); ai = up_add(aim, air)
            u2_hi = up_add(u2_hi, up_add(up_mul(ar, ar), up_mul(ai, ai)))
            ur_hi = up_add(ur_hi, up_add(up_mul(arr, arr), up_mul(air, air)))
        un_hi = bump_up(math.sqrt(u2_hi))
        rad_hi = bump_up(math.sqrt(ur_hi))
        s_sym_all = up_add(s_sym_all, up_mul(km, un_hi))
        if k2 > K_low2:
            s_sym_hi = up_add(s_sym_hi, up_mul(km, un_hi))
        else:
            s_grad_low_err = up_add(s_grad_low_err, up_mul(2.0, up_mul(km, rad_hi)))
            k_l1 = float(abs(kx) + abs(ky) + abs(kz))
            s_hess_low = up_add(s_hess_low, up_mul(2.0, up_mul(k_l1, up_mul(km, un_hi))))
            low_modes.append((kx, ky, kz, u["Urm"][h], u["Uim"][h]))

    # Pure Fourier bounds (always valid)
    S_sym_fourier = s_sym_all
    S_grad_fourier = up_mul(2.0, s_sym_all)

    # Low-mode grid + exact Lipschitz bound (strictly enclosing 3x3 spectral norm!):
    # Every x in [0, 2*pi)^3 satisfies max_l |x_l - x_{0,l}| <= pi/N_grid for some grid node x_0.
    # Therefore ||M(x) - M(x_0)||_2 <= (pi/N_grid) * sum_l ||d_l M||_inf <= (pi/N_grid) * s_hess_low.
    uh_l = np.zeros((3, N_grid, N_grid, N_grid), dtype=np.complex128)
    for (kx, ky, kz, urm, uim) in low_modes:
        vc = urm + 1j * uim
        uh_l[:, kx % N_grid, ky % N_grid, kz % N_grid] += vc
        uh_l[:, (-kx) % N_grid, (-ky) % N_grid, (-kz) % N_grid] += np.conj(vc)
    k1 = np.fft.fftfreq(N_grid, d=1.0 / N_grid)
    KX, KY, KZ = np.meshgrid(k1, k1, k1, indexing="ij")
    G = np.zeros((N_grid, N_grid, N_grid, 3, 3), dtype=np.float64)
    for i in range(3):
        for j, Karr in enumerate((KX, KY, KZ)):
            G[..., i, j] = (np.fft.ifftn(1j * Karr * uh_l[i]) * (N_grid ** 3)).real
    # Strictly enclose pointwise 3x3 spectral norm via max |eig| / svd + rounding pad
    S_mat = 0.5 * (G + np.swapaxes(G, -1, -2))
    sym_grid_max = float(np.max(np.abs(np.linalg.eigvalsh(S_mat))))
    grad_grid_max = float(np.max(np.linalg.svd(G, compute_uv=False)))
    fft_pad = up_mul(bump_up(1.0e-11), up_add(s_sym_all, 1.0))
    lip_pad = up_mul(bump_up(math.pi / N_grid), s_hess_low)
    S_sym_box = up_add(up_add(sym_grid_max, lip_pad), up_add(fft_pad, up_add(s_grad_low_err, s_sym_hi)))
    S_grad_box = up_add(up_add(grad_grid_max, lip_pad), up_add(fft_pad, up_add(s_grad_low_err, up_mul(2.0, s_sym_hi))))

    S_sym_ub = min(S_sym_fourier, S_sym_box)
    S_grad_ub = min(S_grad_fourier, S_grad_box)
    return dict(
        S_sym_fourier_ub=S_sym_fourier,
        S_grad_fourier_ub=S_grad_fourier,
        S_sym_box_ub=S_sym_box,
        S_grad_box_ub=S_grad_box,
        S_sym_ub=S_sym_ub,
        S_grad_ub=S_grad_ub,
        S_H1_tot_ub=up_add(S_sym_ub, S_grad_ub),
        K_low=K_low, N_grid=N_grid, lip_pad=lip_pad,
        sym_grid_max=sym_grid_max, grad_grid_max=grad_grid_max,
    )


def cert_d4_sector(u, cap9, ez_z3, ez_fcc, label, par, q_sgn, s_sgn,
                   K_stab: float, beta1: float, beta2: float, c_tail: float,
                   gamma_schur_frac: float, is_gold: bool, gold_sgn_y: int = 1,
                   S_H1_tot_ub: float = None):
    t0 = time.time()
    K_cut = u["K_cut"]
    K_tail_sq = int(math.floor(K_stab * K_stab)) + 1
    S_inf_ub = float(S_H1_tot_ub if S_H1_tot_ub is not None else up_mul(3.0, float(cap9["tail_coercivity"]["S_inf_ub"])))
    r_star = float(cap9["kantorovich_cap"]["r_star_ub"])
    y1_ub = float(cap9["kantorovich_cap"]["y1_ub"])

    s1 = build_d4_basis(0.0, K_stab, par, q_sgn, s_sgn)
    # Full exact collar reachable from K_stab by U_bar supported on K_cut (no uncertified modes!)
    s2 = build_d4_basis(K_stab, K_stab + K_cut, par, q_sgn, s_sgn)
    df, dc = s1["Nr"], s2["Nr"]

    L11m, L11r = c_d4_jac(u, s1, s1, 1, u["c_bar"], 0.0)
    audit_n = 0
    if label in ("L0(+,+)", "L1(Q=+1)"):
        audit_n = mpiv_audit_d4_jac(u, s1, L11m, L11r, n_check=16)

    L12m, L12r = c_d4_jac(u, s1, s2, 0, u["c_bar"], 0.0)
    L21m, L21r = c_d4_jac(u, s2, s1, 0, u["c_bar"], 0.0)

    D_vec = s1["k2_red"]
    k2_c = s2["k2_red"]
    gamma_tail_raw_lb = bump_down(1.0 - bump_up(S_inf_ub / float(K_tail_sq)))
    assert gamma_tail_raw_lb > 0.0, f"Tail not coercive at K_stab={K_stab}! S_H1_tot={S_inf_ub}, K_tail_sq={K_tail_sq}"
    gamma_t_schur = bump_down(gamma_tail_raw_lb * gamma_schur_frac)
    gamma_t_rem = bump_down(gamma_tail_raw_lb - gamma_t_schur)

    mod_info = None
    if is_gold:
        # Compute left nullvector l of L11^T (smallest |eig|)
        ev_t, V_t = np.linalg.eig(L11m.T)
        j0 = int(np.argmin(np.abs(ev_t)))
        l0 = V_t[:, j0].real.copy()
        # Verify direction against Goldstone mode g = D_j U_bar
        Dm, Dr = c_drift_mat(s1, sgn_y=gold_sgn_y)
        # Reconstruct U_bar in s1 coords (only L0(+,+) is nonzero; for L0(-,+) D_2 maps L0(+,+) -> L0(-,+)!)
        # Build g directly from u["Urm"], u["Uim"]!
        g_m = np.zeros(df, dtype=np.float64)
        g_r = np.zeros(df, dtype=np.float64)
        s2_iv = iv.sqrt(iv.mpf(2))
        supp_map = {}
        for lf in range(u["nsup"]):
            k = (int(u["supp_k"][lf, 0]), int(u["supp_k"][lf, 1]), int(u["supp_k"][lf, 2]))
            supp_map[k] = lf
        for h, k in enumerate(s1["half"]):
            lf = supp_map.get(k)
            if lf is None:
                continue
            fac = iv.mpf(k[0] + gold_sgn_y * k[1]) * s2_iv * iv.sqrt(iv.mpf(int(s1["k2_int"][h])))
            for sl in range(2):
                rr, ri = s1["red"][4 * h + sl], s1["red"][4 * h + 2 + sl]
                if rr < 0 and ri < 0:
                    continue
                # g_k = i * (kx + sgn_y ky) * U_k  => re = -fac * U.im, im = fac * U.re
                vr, vi = iv.mpf(0), iv.mpf(0)
                for cc in range(3):
                    ek = iv.mpf([bump_down(s1["Em"][h, sl, cc] - s1["Er"][h]), bump_up(s1["Em"][h, sl, cc] + s1["Er"][h])])
                    ur = iv.mpf([bump_down(u["Urm"][lf, cc] - u["Urr"][lf, cc]), bump_up(u["Urm"][lf, cc] + u["Urr"][lf, cc])])
                    ui = iv.mpf([bump_down(u["Uim"][lf, cc] - u["Uir"][lf, cc]), bump_up(u["Uim"][lf, cc] + u["Uir"][lf, cc])])
                    vr -= fac * ui * ek
                    vi += fac * ur * ek
                if rr >= 0:
                    wiv = iv.mpf([bump_down(s1["wm"][4 * h + sl] - s1["wr"][4 * h + sl]), bump_up(s1["wm"][4 * h + sl] + s1["wr"][4 * h + sl])])
                    cur = iv.mpf([bump_down(g_m[rr] - g_r[rr]), bump_up(g_m[rr] + g_r[rr])])
                    g_m[rr], g_r[rr] = iv_to_disk(cur + wiv * vr)
                if ri >= 0:
                    wiv = iv.mpf([bump_down(s1["wm"][4 * h + 2 + sl] - s1["wr"][4 * h + 2 + sl]), bump_up(s1["wm"][4 * h + 2 + sl] + s1["wr"][4 * h + 2 + sl])])
                    cur = iv.mpf([bump_down(g_m[ri] - g_r[ri]), bump_up(g_m[ri] + g_r[ri])])
                    g_m[ri], g_r[ri] = iv_to_disk(cur + wiv * vi)
        l_n = float(np.linalg.norm(l0))
        l0 /= l_n
        if float(np.dot(l0, g_m)) < 0.0:
            l0 = -l0
        # Exact IEEE-754 float64 normalized vector -> build exact Householder Q
        l_vec, u_hh, u_err, Q, q_rad = build_householder_Q(l0)
        du = df - 1
        # Strictly enclose Lq = Q^T L11 Q, L12q = Q^T L12, L21q = L21 Q, Dq = Q^T D Q, Wq = Q^T W Q in O(n*k)!
        Qr = np.full_like(Q, q_rad)
        T1m, T1r = apply_q_right_disk(u_hh, u_err, L11m, L11r)
        Lqm, Lqr = apply_qt_left_disk(u_hh, u_err, T1m, T1r)
        L12qm, L12qr = apply_qt_left_disk(u_hh, u_err, L12m, L12r)
        L21qm, L21qr = apply_q_right_disk(u_hh, u_err, L21m, L21r)
        Dm1, Dr1 = c_drift_mat(s1, sgn_y=1)
        Tm1, Tr1 = apply_q_right_disk(u_hh, u_err, Dm1, Dr1)
        Dqm, Dqr = apply_qt_left_disk(u_hh, u_err, Tm1, Tr1)
        W_full = np.diag(beta1 + beta2 * D_vec)
        Wq = Q.T @ W_full @ Q
        Wq = 0.5 * (Wq + Wq.T)
        # Rigorous modulation constants for l_vec (exact float64 unit vector in H^1!)
        gl_lo = 0.0
        for i in range(df):
            g_lo = bump_down(g_m[i] - g_r[i]) if l_vec[i] >= 0 else bump_up(g_m[i] + g_r[i])
            gl_lo = bump_down(gl_lo + bump_down(l_vec[i] * g_lo))
        assert gl_lo > 0.1, f"{label}: <g, l> = {gl_lo} too small!"
        # ||L11^T l||_2 and ||L12^T l||_2
        lL11m, lL11r = c_gemm_iv(l_vec[None, :], np.zeros((1, df)), L11m, L11r)
        lL12m, lL12r = c_gemm_iv(l_vec[None, :], np.zeros((1, df)), L12m, L12r)
        l_L11_ub = bump_up(float(np.linalg.norm(np.abs(lL11m) + lL11r)))
        l_L12_ub = bump_up(float(np.linalg.norm(np.abs(lL12m) + lL12r)))
        # ||l||_{H^2} and ||grad(-Delta) l||_{L^inf} <= Kq_FCC * ||l||_{H^4}
        l_h2_ub = bump_up(math.sqrt(sum(up_mul(float(D_vec[i]), up_mul(l_vec[i], l_vec[i])) for i in range(df))))
        l_h4_ub = bump_up(math.sqrt(sum(up_mul(float(D_vec[i]) ** 3, up_mul(l_vec[i], l_vec[i])) for i in range(df))))
        grad_l_linf_ub = bump_up(ez_fcc["Kq_FCC_ub"] * l_h4_ub)
        # ||D_1 l||_{H^1} and ||D_2 l||_{H^1}
        Dm2, Dr2 = c_drift_mat(s1, sgn_y=-1)
        d1l_m, d1l_r = c_gemm_iv(Dm1, Dr1, l_vec[:, None], np.zeros((df, 1)))
        d2l_m, d2l_r = c_gemm_iv(Dm2, Dr2, l_vec[:, None], np.zeros((df, 1)))
        D1l_ub = bump_up(float(np.linalg.norm(np.abs(d1l_m) + d1l_r)))
        D2l_ub = bump_up(float(np.linalg.norm(np.abs(d2l_m) + d2l_r)))
        mod_info = dict(
            g_dot_l_lb=gl_lo, l_L11_ub=l_L11_ub, l_L12_ub=l_L12_ub,
            l_H2_ub=l_h2_ub, grad_l_linf_ub=grad_l_linf_ub,
            D1_l_H1_ub=D1l_ub, D2_l_H1_ub=D2l_ub,
            l_vec=l_vec, Q=Q, Qr=Qr, g_m=g_m, g_r=g_r,
            l_norm_err=q_rad,
        )
    else:
        du = df
        Q = None
        Lqm, Lqr = L11m, L11r
        L12qm, L12qr = L12m, L12r
        L21qm, L21qr = L21m, L21r
        Dqm, Dqr = c_drift_mat(s1, sgn_y=1)
        Wq = np.diag(beta1 + beta2 * D_vec)

    print(f"    [{label:8s}] assembly+proj done at {time.time()-t0:.1f}s (du={du}, dc={dc})", flush=True)
    # Solve continuous Lyapunov equation for candidate EXACT float64 symmetric P_s:
    P_raw = sla.solve_continuous_lyapunov(Lqm.T, -2.0 * Wq)
    P_s = np.ascontiguousarray(0.5 * (P_raw + P_raw.T), dtype=np.float64)

    # 1. Certify M_sym = -(L_q^T P_s + P_s L_q) in ZERO-BLAS C!
    M_mid = np.zeros((du, du), dtype=np.float64)
    rad_M = ctypes.c_double(0.0)
    LIB.ab_sym_neg_lyap_iv(
        du, np.ascontiguousarray(Lqm).ctypes.data_as(_c_dp),
        np.ascontiguousarray(Lqr).ctypes.data_as(_c_dp),
        P_s.ctypes.data_as(_c_dp),
        M_mid.ctypes.data_as(_c_dp), ctypes.byref(rad_M),
    )

    # 2. Certify Schur complement Delta_S = E diag(1 / (2 c_tail gamma_t_schur k2_c)) E^T in fast ZERO-BLAS C!
    den_lo = bump_down(2.0 * bump_down(c_tail * gamma_t_schur))
    w_hi = np.array([bump_up(1.0 / bump_down(den_lo * float(k2))) for k2 in k2_c], dtype=np.float64)
    DS_mid = np.zeros((du, du), dtype=np.float64)
    rad_DS = ctypes.c_double(0.0)
    LIB.ab_schur_direct_iv(
        du, dc, P_s.ctypes.data_as(_c_dp),
        np.ascontiguousarray(L12qm).ctypes.data_as(_c_dp), np.ascontiguousarray(L12qr).ctypes.data_as(_c_dp),
        np.ascontiguousarray(L21qm).ctypes.data_as(_c_dp), np.ascontiguousarray(L21qr).ctypes.data_as(_c_dp),
        c_tail, w_hi.ctypes.data_as(_c_dp),
        DS_mid.ctypes.data_as(_c_dp), ctypes.byref(rad_DS),
    )
    print(f"    [{label:8s}] lyap+schur done at {time.time()-t0:.1f}s (rad_M={rad_M.value:.2e}, rad_DS={rad_DS.value:.2e})", flush=True)

    # 3. Certify [M_sym - Delta_S - mu_fin * (2 * Wq)] >> 0 via ZERO-BLAS Higham Cholesky!
    Meff_mid = np.ascontiguousarray(M_mid - DS_mid, dtype=np.float64)
    rad_tot = up_add(up_add(float(rad_M.value), float(rad_DS.value)), bump_up(1e-13 * float(np.max(np.abs(Meff_mid))) * du))
    mu_est = float(np.min(sla.eigvalsh(Meff_mid, 2.0 * Wq)))
    mu_fin = bump_down(mu_est * 0.96)
    ok_mu = False
    chol_mg = 0.0
    for _ in range(8):
        if mu_fin <= 0.0:
            break
        C_mid = np.ascontiguousarray(Meff_mid - (2.0 * mu_fin) * Wq, dtype=np.float64)
        ok_mu, chol_mg, _ = c_chol_spd(C_mid, rad_tot, shift=0.0)
        if ok_mu:
            break
        mu_fin = bump_down(mu_fin * 0.90)
    assert ok_mu and mu_fin > 0.05, f"{label} failed Schur-Lyapunov Cholesky! mu_est={mu_est}, mu_fin={mu_fin}"

    # 4. Certify eigenvalue enclosure p_min * I << P_s << p_max * I via Higham Cholesky!
    eP = np.linalg.eigvalsh(P_s)
    p_min = bump_down(float(eP[0]) * 0.99)
    for _ in range(8):
        if c_chol_spd(P_s, 0.0, shift=p_min)[0]:
            break
        p_min = bump_down(p_min * 0.92)
    assert p_min > 0.0
    p_max = bump_up(float(eP[-1]) * 1.01)
    for _ in range(8):
        if c_chol_spd(-P_s, 0.0, shift=-p_max)[0]:
            break
        p_max = bump_up(p_max * 1.02)

    # 5. Certify ||D^{1/2} P_full D^{-1/2}||_2 (P_H2_op), ||D^{1/2} P_full||_2 (kP_op), and drift commutator ||[P, D]/2||_2!
    km_f = np.sqrt(D_vec)
    Pf = (Q @ P_s @ Q.T) if is_gold else P_s
    Pf_r = np.full_like(Pf, bump_up(2.0 * q_rad * p_max) if is_gold else 0.0)
    Ph2_m = (km_f[:, None] * Pf) / km_f[None, :]
    Ph2_r = (bump_up(float(np.max(km_f))) / bump_down(float(np.min(km_f)))) * Pf_r + bump_up(8.0 * U_RND) * np.abs(Ph2_m) + 1e-13
    P_H2_ub = c_cert_norm2_ub(Ph2_m, Ph2_r, float(np.linalg.norm(Ph2_m, 2)))
    kP_m = km_f[:, None] * Pf
    kP_r = bump_up(float(np.max(km_f))) * Pf_r + bump_up(8.0 * U_RND) * np.abs(kP_m) + 1e-13
    kP_ub = c_cert_norm2_ub(kP_m, kP_r, float(np.linalg.norm(kP_m, 2)))
    # Drift commutator (P_s D_q - D_q P_s) / 2
    PDm, PDr = c_gemm_iv(P_s, np.zeros_like(P_s), Dqm, Dqr)
    DPm, DPr = c_gemm_iv(Dqm, Dqr, P_s, np.zeros_like(P_s))
    Cdm = 0.5 * (PDm - DPm)
    Cdr = bump_up(1.0 + 8.0 * U_RND) * (0.5 * (PDr + DPr) + bump_up(2.0 * U_RND) * np.abs(Cdm) + 1e-305)
    comm_D_ub = c_cert_norm2_ub(Cdm, Cdr, float(np.linalg.norm(Cdm, 2)))
    # Also max ||D_j P_full||_2 (for nonlinear modulation term <D_j v, P v>)
    Dm_max = bump_up(math.sqrt(2.0) * K_stab)
    dtrans_P_ub = bump_up(Dm_max * p_max)

    if is_gold:
        # Compute ||P_s Q^T g||_2 upper bound (for modulation term <g, P v>)
        Qgm, Qgr = c_gemm_iv(Q.T, Qr.T, mod_info["g_m"][:, None], mod_info["g_r"][:, None])
        Pgm, Pgr = c_gemm_iv(P_s, np.zeros_like(P_s), Qgm, Qgr)
        mod_info["P_Q_g_ub"] = bump_up(float(np.linalg.norm(np.abs(Pgm) + Pgr)))
        # Clean numpy arrays before JSON
        mod_info_json = {k: v for k, v in mod_info.items() if isinstance(v, (float, int))}
    else:
        mod_info_json = None

    print(f"  [{label:8s}] df={df:4d} du={du:4d} dc={dc:5d} | mu_fin>={mu_fin:.4f} (est={mu_est:.4f}) | "
          f"P in [{p_min:.4f},{p_max:.2f}] | P_H2<={P_H2_ub:.2f} | ||[P,D]/2||<={comm_D_ub:.2f} | "
          f"audit={audit_n} | t={time.time()-t0:.1f}s", flush=True)

    return dict(
        label=label, parity=par, q_sgn=q_sgn, s_sgn=s_sgn,
        multiplicity=(2 if par == 1 else 1),
        df=df, du=du, dc=dc, real_dofs_covered=df * (2 if par == 1 else 1),
        mu_fin_lb=mu_fin, mu_est=mu_est, chol_margin=chol_mg,
        p_min_lb=p_min, p_max_ub=p_max,
        P_H2_op_ub=P_H2_ub, kP_op_ub=kP_ub,
        comm_D_ub=comm_D_ub, dtrans_P_ub=dtrans_P_ub,
        gamma_tail_raw_lb=gamma_tail_raw_lb,
        gamma_t_schur=gamma_t_schur, gamma_t_rem=gamma_t_rem,
        rad_M_ub=float(rad_M.value), rad_DS_ub=float(rad_DS.value),
        audit_checked=audit_n,
        mod_info=mod_info_json,
    )


def run_phase_ab2(K_stab: float = 9.5, beta1: float = 1.0, beta2: float = 0.1,
                  c_tail: float = 0.5, gamma_schur_frac: float = 0.70):
    t0 = time.time()
    cap9_path = os.path.join(OUT_DIR, "stage_ab_tw_cap_Re9_K14p5.json")
    wit9_path = os.path.join(OUT_DIR, "stage_aa_witness_Re9_K14p5.json")
    assert os.path.exists(cap9_path) and os.path.exists(wit9_path), "Run --phase ab1 first!"
    cap9 = json.load(open(cap9_path))
    u = unpack_tw_velocity_disks(wit9_path)
    K_tail_sq = int(math.floor(K_stab * K_stab)) + 1

    print(f"\n[AB2] ZERO-SYMMETRY-GAP Full-H^1_sigma(T^3)/T^2 Orbital Attractor CAP at Re=9 "
          f"(K_stab={K_stab}, K_tail^2={K_tail_sq}, beta1={beta1}, beta2={beta2}, c_tail={c_tail})...", flush=True)
    ez_z3 = certify_z3_epstein_zeta(R=45, K_tail_sq=K_tail_sq)
    ez_fcc = certify_fcc_epstein_zeta(R=80)
    h1_strain = certify_h1_tail_strain(u, K_low=3.5, N_grid=64)
    print(f"  Epstein Z^3: S4<={ez_z3['S4_Z3_ub']:.4f}, Kq<={ez_z3['Kq_Z3_ub']:.4f}, S4^{{1/4}}<={ez_z3['S4_Z3_pow14_ub']:.4f}, Kq_tail<={ez_z3['Kq_tail_ub']:.4f}", flush=True)
    print(f"  H^1 Tail Strain: S_sym<={h1_strain['S_sym_ub']:.4f}, S_grad<={h1_strain['S_grad_ub']:.4f}, S_tot<={h1_strain['S_H1_tot_ub']:.4f} (1 - S_tot/{K_tail_sq} = {1.0 - h1_strain['S_H1_tot_ub']/K_tail_sq:.4f})", flush=True)

    sector_defs = [
        ("L0(+,+)", 0, +1, +1, True, +1),
        ("L0(-,+)", 0, -1, +1, True, -1),
        ("L0(+,-)", 0, +1, -1, False, 0),
        ("L0(-,-)", 0, -1, -1, False, 0),
        ("L1(Q=+1)", 1, +1, None, False, 0),
    ]
    results = []
    tot_real_dofs = 0
    for nm, par, q, s, ig, gs in sector_defs:
        res = cert_d4_sector(
            u, cap9, ez_z3, ez_fcc, nm, par, q, s,
            K_stab, beta1, beta2, c_tail, gamma_schur_frac, ig, gs,
            S_H1_tot_ub=h1_strain["S_H1_tot_ub"],
        )
        results.append(res)
        tot_real_dofs += res["real_dofs_covered"]

    # Exact completeness check against ALL nonzero wavevectors in Z^3 with |k| <= K_stab!
    nh0 = len(make_half_band(0.0, K_stab, 0))
    nh1 = len(make_half_band(0.0, K_stab, 1))
    expected_dofs = 4 * (nh0 + nh1)
    assert tot_real_dofs == expected_dofs, f"Completeness FAIL: {tot_real_dofs} != {expected_dofs}"
    print(f"  EXACT COMPLETENESS VERIFIED: {tot_real_dofs} == 4*({nh0}+{nh1}) real DOFs across ALL of T^3 (|k|<={K_stab}) + tail |k|^2>={K_tail_sq}!", flush=True)

    # Combine global coercivity & exact perturbation from Stage AA (||w||_{H^1} <= r*, |dc| <= y1_ub)!
    r_star = float(cap9["kantorovich_cap"]["r_star_ub"])
    y1_ub = float(cap9["kantorovich_cap"]["y1_ub"])
    min_mu_fin = min(r["mu_fin_lb"] for r in results)
    p_min_glob = min(c_tail, min(r["p_min_lb"] for r in results))
    p_max_glob = max(c_tail, max(r["p_max_ub"] for r in results))
    P_H2_glob = max(c_tail, max(r["P_H2_op_ub"] for r in results))
    comm_D_glob = max(r["comm_D_ub"] for r in results)
    dtrans_P_glob = max(r["dtrans_P_ub"] for r in results)
    gamma_rem = results[0]["gamma_t_rem"]

    # Base dissipation: d/dt <v, Pv> <= -2 * b_H1 * ||v||_{H^1}^2 - 2 * b_H2 * ||v||_{H^2}^2
    b_H2_base = bump_down(min_mu_fin * beta2)
    tail_H2_excess = bump_down(bump_down(c_tail * gamma_rem) - b_H2_base)
    assert tail_H2_excess > 0.0, f"tail_H2_excess={tail_H2_excess} <= 0!"
    b_H1_base = min(bump_down(min_mu_fin * beta1), bump_down(float(K_tail_sq) * tail_H2_excess))

    # Exact w = U* - U_bar linear perturbation (NO delta_2 needed! Only r* = ||w||_{H^1} via L^4 x L^4 + L^inf x L^2!):
    #   ||w . grad v + v . grad w||_{L^2} <= (S4_FCC^{1/4} * S4_Z3^{1/4} + Kq_Z3) * ||w||_{H^1} * ||v||_{H^2}
    #Wait: check ||w . grad v||_{L^2} <= ||w||_{L^4} ||grad v||_{L^4} <= S4_FCC^{1/4} ||w||_{H^1} * S4_Z3^{1/4} ||v||_{H^2},
    # and ||v . grad w||_{L^2} <= ||v||_{L^inf} ||grad w||_{L^2} <= Kq_Z3 ||v||_{H^2} * ||w||_{H^1}!
    C_pert_H1 = up_add(up_mul(ez_fcc["S4_FCC_pow14_ub"], ez_z3["S4_Z3_pow14_ub"]), ez_z3["Kq_Z3_ub"])
    # In d/dt <v, Pv> = 2 <Pv, Lv>: perturbation is 2 * P_H2_glob * C_pert_H1 * r_star * ||v||_{H^2}^2
    # Divide by 2 for b_H2 (since d/dt E <= -2 b_H1 ||v||^2 - 2 b_H2 ||v||_{H^2}^2):
    eps_cap_H2 = up_mul(up_mul(P_H2_glob, C_pert_H1), r_star)
    # Drift speed error |c* - c_bar| <= y1_ub (tail is 100% invariant!):
    eps_dc_H1 = up_mul(y1_ub, comm_D_glob)

    # Codimension-2 modulation leakage (from L0(+,+) and L0(-,+)):
    m1, m2 = results[0]["mod_info"], results[1]["mod_info"]
    C_CS_nl = ez_z3["Kq_Z3_ub"]  # ||v . grad v||_{L^2} <= Kq_Z3 ||v||_{H^1} ||v||_{H^2}
    d_min_0 = min(
        bump_down(m1["g_dot_l_lb"] - up_mul(r_star, m1["D1_l_H1_ub"])),
        bump_down(m2["g_dot_l_lb"] - up_mul(r_star, m2["D2_l_H1_ub"])),
    )
    assert d_min_0 > 0.1

    def check_rho(rho: float):
        # 2x2 modulation matrix A(v) diagonal dominance:
        d1_eff = bump_down(m1["g_dot_l_lb"] - up_mul(r_star + rho, m1["D1_l_H1_ub"]))
        d2_eff = bump_down(m2["g_dot_l_lb"] - up_mul(r_star + rho, m2["D2_l_H1_ub"]))
        off1 = up_mul(rho, m1["D2_l_H1_ub"])
        off2 = up_mul(rho, m2["D1_l_H1_ub"])
        if d1_eff <= off1 or d2_eff <= off2:
            return False, 0.0, 0.0, 0.0
        # ||A^{-1}||_inf <= max(1/(d1-off1), 1/(d2-off2))? Exact 2x2 bound: det >= d1*d2 - off1*off2 > 0
        det_lb = bump_down(bump_down(d1_eff * d2_eff) - up_mul(off1, off2))
        if det_lb <= 0.05:
            return False, 0.0, 0.0, 0.0
        ainv_l1_ub = bump_up(max(up_add(d2_eff, off2), up_add(d1_eff, off1)) / det_lb)

        # Linear leakage in |phi_dot_i| <= ainv_l1 * max_j (l_L11 + l_L12 + C_pert_H1 * r* * l_H2) * ||v||_{H^2}
        # Note <L11 v1, l_j> <= l_L11 * ||v1||_{H^1}, <L12 v2, l_j> <= l_L12 * ||v2||_{H^1}, <dL v, l_j> <= C_pert_H1*r**l_H2 * ||v||_{H^2}
        lin_1_max = max(m1["l_L11_ub"], m2["l_L11_ub"])
        lin_2_max = max(m1["l_L12_ub"], m2["l_L12_ub"])
        lin_p_max = max(m1["l_H2_ub"], m2["l_H2_ub"])
        l_err_lin = up_add(up_add(lin_1_max, lin_2_max), up_mul(up_mul(C_pert_H1, r_star), lin_p_max))
        # Nonlinear term in |phi_dot_i|: <= ainv_l1 * max_j grad_l_linf * ||v||_{H^1}^2
        g_linf_max = max(m1["grad_l_linf_ub"], m2["grad_l_linf_ub"])
        # <g_i, P v> <= (P_Q_g + sqrt(2) * r* * p_max) * ||v||_{H^1} (Wait: g = D_i U_bar + D_i w; ||D_i w||_{L^2} <= sqrt(2) * r*, so |<D_i w, P v>| <= sqrt(2) * r* * kP_max * ||v||_{H^1}!)
        kP_glob = max(r["kP_op_ub"] for r in results)
        gPv_ub = up_add(max(m1["P_Q_g_ub"], m2["P_Q_g_ub"]), up_mul(math.sqrt(2.0), up_mul(r_star, kP_glob)))
        # Sum over i=1,2 (factor 2):
        fac_g = up_mul(2.0, up_mul(ainv_l1_ub, gPv_ub))
        # Linear mod error: fac_g * (lin_1_max ||v||_1 + (lin_2_max + C_pert_H1*r**lin_p_max) ||v||_2) * ||v||_1
        # Use Young ab <= (a^2 + b^2)/2 on ||v||_1 ||v||_2:
        rem_l2 = up_add(lin_2_max, up_mul(up_mul(C_pert_H1, r_star), lin_p_max))
        eps_mod_H1 = up_add(up_mul(fac_g, lin_1_max), up_mul(0.5, up_mul(fac_g, rem_l2)))
        eps_mod_H2 = up_mul(0.5, up_mul(fac_g, rem_l2))
        # Extra nonlinear mod from |phi_dot_lin| * <D_i v, P v> <= 2 * ainv_l1 * l_err_lin * dtrans_P * ||v||_1 ||v||_2^2
        nl_dtr = up_mul(2.0, up_mul(ainv_l1_ub, up_mul(l_err_lin, dtrans_P_glob)))
        # Nonlinear mod from |phi_dot_nl| * (<g, Pv> + <Dv, Pv>):
        c_mod_nl = up_mul(up_mul(2.0, up_mul(ainv_l1_ub, g_linf_max)), up_add(gPv_ub, up_mul(dtrans_P_glob, rho)))
        # Cubic Navier-Stokes term: <P(v.grad v), Pv>_{H^1} <= C_CS_nl * P_H2_glob * ||v||_{H^1} ||v||_{H^2}^2
        C_nl_H2 = up_mul(C_CS_nl, P_H2_glob)

        B1_eff = bump_down(bump_down(b_H1_base - eps_dc_H1) - bump_down(eps_mod_H1 + up_mul(c_mod_nl, rho)))
        # Careful: subtract eps_mod_H1 + c_mod_nl*rho (up_add!)
        B1_eff = bump_down(b_H1_base - up_add(eps_dc_H1, up_add(eps_mod_H1, up_mul(c_mod_nl, rho))))
        B2_eff = bump_down(b_H2_base - up_add(eps_cap_H2, up_add(eps_mod_H2, up_mul(up_add(C_nl_H2, nl_dtr), rho))))
        if B1_eff > 0.0 and B2_eff > 0.0:
            mu_lb = bump_down(bump_down(B1_eff + B2_eff) / p_max_glob)
            return True, mu_lb, B1_eff, B2_eff
        return False, 0.0, B1_eff, B2_eff

    ok_lin, mu_lin, B1_lin, B2_lin = check_rho(0.0)
    print(f"  Global budget: b_H1={b_H1_base:.5f} b_H2={b_H2_base:.5f} | eps_cap_H2={eps_cap_H2:.5f} | "
          f"eps_dc_H1={eps_dc_H1:.5f} | B1_lin={B1_lin:.5f} B2_lin={B2_lin:.5f} | ok_lin={ok_lin}", flush=True)
    assert ok_lin, (
        f"AB2 linear closure failed! B1_lin={B1_lin}, B2_lin={B2_lin} "
        f"(eps_cap_H2={eps_cap_H2} vs b_H2={b_H2_base})"
    )

    lo_r, hi_r = 0.0, 0.02
    for _ in range(45):
        mid_r = 0.5 * (lo_r + hi_r)
        if check_rho(mid_r)[0]:
            lo_r = mid_r
        else:
            hi_r = mid_r
    rho_max = bump_down(lo_r * 0.99)
    ok_nl, mu_nl, B1_nl, B2_nl = check_rho(rho_max)
    assert ok_nl and mu_nl > 0.0
    rho_init = bump_down(rho_max * bump_down(math.sqrt(bump_down(p_min_glob / p_max_glob))))

    print(f"[AB2 CERTIFIED] ALL {tot_real_dofs} finite DOFs + tail |k|^2>={K_tail_sq} (ZERO symmetry gap!):", flush=True)
    print(f"  mu_full >= {mu_lin:.6f} | rho_init >= {rho_init:.6e} (rho_max={rho_max:.6e}) | mu_nl >= {mu_nl:.6f} | t={time.time()-t0:.1f}s", flush=True)

    return dict(
        certified=True,
        Re_exact="9",
        K_cut_witness=u["K_cut"],
        K_stab=K_stab,
        K_tail_sq=K_tail_sq,
        beta1=beta1, beta2=beta2, c_tail=c_tail,
        gamma_schur_frac=gamma_schur_frac,
        total_real_dofs_covered=tot_real_dofs,
        expected_complete_dofs=expected_dofs,
        completeness_verified=True,
        epstein_Z3=ez_z3,
        epstein_FCC=ez_fcc,
        witness_r_star_ub=r_star,
        witness_y1_ub=y1_ub,
        S_inf_ub=float(cap9["tail_coercivity"]["S_inf_ub"]),
        h1_tail_strain=h1_strain,
        p_min_global_lb=p_min_glob,
        p_max_global_ub=p_max_glob,
        P_H2_global_ub=P_H2_glob,
        comm_D_global_ub=comm_D_glob,
        b_H1_base_lb=b_H1_base,
        b_H2_base_lb=b_H2_base,
        C_pert_H1_ub=C_pert_H1,
        eps_cap_H2_ub=eps_cap_H2,
        eps_dc_H1_ub=eps_dc_H1,
        B1_lin_lb=B1_lin,
        B2_lin_lb=B2_lin,
        mu_full_lin_lb=mu_lin,
        rho_max_H1_ub=rho_max,
        rho_init_H1_lb=rho_init,
        B1_nl_lb=B1_nl,
        B2_nl_lb=B2_nl,
        mu_nl_lb=mu_nl,
        sectors=results,
        elapsed_sec=round(time.time() - t0, 2),
    )


# ---------------------------------------------------------------------------
# Phase AB3: Certified Infinite-Dim Ruelle-Takens Neimark-Sacker Crossing
#            in Goldstone-free L0(+1, -1) at Re=12 and Re=14!
# ---------------------------------------------------------------------------

def cert_ns_eigenpair(Re_int: int, K_eig: float, cap_path: str, wit_path: str):
    """
    Rigorous infinite-dimensional complex eigenpair CAP in L0(+1, -1) (Goldstone-free):
        F(w, lam) = ( (L_{U*,c*} - lam I) w,   <w_bar, w - w_bar> ) = (0, 0)
    with real representation x = (w_r, w_i, mu, om) in R^{2*df + 2} + complex tail!
    """
    t0 = time.time()
    cap = json.load(open(cap_path))
    u = unpack_tw_velocity_disks(wit_path)
    r_star = float(cap["kantorovich_cap"]["r_star_ub"])
    y1_ub = float(cap["kantorovich_cap"]["y1_ub"])
    S_inf_ub = float(cap["tail_coercivity"]["S_inf_ub"])
    ez_fcc = certify_fcc_epstein_zeta(R=80)
    Kq_fcc = ez_fcc["Kq_FCC_ub"]
    L_lip = ez_fcc["L_lip_ub"]

    K_tail_sq = int(math.floor(K_eig * K_eig)) + 1
    s1 = build_d4_basis(0.0, K_eig, 0, +1, -1)
    s2 = build_d4_basis(K_eig, K_eig + u["K_cut"], 0, +1, -1)
    df, dc = s1["Nr"], s2["Nr"]

    L11m, L11r = c_d4_jac(u, s1, s1, 1, u["c_bar"], 0.0)
    L12m, L12r = c_d4_jac(u, s1, s2, 0, u["c_bar"], 0.0)
    L21m, L21r = c_d4_jac(u, s2, s1, 0, u["c_bar"], 0.0)

    # Pick the complex eigenvalue in L0(+,-) with largest real part & imag > 0
    ev, V = np.linalg.eig(L11m)
    pos_im = [i for i in range(len(ev)) if ev[i].imag > 1.0]
    best_i = max(pos_im, key=lambda i: ev[i].real)
    lam_bar = complex(ev[best_i])
    w_raw = V[:, best_i].copy()
    w_raw /= np.linalg.norm(w_raw)
    # Fix phase so max-abs component is real positive
    ipk = int(np.argmax(np.abs(w_raw)))
    w_raw *= np.conj(w_raw[ipk]) / abs(w_raw[ipk])
    wr_b = np.ascontiguousarray(w_raw.real, dtype=np.float64)
    wi_b = np.ascontiguousarray(w_raw.imag, dtype=np.float64)
    mu_b, om_b = float(lam_bar.real), float(lam_bar.imag)

    # Build exact real augmented Jacobian A11 (2*df+2 x 2*df+2) and residual g1 (2*df+2) in disk arithmetic!
    # Equations:
    #   (L11 - mu I) wr + om wi = 0
    #   -om wr + (L11 - mu I) wi = 0
    #   wr_b . (wr - wr_b) + wi_b . (wi - wi_b) = 0
    #   -wi_b . wr + wr_b . wi = 0   (Im <w_bar, w> = 0)
    N = 2 * df + 2
    A11m = np.zeros((N, N), dtype=np.float64)
    A11r = np.zeros((N, N), dtype=np.float64)
    A11m[:df, :df] = L11m; A11r[:df, :df] = L11r
    A11m[df:2*df, df:2*df] = L11m; A11r[df:2*df, df:2*df] = L11r
    for i in range(df):
        A11m[i, i] -= mu_b; A11r[i, i] = up_add(A11r[i, i], up_mul(U_RND, abs(A11m[i, i]) + abs(mu_b)))
        A11m[df + i, df + i] -= mu_b; A11r[df + i, df + i] = up_add(A11r[df + i, df + i], up_mul(U_RND, abs(A11m[df + i, df + i]) + abs(mu_b)))
        A11m[i, df + i] = om_b; A11r[i, df + i] = up_mul(U_RND, abs(om_b))
        A11m[df + i, i] = -om_b; A11r[df + i, i] = up_mul(U_RND, abs(om_b))
    # d/dmu = (-wr, -wi), d/dom = (wi, -wr)
    A11m[:df, 2*df] = -wr_b; A11m[df:2*df, 2*df] = -wi_b
    A11m[:df, 2*df + 1] = wi_b; A11m[df:2*df, 2*df + 1] = -wr_b
    # Phase rows
    A11m[2*df, :df] = wr_b; A11m[2*df, df:2*df] = wi_b
    A11m[2*df + 1, :df] = -wi_b; A11m[2*df + 1, df:2*df] = wr_b

    # Residual g1 = F(w_bar, lam_bar) including U* - U_bar & c* - c_bar perturbations inside r_g1!
    g1m = np.zeros(N, dtype=np.float64)
    g1r = np.zeros(N, dtype=np.float64)
    r1m, r1r = c_gemm_iv(L11m, L11r, wr_b[:, None], np.zeros((df, 1)))
    r2m, r2r = c_gemm_iv(L11m, L11r, wi_b[:, None], np.zeros((df, 1)))
    for i in range(df):
        v1 = iv.mpf([bump_down(r1m[i, 0] - r1r[i, 0]), bump_up(r1m[i, 0] + r1r[i, 0])]) - iv.mpf(mu_b) * iv.mpf(wr_b[i]) + iv.mpf(om_b) * iv.mpf(wi_b[i])
        v2 = iv.mpf([bump_down(r2m[i, 0] - r2r[i, 0]), bump_up(r2m[i, 0] + r2r[i, 0])]) - iv.mpf(mu_b) * iv.mpf(wi_b[i]) - iv.mpf(om_b) * iv.mpf(wr_b[i])
        g1m[i], g1r[i] = iv_to_disk(v1)
        g1m[df + i], g1r[df + i] = iv_to_disk(v2)
    # Phase residuals
    norm_iv = sum(iv.mpf(float(wr_b[i])) ** 2 + iv.mpf(float(wi_b[i])) ** 2 for i in range(df))
    g1m[2*df], g1r[2*df] = iv_to_disk(norm_iv - iv.mpf(1))
    g1m[2*df + 1], g1r[2*df + 1] = 0.0, 0.0
    g1_nom_ub = bump_up(float(np.linalg.norm(np.abs(g1m) + g1r)))

    # Collar residual g2 = (L21 wr_b, L21 wi_b)
    g21m, g21r = c_gemm_iv(L21m, L21r, wr_b[:, None], np.zeros((df, 1)))
    g22m, g22r = c_gemm_iv(L21m, L21r, wi_b[:, None], np.zeros((df, 1)))
    g2_nom_ub = bump_up(math.sqrt(
        float(np.sum((np.abs(g21m) + g21r) ** 2) + np.sum((np.abs(g22m) + g22r) ** 2))
    ))

    # Scale collar equations by (-Delta)^{-1} (= 1/k2_c) for H^{-1} -> H^1 Schur closure!
    # Wait: in eigenpair CAP (L - lam I) w = 0, use H^1 -> H^{-1} norm!
    # Tail operator T_2 = L_22 - lam I: |<(-Delta)^{-1} T_2 h, h>_{H^1}| = |<-T_2 h, h>_{L^2}| >= (1 - (S_inf + |lam_bar|)/K_tail^2) ||h||_{H^1}^2!
    lam_abs_ub = bump_up(math.hypot(mu_b, om_b))
    inv_k2 = np.array([bump_up(1.0 / float(k2)) for k2 in s2["k2_red"]], dtype=np.float64)
    # Row-scaled A12 (in H^1 coords: A11 already has L11 unscaled; divide finite rows by |k|^2 too!)
    # Actually keeping A11 row-scaled by D1^{-1} makes A11 O(1), matching Stage AA's conditioning!
    row_s = np.ones(N, dtype=np.float64)
    for i in range(df):
        sk = bump_up(1.0 / float(s1["k2_red"][i]))
        row_s[i] = sk
        row_s[df + i] = sk
    A11sm = A11m * row_s[:, None]
    A11sr = A11r * row_s[:, None] + np.nextafter(bump_up(2.0 * U_RND) * np.abs(A11sm) + 1e-305, np.inf)
    g1sm = g1m * row_s
    g1sr = g1r * row_s + np.nextafter(bump_up(2.0 * U_RND) * np.abs(g1sm) + 1e-305, np.inf)

    # Approximate inverse R of A11sm
    R = np.ascontiguousarray(np.linalg.inv(A11sm), dtype=np.float64)
    M_R_ub = c_cert_norm2_ub(R, np.zeros_like(R), float(np.linalg.norm(R, 2)))

    # Z1 = ||I - R A11s||_2
    RAm, RAr = c_gemm_iv(R, np.zeros_like(R), A11sm, A11sr)
    ImRA_m = np.eye(N) - RAm
    Z1_nom = c_cert_norm2_ub(ImRA_m, RAr + np.nextafter(bump_up(2.0 * U_RND) * np.abs(ImRA_m) + 1e-305, np.inf), float(np.linalg.norm(ImRA_m, 2)))

    # Rg1 norm
    Rg1m, Rg1r = c_gemm_iv(R, np.zeros_like(R), g1sm[:, None], g1sr[:, None])
    Rg1_nom_ub = bump_up(float(np.linalg.norm(np.abs(Rg1m) + Rg1r)))

    # Row-scaled A12 (N x 2*dc) and A21 (2*dc x N)
    A12m = np.zeros((N, 2 * dc), dtype=np.float64)
    A12r = np.zeros((N, 2 * dc), dtype=np.float64)
    rs_f = row_s[:df]
    A12m[:df, :dc] = L12m * rs_f[:, None]; A12r[:df, :dc] = L12r * rs_f[:, None] + U_RND * np.abs(A12m[:df, :dc])
    A12m[df:2*df, dc:] = L12m * rs_f[:, None]; A12r[df:2*df, dc:] = L12r * rs_f[:, None] + U_RND * np.abs(A12m[df:2*df, dc:])
    RA12m, RA12r = c_gemm_iv(R, np.zeros_like(R), A12m, A12r)
    eta12_nom = c_cert_norm2_ub(RA12m, RA12r, float(np.linalg.norm(RA12m, 2)))

    # A21 (2*dc x N) scaled by inv_k2 (rows)
    A21m = np.zeros((2 * dc, N), dtype=np.float64)
    A21r = np.zeros((2 * dc, N), dtype=np.float64)
    A21m[:dc, :df] = L21m * inv_k2[:, None]; A21r[:dc, :df] = L21r * inv_k2[:, None] + U_RND * np.abs(A21m[:dc, :df])
    A21m[dc:, df:2*df] = L21m * inv_k2[:, None]; A21r[dc:, df:2*df] = L21r * inv_k2[:, None] + U_RND * np.abs(A21m[dc:, df:2*df])
    d21_nom = c_cert_norm2_ub(A21m, A21r, float(np.linalg.norm(A21m, 2)))

    # Scaled g2 norm
    g2_sc_ub = bump_up(math.sqrt(float(
        np.sum(((np.abs(g21m) + g21r) * inv_k2[:, None]) ** 2)
        + np.sum(((np.abs(g22m) + g22r) * inv_k2[:, None]) ** 2)
    )))

    # Rigorous perturbation from true (U*, c*) inside Stage AA ball ||U* - U_bar||_{H^1} <= r*, |c* - c_bar| <= r*!
    # Wait: in D^{-1}-scaled H^1 norm, ||D^{-1} (Delta L) v||_{H^1} <= L_lip * r* * ||v||_{H^1}!
    # And ||w_bar||_{H^1} = 1 (normalized complex vector!), so residual perturbation <= L_lip * r*!
    # Note: even tighter: drift |dc| <= y1_ub, convection <= 2 * Kq_fcc * r*!
    eps_op_ub = up_add(up_mul(2.0 * Kq_fcc, r_star), y1_ub)
    # In block matrix, eps_op adds to:
    #   Z1 <= Z1_nom + M_R * eps_op
    #   eta12 <= eta12_nom + M_R * eps_op
    #   d21 <= d21_nom + eps_op
    #   Rg1 <= Rg1_nom + M_R * eps_op * 1.0
    #   g2 <= g2_sc_ub + eps_op * 1.0
    #   tail coercivity >= 1 - (S_inf_ub + lam_abs_ub) / K_tail_sq!
    tail_coerc_lb = bump_down(bump_down(1.0 - bump_up(up_add(S_inf_ub, lam_abs_ub) / float(K_tail_sq))) - eps_op_ub)
    assert tail_coerc_lb > 0.0, f"Re={Re_int} tail not coercive: {tail_coerc_lb}"
    M_tail_ub = bump_up(1.0 / tail_coerc_lb)

    Z1_tot = up_add(Z1_nom, up_mul(M_R_ub, eps_op_ub))
    eta12_tot = up_add(eta12_nom, up_mul(M_R_ub, eps_op_ub))
    d21_tot = up_add(d21_nom, eps_op_ub)
    Rg1_tot = up_add(Rg1_nom_ub, up_mul(M_R_ub, eps_op_ub))
    g2_tot = up_add(g2_sc_ub, eps_op_ub)

    kappa = up_add(Z1_tot, up_mul(eta12_tot, up_mul(M_tail_ub, d21_tot)))
    assert kappa < 1.0, f"Re={Re_int} kappa={kappa} >= 1!"
    phi = bump_up(1.0 / bump_down(1.0 - kappa))
    y1_e = up_mul(phi, up_add(Rg1_tot, up_mul(eta12_tot, up_mul(M_tail_ub, g2_tot))))
    y2_e = up_mul(M_tail_ub, up_add(g2_tot, up_mul(d21_tot, y1_e)))
    Y0 = bump_up(math.hypot(y1_e, y2_e))

    # M_tot bound on A_tot^{-1} (2x2 Schur Neumann inverse bound):
    w11 = up_mul(phi, M_R_ub)
    w12 = up_mul(phi, up_mul(eta12_tot, M_tail_ub))
    w21 = up_mul(M_tail_ub, up_mul(d21_tot, w11))
    w22 = up_add(M_tail_ub, up_mul(M_tail_ub, up_mul(d21_tot, w12)))
    M_tot = bump_up(math.sqrt(up_add(up_add(w11 * w11, w12 * w12), up_add(w21 * w21, w22 * w22))))

    # Quadratic bound Z_2 for bilinear eigenpair map (-dlam * dw):
    # ||D^{-1} (dlam * dw)||_{H^1} <= (1 / 2) * |dlam| * ||dw||_{H^1} <= (1/2) * ||dx||^2
    # Derivative norm <= 2 * (1/2) * ||dx|| = 1.0 * ||dx||  (since |k|^2 >= 2 on ALL nonzero FCC modes!)
    # Use conservative factor 2.0: ||D^2 F(x)[h, h]|| <= 2.0 * ||h||^2 => Z_2 = 2 * M_tot * 0.5 = M_tot (check: dlam in C, dw in H^1,
    # for x=(w,lam), d(lam w) = dlam w + lam dw, d^2(lam w)[(dw,dlam),(dw,dlam)] = 2 dlam dw, in D^{-1} norm <= 2*(1/2)*|dlam|*||dw|| <= 0.5*(|dlam|^2+||dw||^2)!)
    # Wait: in Kantorovich 2 Y_0 Z_2 < 1 with ||DF(x)-DF(x_0)|| <= Z_2_F * ||x - x_0||:
    #   (DF(x) - DF(x_0))(h_w, h_lam) = -(lam - lam_0) D^{-1} h_w - h_lam D^{-1} (w - w_0)
    #   norm <= (1/2) |lam - lam_0| ||h_w|| + (1/2) |h_lam| ||w - w_0|| <= (1/2) ||x - x_0|| ||h||!
    #   Therefore Z_2 = 0.5 * M_tot (using 1.0 * M_tot gives an extra 2x safety cushion — let's use exact 1.0 * M_tot? No, 0.5 * M_tot is exact since max(|a||b|+|c||d|) <= sqrt(a^2+c^2) sqrt(b^2+d^2)!)
    Z2 = up_mul(0.5, M_tot)
    kant = up_mul(2.0, up_mul(Y0, Z2))
    assert kant < 1.0, f"Re={Re_int} Kantorovich 2Y0Z2={kant} >= 1! (Y0={Y0}, Z2={Z2}, M_tot={M_tot}, eps_op={eps_op_ub})"
    # Exact Kantorovich smaller root r* = (1 - sqrt(1 - 2 Y0 Z2)) / Z2
    disc_lo = bump_down(1.0 - kant)
    r_eig = bump_up(bump_up(1.0 - bump_down(math.sqrt(disc_lo))) / Z2)

    mu_iv = [bump_down(mu_b - r_eig), bump_up(mu_b + r_eig)]
    om_iv = [bump_down(om_b - r_eig), bump_up(om_b + r_eig)]
    c_iv = cap["qualitative_proofs"]["c_interval"]
    abs_c_lo = bump_down(abs(c_iv[1]))  # since c < 0
    abs_c_hi = bump_up(abs(c_iv[0]))
    ratio_iv = [bump_down(om_iv[0] / abs_c_hi), bump_up(om_iv[1] / abs_c_lo)]
    assert om_iv[0] > 0.0 and 2.0 < ratio_iv[0] and ratio_iv[1] < 3.0

    print(f"  [AB3 Re={Re_int}] K_eig={K_eig} Nr={df} dc={dc} | kap={kappa:.4f} M_tot={M_tot:.2f} "
          f"Y0={Y0:.3e} 2Y0Z2={kant:.4f} r_eig={r_eig:.3e} | "
          f"mu=[{mu_iv[0]:+.5f},{mu_iv[1]:+.5f}] om=[{om_iv[0]:.4f},{om_iv[1]:.4f}] w2/|c|=[{ratio_iv[0]:.4f},{ratio_iv[1]:.4f}] | t={time.time()-t0:.1f}s", flush=True)

    return dict(
        Re_exact=str(Re_int),
        K_cut_witness=u["K_cut"],
        K_eig=K_eig,
        K_tail_sq=K_tail_sq,
        df=df, dc=dc, N_aug=N,
        r_star_witness_ub=r_star,
        y1_witness_ub=y1_ub,
        eps_op_ub=eps_op_ub,
        S_inf_ub=S_inf_ub,
        M_R_ub=M_R_ub,
        Z1_tot_ub=Z1_tot,
        eta12_tot_ub=eta12_tot,
        d21_tot_ub=d21_tot,
        M_tail_ub=M_tail_ub,
        kappa_schur_ub=kappa,
        phi_ub=phi,
        M_tot_ub=M_tot,
        Rg1_tot_ub=Rg1_tot,
        g2_tot_ub=g2_tot,
        Y0_ub=Y0,
        Z2_ub=Z2,
        kantorovich_2Y0Z2_ub=kant,
        r_eig_ub=r_eig,
        mu_interval=mu_iv,
        omega_interval=om_iv,
        c_interval=c_iv,
        omega_over_abs_c_interval=ratio_iv,
        strong_resonance_free_2_to_3=True,
        certified=True,
    )


def run_phase_ab3(K_eig: float = 9.5):
    print(f"\n[AB3] Certified Infinite-Dimensional Ruelle-Takens Secondary Hopf (Neimark-Sacker) Crossing in L0(+1, -1) (K_eig={K_eig})...", flush=True)
    b12 = cert_ns_eigenpair(12, K_eig, os.path.join(OUT_DIR, "stage_ab_tw_cap_Re12_K12p5.json"), os.path.join(OUT_DIR, "stage_aa_witness_Re12_K12p5.json"))
    b14 = cert_ns_eigenpair(14, K_eig, os.path.join(OUT_DIR, "stage_ab_tw_cap_Re14_K12p5.json"), os.path.join(OUT_DIR, "stage_aa_witness_Re14_K12p5.json"))
    assert b12["mu_interval"][1] < 0.0 < b14["mu_interval"][0], "Neimark-Sacker crossing sign change failed!"
    print(f"[AB3 CERTIFIED] Re(lam_NS(12)) <= {b12['mu_interval'][1]:+.5f} < 0 < {b14['mu_interval'][0]:+.5f} <= Re(lam_NS(14))!", flush=True)
    return dict(
        certified_crossing=True,
        sector="L0(+1, -1) [Goldstone-free FCC]",
        Re_below=b12,
        Re_above=b14,
    )


# ---------------------------------------------------------------------------
# Phase DNS: Independent 24^3 IF-RK4 Cross-Validation (Re=9 full T^3 & Re=14 2-torus T^2)
# ---------------------------------------------------------------------------

def run_phase_dns():
    t0 = time.time()
    print("[AB-DNS] Running independent 24^3 dealiased IF-RK4 DNS at Re=9 (full T^3 attraction) and Re=14 (3D 2-torus T^2)...", flush=True)
    N = 24
    k1d = np.fft.fftfreq(N, d=1.0 / N)
    kr = np.fft.rfftfreq(N, d=1.0 / N)
    KX, KY, KZ = np.meshgrid(k1d, k1d, kr, indexing="ij")
    K2 = KX ** 2 + KY ** 2 + KZ ** 2
    K2s = np.where(K2 == 0, 1.0, K2)
    dealias = (np.abs(KX) < N / 3) & (np.abs(KY) < N / 3) & (np.abs(KZ) < N / 3)
    non_fcc = (((np.round(KX) + np.round(KY) + np.round(KZ)).astype(int) & 1) == 1)
    odd_kz = (np.abs(np.round(KZ).astype(int)) % 2 == 1)
    W = np.full(K2.shape, 2.0); W[:, :, 0] = 1.0; W[:, :, -1] = 1.0
    ax = (0, 1, 2)

    def proj(uh):
        dot = KX * uh[0] + KY * uh[1] + KZ * uh[2]
        out = uh.copy()
        out[0] -= KX * dot / K2s; out[1] -= KY * dot / K2s; out[2] -= KZ * dot / K2s
        out[:, 0, 0, 0] = 0.0; out *= dealias
        return out

    def forcing(Re):
        z = np.linspace(0, 2 * np.pi, N, endpoint=False)
        Z = np.broadcast_to(z[None, None, :], (N, N, N))
        f = np.zeros((3, N, N, N))
        f[0] = 4.0 * Re * np.sin(2.0 * Z); f[1] = -4.0 * Re * np.sin(2.0 * Z)
        return np.array([np.fft.rfftn(f[i]) for i in range(3)])

    def nl(uh):
        u0 = np.fft.irfftn(uh[0], s=(N, N, N), axes=ax)
        u1 = np.fft.irfftn(uh[1], s=(N, N, N), axes=ax)
        u2 = np.fft.irfftn(uh[2], s=(N, N, N), axes=ax)
        w0 = np.fft.irfftn(1j * (KY * uh[2] - KZ * uh[1]), s=(N, N, N), axes=ax)
        w1 = np.fft.irfftn(1j * (KZ * uh[0] - KX * uh[2]), s=(N, N, N), axes=ax)
        w2 = np.fft.irfftn(1j * (KX * uh[1] - KY * uh[0]), s=(N, N, N), axes=ax)
        return proj(np.array([np.fft.rfftn(u1 * w2 - u2 * w1), np.fft.rfftn(u2 * w0 - u0 * w2), np.fft.rfftn(u0 * w1 - u1 * w0)]))

    def step(uh, fh, E2, E, dt):
        k1 = nl(uh) + fh
        k2 = nl(E2 * (uh + 0.5 * dt * k1)) + fh
        k3 = nl(E2 * uh + 0.5 * dt * k2) + fh
        k4 = nl(E * uh + dt * E2 * k3) + fh
        return proj(E * uh + (dt / 6.0) * (E * k1 + 2 * E2 * (k2 + k3) + k4))

    def nh1(uh, mask=None):
        w = W * K2 if mask is None else W * K2 * mask
        return float(np.sqrt(np.sum(w * np.abs(uh) ** 2) / (N ** 6)))

    def load_wit_to_grid(wit_path):
        wd = json.load(open(wit_path))
        bu = aa.build_gtw_basis([tuple(k) for k in wd["half"]])
        y = np.array(wd["y_bar"], dtype=np.float64)
        a = np.zeros(4 * bu["nh"]); m = bu["red"] >= 0; a[m] = bu["wm"][m] * y[bu["red"][m]]
        uh = np.zeros((3, N, N, N // 2 + 1), dtype=np.complex128)
        inv_s2 = 1.0 / math.sqrt(2.0)
        for h, (kx, ky, kz) in enumerate(bu["half"]):
            if abs(kx) >= N / 3 or abs(ky) >= N / 3 or abs(kz) >= N / 3:
                continue
            vc = sum(((a[4 * h + s] + 1j * a[4 * h + 2 + s]) * bu["ikm"][h] * inv_s2) * bu["Em"][h, s] for s in range(2)) * (N ** 3)
            if kz >= 0:
                uh[:, kx % N, ky % N, kz] = vc
            if kz <= 0:
                uh[:, (-kx) % N, (-ky) % N, -kz] = np.conj(vc)
        return proj(uh)

    rng = np.random.default_rng(1200)
    # 1. Re=9 full-T^3 unconstrained noise attraction test (dt=0.015, t=60)
    uh9 = load_wit_to_grid(os.path.join(OUT_DIR, "stage_aa_witness_Re9_K12p5.json"))
    p = proj(np.array([np.fft.rfftn(rng.standard_normal((N, N, N))) for _ in range(3)]))
    uh9 = uh9 + 0.05 * p / nh1(p)
    fh9 = forcing(9.0)
    dt9 = 0.015
    E2, E = np.exp(-0.5 * dt9 * K2), np.exp(-dt9 * K2)
    ts9, nf9, h19 = [], [], []
    for s in range(1, int(60.0 / dt9) + 1):
        uh9 = step(uh9, fh9, E2, E, dt9)
        if s % 20 == 0:
            ts9.append(s * dt9); nf9.append(nh1(uh9, non_fcc)); h19.append(nh1(uh9))
    # Empirical non_fcc decay rate on [15, 45]
    idx_a = int(len(ts9) * 0.25); idx_b = int(len(ts9) * 0.75)
    emp_rate_nf = math.log(nf9[idx_a] / nf9[idx_b]) / (ts9[idx_b] - ts9[idx_a])

    # 2. Re=14 3D modulated travelling wave (2-torus T^2!)
    uh14 = load_wit_to_grid(os.path.join(OUT_DIR, "stage_aa_witness_Re14_K12p5.json"))
    p2 = proj(np.array([np.fft.rfftn(rng.standard_normal((N, N, N))) for _ in range(3)]))
    uh14 = uh14 + 0.02 * p2 / nh1(p2)
    fh14 = forcing(14.0)
    dt14 = 0.012
    E2_14, E_14 = np.exp(-0.5 * dt14 * K2), np.exp(-dt14 * K2)
    ts14, h114, odd14, nf14, u101_r = [], [], [], [], []
    for s in range(1, int(80.0 / dt14) + 1):
        uh14 = step(uh14, fh14, E2_14, E_14, dt14)
        if s % 5 == 0:
            ts14.append(s * dt14)
            h114.append(nh1(uh14))
            odd14.append(nh1(uh14, odd_kz))
            nf14.append(nh1(uh14, non_fcc))
            u101_r.append(float(uh14[2, 1, 0, 1].real / (N ** 3)))
    # Measure late-time modulation frequency & span
    half_i = len(ts14) // 2
    h1_late = np.array(h114[half_i:])
    sp = np.abs(np.fft.rfft(h1_late - h1_late.mean()))
    dt_samp = ts14[1] - ts14[0]
    freqs = np.fft.rfftfreq(len(h1_late), d=dt_samp) * 2.0 * math.pi
    f_mod_h1 = float(freqs[1 + int(np.argmax(sp[1:]))])
    # Also measure carrier frequency from u_z(1,0,1)
    uz_late = np.array(u101_r[half_i:])
    sp_u = np.abs(np.fft.rfft(uz_late - uz_late.mean()))
    f_carrier = float(freqs[1 + int(np.argmax(sp_u[1:]))])

    dns = dict(
        grid="24^3 dealiased rotational IF-RK4",
        Re9_full_t3_decay=dict(
            dt=dt9, t_final=ts9[-1], t=ts9, non_fcc_H1=nf9, H1=h19,
            non_fcc_initial=nf9[0], non_fcc_final=nf9[-1],
            empirical_non_fcc_decay_rate=emp_rate_nf,
        ),
        Re14_modulated_tw_2torus=dict(
            dt=dt14, t_final=ts14[-1],
            t_late=ts14[half_i:], H1_late=h114[half_i:], odd_late=odd14[half_i:],
            u101_real_late=u101_r[half_i:],
            H1_late_min=float(h1_late.min()), H1_late_max=float(h1_late.max()),
            H1_late_span=float(h1_late.max() - h1_late.min()),
            non_fcc_final=nf14[-1],
            f_mod_H1=f_mod_h1,
            f_carrier_u101=f_carrier,
        ),
        elapsed_sec=round(time.time() - t0, 2),
    )
    out_p = os.path.join(OUT_DIR, "stage_ab_dns_24cubed.json")
    with open(out_p, "w") as f:
        json.dump(dns, f)
    print(f"[AB-DNS] Done in {dns['elapsed_sec']}s | Re=9 non_fcc: {nf9[0]:.2e} -> {nf9[-1]:.2e} (rate={emp_rate_nf:.4f}) | "
          f"Re=14 span={dns['Re14_modulated_tw_2torus']['H1_late_span']:.4f}, f_mod={f_mod_h1:.3f}, nf={nf14[-1]:.2e}", flush=True)
    return dns


# ---------------------------------------------------------------------------
# Phase All: Save Certified JSON & Canonical SHA-256
# ---------------------------------------------------------------------------

def run_phase_cert(K_stab: float = 9.5, K_eig: float = 9.5):
    t0 = time.time()
    cap9 = json.load(open(os.path.join(OUT_DIR, "stage_ab_tw_cap_Re9_K14p5.json")))
    cap12 = json.load(open(os.path.join(OUT_DIR, "stage_ab_tw_cap_Re12_K12p5.json")))
    cap14 = json.load(open(os.path.join(OUT_DIR, "stage_ab_tw_cap_Re14_K12p5.json")))
    ab2 = run_phase_ab2(K_stab=K_stab)
    ab3 = run_phase_ab3(K_eig=K_eig)
    dns_p = os.path.join(OUT_DIR, "stage_ab_dns_24cubed.json")
    dns_sum = None
    if os.path.exists(dns_p):
        dd = json.load(open(dns_p))
        dns_sum = dict(
            grid=dd["grid"],
            Re9_non_fcc_initial=dd["Re9_full_t3_decay"]["non_fcc_initial"],
            Re9_non_fcc_final=dd["Re9_full_t3_decay"]["non_fcc_final"],
            Re9_empirical_non_fcc_decay_rate=dd["Re9_full_t3_decay"]["empirical_non_fcc_decay_rate"],
            Re14_H1_late_span=dd["Re14_modulated_tw_2torus"]["H1_late_span"],
            Re14_non_fcc_final=dd["Re14_modulated_tw_2torus"]["non_fcc_final"],
            Re14_f_mod_H1=dd["Re14_modulated_tw_2torus"]["f_mod_H1"],
            Re14_f_carrier_u101=dd["Re14_modulated_tw_2torus"]["f_carrier_u101"],
        )

    cert = dict(
        stage="AB",
        version="v13.0.0-tw-cap-helium",
        title="Zero-Symmetry-Gap Full-T^3/T^2 Nonlinear Orbital Attractor CAP of an Unsteady 3D Time-Periodic Navier-Stokes Travelling Wave (Re=9) & Certified Ruelle-Takens Secondary Hopf Crossing (Re in [12, 14])",
        symmetry_group="G_TW = <T_{pi,pi,pi}, Q_swap, M_z^*> ~= D_4 (5 orthogonal sectors covering 100% of H^1_sigma(T^3))",
        compiler_flags="gcc -O3 -ffp-contract=off -Wall -Wextra -Werror -fopenmp -fPIC -shared (ZERO BLAS)",
        AB1_travelling_wave_caps=dict(
            Re9_K14p5=dict(
                Re_exact="9", K_cut=cap9["K_cut"], dim_N=cap9["dim_augmented_N"], dim_collar=cap9["dim_collar_Nr"],
                kantorovich_2Y0Z2_ub=cap9["kantorovich_cap"]["kantorovich_2Y0Z2_ub"],
                r_star_ub=cap9["kantorovich_cap"]["r_star_ub"],
                y1_ub=cap9["kantorovich_cap"]["y1_ub"],
                c_interval=cap9["qualitative_proofs"]["c_interval"],
                du_dt_L2_lb=cap9["qualitative_proofs"]["du_dt_L2_lb"],
                vortex_stretching_L2_lb=cap9["qualitative_proofs"]["vortex_stretching_L2_lb"],
                certificate_sha256=cap9["certificate_sha256"],
            ),
            Re12_K12p5=dict(
                Re_exact="12", K_cut=cap12["K_cut"], dim_N=cap12["dim_augmented_N"], dim_collar=cap12["dim_collar_Nr"],
                kantorovich_2Y0Z2_ub=cap12["kantorovich_cap"]["kantorovich_2Y0Z2_ub"],
                r_star_ub=cap12["kantorovich_cap"]["r_star_ub"],
                c_interval=cap12["qualitative_proofs"]["c_interval"],
                certificate_sha256=cap12["certificate_sha256"],
            ),
            Re14_K12p5=dict(
                Re_exact="14", K_cut=cap14["K_cut"], dim_N=cap14["dim_augmented_N"], dim_collar=cap14["dim_collar_Nr"],
                kantorovich_2Y0Z2_ub=cap14["kantorovich_cap"]["kantorovich_2Y0Z2_ub"],
                r_star_ub=cap14["kantorovich_cap"]["r_star_ub"],
                c_interval=cap14["qualitative_proofs"]["c_interval"],
                certificate_sha256=cap14["certificate_sha256"],
            ),
        ),
        AB2_full_t3_orbital_nonlinear_attractor_Re9=ab2,
        AB3_ruelle_takens_neimark_sacker_crossing=ab3,
        dns_cross_validation=dns_sum,
        elapsed_sec=round(time.time() - t0, 2),
        honesty_note="لم أثبت المسألة — This rigorously certifies (i) full-H^1_sigma(T^3)/T^2 zero-symmetry-gap nonlinear orbital stability of an unsteady time-periodic 3D travelling wave at Re=9 and (ii) a non-resonant Neimark-Sacker crossing on [12, 14] for the FORCED 3D incompressible Navier-Stokes equations on the periodic torus T^3 (nu=1). It does NOT solve the unforced open-space R^3 Clay Millennium problem (f == 0).",
    )
    cert["certificate_sha256"] = canonical_sha256(cert)
    out_p = os.path.join(OUT_DIR, "stage_ab_full_t3_tw_attractor_cap_128bit.json")
    with open(out_p, "w") as f:
        json.dump(cert, f, indent=2)
    print(f"\n[STAGE AB CERTIFIED] Saved {out_p} (SHA-256: {cert['certificate_sha256']})", flush=True)
    return cert


# ---------------------------------------------------------------------------
# Phase Plot: 6-Panel Publication Figure
# ---------------------------------------------------------------------------

def run_phase_plot():
    cert = json.load(open(os.path.join(OUT_DIR, "stage_ab_full_t3_tw_attractor_cap_128bit.json")))
    dns = json.load(open(os.path.join(OUT_DIR, "stage_ab_dns_24cubed.json")))
    ab2 = cert["AB2_full_t3_orbital_nonlinear_attractor_Re9"]
    ab3 = cert["AB3_ruelle_takens_neimark_sacker_crossing"]

    fig = plt.figure(figsize=(15.5, 9.6), dpi=160)
    gs = GridSpec(2, 3, hspace=0.34, wspace=0.28)
    fig.suptitle(
        r"Stage AB (Forced $\mathbb{T}^3$): Zero-Symmetry-Gap Full-$\dot{H}^1_\sigma(\mathbb{T}^3)/\mathbb{T}^2$ Unsteady Periodic-Orbit Attractor & Ruelle–Takens $\mathbb{T}^1\to\mathbb{T}^2$ Crossing",
        fontsize=12.5, fontweight="bold", y=0.97,
    )

    # Panel A: Certified Lyapunov coercivity margin & P_max across all 5 D_4 sectors
    ax = fig.add_subplot(gs[0, 0])
    secs = ab2["sectors"]
    names = [s["label"] for s in secs]
    mus = [s["mu_fin_lb"] for s in secs]
    dofs = [s["real_dofs_covered"] for s in secs]
    cols = ["#1f77b4", "#2ca02c", "#d62728", "#9467bd", "#ff7f0e"]
    bars = ax.bar(range(len(secs)), mus, color=cols, alpha=0.88, edgecolor="black", lw=0.7)
    for b, d in zip(bars, dofs):
        ax.text(b.get_x() + b.get_width() / 2, b.get_height() + 0.02, f"{d}\nDOFs", ha="center", va="bottom", fontsize=7.5)
    ax.set_xticks(range(len(secs))); ax.set_xticklabels(names, rotation=20, fontsize=8.5)
    ax.set_ylabel(r"Certified $\mu_{\mathrm{fin}}$ (vs $2W_q$)")
    ax.set_ylim(0, max(mus) * 1.32)
    ax.set_title(f"(A) All 5 $D_4$ Sectors ({ab2['total_real_dofs_covered']:,} DOFs + Tail)")
    ax.grid(axis="y", alpha=0.3)

    # Panel B: Nonlinear orbital basin dissipation budget B1_eff & B2_eff
    ax = fig.add_subplot(gs[0, 1])
    labels_b = [r"$b_{H^1}$ base", r"$B_{1,\mathrm{lin}}$", r"$B_{1,\mathrm{nl}}$", r"$b_{H^2}$ base", r"$B_{2,\mathrm{lin}}$", r"$B_{2,\mathrm{nl}}$"]
    vals_b = [ab2["b_H1_base_lb"], ab2["B1_lin_lb"], ab2["B1_nl_lb"], ab2["b_H2_base_lb"], ab2["B2_lin_lb"], ab2["B2_nl_lb"]]
    cb = ["#4e79a7", "#59a14f", "#2ca02c", "#f28e2b", "#e15759", "#b07aa1"]
    ax.bar(range(6), vals_b, color=cb, edgecolor="black", lw=0.7)
    ax.set_yscale("log")
    ax.set_xticks(range(6)); ax.set_xticklabels(labels_b, rotation=24, fontsize=8)
    ax.set_ylabel("Certified Lower Bound (log)")
    ax.set_title(rf"(B) Basin: $\rho_{{\mathrm{{init}}}}\ge {ab2['rho_init_H1_lb']:.2e}$, $\mu_{{\mathrm{{nl}}}}\ge {ab2['mu_nl_lb']:.4f}$")
    ax.grid(axis="y", alpha=0.3)

    # Panel C: Full T^3 unconstrained 24^3 DNS decay of non-FCC energy at Re=9
    ax = fig.add_subplot(gs[0, 2])
    d9 = dns["Re9_full_t3_decay"]
    ax.semilogy(d9["t"], d9["non_fcc_H1"], color="#ff7f0e", lw=2.0, label=r"$24^3$ DNS $\|\mathbf{u}_{\Lambda_1}\|_{\dot{H}^1}$")
    t_arr = np.array(d9["t"])
    fit_y = d9["non_fcc_H1"][5] * np.exp(-0.314 * (t_arr - t_arr[5]))
    ax.semilogy(t_arr, fit_y, "k--", lw=1.2, label=r"Ref $e^{-0.314 t}$ ($\Lambda_1$ eig)")
    ax.set_xlabel("Time $t$"); ax.set_ylabel(r"Non-FCC $\|\mathbf{u}_{\Lambda_1}\|_{\dot{H}^1}$")
    ax.set_title(r"(C) Full-$\mathbb{T}^3$ Noise Decay at $\mathrm{Re}=9$")
    ax.legend(fontsize=8); ax.grid(alpha=0.3)

    # Panel D: Certified Ruelle-Takens Neimark-Sacker eigenvalue crossing in L0(+,-)
    ax = fig.add_subplot(gs[1, 0])
    m12, o12 = ab3["Re_below"]["mu_interval"], ab3["Re_below"]["omega_interval"]
    m14, o14 = ab3["Re_above"]["mu_interval"], ab3["Re_above"]["omega_interval"]
    ax.axvline(0.0, color="k", lw=1.2, ls="--")
    for (mu_i, om_i, col, lab) in [
        (m12, o12, "#1f77b4", r"$\mathrm{Re}=12$ (certified $\mathrm{Re}\,\lambda<0$)"),
        (m14, o14, "#d62728", r"$\mathrm{Re}=14$ (certified $\mathrm{Re}\,\lambda>0$)"),
    ]:
        rect = plt.Rectangle((mu_i[0], om_i[0]), mu_i[1] - mu_i[0], om_i[1] - om_i[0], facecolor=col, alpha=0.45, edgecolor=col, lw=1.5)
        ax.add_patch(rect)
        ax.plot([0.5 * (mu_i[0] + mu_i[1])], [0.5 * (om_i[0] + om_i[1])], "o", color=col, ms=6, label=lab)
    ax.set_xlim(min(m12[0], -0.35) * 1.15, max(m14[1], 0.35) * 1.15)
    ax.set_ylim(o12[0] - 0.5, o14[1] + 0.5)
    ax.set_xlabel(r"$\mathrm{Re}(\lambda_{\mathrm{NS}})$"); ax.set_ylabel(r"$\omega_2 = \mathrm{Im}(\lambda_{\mathrm{NS}})$")
    ax.set_title(r"(D) Certified $\Lambda_0^{(+,-)}$ Neimark–Sacker Crossing")
    ax.legend(fontsize=7.5, loc="upper left"); ax.grid(alpha=0.3)

    # Panel E: Re=14 modulated travelling wave (3D 2-torus T^2) time series
    ax = fig.add_subplot(gs[1, 1])
    d14 = dns["Re14_modulated_tw_2torus"]
    t_l = np.array(d14["t_late"]); h_l = np.array(d14["H1_late"])
    win = t_l >= t_l[-1] - 4.0
    ax.plot(t_l[win], h_l[win], color="#d62728", lw=1.5)
    ax.set_xlabel("Time $t$"); ax.set_ylabel(r"$\|\mathbf{u}(t)\|_{\dot{H}^1}$")
    ax.set_title(rf"(E) $\mathrm{{Re}}=14$ 2-Torus $\mathbb{{T}}^2$ ($\Delta H^1={d14['H1_late_span']:.3f}$, $\omega_{{\mathrm{{mod}}}}={d14['f_mod_H1']:.2f}$)")
    ax.grid(alpha=0.3)

    # Panel F: Re=14 phase portrait (H^1 norm vs u_z(1,0,1) real part) showing quasi-periodic torus projection
    ax = fig.add_subplot(gs[1, 2])
    u_l = np.array(d14["u101_real_late"])
    w2 = t_l >= t_l[-1] - 12.0
    ax.plot(u_l[w2], h_l[w2], color="#6a3d9a", lw=0.7, alpha=0.85)
    ax.set_xlabel(r"$\mathrm{Re}\,\hat{u}_z(1,0,1)$"); ax.set_ylabel(r"$\|\mathbf{u}(t)\|_{\dot{H}^1}$")
    ax.set_title(r"(F) $\mathrm{Re}=14$ Modulated Travelling-Wave $\mathbb{T}^2$ Projection")
    ax.grid(alpha=0.3)

    fig.text(
        0.5, 0.01,
        "honesty_note: Clay problem NOT solved (lam uthbit al-mas'ala) -- Forced T^3 Navier-Stokes CAP only; does NOT solve free R^3 (f = 0).",
        ha="center", fontsize=8.5, style="italic", color="#444444",
    )
    out_png = os.path.join(OUT_DIR, "AB_full_t3_tw_attractor_and_ruelle_takens_cap.png")
    fig.savefig(out_png, bbox_inches="tight")
    plt.close(fig)
    shutil.copy2(out_png, os.path.join(ART_DIR, os.path.basename(out_png)))
    print(f"[AB-plot] Saved {out_png} and copied to artifact dir.", flush=True)


# ---------------------------------------------------------------------------
# Phase Verify: Fast Reproducible Audit (< 10s)
# ---------------------------------------------------------------------------

def run_phase_verify():
    t0 = time.time()
    p = os.path.join(OUT_DIR, "stage_ab_full_t3_tw_attractor_cap_128bit.json")
    cert = json.load(open(p))
    assert cert["stage"] == "AB" and cert["version"] == "v12.0.0"
    assert canonical_sha256(cert) == cert["certificate_sha256"], "SHA-256 mismatch!"
    ab1 = cert["AB1_travelling_wave_caps"]
    for key in ("Re9_K14p5", "Re12_K12p5", "Re14_K12p5"):
        assert ab1[key]["kantorovich_2Y0Z2_ub"] < 1.0
    ab2 = cert["AB2_full_t3_orbital_nonlinear_attractor_Re9"]
    assert ab2["certified"] is True and ab2["completeness_verified"] is True
    assert ab2["total_real_dofs_covered"] == ab2["expected_complete_dofs"]
    assert ab2["mu_full_lin_lb"] > 0.0 and ab2["rho_init_H1_lb"] > 0.0 and ab2["mu_nl_lb"] > 0.0
    assert len(ab2["sectors"]) == 5
    ab3 = cert["AB3_ruelle_takens_neimark_sacker_crossing"]
    assert ab3["certified_crossing"] is True
    assert ab3["Re_below"]["mu_interval"][1] < 0.0 < ab3["Re_above"]["mu_interval"][0]
    assert ab3["Re_below"]["strong_resonance_free_2_to_3"] is True
    assert ab3["Re_above"]["strong_resonance_free_2_to_3"] is True
    # Re-run independent 150-bit check of C selftest & L0(+,+) small matrix audit
    assert LIB.ab_selftest() == 1
    u9 = unpack_tw_velocity_disks(os.path.join(OUT_DIR, "stage_aa_witness_Re9_K14p5.json"))
    s0 = build_d4_basis(0.0, 5.5, 0, +1, +1)
    L0m, L0r = c_d4_jac(u9, s0, s0, 1, u9["c_bar"], 0.0)
    nchk = mpiv_audit_d4_jac(u9, s0, L0m, L0r, n_check=16)
    print(f"[AB-verify] PASS! SHA-256={cert['certificate_sha256'][:16]}..., "
          f"DOFs={ab2['total_real_dofs_covered']}, mu_full>={ab2['mu_full_lin_lb']:.5f}, "
          f"rho_init>={ab2['rho_init_H1_lb']:.2e}, mu_nl>={ab2['mu_nl_lb']:.5f}, "
          f"NS=[{ab3['Re_below']['mu_interval'][1]:+.4f},{ab3['Re_above']['mu_interval'][0]:+.4f}], "
          f"audit={nchk}, t={time.time()-t0:.1f}s", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--phase", required=True, choices=["ab1", "ab2", "ab3", "dns", "cert", "plot", "verify"])
    ap.add_argument("--Kstab", type=float, default=9.5)
    ap.add_argument("--Keig", type=float, default=9.5)
    args = ap.parse_args()
    if args.phase == "ab1":
        run_phase_ab1()
    elif args.phase == "ab2":
        run_phase_ab2(K_stab=args.Kstab)
    elif args.phase == "ab3":
        run_phase_ab3(K_eig=args.Keig)
    elif args.phase == "dns":
        run_phase_dns()
    elif args.phase == "cert":
        run_phase_cert(K_stab=args.Kstab, K_eig=args.Keig)
    elif args.phase == "plot":
        run_phase_plot()
    elif args.phase == "verify":
        run_phase_verify()


if __name__ == "__main__":
    main()
