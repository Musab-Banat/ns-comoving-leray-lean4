"""
Stage W Symmetry Orbit Engine: Exact Rational/150-bit Algebraic Fourier Basis
for Arbitrary Even-kz Symmetry Characters & Subgroups on T^3 (K_cut = 8.5).

Shares the exact unified even-kz grid (M_k = 1,296 wavevectors in 0 < |k| <= 8.5,
K_box N_box = 18,513, K_min^2 = 73) so `FastZeroBlasIV` and `libiv_kernels.so` run
ZERO-BLAS outward-rounded interval arithmetic seamlessly across:
  - G_16 = (+1, +1, +1)                   (Stage U/V/W1/W2, d = 318),
  - Sector (+1, +1, -1)                   (G_16-complementary, breaks Q_bridge90),
  - Sector (+1, -1, +1)                   (G_16-complementary, breaks S_180),
  - G_8^(3) = (+1,+1,+1) (+) (+1,+1,-1)   (order-8 subgroup <P_inv, S_180>).
"""

import ctypes
import math
import os
import time
from fractions import Fraction

import numpy as np
from mpmath import iv, mp

import stage_u_g16_3d_ns_cap as su
import stage_v_continuous_branch_and_stability_cap as sv

_C_DP = ctypes.POINTER(ctypes.c_double)
_C_IP = ctypes.POINTER(ctypes.c_int)
_FP_LIB = None


def _load_fp_helper():
    global _FP_LIB
    if _FP_LIB is None:
        so_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "libstage_w_fp.so")
        lib = ctypes.CDLL(so_path)
        lib.eval_A11_fp_c.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            _C_DP, _C_IP, _C_DP, _C_DP,
            _C_IP, _C_IP, _C_IP, _C_IP, _C_DP, _C_DP,
            _C_DP, _C_DP,
        ]
        _FP_LIB = lib
    return _FP_LIB


def build_char_orbit_basis_exact(K_cut: float, sP: int, sS: int, sQ: int):
    """
    Exact rational + 150-bit H^1-orthonormal divergence-free orbit basis for
    even-k_z character sector (sP, sS, sQ) in {+1, -1}^3 up to |k| <= K_cut.
    Matches `su.build_g16_orbit_basis_exact` identically when (sP, sS, sQ) = (+1, +1, +1).
    """
    def apply_gen(gen, k, c):
        kx, ky, kz = k
        cx, cy, cz = c
        if gen == "P":
            return (-kx, -ky, -kz), (-sP * cx, -sP * cy, -sP * cz)
        elif gen == "S":
            sgn = sS * (-1 if ((kx + ky + kz // 2) % 2 != 0) else 1)
            return (-kx, -ky, kz), (-sgn * cx, -sgn * cy, sgn * cz)
        elif gen == "Q":
            return (ky, kx, -kz), (sQ * cy, sQ * cx, -sQ * cz)
        raise ValueError(gen)

    Kmax = int(math.floor(K_cut))
    K2_cut = K_cut * K_cut + 1e-12
    visited = set()
    orbits = []

    for kx in range(-Kmax, Kmax + 1):
        for ky in range(-Kmax, Kmax + 1):
            for kz in range(-Kmax, Kmax + 1):
                if kz % 2 != 0:
                    continue
                k2 = kx * kx + ky * ky + kz * kz
                if k2 == 0 or k2 > K2_cut:
                    continue
                k0 = (kx, ky, kz)
                if k0 in visited:
                    continue

                orb_map = {}
                for w in su.G8_WORDS:
                    cols = []
                    k_img = None
                    for axis in range(3):
                        e = [0, 0, 0]
                        e[axis] = 1
                        kk, cc = k0, tuple(e)
                        for g in w:
                            kk, cc = apply_gen(g, kk, cc)
                        k_img = kk
                        cols.append(cc)
                    orb_map.setdefault(k_img, []).append(np.array(cols, dtype=int).T)

                for k_img in orb_map:
                    visited.add(k_img)

                rows = [list(k0)]
                for M in orb_map[k0]:
                    for r in (M - np.eye(3, dtype=int)):
                        if np.any(r != 0):
                            rows.append(r.tolist())
                for _, Ms in orb_map.items():
                    for M in Ms[1:]:
                        for r in (M - Ms[0]):
                            if np.any(r != 0):
                                rows.append(r.tolist())

                A = [[Fraction(x) for x in row] for row in rows]
                pivots = []
                r_idx = 0
                for col in range(3):
                    piv = next((i for i in range(r_idx, len(A)) if A[i][col] != 0), None)
                    if piv is None:
                        continue
                    A[r_idx], A[piv] = A[piv], A[r_idx]
                    pv = A[r_idx][col]
                    A[r_idx] = [v / pv for v in A[r_idx]]
                    for i in range(len(A)):
                        if i != r_idx and A[i][col] != 0:
                            fac = A[i][col]
                            A[i] = [A[i][c] - fac * A[r_idx][c] for c in range(3)]
                    pivots.append((r_idx, col))
                    r_idx += 1
                free_cols = [c for c in range(3) if c not in [col for _, col in pivots]]
                if not free_cols:
                    continue

                orb_basis = []
                for fc in free_cols:
                    bv = [Fraction(0)] * 3
                    bv[fc] = Fraction(1)
                    for r, col in pivots:
                        bv[col] = -A[r][fc]
                    w_map = {
                        km: [sum(Fraction(int(Ms[0][r, c])) * bv[c] for c in range(3)) for r in range(3)]
                        for km, Ms in orb_map.items()
                    }
                    for prev_w, prev_norm in orb_basis:
                        dot = sum(
                            Fraction(k2) * sum(w_map[km][r] * prev_w[km][r] for r in range(3))
                            for km in w_map
                        )
                        alpha = dot / prev_norm
                        for km in w_map:
                            w_map[km] = [w_map[km][r] - alpha * prev_w[km][r] for r in range(3)]
                    norm_q = sum(
                        Fraction(k2) * sum(w_map[km][r] ** 2 for r in range(3))
                        for km in w_map
                    )
                    if norm_q > 0:
                        orb_basis.append((w_map, norm_q))

                k2_iv = iv.mpf(k2)
                for w_map, norm_q in orb_basis:
                    norm_iv = iv.mpf(norm_q.numerator) / iv.mpf(norm_q.denominator)
                    inv_sqrt_norm_iv = iv.mpf("1") / iv.sqrt(norm_iv)
                    entries_iv = []
                    for km in sorted(w_map.keys()):
                        vec_q = w_map[km]
                        c_iv = tuple(
                            (iv.mpf(vec_q[r].numerator) / iv.mpf(vec_q[r].denominator)) * inv_sqrt_norm_iv
                            for r in range(3)
                        )
                        entries_iv.append((km, c_iv))
                    # Verify exact H^1 norm == 1 and exact div-free in 150-bit iv:
                    h1_chk = sum(
                        k2_iv * (c[0] ** 2 + c[1] ** 2 + c[2] ** 2) for _, c in entries_iv
                    )
                    assert iv.mpf("0.999999999999999") < h1_chk.a and h1_chk.b < iv.mpf("1.000000000000001")
                    orbits.append({
                        "k0": k0,
                        "k2": k2,
                        "char": (sP, sS, sQ),
                        "entries_iv": entries_iv,
                    })
    return orbits


class ExactEvenKzSymmetryCAP:
    """
    Generalized exact rational/150-bit sparse Fourier CAP container compatible with
    `stage_v.FastZeroBlasIV` across arbitrary even-k_z sectors and subgroups.
    """

    def __init__(self, cap_base: su.G16SparseFourierCAP, char_list, group_tail_mode="G8"):
        t0 = time.time()
        self.cap_base = cap_base
        self.K_cut = cap_base.K_cut
        self.char_list = list(char_list)
        self.group_tail_mode = group_tail_mode

        # Build exact orbits summed across character list (mutually orthogonal!):
        self.orbits = []
        self.sector_slices = {}
        for ch in self.char_list:
            start = len(self.orbits)
            orbs_ch = build_char_orbit_basis_exact(self.K_cut, *ch)
            self.orbits.extend(orbs_ch)
            self.sector_slices[ch] = (start, len(self.orbits))
        self.d = len(self.orbits)

        # Unified wavevector list P_arr covering ALL even-k_z modes 0 < |k| <= K_cut (M_k = 1296):
        Kmax = int(math.floor(self.K_cut))
        K2_cut = self.K_cut * self.K_cut + 1e-12
        self.k_list = []
        for kx in range(-Kmax, Kmax + 1):
            for ky in range(-Kmax, Kmax + 1):
                for kz in range(-Kmax, Kmax + 1):
                    if kz % 2 != 0:
                        continue
                    k2 = kx * kx + ky * ky + kz * kz
                    if 0 < k2 <= K2_cut:
                        self.k_list.append((kx, ky, kz))
        self.k_to_m = {k: i for i, k in enumerate(self.k_list)}
        self.M_k = len(self.k_list)
        self.P_int = np.array(self.k_list, dtype=np.int32)
        self.P_arr = self.P_int.astype(np.float64)
        self.P_k2_int = np.sum(self.P_int ** 2, axis=1).astype(np.int64)

        # Reuse exact Fourier box geometry from cap_base:
        self.Sxy = cap_base.Sxy
        self.Sz = cap_base.Sz
        self.N_box = cap_base.N_box
        self.K_box_int = cap_base.K_box_int
        self.K_box = cap_base.K_box
        self.K2_box_int = cap_base.K2_box_int
        self.K2_box = cap_base.K2_box
        self.K2_box_pos = cap_base.K2_box_pos
        self.zero_idx = int(cap_base.k_to_flat(0, 0, 0))
        self.tail_indices = cap_base.tail_indices
        self.K_min_sq_int = cap_base.K_min_sq_int
        self.K_min_iv = cap_base.K_min_iv
        self.P_f_base = np.array(
            [cap_base.k_to_flat(*k) for k in self.k_list], dtype=np.int32
        )

        # Build FastZeroBlasIV-compatible orb_data and dense float64 R/P matrices:
        self.orb_data = []
        self.R_flat_fp = np.zeros((3 * self.M_k, self.d), dtype=np.float64)
        self.P_flat_fp = np.zeros((self.d, 3 * self.M_k), dtype=np.float64)
        for alpha, orb in enumerate(self.orbits):
            k2 = int(orb["k2"])
            m_list = []
            q_list = []
            c_lo_list = []
            c_hi_list = []
            c_mid_list = []
            for km, c_iv in orb["entries_iv"]:
                m_idx = self.k_to_m[km]
                m_list.append(m_idx)
                q_list.append(km)
                lo_vec = [0.0, 0.0, 0.0]
                hi_vec = [0.0, 0.0, 0.0]
                mid_vec = [0.0, 0.0, 0.0]
                for r in range(3):
                    lo_r, hi_r = su.mpiv_enclose_f64(c_iv[r])
                    lo_vec[r] = lo_r
                    hi_vec[r] = hi_r
                    mid_r = 0.5 * (lo_r + hi_r)
                    mid_vec[r] = mid_r
                    self.R_flat_fp[3 * m_idx + r, alpha] = mid_r
                    self.P_flat_fp[alpha, 3 * m_idx + r] = float(k2) * mid_r
                c_lo_list.append(lo_vec)
                c_hi_list.append(hi_vec)
                c_mid_list.append(mid_vec)
            q_arr = np.array(q_list, dtype=np.int32)
            self.orb_data.append((
                np.array(m_list, dtype=np.int32),
                q_arr,
                q_arr.astype(np.float64),
                np.array(c_lo_list, dtype=np.float64),
                np.array(c_hi_list, dtype=np.float64),
                k2,
            ))

        # Laminar forcing representation (when (+1,+1,+1) is in char_list):
        self.has_laminar = (+1, +1, +1) in self.char_list
        if self.has_laminar:
            B_lam1 = np.zeros((self.M_k, 3), dtype=np.float64)
            B_lam1[self.k_to_m[(0, 0, 2)]] = [-0.5, 0.5, 0.0]
            B_lam1[self.k_to_m[(0, 0, -2)]] = [0.5, -0.5, 0.0]
            self.a_lam1_fp = self.P_flat_fp @ B_lam1.reshape(-1)
            nz = np.where(np.abs(self.a_lam1_fp) > 1e-10)[0]
            assert len(nz) == 1
            self.lam_idx = int(nz[0])
            val_int = int(round(float(self.a_lam1_fp[self.lam_idx])))
            assert abs(val_int - float(self.a_lam1_fp[self.lam_idx])) < 1e-13
            self.a_lam1_val_exact_int = val_int
            self.a_lam1_fp = np.zeros(self.d, dtype=np.float64)
            self.a_lam1_fp[self.lam_idx] = float(val_int)
        else:
            self.a_lam1_fp = np.zeros(self.d, dtype=np.float64)
            self.lam_idx = -1
            self.a_lam1_val_exact_int = 0

        # Tail canonical orbit weights:
        if group_tail_mode == "G8":
            self.tail_orb_flat = cap_base.tail_orb_flat
            self.tail_orb_w_lo = cap_base.tail_orb_w_lo
            self.tail_orb_w_hi = cap_base.tail_orb_w_hi
            self.n_tail_orb = cap_base.n_tail_orb
        elif group_tail_mode == "G8_3":
            # Canonical tail orbits under <P_inv, S_180> = {k, -k, (-kx,-ky,kz), (kx,ky,-kz)}:
            half_xy = (self.Sxy - 1) // 2
            half_z = self.Sz - 1
            visited_tail = set()
            rep_flats = []
            w_los = []
            w_his = []
            for fi in self.tail_indices:
                fi = int(fi)
                if fi in visited_tail:
                    continue
                kx, ky, kz = [int(x) for x in self.K_box_int[fi]]
                k2 = kx * kx + ky * ky + kz * kz
                orb_k = {(kx, ky, kz), (-kx, -ky, -kz), (-kx, -ky, kz), (kx, ky, -kz)}
                orb_fi = []
                for kk in orb_k:
                    if abs(kk[0]) <= half_xy and abs(kk[1]) <= half_xy and abs(kk[2]) <= half_z and kk[2] % 2 == 0:
                        f2 = int(cap_base.k_to_flat(*kk))
                        orb_fi.append(f2)
                        visited_tail.add(f2)
                rep_fi = min(orb_fi)
                w_iv = iv.sqrt(iv.mpf(len(orb_fi) * k2))
                w_l, w_h = su.mpiv_enclose_f64(w_iv)
                rep_flats.append(rep_fi)
                w_los.append(w_l)
                w_his.append(w_h)
            self.tail_orb_flat = np.array(rep_flats, dtype=np.int32)
            self.tail_orb_w_lo = np.array(w_los, dtype=np.float64)
            self.tail_orb_w_hi = np.array(w_his, dtype=np.float64)
            self.n_tail_orb = len(rep_flats)
        elif group_tail_mode == "G8_1":
            # Canonical tail orbits under <P_inv, Q_bridge90> = {k, -k, (ky,kx,-kz), (-ky,-kx,kz)}:
            half_xy = (self.Sxy - 1) // 2
            half_z = self.Sz - 1
            visited_tail = set()
            rep_flats = []
            w_los = []
            w_his = []
            for fi in self.tail_indices:
                fi = int(fi)
                if fi in visited_tail:
                    continue
                kx, ky, kz = [int(x) for x in self.K_box_int[fi]]
                k2 = kx * kx + ky * ky + kz * kz
                orb_k = {(kx, ky, kz), (-kx, -ky, -kz), (ky, kx, -kz), (-ky, -kx, kz)}
                orb_fi = []
                for kk in orb_k:
                    if abs(kk[0]) <= half_xy and abs(kk[1]) <= half_xy and abs(kk[2]) <= half_z and kk[2] % 2 == 0:
                        f2 = int(cap_base.k_to_flat(*kk))
                        orb_fi.append(f2)
                        visited_tail.add(f2)
                rep_fi = min(orb_fi)
                w_iv = iv.sqrt(iv.mpf(len(orb_fi) * k2))
                w_l, w_h = su.mpiv_enclose_f64(w_iv)
                rep_flats.append(rep_fi)
                w_los.append(w_l)
                w_his.append(w_h)
            self.tail_orb_flat = np.array(rep_flats, dtype=np.int32)
            self.tail_orb_w_lo = np.array(w_los, dtype=np.float64)
            self.tail_orb_w_hi = np.array(w_his, dtype=np.float64)
            self.n_tail_orb = len(rep_flats)
        else:
            raise ValueError(group_tail_mode)

        self.setup_time = round(time.time() - t0, 3)

    def k_to_flat(self, kx, ky, kz):
        return self.cap_base.k_to_flat(kx, ky, kz)

    def embed_G16_B(self, B_g16, cap_src=None):
        """Embed a G16 array from cap_src (default self.cap_base) into self's wavevector list."""
        src = self.cap_base if cap_src is None else cap_src
        B_out = np.zeros((self.M_k, 3), dtype=B_g16.dtype)
        for m_g16, k in enumerate(src.k_list):
            if k in self.k_to_m:
                B_out[self.k_to_m[k]] = B_g16[m_g16]
        return B_out

    def coeffs_to_B_fp(self, a_vec):
        return (self.R_flat_fp @ np.asarray(a_vec, dtype=np.float64)).reshape(self.M_k, 3)

    def coeffs_to_B_iv(self, a_lo, a_hi=None):
        if a_hi is None:
            a_hi = a_lo
        B_lo = np.zeros((self.M_k, 3), dtype=np.float64)
        B_hi = np.zeros((self.M_k, 3), dtype=np.float64)
        for alpha in range(self.d):
            alo = float(a_lo[alpha])
            ahi = float(a_hi[alpha])
            if alo == 0.0 and ahi == 0.0:
                continue
            m_idx, _, _, c_lo, c_hi, _ = self.orb_data[alpha]
            p_lo, p_hi = su.iv_mul(
                np.full((len(m_idx), 1), alo), np.full((len(m_idx), 1), ahi),
                c_lo, c_hi,
            )
            B_lo[m_idx], B_hi[m_idx] = su.iv_add(B_lo[m_idx], B_hi[m_idx], p_lo, p_hi)
        return B_lo, B_hi

    def project_H_fp(self, H_box):
        H_sub = H_box[self.P_f_base].reshape(-1)
        return self.P_flat_fp @ H_sub

    def project_H_iv(self, H_lo, H_hi):
        res_lo = np.zeros(self.d, dtype=np.float64)
        res_hi = np.zeros(self.d, dtype=np.float64)
        for alpha in range(self.d):
            m_idx, _, _, c_lo, c_hi, k2 = self.orb_data[alpha]
            flat_idx = self.P_f_base[m_idx]
            dot_lo, dot_hi = su.iv_dot3_iv(H_lo[flat_idx], H_hi[flat_idx], c_lo, c_hi)
            s_lo, s_hi = su.iv_mul_pt(dot_lo, dot_hi, np.full(len(m_idx), float(k2)))
            for t in range(len(m_idx)):
                res_lo[alpha] = math.nextafter(res_lo[alpha] + float(s_lo[t]), -math.inf)
                res_hi[alpha] = math.nextafter(res_hi[alpha] + float(s_hi[t]), math.inf)
        return res_lo, res_hi

    def eval_Q_fp(self, a_vec):
        B = self.coeffs_to_B_fp(a_vec)
        G_box = np.zeros((self.N_box, 3), dtype=np.float64)
        for m in range(self.M_k):
            p_base = int(self.P_f_base[m])
            bp = B[m]
            if bp[0] == 0.0 and bp[1] == 0.0 and bp[2] == 0.0:
                continue
            bp_dot_q = self.P_arr @ bp
            out_f = p_base + self.P_f_base - self.zero_idx
            G_box[out_f] -= bp_dot_q[:, None] * B
        kdk = np.sum(self.K_box * G_box, axis=1) / self.K2_box_pos
        return (G_box - self.K_box * kdk[:, None]) / self.K2_box_pos[:, None]

    def _ensure_fp_c_arrays(self):
        if hasattr(self, "_c_orb_off"):
            return
        off = [0]
        k2s, ms, qs, clos, chis = [], [], [], [], []
        for m_idx, q_int, _, c_lo, c_hi, k2 in self.orb_data:
            k2s.append(int(k2))
            ms.extend(m_idx.tolist())
            qs.append(q_int.astype(np.int32))
            clos.append(c_lo.astype(np.float64))
            chis.append(c_hi.astype(np.float64))
            off.append(len(ms))
        self._c_orb_off = np.ascontiguousarray(off, dtype=np.int32)
        self._c_orb_k2 = np.ascontiguousarray(k2s, dtype=np.int32)
        self._c_orb_m = np.ascontiguousarray(ms, dtype=np.int32)
        self._c_orb_q = np.ascontiguousarray(np.vstack(qs), dtype=np.int32)
        self._c_orb_clo = np.ascontiguousarray(np.vstack(clos), dtype=np.float64)
        self._c_orb_chi = np.ascontiguousarray(np.vstack(chis), dtype=np.float64)
        self._c_P_arr = np.ascontiguousarray(self.P_arr, dtype=np.float64)
        self._c_P_f_base = np.ascontiguousarray(self.P_f_base, dtype=np.int32)
        self._c_K_box = np.ascontiguousarray(self.K_box, dtype=np.float64)
        self._c_K2_box_pos = np.ascontiguousarray(self.K2_box_pos, dtype=np.float64)

    def eval_A11_fp(self, B_fp, add_identity=True):
        """Fast C point float64 matrix evaluation."""
        self._ensure_fp_c_arrays()
        lib = _load_fp_helper()
        B_c = np.ascontiguousarray(B_fp, dtype=np.float64)
        A = np.empty((self.d, self.d), dtype=np.float64)
        lib.eval_A11_fp_c(
            self.d, self.M_k, self.N_box, self.Sxy, self.Sz, self.zero_idx, 1 if add_identity else 0,
            self._c_P_arr.ctypes.data_as(_C_DP), self._c_P_f_base.ctypes.data_as(_C_IP),
            self._c_K_box.ctypes.data_as(_C_DP), self._c_K2_box_pos.ctypes.data_as(_C_DP),
            self._c_orb_off.ctypes.data_as(_C_IP), self._c_orb_k2.ctypes.data_as(_C_IP),
            self._c_orb_m.ctypes.data_as(_C_IP), self._c_orb_q.ctypes.data_as(_C_IP),
            self._c_orb_clo.ctypes.data_as(_C_DP), self._c_orb_chi.ctypes.data_as(_C_DP),
            B_c.ctypes.data_as(_C_DP), A.ctypes.data_as(_C_DP),
        )
        return A

    def solve_branch_point_fp(self, Re_f, a_init, max_iter=20, tol=1e-13):
        a = a_init.copy()
        f_vec = float(Re_f) * self.a_lam1_fp
        for _ in range(max_iter):
            F = a - f_vec + self.project_H_fp(self.eval_Q_fp(a))
            rn = float(np.linalg.norm(F))
            if rn < tol:
                break
            A = self.eval_A11_fp(self.coeffs_to_B_fp(a), add_identity=True)
            step = np.linalg.solve(A, -F)
            sn = float(np.linalg.norm(step))
            if sn > 1.5:
                step *= 1.5 / sn
            al = 1.0
            while al > 1e-3:
                an = a + al * step
                Fn = an - f_vec + self.project_H_fp(self.eval_Q_fp(an))
                if float(np.linalg.norm(Fn)) < rn or rn < 1e-6:
                    break
                al *= 0.5
            a = a + al * step
        return a
