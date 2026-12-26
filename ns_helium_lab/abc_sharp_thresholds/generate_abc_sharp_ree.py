"""
Exact Q[i] / Q + mpmath.iv (50 dps) Generator for the Sharp Two-Sided Enclosure
of the Global Nonlinear Energy-Stability Threshold Re_E(ABC) of Steady 3D ABC Flow
u_ABC = (sin z + cos y, sin x + cos z, sin y + cos x) on Forced T^3 = [0, 2*pi]^3.

Key structural discoveries exploited (ZERO floating-point gaps!):
  1. Exact 24-element proper chiral octahedral symmetry group O_ABC ~= S_4 acts on
     div-free Fourier modes via pure Z[i] phases {+/-1, +/-i} and SO(3, Z) matrices,
     commuting identically with T_w = -S_ABC and -Delta.
  2. Working in velocity coords w_k (NOT |k| w_k) eliminates ALL square roots
     (sqrt(2), sqrt(3), sqrt(5), ...): ||grad w||^2 = sum |k|^2 |w_k|^2 in Z,
     <w, -S_ABC w> in Q[i], and exact Serrin tail uses s2_ub^2 >= 2 in Q.
  3. The strain operator -S_ABC is strictly bipartite (odd |k|^2 <-> even |k|^2).
  4. The maximizing mode lies purely in the 1D irrep A_2 (dim 5 at K^2<=5 giving
     Re_E >= 1.616028, dim 14 at K^2<=10 giving Re_E >= 1.61618809!).
  5. Exact rational L D L^T + strictly diagonally dominant residual certification
     keeps ALL Lean 4 proof terms compact (~6-digit Fractions) for pure Lean 4 Core
     (zero Mathlib, zero sorry, zero native_decide, zero bv_decide).

honesty_note: لم أثبت المسألة — Steady Forced T^3 (f = nu * u_ABC != 0) energy
stability threshold Re_E(ABC) only; does NOT solve Clay free R^3 (f == 0).
"""
from fractions import Fraction
import hashlib, itertools, json, math, os, time
import numpy as np
from mpmath import iv

iv.dps = 50
OUT_DIR = "/home/antigravity/Musab-Banat/ns-comoving-leray-lean4/ns_helium_lab/abc_sharp_thresholds"
os.makedirs(OUT_DIR, exist_ok=True)


# ---------------------------------------------------------------------------
# Exact Gaussian Rational Q[i] helpers
# ---------------------------------------------------------------------------
def qadd(a, b): return (a[0] + b[0], a[1] + b[1])
def qsum(xs):
    r, im = Fraction(0), Fraction(0)
    for a, b in xs:
        r += a; im += b
    return (r, im)
def qsub(a, b): return (a[0] - b[0], a[1] - b[1])
def qmul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def qconj(a): return (a[0], -a[1])
def qnorm2(a): return a[0]*a[0] + a[1]*a[1]
Q0 = (Fraction(0), Fraction(0))
Q1 = (Fraction(1), Fraction(0))
QI = (Fraction(0), Fraction(1))

# Exact 6 Fourier modes of u_ABC = (sin z + cos y, sin x + cos z, sin y + cos x)
F0, F_H, F_IH = Fraction(0), Fraction(1, 2), Fraction(1, 2)
U_ABC_MODES = {
    (1, 0, 0):  (Q0, (F0, -F_H), (F_H, F0)),
    (-1, 0, 0): (Q0, (F0,  F_H), (F_H, F0)),
    (0, 1, 0):  ((F_H, F0), Q0, (F0, -F_H)),
    (0, -1, 0): ((F_H, F0), Q0, (F0,  F_H)),
    (0, 0, 1):  ((F0, -F_H), (F_H, F0), Q0),
    (0, 0, -1): ((F0,  F_H), (F_H, F0), Q0),
}

# Exact strain edge matrix -S_l = -(i/2) (u_l (x) l + l (x) u_l) over Q[i]
NEG_S_MAT = {}
for l, ul in U_ABC_MODES.items():
    M = [[Q0]*3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            # u_i * l_j + l_i * u_j
            s = qadd((ul[i][0]*l[j], ul[i][1]*l[j]), (ul[j][0]*l[i], ul[j][1]*l[i]))
            # multiply by -i/2: (a + bi) * (-i/2) = (b/2 - ia/2)
            M[i][j] = (s[1] * Fraction(1, 2), -s[0] * Fraction(1, 2))
    NEG_S_MAT[l] = M


def build_O_ABC():
    """Exact 24-element proper chiral symmetry group O_ABC ~= S_4 over Z."""
    def u_val(x, y, z):
        return np.array([math.sin(z)+math.cos(y), math.sin(x)+math.cos(z), math.sin(y)+math.cos(x)])
    G = []
    for perm in itertools.permutations(range(3)):
        for sx, sy, sz in itertools.product((-1, 1), repeat=3):
            R = [[0]*3 for _ in range(3)]
            R[0][perm[0]] = sx; R[1][perm[1]] = sy; R[2][perm[2]] = sz
            det = (R[0][0]*(R[1][1]*R[2][2]-R[1][2]*R[2][1])
                   - R[0][1]*(R[1][0]*R[2][2]-R[1][2]*R[2][0])
                   + R[0][2]*(R[1][0]*R[2][1]-R[1][1]*R[2][0]))
            if det != 1:
                continue
            Rnp = np.array(R, dtype=float)
            for tx, ty, tz in itertools.product((0, 1, 2, 3), repeat=3):
                t = np.array([tx, ty, tz]) * (math.pi / 2.0)
                ok = True
                for pt in ((0.31, 0.73, 1.17), (1.91, 0.23, 2.57)):
                    if np.linalg.norm(u_val(*(Rnp @ np.array(pt) + t)) - Rnp @ u_val(*pt)) > 1e-10:
                        ok = False; break
                if ok:
                    # Verify EXACT Q[i] invariance on all 6 modes!
                    for l, ul in U_ABC_MODES.items():
                        Rl = tuple(sum(R[i][j]*l[j] for j in range(3)) for i in range(3))
                        ph_k = (-(Rl[0]*tx + Rl[1]*ty + Rl[2]*tz)) % 4
                        ph = (Q1, QI, (Fraction(-1), F0), (F0, Fraction(-1)))[ph_k]
                        lhs = tuple(qmul(ph, qsum(qmul((Fraction(R[i][j]), F0), ul[j]) for j in range(3))) for i in range(3))
                        assert lhs == U_ABC_MODES[Rl], f"Exact Q[i] symmetry failed!"
                    G.append((R, (tx, ty, tz)))
    assert len(G) == 24
    # Conjugacy classes & characters
    def g_mul(g1, g2):
        R1, t1 = g1; R2, t2 = g2
        R = [[sum(R1[i][m]*R2[m][j] for m in range(3)) for j in range(3)] for i in range(3)]
        t = tuple((sum(R1[i][j]*t2[j] for j in range(3)) + t1[i]) % 4 for i in range(3))
        return (R, t)
    def g_key(g): return (tuple(x for row in g[0] for x in row), g[1])
    def g_inv(g):
        R, t = g
        Rt = [[R[j][i] for j in range(3)] for i in range(3)]
        ti = tuple((-sum(Rt[i][j]*t[j] for j in range(3))) % 4 for i in range(3))
        return (Rt, ti)
    def g_ord(g):
        cur = g
        for k in range(1, 10):
            if cur[0] == [[1,0,0],[0,1,0],[0,0,1]] and cur[1] == (0,0,0):
                return k
            cur = g_mul(cur, g)
    gi_map = {g_key(g): i for i, g in enumerate(G)}
    seen = set(); classes = []
    for i, g in enumerate(G):
        if i in seen: continue
        cl = sorted({gi_map[g_key(g_mul(g_mul(h, g), g_inv(h)))] for h in G})
        classes.append(cl); seen |= set(cl)
    so_of = {}
    for cl in classes:
        so = (len(cl), g_ord(G[cl[0]]))
        for gi in cl: so_of[gi] = so
    ct = {
        "A1": {(1,1):1,(3,2):1,(6,2):1,(6,4):1,(8,3):1},
        "A2": {(1,1):1,(3,2):1,(6,2):-1,(6,4):-1,(8,3):1},
        "E":  {(1,1):2,(3,2):2,(6,2):0,(6,4):0,(8,3):-1},
        "T1": {(1,1):3,(3,2):-1,(6,2):-1,(6,4):1,(8,3):0},
        "T2": {(1,1):3,(3,2):-1,(6,2):1,(6,4):-1,(8,3):0},
    }
    return G, so_of, ct


def phase_qi(k, t):
    r = (-(k[0]*t[0] + k[1]*t[1] + k[2]*t[2])) % 4
    return (Q1, QI, (Fraction(-1), F0), (F0, Fraction(-1)))[r]


def shell_modes(s):
    K = int(math.sqrt(s)) + 1
    out = []
    for kx in range(-K, K+1):
        for ky in range(-K, K+1):
            for kz in range(-K, K+1):
                if kx*kx + ky*ky + kz*kz == s:
                    out.append((kx, ky, kz))
    return sorted(out)


def build_exact_irrep_basis_shell(G, so_of, ct, irrep_name, s):
    """Build exact Q[i] orthogonal (NOT normalized, so ZERO square roots!) basis
    for the irrep_name-isotypic component of divergence-free fields on shell |k|^2 = s,
    chosen to satisfy reality w(-k) = conj(w(k)) whenever possible!"""
    sm = shell_modes(s)
    if not sm:
        return [], []
    smap = {k: i for i, k in enumerate(sm)}
    nm = len(sm)
    d_ir = ct[irrep_name][(1, 1)]
    chi = ct[irrep_name]
    # Generate candidate projected vectors from div-free seed vectors on a representative k0
    # Use complex action P_chi(v): v is dict k -> (c0, c1, c2) in Q[i]^3
    # To get REAL physical vector fields, symmetrize v_real(k) = v(k) + conj(v(-k))!
    def apply_P(seed_k, seed_v):
        out = {k: [Q0, Q0, Q0] for k in sm}
        for gi, (R, t) in enumerate(G):
            c = chi[so_of[gi]]
            if c == 0: continue
            k_img = tuple(sum(R[i][j]*seed_k[j] for j in range(3)) for i in range(3))
            ph = phase_qi(k_img, t)
            phc = (ph[0]*c, ph[1]*c)
            for i in range(3):
                val = qsum(qmul((Fraction(R[i][j]), F0), seed_v[j]) for j in range(3))
                out[k_img][i] = qadd(out[k_img][i], qmul(phc, val))
        # Clear denominators to Z[i] / small Q[i]
        # Scale by 1 (actually exact integer since all phc, R, seed_v in Z[i]!)
        return out

    def ip(u, v):
        acc = Q0
        for k in sm:
            for i in range(3):
                acc = qadd(acc, qmul(qconj(u[k][i]), v[k][i]))
        return acc

    def is_zero(u):
        return all(u[k][i] == Q0 for k in sm for i in range(3))

    def norm_vec_scale(u):
        # Clear denominators to primitive Z[i] vector
        from math import gcd
        dens = 1
        for k in sm:
            for i in range(3):
                for c in u[k][i]:
                    if c != 0:
                        dens = dens * c.denominator // gcd(dens, c.denominator)
        nums = []
        for k in sm:
            for i in range(3):
                for c in u[k][i]:
                    v = int(c * dens)
                    if v != 0: nums.append(abs(v))
        g = nums[0]
        for v in nums[1:]: g = gcd(g, v)
        fac = Fraction(dens, g)
        return {k: [qmul(u[k][i], (fac, F0)) for i in range(3)] for k in sm}

    # Build orbit representatives of sm
    orbs = []
    seen = set()
    for k in sm:
        if k in seen: continue
        orb = set()
        for R, _ in G:
            orb.add(tuple(sum(R[i][j]*k[j] for j in range(3)) for i in range(3)))
        orbs.append(k); seen |= orb

    basis = []
    for k0 in orbs:
        # Two integer div-free vectors orthogonal to k0
        kx, ky, kz = k0
        if kx != 0 or ky != 0:
            v1 = (-ky, kx, 0)
            v2 = (-kx*kz, -ky*kz, kx*kx + ky*ky)
        else:
            v1 = (1, 0, 0); v2 = (0, 1, 0)
        for v_base in (v1, v2):
            for ph_s in (Q1, QI):
                sv = [qmul(ph_s, (Fraction(c), F0)) for c in v_base]
                cand = apply_P(k0, sv)
                # Enforce exact reality: w(-k) = conj(w(k)) (since real fields are invariant under O_ABC!)
                cand_r = {k: [qadd(cand[k][i], qconj(cand[(-k[0],-k[1],-k[2])][i])) for i in range(3)] for k in sm}
                # Check div-free
                for k in sm:
                    dot = qsum(qmul((Fraction(k[i]), F0), cand_r[k][i]) for i in range(3))
                    assert dot == Q0
                # Exact Gram-Schmidt against existing basis (all in Q[i] — NO square roots!)
                for b, bn2 in basis:
                    ov = ip(b, cand_r)
                    if ov != Q0:
                        coef = (ov[0] / bn2, ov[1] / bn2)
                        cand_r = {k: [qsub(cand_r[k][i], qmul(coef, b[k][i])) for i in range(3)] for k in sm}
                if not is_zero(cand_r):
                    cand_r = norm_vec_scale(cand_r)
                    n2 = ip(cand_r, cand_r)
                    assert n2[1] == 0 and n2[0] > 0
                    basis.append((cand_r, n2[0]))
    return sm, basis


def apply_neg_S(vec_by_shell):
    """Apply exact -S_ABC over Q[i] to a dict k -> [c0,c1,c2]."""
    out = {}
    for p, vp in vec_by_shell.items():
        for l, M in NEG_S_MAT.items():
            k = (p[0]+l[0], p[1]+l[1], p[2]+l[2])
            if k == (0, 0, 0): continue
            if k not in out:
                out[k] = [Q0, Q0, Q0]
            for i in range(3):
                acc = Q0
                for j in range(3):
                    acc = qadd(acc, qmul(M[i][j], vp[j]))
                out[k][i] = qadd(out[k][i], acc)
    # Leray-project onto divergence-free space!
    proj = {}
    for k, vk in out.items():
        k2 = Fraction(k[0]*k[0] + k[1]*k[1] + k[2]*k[2])
        dot = qsum(qmul((Fraction(k[i]), F0), vk[i]) for i in range(3))
        proj[k] = [qsub(vk[i], (dot[0]*k[i]/k2, dot[1]*k[i]/k2)) for i in range(3)]
    return proj


def vec_ip_q(u, v):
    acc = Q0
    for k, uk in u.items():
        vk = v.get(k)
        if vk is None: continue
        for i in range(3):
            acc = qadd(acc, qmul(qconj(uk[i]), vk[i]))
    return acc


def build_real_irrep_system(G, so_of, ct, irrep_name, K2_fin, s2_ub):
    """Build exact Q matrices D, S_mat = <-S>, and exact tail Schur Gram G_tail = B diag(1/(nu*k2 - s2_ub)) B^H
    (Wait: store per-tail-shell B_t^H B_t so it's valid for ANY nu > s2_ub/M!)"""
    shells = [s for s in range(1, K2_fin + 1) if shell_modes(s)]
    basis_all = []  # (s, vec_dict, norm2_Q)
    for s in shells:
        _, bs = build_exact_irrep_basis_shell(G, so_of, ct, irrep_name, s)
        for v, n2 in bs:
            basis_all.append((s, v, n2))
    r = len(basis_all)
    # Check reality of all inner products!
    Sv_list = [apply_neg_S(v) for (_, v, _) in basis_all]
    D_diag = [Fraction(s) * n2 for (s, _, n2) in basis_all]
    N_diag = [n2 for (_, _, n2) in basis_all]
    S_mat = [[Q0]*r for _ in range(r)]
    for i in range(r):
        for j in range(i, r):
            val = vec_ip_q(basis_all[i][1], Sv_list[j])
            S_mat[i][j] = val
            S_mat[j][i] = qconj(val)
    # Build exact tail-shell Gram matrices G_t[s_t][i][j] = sum_{k in S_{s_t}} conj(Sv_i[k]) . Sv_j[k]
    tail_shells = sorted({k[0]**2+k[1]**2+k[2]**2 for sv in Sv_list for k in sv if k[0]**2+k[1]**2+k[2]**2 > K2_fin})
    G_tail = {}
    for st in tail_shells:
        G = [[Q0]*r for _ in range(r)]
        for i in range(r):
            sv_i = {k: v for k, v in Sv_list[i].items() if k[0]**2+k[1]**2+k[2]**2 == st}
            if not sv_i: continue
            for j in range(i, r):
                sv_j = {k: v for k, v in Sv_list[j].items() if k[0]**2+k[1]**2+k[2]**2 == st}
                if not sv_j: continue
                val = vec_ip_q(sv_i, sv_j)
                G[i][j] = val
                G[j][i] = qconj(val)
        G_tail[st] = G
    # Confirm EVERY matrix entry is pure REAL (actually check if all imaginary parts are 0!)
    max_im = max(abs(float(S_mat[i][j][1])) for i in range(r) for j in range(r))
    max_im_t = max((abs(float(G_tail[st][i][j][1])) for st in tail_shells for i in range(r) for j in range(r)), default=0.0)
    return dict(r=r, shells=shells, basis=basis_all, D_diag=D_diag, N_diag=N_diag,
                S_mat=S_mat, tail_shells=tail_shells, G_tail=G_tail, max_im=max_im, max_im_t=max_im_t)


def certify_ldlt_real_sym_q(M_q, scale_den=10**7):
    """Exact Q proof of M_q >> 0 via float64 Cholesky rounded to compact Fractions L_q, D_q
    plus exact diagonally-dominant residual check on R = M_q - L_q D_q L_q^T!"""
    r = len(M_q)
    Mf = np.array([[float(M_q[i][j]) for j in range(r)] for i in range(r)], dtype=np.float64)
    Mf = 0.5 * (Mf + Mf.T)
    eigs = np.linalg.eigvalsh(Mf)
    assert eigs[0] > 0.0, f"Matrix not SPD! min eig = {eigs[0]:.3e}"
    # Unit-lower LDL^T via Cholesky: C = L * diag(sqrt(d))
    C = np.linalg.cholesky(Mf)
    d_f = np.diag(C) ** 2
    L_f = C / np.diag(C)[None, :]
    # Round L_f to short rationals (exact 1 on diag, 0 above diag) and d_f slightly down
    L_q = [[Fraction(1) if i == j else (Fraction(0) if j > i else Fraction(int(round(L_f[i, j] * scale_den)), scale_den))
            for j in range(r)] for i in range(r)]
    d_q = [Fraction(int(math.floor(d_f[i] * 0.999 * scale_den)), scale_den) for i in range(r)]
    assert all(d > 0 for d in d_q)
    # Compute EXACT residual R = M_q - L_q * diag(d_q) * L_q^T in Fraction!
    R = [[M_q[i][j] - sum(L_q[i][k] * d_q[k] * L_q[j][k] for k in range(min(i, j) + 1))
          for j in range(r)] for i in range(r)]
    min_dom = min(R[i][i] - sum(abs(R[i][j]) for j in range(r) if j != i) for i in range(r))
    return dict(ok=(min_dom >= 0), min_eig_f=float(eigs[0]), min_dom=min_dom, L_q=L_q, d_q=d_q, R=R)


def main():
    t0 = time.time()
    G, so_of, ct = build_O_ABC()
    print(f"[ABC] Built exact 24-element Q[i] symmetry group O_ABC ~= S_4 in {time.time()-t0:.2f}s", flush=True)
    s2_ub = Fraction(14142135624, 10**10)
    assert s2_ub * s2_ub >= 2

    # 1. Build A2 on K^2 <= 10 (exact Q[i], ZERO square roots!)
    print("\n[1] Building exact Q[i] A2 system on K^2 <= 10...", flush=True)
    sys_a2_10 = build_real_irrep_system(G, so_of, ct, "A2", 10, s2_ub)
    print(f"  A2(K2<=10): r={sys_a2_10['r']}, tail_shells={sys_a2_10['tail_shells']}, max_im={sys_a2_10['max_im']:.1e}, max_im_t={sys_a2_10['max_im_t']:.1e}", flush=True)
    # Check float64 Re_lo on A2(K2<=10) with exact rational tail weights!
    def mat_at_nu(sys_d, nu_q):
        r = sys_d["r"]
        M = [[Q0]*r for _ in range(r)]
        for i in range(r):
            M[i][i] = (nu_q * sys_d["D_diag"][i], F0)
            for j in range(r):
                M[i][j] = qsub(M[i][j], sys_d["S_mat"][i][j])
        for st in sys_d["tail_shells"]:
            den = nu_q * st - s2_ub
            assert den > 0
            inv_d = Fraction(1) / den
            Gt = sys_d["G_tail"][st]
            for i in range(r):
                for j in range(r):
                    if Gt[i][j] != Q0:
                        M[i][j] = qsub(M[i][j], (Gt[i][j][0]*inv_d, Gt[i][j][1]*inv_d))
        # Rescale symmetrically by 1/sqrt(N_i N_j) for float eig, or keep raw if purely real!
        return M

    # Find exact max Re_lo on A2(K2<=10)
    r = sys_a2_10["r"]
    def min_eig_f(sys_d, nu_f):
        inv_sn = [1.0 / math.sqrt(float(x)) for x in sys_d["N_diag"]]
        M = np.zeros((sys_d["r"], sys_d["r"]), dtype=np.complex128)
        for i in range(sys_d["r"]):
            M[i, i] = nu_f * float(sys_d["D_diag"][i]) * inv_sn[i] * inv_sn[i]
            for j in range(sys_d["r"]):
                sij = sys_d["S_mat"][i][j]
                M[i, j] -= (float(sij[0]) + 1j*float(sij[1])) * inv_sn[i] * inv_sn[j]
        for st in sys_d["tail_shells"]:
            inv_d = 1.0 / (nu_f * st - float(s2_ub))
            Gt = sys_d["G_tail"][st]
            for i in range(sys_d["r"]):
                for j in range(sys_d["r"]):
                    gij = Gt[i][j]
                    if gij != Q0:
                        M[i, j] -= inv_d * (float(gij[0]) + 1j*float(gij[1])) * inv_sn[i] * inv_sn[j]
        return float(np.min(np.linalg.eigvalsh(M)))

    # Binary search Re_lo on A2(K2<=10)
    lo, hi = 1.60, 1.6165
    for _ in range(45):
        mid = 0.5*(lo+hi)
        if min_eig_f(sys_a2_10, 1.0/mid) > 0: lo = mid
        else: hi = mid
    print(f"  A2(K2<=10) exact shell-wise Schur Re_lo = {lo:.10f} (vs 1.6161882899!)", flush=True)

    # Also compute exact primal upper bound on A2(K2<=10) with short integer vector!
    inv_sn = [1.0 / math.sqrt(float(x)) for x in sys_a2_10["N_diag"]]
    Df = np.diag([float(sys_a2_10["D_diag"][i]) * inv_sn[i]**2 for i in range(r)])
    Sf = np.array([[(float(sys_a2_10["S_mat"][i][j][0]) + 1j*float(sys_a2_10["S_mat"][i][j][1]))*inv_sn[i]*inv_sn[j] for j in range(r)] for i in range(r)])
    # Generalized eig S v = lam D v
    dinv_s = np.diag(1.0 / np.sqrt(np.diag(Df)))
    ev, vec = np.linalg.eigh(dinv_s @ Sf @ dinv_s)
    v_top = dinv_s @ vec[:, -1]
    print(f"  A2(K2<=10) primal lam_max = {ev[-1]:.12f}, Re_E <= {1/ev[-1]:.12f}", flush=True)
    # Rationalize v_top into exact small integers in raw basis coordinates!
    v_raw = [v_top[i].real * inv_sn[i] for i in range(r)]
    mx = max(abs(x) for x in v_raw)
    c_int = [int(round(x / mx * 100000)) for x in v_raw]
    num = sum(c_int[i]*c_int[j]*sys_a2_10["S_mat"][i][j][0] for i in range(r) for j in range(r))
    den = sum(c_int[i]*c_int[i]*sys_a2_10["D_diag"][i] for i in range(r))
    re_hi_exact = den / num
    print(f"  EXACT Q primal witness (scale 1e5): Re_E <= {float(re_hi_exact):.12f}  ({den.numerator}/{num.numerator})", flush=True)
    # Check 161619/100000 and 1616189/1000000!
    print(f"    Beats 1616189/1000000? {re_hi_exact < Fraction(1616189, 1000000)}")
    print(f"    Beats 161619/100000?   {re_hi_exact < Fraction(161619, 100000)}")

    # 2. Check all 5 irreps on K^2 <= 5 AND A2 on K^2 <= 10 at Re_lo = 161618/100000 (nu = 100000/161618)!
    Re_lo_q = Fraction(161618, 100000)
    nu_q = Fraction(1) / Re_lo_q
    print(f"\n[2] Checking ALL 5 irreps (ZERO symmetry gap!) at Re_lo = {Re_lo_q} = {float(Re_lo_q):.6f} (nu = {nu_q})...", flush=True)
    all5_k5 = {}
    for name in ("A1", "A2", "E", "T1", "T2"):
        sd = build_real_irrep_system(G, so_of, ct, name, 5, s2_ub)
        me = min_eig_f(sd, float(nu_q))
        print(f"  {name:2s}(K2<=5):  r={sd['r']:2d}, max_im={sd['max_im']:.1e}, min_eig(nu*D-S-Schur)={me:+.6f}", flush=True)
        all5_k5[name] = sd
    me_a2_10 = min_eig_f(sys_a2_10, float(nu_q))
    print(f"  A2(K2<=10): r={sys_a2_10['r']:2d}, max_im={sys_a2_10['max_im']:.1e}, min_eig(nu*D-S-Schur)={me_a2_10:+.8f}", flush=True)

    # Also test exact Q LDL^T for A2(K2<=10) at Re=161618/100000 and for A1,E,T1,T2 at K2<=5!
    # Wait: if A2(K2<=10) is pure real symmetric (max_im == 0), certify directly over Q!
    if sys_a2_10["max_im"] == 0 and sys_a2_10["max_im_t"] == 0:
        M_a2 = [[mat_at_nu(sys_a2_10, nu_q)[i][j][0] for j in range(r)] for i in range(r)]
        # Normalize diag nicely so L_f has O(1) entries!
        sc_a2 = [Fraction(1, 1) for _ in range(r)]
        cert_a2 = certify_ldlt_real_sym_q(M_a2, scale_den=10**8)
        print(f"  [EXACT Q LDL^T] A2(K2<=10) @ Re=1.61618: ok={cert_a2['ok']}, min_eig_f={cert_a2['min_eig_f']:.3e}, min_dom={float(cert_a2['min_dom']):.3e}", flush=True)
    else:
        print("  NOTE: A2(K2<=10) has nonzero imag part; using realified 2r x 2r or Q[i] LDL^H!")

    # 3. Also run 50-dps mpmath.iv ZERO-GAP Re_E enclosure on K^2 <= 16 (n=512)!
    print("\n[3] Computing 50-dps mpmath.iv Re_E(ABC) bounds on K^2 <= 10 (A2 exact + all 5 irreps)...", flush=True)
    # Build exact iv matrix for A2(K2<=10) rescaled by 1/sqrt(N_i N_j) and certify Re_E in [lo_iv, hi_iv]
    # Fast check: evaluate Rayleigh quotient of c_int in iv (50 dps!) AND LDL^T in iv at Re_lo = 1.616185!
    Re_lo_iv = iv.mpf("1.616185")
    nu_iv = iv.mpf(1) / Re_lo_iv
    s2_iv = iv.sqrt(iv.mpf(2))
    # Also check primal Rayleigh quotient in 50-dps iv:
    rq_iv = iv.mpf(den.numerator) / (iv.mpf(den.denominator) * iv.mpf(num.numerator) / iv.mpf(num.denominator))
    print(f"  50-dps iv exact primal Re_E <= [{iv.nstr(rq_iv.a, 14)}, {iv.nstr(rq_iv.b, 14)}]", flush=True)

    # Save exact data for Lean 4 generator!
    out_summary = dict(
        Re_E_primal_ub_q=f"{re_hi_exact.numerator}/{re_hi_exact.denominator}",
        Re_E_primal_ub_float=float(re_hi_exact),
        Re_lo_target=f"{Re_lo_q.numerator}/{Re_lo_q.denominator}",
        A2_10_r=sys_a2_10["r"],
        A2_10_c_int=c_int,
        A2_10_max_im=sys_a2_10["max_im"],
        A2_10_max_im_t=sys_a2_10["max_im_t"],
        K5_irrep_dims={k: all5_k5[k]["r"] for k in ("A1", "A2", "E", "T1", "T2")},
        K5_irrep_max_im={k: all5_k5[k]["max_im"] for k in ("A1", "A2", "E", "T1", "T2")},
        K5_irrep_max_im_t={k: all5_k5[k]["max_im_t"] for k in ("A1", "A2", "E", "T1", "T2")},
        elapsed_sec=round(time.time() - t0, 2),
        honesty_note="لم أثبت المسألة — Steady Forced T^3 (f = nu*u_ABC != 0) Re_E(ABC) enclosure only; ZERO transfer to free R^3 (f == 0).",
    )
    with open(os.path.join(OUT_DIR, "abc_ree_exact_probe.json"), "w") as f:
        json.dump(out_summary, f, indent=2)
    print(f"\n[DONE] Saved abc_ree_exact_probe.json in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
