"""
Non-intrusive split runner for Stage AA ZERO-BLAS infinite-dimensional TW CAPs.
Imports stage_aa_hopf_periodic_orbit_cap read-only (zero edits to stage_aa_*),
splitting `pre` (basis/residual/150-bit audit/R_pt/tail) and `collar` (streamed
collar Gram bounds + 150-bit Schur-Kantorovich + qualitative proofs) into short
checkpointed steps to stay well inside command time limits.

honesty_note: لم أثبت المسألة — Forced T^3 periodic travelling-wave CAP only;
does NOT solve the Clay Millennium Problem on free R^3 (f == 0).
"""
import argparse, ctypes, hashlib, json, math, os, sys, time
from fractions import Fraction
import numpy as np
from mpmath import iv

LAB_DIR = "/home/antigravity/ns_relay_lab"
OUT_DIR = os.path.join(LAB_DIR, "out")
sys.path.insert(0, LAB_DIR)
import stage_aa_hopf_periodic_orbit_cap as aa

_c_dp = ctypes.POINTER(ctypes.c_double)
bump_down = aa.bump_down
bump_up = aa.bump_up
up_add = aa.up_add
up_mul = aa.up_mul
gamma_up = aa.gamma_up
U_RND = aa.U_RND
SUB_PAD = aa.SUB_PAD


def canonical_sha256(obj: dict) -> str:
    d = {k: v for k, v in obj.items() if k != "certificate_sha256"}
    return hashlib.sha256(json.dumps(d, sort_keys=True).encode()).hexdigest()


def run_pre(Re_int: int, K: float, tag: str):
    t0 = time.time()
    wit_p = os.path.join(OUT_DIR, f"stage_aa_witness_Re{Re_int}_K{str(K).replace('.','p')}.json")
    wd = json.load(open(wit_p))
    print(f"[PRE] Re={Re_int}, K={K} from {wit_p}...", flush=True)
    s4_data = aa.compute_fcc_epstein_s4_iv(R=80)
    Kq_ub = bump_up(float(s4_data["Kq"].b))
    L_lip_ub = bump_up(float(s4_data["L_lip"].b))
    S4_ub = bump_up(float(s4_data["S4"].b))

    half_s = aa.lattice_half_fcc(K)
    assert [list(k) for k in half_s] == wd["half"]
    B = aa.build_gtw_basis(half_s)
    y_bar = np.ascontiguousarray(wd["y_bar"], dtype=np.float64)
    c_bar = float(wd["c_bar"])
    t_bar = np.ascontiguousarray(wd["t_bar"], dtype=np.float64)
    col_half = aa.build_reachable_collar_half(half_s, K)
    col_B = aa.build_gtw_basis(col_half)
    K_tail_sq = int(min(k[0]**2 + k[1]**2 + k[2]**2 for k in col_half))
    print(f"  Finite: nh={B['nh']}, Nr={B['Nr']} (N={B['Nr']+1}); Collar: nh={col_B['nh']}, Nr={col_B['Nr']}, K_tail^2={K_tail_sq} (t={time.time()-t0:.1f}s)", flush=True)

    U_data = aa.unpack_U_disks(B, y_bar)
    g_out = aa.eval_g_full_disks(B, Fraction(Re_int, 1), y_bar, c_bar, U_data, col_B=col_B)
    g1m, g1r, g2m, g2r = g_out["g1m"], g_out["g1r"], g_out["g2m"], g_out["g2r"]
    g1_ub = float(aa.LIB.aa_disk_norm2_ub(B["Nr"] + 1, g1m.ctypes.data_as(_c_dp), g1r.ctypes.data_as(_c_dp)))
    g2_ub = g_out["g2_norm_ub"]
    print(f"  Residual: ||g1|| <= {g1_ub:.3e}, ||g2|| <= {g2_ub:.3e} (t={time.time()-t0:.1f}s)", flush=True)

    A11m, A11r = aa.assemble_A11_disks(B, c_bar, t_bar, U_data)
    audit = aa.cross_audit_against_mpmath(B, Fraction(Re_int, 1), y_bar, c_bar, A11m, A11r, g1m, g1r, col_B=col_B, g2m=g2m, g2r=g2r)
    print(f"  150-bit mpmath.iv cross-audit PASSED: {audit} (t={time.time()-t0:.1f}s)", flush=True)

    N = B["Nr"] + 1
    R_pt = np.ascontiguousarray(np.linalg.inv(A11m), dtype=np.float64)
    M_R, _, _ = aa.compute_gram_ata_norm_cert(R_pt, np.zeros_like(R_pt), "M_R")
    RM = np.empty((N, N), dtype=np.float64)
    aa.LIB.aa_gemm(N, N, N, R_pt.ctypes.data_as(_c_dp), A11m.ctypes.data_as(_c_dp), RM.ctypes.data_as(_c_dp))
    E_mid = RM.copy()
    diag_err = 0.0
    for i in range(N):
        E_mid[i, i] -= 1.0
        diag_err = max(diag_err, up_add(up_mul(U_RND, abs(E_mid[i, i])), 1e-320))
    gam_N = gamma_up(N + 4)
    R_f = aa.frob_ub(R_pt); A11m_f = aa.frob_ub(A11m); A11r_f = aa.frob_ub(A11r)
    e_Z1_f = up_add(up_add(up_mul(gam_N, up_mul(R_f, A11m_f)), up_mul(M_R, A11r_f)), up_add(diag_err, up_mul(float(N * N), SUB_PAD)))
    E_norm, _, _ = aa.compute_gram_ata_norm_cert(E_mid, np.zeros_like(E_mid), "Z1_mid")
    Z1 = up_add(E_norm, e_Z1_f)
    assert Z1 < 0.1
    Rg1_m = np.empty(N, dtype=np.float64)
    aa.LIB.aa_gemm(N, N, 1, R_pt.ctypes.data_as(_c_dp), np.ascontiguousarray(g1m[:, None]).ctypes.data_as(_c_dp), Rg1_m[:, None].ctypes.data_as(_c_dp))
    Rg1_ub = up_add(
        float(aa.LIB.aa_disk_norm2_ub(N, Rg1_m.ctypes.data_as(_c_dp), np.zeros(N).ctypes.data_as(_c_dp))),
        up_add(up_mul(gam_N, up_mul(R_f, aa.frob_ub(g1m))), up_add(up_mul(M_R, aa.frob_ub(g1r)), up_mul(float(N), SUB_PAD))),
    )
    S_inf_iv = iv.mpf(0)
    for h, k in enumerate(half_s):
        k2 = k[0]**2 + k[1]**2 + k[2]**2
        ur = [iv.mpf(U_data[3][h, c]) + iv.mpf([-U_data[4][h, c], U_data[4][h, c]]) for c in range(3)]
        ui = [iv.mpf(U_data[5][h, c]) + iv.mpf([-U_data[6][h, c], U_data[6][h, c]]) for c in range(3)]
        u2 = sum(ur[c]**2 + ui[c]**2 for c in range(3))
        S_inf_iv += iv.sqrt(iv.mpf(k2)) * iv.sqrt(iv.mpf([max(0.0, bump_down(float(u2.a))), bump_up(float(u2.b))]))
    S_inf_ub = bump_up(float(S_inf_iv.b))
    coerc_lb = bump_down(1.0 - bump_up(S_inf_ub / float(K_tail_sq)))
    assert coerc_lb > 0.0
    M_tail = bump_up(1.0 / coerc_lb)
    print(f"  Inv: M_R<={M_R:.4f}, Z1<={Z1:.3e}, ||Rg1||<={Rg1_ub:.3e}, S_inf<={S_inf_ub:.4f}, M_tail<={M_tail:.4f} (t={time.time()-t0:.1f}s)", flush=True)

    ckpt = f"/tmp/ab_cap_pre_{tag}.npz"
    np.savez(
        ckpt, R_pt=R_pt, Re_int=Re_int, K=K, K_tail_sq=K_tail_sq,
        S4_ub=S4_ub, Kq_ub=Kq_ub, L_lip_ub=L_lip_ub,
        g1_ub=g1_ub, g2_ub=g2_ub, M_R=M_R, Z1=Z1, Rg1_ub=Rg1_ub,
        S_inf_ub=S_inf_ub, M_tail=M_tail,
    )
    print(f"[PRE SAVED] {ckpt} ({time.time()-t0:.1f}s)", flush=True)


def run_collar(Re_int: int, K: float, tag: str, chunk: int, out_name: str):
    t0 = time.time()
    ckpt = f"/tmp/ab_cap_pre_{tag}.npz"
    d = np.load(ckpt)
    R_pt = np.ascontiguousarray(d["R_pt"], dtype=np.float64)
    K_tail_sq = int(d["K_tail_sq"])
    M_R = float(d["M_R"]); Z1 = float(d["Z1"]); Rg1_ub = float(d["Rg1_ub"])
    g1_ub = float(d["g1_ub"]); g2_ub = float(d["g2_ub"])
    S_inf_ub = float(d["S_inf_ub"]); M_tail = float(d["M_tail"])
    Kq_ub = float(d["Kq_ub"]); L_lip_ub = float(d["L_lip_ub"]); S4_ub = float(d["S4_ub"])

    wit_p = os.path.join(OUT_DIR, f"stage_aa_witness_Re{Re_int}_K{str(K).replace('.','p')}.json")
    wd = json.load(open(wit_p))
    half_s = aa.lattice_half_fcc(K)
    B = aa.build_gtw_basis(half_s)
    y_bar = np.ascontiguousarray(wd["y_bar"], dtype=np.float64)
    c_bar = float(wd["c_bar"])
    col_B = aa.build_gtw_basis(aa.build_reachable_collar_half(half_s, K))
    U_data = aa.unpack_U_disks(B, y_bar)

    cg = aa.stream_collar_grams_cert(B, col_B, U_data, R_pt, M_R, chunk_target=chunk)
    d21 = cg["d21"]; eta12 = cg["eta12"]
    print(f"  Collar: d21<={d21:.5f}, ||A12||<={cg['dA12']:.5f}, eta12<={eta12:.5f} (t={time.time()-t0:.1f}s)", flush=True)

    kap_iv = iv.mpf(Z1) + iv.mpf(eta12) * iv.mpf(M_tail) * iv.mpf(d21)
    kappa = bump_up(float(kap_iv.b))
    assert kappa < 1.0, f"Schur failed: kappa={kappa}"
    phi = bump_up(float((iv.mpf(1) / (iv.mpf(1) - iv.mpf(kappa))).b))
    w11 = iv.mpf(phi) * iv.mpf(M_R)
    w12 = iv.mpf(phi) * iv.mpf(eta12) * iv.mpf(M_tail)
    w21 = iv.mpf(M_tail) * iv.mpf(d21) * iv.mpf(phi) * iv.mpf(M_R)
    w22 = iv.mpf(M_tail) * (iv.mpf(1) + iv.mpf(d21) * w12)
    W_tr = w11*w11 + w12*w12 + w21*w21 + w22*w22
    W_det = w11*w22 - w12*w21
    disc_w = W_tr*W_tr - 4*W_det*W_det
    if float(disc_w.a) < 0:
        disc_w = iv.mpf([0, max(0.0, bump_up(float(disc_w.b)))])
    M_tot = bump_up(float(iv.sqrt((W_tr + iv.sqrt(disc_w)) / 2).b))
    y1_iv = iv.mpf(phi) * (iv.mpf(Rg1_ub) + iv.mpf(eta12) * iv.mpf(M_tail) * iv.mpf(g2_ub))
    y2_iv = iv.mpf(M_tail) * (iv.mpf(g2_ub) + iv.mpf(d21) * y1_iv)
    Y0 = bump_up(float(iv.sqrt(y1_iv*y1_iv + y2_iv*y2_iv).b))
    Z2 = bump_up(float((iv.mpf(M_tot) * iv.mpf(L_lip_ub)).b))
    kanto = bump_up(float((iv.mpf(2) * iv.mpf(Y0) * iv.mpf(Z2)).b))
    print(f"  SCHUR-KANTO: kappa={kappa:.5f}, phi={phi:.4f}, M_tot={M_tot:.4f}, y1={float(y1_iv.b):.3e}, y2={float(y2_iv.b):.3e}, Y0={Y0:.3e}, Z2={Z2:.3f}, 2*Y0*Z2={kanto:.5f}", flush=True)
    assert kanto < 1.0, f"Kantorovich FAILED: 2*Y0*Z2={kanto}"
    r_star = bump_up(float(((iv.mpf(1) - iv.sqrt(iv.mpf(1) - iv.mpf(kanto))) / iv.mpf(Z2)).b))
    contr = bump_up(float((iv.mpf(Z2) * iv.mpf(r_star)).b))
    assert contr < 1.0
    qual = aa.certify_qualitative_properties(B, U_data, c_bar, r_star)
    cert = dict(
        Re_exact=str(Re_int), K_cut=K,
        dim_finite_nh=B["nh"], dim_finite_Nr=B["Nr"], dim_augmented_N=B["Nr"] + 1,
        dim_collar_nh=col_B["nh"], dim_collar_Nr=col_B["Nr"], K_tail_sq=K_tail_sq,
        epstein_fcc=dict(S4_FCC_ub=S4_ub, Kq_ub=Kq_ub, L_lip_ub=L_lip_ub),
        residuals=dict(g1_ub=g1_ub, g2_collar_ub=g2_ub, Rg1_ub=Rg1_ub),
        finite_inv=dict(M_R_ub=M_R, Z1_ub=Z1),
        tail_coercivity=dict(S_inf_ub=S_inf_ub, K_tail_sq=K_tail_sq, M_tail_ub=M_tail),
        collar_grams=dict(d21_ub=d21, dA12_ub=cg["dA12"], eta12_ub=eta12),
        kantorovich_cap=dict(
            certified=True, kappa_ub=kappa, phi_ub=phi, M_tot_ub=M_tot,
            y1_ub=bump_up(float(y1_iv.b)), y2_ub=bump_up(float(y2_iv.b)),
            Y0_ub=Y0, Z2_ub=Z2, kantorovich_2Y0Z2_ub=kanto,
            r_star_ub=r_star, contraction_Z2_rstar_ub=contr, margin_factor=round(1.0 / kanto, 2),
        ),
        qualitative_proofs=qual,
        elapsed_collar_sec=round(time.time() - t0, 2),
        honesty_note="لم أثبت المسألة — Forced T^3 periodic travelling-wave CAP only; does NOT solve Clay free R^3 (f == 0).",
    )
    cert["certificate_sha256"] = canonical_sha256(cert)
    op = os.path.join(OUT_DIR, out_name)
    with open(op, "w") as f:
        json.dump(cert, f, indent=2)
    print(f"[CERTIFIED] {op}: r*<={r_star:.6e}, y1<={float(y1_iv.b):.3e}, 2Y0Z2={kanto:.5f} (margin={1.0/kanto:.2f}x), SHA256={cert['certificate_sha256'][:16]}...", flush=True)


def _build_collar_chunks(col_B, chunk_target: int):
    chunks = []; cur_orbs = []; cur_dim = 0
    for oi, (hm, gc) in enumerate(zip(col_B["orb_modes"], col_B["orb_cols"])):
        if cur_dim > 0 and cur_dim + len(gc) > chunk_target:
            chunks.append(cur_orbs); cur_orbs = []; cur_dim = 0
        cur_orbs.append(oi); cur_dim += len(gc)
    if cur_orbs:
        chunks.append(cur_orbs)
    return chunks


def _finish_from_cg(Re_int, K, d, B, col_B, U_data, c_bar, cg, out_name, t0):
    K_tail_sq = int(d["K_tail_sq"])
    M_R = float(d["M_R"]); Z1 = float(d["Z1"]); Rg1_ub = float(d["Rg1_ub"])
    g1_ub = float(d["g1_ub"]); g2_ub = float(d["g2_ub"])
    S_inf_ub = float(d["S_inf_ub"]); M_tail = float(d["M_tail"])
    Kq_ub = float(d["Kq_ub"]); L_lip_ub = float(d["L_lip_ub"]); S4_ub = float(d["S4_ub"])
    d21 = cg["d21"]; eta12 = cg["eta12"]
    print(f"  Collar: d21<={d21:.5f}, ||A12||<={cg['dA12']:.5f}, eta12<={eta12:.5f} (t={time.time()-t0:.1f}s)", flush=True)
    kap_iv = iv.mpf(Z1) + iv.mpf(eta12) * iv.mpf(M_tail) * iv.mpf(d21)
    kappa = bump_up(float(kap_iv.b))
    assert kappa < 1.0, f"Schur failed: kappa={kappa}"
    phi = bump_up(float((iv.mpf(1) / (iv.mpf(1) - iv.mpf(kappa))).b))
    w11 = iv.mpf(phi) * iv.mpf(M_R)
    w12 = iv.mpf(phi) * iv.mpf(eta12) * iv.mpf(M_tail)
    w21 = iv.mpf(M_tail) * iv.mpf(d21) * iv.mpf(phi) * iv.mpf(M_R)
    w22 = iv.mpf(M_tail) * (iv.mpf(1) + iv.mpf(d21) * w12)
    W_tr = w11*w11 + w12*w12 + w21*w21 + w22*w22
    W_det = w11*w22 - w12*w21
    disc_w = W_tr*W_tr - 4*W_det*W_det
    if float(disc_w.a) < 0:
        disc_w = iv.mpf([0, max(0.0, bump_up(float(disc_w.b)))])
    M_tot = bump_up(float(iv.sqrt((W_tr + iv.sqrt(disc_w)) / 2).b))
    y1_iv = iv.mpf(phi) * (iv.mpf(Rg1_ub) + iv.mpf(eta12) * iv.mpf(M_tail) * iv.mpf(g2_ub))
    y2_iv = iv.mpf(M_tail) * (iv.mpf(g2_ub) + iv.mpf(d21) * y1_iv)
    Y0 = bump_up(float(iv.sqrt(y1_iv*y1_iv + y2_iv*y2_iv).b))
    Z2 = bump_up(float((iv.mpf(M_tot) * iv.mpf(L_lip_ub)).b))
    kanto = bump_up(float((iv.mpf(2) * iv.mpf(Y0) * iv.mpf(Z2)).b))
    print(f"  SCHUR-KANTO: kappa={kappa:.5f}, phi={phi:.4f}, M_tot={M_tot:.4f}, y1={float(y1_iv.b):.3e}, y2={float(y2_iv.b):.3e}, Y0={Y0:.3e}, Z2={Z2:.3f}, 2*Y0*Z2={kanto:.5f}", flush=True)
    assert kanto < 1.0, f"Kantorovich FAILED: 2*Y0*Z2={kanto}"
    r_star = bump_up(float(((iv.mpf(1) - iv.sqrt(iv.mpf(1) - iv.mpf(kanto))) / iv.mpf(Z2)).b))
    contr = bump_up(float((iv.mpf(Z2) * iv.mpf(r_star)).b))
    assert contr < 1.0
    qual = aa.certify_qualitative_properties(B, U_data, c_bar, r_star)
    cert = dict(
        Re_exact=str(Re_int), K_cut=K,
        dim_finite_nh=B["nh"], dim_finite_Nr=B["Nr"], dim_augmented_N=B["Nr"] + 1,
        dim_collar_nh=col_B["nh"], dim_collar_Nr=col_B["Nr"], K_tail_sq=K_tail_sq,
        epstein_fcc=dict(S4_FCC_ub=S4_ub, Kq_ub=Kq_ub, L_lip_ub=L_lip_ub),
        residuals=dict(g1_ub=g1_ub, g2_collar_ub=g2_ub, Rg1_ub=Rg1_ub),
        finite_inv=dict(M_R_ub=M_R, Z1_ub=Z1),
        tail_coercivity=dict(S_inf_ub=S_inf_ub, K_tail_sq=K_tail_sq, M_tail_ub=M_tail),
        collar_grams=dict(d21_ub=d21, dA12_ub=cg["dA12"], eta12_ub=eta12),
        kantorovich_cap=dict(
            certified=True, kappa_ub=kappa, phi_ub=phi, M_tot_ub=M_tot,
            y1_ub=bump_up(float(y1_iv.b)), y2_ub=bump_up(float(y2_iv.b)),
            Y0_ub=Y0, Z2_ub=Z2, kantorovich_2Y0Z2_ub=kanto,
            r_star_ub=r_star, contraction_Z2_rstar_ub=contr, margin_factor=round(1.0 / kanto, 2),
        ),
        qualitative_proofs=qual,
        elapsed_collar_sec=round(time.time() - t0, 2),
        honesty_note="لم أثبت المسألة — Forced T^3 periodic travelling-wave CAP only; does NOT solve Clay free R^3 (f == 0).",
    )
    cert["certificate_sha256"] = canonical_sha256(cert)
    op = os.path.join(OUT_DIR, out_name)
    with open(op, "w") as f:
        json.dump(cert, f, indent=2)
    print(f"[CERTIFIED] {op}: r*<={r_star:.6e}, y1<={float(y1_iv.b):.3e}, 2Y0Z2={kanto:.5f} (margin={1.0/kanto:.2f}x), SHA256={cert['certificate_sha256'][:16]}...", flush=True)


def run_collar_part(Re_int: int, K: float, tag: str, chunk: int, cstart: int, cend: int):
    t0 = time.time()
    _c_ip = ctypes.POINTER(ctypes.c_int)
    wit_p = os.path.join(OUT_DIR, f"stage_aa_witness_Re{Re_int}_K{str(K).replace('.','p')}.json")
    wd = json.load(open(wit_p))
    half_s = aa.lattice_half_fcc(K)
    B = aa.build_gtw_basis(half_s)
    y_bar = np.ascontiguousarray(wd["y_bar"], dtype=np.float64)
    col_B = aa.build_gtw_basis(aa.build_reachable_collar_half(half_s, K))
    U_data = aa.unpack_U_disks(B, y_bar)
    chunks = _build_collar_chunks(col_B, chunk)
    nc = len(chunks)
    if cend <= 0 or cend > nc:
        cend = nc
    nh, Nr = B["nh"], B["Nr"]
    N = Nr + 1
    supp_k = U_data[2]; Urm, Urr, Uim, Uir = U_data[3], U_data[4], U_data[5], U_data[6]
    gckpt = f"/tmp/ab_cap_gram_{tag}.npz"
    if cstart == 0 or not os.path.exists(gckpt):
        assert cstart == 0
        G12 = np.zeros((N, N), dtype=np.float64)
        G21 = np.zeros((N, N), dtype=np.float64)
        sum_m12_f2 = sum_d12 = sum_m21_f2 = sum_d21 = 0.0
        k_tot = 0
    else:
        gd = np.load(gckpt)
        assert int(gd["next_ci"]) == cstart and int(gd["nc"]) == nc
        G12 = np.ascontiguousarray(gd["G12"], dtype=np.float64)
        G21 = np.ascontiguousarray(gd["G21"], dtype=np.float64)
        sum_m12_f2 = float(gd["sum_m12_f2"]); sum_d12 = float(gd["sum_d12"])
        sum_m21_f2 = float(gd["sum_m21_f2"]); sum_d21 = float(gd["sum_d21"])
        k_tot = int(gd["k_tot"])

    for ci in range(cstart, cend):
        orb_ids = chunks[ci]
        loc_modes = []; old_to_loc = {}; loc_red_map = {}; dim_c = 0
        for oi in orb_ids:
            for h in col_B["orb_modes"][oi]:
                old_to_loc[h] = len(loc_modes); loc_modes.append(h)
            for rr in col_B["orb_cols"][oi]:
                loc_red_map[rr] = dim_c; dim_c += 1
        loc_nh = len(loc_modes)
        loc_H = np.ascontiguousarray([col_B["half"][h] for h in loc_modes], dtype=np.int32)
        loc_Bmax = int(np.max(np.abs(loc_H))); S = 2 * loc_Bmax + 1
        loc_lut = -np.ones((S, S, S), dtype=np.int32)
        loc_Em = np.zeros((loc_nh, 2, 3)); loc_Er = np.zeros(loc_nh)
        loc_ikm = np.zeros(loc_nh); loc_ikr = np.zeros(loc_nh)
        loc_red = -np.ones(4 * loc_nh, dtype=np.int32)
        loc_wm = np.zeros(4 * loc_nh); loc_wr = np.zeros(4 * loc_nh)
        for lh, h in enumerate(loc_modes):
            kx, ky, kz = int(loc_H[lh, 0]), int(loc_H[lh, 1]), int(loc_H[lh, 2])
            loc_lut[kx + loc_Bmax, ky + loc_Bmax, kz + loc_Bmax] = lh
            loc_lut[-kx + loc_Bmax, -ky + loc_Bmax, -kz + loc_Bmax] = loc_nh + lh
            loc_Em[lh] = col_B["Em"][h]; loc_Er[lh] = col_B["Er"][h]
            loc_ikm[lh] = col_B["ikm"][h]; loc_ikr[lh] = col_B["ikr"][h]
            for a in range(4):
                ro = int(col_B["red"][4 * h + a])
                if ro in loc_red_map:
                    loc_red[4 * lh + a] = loc_red_map[ro]
                    loc_wm[4 * lh + a] = col_B["wm"][4 * h + a]
                    loc_wr[4 * lh + a] = col_B["wr"][4 * h + a]
        loc_grp_off = []; loc_grp_len = []; loc_grp_modes = []
        for oi in orb_ids:
            loc_grp_off.append(len(loc_grp_modes))
            hm_loc = [old_to_loc[h] for h in col_B["orb_modes"][oi]]
            loc_grp_len.append(len(hm_loc)); loc_grp_modes.extend(hm_loc)
        loc_grp_off = np.ascontiguousarray(loc_grp_off, dtype=np.int32)
        loc_grp_len = np.ascontiguousarray(loc_grp_len, dtype=np.int32)
        loc_grp_modes = np.ascontiguousarray(loc_grp_modes, dtype=np.int32)

        M12 = np.zeros((Nr, dim_c)); R12 = np.zeros((Nr, dim_c))
        aa.LIB.aa_jac_block_list(
            nh, supp_k.ctypes.data_as(_c_ip), Urm.ctypes.data_as(_c_dp), Urr.ctypes.data_as(_c_dp),
            Uim.ctypes.data_as(_c_dp), Uir.ctypes.data_as(_c_dp),
            B["ng"], B["grp_off"].ctypes.data_as(_c_ip), B["grp_len"].ctypes.data_as(_c_ip), B["grp_modes"].ctypes.data_as(_c_ip),
            nh, B["H_int"].ctypes.data_as(_c_ip), B["Em"].ctypes.data_as(_c_dp), B["Er"].ctypes.data_as(_c_dp),
            B["ikm"].ctypes.data_as(_c_dp), B["ikr"].ctypes.data_as(_c_dp),
            B["red"].ctypes.data_as(_c_ip), B["wm"].ctypes.data_as(_c_dp), B["wr"].ctypes.data_as(_c_dp),
            loc_nh, loc_Bmax, loc_lut.ctypes.data_as(_c_ip), loc_Em.ctypes.data_as(_c_dp), loc_Er.ctypes.data_as(_c_dp),
            loc_ikm.ctypes.data_as(_c_dp), loc_ikr.ctypes.data_as(_c_dp),
            loc_red.ctypes.data_as(_c_ip), loc_wm.ctypes.data_as(_c_dp), loc_wr.ctypes.data_as(_c_dp),
            Nr, dim_c, M12.ctypes.data_as(_c_dp), R12.ctypes.data_as(_c_dp),
        )
        G12_sub = np.ascontiguousarray(G12[:Nr, :Nr])
        aa.LIB.aa_syrk_aat(Nr, dim_c, M12.ctypes.data_as(_c_dp), G12_sub.ctypes.data_as(_c_dp))
        G12[:Nr, :Nr] = G12_sub
        m12_f = aa.frob_ub(M12); r12_f = aa.frob_ub(R12)
        sum_m12_f2 = up_add(sum_m12_f2, up_mul(m12_f, m12_f))
        sum_d12 = up_add(sum_d12, up_add(up_mul(2.0, up_mul(m12_f, r12_f)), up_mul(r12_f, r12_f)))
        del M12, R12

        M21 = np.zeros((dim_c, Nr)); R21 = np.zeros((dim_c, Nr))
        aa.LIB.aa_jac_block_list(
            nh, supp_k.ctypes.data_as(_c_ip), Urm.ctypes.data_as(_c_dp), Urr.ctypes.data_as(_c_dp),
            Uim.ctypes.data_as(_c_dp), Uir.ctypes.data_as(_c_dp),
            len(orb_ids), loc_grp_off.ctypes.data_as(_c_ip), loc_grp_len.ctypes.data_as(_c_ip), loc_grp_modes.ctypes.data_as(_c_ip),
            loc_nh, loc_H.ctypes.data_as(_c_ip), loc_Em.ctypes.data_as(_c_dp), loc_Er.ctypes.data_as(_c_dp),
            loc_ikm.ctypes.data_as(_c_dp), loc_ikr.ctypes.data_as(_c_dp),
            loc_red.ctypes.data_as(_c_ip), loc_wm.ctypes.data_as(_c_dp), loc_wr.ctypes.data_as(_c_dp),
            nh, B["Bmax"], B["lut"].ctypes.data_as(_c_ip), B["Em"].ctypes.data_as(_c_dp), B["Er"].ctypes.data_as(_c_dp),
            B["ikm"].ctypes.data_as(_c_dp), B["ikr"].ctypes.data_as(_c_dp),
            B["red"].ctypes.data_as(_c_ip), B["wm"].ctypes.data_as(_c_dp), B["wr"].ctypes.data_as(_c_dp),
            dim_c, Nr, M21.ctypes.data_as(_c_dp), R21.ctypes.data_as(_c_dp),
        )
        G21_sub = np.ascontiguousarray(G21[:Nr, :Nr])
        aa.LIB.aa_syrk_ata(dim_c, Nr, M21.ctypes.data_as(_c_dp), G21_sub.ctypes.data_as(_c_dp))
        G21[:Nr, :Nr] = G21_sub
        m21_f = aa.frob_ub(M21); r21_f = aa.frob_ub(R21)
        sum_m21_f2 = up_add(sum_m21_f2, up_mul(m21_f, m21_f))
        sum_d21 = up_add(sum_d21, up_add(up_mul(2.0, up_mul(m21_f, r21_f)), up_mul(r21_f, r21_f)))
        k_tot += dim_c
        del M21, R21
        print(f"    collar chunk {ci + 1}/{nc} (dim_c={dim_c}, cum={k_tot}/{col_B['Nr']}, t={time.time()-t0:.1f}s)", flush=True)

    np.savez(gckpt, G12=G12, G21=G21, sum_m12_f2=sum_m12_f2, sum_d12=sum_d12,
             sum_m21_f2=sum_m21_f2, sum_d21=sum_d21, k_tot=k_tot, nc=nc, next_ci=cend)
    print(f"[GRAM PART SAVED] {gckpt} next_ci={cend}/{nc} (t={time.time()-t0:.1f}s)", flush=True)


def run_collar_final(Re_int: int, K: float, tag: str, out_name: str):
    t0 = time.time()
    d = np.load(f"/tmp/ab_cap_pre_{tag}.npz")
    gd = np.load(f"/tmp/ab_cap_gram_{tag}.npz")
    R_pt = np.ascontiguousarray(d["R_pt"], dtype=np.float64)
    M_R = float(d["M_R"])
    wit_p = os.path.join(OUT_DIR, f"stage_aa_witness_Re{Re_int}_K{str(K).replace('.','p')}.json")
    wd = json.load(open(wit_p))
    half_s = aa.lattice_half_fcc(K)
    B = aa.build_gtw_basis(half_s)
    y_bar = np.ascontiguousarray(wd["y_bar"], dtype=np.float64)
    c_bar = float(wd["c_bar"])
    col_B = aa.build_gtw_basis(aa.build_reachable_collar_half(half_s, K))
    U_data = aa.unpack_U_disks(B, y_bar)
    N = B["Nr"] + 1
    k_tot = int(gd["k_tot"]); nc = int(gd["nc"])
    assert int(gd["next_ci"]) == nc and k_tot == col_B["Nr"]
    rt2 = 1.4142135623730952
    gam = gamma_up(k_tot + nc + 4)
    G12 = np.ascontiguousarray(gd["G12"], dtype=np.float64)
    G21 = np.ascontiguousarray(gd["G21"], dtype=np.float64)
    G12_sym = np.ascontiguousarray(np.triu(G12) + np.triu(G12, 1).T, dtype=np.float64)
    G21_sym = np.ascontiguousarray(np.triu(G21) + np.triu(G21, 1).T, dtype=np.float64)
    dG12 = up_add(up_mul(rt2, up_add(up_mul(gam, float(gd["sum_m12_f2"])), up_mul(float(N) * float(k_tot + nc), SUB_PAD))), float(gd["sum_d12"]))
    dG21 = up_add(up_mul(rt2, up_add(up_mul(gam, float(gd["sum_m21_f2"])), up_mul(float(N) * float(k_tot + nc), SUB_PAD))), float(gd["sum_d21"]))
    d21, mg_d21 = aa.certify_op_norm2_sym_gram(G21_sym, dG21, "d21")
    dA12, mg_A12 = aa.certify_op_norm2_sym_gram(G12_sym, dG12, "||A12||")
    RT_pt = np.ascontiguousarray(R_pt.T, dtype=np.float64)
    T1 = np.empty((N, N)); GR12 = np.empty((N, N))
    aa.LIB.aa_gemm(N, N, N, R_pt.ctypes.data_as(_c_dp), G12_sym.ctypes.data_as(_c_dp), T1.ctypes.data_as(_c_dp))
    aa.LIB.aa_gemm(N, N, N, T1.ctypes.data_as(_c_dp), RT_pt.ctypes.data_as(_c_dp), GR12.ctypes.data_as(_c_dp))
    gam_N = gamma_up(N + 4)
    R_f = aa.frob_ub(R_pt); G12_f = aa.frob_ub(G12_sym); T1_f = aa.frob_ub(T1)
    e1 = up_add(up_mul(gam_N, up_mul(R_f, G12_f)), up_mul(float(N * N), SUB_PAD))
    e2 = up_add(up_mul(gam_N, up_mul(T1_f, R_f)), up_mul(float(N * N), SUB_PAD))
    dR12 = up_add(up_add(up_mul(up_mul(M_R, M_R), dG12), up_mul(M_R, e1)), up_mul(rt2, e2))
    eta12, mg_eta12 = aa.certify_op_norm2_sym_gram(GR12, dR12, "eta12")
    cg = dict(n_chunks=nc, col_Nr=k_tot, col_nh=col_B["nh"], d21=d21, dA12=dA12, eta12=eta12)
    _finish_from_cg(Re_int, K, d, B, col_B, U_data, c_bar, cg, out_name, t0)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--Re", type=int, required=True)
    ap.add_argument("--K", type=float, required=True)
    ap.add_argument("--step", choices=["pre", "collar", "collar_part", "collar_final"], required=True)
    ap.add_argument("--chunk", type=int, default=1600)
    ap.add_argument("--cstart", type=int, default=0)
    ap.add_argument("--cend", type=int, default=0)
    ap.add_argument("--out", default="")
    args = ap.parse_args()
    tag = f"Re{args.Re}_K{str(args.K).replace('.','p')}"
    outn = args.out or f"stage_ab_tw_cap_{tag}.json"
    if args.step == "pre":
        run_pre(args.Re, args.K, tag)
    elif args.step == "collar":
        run_collar(args.Re, args.K, tag, args.chunk, outn)
    elif args.step == "collar_part":
        run_collar_part(args.Re, args.K, tag, args.chunk, args.cstart, args.cend)
    else:
        run_collar_final(args.Re, args.K, tag, outn)
