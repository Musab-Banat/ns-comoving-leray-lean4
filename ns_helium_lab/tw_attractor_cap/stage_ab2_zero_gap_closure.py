"""
Stage AB2 (Helium): ZERO-SYMMETRY-GAP Full-H^1_sigma(T^3)/T^2 Nonlinear Orbital
Attractor CAP at Re=9 (K_cut=15.5, r* <= 5.647e-5, K_stab=9.5, all 5 D_4 sectors = 7388 DOFs + tail |k|^2 >= 91).

Key rigorous improvements:
  1. Zero-leakage Goldstone slice l_j = g_bar_{j,1} / ||g_bar_{j,1}||_{H^1} with
     P = Q P_s Q^T (+) c_tail I_tail => <g_bar_{j,1}, P v_1> == 0 identically!
  2. Exact matrix Young inequality certified via ZERO-BLAS Higham Thm 10.3 Cholesky:
       M_eff,s - 2*y1*||[P_s,D_1]/2||_2*I - alpha_s*P_full*D*P_full - beta_s*D >> 0
       and  2*c_tail*gamma_rem - alpha_s*c_tail^2 - beta_s > 0
     with unified eps_eff(rho) covering w=U*-U_bar, cubic v.grad v, and modulation leakage.

honesty_note: لم أثبت المسألة — Forced T^3 (nu=1) nonlinear orbital stability CAP only;
does NOT solve the Clay Millennium Problem on free R^3 (f == 0).
"""
import argparse, ctypes, hashlib, json, math, os, sys, time
import numpy as np
import scipy.linalg as sla
from mpmath import iv

LAB_DIR = "/home/antigravity/ns_relay_lab"
OUT_DIR = os.path.join(LAB_DIR, "out")
sys.path.insert(0, LAB_DIR)
import stage_ab_full_t3_tw_attractor_and_ruelle_takens_cap as ab

_c_dp = ctypes.POINTER(ctypes.c_double)
bump_down = ab.bump_down
bump_up = ab.bump_up
up_add = ab.up_add
up_mul = ab.up_mul
U_RND = ab.U_RND


def canonical_sha256(obj: dict) -> str:
    d = {k: v for k, v in obj.items() if k != "certificate_sha256"}
    return hashlib.sha256(json.dumps(d, sort_keys=True).encode()).hexdigest()


def build_g_bar_1_and_tail_norms(u, s1, K_stab: float, sgn_y: int):
    """Build exact disk g_bar_1 = D_j U_bar|_{|k|<=K_stab} in s1 coords and rigorous tail ||g_bar_2||_{L^2}."""
    df = s1["Nr"]
    g_m = np.zeros(df, dtype=np.float64)
    g_r = np.zeros(df, dtype=np.float64)
    s2_iv = iv.sqrt(iv.mpf(2))
    supp = {(int(u["supp_k"][i, 0]), int(u["supp_k"][i, 1]), int(u["supp_k"][i, 2])): i for i in range(u["nsup"])}
    for h, k in enumerate(s1["half"]):
        lf = supp.get(k)
        if lf is None:
            continue
        fac = iv.mpf(k[0] + sgn_y * k[1]) * s2_iv * iv.sqrt(iv.mpf(int(s1["k2_int"][h])))
        for sl in range(2):
            rr, ri = s1["red"][4 * h + sl], s1["red"][4 * h + 2 + sl]
            if rr < 0 and ri < 0:
                continue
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
                g_m[rr], g_r[rr] = ab.iv_to_disk(cur + wiv * vr)
            if ri >= 0:
                wiv = iv.mpf([bump_down(s1["wm"][4 * h + 2 + sl] - s1["wr"][4 * h + 2 + sl]), bump_up(s1["wm"][4 * h + 2 + sl] + s1["wr"][4 * h + 2 + sl])])
                cur = iv.mpf([bump_down(g_m[ri] - g_r[ri]), bump_up(g_m[ri] + g_r[ri])])
                g_m[ri], g_r[ri] = ab.iv_to_disk(cur + wiv * vi)
    # Rigorous tail ||g_bar_2||_{L^2} (sum over |k|^2 > K_stab^2 on full sphere = 2 * half_supp!)
    K2_cut = K_stab * K_stab + 1e-12
    g2_l2_sq = iv.mpf(0)
    for h in range(u["nsup"]):
        kx, ky, kz = int(u["supp_k"][h, 0]), int(u["supp_k"][h, 1]), int(u["supp_k"][h, 2])
        k2 = kx * kx + ky * ky + kz * kz
        if k2 <= K2_cut:
            continue
        d = kx + sgn_y * ky
        if d == 0:
            continue
        u2 = iv.mpf(0)
        for cc in range(3):
            ur = iv.mpf([bump_down(u["Urm"][h, cc] - u["Urr"][h, cc]), bump_up(u["Urm"][h, cc] + u["Urr"][h, cc])])
            ui = iv.mpf([bump_down(u["Uim"][h, cc] - u["Uir"][h, cc]), bump_up(u["Uim"][h, cc] + u["Uir"][h, cc])])
            u2 += ur * ur + ui * ui
        g2_l2_sq += iv.mpf(2 * d * d) * u2
    g2_l2_ub = bump_up(float(iv.sqrt(g2_l2_sq).b))
    return g_m, g_r, g2_l2_ub


def run_sector(tag: str, label: str, par: int, q_sgn: int, s_sgn, is_gold: bool, gold_sgn_y: int,
               K_stab: float = 9.5, beta1: float = 1.0, beta2: float = 0.10, c_tail: float = 0.40,
               gamma_schur_frac: float = 0.80):
    t0 = time.time()
    wit_p = os.path.join(OUT_DIR, "stage_aa_witness_Re9_K15p5.json")
    cap_p = os.path.join(OUT_DIR, "stage_ab_tw_cap_Re9_K15p5.json")
    cap9 = json.load(open(cap_p))
    u = ab.unpack_tw_velocity_disks(wit_p)
    K_tail_sq = int(math.floor(K_stab * K_stab)) + 1
    ez_z3 = ab.certify_z3_epstein_zeta(R=45, K_tail_sq=K_tail_sq)
    h1_strain = ab.certify_h1_tail_strain(u, K_low=3.5, N_grid=64)
    S_H1_tot = h1_strain["S_H1_tot_ub"]
    r_star = float(cap9["kantorovich_cap"]["r_star_ub"])
    y1_ub = float(cap9["kantorovich_cap"]["y1_ub"])

    s1 = ab.build_d4_basis(0.0, K_stab, par, q_sgn, s_sgn)
    s2 = ab.build_d4_basis(K_stab, K_stab + u["K_cut"], par, q_sgn, s_sgn)
    df, dc = s1["Nr"], s2["Nr"]
    L11m, L11r = ab.c_d4_jac(u, s1, s1, 1, u["c_bar"], 0.0)
    audit_n = ab.mpiv_audit_d4_jac(u, s1, L11m, L11r, n_check=16) if label in ("L0(+,+)", "L1(Q=+1)") else 0
    L12m, L12r = ab.c_d4_jac(u, s1, s2, 0, u["c_bar"], 0.0)
    L21m, L21r = ab.c_d4_jac(u, s2, s1, 0, u["c_bar"], 0.0)

    D_vec = s1["k2_red"].astype(np.float64)
    k2_c = s2["k2_red"].astype(np.float64)
    gamma_raw = bump_down(1.0 - bump_up(S_H1_tot / float(K_tail_sq)))
    assert gamma_raw > 0.0
    gamma_schur = bump_down(gamma_raw * gamma_schur_frac)
    gamma_rem = bump_down(gamma_raw - gamma_schur)

    Dm1, Dr1 = ab.c_drift_mat(s1, sgn_y=1)
    mod_info = None
    if is_gold:
        g_m, g_r, g2_l2_ub = build_g_bar_1_and_tail_norms(u, s1, K_stab, gold_sgn_y)
        l_vec, u_hh, u_err, Q, q_rad = ab.build_householder_Q(g_m)
        du = df - 1
        T1m, T1r = ab.apply_q_right_disk(u_hh, u_err, L11m, L11r)
        Lqm, Lqr = ab.apply_qt_left_disk(u_hh, u_err, T1m, T1r)
        L12qm, L12qr = ab.apply_qt_left_disk(u_hh, u_err, L12m, L12r)
        L21qm, L21qr = ab.apply_q_right_disk(u_hh, u_err, L21m, L21r)
        Tm1, Tr1 = ab.apply_q_right_disk(u_hh, u_err, Dm1, Dr1)
        Dqm, Dqr = ab.apply_qt_left_disk(u_hh, u_err, Tm1, Tr1)
        W_full = np.diag(beta1 + beta2 * D_vec)
        Wq = 0.5 * (Q.T @ W_full @ Q + (Q.T @ W_full @ Q).T)
        D_mat = np.diag(D_vec)
        Dq_spd = 0.5 * (Q.T @ D_mat @ Q + (Q.T @ D_mat @ Q).T)

        # Rigorous <g_bar_1, l_vec>_{H^1}
        gl_lo = 0.0
        for i in range(df):
            g_lo = bump_down(g_m[i] - g_r[i]) if l_vec[i] >= 0 else bump_up(g_m[i] + g_r[i])
            gl_lo = bump_down(gl_lo + bump_down(l_vec[i] * g_lo))
        assert gl_lo > 0.5
        # ||D^{-1/2} L11^T l||_2, ||D^{-1/2} L12^T l||_2, ||l||_{H^2}, ||D_1 l||_{H^1}, ||D_2 l||_{H^1}
        lL11m, lL11r = ab.c_gemm_iv(l_vec[None, :], np.zeros((1, df)), L11m, L11r)
        lL12m, lL12r = ab.c_gemm_iv(l_vec[None, :], np.zeros((1, df)), L12m, L12r)
        ik_f = np.array([bump_up(1.0 / bump_down(math.sqrt(float(d)))) for d in D_vec])
        ik_c = np.array([bump_up(1.0 / bump_down(math.sqrt(float(d)))) for d in k2_c])
        l_L11_hm1 = bump_up(float(np.linalg.norm((np.abs(lL11m[0]) + lL11r[0]) * ik_f)))
        l_L12_hm1 = bump_up(float(np.linalg.norm((np.abs(lL12m[0]) + lL12r[0]) * ik_c)))
        l_h2_ub = bump_up(math.sqrt(sum(up_mul(float(D_vec[i]), up_mul(l_vec[i], l_vec[i])) for i in range(df))))
        Dm2, Dr2 = ab.c_drift_mat(s1, sgn_y=-1)
        d1l_m, d1l_r = ab.c_gemm_iv(Dm1, Dr1, l_vec[:, None], np.zeros((df, 1)))
        d2l_m, d2l_r = ab.c_gemm_iv(Dm2, Dr2, l_vec[:, None], np.zeros((df, 1)))
        D1l_ub = bump_up(float(np.linalg.norm(np.abs(d1l_m) + d1l_r)))
        D2l_ub = bump_up(float(np.linalg.norm(np.abs(d2l_m) + d2l_r)))
        # Exact ||Q^T g_bar_1||_2 upper bound (tiny ~1e-13!)
        Qgm, Qgr = ab.apply_qt_left_disk(u_hh, u_err, g_m[:, None], g_r[:, None])
        Qtg_ub = bump_up(float(np.linalg.norm(np.abs(Qgm) + Qgr)))
        mod_info = dict(
            g_dot_l_lb=gl_lo, g2_l2_ub=g2_l2_ub, Qtg_ub=Qtg_ub,
            l_L11_hm1_ub=l_L11_hm1, l_L12_hm1_ub=l_L12_hm1,
            l_H2_ub=l_h2_ub, D1_l_H1_ub=D1l_ub, D2_l_H1_ub=D2l_ub,
            l_norm_err=q_rad,
        )
    else:
        du = df
        Q = None
        Lqm, Lqr = L11m, L11r
        L12qm, L12qr = L12m, L12r
        L21qm, L21qr = L21m, L21r
        Dqm, Dqr = Dm1, Dr1
        Wq = np.diag(beta1 + beta2 * D_vec)
        Dq_spd = np.diag(D_vec)

    print(f"  [{label:8s}] assembly done at {time.time()-t0:.1f}s (du={du}, dc={dc})", flush=True)
    P_raw = sla.solve_continuous_lyapunov(Lqm.T, -2.0 * Wq)
    P_s = np.ascontiguousarray(0.5 * (P_raw + P_raw.T), dtype=np.float64)

    M_mid = np.zeros((du, du), dtype=np.float64)
    rad_M = ctypes.c_double(0.0)
    ab.LIB.ab_sym_neg_lyap_iv(
        du, np.ascontiguousarray(Lqm).ctypes.data_as(_c_dp),
        np.ascontiguousarray(Lqr).ctypes.data_as(_c_dp),
        P_s.ctypes.data_as(_c_dp),
        M_mid.ctypes.data_as(_c_dp), ctypes.byref(rad_M),
    )
    den_lo = bump_down(2.0 * bump_down(c_tail * gamma_schur))
    w_hi = np.array([bump_up(1.0 / bump_down(den_lo * float(k2))) for k2 in k2_c], dtype=np.float64)
    DS_mid = np.zeros((du, du), dtype=np.float64)
    rad_DS = ctypes.c_double(0.0)
    ab.LIB.ab_schur_direct_iv(
        du, dc, P_s.ctypes.data_as(_c_dp),
        np.ascontiguousarray(L12qm).ctypes.data_as(_c_dp), np.ascontiguousarray(L12qr).ctypes.data_as(_c_dp),
        np.ascontiguousarray(L21qm).ctypes.data_as(_c_dp), np.ascontiguousarray(L21qr).ctypes.data_as(_c_dp),
        c_tail, w_hi.ctypes.data_as(_c_dp),
        DS_mid.ctypes.data_as(_c_dp), ctypes.byref(rad_DS),
    )
    Meff_mid = np.ascontiguousarray(M_mid - DS_mid, dtype=np.float64)
    rad_eff = up_add(up_add(float(rad_M.value), float(rad_DS.value)), bump_up(1e-13 * float(np.max(np.abs(Meff_mid))) * du))

    # Certify mu_fin (vs 2*Wq), p_min, p_max, comm_D_ub
    mu_est = float(np.min(sla.eigvalsh(Meff_mid, 2.0 * Wq)))
    mu_fin = bump_down(mu_est * 0.96)
    ok_mu = False
    for _ in range(8):
        ok_mu = ab.c_chol_spd(np.ascontiguousarray(Meff_mid - (2.0 * mu_fin) * Wq), rad_eff, 0.0)[0]
        if ok_mu:
            break
        mu_fin = bump_down(mu_fin * 0.90)
    assert ok_mu and mu_fin > 0.05

    eP = np.linalg.eigvalsh(P_s)
    p_min = bump_down(float(eP[0]) * 0.99)
    while not ab.c_chol_spd(P_s, 0.0, shift=p_min)[0]:
        p_min = bump_down(p_min * 0.92)
    p_max = bump_up(float(eP[-1]) * 1.01)
    while not ab.c_chol_spd(-P_s, 0.0, shift=-p_max)[0]:
        p_max = bump_up(p_max * 1.02)

    PDm, PDr = ab.c_gemm_iv(P_s, np.zeros_like(P_s), Dqm, Dqr)
    DPm, DPr = ab.c_gemm_iv(Dqm, Dqr, P_s, np.zeros_like(P_s))
    Cdm = 0.5 * (PDm - DPm)
    Cdr = bump_up(1.0 + 8.0 * U_RND) * (0.5 * (PDr + DPr) + bump_up(2.0 * U_RND) * np.abs(Cdm) + 1e-305)
    comm_D_ub = ab.c_cert_norm2_ub(Cdm, Cdr, float(np.linalg.norm(Cdm, 2)))

    # Exact Matrix-Young matrices: PDP_mid = P_s Dq_spd P_s (with strict spectral error bound!)
    PDP_raw = P_s @ Dq_spd @ P_s
    PDP_mid = np.ascontiguousarray(0.5 * (PDP_raw + PDP_raw.T), dtype=np.float64)
    gam_du = ab.gamma_up(du + 4)
    pf = float(ab.LIB.ab_frob_ub(du * du, P_s.ctypes.data_as(_c_dp)))
    df_n = float(ab.LIB.ab_frob_ub(du * du, Dq_spd.ctypes.data_as(_c_dp)))
    dq_rad = bump_up(4.0 * q_rad * float(np.max(D_vec))) if is_gold else 0.0
    rad_PDP = up_add(up_mul(2.0 * gam_du, up_mul(pf * pf, df_n)), up_mul(pf * pf, bump_up(du * dq_rad)))
    rad_Dq = bump_up(du * dq_rad) if is_gold else 0.0

    # Compute exact generalized eigenvalues vs Meff_mid (to find optimal alpha_s and certified eps_max_s!)
    l1_est = float(np.max(sla.eigvalsh(PDP_mid, Meff_mid)))
    l2_est = float(np.max(sla.eigvalsh(Dq_spd, Meff_mid)))
    # Optimal alpha balances alpha*l1 = beta*l2; we certify via Higham Cholesky for a grid of (alpha, eps)!
    # Pre-save PDP_mid, Meff_mid, Dq_spd for exact joint nonlinear certification in closure step!
    npz_p = os.path.join(OUT_DIR, f"stage_ab2_mats_{tag}_Ks9p5_K15p5.npz")
    np.savez(npz_p, Meff_mid=Meff_mid, PDP_mid=PDP_mid, Dq_spd=Dq_spd, P_s=P_s,
             rad_eff=rad_eff, rad_PDP=rad_PDP, rad_Dq=rad_Dq, p_min=p_min, p_max=p_max,
             comm_D_ub=comm_D_ub, mu_fin=mu_fin)

    # Quick diagnostic: certified max eps_eff_s via Higham Cholesky of (Meff_mid - 2*y1*comm_D*I - alpha*PDP - beta*D) >> 0
    eps_diag = bump_down(0.95 / (2.0 * math.sqrt(l1_est * l2_est)))
    alpha_d = math.sqrt(l2_est / l1_est) * eps_diag
    beta_d = (eps_diag * eps_diag) / alpha_d
    rad_y = up_add(rad_eff, up_add(up_mul(alpha_d, rad_PDP), up_mul(beta_d, rad_Dq)))
    shift_dc = up_mul(2.0 * y1_ub, comm_D_ub)
    M_test = np.ascontiguousarray(Meff_mid - alpha_d * PDP_mid - beta_d * Dq_spd, dtype=np.float64)
    ok_y = ab.c_chol_spd(M_test, rad_y, shift=shift_dc)[0]
    tail_m = bump_down(bump_down(2.0 * c_tail * gamma_rem) - up_add(up_mul(alpha_d, c_tail * c_tail), beta_d))

    res = dict(
        label=label, tag=tag, parity=par, q_sgn=q_sgn, s_sgn=s_sgn,
        multiplicity=(2 if par == 1 else 1),
        df=df, du=du, dc=dc, real_dofs_covered=df * (2 if par == 1 else 1),
        c_tail=c_tail, gamma_raw_lb=gamma_raw, gamma_schur=gamma_schur, gamma_rem=gamma_rem,
        mu_fin_lb=mu_fin, mu_est=mu_est,
        p_min_lb=p_min, p_max_ub=p_max, comm_D_ub=comm_D_ub,
        rad_M_ub=float(rad_M.value), rad_DS_ub=float(rad_DS.value),
        rad_eff_ub=rad_eff, rad_PDP_ub=rad_PDP, rad_Dq_ub=rad_Dq,
        l1_PDP_est=l1_est, l2_D_est=l2_est,
        eps_max_diag=eps_diag, alpha_diag=alpha_d, beta_diag=beta_d,
        chol_diag_ok=bool(ok_y), tail_margin_diag=tail_m,
        audit_checked=audit_n, mod_info=mod_info,
        mats_npz=os.path.basename(npz_p), elapsed_sec=round(time.time() - t0, 2),
    )
    op = os.path.join(OUT_DIR, f"stage_ab2_v2_{tag}_Ks9p5_K15p5.json")
    with open(op, "w") as f:
        json.dump(res, f, indent=2)
    print(f"  [{label:8s}] mu>={mu_fin:.4f} P in [{p_min:.4f},{p_max:.2f}] comm_D<={comm_D_ub:.2f} "
          f"eps_max~{eps_diag:.4e} (chol={ok_y}, tail_m={tail_m:.4f}) audit={audit_n} t={time.time()-t0:.1f}s", flush=True)
    return res


def run_close():
    t0 = time.time()
    K_stab = 9.5; K_tail_sq = 91; c_tail = 0.40
    cap9 = json.load(open(os.path.join(OUT_DIR, "stage_ab_tw_cap_Re9_K15p5.json")))
    u = ab.unpack_tw_velocity_disks(os.path.join(OUT_DIR, "stage_aa_witness_Re9_K15p5.json"))
    ez_z3 = ab.certify_z3_epstein_zeta(R=45, K_tail_sq=K_tail_sq)
    ez_fcc = ab.certify_fcc_epstein_zeta(R=80)
    h1_strain = ab.certify_h1_tail_strain(u, K_low=3.5, N_grid=64)
    r_star = float(cap9["kantorovich_cap"]["r_star_ub"])
    y1_ub = float(cap9["kantorovich_cap"]["y1_ub"])
    C_pert_H1 = up_add(up_mul(ez_fcc["S4_FCC_pow14_ub"], ez_z3["S4_Z3_pow14_ub"]), ez_z3["Kq_Z3_ub"])
    Kq_Z3 = ez_z3["Kq_Z3_ub"]

    tags = ["L0pp", "L0mp", "L0pm", "L0mm", "L1p"]
    secs = [json.load(open(os.path.join(OUT_DIR, f"stage_ab2_v2_{t}_Ks9p5_K15p5.json"))) for t in tags]
    tot = sum(s["real_dofs_covered"] for s in secs)
    nh0 = len(ab.make_half_band(0.0, K_stab, 0)); nh1 = len(ab.make_half_band(0.0, K_stab, 1))
    assert tot == 4 * (nh0 + nh1)
    p_min_glob = min(c_tail, min(s["p_min_lb"] for s in secs))
    p_max_glob = max(c_tail, max(s["p_max_ub"] for s in secs))
    gamma_rem = secs[0]["gamma_rem"]
    tail_base = bump_down(2.0 * c_tail * gamma_rem)

    m1, m2 = secs[0]["mod_info"], secs[1]["mod_info"]
    # Load sector matrices once
    mats = [np.load(os.path.join(OUT_DIR, s["mats_npz"])) for s in secs]

    def check_rho_all(rho: float, certify_chol: bool = True):
        # 2x2 modulation matrix A(v)
        d1 = bump_down(m1["g_dot_l_lb"] - up_mul(r_star + rho, m1["D1_l_H1_ub"]))
        d2 = bump_down(m2["g_dot_l_lb"] - up_mul(r_star + rho, m2["D2_l_H1_ub"]))
        o1 = up_mul(r_star + rho, m1["D2_l_H1_ub"])
        o2 = up_mul(r_star + rho, m2["D1_l_H1_ub"])
        if d1 <= o1 or d2 <= o2:
            return False, None
        det_lb = bump_down(bump_down(d1 * d2) - up_mul(o1, o2))
        if det_lb <= 0.1:
            return False, None
        ainv_1 = bump_up(up_add(d2, o2) / det_lb)
        ainv_2 = bump_up(up_add(d1, o1) / det_lb)
        l_lin_1 = up_add(up_add(m1["l_L11_hm1_ub"], m1["l_L12_hm1_ub"]), up_mul(up_mul(C_pert_H1, r_star), m1["l_H2_ub"]))
        l_lin_2 = up_add(up_add(m2["l_L11_hm1_ub"], m2["l_L12_hm1_ub"]), up_mul(up_mul(C_pert_H1, r_star), m2["l_H2_ub"]))
        C_phi_1 = up_mul(ainv_1, up_add(l_lin_1, up_mul(up_mul(Kq_Z3, m1["l_H2_ub"]), rho)))
        C_phi_2 = up_mul(ainv_2, up_add(l_lin_2, up_mul(up_mul(Kq_Z3, m2["l_H2_ub"]), rho)))
        C_phi_sum = up_add(C_phi_1, C_phi_2)

        # Unified perturbation coefficient for 2|<D^{1/2} P v, D^{-1/2}(deltaL v + v.grad v + mod)>|
        # Includes Qtg_ub (||Q^T g_bar_1||_2 ~ 1e-13) on finite part!
        mod_lin_fin = up_mul(up_mul(2.0, C_phi_sum), up_mul(math.sqrt(2.0), up_add(r_star, rho)))
        mod_qtg = up_mul(2.0, up_add(up_mul(C_phi_1, m1["Qtg_ub"]), up_mul(C_phi_2, m2["Qtg_ub"])))
        eps_eff = up_add(up_add(up_mul(C_pert_H1, r_star), up_mul(Kq_Z3, rho)), up_add(mod_lin_fin, mod_qtg))
        # Tail modulation leakage coefficient on ||v||_{H^2}^2 + ||v_2||_{H^2}^2:
        #   2 * sum_j C_phi_j * c_tail * g2_l2_j * ||v||_{H^2} * ||v_2||_{H^2} <= tail_mod_D * (||v||_{H^2}^2 + ||v_2||_{H^2}^2)
        tail_mod_D = up_mul(c_tail, up_add(up_mul(C_phi_1, m1["g2_l2_ub"]), up_mul(C_phi_2, m2["g2_l2_ub"])))

        # Exact cross-sector Cauchy-Schwarz with single global alpha_glob (tightest at L1(Q=+1)):
        #   2 <D^{1/2} P v, D^{-1/2} f> <= alpha_glob ||D^{1/2} P v||^2 + (eps_eff^2 / alpha_glob) ||v||_{H^2}^2
        #   2 sum_j |phi_dot_j| c_tail ||g2_j||_{L^2} ||v_2||_{H^2}
        #     <= tail_mod_D * (||v||_{H^2}^2 + ||v_2||_{H^2}^2)
        #      = tail_mod_D * ||v_1||_{H^2}^2 + 2 * tail_mod_D * ||v_2||_{H^2}^2
        l1_g, l2_g = secs[-1]["l1_PDP_est"], secs[-1]["l2_D_est"]
        alpha_glob = math.sqrt(l2_g / l1_g) * eps_eff
        beta_glob = bump_up((eps_eff * eps_eff) / alpha_glob)
        beta_fin = up_add(beta_glob, tail_mod_D)
        beta_tail = up_add(beta_glob, up_mul(2.0, tail_mod_D))
        tail_m = bump_down(tail_base - up_add(up_mul(alpha_glob, c_tail * c_tail), beta_tail))
        if tail_m <= 0.0:
            return False, None

        sec_ok = []
        min_fin_rate = 1e9
        for s, md in zip(secs, mats):
            l1, l2 = s["l1_PDP_est"], s["l2_D_est"]
            if certify_chol:
                Meff = md["Meff_mid"]; PDP = md["PDP_mid"]; Dq = md["Dq_spd"]
                shift_dc = up_mul(2.0 * y1_ub, float(s["comm_D_ub"]))
                rad_tot = up_add(float(s["rad_eff_ub"]), up_add(up_mul(alpha_glob, float(s["rad_PDP_ub"])), up_mul(beta_fin, float(s["rad_Dq_ub"]))))
                M_rem = np.ascontiguousarray(Meff - alpha_glob * PDP - beta_fin * Dq, dtype=np.float64)
                P_s = md["P_s"]
                lam_est = float(np.min(sla.eigvalsh(M_rem - shift_dc * np.eye(M_rem.shape[0]), 2.0 * P_s)))
                if lam_est <= 0.0:
                    return False, None
                mu_s = bump_down(lam_est * 0.90)
                ok_c = False
                for _ in range(8):
                    if mu_s <= 0.0:
                        break
                    C_m = np.ascontiguousarray(M_rem - (2.0 * mu_s) * P_s, dtype=np.float64)
                    if ab.c_chol_spd(C_m, rad_tot, shift=shift_dc)[0]:
                        ok_c = True
                        break
                    mu_s = bump_down(mu_s * 0.80)
                if not ok_c:
                    return False, None
                min_fin_rate = min(min_fin_rate, mu_s)
            else:
                if alpha_glob * l1 + beta_fin * l2 >= 0.97:
                    return False, None
                min_fin_rate = min(min_fin_rate, bump_down((1.0 - (alpha_glob * l1 + beta_fin * l2)) * float(s["mu_fin_lb"]) / float(s["p_max_ub"])))
            sec_ok.append(dict(label=s["label"], alpha_glob=alpha_glob, beta_fin=beta_fin, beta_tail=beta_tail,
                               tail_margin=tail_m, mu_rate_lb=(mu_s if certify_chol else None)))
        min_tail_m = tail_m
        # Tail exponential decay rate: 2*<v2, c_tail v2> = 2*c_tail*||v2||_{H^1}^2; dissipation >= tail_m * ||v2||_{H^2}^2 >= tail_m * K_tail_sq * ||v2||_{H^1}^2
        mu_tail_lb = bump_down(bump_down(min_tail_m * float(K_tail_sq)) / bump_up(2.0 * c_tail))
        mu_glob = min(min_fin_rate, mu_tail_lb)
        return True, dict(
            rho_max=rho, eps_eff=eps_eff, tail_mod_D=tail_mod_D,
            C_phi_1=C_phi_1, C_phi_2=C_phi_2,
            min_tail_margin=min_tail_m, mu_fin_rate_lb=min_fin_rate, mu_tail_lb=mu_tail_lb,
            mu_glob_lb=mu_glob, sectors=sec_ok,
        )

    ok0, d0 = check_rho_all(0.0, certify_chol=True)
    assert ok0, "Linear closure failed!"
    print(f"[LINEAR CLOSURE CERTIFIED] eps_eff(0)={d0['eps_eff']:.4e}, tail_mod_D={d0['tail_mod_D']:.4e}, mu_lin>={d0['mu_glob_lb']:.5f}", flush=True)

    # Bisection for rho_max using fast check, then Higham Cholesky verify at 0.97 * rho_max!
    lo, hi = 0.0, 5e-4
    for _ in range(32):
        mid = 0.5 * (lo + hi)
        if check_rho_all(mid, certify_chol=False)[0]:
            lo = mid
        else:
            hi = mid
    rho_max = bump_down(lo * 0.95)
    ok_nl, dnl = check_rho_all(rho_max, certify_chol=True)
    while not ok_nl and rho_max > 1e-8:
        rho_max = bump_down(rho_max * 0.85)
        ok_nl, dnl = check_rho_all(rho_max, certify_chol=True)
    assert ok_nl
    rho_init = bump_down(rho_max * bump_down(math.sqrt(bump_down(p_min_glob / p_max_glob))))

    cert = dict(
        stage="AB2-v2",
        certified=True,
        Re_exact="9",
        K_cut_witness=15.5,
        K_stab=K_stab,
        K_tail_sq=K_tail_sq,
        beta1=1.0, beta2=0.10, c_tail=c_tail, gamma_schur_frac=0.80,
        total_real_dofs_covered=tot,
        expected_complete_dofs=4 * (nh0 + nh1),
        completeness_verified=True,
        witness_r_star_ub=r_star,
        witness_y1_ub=y1_ub,
        witness_margin_factor=cap9["kantorovich_cap"]["margin_factor"],
        h1_tail_strain=h1_strain,
        epstein_Z3=ez_z3,
        epstein_FCC=ez_fcc,
        C_pert_H1_ub=C_pert_H1,
        p_min_global_lb=p_min_glob,
        p_max_global_ub=p_max_glob,
        mu_lin_glob_lb=d0["mu_glob_lb"],
        rho_max_H1_lb=rho_max,
        rho_init_H1_lb=rho_init,
        mu_nl_glob_lb=dnl["mu_glob_lb"],
        linear_budget=d0,
        nonlinear_budget=dnl,
        sectors_summary=[{k: v for k, v in s.items() if k != "mats_npz"} for s in secs],
        elapsed_sec=round(time.time() - t0, 2),
        honesty_note="لم أثبت المسألة — Zero-symmetry-gap full-H^1_sigma(T^3)/T^2 nonlinear orbital stability CAP of an unsteady 3D periodic travelling wave on FORCED T^3 (nu=1, Re=9). Does NOT prove global regularity for arbitrary large data on T^3 and does NOT solve the Clay Millennium Problem on free R^3 (f == 0).",
    )
    cert["certificate_sha256"] = canonical_sha256(cert)
    op = os.path.join(OUT_DIR, "stage_ab2_full_t3_orbital_attractor_Re9_K15p5.json")
    with open(op, "w") as f:
        json.dump(cert, f, indent=2)
    print(f"\n*** [AB2 ZERO-GAP CERTIFIED] ALL {tot} DOFs + tail |k|^2>={K_tail_sq}! ***", flush=True)
    print(f"    mu_lin >= {d0['mu_glob_lb']:.5f} | rho_max >= {rho_max:.6e} | rho_init >= {rho_init:.6e} | mu_nl >= {dnl['mu_glob_lb']:.5f}", flush=True)
    print(f"    SHA-256: {cert['certificate_sha256']}", flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", choices=["L0", "L1", "close"], required=True)
    args = ap.parse_args()
    if args.part == "L0":
        for tag, nm, par, q, s, ig, gs in [
            ("L0pp", "L0(+,+)", 0, +1, +1, True, +1),
            ("L0mp", "L0(-,+)", 0, -1, +1, True, -1),
            ("L0pm", "L0(+,-)", 0, +1, -1, False, 0),
            ("L0mm", "L0(-,-)", 0, -1, -1, False, 0),
        ]:
            run_sector(tag, nm, par, q, s, ig, gs)
    elif args.part == "L1":
        run_sector("L1p", "L1(Q=+1)", 1, +1, None, False, 0)
    else:
        run_close()
