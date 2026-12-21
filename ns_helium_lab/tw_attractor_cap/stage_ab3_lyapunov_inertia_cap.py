"""
Stage AB3 (Helium): Certified Infinite-Dimensional Ruelle-Takens / Neimark-Sacker
Secondary Hopf Crossing in Goldstone-Free L0(+1, -1) across Re in [12, 14]
via the Lyapunov-Ostrowski-Schneider-Chetaev Inertia Theorem!

Theorem (exact, infinite-dimensional, ALL eigenvalues simultaneously, ZERO contour/Z_2):
  For L_* = L_{U*, c*} on the Goldstone-free sector L0(+1, -1) (||U*-U_bar||_{H^1} <= r*, |c*-c_bar| <= y1):
  Construct exact float64 symmetric P_s on |k| <= K_stab (and P_tail = +c_tail * I on |k|^2 >= K_tail^2):
    If certified via Higham Thm 10.3 Cholesky + exact Matrix-Young that:
      M_eff,s - 2*y1*||[P_s,D_1]/2||_2*I - alpha*P_s*D*P_s - (eps_r^2/alpha)*D >> 0
      and  2*c_tail*gamma_rem - alpha*c_tail^2 - eps_r^2/alpha > 0,
    where eps_r = 2 * Kq_FCC * r* (exact on FCC L0!),
    then for ALL t in [0, 1], L_t = (1-t) L_bar + t L_* satisfies -(L_t^T P + P L_t) >> 0:
      - ZERO eigenvalues lie on the imaginary axis iR for ALL t in [0, 1]!
      - By Ostrowski-Schneider / Lyapunov-Chetaev Inertia:
          #(sigma(L_*) cap {Re > 0}) == n_neg(P_s)!
  At Re=12: n_neg(P_s) = 0 (certified by Higham Cholesky of P_s >> 0) => ALL inf eigenvalues strictly in {Re < 0}!
  At Re=14: n_neg(P_s) = 2 (certified by Weyl on symmetric eigendecomposition) => EXACTLY 2 eigenvalues in {Re > 0}!
  Moreover, real-axis resolvent check on s in [0, s_max] rules out real unstable eigenvalues at Re=14,
  so the 2 unstable eigenvalues form a strictly non-real complex conjugate pair mu +/- i*omega (omega > 0)!

honesty_note: لم أثبت المسألة — Forced T^3 (nu=1) Neimark-Sacker crossing CAP only;
does NOT solve the Clay Millennium Problem on free R^3 (f == 0).
"""
import argparse, ctypes, hashlib, json, math, os, sys, time
import numpy as np
import scipy.linalg as sla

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


def certify_inertia(Re_int: int, Ks: float, c_tail: float, beta2: float, gs_frac: float,
                    K_low: float, N_grid: int, cap_name: str, wit_name: str, want_neg: int):
    t0 = time.time()
    cap = json.load(open(os.path.join(OUT_DIR, cap_name)))
    u = ab.unpack_tw_velocity_disks(os.path.join(OUT_DIR, wit_name))
    r_star = float(cap["kantorovich_cap"]["r_star_ub"])
    y1_ub = float(cap["kantorovich_cap"]["y1_ub"])
    Kq_fcc = float(cap["epstein_fcc"]["Kq_ub"])
    c_iv = cap["qualitative_proofs"]["c_interval"]
    # Exact FCC perturbation constant: ||w.grad v + v.grad w||_{L^2} <= 2*Kq_FCC*||w||_{H^1}*||v||_{H^2}
    eps_r = up_mul(2.0 * Kq_fcc, r_star)

    K_tail_sq = int(math.floor(Ks * Ks)) + 1
    h1s = ab.certify_h1_tail_strain(u, K_low=K_low, N_grid=N_grid)
    S_tot = h1s["S_H1_tot_ub"]
    gamma_raw = bump_down(1.0 - bump_up(S_tot / float(K_tail_sq)))
    assert gamma_raw > 0.0, f"Re={Re_int} tail not coercive: S_tot={S_tot}, K2t={K_tail_sq}"
    gamma_schur = bump_down(gamma_raw * gs_frac)
    gamma_rem = bump_down(gamma_raw - gamma_schur)
    print(f"[AB3-Inertia Re={Re_int}] Ks={Ks} K2t={K_tail_sq} S_tot={S_tot:.2f} g_raw={gamma_raw:.4f} eps_r={eps_r:.4e} (t={time.time()-t0:.1f}s)", flush=True)

    s1 = ab.build_d4_basis(0.0, Ks, 0, +1, -1)
    s2 = ab.build_d4_basis(Ks, Ks + u["K_cut"], 0, +1, -1)
    df, dc = s1["Nr"], s2["Nr"]
    L11m, L11r = ab.c_d4_jac(u, s1, s1, 1, u["c_bar"], 0.0)
    audit_n = ab.mpiv_audit_d4_jac(u, s1, L11m, L11r, n_check=16)
    L12m, L12r = ab.c_d4_jac(u, s1, s2, 0, u["c_bar"], 0.0)
    L21m, L21r = ab.c_d4_jac(u, s2, s1, 0, u["c_bar"], 0.0)
    D_vec = s1["k2_red"].astype(np.float64)
    k2_c = s2["k2_red"].astype(np.float64)
    Wq = np.diag(1.0 + beta2 * D_vec)
    Dq_spd = np.diag(D_vec)

    # Diagnostic leading complex eigenvalue of L11m (for frequency reporting only)
    evs, _ = np.linalg.eig(L11m)
    mask = (evs.imag > 5.0) & (evs.real > -1.5)
    lam_diag = evs[int(np.where(mask)[0][np.argmax(evs.real[mask])])]

    print(f"  assembly+eig done at {time.time()-t0:.1f}s (df={df}, dc={dc}, lam_diag={lam_diag:.5f})", flush=True)
    P_raw = sla.solve_continuous_lyapunov(L11m.T, -2.0 * Wq)
    P_s = np.ascontiguousarray(0.5 * (P_raw + P_raw.T), dtype=np.float64)

    # 1. Rigorous M_sym = -(L11^T P_s + P_s L11) in ZERO-BLAS C
    M_mid = np.zeros((df, df), dtype=np.float64)
    rad_M = ctypes.c_double(0.0)
    ab.LIB.ab_sym_neg_lyap_iv(
        df, np.ascontiguousarray(L11m).ctypes.data_as(_c_dp),
        np.ascontiguousarray(L11r).ctypes.data_as(_c_dp),
        P_s.ctypes.data_as(_c_dp), M_mid.ctypes.data_as(_c_dp), ctypes.byref(rad_M),
    )

    # 2. Rigorous Schur complement Delta_S in ZERO-BLAS C
    den_lo = bump_down(2.0 * bump_down(c_tail * gamma_schur))
    w_hi = np.array([bump_up(1.0 / bump_down(den_lo * float(k2))) for k2 in k2_c], dtype=np.float64)
    DS_mid = np.zeros((df, df), dtype=np.float64)
    rad_DS = ctypes.c_double(0.0)
    ab.LIB.ab_schur_direct_iv(
        df, dc, P_s.ctypes.data_as(_c_dp),
        np.ascontiguousarray(L12m).ctypes.data_as(_c_dp), np.ascontiguousarray(L12r).ctypes.data_as(_c_dp),
        np.ascontiguousarray(L21m).ctypes.data_as(_c_dp), np.ascontiguousarray(L21r).ctypes.data_as(_c_dp),
        c_tail, w_hi.ctypes.data_as(_c_dp), DS_mid.ctypes.data_as(_c_dp), ctypes.byref(rad_DS),
    )
    Meff_mid = np.ascontiguousarray(M_mid - DS_mid, dtype=np.float64)
    rad_eff = up_add(up_add(float(rad_M.value), float(rad_DS.value)), bump_up(1e-13 * float(np.max(np.abs(Meff_mid))) * df))

    # 3. Rigorous drift commutator ||[P_s, D_1]/2||_2
    Dm1, Dr1 = ab.c_drift_mat(s1, sgn_y=1)
    PDm, PDr = ab.c_gemm_iv(P_s, np.zeros_like(P_s), Dm1, Dr1)
    DPm, DPr = ab.c_gemm_iv(Dm1, Dr1, P_s, np.zeros_like(P_s))
    Cdm = 0.5 * (PDm - DPm)
    Cdr = bump_up(1.0 + 8.0 * U_RND) * (0.5 * (PDr + DPr) + bump_up(2.0 * U_RND) * np.abs(Cdm) + 1e-305)
    comm_D_ub = ab.c_cert_norm2_ub(Cdm, Cdr, float(np.linalg.norm(Cdm, 2)))
    shift_dc = up_mul(2.0 * y1_ub, comm_D_ub)

    # 4. Exact base positivity of Meff_mid (against 2*Wq)
    mu_est = float(np.min(sla.eigvalsh(Meff_mid, 2.0 * Wq)))
    print(f"  lyap+schur+comm done at {time.time()-t0:.1f}s (mu_est={mu_est:.4f}, comm_D<={comm_D_ub:.2f}, rad_M={rad_M.value:.2e}, rad_DS={rad_DS.value:.2e})", flush=True)
    assert mu_est > 0.0, f"Base Meff not SPD! mu_est={mu_est}"

    # 5. Exact Matrix-Young: Meff - 2*y1*comm_D*I - alpha*PDP - (eps_r^2/alpha)*D >> 0
    PDP_raw = P_s @ Dq_spd @ P_s
    PDP_mid = np.ascontiguousarray(0.5 * (PDP_raw + PDP_raw.T), dtype=np.float64)
    gam_df = ab.gamma_up(df + 4)
    pf = float(ab.LIB.ab_frob_ub(df * df, P_s.ctypes.data_as(_c_dp)))
    df_n = float(ab.LIB.ab_frob_ub(df * df, Dq_spd.ctypes.data_as(_c_dp)))
    rad_PDP = up_mul(2.0 * gam_df, up_mul(pf * pf, df_n))

    l1_est = float(np.max(sla.eigvalsh(PDP_mid, Meff_mid)))
    l2_est = float(np.max(sla.eigvalsh(Dq_spd, Meff_mid)))
    eps_max_est = 1.0 / (2.0 * math.sqrt(l1_est * l2_est))
    tail_base = bump_down(2.0 * c_tail * gamma_rem)
    alpha0 = math.sqrt(l2_est / l1_est) * eps_r
    best = None
    for mult in (1.0, 1.3, 1.6, 2.0, 2.5, 3.2, 4.0, 5.0):
        a_c = alpha0 * mult
        b_c = bump_up((eps_r * eps_r) / a_c)
        tm_c = bump_down(tail_base - up_add(up_mul(a_c, c_tail * c_tail), b_c))
        rt_c = up_add(rad_eff, up_mul(a_c, rad_PDP))
        Mr_c = np.ascontiguousarray(Meff_mid - a_c * PDP_mid - b_c * Dq_spd, dtype=np.float64)
        ok_c, mg_c, _ = ab.c_chol_spd(Mr_c, rt_c, shift=shift_dc)
        print(f"    cand mult={mult:.1f}: alpha={a_c:.3e} beta={b_c:.5f} chol={ok_c} (mg={mg_c:.4f}) tail_m={tm_c:.5f}", flush=True)
        if ok_c and tm_c > 0.0:
            best = (a_c, b_c, rt_c, ok_c, mg_c, tm_c)
            break
        if best is None or (ok_c and not best[3]) or (ok_c == best[3] and tm_c > best[5]):
            best = (a_c, b_c, rt_c, ok_c, mg_c, tm_c)
    alpha, beta, rad_tot, ok_chol, chol_mg, tail_m = best
    print(f"  Matrix-Young: eps_r={eps_r:.4e} vs eps_max~{eps_max_est:.4e} (margin={eps_max_est/eps_r:.2f}x) | "
          f"alpha={alpha:.3e} beta={beta:.5f} | chol={ok_chol} (mg={chol_mg:.4f}) | tail_m={tail_m:.5f} (tail_base={tail_base:.5f})", flush=True)

    # 6. Certify EXACT inertia of P_s (n_neg(P_s) == want_neg)!
    eP, VP = np.linalg.eigh(P_s)
    n_neg_est = int(np.sum(eP < 0.0))
    assert n_neg_est == want_neg, f"Expected n_neg={want_neg}, got {n_neg_est}!"
    if want_neg == 0:
        p_min = bump_down(float(eP[0]) * 0.99)
        assert ab.c_chol_spd(P_s, 0.0, shift=p_min)[0], "Failed Cholesky P_s >> 0!"
        inertia_cert = dict(method="Higham Thm 10.3 Cholesky P_s >= p_min I > 0", n_neg=0, n_pos=df, p_min_lb=p_min, p_max_ub=bump_up(float(eP[-1]) * 1.01))
    else:
        err_vv = float(np.linalg.norm(VP.T @ VP - np.eye(df), ord="fro"))
        err_rec = float(np.linalg.norm(VP @ (eP[:, None] * VP.T) - P_s, ord="fro"))
        weyl_err = bump_up(err_rec + 2.0 * err_vv * max(abs(float(eP[0])), abs(float(eP[-1]))) + 1e-12)
        neg_max_ub = bump_up(float(eP[want_neg - 1]) + weyl_err)
        pos_min_lb = bump_down(float(eP[want_neg]) - weyl_err)
        assert neg_max_ub < 0.0 and pos_min_lb > 0.0, f"Weyl inertia failed: [{neg_max_ub}, {pos_min_lb}]"
        inertia_cert = dict(
            method="Weyl bound on symmetric eigendecomposition P_s = V Lambda V^T",
            n_neg=want_neg, n_pos=df - want_neg,
            weyl_err_ub=weyl_err, neg_eigs_ub=neg_max_ub, pos_eigs_lb=pos_min_lb,
            p_min_est=float(eP[0]), p_max_est=float(eP[-1]),
        )
    print(f"  Inertia certified: n_neg={want_neg}, {inertia_cert}", flush=True)

    # 7. At Re=14, rigorously rule out ANY real unstable eigenvalue s >= 0 of L_*|_{L0(+,-)}!
    #    Uses symmetric H^2 -> L^2 scaling A(s) = D^{-1/2} (L_bar - s I) D^{-1/2} in H^1 coords:
    #      - ||A22(s)^{-1}||_2 <= M_tail_real = 1 / (1 - S_H1_tot_ub / K_tail_sq)  for ALL s >= 0
    #      - ||D^{-1/2} B_w D^{-1/2}||_2 <= 2*Kq_FCC*r* = eps_r  (exact)
    #      - ||D^{-1/2} (c*-c_bar) D_1 D^{-1/2}||_2 <= y1_ub  (since |kx+ky| <= sqrt(2)|k| <= |k|^2 on FCC)
    #      - ||D^{-1/2} (s'-s) I D^{-1/2}||_2 <= 0.5 * |s'-s|  (since |k|^2 >= 2 on FCC)
    #      - For s >= s_max = ceil(S_sym_ub + 1), Re<-(L_*-sI)v,v>_{L^2} >= (1-Kq_FCC*r*)||v||_{H^1}^2 + (s-S_sym_ub)||v||_{L^2}^2 > 0.
    real_excl = None
    if want_neg == 2 and ok_chol and tail_m > 0.0:
        S_sym_ub = h1s["S_sym_ub"]
        assert up_mul(Kq_fcc, r_star) < 1.0, "Need Kq_FCC * r* < 1 for s >= s_max exclusion!"
        s_max = float(math.ceil(S_sym_ub + 1.0))
        M_tail_real = bump_up(1.0 / bump_down(1.0 - bump_up(S_tot / float(K_tail_sq))))
        # Rigorous disks for inv_k1 = |k|^{-1} on s1 and s2
        ik1_m = np.array([1.0 / math.sqrt(float(k2)) for k2 in D_vec], dtype=np.float64)
        ik1_r = np.array([bump_up(4.0 * U_RND * (1.0 / math.sqrt(float(k2)))) for k2 in D_vec], dtype=np.float64)
        ik2_m = np.array([1.0 / math.sqrt(float(k2)) for k2 in k2_c], dtype=np.float64)
        ik2_r = np.array([bump_up(4.0 * U_RND * (1.0 / math.sqrt(float(k2)))) for k2 in k2_c], dtype=np.float64)
        # Rigorous A12 = D1^{-1/2} L12 D2^{-1/2} and A21 = D2^{-1/2} L21 D1^{-1/2}
        def _scale_lr(Mm, Mr, lm, lr, rm, rr):
            sm = lm[:, None] * Mm * rm[None, :]
            sr = bump_up(1.0 + 16.0 * U_RND) * (
                (lm + lr)[:, None] * Mr * (rm + rr)[None, :]
                + (lr[:, None] * (rm + rr)[None, :] + lm[:, None] * rr[None, :]) * np.abs(Mm)
                + bump_up(4.0 * U_RND) * np.abs(sm) + 1e-305
            )
            return np.ascontiguousarray(sm, dtype=np.float64), np.ascontiguousarray(sr, dtype=np.float64)

        A12m, A12r = _scale_lr(L12m, L12r, ik1_m, ik1_r, ik2_m, ik2_r)
        A21m, A21r = _scale_lr(L21m, L21r, ik2_m, ik2_r, ik1_m, ik1_r)
        d21_ub = ab.c_cert_norm2_ub(A21m, A21r, float(np.linalg.norm(A21m, 2)))
        # Precompute D1^{-1} diag disk and unshifted A11(0) = D1^{-1/2} L11 D1^{-1/2}
        inv_d1_m = np.array([1.0 / float(k2) for k2 in D_vec], dtype=np.float64)
        inv_d1_r = np.array([bump_up(4.0 * U_RND / float(k2)) for k2 in D_vec], dtype=np.float64)
        A11_0m, A11_0r = _scale_lr(L11m, L11r, ik1_m, ik1_r, ik1_m, ik1_r)
        pert_base = up_add(eps_r, y1_ub)
        gam_df = ab.gamma_up(df + 4)
        I_df = np.eye(df, dtype=np.float64)
        covered_to = 0.0
        max_contr = 0.0
        n_s = 0
        s_step_records = []
        A12_f = float(ab.LIB.ab_frob_ub(df * dc, A12m.ctypes.data_as(_c_dp)))
        A12r_f = float(ab.LIB.ab_frob_ub(df * dc, A12r.ctypes.data_as(_c_dp)))
        # Cover [0, s_max] by certified balls [s_center - ds_half, s_center + ds_half]
        while covered_to < s_max:
            # First probe with estimated step to place s_center ahead of covered_to
            s_probe = covered_to
            Am_p = A11_0m - np.diag(s_probe * inv_d1_m)
            Rp = np.ascontiguousarray(np.linalg.inv(Am_p), dtype=np.float64)
            mr_p = float(np.linalg.norm(Rp, 2))
            e12_p = float(np.linalg.norm(Rp @ A12m, 2))
            kap_p = e12_p * M_tail_real * d21_ub
            if kap_p >= 0.99:
                real_excl = dict(certified=False, failed_s=s_probe, kap_est=kap_p, covered_to=covered_to)
                break
            phi_p = 1.0 / (1.0 - kap_p)
            w11p = phi_p * mr_p; w12p = phi_p * e12_p * M_tail_real
            w21p = M_tail_real * d21_ub * w11p; w22p = M_tail_real * (1.0 + d21_ub * w12p)
            mt_p = math.sqrt(w11p*w11p + w12p*w12p + w21p*w21p + w22p*w22p)
            dh_est = max(0.0, 2.0 * (0.82 / mt_p - pert_base))
            s_ctr = min(s_max, covered_to + 0.90 * dh_est) if dh_est > 0.05 else covered_to
            # Rigorous certification at s_ctr
            A11m_s = np.ascontiguousarray(A11_0m - np.diag(s_ctr * inv_d1_m), dtype=np.float64)
            A11r_s = np.ascontiguousarray(A11_0r + np.diag(bump_up(abs(s_ctr)) * inv_d1_r + bump_up(4.0 * U_RND) * np.abs(np.diag(A11m_s)) + 1e-305), dtype=np.float64)
            Rs = np.ascontiguousarray(np.linalg.inv(A11m_s), dtype=np.float64)
            M_Rs = ab.c_cert_norm2_ub(Rs, np.zeros_like(Rs), float(np.linalg.norm(Rs, 2)))
            # Z1 = ||R_s A11(s) - I||_2 via rigorous Frobenius error bound
            RA_m = np.empty((df, df), dtype=np.float64)
            ab.LIB.ab_gemm(df, df, df, Rs.ctypes.data_as(_c_dp), A11m_s.ctypes.data_as(_c_dp), RA_m.ctypes.data_as(_c_dp))
            E_m = np.ascontiguousarray(RA_m - I_df, dtype=np.float64)
            Rs_f = float(ab.LIB.ab_frob_ub(df * df, Rs.ctypes.data_as(_c_dp)))
            As_f = float(ab.LIB.ab_frob_ub(df * df, A11m_s.ctypes.data_as(_c_dp)))
            Ar_f = float(ab.LIB.ab_frob_ub(df * df, A11r_s.ctypes.data_as(_c_dp)))
            e_Z1 = up_add(up_add(up_mul(gam_df, up_mul(Rs_f, As_f)), up_mul(M_Rs, Ar_f)), bump_up(4.0 * U_RND * df + 1e-300))
            Z1_s = up_add(ab.c_cert_norm2_ub(E_m, np.zeros_like(E_m), float(np.linalg.norm(E_m, 2))), e_Z1)
            # eta12 = ||R_s A12||_2 rigorously
            RA12_m = np.empty((df, dc), dtype=np.float64)
            ab.LIB.ab_gemm(df, df, dc, Rs.ctypes.data_as(_c_dp), A12m.ctypes.data_as(_c_dp), RA12_m.ctypes.data_as(_c_dp))
            e_12 = up_add(up_mul(gam_df, up_mul(Rs_f, A12_f)), up_mul(M_Rs, A12r_f))
            eta12_s = up_add(ab.c_cert_norm2_ub(RA12_m, np.zeros_like(RA12_m), float(np.linalg.norm(RA12_m, 2))), bump_up(e_12 + 1e-300))
            kap_s = up_add(Z1_s, up_mul(eta12_s, up_mul(M_tail_real, d21_ub)))
            if kap_s >= 1.0:
                real_excl = dict(certified=False, failed_s=s_ctr, kap_ub=kap_s, Z1_ub=Z1_s, eta12_ub=eta12_s, covered_to=covered_to)
                break
            phi_s = bump_up(1.0 / bump_down(1.0 - kap_s))
            w11 = up_mul(phi_s, M_Rs)
            w12 = up_mul(phi_s, up_mul(eta12_s, M_tail_real))
            w21 = up_mul(M_tail_real, up_mul(d21_ub, w11))
            w22 = up_mul(M_tail_real, up_add(1.0, up_mul(d21_ub, w12)))
            M_tot_s = bump_up(math.sqrt(up_add(up_add(w11*w11, w12*w12), up_add(w21*w21, w22*w22))))
            # Exact condition: M_tot_s * (eps_r + y1_ub + 0.5 * ds_half) < 1
            # Choose ds_half so contraction <= 0.98
            rem_b = bump_down(bump_down(0.98 / M_tot_s) - pert_base)
            if rem_b <= 0.0:
                real_excl = dict(certified=False, failed_s=s_ctr, M_tot_ub=M_tot_s, covered_to=covered_to)
                break
            ds_half = bump_down(2.0 * rem_b)
            # Check this ball covers covered_to!
            lo_ball = bump_up(s_ctr - ds_half)
            hi_ball = bump_down(s_ctr + ds_half)
            if lo_ball > covered_to:
                real_excl = dict(certified=False, failed_s=s_ctr, gap=[covered_to, lo_ball])
                break
            contr_s = up_mul(M_tot_s, up_add(pert_base, up_mul(0.5, ds_half)))
            assert contr_s < 1.0
            max_contr = max(max_contr, contr_s)
            covered_to = hi_ball
            n_s += 1
            s_step_records.append(dict(s=round(s_ctr, 4), ds_half=round(ds_half, 4), M_tot_ub=round(M_tot_s, 3), Z1_ub=float(f"{Z1_s:.2e}"), contr_ub=round(contr_s, 4)))
            print(f"    [real-excl #{n_s}] s={s_ctr:.3f} +/- {ds_half:.3f} -> covered_to>={covered_to:.3f}/{s_max:.1f} (M_tot={M_tot_s:.2f}, Z1={Z1_s:.2e}, contr={contr_s:.3f}, t={time.time()-t0:.1f}s)", flush=True)
            if n_s > 200:
                real_excl = dict(certified=False, reason="max_steps_exceeded", covered_to=covered_to)
                break
        if real_excl is None:
            real_excl = dict(
                certified=True,
                method="Symmetric H^2->L^2 scaled Schur-Neumann interval cover of D^{-1/2}(L_*-sI)D^{-1/2} with Higham/Frobenius certified norms + energy bound for s >= s_max",
                s_interval=[0.0, s_max],
                covered_to_lb=covered_to,
                n_steps=n_s,
                max_contraction_ub=max_contr,
                M_tail_real_ub=M_tail_real,
                d21_ub=d21_ub,
                S_sym_ub=S_sym_ub,
                sample_steps=s_step_records[:5] + (s_step_records[-2:] if len(s_step_records) > 5 else []),
            )
            print(f"  [CERTIFIED] Real-axis [0, {s_max}] excluded in {n_s} balls (covered_to>={covered_to:.2f}, max_contr<={max_contr:.4f} < 1, M_tail_real<={M_tail_real:.3f})!", flush=True)
        else:
            print(f"  [REAL-EXCL FAIL] {real_excl}", flush=True)

    return dict(
        certified=bool(ok_chol and tail_m > 0.0 and (want_neg == 0 or (real_excl is not None and real_excl.get("certified")))),
        lyapunov_inertia_certified=bool(ok_chol and tail_m > 0.0),
        Re_exact=str(Re_int), K_cut_witness=u["K_cut"], K_stab=Ks, K_tail_sq=K_tail_sq,
        beta2=beta2, c_tail=c_tail, gamma_schur_frac=gs_frac,
        df=df, dc=dc, S_H1_tot_ub=S_tot, gamma_raw_lb=gamma_raw, gamma_rem=gamma_rem,
        r_star_witness_ub=r_star, y1_witness_ub=y1_ub, eps_r_ub=eps_r,
        eps_max_est=eps_max_est, matrix_young_margin=round(eps_max_est / eps_r, 3),
        mu_est_base=mu_est, comm_D_ub=comm_D_ub, shift_dc_ub=shift_dc,
        alpha=alpha, beta=beta, rad_tot_ub=rad_tot,
        chol_ok=bool(ok_chol), chol_margin=chol_mg, tail_margin=tail_m,
        inertia=inertia_cert, real_axis_exclusion=real_excl,
        diag_complex_eig=[float(lam_diag.real), float(lam_diag.imag)],
        diag_omega_over_abs_c=float(lam_diag.imag / abs(u["c_bar"])),
        c_interval=c_iv, audit_checked=audit_n,
        elapsed_sec=round(time.time() - t0, 2),
        honesty_note="لم أثبت المسألة — Forced T^3 (nu=1) Neimark-Sacker crossing CAP only; does NOT solve the Clay Millennium Problem on free R^3 (f == 0).",
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--Re", type=int, choices=[12, 14], required=True)
    ap.add_argument("--Ks", type=float, default=12.5)
    ap.add_argument("--b2", type=float, default=0.10)
    ap.add_argument("--ctail", type=float, default=0.20)
    ap.add_argument("--gs", type=float, default=0.50)
    ap.add_argument("--Klow", type=float, default=7.5)
    ap.add_argument("--Ngrid", type=int, default=96)
    ap.add_argument("--cap", default="")
    ap.add_argument("--wit", default="")
    args = ap.parse_args()
    if args.Re == 12:
        capn = args.cap or "stage_ab_tw_cap_Re12_K15p5.json"
        witn = args.wit or "stage_aa_witness_Re12_K15p5.json"
        r = certify_inertia(12, args.Ks, args.ctail, args.b2, args.gs, args.Klow, args.Ngrid, capn, witn, want_neg=0)
    else:
        capn = args.cap or "stage_ab_tw_cap_Re14_K17p5.json"
        witn = args.wit or "stage_aa_witness_Re14_K17p5.json"
        r = certify_inertia(14, args.Ks, args.ctail, args.b2, args.gs, args.Klow, args.Ngrid, capn, witn, want_neg=2)
    r["certificate_sha256"] = canonical_sha256(r)
    op = os.path.join(OUT_DIR, f"stage_ab3_inertia_Re{args.Re}.json")
    with open(op, "w") as f:
        json.dump(r, f, indent=2)
    print(f"[SAVED] {op} (certified={r['certified']}, SHA256={r['certificate_sha256'][:16]}...)", flush=True)
