"""
Stage AB3-RealExcl (Helium): Certified Infinite-Dimensional Real-Axis Exclusion
for L_*|_{L0(+1,-1)} at Re=14 (s in [0, +inf)) using the exact H^1 -> H^{-1}
scaled operator A(s) = D^{-1}(L_bar - s I) in H^1 orthonormal coordinates.

Exact theorems (ZERO floating-point gaps):
  1. For all v_2 in tail (|k|^2 >= K_tail_sq) and all s >= 0:
       Re <-A22(s) v_2, v_2>_2 = Re <-(L_bar,22 - s I) v_2, v_2>_{L^2}
         = ||v_2||_{H^1}^2 + s ||v_2||_{L^2}^2 + <v_2, sym(grad U_bar) v_2>_{L^2}
         >= (1 + min(0, s - S_sym_ub) / K_tail_sq) ||v_2||_{H^1}^2,
     hence ||A22(s)^{-1}||_{2->2} <= M_tail_H1(s) = 1 / (1 + min(0, s - S_sym_ub) / K_tail_sq).
  2. Perturbation delta = D^{-1}(L_* - L_bar):
       ||D^{-1} B_w||_{H^1->H^1} = ||D^{-1/2} P div(w⊗v+v⊗w)||_{L^2} / ||v||_{H^1}
         <= 2*Kq_FCC*r* = eps_r  (exact on FCC L0).
       ||D^{-1} (c*-c_bar) D_1||_{H^1->H^1} <= y1_ub * max_k |kx+ky|/|k|^2 <= y1_ub.
       ||D^{-1} (s'-s) I||_{H^1->H^1} <= 0.5 * |s'-s|  (since |k|^2 >= 2 on FCC).
  3. On each ball [s_ctr - ds_half, s_ctr + ds_half], ZERO-BLAS C certifies
     M_Rs, Z1_s, eta12_s, d21_ub via Higham Thm 3.1 Frobenius bounds + ab_cert_norm2_le,
     and checks M_tot_s * (eps_r + y1_ub + 0.5 * ds_half) < 1.
  4. For all s >= s_max = ceil(S_sym_ub + 1), since Kq_FCC * r* < 1:
       Re <-(L_* - s I) v, v>_{L^2} >= (1 - Kq_FCC*r*) ||v||_{H^1}^2 + (s - S_sym_ub) ||v||_{L^2}^2 > 0.

Combined with stage_ab3_inertia_Re14.json (n_neg=2, chol=True, tail_m>0),
this proves L_*|_{L0(+1,-1)} at Re=14 has EXACTLY 2 eigenvalues in {Re >= 0},
and they form a strictly non-real complex conjugate pair mu +/- i*omega (omega > 0)!

honesty_note: لم أثبت المسألة — Forced T^3 (nu=1) Neimark-Sacker crossing CAP only;
does NOT solve the Clay Millennium Problem on free R^3 (f == 0).
"""
import argparse, ctypes, hashlib, json, math, os, sys, time
import numpy as np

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


def tight_sym_strain_ub(u):
    h = ab.certify_h1_tail_strain(u, K_low=9.5, N_grid=128)
    print(f"  [strain] K_low=9.5 N=128: S_sym_ub={h['S_sym_ub']:.4f} (grid={h['sym_grid_max']:.2f}, lip={h['lip_pad']:.2f})", flush=True)
    return h


def scale_left_inv_d(Mm, Mr, inv_m, inv_r):
    sm = inv_m[:, None] * Mm
    sr = bump_up(1.0 + 16.0 * U_RND) * (
        (inv_m + inv_r)[:, None] * Mr
        + inv_r[:, None] * np.abs(Mm)
        + bump_up(4.0 * U_RND) * np.abs(sm) + 1e-305
    )
    return np.ascontiguousarray(sm, dtype=np.float64), np.ascontiguousarray(sr, dtype=np.float64)


def run_build(Ks: float, cap_name: str, wit_name: str, in_re14_name: str):
    t0 = time.time()
    r14 = json.load(open(os.path.join(OUT_DIR, in_re14_name)))
    assert r14.get("lyapunov_inertia_certified") is True and r14["inertia"]["n_neg"] == 2
    cap = json.load(open(os.path.join(OUT_DIR, cap_name)))
    u = ab.unpack_tw_velocity_disks(os.path.join(OUT_DIR, wit_name))
    r_star = float(cap["kantorovich_cap"]["r_star_ub"])
    y1_ub = float(cap["kantorovich_cap"]["y1_ub"])
    Kq_fcc = float(cap["epstein_fcc"]["Kq_ub"])
    eps_r = up_mul(2.0 * Kq_fcc, r_star)
    assert up_mul(Kq_fcc, r_star) < 1.0

    hbest = tight_sym_strain_ub(u)
    S_sym_ub = float(hbest["S_sym_ub"])
    K_tail_sq = int(math.floor(Ks * Ks)) + 1
    assert S_sym_ub < float(K_tail_sq), f"S_sym_ub={S_sym_ub} >= K_tail_sq={K_tail_sq}"
    s_max = float(math.ceil(S_sym_ub + 1.0))
    print(f"[AB3-RealExcl BUILD] Ks={Ks} K2t={K_tail_sq} S_sym_ub={S_sym_ub:.4f} s_max={s_max} eps_r={eps_r:.4e} y1={y1_ub:.4e}", flush=True)

    s1 = ab.build_d4_basis(0.0, Ks, 0, +1, -1)
    s2 = ab.build_d4_basis(Ks, Ks + u["K_cut"], 0, +1, -1)
    df, dc = s1["Nr"], s2["Nr"]
    L11m, L11r = ab.c_d4_jac(u, s1, s1, 1, u["c_bar"], 0.0)
    L12m, L12r = ab.c_d4_jac(u, s1, s2, 0, u["c_bar"], 0.0)
    L21m, L21r = ab.c_d4_jac(u, s2, s1, 0, u["c_bar"], 0.0)
    D_vec = s1["k2_red"].astype(np.float64)
    k2_c = s2["k2_red"].astype(np.float64)

    inv1_m = np.array([1.0 / float(k2) for k2 in D_vec], dtype=np.float64)
    inv1_r = np.array([bump_up(4.0 * U_RND / float(k2)) for k2 in D_vec], dtype=np.float64)
    inv2_m = np.array([1.0 / float(k2) for k2 in k2_c], dtype=np.float64)
    inv2_r = np.array([bump_up(4.0 * U_RND / float(k2)) for k2 in k2_c], dtype=np.float64)

    A11_0m, A11_0r = scale_left_inv_d(L11m, L11r, inv1_m, inv1_r)
    A12m, A12r = scale_left_inv_d(L12m, L12r, inv1_m, inv1_r)
    A21m, A21r = scale_left_inv_d(L21m, L21r, inv2_m, inv2_r)
    d21_ub = ab.c_cert_norm2_ub(A21m, A21r, float(np.linalg.norm(A21m, 2)))
    A12_f = float(ab.LIB.ab_frob_ub(df * dc, A12m.ctypes.data_as(_c_dp)))
    A12r_f = float(ab.LIB.ab_frob_ub(df * dc, A12r.ctypes.data_as(_c_dp)))
    ck = f"/tmp/ab3_real_excl_Ks{str(Ks).replace('.','p')}.npz"
    np.savez(
        ck, A11_0m=A11_0m, A11_0r=A11_0r, A12m=A12m, A12r=A12r,
        inv1_m=inv1_m, inv1_r=inv1_r, d21_ub=d21_ub, A12_f=A12_f, A12r_f=A12r_f,
        df=df, dc=dc, Ks=Ks, K_tail_sq=K_tail_sq, S_sym_ub=S_sym_ub, s_max=s_max,
        eps_r=eps_r, y1_ub=y1_ub, K_low=hbest["K_low"], N_grid=hbest["N_grid"],
        sym_grid_max=hbest["sym_grid_max"], lip_pad=hbest["lip_pad"],
    )
    sp = f"/tmp/ab3_real_excl_state_Ks{str(Ks).replace('.','p')}.json"
    with open(sp, "w") as f:
        json.dump(dict(covered_to=0.0, max_contr=0.0, max_kap=0.0, records=[], build_sec=round(time.time() - t0, 2)), f)
    print(f"[BUILD SAVED] {ck} (df={df}, dc={dc}, d21<={d21_ub:.5f}, t={time.time()-t0:.1f}s)", flush=True)


def run_cover(Ks: float, max_balls: int, in_re14_name: str, in_re12_name: str):
    t0 = time.time()
    tag = str(Ks).replace(".", "p")
    ck = f"/tmp/ab3_real_excl_Ks{tag}.npz"
    sp = f"/tmp/ab3_real_excl_state_Ks{tag}.json"
    d = np.load(ck)
    st = json.load(open(sp))
    A11_0m = np.ascontiguousarray(d["A11_0m"], dtype=np.float64)
    A11_0r = np.ascontiguousarray(d["A11_0r"], dtype=np.float64)
    A12m = np.ascontiguousarray(d["A12m"], dtype=np.float64)
    inv1_m = np.ascontiguousarray(d["inv1_m"], dtype=np.float64)
    inv1_r = np.ascontiguousarray(d["inv1_r"], dtype=np.float64)
    d21_ub = float(d["d21_ub"]); A12_f = float(d["A12_f"]); A12r_f = float(d["A12r_f"])
    df = int(d["df"]); dc = int(d["dc"]); K_tail_sq = int(d["K_tail_sq"])
    S_sym_ub = float(d["S_sym_ub"]); s_max = float(d["s_max"])
    eps_r = float(d["eps_r"]); y1_ub = float(d["y1_ub"])

    pert_base = up_add(eps_r, y1_ub)
    gam_df = ab.gamma_up(df + 4)
    I_df = np.eye(df, dtype=np.float64)
    inv_k2t = bump_up(1.0 / float(K_tail_sq))

    def m_tail_lb(s_lo: float) -> float:
        gap = min(0.0, s_lo - S_sym_ub)
        den = bump_down(1.0 + bump_down(gap / float(K_tail_sq)))
        assert den > 0.0
        return bump_up(1.0 / den)

    def spec2_norm_ub(w11, w12, w21, w22):
        return bump_up(math.sqrt(up_add(up_add(up_mul(w11, w11), up_mul(w12, w12)),
                                        up_add(up_mul(w21, w21), up_mul(w22, w22)))))

    covered_to = float(st["covered_to"])
    max_contr = float(st["max_contr"])
    max_kap = float(st["max_kap"])
    records = list(st["records"])
    done_this = 0
    while covered_to < s_max and done_this < max_balls:
        Am_p = A11_0m - np.diag(covered_to * inv1_m)
        Rp = np.ascontiguousarray(np.linalg.inv(Am_p), dtype=np.float64)
        mr_p = float(np.linalg.norm(Rp, 2))
        mrd_p = float(np.linalg.norm(Rp * inv1_m[None, :], 2))
        e12_p = float(np.linalg.norm(Rp @ A12m, 2))
        mt_tail_p = m_tail_lb(covered_to)
        kap_p = e12_p * mt_tail_p * d21_ub
        assert kap_p < 0.99, f"probe s={covered_to:.3f}: kap={kap_p:.4f}"
        phi_p = 1.0 / (1.0 - kap_p)
        mt_p = math.sqrt((phi_p*mr_p)**2 + (phi_p*e12_p*mt_tail_p)**2 + (mt_tail_p*d21_ub*phi_p*mr_p)**2 + (mt_tail_p*(1+d21_ub*phi_p*e12_p*mt_tail_p))**2)
        ms_p = math.sqrt((phi_p*mrd_p)**2 + (phi_p*e12_p*mt_tail_p*inv_k2t)**2 + (mt_tail_p*d21_ub*phi_p*mrd_p)**2 + (mt_tail_p*(1+d21_ub*phi_p*e12_p*mt_tail_p)*inv_k2t)**2)
        dh_est = max(0.0, (0.90 - mt_p * pert_base) / ms_p)
        s_ctr = min(s_max, covered_to + 0.85 * dh_est) if dh_est > 0.05 else covered_to

        mt_tail_s = m_tail_lb(covered_to)
        A11m_s = np.ascontiguousarray(A11_0m - np.diag(s_ctr * inv1_m), dtype=np.float64)
        A11r_s = np.ascontiguousarray(A11_0r + np.diag(bump_up(abs(s_ctr)) * inv1_r + bump_up(4.0 * U_RND) * np.abs(np.diag(A11m_s)) + 1e-305), dtype=np.float64)
        Rs = np.ascontiguousarray(np.linalg.inv(A11m_s), dtype=np.float64)
        M_Rs = ab.c_cert_norm2_ub(Rs, np.zeros_like(Rs), float(np.linalg.norm(Rs, 2)))
        RD_m = np.ascontiguousarray(Rs * inv1_m[None, :], dtype=np.float64)
        RD_r = np.ascontiguousarray(bump_up(1.0 + 4.0 * U_RND) * (np.abs(Rs) * inv1_r[None, :] + bump_up(2.0 * U_RND) * np.abs(RD_m) + 1e-305), dtype=np.float64)
        M_RDs = ab.c_cert_norm2_ub(RD_m, RD_r, float(np.linalg.norm(RD_m, 2)))
        RA_m = np.empty((df, df), dtype=np.float64)
        ab.LIB.ab_gemm(df, df, df, Rs.ctypes.data_as(_c_dp), A11m_s.ctypes.data_as(_c_dp), RA_m.ctypes.data_as(_c_dp))
        E_m = np.ascontiguousarray(RA_m - I_df, dtype=np.float64)
        Rs_f = float(ab.LIB.ab_frob_ub(df * df, Rs.ctypes.data_as(_c_dp)))
        As_f = float(ab.LIB.ab_frob_ub(df * df, A11m_s.ctypes.data_as(_c_dp)))
        Ar_f = float(ab.LIB.ab_frob_ub(df * df, A11r_s.ctypes.data_as(_c_dp)))
        e_Z1 = up_add(up_add(up_mul(gam_df, up_mul(Rs_f, As_f)), up_mul(M_Rs, Ar_f)), bump_up(4.0 * U_RND * df + 1e-300))
        Z1_s = up_add(ab.c_cert_norm2_ub(E_m, np.zeros_like(E_m), float(np.linalg.norm(E_m, 2))), e_Z1)
        RA12_m = np.empty((df, dc), dtype=np.float64)
        ab.LIB.ab_gemm(df, df, dc, Rs.ctypes.data_as(_c_dp), A12m.ctypes.data_as(_c_dp), RA12_m.ctypes.data_as(_c_dp))
        e_12 = up_add(up_mul(gam_df, up_mul(Rs_f, A12_f)), up_mul(M_Rs, A12r_f))
        eta12_s = up_add(ab.c_cert_norm2_ub(RA12_m, np.zeros_like(RA12_m), float(np.linalg.norm(RA12_m, 2))), bump_up(e_12 + 1e-300))
        kap_s = up_add(Z1_s, up_mul(eta12_s, up_mul(mt_tail_s, d21_ub)))
        assert kap_s < 1.0, f"Schur failed at s={s_ctr}: kap={kap_s}"
        phi_s = bump_up(1.0 / bump_down(1.0 - kap_s))
        w11 = up_mul(phi_s, M_Rs)
        w12 = up_mul(phi_s, up_mul(eta12_s, mt_tail_s))
        w21 = up_mul(mt_tail_s, up_mul(d21_ub, w11))
        w22 = up_mul(mt_tail_s, up_add(1.0, up_mul(d21_ub, w12)))
        M_tot_s = spec2_norm_ub(w11, w12, w21, w22)
        s11 = up_mul(phi_s, M_RDs)
        s12 = up_mul(w12, inv_k2t)
        s21 = up_mul(mt_tail_s, up_mul(d21_ub, s11))
        s22 = up_mul(w22, inv_k2t)
        M_shift_s = spec2_norm_ub(s11, s12, s21, s22)
        rem_b = bump_down(0.98 - up_mul(M_tot_s, pert_base))
        assert rem_b > 0.0
        ds_half = bump_down(rem_b / M_shift_s)
        lo_ball = bump_up(s_ctr - ds_half)
        hi_ball = bump_down(s_ctr + ds_half)
        assert lo_ball <= covered_to and hi_ball > covered_to, f"Gap: {covered_to} vs [{lo_ball}, {hi_ball}]"
        contr_s = up_add(up_mul(M_tot_s, pert_base), up_mul(ds_half, M_shift_s))
        assert contr_s < 1.0
        max_contr = max(max_contr, contr_s)
        max_kap = max(max_kap, kap_s)
        covered_to = hi_ball
        records.append(dict(s=round(s_ctr, 4), ds_half=round(ds_half, 4), Mt_tail=round(mt_tail_s, 4),
                            kap_ub=round(kap_s, 4), M_tot_ub=round(M_tot_s, 3), M_shift_ub=round(M_shift_s, 3),
                            Z1_ub=float(f"{Z1_s:.2e}"), contr_ub=round(contr_s, 4)))
        done_this += 1
        with open(sp, "w") as f:
            json.dump(dict(covered_to=covered_to, max_contr=max_contr, max_kap=max_kap, records=records, build_sec=st["build_sec"]), f)
        print(f"  [ball #{len(records):2d}] s={s_ctr:6.3f} +/- {ds_half:5.3f} -> [{lo_ball:5.2f}, {hi_ball:5.2f}]/{s_max:.0f} "
              f"(kap={kap_s:.3f}, Mt={M_tot_s:.2f}, Ms={M_shift_s:.2f}, Z1={Z1_s:.1e}, contr={contr_s:.3f}, t={time.time()-t0:.1f}s)", flush=True)

    if covered_to < s_max:
        print(f"[COVER PAUSED] covered_to={covered_to:.3f}/{s_max:.1f} ({len(records)} balls saved to {sp})", flush=True)
        return

    real_excl = dict(
        certified=True,
        method="H^1->H^{-1} scaled Schur-Neumann interval cover of D^{-1}(L_*-sI) with exact block-weighted M_shift = ||A(s)^{-1} D^{-1}||_2, Higham/Frobenius certified norms, and energy bound for s >= s_max",
        Ks_exclusion=Ks, K_tail_sq=K_tail_sq, df=df, dc=dc, S_sym_ub=S_sym_ub,
        strain_params=dict(K_low=float(d["K_low"]), N_grid=int(d["N_grid"]),
                           sym_grid_max=float(d["sym_grid_max"]), lip_pad=float(d["lip_pad"])),
        s_interval=[0.0, s_max], covered_to_lb=covered_to, n_steps=len(records),
        max_kappa_ub=max_kap, max_contraction_ub=max_contr, d21_ub=d21_ub,
        eps_r_ub=eps_r, y1_ub=y1_ub, balls=records,
        build_sec=st["build_sec"], last_cover_sec=round(time.time() - t0, 2),
    )

    r14 = json.load(open(os.path.join(OUT_DIR, in_re14_name)))
    r14["real_axis_exclusion"] = real_excl
    r14["certified"] = True
    r14["certificate_sha256"] = canonical_sha256(r14)
    p14 = os.path.join(OUT_DIR, in_re14_name)
    with open(p14, "w") as f:
        json.dump(r14, f, indent=2)
    print(f"[UPDATED] {p14} (certified=True, SHA256={r14['certificate_sha256'][:16]}...)", flush=True)

    r12 = json.load(open(os.path.join(OUT_DIR, in_re12_name)))
    assert r12["certified"] is True and r12["inertia"]["n_neg"] == 0
    combined = dict(
        stage="AB3",
        version="v13.0.0-tw-cap-helium",
        theorem="Infinite-Dimensional Lyapunov-Ostrowski-Schneider-Chetaev Inertia Crossing on Goldstone-Free L0(+1,-1) (Re in [12, 14])",
        certified_crossing=True,
        sector="L0(+1, -1) [Goldstone-free FCC]",
        unstable_count_Re12=0,
        unstable_count_Re14=2,
        real_axis_excluded_Re14=True,
        complex_conjugate_pair_Re14_certified=True,
        Re_below=r12,
        Re_above=r14,
        honesty_note="لم أثبت المسألة — Infinite-dimensional Ruelle-Takens / Neimark-Sacker crossing CAP on FORCED T^3 (nu=1, Re in [12, 14]) only; does NOT solve the Clay Millennium Problem on free R^3 (f == 0).",
    )
    combined["certificate_sha256"] = canonical_sha256(combined)
    pc = os.path.join(OUT_DIR, "stage_ab3_ruelle_takens_inertia_Re12_Re14.json")
    with open(pc, "w") as f:
        json.dump(combined, f, indent=2)
    print(f"[CERTIFIED AB3] {pc} (SHA256={combined['certificate_sha256'][:16]}...)", flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--step", choices=["build", "cover"], required=True)
    ap.add_argument("--Ks", type=float, default=10.5)
    ap.add_argument("--max_balls", type=int, default=7)
    ap.add_argument("--cap", default="stage_ab_tw_cap_Re14_K17p5.json")
    ap.add_argument("--wit", default="stage_aa_witness_Re14_K17p5.json")
    args = ap.parse_args()
    if args.step == "build":
        run_build(args.Ks, args.cap, args.wit, "stage_ab3_inertia_Re14.json")
    else:
        run_cover(args.Ks, args.max_balls, "stage_ab3_inertia_Re14.json", "stage_ab3_inertia_Re12.json")
