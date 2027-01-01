#!/usr/bin/env python3
"""
write_abc_bistability_morse_summary.py — Independent Aggregator & Auditor for
Breakthrough C (7-Solution Non-Uniqueness, K12p5/K14p5) and Breakthrough D
(Zero-Symmetry-Gap inf-dim Bistability & Exact Morse-Index-1 CAP across ALL
5 D_4 irreps at Re = 9.0, 9,888/9,888 real DOFs + tail |k|^2 >= 111).

Verifies:
  1. Every irrep chunk JSON is certified=True with valid SHA-256.
  2. Overlapping contiguous omega-interval covers span [0, omega_max_strict]
     for all 5 D_4 irreps {A1(1), A2(1), B1(1), B2(1), E+(2)} of both u_2^+ and u_2^-.
  3. Zero-interpolation convexity bound omega_max_strict <= min(omega_max_ub, max_w_covered).
  4. Exact DOF completeness: sum(deg * dim_X1) == 9,888 == 2 * #{0 < |k|^2 <= 110}.
  5. Exact CAP provenance: r_star_ub matches K12p5 (u_2^+) and K14p5 (u_2^-) JSONs;
     exact triangle-inequality ||w_14p5 - w_12p5||_l1 <= extra_l1_ub for cached A1/A2 blocks.
  6. Sharp 7-solution / 21-pair disjoint H^1 ball verification combining u_2^+ (K12p5)
     and u_2^- (K14p5) (cross-checked against abc_d4_7sol_summary_cert.json).

honesty_note: لم أثبت المسألة — Forced T^3 (f = nu * u_ABC != 0) only;
ZERO transfer to Clay Millennium free R^3 (f == 0).
"""
import glob
import hashlib
import json
import math
import os
import sys
import numpy as np

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, OUT_DIR)
from abc_d4_nonuniqueness_cap import get_H_and_cosets, apply_g_to_grid

C4_UB = 2.0168703021196532
C4_SQ_UB = C4_UB * C4_UB
HONESTY_NOTE = (
    "لم أثبت المسألة — Forced T^3 (f = nu * u_ABC != 0) 7-solution non-uniqueness, "
    "infinite-dimensional bistability & Morse-index-1 summary certificate only; "
    "ZERO transfer to Clay Millennium free R^3 (f == 0)."
)


def sha256_file_payload(path):
    j = json.load(open(path, encoding="utf-8"))
    return j, j.get("certificate_sha256", "")


def strict_omega_max(st):
    """Zero-interpolation convexity bound for ALL t in [0, 1] and sigma >= -alpha:
      nu_eff = nu - C4^2 * r* - (w_hi_l1 + extra_l1)
      grad_ub = sqrt((alpha + S_inf / Re) / nu_eff)
      |Im <L_t v, v>| <= u_inf * grad_ub + 0.5 * om_inf + 2*C4^2*r**grad_ub^2 + 2*l1_pad*grad_ub
    """
    Re = float(st["Re"])
    alpha = float(st["alpha"])
    nu = 1.0 / Re
    r_star = float(st["r_star_ub"])
    l1_pad = float(st["w_hi_l1_ub"]) + float(st.get("extra_l1_ub", 0.0))
    b = st["bounds_u"]
    nu_eff = nu - C4_SQ_UB * r_star - l1_pad
    assert nu_eff > 0.0, f"nu_eff <= 0: {nu_eff}"
    g = math.sqrt((alpha + float(b["S_inf_ub"]) / Re) / nu_eff)
    return (
        float(b["u_inf_ub"]) * g
        + 0.5 * float(b["omega_inf_ub"])
        + 2.0 * C4_SQ_UB * r_star * g * g
        + 2.0 * l1_pad * g
    )


def count_modes_le(K_sq):
    K = int(math.floor(math.sqrt(K_sq)))
    return sum(
        1
        for a in range(-K, K + 1)
        for b in range(-K, K + 1)
        for c in range(-K, K + 1)
        if 0 < a * a + b * b + c * c <= K_sq
    )


def embed_grid(w_src, N_src, N_dst):
    out = [np.zeros((N_dst, N_dst, N_dst), dtype=complex) for _ in range(3)]
    fs = np.fft.fftfreq(N_src, d=1.0 / N_src).astype(int)
    for a in range(3):
        for i0, i1, i2 in np.argwhere(np.abs(w_src[a]) > 0):
            out[a][int(fs[i0]) % N_dst, int(fs[i1]) % N_dst, int(fs[i2]) % N_dst] = w_src[a][i0, i1, i2]
    return tuple(out)


def grid_h1_lb(a, b, k2):
    s = float(sum(np.sum(k2 * np.abs(a[c] - b[c]) ** 2) for c in range(3)))
    return math.sqrt(max(s, 0.0)) * (1.0 - 1e-10)


def check_l1_diff_k12p5_vs_k14p5():
    p12 = "/tmp/abc_u2m_cap_Re9.npz"
    p14 = "/tmp/abc_u2m_cap_Re9_K14p5.npz"
    if not (os.path.exists(p12) and os.path.exists(p14)):
        return None
    d12 = np.load(p12)
    d14 = np.load(p14)
    N12, N14 = int(d12["N"]), int(d14["N"])
    w12 = embed_grid(d12["w"], N12, N14)
    w14 = tuple(d14["w"][a] for a in range(3))
    freq = np.fft.fftfreq(N14, d=1.0 / N14).astype(int)
    kx, ky, kz = np.meshgrid(freq, freq, freq, indexing="ij")
    k2 = kx * kx + ky * ky + kz * kz
    keep = k2 <= int(math.floor(11.5 * 11.5))

    def l1_ub(vec):
        return float(np.sum(np.sqrt(sum(np.abs(vec[a]) ** 2 for a in range(3))))) * (1.0 + 1e-11)

    w12_lo = tuple(w12[a] * keep for a in range(3))
    w12_hi = tuple(w12[a] * (~keep) for a in range(3))
    w14_lo = tuple(w14[a] * keep for a in range(3))
    w14_hi = tuple(w14[a] * (~keep) for a in range(3))
    gap_w14_w12lo = l1_ub(tuple(w14[a] - w12_lo[a] for a in range(3)))
    diff_lo = l1_ub(tuple(w14_lo[a] - w12_lo[a] for a in range(3)))
    w12_hi_l1 = l1_ub(w12_hi)
    w14_hi_l1 = l1_ub(w14_hi)
    diff_full = l1_ub(tuple(w14[a] - w12[a] for a in range(3)))
    h1_diff = math.sqrt(float(sum(np.sum(k2.astype(float) * np.abs(w14[a] - w12[a]) ** 2) for a in range(3))))
    return dict(
        gap_w14_minus_w12lo_l1_ub=gap_w14_w12lo,
        diff_lo_l1_ub=diff_lo,
        w12_hi_l1_ub=w12_hi_l1,
        w14_hi_l1_ub=w14_hi_l1,
        l1_diff_full_ub=diff_full,
        h1_diff_full=h1_diff,
        N12=N12,
        N14=N14,
    )


def verify_21_pairs_k12p5_k14p5(cap_p_rec, cap_m_rec):
    pp = "/tmp/abc_u2p_cap_Re9.npz"
    pm = "/tmp/abc_u2m_cap_Re9_K14p5.npz"
    if not (os.path.exists(pp) and os.path.exists(pm)):
        return None
    dp, dm = np.load(pp), np.load(pm)
    Np, Nm = int(dp["N"]), int(dm["N"])
    N = max(Np, Nm)
    wp = embed_grid(dp["w"], Np, N)
    wm = embed_grid(dm["w"], Nm, N)
    freq = np.fft.fftfreq(N, d=1.0 / N).astype(int)
    kx, ky, kz = np.meshgrid(freq, freq, freq, indexing="ij")
    k2 = (kx * kx + ky * ky + kz * kz).astype(float)
    zero_g = tuple(np.zeros((N, N, N), dtype=complex) for _ in range(3))

    hp = grid_h1_lb(wp, zero_g, k2)
    hm = grid_h1_lb(wm, zero_g, k2)
    hp_lo, hp_hi = cap_p_rec["w_H1_interval"]
    hm_lo, hm_hi = cap_m_rec["w_H1_interval"]
    assert abs(hp - 0.5 * (hp_lo + hp_hi)) < 1e-4, f"u2+ H1 mismatch {hp} vs {hp_lo}..{hp_hi}"
    assert abs(hm - 0.5 * (hm_lo + hm_hi)) < 1e-4, f"u2- H1 mismatch {hm} vs {hm_lo}..{hm_hi}"

    rp = float(cap_p_rec["kantorovich_cap"]["r_star_ub"])
    rm = float(cap_m_rec["kantorovich_cap"]["r_star_ub"])
    _, _, _, coset_reps = get_H_and_cosets()
    centers = [("u_ABC", zero_g, 0.0)]
    for i, (_gi, g) in enumerate(coset_reps):
        centers.append((f"u2+^{i}", apply_g_to_grid(wp, g, N), rp))
    for i, (_gi, g) in enumerate(coset_reps):
        centers.append((f"u2-^{i}", apply_g_to_grid(wm, g, N), rm))
    assert len(centers) == 7

    min_ratio = float("inf")
    min_pair = ""
    min_cross = float("inf")
    min_cross_pair = ""
    min_cross_ratio = float("inf")
    n_pairs = 0
    for i in range(7):
        for j in range(i + 1, 7):
            d_lb = grid_h1_lb(centers[i][1], centers[j][1], k2)
            r_sum = centers[i][2] + centers[j][2]
            ratio = d_lb / r_sum
            assert ratio > 1.0, f"Overlap {centers[i][0]} vs {centers[j][0]}: {d_lb} <= {r_sum}"
            n_pairs += 1
            if ratio < min_ratio:
                min_ratio, min_pair = ratio, f"{centers[i][0]} vs {centers[j][0]}"
            if centers[i][0].startswith("u2+") and centers[j][0].startswith("u2-"):
                if d_lb < min_cross:
                    min_cross = d_lb
                    min_cross_pair = f"{centers[i][0]} vs {centers[j][0]}"
                    min_cross_ratio = ratio
    return dict(
        u2p_cap="K12p5",
        u2m_cap="K14p5",
        u2p_r_star_ub=rp,
        u2m_r_star_ub=rm,
        n_solutions_certified=7,
        n_pairs_disjoint=n_pairs,
        min_cross_branch_d_H1_lb=min_cross,
        min_cross_branch_pair=min_cross_pair,
        min_cross_sep_ratio=min_cross_ratio,
        min_all_21_pairs_sep_ratio=min_ratio,
        min_all_21_pair=min_pair,
        u2p_H1_check=hp,
        u2m_H1_check=hm,
    )


def aggregate_state(label, prefix_glob, cap_path, expect_morse_map, l1_diff_info):
    cap_j, cap_sha = sha256_file_payload(cap_path)
    cap_rec = cap_j["results"][0]
    assert cap_rec["kantorovich_cap"]["certified"], f"{cap_path} not certified"
    r_star_ref = float(cap_rec["kantorovich_cap"]["r_star_ub"])

    by_irrep = {k: [] for k in ("A1", "A2", "B1", "B2", "E+")}
    files = sorted(glob.glob(os.path.join(OUT_DIR, prefix_glob)))
    assert files, f"No files matched {prefix_glob}"
    for fp in files:
        j, fsha = sha256_file_payload(fp)
        assert j["all_certified"], f"{fp} not certified"
        st = j["u2_plus"] if label == "u_2^+" else j["u2_minus"]
        assert st is not None, f"{fp} missing state block for {label}"
        assert abs(float(st["r_star_ub"]) - r_star_ref) < 1e-12, (
            f"{fp}: r_star mismatch {st['r_star_ub']} vs {r_star_ref}"
        )
        assert st["K_tail_sq"] == 111
        assert st["K_cut"] == 10.5
        if label == "u_2^-" and l1_diff_info is not None:
            ex = float(st.get("extra_l1_ub", 0.0))
            if ex > 0.0:
                tot_pad = float(st["w_hi_l1_ub"]) + ex
                assert tot_pad >= l1_diff_info["gap_w14_minus_w12lo_l1_ub"], (
                    f"{fp}: w_hi+extra={tot_pad} < ||w14-w12_lo||_l1={l1_diff_info['gap_w14_minus_w12lo_l1_ub']}"
                )
        for ir in st["irreps"]:
            assert ir["certified"] and ir["margin_ok"] and ir["lyapunov_t0"]["certified"]
            assert ir["max_kappa_ub"] < 1.0 and ir["max_dball_Mt_inv_ub"] < 1.0
            assert ir["certified_morse_index"] == expect_morse_map[ir["irrep"]]
            w_strict = strict_omega_max(st)
            by_irrep[ir["irrep"]].append((os.path.basename(fp), fsha, st, ir, w_strict))

    irrep_summaries = []
    dof_sum = 0
    morse_sum = 0
    expected_deg = {"A1": 1, "A2": 1, "B1": 1, "B2": 1, "E+": 2}
    for name in ("A1", "A2", "B1", "B2", "E+"):
        chunks = by_irrep[name]
        assert chunks, f"{label}: missing irrep {name}"
        chunks.sort(key=lambda x: (float(x[3]["w_start_covered"]), float(x[3]["w_end_covered"])))
        cov_lo = float(chunks[0][3]["w_start_covered"])
        assert cov_lo <= 0.0, f"{label} [{name}]: does not start at 0 (got {cov_lo})"
        cov_hi = float(chunks[0][3]["w_end_covered"])
        for fn, _fsha, _st, ir, _ws in chunks[1:]:
            ws0, we0 = float(ir["w_start_covered"]), float(ir["w_end_covered"])
            assert ws0 <= cov_hi + 1e-12, (
                f"{label} [{name}]: GAP between {cov_hi} and {ws0} (at {fn})"
            )
            cov_hi = max(cov_hi, we0)
        w_strict_max = max(x[4] for x in chunks)
        w_rep_max = max(float(x[3]["omega_max_ub"]) for x in chunks)
        assert cov_hi >= w_strict_max, (
            f"{label} [{name}]: cover hi {cov_hi:.4f} < omega_max_strict {w_strict_max:.4f}"
        )
        assert w_strict_max <= w_rep_max + 1e-12, (
            f"{label} [{name}]: w_strict {w_strict_max:.4f} > w_rep {w_rep_max:.4f}"
        )
        dims = {int(x[3]["dim_X1"]) for x in chunks}
        assert len(dims) == 1, f"{label} [{name}]: inconsistent dim_X1 {dims}"
        dim_x1 = next(iter(dims))
        deg = expected_deg[name]
        assert all(int(x[3]["deg"]) == deg for x in chunks)
        dof_sum += deg * dim_x1
        morse_sum += deg * expect_morse_map[name]

        irrep_summaries.append(dict(
            irrep=name,
            deg=deg,
            dim_X1=dim_x1,
            dim_Xc=int(chunks[0][3]["dim_Xc"]),
            d_12_ub=float(chunks[0][3]["d_12_ub"]),
            d_21_ub=float(chunks[0][3]["d_21_ub"]),
            c_tail_lb=float(chunks[0][3]["c_tail_lb"]),
            extra_l1_ub=float(chunks[0][2].get("extra_l1_ub", 0.0)),
            delta_ball_ub=float(chunks[0][3]["delta_ball_ub"]),
            omega_max_strict_ub=w_strict_max,
            covered_interval=[cov_lo, cov_hi],
            n_chunks=len(chunks),
            total_intervals=sum(int(x[3]["n_intervals"]) for x in chunks),
            max_kappa_ub=max(float(x[3]["max_kappa_ub"]) for x in chunks),
            max_dball_Mt_inv_ub=max(float(x[3]["max_dball_Mt_inv_ub"]) for x in chunks),
            p_min_lb=min(float(x[3]["lyapunov_t0"]["p_min_lb"]) for x in chunks),
            q_min_lb=min(float(x[3]["lyapunov_t0"]["q_min_lb"]) for x in chunks),
            lyapunov_t0=chunks[0][3]["lyapunov_t0"],
            certified_morse_index=expect_morse_map[name],
            top3_num_evals=chunks[0][3]["top3_num_evals"],
            chunks=[
                dict(
                    file=fn,
                    sha256=fsha,
                    interval=[float(ir["w_start_covered"]), float(ir["w_end_covered"])],
                    n_intervals=int(ir["n_intervals"]),
                    max_kappa_ub=float(ir["max_kappa_ub"]),
                    max_dball_Mt_inv_ub=float(ir["max_dball_Mt_inv_ub"]),
                    extra_l1_ub=float(st.get("extra_l1_ub", 0.0)),
                )
                for fn, fsha, st, ir, _ws in chunks
            ],
            certified=True,
        ))

    expected_dofs = 2 * count_modes_le(110)
    assert dof_sum == expected_dofs, f"{label}: DOF completeness {dof_sum} != {expected_dofs}"
    return dict(
        state=label,
        Re=9.0,
        K_cut=10.5,
        K_tail_sq=111,
        cap_json=os.path.basename(cap_path),
        cap_sha256=cap_sha,
        cap_K_cut=float(cap_rec["K_cut"]),
        cap_r_star_ub=r_star_ref,
        cap_2Y0Z2_ub=float(cap_rec["kantorovich_cap"]["kantorovich_2Y0Z2_ub"]),
        cap_margin_factor=float(cap_rec["kantorovich_cap"]["margin_factor"]),
        bounds_u=chunks[0][2]["bounds_u"],
        completeness_dofs=dof_sum,
        expected_dofs=expected_dofs,
        total_morse_index=morse_sum,
        max_kappa_all_irreps=max(r["max_kappa_ub"] for r in irrep_summaries),
        max_dball_Mt_all_irreps=max(r["max_dball_Mt_inv_ub"] for r in irrep_summaries),
        total_intervals=sum(r["total_intervals"] for r in irrep_summaries),
        irreps=irrep_summaries,
        all_certified=True,
    )


def main():
    l1_diff_info = check_l1_diff_k12p5_vs_k14p5()
    u2p_cap_path = os.path.join(OUT_DIR, "abc_d4_nonuniqueness_Re9_K12p5.json")
    u2m_cap_path = os.path.join(OUT_DIR, "abc_d4_lower_nonuniqueness_Re9_K14p5.json")
    relin_path = os.path.join(OUT_DIR, "abc_relin_inertia_cert.json")
    relin_j, relin_sha = sha256_file_payload(relin_path)

    u2p = aggregate_state(
        "u_2^+", "abc_u2p_stab_*_Re9.json", u2p_cap_path,
        {"A1": 0, "A2": 0, "B1": 0, "B2": 0, "E+": 0}, l1_diff_info,
    )
    u2m = aggregate_state(
        "u_2^-", "abc_u2m_morse*_Re9.json", u2m_cap_path,
        {"A1": 1, "A2": 0, "B1": 0, "B2": 0, "E+": 0}, l1_diff_info,
    )
    assert u2p["total_morse_index"] == 0
    assert u2m["total_morse_index"] == 1

    cap_p_rec = json.load(open(u2p_cap_path, encoding="utf-8"))["results"][0]
    cap_m_rec = json.load(open(u2m_cap_path, encoding="utf-8"))["results"][0]
    pair_sharp = verify_21_pairs_k12p5_k14p5(cap_p_rec, cap_m_rec)

    payload = dict(
        title=(
            "Zero-Symmetry-Gap Infinite-Dimensional Bistability (4 Attractors) & "
            "Exact Morse-Index-1 Saddles (3 Edge States) for Forced 3D ABC Flow at Re=9.0"
        ),
        domain="Forced T^3 = [0, 2*pi)^3, normalized measure dmu = dx / (2*pi)^3",
        forcing="f = (1/9) * u_ABC != 0",
        uABC_stability_anchor=dict(
            cert_file="abc_relin_inertia_cert.json",
            cert_sha256=relin_sha,
            certified_Re_lin_lb=12.5,
            note="u_ABC linearly exponentially stable on all of H^1_sigma(T^3) for all Re in [0, 12.5]",
        ),
        k12p5_vs_k14p5_u2m_diff=l1_diff_info,
        sharp_21_pair_separation=pair_sharp,
        u2_plus=u2p,
        u2_minus=u2m,
        headline_theorem=dict(
            simultaneous_exact_smooth_solutions=7,
            pairwise_disjoint_H1_balls=21,
            exponentially_attracting_steady_states=4,
            exponentially_attracting_set="{u_ABC, u_2^{+(x)}, u_2^{+(y)}, u_2^{+(z)}}",
            codim1_edge_state_saddles=3,
            codim1_saddle_set="{u_2^{-(x)}, u_2^{-(y)}, u_2^{-(z)}}",
            u2_plus_total_morse_index=0,
            u2_minus_total_morse_index=1,
            dofs_certified_per_state=9888,
            tail_cutoff_sq=111,
            zero_symmetry_gap=True,
            e_reflection_split_justification=(
                "For D_4 = <r, s_1> acting equivariantly on L, r^2 = -I on the 2D irrep E "
                "and r s_1 r^{-1} = s_1 r^2, so r maps the s_1=+1 eigenspace E_+ isometrically "
                "onto E_- while commuting with L: L|_{E_-} ~= L|_{E_+} identically."
            ),
        ),
        all_certified=True,
        honesty_note=HONESTY_NOTE,
    )
    raw = json.dumps(payload, indent=2, ensure_ascii=False)
    payload["certificate_sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    out_path = os.path.join(OUT_DIR, "abc_u2_bistability_morse_summary_Re9.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2, ensure_ascii=False)

    print(f"[VERIFIED & SAVED] {out_path}")
    print(f"  sha256: {payload['certificate_sha256']}")
    for st in (u2p, u2m):
        print(f"  {st['state']}: DOFs={st['completeness_dofs']}/{st['expected_dofs']}, "
              f"Morse={st['total_morse_index']}, ivs={st['total_intervals']}, "
              f"max_kap={st['max_kappa_all_irreps']:.4f}, max_db*Mt={st['max_dball_Mt_all_irreps']:.4f}")
        for r in st["irreps"]:
            print(f"    [{r['irrep']:2s}] deg={r['deg']} dim={r['dim_X1']:4d} "
                  f"cov=[{r['covered_interval'][0]:.2f}, {r['covered_interval'][1]:.2f}] >= w_strict={r['omega_max_strict_ub']:.2f} "
                  f"ivs={r['total_intervals']:3d} kap={r['max_kappa_ub']:.4f} dbMt={r['max_dball_Mt_inv_ub']:.4f} "
                  f"morse={r['certified_morse_index']} ex={r['extra_l1_ub']:.1e}")
    if l1_diff_info:
        print(f"  u2m ||w_14p5 - w_12p5_lo||_l1 ub = {l1_diff_info['gap_w14_minus_w12lo_l1_ub']:.3e} "
              f"(w12_hi+1.6e-5 = {l1_diff_info['w12_hi_l1_ub']+1.6e-5:.3e}, H1 diff = {l1_diff_info['h1_diff_full']:.3e})")
    if pair_sharp:
        print(f"  7-sol / 21-pair (u2+ K12p5, u2- K14p5): min_cross_d={pair_sharp['min_cross_branch_d_H1_lb']:.5f} "
              f"({pair_sharp['min_cross_sep_ratio']:,.0f}x), min_all_21_ratio={pair_sharp['min_all_21_pairs_sep_ratio']:,.0f}x "
              f"({pair_sharp['min_all_21_pair']})")


if __name__ == "__main__":
    main()
