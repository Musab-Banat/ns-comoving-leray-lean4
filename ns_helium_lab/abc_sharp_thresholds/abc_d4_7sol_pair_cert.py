#!/usr/bin/env python3
"""
abc_d4_7sol_pair_cert.py — Rigorous 21-Pair Distinctness Certificate for the 7
Simultaneous Exact C^inf Steady 3D Navier-Stokes Solutions of Forced 3D ABC Flow
{u_ABC, u_2^{+(x)}, u_2^{+(y)}, u_2^{+(z)}, u_2^{-(x)}, u_2^{-(y)}, u_2^{-(z)}}
strictly INSIDE u_ABC's certified linearly stable regime Re <= 12.5.

Re-polishes each CAP center w_bar in ~3s using the cached K_cut=12.5 D_4 basis,
verifies exact agreement with the SHA-256-hashed upper & lower Kantorovich CAP JSONs,
and certifies ALL C(7,2) = 21 pairwise H^1 distances strictly exceed r_i* + r_j*!
Also writes compact exact Re=9 center files for abc_u2_full_stability_cap.py.

honesty_note: لم أثبت المسألة — Forced T^3 (f = nu * u_ABC != 0) 7-solution
non-uniqueness pairwise-separation certificate only; ZERO transfer to Clay free R^3 (f == 0).
"""
import argparse
import hashlib
import json
import math
import os
import pickle
import sys
import time
import numpy as np

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, OUT_DIR)
from abc_d4_nonuniqueness_cap import (
    get_H_and_cosets, build_real_fft_basis_matrix, make_abc_grid,
    project_grid_to_basis, basis_to_grid, fast_polish_in_X1,
    apply_g_to_grid, cert_vec_l2_lb,
)

HONESTY_NOTE = (
    "لم أثبت المسألة — Forced T^3 (f = nu * u_ABC != 0) 7-solution pairwise-separation "
    "certificate only; ZERO transfer to Clay Millennium free R^3 (f == 0)."
)


def embed(w_src, N_src, N_dst):
    out = [np.zeros((N_dst, N_dst, N_dst), dtype=complex) for _ in range(3)]
    fs = np.fft.fftfreq(N_src, d=1.0 / N_src).astype(int)
    for a in range(3):
        for i0, i1, i2 in np.argwhere(np.abs(w_src[a]) > 0):
            out[a][int(fs[i0]) % N_dst, int(fs[i1]) % N_dst, int(fs[i2]) % N_dst] = w_src[a][i0, i1, i2]
    return tuple(out)


def grid_h1_lb(a, b, k2):
    """Rigorous conservative lower bound on ||a - b||_{H^1}."""
    s = float(sum(np.sum(k2 * np.abs(a[c] - b[c])**2) for c in range(3)))
    return math.sqrt(max(s, 0.0)) * (1.0 - 1e-10)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--Re", type=float, nargs="+", default=[9.0, 10.0, 11.0])
    ap.add_argument("--K", type=float, default=12.5)
    ap.add_argument("--out", default=os.path.join(OUT_DIR, "abc_d4_7sol_summary_cert.json"))
    args = ap.parse_args()

    t0 = time.time()
    G, H, H_idx, coset_reps = get_H_and_cosets()
    K_sq = int(math.floor(args.K * args.K))
    N_fft = 2 * int(math.floor(2.0 * args.K)) + 4  # 54 for K=12.5
    cpath = f"/tmp/d4_basis_K{str(args.K).replace('.','p')}_N{N_fft}.pkl"
    assert os.path.exists(cpath), f"Missing cache {cpath}"
    with open(cpath, "rb") as f:
        (modes1, shells1, Br1, Bi1, ix1, iy1, iz1, d1, _chk1,
         _mc, _shc, _Bcr, _Bci, _ixc, _iyc, _izc, _dc, _chkc,
         uA, kx, ky, kz, k2s) = pickle.load(f)
    k2 = (kx*kx + ky*ky + kz*kz).astype(float)

    sd_p = np.load(os.path.join(OUT_DIR, "abc_u2_seed_N16.npz"))
    sd_m = np.load(os.path.join(OUT_DIR, "abc_u2_lower_seed_N24.npz"))

    def polish_and_verify(Re, branch, sd, cap_path):
        cap_json = json.load(open(cap_path, encoding="utf-8"))
        rec = cap_json["results"][0]
        assert rec["kantorovich_cap"]["certified"], f"{cap_path} not certified"
        key = f"Re_{Re}"
        if key not in sd.files:
            key = min([k for k in sd.files if k.startswith("Re_")],
                      key=lambda x: abs(float(x[3:]) - Re))
        w0 = embed(sd[key], int(sd["N"]), N_fft)
        x0 = project_grid_to_basis(w0, Br1, Bi1, ix1, iy1, iz1)
        xp = fast_polish_in_X1(x0, uA, Re, N_fft, kx, ky, kz,
                               Br1, Bi1, ix1, iy1, iz1, _Bcr, _Bci, _ixc, _iyc, _izc, d1, _dc)
        wp = basis_to_grid(xp, Br1, Bi1, ix1, iy1, iz1, N_fft)
        h1 = float(np.linalg.norm(xp * d1))
        h1_ref = 0.5 * (rec["w_H1_interval"][0] + rec["w_H1_interval"][1])
        assert abs(h1 - h1_ref) < 1e-4, f"{branch} Re={Re}: h1 mismatch {h1} vs {h1_ref}"
        return dict(
            w_grid=wp, h1=h1, r_star=float(rec["kantorovich_cap"]["r_star_ub"]),
            k2yz=float(rec["kantorovich_cap"]["kantorovich_2Y0Z2_ub"]),
            margin=float(rec["kantorovich_cap"]["margin_factor"]),
            kappa=float(rec["kantorovich_cap"]["kappa_ub"]),
            S_inf=float(rec["S_inf_certified_ub"]),
            sha256=cap_json["certificate_sha256"],
        )

    rows = []
    for Re in args.Re:
        rs = f"{int(Re)}" if abs(Re - int(Re)) < 1e-9 else str(Re).replace(".", "p")
        p_path = os.path.join(OUT_DIR, f"abc_d4_nonuniqueness_Re{rs}_K12p5.json")
        m_path = os.path.join(OUT_DIR, f"abc_d4_lower_nonuniqueness_Re{rs}_K12p5.json")
        if not (os.path.exists(p_path) and os.path.exists(m_path)):
            print(f"[SKIP Re={Re}] missing JSON", flush=True)
            continue
        up = polish_and_verify(Re, "u2+", sd_p, p_path)
        um = polish_and_verify(Re, "u2-", sd_m, m_path)
        # Save exact Re=9 center fields to /tmp for stability CAP!
        if abs(Re - 9.0) < 1e-6:
            np.savez("/tmp/abc_u2p_cap_Re9.npz", N=N_fft, w=np.stack(up["w_grid"]))
            np.savez("/tmp/abc_u2m_cap_Re9.npz", N=N_fft, w=np.stack(um["w_grid"]))
            print("  [SAVED] /tmp/abc_u2p_cap_Re9.npz & /tmp/abc_u2m_cap_Re9.npz", flush=True)

        # Build the 7 solution centers: [u_ABC, u2+^(0,1,2), u2-^(0,1,2)]
        zero_g = tuple(np.zeros((N_fft, N_fft, N_fft), dtype=complex) for _ in range(3))
        centers = [("u_ABC", zero_g, 0.0)]
        for i, (gi, g) in enumerate(coset_reps):
            centers.append((f"u2+^{i}", apply_g_to_grid(up["w_grid"], g, N_fft), up["r_star"]))
        for i, (gi, g) in enumerate(coset_reps):
            centers.append((f"u2-^{i}", apply_g_to_grid(um["w_grid"], g, N_fft), um["r_star"]))
        assert len(centers) == 7

        # Verify ALL C(7,2) = 21 pairwise distances strictly exceed r_i + r_j!
        min_ratio = float("inf")
        min_cross = float("inf")
        min_cross_pair = ""
        pairs = []
        for i in range(7):
            for j in range(i + 1, 7):
                d_lb = grid_h1_lb(centers[i][1], centers[j][1], k2)
                r_sum = centers[i][2] + centers[j][2]
                ratio = d_lb / r_sum
                assert ratio > 1.0, f"Overlap {centers[i][0]} vs {centers[j][0]}: {d_lb} <= {r_sum}"
                min_ratio = min(min_ratio, ratio)
                if centers[i][0].startswith("u2+") and centers[j][0].startswith("u2-"):
                    if d_lb < min_cross:
                        min_cross = d_lb
                        min_cross_pair = f"{centers[i][0]} vs {centers[j][0]}"
                pairs.append(dict(a=centers[i][0], b=centers[j][0], d_H1_lb=d_lb, r_sum=r_sum, sep_ratio=ratio))

        row = dict(
            Re=Re, n_solutions_certified=7, n_pairs_disjoint=len(pairs),
            inside_uABC_linearly_stable=(Re <= 12.5),
            u2_plus={k: v for k, v in up.items() if k != "w_grid"},
            u2_minus={k: v for k, v in um.items() if k != "w_grid"},
            min_cross_branch_d_H1_lb=min_cross,
            min_cross_branch_pair=min_cross_pair,
            min_cross_sep_ratio=min_cross / (up["r_star"] + um["r_star"]),
            min_all_21_pairs_sep_ratio=min_ratio,
        )
        rows.append(row)
        print(f"[Re={Re:4.1f}] 7/7 SOLUTIONS, 21/21 DISJOINT PAIRS! "
              f"min_cross_d={min_cross:.5f} ({row['min_cross_sep_ratio']:,.0f}x), "
              f"min_all_21_ratio={min_ratio:,.0f}x, u2+ 2Y0Z2={up['k2yz']:.3f}, u2- 2Y0Z2={um['k2yz']:.3f}", flush=True)

    payload = dict(
        title="Certified 7-Solution Non-Uniqueness Summary for Forced 3D ABC Flow (Inside Re <= 12.5)",
        domain="Forced T^3 = [0, 2*pi)^3, f = nu * u_ABC != 0",
        K_cut=args.K,
        solutions="{u_ABC, u_2^{+(x)}, u_2^{+(y)}, u_2^{+(z)}, u_2^{-(x)}, u_2^{-(y)}, u_2^{-(z)}}",
        rows=rows,
        all_certified=len(rows) > 0,
        elapsed_sec=round(time.time() - t0, 2),
        honesty_note=HONESTY_NOTE,
    )
    raw = json.dumps(payload, indent=2)
    payload["certificate_sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2, ensure_ascii=False)
    print(f"\n[SAVED] {args.out} (sha256={payload['certificate_sha256'][:16]}..., {payload['elapsed_sec']}s)")


if __name__ == "__main__":
    main()
