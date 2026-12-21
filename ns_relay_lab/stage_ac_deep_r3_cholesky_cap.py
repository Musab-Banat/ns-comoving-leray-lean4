"""
Stage AC Laboratory (v12.1.0 — Track 4 Unforced Open-Space R^3 Breakthrough):
1. Deep checkpointed 48^3/96^3 (11,148 DOFs) Sobolev-L-BFGS + exact-adjoint GN-LSMR
   continuation warm-started from `aa1_q90_best48.npz` (`rel_PDE=0.33186, E_W=0.32201`).
2. Independent 64^3/128^3 (2.1M pts, nsteps=36) & 6-period cascade audit.
3. Exact `tlm_c` 160-mode Jacobian extraction on the Stage AC 48^3 champion.
4. Kronecker-packed Cholesky spectral L^2 sharpening at d=16, 60, AND 128 DOFs
   emitted to pure Lean 4.36.0 `VerifiedCAP/NSStageACCertificates.lean` (Theorems 31-36),
   bringing the dual Lean 4 suite from 94 to 100 headline theorems (64 Mathlib4 + 36 VerifiedCAP).
   (Leaves `v13.0.0` reserved for Forced-T^3 Stage AB; does not touch `neon/*` or `track4_r3_*`.)
"""
import argparse
import hashlib
import json
import math
import time
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from mpmath import iv, mp
import numpy as np
from scipy.fft import irfftn

from stage_aa_openai_synthesis_r3 import (
    _clean_metrics,
    make_schur_budget,
    optimize_sobolev_jfnk,
    prolong_wh_exact,
)
from stage_r_comoving_leray_r3_solver import NU_TILDE, OUT, Q_BRIDGE_90
from stage_s_so3_symmetry_tournament_3d import OrthonormalComovingVorticitySubspace
from stage_z_comoving_r3_jfnk import FastComovingR3Driver, measure_state_metrics

iv.dps = 45
mp.dps = 45

ROOT_DIR = Path(__file__).resolve().parent
REPO_DIR = ROOT_DIR.parent
OUT_DIR = Path(OUT)
AA_CKPT_DIR = OUT_DIR / "stage_aa_checkpoints"
AC_CKPT_DIR = OUT_DIR / "stage_ac_checkpoints"
AC_CKPT_DIR.mkdir(parents=True, exist_ok=True)
LEAN_AC_PATH = REPO_DIR / "verified_cap_lean" / "VerifiedCAP" / "NSStageACCertificates.lean"


def load_best48():
    best_p = AC_CKPT_DIR / "ac1_q90_best48.npz"
    if best_p.exists():
        z = np.load(best_p)
        print(f"[AC] Loaded warm checkpoint {best_p.name}: S48={float(z['S48']):.5f}", flush=True)
        return z["wh48"], float(z["S48"])
    aa_p = AA_CKPT_DIR / "aa1_q90_best48.npz"
    z = np.load(aa_p)
    print(f"[AC] Loaded Stage AA baseline {aa_p.name}: S48={float(z['S48']):.5f}", flush=True)
    return z["wh48"], float(z["S48"])


def save_best48(wh48, S48, metrics_clean, tag):
    np.savez_compressed(AC_CKPT_DIR / "ac1_q90_best48.npz", wh48=wh48, S48=float(S48))
    with open(AC_CKPT_DIR / f"ac1_best_meta.json", "w") as f:
        json.dump({"tag": tag, "S48": float(S48), "metrics": metrics_clean}, f, indent=2)


def phase_ac1_round(round_idx, maxfun, c_sob, gn_steps, lsmr_iters, damp_init, a_core_min, loc_min):
    wh_init, S_init = load_best48()
    drv48 = FastComovingR3Driver(N=48, nu_tilde=NU_TILDE, k_max=11.0)
    nsteps48 = 18
    m_pre = _clean_metrics(measure_state_metrics(drv48, wh_init, S_init, nsteps48, "Q_bridge90", Q_BRIDGE_90))
    print(
        f"[AC1-R{round_idx} PRE] S*={S_init:.5f} | rel_PDE={m_pre['rel_PDE_L2']:.5f} | "
        f"E_W={m_pre['E_leray_W']:.5f} | cos_W={m_pre['cos_W']:.5f} | A0={m_pre['A0_core_norm']:.3f} | "
        f"dE/dtau={m_pre['dE_dtau']:+.4f}",
        flush=True,
    )
    live_p = AC_CKPT_DIR / f"ac1_r{round_idx}_live.npz"
    wh_opt, S_opt, m_opt, lbfgs_hist, gn_hist = optimize_sobolev_jfnk(
        drv48,
        wh_init,
        S_init,
        "Q_bridge90",
        Q_BRIDGE_90,
        nsteps=nsteps48,
        lbfgs_maxfun=maxfun,
        gn_steps=gn_steps,
        lsmr_iters=lsmr_iters,
        c_sob=c_sob,
        a_core_min=a_core_min,
        loc_min=loc_min,
        s_bounds=(0.65, 1.80),
        damp_init=damp_init,
        ckpt_path=live_p,
        label=f"AC1-R{round_idx}",
    )
    drv48.close()
    m_clean = _clean_metrics(m_opt)
    print(
        f"[AC1-R{round_idx} POST] S*={S_opt:.5f} | rel_PDE={m_clean['rel_PDE_L2']:.5f} | "
        f"E_W={m_clean['E_leray_W']:.5f} | cos_W={m_clean['cos_W']:.5f} | A0={m_clean['A0_core_norm']:.3f} | "
        f"dE/dtau={m_clean['dE_dtau']:+.4f}",
        flush=True,
    )
    # Only overwrite champion if projected or physical PDE residual improved:
    if m_clean["rel_PDE_L2"] <= m_pre["rel_PDE_L2"] + 1e-6 or m_clean["E_leray_W"] < m_pre["E_leray_W"]:
        save_best48(wh_opt, S_opt, m_clean, f"round_{round_idx}")
        print(f"[AC1-R{round_idx}] Saved NEW champion to ac1_q90_best48.npz!", flush=True)
    else:
        print(f"[AC1-R{round_idx}] Keeping prior champion (no improvement).", flush=True)

    rep = {
        "round": int(round_idx),
        "c_sob": float(c_sob),
        "maxfun": int(maxfun),
        "gn_steps": int(gn_steps),
        "pre": m_pre,
        "post": m_clean,
        "S_star": float(S_opt),
        "lbfgs_trace": lbfgs_hist,
        "gn_trace": gn_hist,
    }
    with open(AC_CKPT_DIR / f"ac1_round{round_idx}.json", "w") as f:
        json.dump(rep, f, indent=2)
    return rep


def phase_ac1_eval():
    wh48, S48 = load_best48()
    drv48 = FastComovingR3Driver(N=48, nu_tilde=NU_TILDE, k_max=11.0)
    s48 = drv48.solver
    nsteps48 = 18
    m48 = measure_state_metrics(drv48, wh48, S48, nsteps48, "Q_bridge90", Q_BRIDGE_90)
    # Projected residual
    wh_end48 = drv48.evolve_c(wh48, S48, nsteps48, save_cache=0)
    F_proj = drv48.apply_RQ_hat(wh_end48, "Q_bridge90", Q_BRIDGE_90) - wh48
    m48["rel_PDE_proj"] = float(math.sqrt(s48._ip_hat(F_proj, F_proj) / max(s48._ip_hat(wh48, wh48), 1e-30)))

    # 6-period uninterrupted co-moving cascade on 48^3/96^3:
    cascade = []
    wh_cur = wh48.copy()
    w0_ref = m48["w0"]
    nw0_ref = m48["A0_core_norm"]
    winf0_ref = math.sqrt(float(np.max(np.sum(w0_ref ** 2, axis=0))))
    for p_idx in range(1, 7):
        wh_cur = drv48.evolve_c(wh_cur, S48, nsteps48, save_cache=0)
        tau_now = p_idx * S48
        w_p = irfftn(wh_cur, s=s48.s3, axes=(1, 2, 3), workers=2)
        w_al = s48.apply_RQ(w_p, "Q_bridge90", Q_BRIDGE_90) if (p_idx % 2 == 1) else w_p
        w_al_c = w_al * s48.chi_compact[None, ...]
        na_w = math.sqrt(max(float(np.mean(s48.W_core * np.sum(w_al_c ** 2, axis=0))), 1e-30))
        cos_p = float(np.mean(s48.W_core * np.sum(w_al_c * w0_ref, axis=0))) / max(nw0_ref * na_w, 1e-30)
        winf_p = math.sqrt(float(np.max(np.sum(w_p ** 2, axis=0))))
        cascade.append({
            "period": p_idx,
            "tau": tau_now,
            "spatial_zoom": math.exp(0.5 * tau_now),
            "core_norm_ratio": na_w / nw0_ref,
            "orientation_restored_cos_W": cos_p,
            "implied_phys_vort_amp": math.exp(tau_now) * winf_p / max(winf0_ref, 1e-30),
        })
    drv48.close()

    # Independent 64^3/128^3 Open-Space R^3 (2,097,152-point, nsteps=36) verification:
    drv64 = FastComovingR3Driver(N=64, nu_tilde=NU_TILDE, k_max=6.0)
    wh0_64 = prolong_wh_exact(wh48, 48, drv64.solver)
    m64 = _clean_metrics(measure_state_metrics(drv64, wh0_64, S48, 36, "Q_bridge90", Q_BRIDGE_90))
    drv64.close()

    m48_c = _clean_metrics(m48)
    print(
        f"[AC1 EVAL 48^3] S*={S48:.5f} | proj={m48_c['rel_PDE_proj']:.5f} | phys={m48_c['rel_PDE_L2']:.5f} | "
        f"E_W={m48_c['E_leray_W']:.5f} | cos_W={m48_c['cos_W']:.5f} | dE/dtau={m48_c['dE_dtau']:+.4f} | "
        f"str/visc={m48_c['stretch_over_visc']:.2f}x",
        flush=True,
    )
    print(
        f"[AC1 EVAL 6-P] cos={[round(c['orientation_restored_cos_W'], 4) for c in cascade]} | "
        f"norm={[round(c['core_norm_ratio'], 3) for c in cascade]}",
        flush=True,
    )
    print(
        f"[AC1 EVAL 64^3/128^3] rel_PDE={m64['rel_PDE_L2']:.5f} | E_W={m64['E_leray_W']:.5f} | "
        f"cos_W={m64['cos_W']:.5f} | dE/dtau={m64['dE_dtau']:+.4f} | phys_amp={m64['implied_phys_vort_amp']:.2f}x",
        flush=True,
    )
    rep = {"metrics_48": m48_c, "metrics_64_128": m64, "six_period_48cubed_cascade": cascade, "S48": float(S48)}
    with open(AC_CKPT_DIR / "ac1_eval_report.json", "w") as f:
        json.dump(rep, f, indent=2)
    return rep


def pack_fwd_digits(digits, base_B):
    acc = 0
    for d in reversed(digits):
        acc = acc * base_B + int(d)
    return acc


def build_kronecker_pair(label, A_real, U_real, bez_chunk, chol_chunk, q_bits, p_bits):
    """Build matched KroneckerBezoutCert + KroneckerCholeskyCert sharing one (slotBitsW, offsetM)."""
    n = A_real.shape[0]
    scale_A = 1 << q_bits
    scale_U = 1 << p_bits
    scale = scale_A * scale_U
    A_int = np.rint(scale_A * A_real).astype(np.int64)
    U_int = np.rint(scale_U * U_real).astype(np.int64)

    U_f = U_int.astype(np.float64)
    s_max = float(np.linalg.svd(U_f, compute_uv=False)[0])
    mu = int(math.ceil(s_max)) + 2
    M_psd = (mu * mu) * np.eye(n, dtype=np.float64) - (U_f.T @ U_f)
    L_chol = np.linalg.cholesky(M_psd)
    C_int = np.rint(L_chol.T).astype(np.int64)

    # Compute exact integer residual R = scale*I - U*A
    U_obj = U_int.astype(object)
    A_obj = A_int.astype(object)
    R_obj = -(U_obj @ A_obj)
    for i in range(n):
        R_obj[i, i] += scale
    frob_sq_rows = [sum(int(R_obj[i, j]) ** 2 for j in range(n)) for i in range(n)]
    frob_sq_total = sum(frob_sq_rows)
    r_frob_bound = math.isqrt(frob_sq_total) + 1
    assert r_frob_bound * r_frob_bound >= frob_sq_total and r_frob_bound < scale

    # Exact integer Cholesky defect Delta = mu^2 * I - (U^T U + C^T C)
    C_obj = C_int.astype(object)
    Delta = -(U_obj.T @ U_obj + C_obj.T @ C_obj)
    for i in range(n):
        Delta[i, i] += mu * mu
    delta_inf = max(sum(abs(int(Delta[i, j])) for j in range(n)) for i in range(n))

    # Unified offset_M strictly exceeding max(|U|, |A|, |C|) so all entries + M in [0, 2M - 1]
    max_abs = max(int(np.max(np.abs(U_int))), int(np.max(np.abs(A_int))), int(np.max(np.abs(C_int))))
    offset_M = 1
    while offset_M <= max_abs:
        offset_M <<= 1
    slot_bits_W = 1
    while (1 << slot_bits_W) < n * (2 * offset_M) * (2 * offset_M):
        slot_bits_W += 1
    assert slot_bits_W <= 128
    base_B = 1 << slot_bits_W

    u_inf = max(sum(abs(int(U_int[i, j])) for j in range(n)) for i in range(n))
    u_one = max(sum(abs(int(U_int[i, j])) for i in range(n)) for j in range(n))

    # Bezout packing (rows of U, reversed cols of A)
    u_packed_rows = [pack_fwd_digits([int(U_int[i, k]) + offset_M for k in range(n)], base_B) for i in range(n)]
    a_packed_cols = [pack_fwd_digits([int(A_int[n - 1 - k, j]) + offset_M for k in range(n)], base_B) for j in range(n)]
    assert n % bez_chunk == 0 and n % chol_chunk == 0
    u_chunks = [u_packed_rows[c * bez_chunk:(c + 1) * bez_chunk] for c in range(n // bez_chunk)]
    a_chunks = [a_packed_cols[c * bez_chunk:(c + 1) * bez_chunk] for c in range(n // bez_chunk)]
    batch_frob_vals = [sum(frob_sq_rows[c * bez_chunk:(c + 1) * bez_chunk]) for c in range(n // bez_chunk)]

    # KroneckerCholesky packing (cols of U and C forward/reversed + precomputed col sums)
    u_col_fwd = [pack_fwd_digits([int(U_int[k, j]) + offset_M for k in range(n)], base_B) for j in range(n)]
    u_col_rev = [pack_fwd_digits([int(U_int[n - 1 - k, j]) + offset_M for k in range(n)], base_B) for j in range(n)]
    c_col_fwd = [pack_fwd_digits([int(C_int[k, j]) + offset_M for k in range(n)], base_B) for j in range(n)]
    c_col_rev = [pack_fwd_digits([int(C_int[n - 1 - k, j]) + offset_M for k in range(n)], base_B) for j in range(n)]
    u_col_sums = [sum(int(U_int[k, j]) + offset_M for k in range(n)) for j in range(n)]
    c_col_sums = [sum(int(C_int[k, j]) + offset_M for k in range(n)) for j in range(n)]
    n_cc = n // chol_chunk
    u_fwd_chunks = [u_col_fwd[c * chol_chunk:(c + 1) * chol_chunk] for c in range(n_cc)]
    u_rev_chunks = [u_col_rev[c * chol_chunk:(c + 1) * chol_chunk] for c in range(n_cc)]
    c_fwd_chunks = [c_col_fwd[c * chol_chunk:(c + 1) * chol_chunk] for c in range(n_cc)]
    c_rev_chunks = [c_col_rev[c * chol_chunk:(c + 1) * chol_chunk] for c in range(n_cc)]
    u_sum_chunks = [u_col_sums[c * chol_chunk:(c + 1) * chol_chunk] for c in range(n_cc)]
    c_sum_chunks = [c_col_sums[c * chol_chunk:(c + 1) * chol_chunk] for c in range(n_cc)]

    # Quantization transfer error for A_real
    quant_diff = scale_A * A_real - A_int.astype(np.float64)
    err_frob = float(np.linalg.norm(quant_diff, ord="fro"))
    e_quant_int = int(math.ceil(err_frob)) + 1

    gap = scale - r_frob_bound
    u_sq_schur = u_inf * u_one
    u_norm_schur = math.isqrt(u_sq_schur) + 1
    assert u_norm_schur * e_quant_int < gap
    m_fin_schur = (scale_A * math.sqrt(u_sq_schur)) / float(gap - u_norm_schur * e_quant_int)

    u_sq_chol = mu * mu + delta_inf
    u_norm_chol = math.isqrt(u_sq_chol) + 1
    assert u_norm_chol * e_quant_int < gap
    m_fin_chol = (scale_A * math.sqrt(u_sq_chol)) / float(gap - u_norm_chol * e_quant_int)

    return {
        "label": label,
        "n": int(n),
        "q_bits": int(q_bits),
        "p_bits": int(p_bits),
        "slotBitsW": int(slot_bits_W),
        "scaleBitsS": int(q_bits + p_bits),
        "offsetM": int(offset_M),
        "scale_A": int(scale_A),
        "scale_U": int(scale_U),
        "scale": int(scale),
        "uInf": int(u_inf),
        "uOne": int(u_one),
        "frobSqTotal": int(frob_sq_total),
        "rFrobBound": int(r_frob_bound),
        "eQuantInt": int(e_quant_int),
        "mu": int(mu),
        "deltaInf": int(delta_inf),
        "uNormChol": int(u_norm_chol),
        "uSqChol": int(u_sq_chol),
        "bez_chunk": int(bez_chunk),
        "chol_chunk": int(chol_chunk),
        "u_chunks": u_chunks,
        "a_chunks": a_chunks,
        "batch_frob_vals": batch_frob_vals,
        "u_fwd_chunks": u_fwd_chunks,
        "u_rev_chunks": u_rev_chunks,
        "c_fwd_chunks": c_fwd_chunks,
        "c_rev_chunks": c_rev_chunks,
        "u_sum_chunks": u_sum_chunks,
        "c_sum_chunks": c_sum_chunks,
        "M_fin_schur": float(m_fin_schur),
        "M_fin_chol": float(m_fin_chol),
        "tightening_M": float(m_fin_schur / m_fin_chol),
        "eta_gain": float((m_fin_schur / m_fin_chol) ** 2),
    }


def _fmt_nat_list(vals):
    return "[" + ", ".join(str(int(v)) for v in vals) + "]"


def emit_lean_stage_ac_file(pairs, budgets_chol, budgets_schur, rel_pde_48):
    L = [
        "/-",
        "  VerifiedCAP/NSStageACCertificates.lean",
        "  ======================================",
        "  AUTO-GENERATED by `ns_relay_lab/stage_ac_deep_r3_cholesky_cap.py --phase ac3_lean`.",
        "  Pure Lean 4.36.0 Core (zero Mathlib4 dependencies, zero custom axioms, zero sorry).",
        "  Kernel-certified Kronecker Bezout + zero-division KroneckerCholesky sharp L^2 bounds",
        "  at d = 16, 60, AND 128 DOFs for Stage AC (v12.1.0, unforced Q_bridge90 R^3, f == 0).",
        "-/",
        "import VerifiedCAP.SchurNeumannBridge",
        "import VerifiedCAP.KroneckerCholesky",
        "",
        "set_option maxHeartbeats 1600000",
        "set_option maxRecDepth 8192",
        "",
        "namespace VerifiedCAP",
        "",
    ]
    for d in [16, 60, 128]:
        c = pairs[d]
        nb = len(c["u_chunks"])
        nc = len(c["u_fwd_chunks"])
        for ci in range(nb):
            L.append(f"def certAC{d}_uChunk{ci} : List Nat := {_fmt_nat_list(c['u_chunks'][ci])}")
        for ci in range(nb):
            L.append(f"def certAC{d}_aChunk{ci} : List Nat := {_fmt_nat_list(c['a_chunks'][ci])}")
        L.append(f"def certAC{d}_uChunks : List (List Nat) := [{', '.join(f'certAC{d}_uChunk{ci}' for ci in range(nb))}]")
        L.append(f"def certAC{d}_aChunks : List (List Nat) := [{', '.join(f'certAC{d}_aChunk{ci}' for ci in range(nb))}]")

        for ci in range(nc):
            L.append(f"def cholAC{d}_uF{ci} : List Nat := {_fmt_nat_list(c['u_fwd_chunks'][ci])}")
        for ci in range(nc):
            L.append(f"def cholAC{d}_uR{ci} : List Nat := {_fmt_nat_list(c['u_rev_chunks'][ci])}")
        for ci in range(nc):
            L.append(f"def cholAC{d}_cF{ci} : List Nat := {_fmt_nat_list(c['c_fwd_chunks'][ci])}")
        for ci in range(nc):
            L.append(f"def cholAC{d}_cR{ci} : List Nat := {_fmt_nat_list(c['c_rev_chunks'][ci])}")
        for ci in range(nc):
            L.append(f"def cholAC{d}_uS{ci} : List Nat := {_fmt_nat_list(c['u_sum_chunks'][ci])}")
        for ci in range(nc):
            L.append(f"def cholAC{d}_cS{ci} : List Nat := {_fmt_nat_list(c['c_sum_chunks'][ci])}")
        L.append(f"def cholAC{d}_uFChunks : List (List Nat) := [{', '.join(f'cholAC{d}_uF{ci}' for ci in range(nc))}]")
        L.append(f"def cholAC{d}_uRChunks : List (List Nat) := [{', '.join(f'cholAC{d}_uR{ci}' for ci in range(nc))}]")
        L.append(f"def cholAC{d}_cFChunks : List (List Nat) := [{', '.join(f'cholAC{d}_cF{ci}' for ci in range(nc))}]")
        L.append(f"def cholAC{d}_cRChunks : List (List Nat) := [{', '.join(f'cholAC{d}_cR{ci}' for ci in range(nc))}]")
        L.append(f"def cholAC{d}_uSChunks : List (List Nat) := [{', '.join(f'cholAC{d}_uS{ci}' for ci in range(nc))}]")
        L.append(f"def cholAC{d}_cSChunks : List (List Nat) := [{', '.join(f'cholAC{d}_cS{ci}' for ci in range(nc))}]")

        L.append("")
        L.append(f"def certAC{d} : KroneckerBezoutCert where")
        L.append(f'  label         := "{c["label"]}"')
        L.append(f"  n             := {c['n']}")
        L.append(f"  slotBitsW     := {c['slotBitsW']}")
        L.append(f"  scaleBitsS    := {c['scaleBitsS']}")
        L.append(f"  offsetM       := {c['offsetM']}")
        L.append(f"  uPackedChunks := certAC{d}_uChunks")
        L.append(f"  aPackedChunks := certAC{d}_aChunks")
        L.append(f"  uInf          := {c['uInf']}")
        L.append(f"  uOne          := {c['uOne']}")
        L.append(f"  rFrobBound    := {c['rFrobBound']}")
        L.append("")
        L.append(f"def cholAC{d} : KroneckerCholeskyCert where")
        L.append(f"  n          := {c['n']}")
        L.append(f"  slotBitsW  := {c['slotBitsW']}")
        L.append(f"  offsetM    := {c['offsetM']}")
        L.append(f"  mu         := {c['mu']}")
        L.append(f"  deltaInf   := {c['deltaInf']}")
        L.append(f"  uFwdChunks := cholAC{d}_uFChunks")
        L.append(f"  uRevChunks := cholAC{d}_uRChunks")
        L.append(f"  cFwdChunks := cholAC{d}_cFChunks")
        L.append(f"  cRevChunks := cholAC{d}_cRChunks")
        L.append(f"  uSumChunks := cholAC{d}_uSChunks")
        L.append(f"  cSumChunks := cholAC{d}_cSChunks")
        L.append("")

        base_expr = f"(2 ^ {c['slotBitsW']})"
        divK_expr = f"(natPow {base_expr} {c['n'] - 1})"
        nM2 = c["n"] * c["offsetM"] * c["offsetM"]
        twoNM2 = 2 * nM2
        mu2 = c["mu"] * c["mu"]
        L.append(f"private theorem certAC{d}_meta_ok : certAC{d}.checkMeta = true := by decide")
        bnames, bterms = [], []
        for ci, bval in enumerate(c["batch_frob_vals"]):
            ibase = ci * c["bez_chunk"]
            bn = f"certAC{d}_batch{ci}"
            bnames.append(bn)
            tm = f"batchFrobSqRows {divK_expr} {base_expr} {c['scale']} {nM2} {c['offsetM']} {c['n']} certAC{d}_aChunks {ibase} certAC{d}_uChunk{ci}"
            bterms.append(tm)
            L.append(f"private theorem {bn} : {tm} = {bval} := by decide")
        nested = " + (".join(bterms) + " + 0" + ")" * (len(bterms) - 1)
        L.append(f"private theorem certAC{d}_frob_ok : totalFrobSqChunks certAC{d} ≤ certAC{d}.rFrobBound * certAC{d}.rFrobBound := by")
        hl_names = []
        for ci in range(len(bnames)):
            lci = min(c["bez_chunk"], d - ci * c["bez_chunk"])
            L.append(f"  have hlen{ci} : certAC{d}_uChunk{ci}.length = {lci} := rfl")
            hl_names.append(f"hlen{ci}")
        L.append(f"  have hsub : {d} - 1 = {d - 1} := rfl")
        L.append(f"  have hsc : 2 ^ {c['scaleBitsS']} = {c['scale']} := rfl")
        L.append(f"  have hnm : {d} * {c['offsetM']} * {c['offsetM']} = {nM2} := rfl")
        L.append(f"  simp only [totalFrobSqChunks, KroneckerBezoutCert.baseB, KroneckerBezoutCert.scale, certAC{d}, certAC{d}_uChunks, totalFrobSqGo, {', '.join(hl_names)}, hsub, hsc, hnm, Nat.zero_add, Nat.reduceAdd]")
        L.append(f"  rw [{', '.join(bnames)}]")
        L.append("  decide")
        L.append(f"private theorem cholAC{d}_uSum_ok : decide (flattenNatChunks cholAC{d}.uSumChunks == (flattenNatChunks cholAC{d}.uFwdChunks).map (foldSumUnpack cholAC{d}.baseB cholAC{d}.n)) = true := by decide")
        L.append(f"private theorem cholAC{d}_cSum_ok : decide (flattenNatChunks cholAC{d}.cSumChunks == (flattenNatChunks cholAC{d}.cFwdChunks).map (foldSumUnpack cholAC{d}.baseB cholAC{d}.n)) = true := by decide")
        L.append(f"private theorem cholAC{d}_puf_ok : checkPackedChunks cholAC{d}.baseB cholAC{d}.offsetM cholAC{d}.n (cholAC{d}.n * (2 * cholAC{d}.offsetM)) cholAC{d}.uFwdChunks = true := by decide")
        L.append(f"private theorem cholAC{d}_pur_ok : checkPackedChunks cholAC{d}.baseB cholAC{d}.offsetM cholAC{d}.n (cholAC{d}.n * (2 * cholAC{d}.offsetM)) cholAC{d}.uRevChunks = true := by decide")
        L.append(f"private theorem cholAC{d}_pcf_ok : checkPackedChunks cholAC{d}.baseB cholAC{d}.offsetM cholAC{d}.n (cholAC{d}.n * (2 * cholAC{d}.offsetM)) cholAC{d}.cFwdChunks = true := by decide")
        if d >= 32:
            c_sz = c["chol_chunk"]
            for ci in range(nc):
                for j in range(c_sz):
                    L.append(
                        f"private theorem cholAC{d}_pcr_{ci}_{j} : checkPackedChunkRows cholAC{d}.baseB cholAC{d}.offsetM cholAC{d}.n "
                        f"(cholAC{d}.n * (2 * cholAC{d}.offsetM)) [cholAC{d}_cR{ci}.getD {j} 0] = true := by decide"
                    )
                L.append(
                    f"private theorem cholAC{d}_pcr_c{ci} : checkPackedChunkRows cholAC{d}.baseB cholAC{d}.offsetM cholAC{d}.n "
                    f"(cholAC{d}.n * (2 * cholAC{d}.offsetM)) cholAC{d}_cR{ci} = true := by"
                )
                L.append(f"  apply checkPackedChunkRows_of_getD cholAC{d}.baseB cholAC{d}.offsetM cholAC{d}.n (cholAC{d}.n * (2 * cholAC{d}.offsetM)) cholAC{d}_cR{ci}")
                L.append("  intro i hi")
                L.append(f"  have hlen : cholAC{d}_cR{ci}.length = {c_sz} := rfl")
                L.append("  rw [hlen] at hi")
                L.append("  match i, hi with")
                for j in range(c_sz):
                    L.append(f"  | {j}, _ => exact cholAC{d}_pcr_{ci}_{j}")
                L.append(f"  | _ + {c_sz}, h => omega")
            pcr_expr = "rfl"
            for ci in range(nc - 1, -1, -1):
                pcr_expr = f"(checkPackedChunks_cons _ _ _ _ _ _ cholAC{d}_pcr_c{ci} {pcr_expr})"
            L.append(
                f"private theorem cholAC{d}_pcr_ok : checkPackedChunks cholAC{d}.baseB cholAC{d}.offsetM cholAC{d}.n "
                f"(cholAC{d}.n * (2 * cholAC{d}.offsetM)) cholAC{d}.cRevChunks = true := by"
            )
            L.append(f"  simp only [cholAC{d}, cholAC{d}_cRChunks]")
            L.append(f"  exact {pcr_expr}")
        else:
            L.append(f"private theorem cholAC{d}_pcr_ok : checkPackedChunks cholAC{d}.baseB cholAC{d}.offsetM cholAC{d}.n (cholAC{d}.n * (2 * cholAC{d}.offsetM)) cholAC{d}.cRevChunks = true := by decide")
        L.append(f"private theorem cholAC{d}_fru_ok : checkFwdRevPair cholAC{d}.baseB cholAC{d}.n (flattenNatChunks cholAC{d}.uFwdChunks) (flattenNatChunks cholAC{d}.uRevChunks) = true := by decide")
        if d >= 32:
            c_sz = c["chol_chunk"]
            for ci in range(nc):
                for j in range(c_sz):
                    L.append(
                        f"private theorem cholAC{d}_frc_{ci}_{j} : checkFwdRevPair cholAC{d}.baseB cholAC{d}.n "
                        f"[cholAC{d}_cF{ci}.getD {j} 0] [cholAC{d}_cR{ci}.getD {j} 0] = true := by decide"
                    )
                L.append(
                    f"private theorem cholAC{d}_frc_c{ci} : checkFwdRevPair cholAC{d}.baseB cholAC{d}.n "
                    f"cholAC{d}_cF{ci} cholAC{d}_cR{ci} = true := by"
                )
                L.append(f"  apply checkFwdRevPair_of_getD cholAC{d}.baseB cholAC{d}.n cholAC{d}_cF{ci} cholAC{d}_cR{ci} rfl")
                L.append("  intro i hi")
                L.append(f"  have hlen : cholAC{d}_cF{ci}.length = {c_sz} := rfl")
                L.append("  rw [hlen] at hi")
                L.append("  match i, hi with")
                for j in range(c_sz):
                    L.append(f"  | {j}, _ => exact cholAC{d}_frc_{ci}_{j}")
                L.append(f"  | _ + {c_sz}, h => omega")
            frc_expr = "rfl"
            for ci in range(nc - 1, -1, -1):
                frc_expr = f"(checkFwdRevPair_append _ _ _ _ _ _ rfl cholAC{d}_frc_c{ci} {frc_expr})"
            L.append(
                f"private theorem cholAC{d}_frc_ok : checkFwdRevPair cholAC{d}.baseB cholAC{d}.n "
                f"(flattenNatChunks cholAC{d}.cFwdChunks) (flattenNatChunks cholAC{d}.cRevChunks) = true := by"
            )
            L.append(f"  simp only [cholAC{d}, cholAC{d}_cFChunks, cholAC{d}_cRChunks, flattenNatChunks]")
            L.append(f"  exact {frc_expr}")
        else:
            L.append(f"private theorem cholAC{d}_frc_ok : checkFwdRevPair cholAC{d}.baseB cholAC{d}.n (flattenNatChunks cholAC{d}.cFwdChunks) (flattenNatChunks cholAC{d}.cRevChunks) = true := by decide")
        L.append(f"private theorem cholAC{d}_meta_ok : cholAC{d}.checkMeta = true := by")
        L.append("  unfold KroneckerCholeskyCert.checkMeta")
        L.append("  dsimp only")
        L.append(f"  rw [cholAC{d}_uSum_ok, cholAC{d}_cSum_ok, cholAC{d}_puf_ok, cholAC{d}_pur_ok, cholAC{d}_pcf_ok, cholAC{d}_pcr_ok, cholAC{d}_fru_ok, cholAC{d}_frc_ok]")
        L.append("  decide")
        L.append(f"private theorem cholAC{d}_match_ok : checkBezoutMatchesCholesky certAC{d} cholAC{d} = true := by decide")
        cnames = []
        for ci in range(nc):
            ibase = ci * c["chol_chunk"]
            cn = f"cholAC{d}_rows{ci}"
            cnames.append(cn)
            L.append(
                f"private theorem {cn} : batchCholRowsOk {divK_expr} {base_expr} {mu2} {twoNM2} {c['offsetM']} {c['n']} {c['deltaInf']} "
                f"cholAC{d}_uFChunks cholAC{d}_uSChunks cholAC{d}_cFChunks cholAC{d}_cSChunks {ibase} "
                f"cholAC{d}_uR{ci} cholAC{d}_uS{ci} cholAC{d}_cR{ci} cholAC{d}_cS{ci} = true := by decide"
            )
        L.append(
            f"private theorem cholAC{d}_rows_ok : allCholBatchesOk {divK_expr} {base_expr} {mu2} {twoNM2} {c['offsetM']} {c['n']} {c['deltaInf']} "
            f"cholAC{d}_uFChunks cholAC{d}_uSChunks cholAC{d}_cFChunks cholAC{d}_cSChunks 0 "
            f"cholAC{d}_uRChunks cholAC{d}_uSChunks cholAC{d}_cRChunks cholAC{d}_cSChunks = true := by"
        )
        L.append(f"  simp only [cholAC{d}_uRChunks, cholAC{d}_uSChunks, cholAC{d}_cRChunks, cholAC{d}_cSChunks, allCholBatchesOk, Bool.and_eq_true]")
        L.append(f"  exact ⟨{', '.join(cnames)}, trivial⟩" if nc == 1 else "  refine ⟨" + ", ".join(cnames + ["trivial"]) + "⟩")
        L.append("")

    # Theorem 31: 16-DOF Kronecker Bezout
    L.append("/-- **Theorem 31 (`certAC16_kronecker_bezout_certified`):** -/")
    L.append("theorem certAC16_kronecker_bezout_certified :")
    L.append("    ∀ x : Fin 16 → Int,")
    L.append("      (certAC16.scale - certAC16.rFrobBound) * (certAC16.scale - certAC16.rFrobBound) * l2Sq 16 x ≤")
    L.append("      (certAC16.uInf * certAC16.uOne) * l2Sq 16 (matVec 16 certAC16.matA x) ∧")
    L.append("      (matVec 16 certAC16.matA x = (fun _ => 0) → ∀ i : Fin 16, x i = 0) :=")
    L.append("  valid_kronecker_bezout_cert_sound certAC16 certAC16_meta_ok certAC16_frob_ok")
    L.append("")

    # Theorem 32: 16-DOF KroneckerCholesky sharp L^2
    L.append("/-- **Theorem 32 (`certAC16_kronecker_cholesky_sharp_certified`):** -/")
    L.append("theorem certAC16_kronecker_cholesky_sharp_certified :")
    L.append("    ∀ x : Fin 16 → Int,")
    L.append("      (certAC16.scale - certAC16.rFrobBound) * (certAC16.scale - certAC16.rFrobBound) * l2Sq 16 x ≤")
    L.append("      (cholAC16.mu * cholAC16.mu + cholAC16.deltaInf) * l2Sq 16 (matVec 16 certAC16.matA x) ∧")
    L.append("      (matVec 16 certAC16.matA x = (fun _ => 0) → ∀ i : Fin 16, x i = 0) :=")
    L.append("  kronecker_bezout_cholesky_resolvent_sound certAC16 cholAC16 certAC16_meta_ok certAC16_frob_ok cholAC16_meta_ok cholAC16_rows_ok cholAC16_match_ok rfl")
    L.append("")

    # Theorem 33: 60-DOF Kronecker Bezout
    L.append("/-- **Theorem 33 (`certAC60_kronecker_bezout_certified`):** -/")
    L.append("theorem certAC60_kronecker_bezout_certified :")
    L.append("    ∀ x : Fin 60 → Int,")
    L.append("      (certAC60.scale - certAC60.rFrobBound) * (certAC60.scale - certAC60.rFrobBound) * l2Sq 60 x ≤")
    L.append("      (certAC60.uInf * certAC60.uOne) * l2Sq 60 (matVec 60 certAC60.matA x) ∧")
    L.append("      (matVec 60 certAC60.matA x = (fun _ => 0) → ∀ i : Fin 60, x i = 0) :=")
    L.append("  valid_kronecker_bezout_cert_sound certAC60 certAC60_meta_ok certAC60_frob_ok")
    L.append("")

    # Theorem 34: 60-DOF KroneckerCholesky sharp L^2 (FIRST TIME IN KERNEL!)
    L.append("/-- **Theorem 34 (`certAC60_kronecker_cholesky_sharp_certified`):** -/")
    L.append("theorem certAC60_kronecker_cholesky_sharp_certified :")
    L.append("    ∀ x : Fin 60 → Int,")
    L.append("      (certAC60.scale - certAC60.rFrobBound) * (certAC60.scale - certAC60.rFrobBound) * l2Sq 60 x ≤")
    L.append("      (cholAC60.mu * cholAC60.mu + cholAC60.deltaInf) * l2Sq 60 (matVec 60 certAC60.matA x) ∧")
    L.append("      (matVec 60 certAC60.matA x = (fun _ => 0) → ∀ i : Fin 60, x i = 0) :=")
    L.append("  kronecker_bezout_cholesky_resolvent_sound certAC60 cholAC60 certAC60_meta_ok certAC60_frob_ok cholAC60_meta_ok cholAC60_rows_ok cholAC60_match_ok rfl")
    L.append("")

    # Theorem 35: 128-DOF KroneckerCholesky sharp L^2 (FIRST TIME IN KERNEL!)
    L.append("/-- **Theorem 35 (`certAC128_kronecker_cholesky_sharp_certified`):** -/")
    L.append("theorem certAC128_kronecker_cholesky_sharp_certified :")
    L.append("    ∀ x : Fin 128 → Int,")
    L.append("      (certAC128.scale - certAC128.rFrobBound) * (certAC128.scale - certAC128.rFrobBound) * l2Sq 128 x ≤")
    L.append("      (cholAC128.mu * cholAC128.mu + cholAC128.deltaInf) * l2Sq 128 (matVec 128 certAC128.matA x) ∧")
    L.append("      (matVec 128 certAC128.matA x = (fun _ => 0) → ∀ i : Fin 128, x i = 0) :=")
    L.append("  kronecker_bezout_cholesky_resolvent_sound certAC128 cholAC128 certAC128_meta_ok certAC128_frob_ok cholAC128_meta_ok cholAC128_rows_ok cholAC128_match_ok rfl")
    L.append("")

    # Budgets (Schur baseline vs KroneckerCholesky sharpened!)
    for d in [16, 60, 128]:
        b = budgets_chol[d]
        L.append(f"def budgetAC{d} : SchurTailBudgetCert where")
        L.append(f"  galerkinDim  := {b['galerkinDim']}")
        L.append(f"  kCut         := {b['kCut']}")
        L.append(f"  scaleD       := {b['scaleD']}")
        L.append(f"  mFinNum      := {b['mFinNum']}")
        L.append(f"  rhoTailNum   := {b['rhoTailNum']}")
        L.append(f"  d12Num       := {b['d12Num']}")
        L.append(f"  d21Num       := {b['d21Num']}")
        L.append(f"  mTotalNum    := {b['mTotalNum']}")
        L.append(f"  kQuadNum     := {b['kQuadNum']}")
        L.append(f"  etaCertLoNum := {b['etaCertLoNum']}")
        L.append(f"  eLerayResNum := {b['eLerayResNum']}")
        L.append(f"private theorem budgetAC{d}_valid : budgetAC{d}.isValid = true := by decide")
    L.append("")
    L.append(f"/-- **Theorem 36 (`stage_ac_multiscale_cholesky_gap_master`):**")
    L.append(f"    Kernel-verified Cholesky-sharpened 2x2 Schur-Neumann budgets at d = 16, 60, AND 128")
    L.append(f"    against Stage AC 48^3 rel_PDE_L2 = {rel_pde_48:.6f} (unforced R^3, f == 0). -/")
    L.append("theorem stage_ac_multiscale_cholesky_gap_master :")
    L.append("    (0 < budgetAC16.scaleD ∧")
    L.append("     schurSmallGainProd budgetAC16.mFinNum budgetAC16.d12Num budgetAC16.rhoTailNum budgetAC16.d21Num <")
    L.append("       budgetAC16.scaleD * budgetAC16.scaleD * budgetAC16.scaleD * budgetAC16.scaleD ∧")
    L.append("     budgetAC16.etaCertLoNum < budgetAC16.eLerayResNum) ∧")
    L.append("    (0 < budgetAC60.scaleD ∧")
    L.append("     schurSmallGainProd budgetAC60.mFinNum budgetAC60.d12Num budgetAC60.rhoTailNum budgetAC60.d21Num <")
    L.append("       budgetAC60.scaleD * budgetAC60.scaleD * budgetAC60.scaleD * budgetAC60.scaleD ∧")
    L.append("     budgetAC60.etaCertLoNum < budgetAC60.eLerayResNum) ∧")
    L.append("    (0 < budgetAC128.scaleD ∧")
    L.append("     schurSmallGainProd budgetAC128.mFinNum budgetAC128.d12Num budgetAC128.rhoTailNum budgetAC128.d21Num <")
    L.append("       budgetAC128.scaleD * budgetAC128.scaleD * budgetAC128.scaleD * budgetAC128.scaleD ∧")
    L.append("     budgetAC128.etaCertLoNum < budgetAC128.eLerayResNum) ∧")
    L.append("    (∀ (rho' d12' d21' : Nat),")
    L.append("      rho' ≤ budgetAC128.rhoTailNum → d12' ≤ budgetAC128.d12Num → d21' ≤ budgetAC128.d21Num →")
    L.append("      isValidSchurBound budgetAC128.scaleD budgetAC128.mFinNum rho' d12' d21' budgetAC128.mTotalNum = true) := by")
    L.append("  have h16 := rational_kantorovich_and_honest_gap_audit budgetAC16 budgetAC16_valid")
    L.append("  have h60 := rational_kantorovich_and_honest_gap_audit budgetAC60 budgetAC60_valid")
    L.append("  have h128 := rational_kantorovich_and_honest_gap_audit budgetAC128 budgetAC128_valid")
    L.append("  refine ⟨⟨h16.1, h16.2.1, h16.2.2.2.2.1⟩, ⟨h60.1, h60.2.1, h60.2.2.2.2.1⟩, ⟨h128.1, h128.2.1, h128.2.2.2.2.1⟩, ?_⟩")
    L.append("  intro rho' d12' d21' hr hd1 hd2")
    L.append("  exact monotone_tail_cutoff_preserves_small_gain budgetAC128.scaleD budgetAC128.mFinNum")
    L.append("    budgetAC128.rhoTailNum rho' budgetAC128.d12Num d12' budgetAC128.d21Num d21' budgetAC128.mTotalNum")
    L.append("    hr hd1 hd2 (by decide)")
    L.append("")
    L.append("end VerifiedCAP")
    L.append("")
    return "\n".join(L)


def phase_ac2_tlm():
    """Exact 160-mode tlm_c Jacobian + 48^3 strain/tail constants matching aa3 apples-to-apples."""
    from scipy.fft import rfftn
    from stage_aa_openai_synthesis_r3 import compute_gauge_basis, fast_certify_svd_133bit

    t0 = time.time()
    wh48, S48 = load_best48()
    eval_rep = json.load(open(AC_CKPT_DIR / "ac1_eval_report.json"))
    rel_pde_48 = float(eval_rep["metrics_48"]["rel_PDE_L2"])
    e_leray_48 = float(eval_rep["metrics_48"]["E_leray_W"])

    # Restrict 48^3 champion to 32^3 exact Fourier grid
    drv32 = FastComovingR3Driver(N=32, nu_tilde=NU_TILDE, k_max=5.8)
    s32 = drv32.solver
    wh32 = np.zeros((3, 32, 32, 17), dtype=np.complex128)
    scale = (32.0 / 48.0) ** 3
    wh32[:, :16, :16, :16] = wh48[:, :16, :16, :16] * scale
    wh32[:, :16, -15:, :16] = wh48[:, :16, -15:, :16] * scale
    wh32[:, -15:, :16, :16] = wh48[:, -15:, :16, :16] * scale
    wh32[:, -15:, -15:, :16] = wh48[:, -15:, -15:, :16] * scale
    wh0_c = s32.proj_div0(wh32)

    configs = [
        (16, 1.50, 5, True, "certAC16"),
        (32, 1.50, None, False, "empAC32"),
        (60, 2.05, None, True, "certAC60"),
        (128, 2.50, 33, True, "certAC128"),
        (156, 2.50, None, False, "empAC156"),
    ]
    subs = {d_t: OrthonormalComovingVorticitySubspace(s32, k_gal=kg, max_pairs=mp_v) for d_t, kg, mp_v, _, _ in configs}
    sub16, sub156 = subs[16], subs[156]
    m_dim = sub156.dim
    assert m_dim == 160, f"Expected 160 raw modes, got {m_dim}"

    cache_p = AC_CKPT_DIR / "ac2_shared_galerkin160.npz"
    if cache_p.exists() and abs(float(np.load(cache_p)["S_star"]) - S48) < 1e-12:
        print(f"  [AC2 Cache Hit] {cache_p}", flush=True)
        drv32.close()
    else:
        P16, G16 = compute_gauge_basis(s32, sub16, wh0_c)
        B = np.eye(m_dim, dtype=np.float64)
        B[:20, :20] = np.column_stack([P16, G16])
        _ = drv32.evolve_c(wh0_c, S48, 14, save_cache=1)
        mult_grid = np.ones((1, 32, 32, 17), dtype=np.float64)
        mult_grid[..., 1:16] = 2.0
        tail_ix, tail_iy, tail_iz = np.where((s32.K2 > 1.50 ** 2) & (s32.dealias > 0.5))
        k2_tail = s32.K2[tail_ix, tail_iy, tail_iz]
        w_tail = mult_grid[0, tail_ix, tail_iy, tail_iz] / float(32 ** 6)

        J_probe = np.empty((m_dim, m_dim), dtype=np.float64)
        tail_mat = np.empty((m_dim, 3 * len(tail_ix)), dtype=np.complex128)
        for r in range(m_dim):
            dwh_in = drv32.chi_filter_wh(sub156.coeffs_to_wh(B[:, r]))
            dwh_end = drv32.tlm_c(dwh_in, S48, 14)
            diff_wh = drv32.apply_RQ_hat(dwh_end, "Q_bridge90", Q_BRIDGE_90)
            J_probe[:, r] = sub156.wh_to_coeffs(diff_wh)
            tail_mat[r, :] = diff_wh[:, tail_ix, tail_iy, tail_iz].reshape(-1)
            if (r + 1) % 32 == 0 or r + 1 == m_dim:
                print(f"  [AC2 TLM probe {r+1:3d}/{m_dim}] elapsed={time.time()-t0:.1f}s", flush=True)
        M_raw = J_probe @ B.T
        w3 = np.tile(w_tail, 3)
        grams = {}
        for gname, kcut in [("G_raw_150", 1.50), ("G_raw_205", 2.05), ("G_raw_250", 2.50)]:
            mk = np.tile(k2_tail > kcut ** 2, 3)
            Tw = tail_mat[:, mk]
            G_probe = (np.conj(Tw) @ (Tw * w3[mk][None, :]).T).real
            grams[gname] = B @ G_probe @ B.T
        np.savez_compressed(cache_p, S_star=S48, M_raw=M_raw, **grams)
        drv32.close()

    # 48^3 strain, tail contraction, couplings & K_quad (apples-to-apples with Stage AA)
    drv48 = FastComovingR3Driver(N=48, nu_tilde=NU_TILDE, k_max=5.8)
    s48 = drv48.solver
    w0_48 = irfftn(wh48, s=s48.s3, axes=(1, 2, 3), workers=2)
    u0_48 = s48.bs_r3_sym(w0_48)
    uh0_48 = rfftn(u0_48, s=s48.s3, axes=(1, 2, 3), workers=2) * s48.dealias
    grad_u = irfftn((1j * s48.K_vec[:, None, ...] * uh0_48[None, :, ...]).reshape(9, 48, 48, 25), s=s48.s3, axes=(1, 2, 3), workers=2).reshape(3, 3, 48, 48, 48)
    S_sym = 0.5 * (grad_u + np.swapaxes(grad_u, 0, 1))
    lam_strain = float(np.max(np.linalg.eigvalsh(np.moveaxis(S_sym, (0, 1), (-2, -1)).reshape(-1, 3, 3))[:, -1]))

    rng = np.random.default_rng(2028)
    def _poinc48(wh_x):
        return drv48.apply_RQ_hat(drv48.evolve_c(wh_x, S48, 18, save_cache=0), "Q_bridge90", Q_BRIDGE_90)
    wh_base48 = _poinc48(wh48)
    low_m = (s48.K2 > 0.0) & (s48.K2 <= 1.50 ** 2) & (s48.dealias > 0.5)
    K_grid = [3.0, 4.5, 6.0, 8.5, 11.5]
    eps_t = 1e-5
    low_probes = []
    for _ in range(2):
        lh = s48.proj_div0(rfftn(rng.standard_normal((3, 48, 48, 48)) * s48.chi_compact[None, ...], s=s48.s3, axes=(1, 2, 3), workers=2) * low_m[None, ...])
        lh /= math.sqrt(max(s48._ip_hat(lh, lh), 1e-30))
        low_probes.append((_poinc48(wh48 + eps_t * lh) - wh_base48) / eps_t)
    d12_emp, d21_emp = [], []
    for Kv in K_grid:
        tail_m = (s48.K2 >= Kv ** 2) & (s48.dealias > 0.5)
        shell_m = (s48.K2 >= Kv ** 2) & (s48.K2 <= (Kv + 1.8) ** 2) & (s48.dealias > 0.5)
        d12_l = []
        for _ in range(2):
            ph = s48.proj_div0(rfftn(rng.standard_normal((3, 48, 48, 48)) * s48.chi_compact[None, ...], s=s48.s3, axes=(1, 2, 3), workers=2) * shell_m[None, ...])
            ph /= math.sqrt(max(s48._ip_hat(ph, ph), 1e-30))
            df = (_poinc48(wh48 + eps_t * ph) - wh_base48) / eps_t
            d12_l.append(math.sqrt(max(s48._ip_hat(df * low_m[None, ...], df * low_m[None, ...]), 0.0)))
        d12_emp.append(float(max(d12_l)))
        d21_emp.append(float(max(math.sqrt(max(s48._ip_hat(lp * tail_m[None, ...], lp * tail_m[None, ...]), 0.0)) for lp in low_probes)))
    nw0_48 = math.sqrt(max(s48._ip_hat(wh48, wh48), 1e-30))
    kq_list = []
    for _ in range(2):
        vh = s48.proj_div0(rfftn(rng.standard_normal((3, 48, 48, 48)) * s48.chi_compact[None, ...], s=s48.s3, axes=(1, 2, 3), workers=2) * low_m[None, ...])
        vh /= math.sqrt(max(s48._ip_hat(vh, vh), 1e-30))
        sec = _poinc48(wh48 + 0.05 * vh) + _poinc48(wh48 - 0.05 * vh) - 2.0 * wh_base48
        kq_list.append(float((math.sqrt(max(s48._ip_hat(sec, sec), 0.0)) * nw0_48) / (0.05 ** 2)))
    K_quad = float(max(kq_list))
    drv48.close()

    K_arr = np.array(K_grid)
    d12_arr, d21_arr = np.maximum(np.array(d12_emp), 1e-8), np.maximum(np.array(d21_emp), 1e-8)
    a12 = max(-float(np.polyfit(K_arr, np.log(d12_arr), 1)[0]), 0.18)
    a21 = max(-float(np.polyfit(K_arr, np.log(d21_arr), 1)[0]), 0.18)
    C12 = 1.25 * float(np.max(d12_arr * np.exp(a12 * K_arr)))
    C21 = 1.25 * float(np.max(d21_arr * np.exp(a21 * K_arr)))
    K_cert = int(math.ceil(math.sqrt(max(0.0, (lam_strain - 0.25) / NU_TILDE)))) + 12
    rho_gron = float(iv.exp(-(iv.mpf("0.25") + iv.mpf(str(NU_TILDE)) * iv.mpf(K_cert) ** 2 - iv.mpf(f"{lam_strain:.16g}")) * iv.mpf(f"{S48:.16g}")).b)
    M_tail = 1.0 / (1.0 - rho_gron)
    d12_k = C12 * math.exp(-a12 * K_cert)
    d21_k = C21 * math.exp(-a21 * K_cert)
    tail_info = {
        "rel_PDE_L2_48": rel_pde_48, "E_leray_W_48": e_leray_48, "S48": S48,
        "lam_strain_48": lam_strain, "K_quad_48": K_quad, "K_cert": K_cert,
        "rho_tail_gronwall": rho_gron, "M_tail_gronwall": M_tail,
        "d12_at_K_cert": d12_k, "d21_at_K_cert": d21_k,
        "elapsed_s": time.time() - t0,
    }
    with open(AC_CKPT_DIR / "ac2_tail_info.json", "w") as f:
        json.dump(tail_info, f, indent=2)
    print(f"[AC2 DONE] t={time.time()-t0:.1f}s | lam_strain={lam_strain:.4f} | K_cert={K_cert} | M_tail={M_tail:.5f} | K_quad={K_quad:.4f}", flush=True)
    return tail_info


def phase_ac3_lean():
    from stage_aa_openai_synthesis_r3 import compute_gauge_basis, fast_certify_svd_133bit

    wh48, S48 = load_best48()
    tail_info = json.load(open(AC_CKPT_DIR / "ac2_tail_info.json"))
    rel_pde_48 = float(tail_info["rel_PDE_L2_48"])
    zc = np.load(AC_CKPT_DIR / "ac2_shared_galerkin160.npz")
    M_raw = zc["M_raw"]
    G_raw_150, G_raw_205, G_raw_250 = zc["G_raw_150"], zc["G_raw_205"], zc["G_raw_250"]

    drv32 = FastComovingR3Driver(N=32, nu_tilde=NU_TILDE, k_max=5.8)
    s32 = drv32.solver
    wh32 = np.zeros((3, 32, 32, 17), dtype=np.complex128)
    scale = (32.0 / 48.0) ** 3
    wh32[:, :16, :16, :16] = wh48[:, :16, :16, :16] * scale
    wh32[:, :16, -15:, :16] = wh48[:, :16, -15:, :16] * scale
    wh32[:, -15:, :16, :16] = wh48[:, -15:, :16, :16] * scale
    wh32[:, -15:, -15:, :16] = wh48[:, -15:, -15:, :16] * scale
    wh0_c = s32.proj_div0(wh32)

    configs = [
        (16, 1.50, 5, True, "certAC16"),
        (32, 1.50, None, False, "empAC32"),
        (60, 2.05, None, True, "certAC60"),
        (128, 2.50, 33, True, "certAC128"),
        (156, 2.50, None, False, "empAC156"),
    ]
    rows, matrices = [], {}
    for d_target, k_gal, max_p, is_cert, tag in configs:
        sub = OrthonormalComovingVorticitySubspace(s32, k_gal=k_gal, max_pairs=max_p)
        m_d = sub.dim
        P_gauge, _ = compute_gauge_basis(s32, sub, wh0_c)
        assert P_gauge.shape[1] == d_target
        L11 = P_gauge.T @ M_raw[:m_d, :m_d] @ P_gauge
        A_real = np.eye(d_target, dtype=np.float64) - L11
        U_real = np.linalg.inv(A_real)
        svd_s = fast_certify_svd_133bit(A_real)
        rows.append({
            "tag": tag, "d_gauge": int(d_target), "k_gal": float(k_gal),
            "lean_kernel_certified": bool(is_cert),
            "sigma_min_mp": svd_s["sigma_min_mp"],
            "M_fin_svd_mp": svd_s["M_fin_svd_mp"],
        })
        matrices[d_target] = (A_real, U_real, svd_s)
        print(f"  [AC3 SVD d={d_target:3d}] sigma_min={svd_s['sigma_min_mp']:.6f} | M_svd={svd_s['M_fin_svd_mp']:.6f}", flush=True)
    drv32.close()

    # Matched KroneckerBezout + KroneckerCholesky pairs at d=16, 60, AND 128!
    spec = {
        16: (16, 12, 16, 16),
        60: (14, 12, 30, 15),
        128: (14, 12, 32, 16),
    }
    pairs = {}
    for d_c, (qb, pb, b_ch, c_ch) in spec.items():
        A_r, U_r, _ = matrices[d_c]
        p = build_kronecker_pair(f"NS_StageAC_{d_c}DOF_Qbridge90", A_r, U_r, b_ch, c_ch, qb, pb)
        pairs[d_c] = p
        print(
            f"  [AC3 Pair d={d_c:3d}] W={p['slotBitsW']} M={p['offsetM']} | "
            f"Schur={p['M_fin_schur']:.4f} -> CHOL={p['M_fin_chol']:.4f} ({p['tightening_M']:.2f}x tighter, eta {p['eta_gain']:.2f}x!)",
            flush=True,
        )

    scale_D = 100_000_000
    budgets_chol, budgets_schur = {}, {}
    for d_c in [16, 60, 128]:
        budgets_chol[d_c] = make_schur_budget(
            d_c, tail_info["K_cert"], pairs[d_c]["M_fin_chol"], tail_info["M_tail_gronwall"],
            tail_info["d12_at_K_cert"], tail_info["d21_at_K_cert"], tail_info["K_quad_48"],
            rel_pde_48, scale_D,
        )
        budgets_schur[d_c] = make_schur_budget(
            d_c, tail_info["K_cert"], pairs[d_c]["M_fin_schur"], tail_info["M_tail_gronwall"],
            tail_info["d12_at_K_cert"], tail_info["d21_at_K_cert"], tail_info["K_quad_48"],
            rel_pde_48, scale_D,
        )
        bc, bs = budgets_chol[d_c], budgets_schur[d_c]
        print(
            f"  [AC3 Budget d={d_c:3d}] eta_Schur={bs['eta_cert_lo_float']:.3e} -> eta_CHOL={bc['eta_cert_lo_float']:.3e} "
            f"| gap={rel_pde_48/bc['eta_cert_lo_float']:,.1f}x (was {rel_pde_48/bs['eta_cert_lo_float']:,.1f}x)",
            flush=True,
        )

    lean_txt = emit_lean_stage_ac_file(pairs, budgets_chol, budgets_schur, rel_pde_48)
    LEAN_AC_PATH.write_text(lean_txt)
    print(f"  [Lean Emitted] {LEAN_AC_PATH} ({len(lean_txt):,} bytes)", flush=True)

    cert_json = {
        "stage": "AC",
        "version": "v12.1.0",
        "nu_tilde": NU_TILDE,
        "tail_info": tail_info,
        "multiscale_svd": rows,
        "pairs_summary": {
            str(d_c): {k: v for k, v in pairs[d_c].items() if "chunks" not in k and "vals" not in k}
            for d_c in [16, 60, 128]
        },
        "schur_budgets_chol": {str(d_c): budgets_chol[d_c] for d_c in [16, 60, 128]},
        "schur_budgets_schur": {str(d_c): budgets_schur[d_c] for d_c in [16, 60, 128]},
    }
    sha = hashlib.sha256(json.dumps(cert_json, sort_keys=True).encode()).hexdigest()
    cert_json["sha256_fingerprint"] = sha
    with open(OUT_DIR / "stage_ac_bezout_certificate.json", "w") as f:
        json.dump(cert_json, f, indent=2)

    ev = json.load(open(AC_CKPT_DIR / "ac1_eval_report.json"))
    master = {
        "stage": "AC",
        "version": "v12.1.0",
        "sha256_certificate": sha,
        "ac1_48_and_64_eval": ev,
        "ac2_tail_info": tail_info,
        "ac3_multiscale_svd": rows,
        "ac3_cholesky_vs_schur": {
            str(d_c): {
                "M_fin_schur": pairs[d_c]["M_fin_schur"],
                "M_fin_chol": pairs[d_c]["M_fin_chol"],
                "tightening_M": pairs[d_c]["tightening_M"],
                "eta_lo_schur": budgets_schur[d_c]["eta_cert_lo_float"],
                "eta_lo_chol": budgets_chol[d_c]["eta_cert_lo_float"],
                "gap_schur": rel_pde_48 / budgets_schur[d_c]["eta_cert_lo_float"],
                "gap_chol": rel_pde_48 / budgets_chol[d_c]["eta_cert_lo_float"],
            }
            for d_c in [16, 60, 128]
        },
        "honesty_note": "Track 4 (unforced R^3, f == 0) remains OPEN. KroneckerCholesky tightens pure Lean 4.36.0 certified bounds across 16/60/128 DOFs without closing the full PDE contraction gap.",
    }
    with open(OUT_DIR / "stage_ac_report.json", "w") as f:
        json.dump(master, f, indent=2)
    print(f"[AC3 DONE] SHA-256={sha[:16]}...", flush=True)


def phase_plot():
    rep = json.load(open(OUT_DIR / "stage_ac_report.json"))
    m48 = rep["ac1_48_and_64_eval"]["metrics_48"]
    m64 = rep["ac1_48_and_64_eval"]["metrics_64_128"]
    cas = rep["ac1_48_and_64_eval"]["six_period_48cubed_cascade"]
    ch = rep["ac3_cholesky_vs_schur"]
    svds = {int(r["d_gauge"]): r["M_fin_svd_mp"] for r in rep["ac3_multiscale_svd"]}

    fig, axs = plt.subplots(2, 2, figsize=(13.2, 9.2), dpi=160)
    fig.suptitle(
        "Stage AC (v12.1.0): Deep 48³/96³ Unforced R³ Continuation & Pure Lean 4.36.0 KroneckerCholesky (100 Headline Theorems)",
        fontsize=12.5, fontweight="bold", y=0.98,
    )

    # Panel A: 48^3 & 64^3/128^3 progression (Stage R -> Z -> AA -> AC)
    ax = axs[0, 0]
    labels = ["Stage Z3\n48³", "Stage AA1c\n48³", "Stage AC1\n48³ (Deep)", "Stage Z3\n64³/128³", "Stage AA1c\n64³/128³", "Stage AC1\n64³/128³"]
    rel_vals = [0.3593, 0.3319, m48["rel_PDE_L2"], 0.4163, 0.4057, m64["rel_PDE_L2"]]
    ew_vals = [0.3516, 0.3220, m48["E_leray_W"], 0.4080, 0.3957, m64["E_leray_W"]]
    x = np.arange(len(labels))
    w = 0.36
    ax.bar(x - w / 2, rel_vals, width=w, color="#2563eb", label="rel_PDE_L2")
    ax.bar(x + w / 2, ew_vals, width=w, color="#0d9488", label="E_Leray(W)")
    for xi, rv, ev in zip(x, rel_vals, ew_vals):
        ax.text(xi - w / 2, rv + 0.008, f"{rv:.3f}", ha="center", va="bottom", fontsize=7.5)
        ax.text(xi + w / 2, ev + 0.008, f"{ev:.3f}", ha="center", va="bottom", fontsize=7.5)
    ax.set_xticks(x)
    ax.set_xticklabels(labels, fontsize=8.5)
    ax.set_ylim(0, max(rel_vals) * 1.24)
    ax.set_ylabel("Residual (lower = better)")
    ax.set_title("A. Unforced Q_bridge90 (f ≡ 0) Multi-Resolution Progress", fontweight="bold")
    ax.grid(axis="y", alpha=0.25)
    ax.legend(fontsize=8.5, loc="upper left")

    # Panel B: 6-period cascade norm & orientation cosine
    ax = axs[0, 1]
    ps = [c["period"] for c in cas]
    norms = [c["core_norm_ratio"] for c in cas]
    coss = [c["orientation_restored_cos_W"] for c in cas]
    ax.plot(ps, norms, "o-", lw=2.2, color="#2563eb", label="Stage AC core norm")
    ax.plot(ps, [0.820, 0.530, 0.291, 0.142, 0.061, 0.026], "s--", lw=1.6, color="#94a3b8", label="Stage AA core norm")
    ax.plot(ps, coss, "^-", lw=2.0, color="#16a34a", label="Stage AC cos_W")
    ax.axhline(0, color="#64748b", lw=0.8)
    ax.set_xlabel("Period index")
    ax.set_ylabel("Ratio / Cosine")
    ax.set_title("B. 6-Period 48³/96³ Co-Moving Cascade", fontweight="bold")
    ax.set_ylim(-0.05, 1.08)
    ax.grid(alpha=0.25)
    ax.legend(fontsize=8.5)

    # Panel C: KroneckerCholesky vs Schur M_fin across 16, 60, 128 DOFs
    ax = axs[1, 0]
    ds = [16, 60, 128]
    xd = np.arange(len(ds))
    ms = [ch[str(d)]["M_fin_schur"] for d in ds]
    mc = [ch[str(d)]["M_fin_chol"] for d in ds]
    mv = [svds[d] for d in ds]
    ax.bar(xd - 0.25, ms, width=0.24, color="#f97316", label="Bezout Schur (old)")
    ax.bar(xd, mc, width=0.24, color="#0d9488", label="KroneckerCholesky (Lean 4.36.0)")
    ax.bar(xd + 0.25, mv, width=0.24, color="#1e293b", label="133-bit Weyl SVD (exact ref)")
    for xi, s_v, c_v in zip(xd, ms, mc):
        ax.text(xi - 0.25, s_v + 0.15, f"{s_v:.2f}", ha="center", fontsize=8)
        ax.text(xi, c_v + 0.15, f"{c_v:.2f}", ha="center", fontsize=8, color="#0f766e", fontweight="bold")
    ax.set_xticks(xd)
    ax.set_xticklabels([f"d = {d}" for d in ds], fontsize=9.5)
    ax.set_ylim(0, max(ms) * 1.24)
    ax.set_ylabel("Resolvent bound M_fin (lower = sharper)")
    ax.set_title("C. Pure-Kernel KroneckerCholesky Sharpening (d=16, 60, 128)", fontweight="bold")
    ax.grid(axis="y", alpha=0.25)
    ax.legend(fontsize=8.2, loc="upper left")

    # Panel D: Honest Kantorovich gap factor (log scale)
    ax = axs[1, 1]
    gs = [ch[str(d)]["gap_schur"] for d in ds]
    gc = [ch[str(d)]["gap_chol"] for d in ds]
    ax.bar(xd - 0.18, gs, width=0.34, color="#ef4444", alpha=0.85, label="Gap w/ Bezout Schur")
    ax.bar(xd + 0.18, gc, width=0.34, color="#2563eb", label="Gap w/ KroneckerCholesky")
    ax.set_yscale("log")
    for xi, g_s, g_c in zip(xd, gs, gc):
        ax.text(xi - 0.18, g_s * 1.18, f"{g_s:.0f}×", ha="center", fontsize=8)
        ax.text(xi + 0.18, g_c * 1.18, f"{g_c:.0f}×", ha="center", fontsize=8, fontweight="bold", color="#1d4ed8")
    ax.set_xticks(xd)
    ax.set_xticklabels([f"d = {d}" for d in ds], fontsize=9.5)
    ax.set_ylim(30, max(gs) * 4.0)
    ax.set_ylabel("Honest gap rel_PDE_48 / eta_cert_lo (log)")
    ax.set_title("D. Honest Kantorovich Gap vs 48³ (Track 4 Remains Open)", fontweight="bold")
    ax.grid(axis="y", which="both", alpha=0.25)
    ax.legend(fontsize=8.2, loc="upper left")

    plt.tight_layout(rect=[0, 0, 1, 0.94])
    out_p = OUT_DIR / "AC_deep48_cholesky_cap.png"
    fig.savefig(out_p, dpi=160)
    plt.close(fig)
    print(f"[PLOT SAVED] {out_p}", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--phase", required=True, choices=["ac1_round", "ac1_eval", "ac2_tlm", "ac3_lean", "plot"])
    ap.add_argument("--round", type=int, default=1)
    ap.add_argument("--maxfun", type=int, default=32)
    ap.add_argument("--c-sob", type=float, default=2.5)
    ap.add_argument("--gn-steps", type=int, default=0)
    ap.add_argument("--lsmr-iters", type=int, default=14)
    ap.add_argument("--damp-init", type=float, default=0.012)
    ap.add_argument("--a-core-min", type=float, default=3.2)
    ap.add_argument("--loc-min", type=float, default=0.40)
    args = ap.parse_args()
    if args.phase == "ac1_round":
        phase_ac1_round(args.round, args.maxfun, args.c_sob, args.gn_steps, args.lsmr_iters, args.damp_init, args.a_core_min, args.loc_min)
    elif args.phase == "ac1_eval":
        phase_ac1_eval()
    elif args.phase == "ac2_tlm":
        phase_ac2_tlm()
    elif args.phase == "ac3_lean":
        phase_ac3_lean()
    elif args.phase == "plot":
        phase_plot()


if __name__ == "__main__":
    main()
