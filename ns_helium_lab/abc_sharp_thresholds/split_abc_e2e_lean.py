#!/usr/bin/env python3
"""
split_abc_e2e_lean.py — Split the generated monolithic NS_Helium_ABC_EndToEnd_ReE.lean
into 6 standalone pure-Core Lean 4 files (each compiles alone, no imports, no Mathlib):

  NS_Helium_ABC_E2E_Core.lean      : Parts 1-4 (strain, symmetry, group, SOS soundness,
                                     irrep generator characters, 60 basis vectors bchk_*),
                                     tail coercivity and the final bracket.
  NS_Helium_ABC_E2E_<irrep>.lean   : shared definitions + one irrep's exact Fourier image
                                     ws = 4(-S_ABC) bs, Leray shell projections, Schur
                                     reduction and Int LDL^T SOS certificate, plus the
                                     corollary 0 <= quadFormZ r M x  (and the A2(K^2<=10)
                                     primal witness Re_E < 161619/100000 in the a2_10 file).

All Boolean witnesses are closed by `decide +kernel` (kernel-only evaluation; it adds no
axiom — #print axioms stays inside {propext, Classical.choice, Quot.sound}).

honesty_note: لم أثبت المسألة — Forced T^3 (f = nu * u_ABC != 0) only; ZERO transfer to
Clay Millennium free R^3 (f == 0).
"""
import os
import re

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(OUT_DIR, "NS_Helium_ABC_EndToEnd_ReE.lean")
IRREPS = [("a1_5", 3), ("e_5", 10), ("t1_5", 15), ("t2_5", 13), ("a2_10", 14)]
END = "end NS.HeliumABC.E2E"


def block_end(lines, start):
    """Index just past the declaration starting at `start` (next blank line or top-level decl)."""
    j = start + 1
    while j < len(lines):
        l = lines[j]
        if l == "" or re.match(r"^(def |theorem |private theorem |abbrev |#print |end |/--)", l):
            return j
        j += 1
    return j


def main():
    lines = open(SRC, encoding="utf-8").read().splitlines()
    lines = [l.replace("by rfl", "by decide +kernel") for l in lines]
    lines = [l.replace("refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩",
                       "exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩")
             for l in lines]
    p4 = next(i for i, l in enumerate(lines) if "Part 4:" in l) - 1          # the '-- ====' line
    first_ws = next(i for i, l in enumerate(lines) if l.startswith("def a1_5_ws"))
    prim_c = next(i for i, l in enumerate(lines) if l.startswith("def a2_10_c "))
    end_i = next(i for i, l in enumerate(lines) if l.startswith(END))
    header = lines[:p4]
    header_thms = [m.group(2) for l in header
                   for m in [re.match(r"^(theorem) (\w+)", l)] if m]

    def tail_block(name):
        s = next(i for i, l in enumerate(lines) if l.startswith(f"theorem {name}"))
        return lines[s:block_end(lines, s)]

    written = []
    # ---- Core file ----
    core = header + [""] + lines[p4:first_ws] + [""]
    core += tail_block("abc_s2_tail_coercive") + [""] + tail_block("abc_e2e_bracket") + [""]
    core_thms = header_thms + [m.group(1) for l in lines[p4:first_ws]
                               for m in [re.match(r"^theorem (\w+)", l)] if m]
    core_thms += ["abc_s2_tail_coercive", "abc_e2e_bracket"]
    core += [f"#print axioms {t}" for t in core_thms] + ["", END]
    written.append(("NS_Helium_ABC_E2E_Core.lean", core, core_thms))

    # ---- Per-irrep files ----
    for pfx, r in IRREPS:
        defs = []
        for key in ("bs", "sh", "n2"):
            s = next(i for i, l in enumerate(lines) if l.startswith(f"def {pfx}_{key} "))
            e = s + 1
            if lines[s].rstrip().endswith("["):
                while lines[e] != "]":
                    e += 1
                e += 1
            defs += lines[s:e]
        ws_s = next(i for i, l in enumerate(lines) if l.startswith(f"def {pfx}_ws"))
        th_s = next(i for i, l in enumerate(lines) if l.startswith(f"theorem e2e_{pfx}"))
        th_e = th_s + 1
        while th_e < len(lines) and lines[th_e] != "":
            th_e += 1
        body = header + [""] + defs + [""] + lines[ws_s:th_e] + [""]
        thms = header_thms if False else []
        thms.append(f"e2e_{pfx}")
        body += [f"theorem abc_e2e_quad_nn_{pfx} (x : Nat → Int) : 0 ≤ quadFormZ {r} (matGetZ {pfx}_M) x :=",
                 f"  checkIntSOS_sound _ _ _ _ _ _ x e2e_{pfx}.2.2", ""]
        thms.append(f"abc_e2e_quad_nn_{pfx}")
        if pfx == "a2_10":
            pe = next(i for i, l in enumerate(lines) if l.startswith("theorem abc_primal_hi"))
            body += lines[prim_c:pe] + tail_block("abc_primal_hi") + [""]
            thms.append("abc_primal_hi")
        body += [f"#print axioms {t}" for t in thms] + ["", END]
        written.append((f"NS_Helium_ABC_E2E_{pfx.upper()}.lean", body, thms))

    for fn, body, thms in written:
        for t in thms:
            ln = len(f"'NS.HeliumABC.E2E.{t}' depends on axioms: [propext, Classical.choice, Quot.sound]")
            assert ln < 117, (fn, t, ln)
        with open(os.path.join(OUT_DIR, fn), "w", encoding="utf-8") as f:
            f.write("\n".join(body) + "\n")
        print(f"[SPLIT] {fn}: {len(body)} lines, {len(thms)} public theorems")
    os.remove(SRC)
    print(f"[SPLIT] removed monolith {os.path.basename(SRC)} (regenerable via build_abc_endtoend_lean.py)")


if __name__ == "__main__":
    main()
