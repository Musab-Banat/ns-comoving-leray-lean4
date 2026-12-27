"""
Collect compile evidence for the 6-file pure-Core-Lean-4 E2E Re_E(ABC) chain (Forced T^3)
into abc_e2e_lean_verification.json.

Inputs : NS_Helium_ABC_E2E_*.lean, matching *.log (lean stdout/stderr), lean_timing.txt
honesty_note: لم أثبت المسألة — Forced T^3 (f = nu * u_ABC != 0) only; no transfer to the
Clay problem on free R^3 (f == 0).
"""
import glob
import hashlib
import json
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
STD = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = ["sorry", "admit", "native_decide", "bv_decide", "unsafe", "partial ", "axiom "]


def main():
    timing = {}
    for line in open(os.path.join(HERE, "lean_timing.txt"), encoding="utf-8"):
        m = re.match(r"(\S+\.lean) rc=(\d+) t=([\d.]+)s", line.strip())
        if m:
            timing[m.group(1)] = (int(m.group(2)), float(m.group(3)))
    files, total_thm, axfree, total_t, ok = [], 0, 0, 0.0, True
    for f in sorted(glob.glob(os.path.join(HERE, "NS_Helium_ABC_E2E_*.lean"))):
        name = os.path.basename(f)
        src = open(f, encoding="utf-8").read()
        log = open(f[:-5] + ".log", encoding="utf-8").read()
        all_thms = re.findall(r"^theorem\s+(\S+)", src, re.M)
        paxs = re.findall(r"^#print axioms\s+(\S+)", src, re.M)
        axioms = {}
        for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
            axioms[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
        for m in re.finditer(r"'([^']+)' does not depend on any axioms", log):
            axioms[m.group(1)] = []
        n_err = len(re.findall(r"\berror\b", log, re.I))
        n_warn = len(re.findall(r"\bwarning\b", log, re.I))
        forb = {k.strip(): src.count(k) for k in FORBIDDEN if src.count(k)}
        rc, t = timing.get(name, (None, None))
        std_ok = all(set(v) <= STD for v in axioms.values())
        max_ax_line = max((len(x) for x in log.splitlines()), default=0)
        file_ok = rc == 0 and n_err == 0 and n_warn == 0 and not forb and std_ok \
            and len(axioms) == len(paxs) and len(paxs) > 0 and max_ax_line < 117
        ok &= file_ok
        total_thm += len(paxs)
        axfree += sum(1 for v in axioms.values() if not v)
        total_t += t or 0.0
        files.append({
            "file": name, "sha256": hashlib.sha256(src.encode()).hexdigest(),
            "lines": src.count("\n"), "rc": rc, "elapsed_sec": t,
            "errors": n_err, "warnings": n_warn, "forbidden_token_hits": forb,
            "max_line_len": max(len(x) for x in src.splitlines()),
            "max_print_axioms_line_len": max_ax_line,
            "theorems": paxs, "total_theorem_decls_incl_shared_helpers": len(all_thms),
            "print_axioms": axioms, "axioms_subset_std3": std_ok,
            "ok": file_ok,
        })
    out = {
        "artifact": "abc_e2e_lean_verification",
        "domain": "Forced T^3 = [0,2pi)^3, f = nu*u_ABC != 0",
        "claim": "Re_E(u_ABC) in [1.61618, 1.61619] checked end-to-end in pure Core Lean 4",
        "lean_version": "4.37.0-rc1",
        "lean_binary": "~/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/lean",
        "proof_method": "decide +kernel (kernel-only evaluation; adds no axiom; NOT native_decide, "
                        "no compiled code trusted)",
        "mathlib": False,
        "files": files,
        "theorem_count": total_thm,
        "axiom_free_count": axfree,
        "elapsed_sec": round(total_t, 2),
        "all_ok": ok,
        "regenerate": "python3 build_abc_endtoend_lean.py && python3 split_abc_e2e_lean.py",
        "honesty_note": "لم أثبت المسألة. This is a certified statement about the forced ABC "
                        "steady state on T^3 only; it says nothing about global regularity of "
                        "3D Navier-Stokes on free R^3 with f == 0 (Clay problem).",
    }
    body = json.dumps(out, ensure_ascii=False, indent=1, sort_keys=True)
    out["certificate_sha256"] = hashlib.sha256(body.encode()).hexdigest()
    path = os.path.join(HERE, "abc_e2e_lean_verification.json")
    with open(path, "w", encoding="utf-8") as fh:
        json.dump(out, fh, ensure_ascii=False, indent=1, sort_keys=True)
    print(f"[E2E] files={len(files)} thms={total_thm} axfree={axfree} t={total_t:.1f}s all_ok={ok}")
    for x in files:
        print(f"  {x['file']}: rc={x['rc']} t={x['elapsed_sec']} thms={len(x['theorems'])} ok={x['ok']}")


if __name__ == "__main__":
    main()
