#!/usr/bin/env python3
"""Pre-push audit for Musab-Banat/ns-comoving-leray-lean4 (Stage AB / neon).

Checks:
  1. ns_lean_proofs/MANIFEST.sha256 uses clean relative paths (no duplicates, no repo-root
     prefixes) and all listed digests match on disk.
  2. Comment-stripped Layer-1 static audit across ns_lean_proofs/ (and ns_helium_lab/ if present).
  3. Optional --run-lean executes standalone pure-Core checks (and --include-layered builds
     the 4-module SerrinSOSCertC .olean chain).
"""
from __future__ import annotations

import argparse
import hashlib
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PROOF_DIR = ROOT / "ns_lean_proofs"
MANIFEST = PROOF_DIR / "MANIFEST.sha256"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BANNED_RE = re.compile(
    r"\b(?:sorry|admit|sorryAx|native_decide|bv_decide|ofReduceBool|trustCompiler|axiom|unsafe|partial|implemented_by|extern)\b|_native\."
)
LAYERED = [
    "NS_ForcedT3_SerrinSOSCertC_Core.lean",
    "NS_ForcedT3_SerrinSOSCertC_O24Bases.lean",
    "NS_ForcedT3_SerrinSOSCertC_Shell123.lean",
    "NS_ForcedT3_SerrinSOSCertC.lean",
]
PURE_PREFIXES = ("StageAB", "NS_FreeR3_", "NS_ForcedT3_", "NS_StageAB_")


def strip_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def rebuild_manifest() -> None:
    rels = sorted(
        p.relative_to(PROOF_DIR).as_posix()
        for p in PROOF_DIR.iterdir()
        if p.is_file() and p.name != "MANIFEST.sha256" and not p.name.endswith((".olean", ".ilean", ".trace"))
    )
    lines = [f"{hashlib.sha256((PROOF_DIR / rel).read_bytes()).hexdigest()}  {rel}" for rel in rels]
    MANIFEST.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"[OK] Rebuilt ns_lean_proofs/MANIFEST.sha256 ({len(lines)} clean relative entries).")


def check_manifest() -> None:
    entries: dict[str, str] = {}
    for idx, ln in enumerate(MANIFEST.read_text(encoding="utf-8").splitlines(), 1):
        m = re.fullmatch(r"([0-9a-f]{64})  ([^ ]+)", ln)
        if not m:
            sys.exit(f"FAIL: malformed line {idx} in MANIFEST.sha256: {ln!r}")
        digest, rel = m.groups()
        if rel.startswith(("ns_lean_proofs/", ".github/")):
            sys.exit(f"FAIL: non-relative prefix in MANIFEST.sha256 line {idx}: {rel}")
        if rel in entries:
            sys.exit(f"FAIL: duplicate entry in MANIFEST.sha256: {rel}")
        entries[rel] = digest
        p = PROOF_DIR / rel
        if not p.is_file():
            sys.exit(f"FAIL: missing file in MANIFEST.sha256: {rel}")
        got = hashlib.sha256(p.read_bytes()).hexdigest()
        if got != digest:
            sys.exit(f"FAIL: SHA256 mismatch on {rel}")
    print(f"[OK] ns_lean_proofs/MANIFEST.sha256: {len(entries)}/{len(entries)} entries valid & unique.")


def check_layer1() -> None:
    roots = [d for d in (ROOT / "ns_lean_proofs", ROOT / "ns_helium_lab") if d.is_dir()]
    files = sorted(p for d in roots for p in d.rglob("*.lean"))
    errs = 0
    for lf in files:
        clean = strip_comments(lf.read_text(encoding="utf-8"))
        for idx, line in enumerate(clean.splitlines(), 1):
            m = BANNED_RE.search(line)
            if m:
                print(f"BANNED '{m.group(0)}' in {lf.relative_to(ROOT)}:{idx}: {line.strip()}", file=sys.stderr)
                errs += 1
    if errs:
        sys.exit(f"FAIL: Layer-1 static scan found {errs} banned token(s).")
    print(f"[OK] Layer-1 static scan: {len(files)}/{len(files)} .lean files clean.")


def run_lean(lean_bin: str, include_layered: bool) -> None:
    env = os.environ.copy()
    libdir = subprocess.check_output([lean_bin, "--print-libdir"], text=True).strip()
    env["LEAN_PATH"] = f"{PROOF_DIR}:{libdir}"
    layered_set = set(LAYERED)
    if include_layered:
        for fn in LAYERED:
            src = PROOF_DIR / fn
            if not src.is_file():
                continue
            olean = src.with_suffix(".olean")
            p = subprocess.run([lean_bin, "-R", str(PROOF_DIR), "-o", str(olean), str(src)], env=env, capture_output=True, text=True)
            if p.returncode != 0:
                sys.exit(f"FAIL: layered {fn}:\n{p.stdout[-2000:]}\n{p.stderr[-2000:]}")
            print(f"[PASS] layered {fn}")
    standalone = sorted(
        PROOF_DIR / fn
        for fn in os.listdir(PROOF_DIR)
        if fn.endswith(".lean") and fn.startswith(PURE_PREFIXES) and fn not in layered_set
    )
    ax_total = 0
    for lf in standalone:
        p = subprocess.run([lean_bin, str(lf)], env=env, capture_output=True, text=True)
        if p.returncode != 0:
            sys.exit(f"FAIL: {lf.name}:\n{p.stdout[-2000:]}\n{p.stderr[-2000:]}")
        for line in p.stdout.splitlines():
            if "depends on axioms:" in line:
                ax_total += 1
                rhs = line.split("depends on axioms:", 1)[1].strip().strip("[]")
                bad = {a.strip() for a in rhs.split(",") if a.strip()} - ALLOWED
                if bad:
                    sys.exit(f"FAIL: non-whitelist axioms {sorted(bad)} in {lf.name}")
            elif "does not depend on any axioms" in line:
                ax_total += 1
    print(f"[OK] Standalone pure-Core: {len(standalone)}/{len(standalone)} PASS ({ax_total} #print axioms).")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--write-manifest", action="store_true")
    ap.add_argument("--run-lean", action="store_true")
    ap.add_argument("--include-layered", action="store_true")
    ap.add_argument("--lean-bin", default="lean")
    args = ap.parse_args()

    if args.write_manifest:
        rebuild_manifest()
    check_manifest()
    check_layer1()
    if args.run_lean:
        run_lean(args.lean_bin, args.include_layered)
    print("PRE_PUSH_AUDIT PASS (ns-comoving-leray-lean4).")


if __name__ == "__main__":
    main()
