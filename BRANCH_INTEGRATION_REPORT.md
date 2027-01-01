# Branch Integration Report — `Musab-Banat/ns-comoving-leray-lean4` (2027-01-01)

> **Policy:** No existing branch is force-pushed, deleted, or destructively merged without owner approval. This report records exact merge-base and file-overlap analysis against `origin/main` (`a46906a`).

## Branch Matrix

| Branch | Tip Commit | Merge-Base vs `origin/main` | Changed Files vs `origin/main` | CI Status | Integration Verdict |
| :--- | :--- | :--- | ---: | :--- | :--- |
| `main` | `a46906a` | — | — | Baseline (`v12.1.0` + Stage AB-9..27) | Keep as canonical integration line |
| `ag2/track4-r3-support` | `79db263` | `79db263` | **`0`** | Already merged | **Complete** (no merge needed; safe to archive tag later) |
| `helium/stage-ab-verify` | `7b8315f` | `0f49e9c` | `107` | `CI #42` **green** | **Ready for clean PR into `main`** (Breakthroughs A–D: `Re_E` Lean 4, 4-sol `D4`, 7-sol CAP, 9,888-DOF bistability) |
| `neon/forced-t3-stage-ab` | `d613851` *(+ local CI fix)* | `8079ebe` | `52` | Was red (`CI #44–#45`: `nonlocal` `SyntaxError` at module scope); **fixed & verified `76/76` locally on Lean `4.36.0`** | **0 file overlap with `helium`!** Push fix, confirm green CI, merge via PR |

## Pairwise File Overlap

- `neon/forced-t3-stage-ab ∩ helium/stage-ab-verify`: **`0` files** (100% orthogonal)
- `neon/forced-t3-stage-ab ∩ ag2/track4-r3-support`: **`0` files**
- `helium/stage-ab-verify ∩ ag2/track4-r3-support`: **`0` files**

## Recommended Merge Sequence (Non-Destructive)

1. Push the repaired `neon/forced-t3-stage-ab` branch (fixes `nonlocal` `SyntaxError` in `ns-stage-ab-ci.yml`, restores multiline `#print axioms` normalizer, rebuilds `ns_lean_proofs/MANIFEST.sha256` to `84/84` clean unique entries, ignores `*.olean`, adds `pre_push_audit.py`) and confirm green GitHub Actions CI.
2. Open PR #1: `helium/stage-ab-verify` → `main` (`CI #42` already green; orthogonal files).
3. Open PR #2: `neon/forced-t3-stage-ab` → `main` (zero file conflicts with PR #1; re-run CI after merge).

---

**Honesty gate:** Forced `𝕋³` results do **not** resolve the unforced Clay Navier–Stokes problem on `ℝ³` (`Track 4`). **لم أثبت المسألة.**
