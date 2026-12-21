# Stage AB Verification & Diagnostics Report — `helium/stage-ab-verify`

> **بوابة الصدق (Honesty Gate):** **لم أثبت المسألة.**
> **`honesty_note`:** جميع النتائج والتحققات والحسابات الواردة في هذا التقرير وفي `ns_helium_lab/` محصورة على **المجال الدوري القسري Forced $\mathbb{T}^3 = [0, 2\pi)^3$** (بحقول متجهة ذات متوسط صفري) وهي تقتصر على: (1) تصريف وفحص مسلمات 9 مبرهنات جبرية/متقطعة في Lean 4 لحاجز ريكاتي للبيانات الصغيرة/اللزوجة العالية، و(2) حساب ثوابت سوبوليف–أغمون–لاديزينسكايا بفترات دقيقة (50 خانة عشرية ≈ 166 بت) وربطها بالثابت $K$ في حاجز ريكاتي، و(3) محاكاة طيفية تشخيصية عالية الدقة ($N=64, 48$ مع إزالة التباس صارمة $k_{\max}=(N-1)//3$). **لا تثبت هذه النتائج الانتظام العام للبيانات الملساء الكبيرة على $\mathbb{T}^3$، ولا تحل مسألة الألفية لكلاي (Clay Millennium Problem) على الفضاء الحر $\mathbb{R}^3$ ($f \equiv 0$).**

---

## 1. Metadata & Strict Branch Isolation

| Field | Value |
|---|---|
| Exclusive branch | `helium/stage-ab-verify` |
| Base branch / commit | `origin/neon/forced-t3-stage-ab` @ `5b942dfa5001c67f78e4edbf4aff794b7862dff0` (above `0b1b9ef` / `v12.0.0`) |
| Write scope | `ns_helium_lab/**`, `.github/workflows/ns-stage-ab-ci.yml` ONLY |
| Touched `ns_lean_proofs/`? | **NO** (read-only audit & compilation) |
| Touched `main`, tags `v5.0.0–v12.0.0`, `Stage AA`, `ag2/track4-r3-support`, `bsd`/`hodge`/`Musab-Banat.github.io`? | **NO** |
| Target release alignment | `v13.0.0` (Forced $\mathbb{T}^3$ Stage AB) |

---

## 2. Priority 1 — Lean 4 Compilation & `#print axioms` Audit

- **Toolchain:** `leanprover/lean4:v4.37.0-rc1` (`Lean version 4.37.0-rc1, x86_64-unknown-linux-gnu, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release`)
- **Files verified (all `EXIT_CODE=0`, zero errors, zero warnings):**
  1. `ns_lean_proofs/StageAB_ForcedT3_RiccatiBarrier.lean`
  2. `ns_lean_proofs/StageAB_ForcedT3_DepletionBarrier.lean`
  3. `ns_lean_proofs/StageAB3_ForcedT3_GevreyAgmon.lean`
- **Forbidden keyword audit** (comment-stripped regex `\b(sorry|admit|native_decide|bv_decide|axiom|unsafe|implemented_by|extern|partial)\b`): **`[]` (0 hits across all 3 files).**
- **Certificate:** `ns_helium_lab/out/stage_ab_lean_verification.json` (`sha256`: `33a3225e05e86143edda08d3cf81dbdca50ce6237a8b0c2e0ae5a825205f410f`) and raw log `ns_helium_lab/out/stage_ab_lean_verification.log`.

### Full `#print axioms` Output

| # | File | Theorem | `#print axioms` | Standard Only? |
|---|---|---|---|---|
| 1 | `StageAB_ForcedT3_RiccatiBarrier.lean` | `NSForcedT3.StageAB.riccati_barrier_trapping` | `[propext]` | YES |
| 2 | `StageAB_ForcedT3_RiccatiBarrier.lean` | `NSForcedT3.StageAB.energy_absorbing_ball_step` | `∅` (no axioms) | YES |
| 3 | `StageAB_ForcedT3_DepletionBarrier.lean` | `NSForcedT3.StageAB2.poincare_spectral_gap_t3` | `[propext, Classical.choice, Quot.sound]` | YES |
| 4 | `StageAB_ForcedT3_DepletionBarrier.lean` | `NSForcedT3.StageAB2.depletion_expanded_riccati_barrier` | `[propext]` | YES |
| 5 | `StageAB_ForcedT3_DepletionBarrier.lean` | `NSForcedT3.StageAB2.discrete_riccati_trapping_induction` | `∅` (no axioms) | YES |
| 6 | `StageAB3_ForcedT3_GevreyAgmon.lean` | `NSForcedT3.StageAB3.gevrey_l1_triangle` | `[propext, Classical.choice, Quot.sound]` | YES |
| 7 | `StageAB3_ForcedT3_GevreyAgmon.lean` | `NSForcedT3.StageAB3.gevrey_convolution_weight_bound` | `[propext, Classical.choice, Quot.sound]` | YES |
| 8 | `StageAB3_ForcedT3_GevreyAgmon.lean` | `NSForcedT3.StageAB3.palinstrophy_dominates_enstrophy_mode` | `[propext, Classical.choice, Quot.sound]` | YES |
| 9 | `StageAB3_ForcedT3_GevreyAgmon.lean` | `NSForcedT3.StageAB3.explicit_riccati_barrier_witness` | `[propext, Classical.choice, Quot.sound]` | YES |

### CI Workflow Added
- `.github/workflows/ns-stage-ab-ci.yml`: Lightweight pure-Lean-4 GitHub Actions workflow (no Mathlib download) running on pushes to `neon/forced-t3-stage-ab` / `helium/stage-ab-verify` and PRs to `neon/forced-t3-stage-ab` / `main`. Audits forbidden keywords on comment-stripped source, installs the pinned `ns_lean_proofs/lean-toolchain`, compiles all 3 Stage AB files, and enforces that all `>= 9` `#print axioms` lines contain only subsets of `{propext, Classical.choice, Quot.sound}`.

---

## 3. Priority 2a — Rigorous Interval Arithmetic Sobolev–Ladyzhenskaya–Agmon Constants on Zero-Mean $\mathbb{T}^3$

- **Script:** `ns_helium_lab/stage_ab_sobolev_agmon_constants_iv.py`
- **Engine:** `mpmath.iv` at `precision_dps = 50` (50 decimal digits, ~166 bits).
- **Certificate:** `ns_helium_lab/out/stage_ab_sobolev_agmon_constants_iv.json` (`elapsed = 9.93s`, `certificate_sha256`: `de1286998c24299f8f0a5d2c2f93216e3114802929c9f306d56ed6c1c63b87d2`).
- **Domain:** Zero-mean periodic vector fields on $\mathbb{T}^3 = [0, 2\pi)^3$, Poincaré gap $\lambda_1 = 1$.

### Epstein Zeta on $\mathbb{Z}^3 \setminus \{0\}$
- Exact shells up to $R = 50$ (`2085` shells):
  - $S_4^{\mathrm{fin}} \le 16.28094165018867$
  - $S_4^{\mathrm{tail}} \le 0.2657770801492584$
  - $S_4(\mathbb{Z}^3) \le \mathbf{16.54671873033793}$

### Explicit Upper Bounds (Normalized $d\mu = dx/(2\pi)^3$ vs. Lebesgue $dx$)

| Constant | Normalized $d\mu = dx/(2\pi)^3$ | Lebesgue $dx$ | Method |
|---|---|---|---|
| $C_{\mathrm{Agm}}$ ($\|f\|_{L^\infty}/\|f\|_{\dot{H}^2}$) | $\le 4.06776581557222$ | $\le 0.25827724175969335$ | $\sqrt{S_4(\mathbb{Z}^3)}$ (Cauchy–Schwarz) |
| $C_1$ (interpolated Agmon) | $\le \mathbf{6.80183969719384}$ | $\le \mathbf{0.43187353341669354}$ | 120-bin smooth dyadic cover on $\lambda \in (0,1]$ (worst $\lambda \approx 2.683\times 10^{-5}$; asymptotic ref. $2\pi = 6.283185307179587$) |
| $C_4$ ($\|f\|_{L^4}/\|f\|_{\dot{H}^1}$) | $\le 2.0168703021196532$ | $\le 0.5082098402822336$ | Hausdorff–Young + Hölder (zero external theorems) |
| $C_{\mathrm{GN}}$ (elementary $L^4$) | $\le 2.6285390342484547$ | — | Elementary interpolation |
| Additive $R^2=1$ split $(A, B)$ | $(2.4494897428,\; 3.2475712048)$ | — | $\|f\|_{L^\infty} \le A\|f\|_{\dot{H}^1} + B\|f\|_{\dot{H}^2}$ |
| $C_S$ (Talenti $\mathbb{R}^3$ ref. only) | — | $0.4272605428625267$ ($\mathbb{T}^3$ ref. $2.6845571653$) | **Reference only — NOT used in Riccati witness** |

### Link to Lean 4 Riccati Barrier (`explicit_riccati_barrier_witness`)
- Normalized $d\mu$: $K_{\mathrm{R}} = \frac{27}{16} C_1^4 \le 3612.013388$, $K_{\mathrm{lean}} = \frac{27}{8} C_1^4 \le 7224.026775 \implies K_{\mathbb{N}} = \mathbf{7225}$. Verified Lean `Nat` witness: **`(nu = 11, K = 7225, Y = 1, F = 30)`**.
  - Elementary GN cross-check: $K_{\mathrm{GN}} = \frac{27}{8} C_{\mathrm{GN}}^8 \le 7691.113549$.
- Lebesgue $dx$: $K_{\mathrm{R}} \le 0.058704$, $K_{\mathrm{lean}} \le \mathbf{0.117409} \implies K_{\mathbb{N}} = 1$. Verified witness: `(nu = 4, K = 1, Y = 10, F = 40)`.
- **Neon `StageAB3` witness check** (`nu=10, K=5, Y=30, F=750`): $2KY^2 = 9000 \le \nu^4 = 10000$, $4F = 3000 \le \nu^2 Y = 3000$, full LHS $570000 \le$ RHS $600000$. In Lebesgue $dx$ scaling, $K_{\mathrm{lean}}(dx) \le 0.117409 \le 5$ (**fits Neon's `K=5` witness**); in normalized $d\mu$, $K_{\mathrm{lean}}(d\mu) \le 7224.03 > 5$, so users plugging into `dmu` should use `K=7225` (e.g. `(11, 7225, 1, 30)`).

---

## 4. Priority 2b — High-Resolution Forced $\mathbb{T}^3$ Spectral DNS ($N=64, 48$, $k_{\max}=(N-1)//3$)

- **Script:** `ns_helium_lab/stage_ab_forced_t3_dns64.py`
- **Certificate:** `ns_helium_lab/out/stage_ab_dns64_report.json` (`total_elapsed_sec = 192.56s`, `report_sha256`: `d23937285b4858856f355f76ecf3fcc0e8c5d1c2ce051e8d9d5b6abfa68c5c2e`).
- **Dashboard:** `ns_helium_lab/out/stage_ab_helium_dashboard.png` (rendered cleanly, zero font/LaTeX warnings).

![Stage AB Helium Dashboard](out/stage_ab_helium_dashboard.png)

### Run Summary

| Run | $N$ | $k_{\max}$ | $\nu$ | $\mathrm{amp}$ | $\Delta t$ | $T_{\mathrm{end}}$ | Time (s) | $Y_{\max}$ | $P_{\max}$ | $c_{1,\mathrm{emp}}^{\max}$ | $\tau(T_{\mathrm{end}}) \pm \mathrm{SE}$ ($R^2$) | $\langle|\nabla\xi|\rangle_{50\%}(T_{\mathrm{end}})$ | $\langle\cos\rangle_{50\%}(T_{\mathrm{end}})$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|
| `riccati_small_data_N64` | 64 | 21 | 10.0 | 1.0 | 0.01 | 1.0 | 28.61 | 0.040001 | 0.160003 | $7.637\times 10^{-10}$ | N/A (noise floor) | 0.693389 | 0.000000 |
| `main_Re14_N64_dt01` | 64 | 21 | 1.0 | 14.0 | 0.01 | 2.5 | 71.81 | 783.926095 | 3135.704012 | $9.876\times 10^{-5}$ | $1.105540 \pm 0.234789$ ($0.734849$) | 1.244284 | 0.572684 |
| `main_Re14_N48_dt01` | 48 | 15 | 1.0 | 14.0 | 0.01 | 2.5 | 30.52 | 783.926095 | 3135.704012 | $9.876\times 10^{-5}$ | $1.104900 \pm 0.234702$ ($0.734766$) | 1.247850 | 0.577946 |
| `main_Re14_N48_dt005` | 48 | 15 | 1.0 | 14.0 | 0.005 | 2.5 | 61.62 | 783.926093 | 3135.704006 | $9.876\times 10^{-5}$ | $1.104758 \pm 0.234688$ ($0.734740$) | 1.247850 | 0.577946 |

### Checks & Spatial/Temporal Uncertainty Audit

- **Hierarchy & trapping checks:** `all_poincare_Y_ge_2E = true`, `all_palinstrophy_P_ge_Y = true`, `riccati_nu10_Y_le_1 = true`.
- **Empirical depletion ratio:** `max_c1_emp_N64 / C_1(dmu)` = $9.876179\times 10^{-5} / 6.801840 = 1.451986\times 10^{-5}$.
- **Physical interpretation of $R^2 = 0.7348$ and small $c_{1,\mathrm{emp}}$:** At $\mathrm{Re}=14$ ($\nu=1, \mathrm{amp}=14$), the solution is dominated by the laminar forcing shell $k=2$ ($E(2)=97.9909$, $Y \approx 28^2 = 784$), so the higher-shell tail exhibits an even/odd harmonic comb ($E(5)=9.10\times 10^{-7}$, $E(6)=5.77\times 10^{-12}$, $E(7)=2.45\times 10^{-8}$, ...), which produces the modest linear-fit $R^2=0.734849$ and strong geometric depletion. We report this unmodified rather than tuning forcing to chase a prettier fit.

| Quantity | Spatial max $\|\Delta\|$ ($N=64$ vs. $48$) | Temporal max $\|\Delta\|$ ($\Delta t=0.01$ vs. $0.005$, $N=48$) |
|---|---:|---:|
| $E$ | $8.53\times 10^{-14}$ | $1.69\times 10^{-7}$ |
| $Y$ | $7.96\times 10^{-13}$ | $1.37\times 10^{-6}$ |
| $P$ | $4.55\times 10^{-12}$ | $2.46\times 10^{-5}$ |
| $\|\omega\|_\infty$ | $2.58\times 10^{-7}$ | $9.00\times 10^{-7}$ |
| $c_{1,\mathrm{emp}}$ | $1.65\times 10^{-16}$ | $4.90\times 10^{-10}$ |
| $\langle|\nabla\xi|\rangle_{50\%}$ | $4.27\times 10^{-2}$ | $9.43\times 10^{-7}$ |
| $\langle\cos\rangle_{50\%}$ | $2.20\times 10^{-2}$ | $1.41\times 10^{-6}$ |
| $\tau_{\mathrm{Gevrey}}$ | $6.62\times 10^{-4}$ | $2.28\times 10^{-4}$ |

---

## 5. Errors Found & Fixed During Helium Track

| Location | Issue | Fix |
|---|---|---|
| `ns_lean_proofs/StageAB*.lean` | — | **0 compilation errors, 0 forbidden keywords, 0 non-standard axioms.** |
| `stage_ab_sobolev_agmon_constants_iv.py` | `mpmath.iv` lacks `atan` (`AttributeError`) | Replaced with `iv.atan2(iv.mpf(1), sq * s0) / sq`. |
| `stage_ab_sobolev_agmon_constants_iv.py` | Draft fixed-$R$ AM–GM applied in wrong inequality direction (`2*sqrt(AB)` is a lower bound, not upper) | Removed and replaced with rigorous 120-bin smooth dyadic cover over $\lambda \in (0, 1]$ (`C_1 <= 6.80183969719384`). |
| `stage_ab_forced_t3_dns64.py` | Matplotlib mathtext `ValueError: Unknown symbol: \le` (lines 354, 401) | Replaced `\le` with `\leq` and re-rendered `stage_ab_helium_dashboard.png` from JSON. |
| `stage_ab_forced_t3_dns64.py` | DejaVu Sans missing Arabic glyphs in PNG footer | Switched PNG footer text to ASCII English + transliteration; retained Arabic «لم أثبت المسألة» in JSON, code, and report. |

---

## 6. Unified Evaluation Card (`R1 -> R2`)

| Criterion | R1 (Base: `5b942df`, uncompiled Lean files) | R2 (This batch: `helium/stage-ab-verify`) |
|---|---|---|
| Lean 4 compilation | Uncompiled (missing compiler in prior VM) | **3/3 files compiled (`EXIT_CODE=0`), `v4.37.0-rc1`, 9/9 theorems verified** |
| Axiom & keyword hygiene | Unaudited | **0 forbidden keywords; axioms $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$ (2 theorems axiom-free)** |
| Automated CI | None | **`.github/workflows/ns-stage-ab-ci.yml` added (pure Lean 4, no Mathlib download)** |
| Rigorous constants ($\mathbb{T}^3$) | Symbolic $K, C_1$ only | **50-dps (~166-bit) `mpmath.iv`: $S_4(\mathbb{Z}^3)\le 16.5467$, $C_{\mathrm{Agm}}\le 4.0678$, $C_1\le 6.8018$, $C_4\le 2.0169$; linked to `K_lean(dx)<=0.1174` & `K_lean(dmu)<=7224.03` (`Nat` witness `(11, 7225, 1, 30)`)** |
| Forced $\mathbb{T}^3$ DNS ($N\ge 64$) | Not yet run on Stage AB | **$N=64, 48$ ($k_{\max}=21, 15$), $\Delta t=0.01, 0.005$: Poincaré/palinstrophy/trapping verified, $\tau_{\mathrm{end}}=1.1055\pm 0.2348$ ($\Delta_{\mathrm{spatial}}=6.62\times 10^{-4}$, $\Delta_{\mathrm{temporal}}=2.28\times 10^{-4}$), dashboard PNG rendered** |
| Domain & Honesty Gate | Forced $\mathbb{T}^3$ | **Forced $\mathbb{T}^3$ strictly preserved — لم أثبت المسألة; does NOT solve Clay free $\mathbb{R}^3$ ($f\equiv 0$)** |
