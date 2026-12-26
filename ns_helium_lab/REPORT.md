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

## 7. Stage AB Travelling-Wave Attractor, Orbital Basin & Ruelle–Takens Inertia CAP (`ns_helium_lab/tw_attractor_cap/`)

> **بوابة الصدق (Honesty Gate):** **لم أثبت المسألة.** جميع شهادات `AB1`/`AB2`/`AB3` ومحاكاة `24^3` أدناه محصورة على **Forced $\mathbb{T}^3$ ($\nu=1$)** بقوة ثابتة `f = (4 Re sin(2z), -4 Re sin(2z), 0)`، وهي لا تثبت الانتظام العام للبيانات الملساء الكبيرة على $\mathbb{T}^3$ ولا تحل مسألة الألفية لكلاي على الفضاء الحر $\mathbb{R}^3$ ($f \equiv 0$).

- **Kernel:** `tw_attractor_cap/stage_ab_d4_lyap_iv.c` (Zero-BLAS C/OpenMP, `-O3 -march=native -ffp-contract=off -Wall -Wextra -Werror`, Higham Thm 3.1 Frobenius bounds + Higham Thm 10.3 Cholesky; NO `.so` or `*.npz` intermediates committed).
- **Dashboard:** `tw_attractor_cap/out/AB_full_t3_tw_attractor_and_ruelle_takens_cap.png`

![Stage AB Travelling-Wave Attractor & Ruelle–Takens Inertia Crossing](tw_attractor_cap/out/AB_full_t3_tw_attractor_and_ruelle_takens_cap.png)

### 7a. `AB1` — Infinite-Dimensional 3D Travelling-Wave Kantorovich CAPs (`Re = 9, 12, 14`)

| Witness File | $\mathrm{Re}$ | $K_{\mathrm{cut}}$ | $N_{\mathrm{aug}}$ | Collar $N_r$ | $2 Y_0 Z_2$ | Margin | $r^*_{\mathrm{ub}}$ | $y_{1,\mathrm{ub}}$ | SHA-256 (prefix) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `stage_ab_tw_cap_Re9_K14p5.json` | 9 | 14.5 | 3,220 | 21,783 | 0.06448 | 15.51× | `1.666592e-04` | `5.312861e-05` | `3b194bac1a388199` |
| `stage_ab_tw_cap_Re9_K15p5.json` | 9 | 15.5 | 3,892 | 26,339 | 0.02068 | 48.35× | `5.647298e-05` | `1.608170e-05` | `31f36d900e5ac5b5` |
| `stage_ab_tw_cap_Re12_K14p5.json` | 12 | 14.5 | 3,220 | 21,783 | 0.43929 | 2.28× | `4.193202e-03` | `1.580560e-03` | `c2288e2aef73b1e8` |
| `stage_ab_tw_cap_Re12_K15p5.json` | 12 | 15.5 | 3,892 | 26,339 | 0.11338 | 8.82× | `1.261964e-03` | `4.469905e-04` | `3edd13bf72a8627e` |
| `stage_ab_tw_cap_Re14_K15p5.json` | 14 | 15.5 | 3,892 | 26,339 | 0.54789 | 1.83× | `5.756950e-03` | `1.964722e-03` | `63776dee30d4440c` |
| `stage_ab_tw_cap_Re14_K17p5.json` | 14 | 17.5 | 5,637 | 38,579 | 0.08166 | 12.25× | `8.100041e-04` | `3.280809e-04` | `b887aa8ba7d1c56d` |

### 7b. `AB2` — Zero-Symmetry-Gap Full-$\dot{H}^1_\sigma(\mathbb{T}^3)/\mathbb{T}^2$ Nonlinear Orbital Attractor (`Re = 9, K = 15.5`)

- **Certificate:** `tw_attractor_cap/out/stage_ab2_full_t3_orbital_attractor_Re9_K15p5.json` (`sha256`: `1f56b3196241338cd39e2e5195e91e8ece2ea40e6ad9dea94ef94260f76f3e49`)
- **Completeness:** `7,388 / 7,388` real DOFs across all 5 orthogonal $D_4$ sectors (`L0(+,+): 926`, `L0(-,+): 938`, `L0(+,-): 926`, `L0(-,-): 938`, `L1(Q=+1): 3,660`) + tail $|k|^2 \geq 91$ (`K_stab = 9.5`, `c_tail = 0.40`, `beta2 = 0.10`, zero-leakage Goldstone slice `l_j = g_bar_{j,1}/||g_bar_{j,1}||_{H^1}`).
- **Certified global bounds:** `mu_lin_glob_lb = 6.489960e-04`, `mu_nl_glob_lb = 4.612509e-04`, `rho_max_H1_lb = 6.314925e-06`, `rho_init_H1_lb = 2.038131e-07`, `P in [0.098322, 94.389441]`.

### 7c. `AB3` — Infinite-Dimensional Lyapunov–Ostrowski–Chetaev Inertia Crossing on Goldstone-Free $\Lambda_0^{(+,-)}$ (`Re ∈ [12, 14]`)

- **Combined Certificate:** `tw_attractor_cap/out/stage_ab3_ruelle_takens_inertia_Re12_Re14.json` (`sha256`: `ad4da66968abb202c42617350305388dd197da6e6b22d4cb8dcb1825ce86fe71`)
- **`Re = 12`** (`stage_ab3_inertia_Re12.json`, `sha256`: `1bd053b911fba9528d043c5ff1c5fac00406d1ae0a669a1bf9eab78d92a36910`): `Ks = 12.5`, `df = 2,038`, `dc = 20,967`, `chol_ok = True`, `tail_margin = +0.01652`, Higham Cholesky $P_s \geq 0.0919 I > 0$ ⇒ **`n_neg = 0`** (zero eigenvalues in $\{\operatorname{Re} \geq 0\}$ on all of $\Lambda_0^{(+,-)}$).
- **`Re = 14`** (`stage_ab3_inertia_Re14.json`, `sha256`: `999257decad5ed23d377c7483a6cc07603decd9d37a5e592cf8632c54fb3fead`): using `Re14_K17p5` (`r* <= 8.100041e-04`, `eps_r = 4.0783e-03`), `Ks = 12.5`, `beta2 = 0.05`, `c_tail = 0.10`, `gs = 0.50`, `df = 2,038`, `dc = 26,176`, Matrix-Young margin `1.528×`, `chol_ok = True`, `tail_margin = +0.00544`, Weyl bound `5.884e-12` (`neg_eigs_ub = -15.4747`, `pos_eigs_lb = +0.05118`) ⇒ **`n_neg = 2`** (exact count in $\{\operatorname{Re} > 0\}$).
- **Real-axis exclusion at `Re = 14`:** `H^1 -> H^{-1}` scaled `D^{-1}(L_* - s I)` Schur–Neumann interval cover (`stage_ab3_real_axis_excl.py`, `Ks = 10.5`, `df = 1,238`, `dc = 21,767`, `S_sym_ub = 45.4297`, `s_max = 47.0`, exact block-weighted `M_shift = ||A(s)^{-1} D^{-1}||_2`, Higham/Frobenius certified norms) covers `[0, 62.52] ⊇ [0, 47.0]` in **12 balls** (`max_kappa_ub = 0.720`, `max_contraction_ub = 0.980 < 1`, `Z1 <= 2.7e-10`), with `s >= 47.0` excluded by energy coercivity ⇒ the 2 unstable eigenvalues form a **strictly non-real complex conjugate pair**.

### 7d. `AB-DNS` — Independent $24^3$ Dealiased IF-RK4 Cross-Validation

- **Certificate:** `tw_attractor_cap/out/stage_ab_dns_24cubed.json` (`report_sha256`: `f67e779752535a91a4b238f343c08322c711dc9d7356d8bb776468edb736d350`)
- **`Re = 9` full-$\mathbb{T}^3$ noise decay:** non-FCC $\dot{H}^1$ norm decays `1.053e-03 → 5.512e-12` (empirical rate **`0.3145`**).
- **`Re = 14` modulated travelling wave (3D 2-torus $\mathbb{T}^2$, late-window `dt_samp = 0.012`, `1,000` pts):** `H1_late_span = 0.0479`, `f_mod_H1 = 18.8496`, `f_carrier_u101 = 4.1888`, `non_fcc_final = 4.283e-14`.

### 7e. Dead Ends & Recycled Building Blocks (Multi-Path Search Audit)

| Abandoned Path | Why Stopped | What Was Recycled |
|---|---|---|
| `AB3` Kantorovich eigenpair CAP (`Re=12, Ke=9.5`) | `kappa = 4.18` due to $Z_2$ / tail coupling | Exact FCC `eps_r = 2 Kq_FCC r*`, `L11/L12/L21` D4 basis builders |
| `AB3` 32-pt Riesz contour integral | `phi` amplification (`M_tot = 1,145`) | `S_H1_tot_ub` and `certify_h1_tail_strain` box-grid bounds |
| `AB3` `D^{-1/2}…D^{-1/2}` real-axis scaling | `M_tail = 4.175` (`kap = 1.255`) from `S_H1_tot = 119.39` | Switched to `H^1 → H^{-1}` `D^{-1}(L_bar - s I)` (`M_tail = 1.90` at `Ks=10.5`) + exact block-weighted `M_shift` (15× speedup, 12 balls!) |

---

## 8. Unified Evaluation Card (`R1 -> R2`)

| Criterion | R1 (Base: `5b942df`, uncompiled Lean files) | R2 (This branch: `helium/stage-ab-verify`) |
|---|---|---|
| Lean 4 compilation | Uncompiled (missing compiler in prior VM) | **3/3 files compiled (`EXIT_CODE=0`), `v4.37.0-rc1`, 9/9 theorems verified** |
| Axiom & keyword hygiene | Unaudited | **0 forbidden keywords; axioms $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$ (2 theorems axiom-free)** |
| Automated CI | None | **`.github/workflows/ns-stage-ab-ci.yml` added (pure Lean 4, no Mathlib download)** |
| Rigorous constants ($\mathbb{T}^3$) | Symbolic $K, C_1$ only | **50-dps (~166-bit) `mpmath.iv`: $S_4(\mathbb{Z}^3)\le 16.5467$, $C_{\mathrm{Agm}}\le 4.0678$, $C_1\le 6.8018$, $C_4\le 2.0169$; `K_lean(dx)<=0.1174` & `K_lean(dmu)<=7224.03` (`Nat` witness `(11, 7225, 1, 30)`)** |
| Forced $\mathbb{T}^3$ DNS ($N\ge 64$) | Not yet run on Stage AB | **$N=64, 48$ ($k_{\max}=21, 15$), $\Delta t=0.01, 0.005$: Poincaré/palinstrophy/trapping verified, $\tau_{\mathrm{end}}=1.1055\pm 0.2348$, dashboard PNG rendered** |
| `AB1` TW Kantorovich CAPs | Prior `Stage AA` only | **6 certified CAPs at `Re=9` (`48.35×`), `Re=12` (`8.82×`), `Re=14` (`12.25×` at `K=17.5`, `r*<=8.100e-04`)** |
| `AB2` Full-$\dot{H}^1_\sigma(\mathbb{T}^3)/\mathbb{T}^2$ Attractor | Not certified | **Zero-symmetry-gap `7,388/7,388` DOFs + tail $|k|^2 \geq 91$ certified at `Re=9`: `mu_lin>=6.49e-4`, `mu_nl>=4.61e-4`, `rho_init>=2.04e-7`** |
| `AB3` Ruelle–Takens Inertia Crossing | Not certified | **Lyapunov–Ostrowski–Chetaev certified: `Re=12` (`n_neg=0`) → `Re=14` (`n_neg=2`, Weyl `5.88e-12`, real `[0,47]` excluded in 12 balls)** |
| `AB-DNS` $24^3$ Cross-Validation | Not run | **`Re=9` non-FCC decay `0.3145`; `Re=14` $\mathbb{T}^2$ span `0.0479`, `f_mod=18.85`, `f_car=4.19`, smooth 6-panel PNG** |
| **ABC Sharp $Re_E$ (Pure Lean 4)** | Neon `SerrinSOSCertC` (`5025f31`): `Re = 1.50` (`92.8%`) | **`Re_E ∈ [80809/50000 = 1.61618, 161619/100000 = 1.61619]` (`99.99949%`, gap cut `14,015.9×`); 20/20 thms (4 axiom-free, 0 warn, `max_len=99`)** |
| **ABC Full $K^2\le 16$ $Re_E$ (Higham)** | — | **`Re_E ∈ [1.6161882898, 1.6161882908]` (`width=1.10e-09`, `pad=3.32e-12`)** |
| **ABC Zero-Gap $\infty$-dim $Re_{\mathrm{lin}}$ & Gap** | Uncertified | **`Re_lin(ABC) ∈ [12.5, 13.5]` (`2,269` boxes + `64`-arc Rouché–Homotopy, Hopf pair `3×2=6` in `T1`), subcritical gap `≥ 7.7342×`** |
| **ABC $24^3$ IF-RK4 DNS Cross-Check** | Not run | **`Re_E` sign flip (`1.60: -0.0088`, `1.63: +0.0068`, probe `1.61618829`); Hopf crossing (`12.5: -0.0154`, `13.5: +0.0098`, `ω≈0.2685`)** |
| Domain & Honesty Gate | Forced $\mathbb{T}^3$ | **Forced $\mathbb{T}^3$ strictly preserved — لم أثبت المسألة; does NOT solve Clay free $\mathbb{R}^3$ ($f\equiv 0$)** |

---

## 9. Steady 3D ABC Flow Sharp Thresholds (`ns_helium_lab/abc_sharp_thresholds/`)

> **بوابة الصدق (Honesty Gate):** **لم أثبت المسألة.** جميع البراهين والشهادات في هذا القسم محصورة على **Forced $\mathbb{T}^3 = [0, 2\pi)^3$** بتدفق ABC الثابت `u_ABC = (sin z + cos y, sin x + cos z, sin y + cos x)` وقوة ثابتة غير صفرية `f = nu * u_ABC != 0`، وهي **لا** تحل مسألة الألفية لكلاي على الفضاء الحر $\mathbb{R}^3$ ($f \equiv 0$). كما أن برهان Lean 4 يتحقق من (أ) هويات `u_ABC` الست على `ℤ[i]` وانقلاب التكافؤ ثنائي التجزئة وتناظر الزمرة `O_ABC` ذات الـ 24 عنصرًا، (ب) الشاهد الأوّلي الصحيح `Re_E < 161619/100000` من `A2(K^2≤10)`، (ج) إيجابية مصفوفات شور المختزلة للتمثيلات الخمسة عبر `LDL^T` + بواقي مهيمنة قطريًا عند `Re = 80809/50000 = 1.61618`، و(د) مبرهنات السلامة العامة (`diag_dom_quad_nn`, `ldlt_quad_nn`, `checkIntSOS_sound`)؛ أما إسقاط فورييه إلى المصفوفات المختزلة فقد تم التحقق منه مستقلًا بحساب `Fraction` الدقيق في Python ([`build_abc_lean_and_iv_cert.py`](abc_sharp_thresholds/build_abc_lean_and_iv_cert.py)).

![ABC Sharp Re_E and Re_lin Dashboard](abc_sharp_thresholds/abc_sharp_ree_and_relin_dashboard.png)

### 9a. Pure Core Lean 4 Enclosure of `Re_E(ABC)`
- **File:** `abc_sharp_thresholds/NS_Helium_ABC_SharpEnergyReE.lean` (`690` lines, pure Core Lean 4, zero Mathlib, zero `sorry`, zero `native_decide`/`bv_decide`).
- **Verification:** `abc_ree_lean_verification.json` (`sha256`: `911a3c1ebbafbc4e...`, `EXIT_CODE=0`, **`0` warnings**, **`0` forbidden keywords**, **`20/20` public theorems** — **`4` axiom-free**, `16` `⊆ {propext, Classical.choice, Quot.sound}`, `max_print_axioms_line_len = 99 < 117`).
- **Result:** `Re_E(ABC) ∈ [80809/50000 = 1.61618, 161619/100000 = 1.61619]` (`99.99949%` of exact `Re_E`, gap reduced **`14,015.9×`** vs. Neon's `NS_ForcedT3_SerrinSOSCertC.lean` record `Re = 3/2 = 1.50`).
- **Full `K^2 ≤ 16` (`n = 512`, `tail = sqrt(2)/17`, Higham Cholesky `pad = 3.32e-12`):** `abc_ree_sharp_cert.json` (`sha256`: `07d8eb5a5f1b2f9c...`) certifies **`Re_E(ABC) ∈ [1.6161882898, 1.6161882908]`** (`width = 1.10e-09`).

### 9b. Zero-Symmetry-Gap $\infty$-dim `Re_lin(ABC)` & Subcritical Gap
- **Script & Certificate:** `abc_sharp_thresholds/abc_relin_homotopy_cap.py` → `abc_relin_inertia_cert.json` (`sha256`: `fac62ffde83d1f8f...`).
- **Completeness at `K^2 ≤ 64`:** `2,108` modes (`4,216 / 4,216` real DOFs across `A1(168), A2(178), E(354), T1(532), T2(522)`, `max_orth = 2.12e-15`, `max_div = 1.35e-14`), exact SVD isometric band compression (`nb = 1,392..1,416 → m_red = 58..176`, `q_err ≤ 5.1e-15`), infinite tail `|k|^2 ≥ 65`.
- **Lower bound `Re_lin(ABC) ≥ 12.5`:** Gap-free 2D adaptive interval cover over `[ν_below, ν_E] × [0, ω_max = 10.2988]` (`2,269` certified boxes across all 5 irreps: `A1: 82`, `A2: 221`, `E: 1,099`, `T1: 669` in exact 3-strip partition `a1/a2/b`, `T2: 198`; global `min_shift_lb = +2.6926e-03 > 0`, anchored to Lean 4's `Re_E ≥ 1.61618`).
- **Upper bound `Re_lin(ABC) ≤ 13.5` (Hopf pair):** Sign-aware Schur–Homotopy (`τ ∈ [0, 1]`) Riesz projection continuity on `64` overlapping arcs around `λ₀ = +0.010531 + 0.281487j` strictly inside `Q₁` (`disk_radius = 0.007898`, `min_shift_lb = +2.0103e-02 > 0`) proves **`2` unstable eigenvalues in `T1` (`3 × 2 = 6` total multiplicity)** ⇒ **`Re_lin(ABC) ∈ [12.5, 13.5]`** and certified subcritical gap **`Re_lin / Re_E ≥ 7.7342×`**.
- **Galerkin `T1` convergence:** `K^2 = 16: 11.804`, `25: 14.733`, `36: 13.205`, `49: 13.102`, `64: 13.012` (`ω_Hopf = 0.2781`).

### 9c. Independent $24^3$ IF-RK4 DNS Cross-Check & Multi-Path Audit
- **Certificate:** `abc_sharp_thresholds/abc_dns_24cubed.json` (`sha256`: `e0290abd14bcf19e...`):
  - `A2` extremal mode initial slope: `Re = 1.50` (`-0.065029`), `Re = 1.60` (`-0.008765`, inside Lean 4 stability zone!), `Re = 1.63` (`+0.006771`); power-iterated probe **`Re_E = 1.61618829`**.
  - Hopf crossing (stripped of neutral `|k|=1` positive-helicity Beltrami modes): `Re = 12.5` (`-0.015372`, `||w||: 1.00e-05 → 4.13e-07`), `Re = 13.5` (`+0.009779`, `||w||: 1.00e-05 → 1.26e-05`, `ω ≈ 0.2685`).
- **Lemma bank & dead-end log:** `abc_sharp_thresholds/lemma_bank.jsonl` (`ABC-L01..L09`) and `abc_sharp_thresholds/DEAD_ENDS.md` (`11` recorded dead ends and recycled fixes).

