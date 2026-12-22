/-!
# Stage AB-16: Forced T^3 Intermittent Burst Budget & RMS-Anchored Threshold Bounds

Scope: Forced 3D incompressible Navier-Stokes on the periodic 3-torus `T^3 = (R/2πZ)^3`.
Pure Lean 4 Core (`Init` only: `Nat` and `Bool`, zero Mathlib, zero `sorry`,
zero `admit`, zero `native_decide`, zero `bv_decide`, standard axioms only).

Honesty Note:
This file proves discrete algebraic/inductive bounds for interleaved burst/calm
enstrophy budgets and division-free RMS-anchored Markov/weak-floor estimates.
It does NOT prove global regularity for arbitrary large smooth data on forced `T^3`
and does NOT solve the Clay Millennium Problem for 3D Navier-Stokes on free `R^3` (`f ≡ 0`).
-/

namespace NSForcedT3.StageAB16

/-- Cumulative count of burst steps in `[0, n)`. -/
def burstCount (isBurst : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => burstCount isBurst n + (if isBurst n then 1 else 0)

/-- Sample interleaved burst schedule `[true, false, true, false, true, false]`. -/
def sampleBurst : Nat → Bool
  | 0 => true
  | 2 => true
  | 4 => true
  | _ => false

/--
**Theorem 1 (`intermittent_burst_budget_bound`)**:
For any interleaved sequence of burst steps (`Y (k + 1) ≤ M * Y k`) and
calm/non-increasing steps (`Y (k + 1) ≤ Y k`),
`Y n ≤ M ^ (burstCount isBurst n) * Y 0` holds for all `n`.
-/
theorem intermittent_burst_budget_bound
    (isBurst : Nat → Bool) (Y : Nat → Nat) (M : Nat)
    (hBurst : ∀ k, isBurst k = true → Y (k + 1) ≤ M * Y k)
    (hCalm  : ∀ k, isBurst k = false → Y (k + 1) ≤ Y k) :
    ∀ n, Y n ≤ M ^ (burstCount isBurst n) * Y 0 := by
  intro n
  induction n with
  | zero =>
    simp [burstCount]
  | succ k ih =>
    cases hb : isBurst k with
    | true =>
      have h1 : Y (k + 1) ≤ M * Y k := hBurst k hb
      have h2 : M * Y k ≤ M * (M ^ (burstCount isBurst k) * Y 0) :=
        Nat.mul_le_mul_left M ih
      have h3 : M * (M ^ (burstCount isBurst k) * Y 0) =
          M ^ (burstCount isBurst k + 1) * Y 0 := by
        rw [← Nat.mul_assoc, Nat.mul_comm M (M ^ burstCount isBurst k),
            ← Nat.pow_succ]
      simp only [burstCount, hb, ite_true]
      exact Nat.le_trans h1 (h3 ▸ h2)
    | false =>
      have h1 : Y (k + 1) ≤ Y k := hCalm k hb
      simp only [burstCount, hb]
      exact Nat.le_trans h1 ih

/--
**Theorem 2 (`cumulative_burst_cap_global`)**:
If `1 ≤ M` and the cumulative burst count is uniformly bounded by `K_max`,
then `Y n ≤ M ^ K_max * Y 0` holds for all `n` regardless of burst timing
or interleaving.
-/
theorem cumulative_burst_cap_global
    (isBurst : Nat → Bool) (Y : Nat → Nat) (M K_max : Nat)
    (hM     : 1 ≤ M)
    (hBurst : ∀ k, isBurst k = true → Y (k + 1) ≤ M * Y k)
    (hCalm  : ∀ k, isBurst k = false → Y (k + 1) ≤ Y k)
    (hCap   : ∀ n, burstCount isBurst n ≤ K_max) :
    ∀ n, Y n ≤ M ^ K_max * Y 0 := by
  intro n
  have h1 : Y n ≤ M ^ (burstCount isBurst n) * Y 0 :=
    intermittent_burst_budget_bound isBurst Y M hBurst hCalm n
  have h2 : M ^ (burstCount isBurst n) ≤ M ^ K_max :=
    Nat.pow_le_pow_right hM (hCap n)
  exact Nat.le_trans h1 (Nat.mul_le_mul_right (Y 0) h2)

/--
**Theorem 3 (`intermittent_forced_attractor_cap`)**:
Combines interleaved burst steps (`Y (k + 1) ≤ M * Y k`) with forced-attractor
contractive calm steps (`q * Y (k + 1) ≤ (q - r) * Y k + r * Y_eq`,
`0 < q`, `r ≤ q`). If `1 ≤ M`, `Y 0 ≤ B0`, and `Y_eq ≤ B0`, then
`Y n ≤ M ^ (burstCount isBurst n) * B0` for all `n`.
-/
theorem intermittent_forced_attractor_cap
    (isBurst : Nat → Bool) (Y : Nat → Nat) (M q r Y_eq B0 : Nat)
    (hM     : 1 ≤ M)
    (hq     : 0 < q)
    (hr     : r ≤ q)
    (hY0    : Y 0 ≤ B0)
    (hYeq   : Y_eq ≤ B0)
    (hBurst : ∀ k, isBurst k = true → Y (k + 1) ≤ M * Y k)
    (hCalm  : ∀ k, isBurst k = false → q * Y (k + 1) ≤ (q - r) * Y k + r * Y_eq) :
    ∀ n, Y n ≤ M ^ (burstCount isBurst n) * B0 := by
  intro n
  induction n with
  | zero =>
    simpa [burstCount] using hY0
  | succ k ih =>
    cases hb : isBurst k with
    | true =>
      have h1 : Y (k + 1) ≤ M * Y k := hBurst k hb
      have h2 : M * Y k ≤ M * (M ^ (burstCount isBurst k) * B0) :=
        Nat.mul_le_mul_left M ih
      have h3 : M * (M ^ (burstCount isBurst k) * B0) =
          M ^ (burstCount isBurst k + 1) * B0 := by
        rw [← Nat.mul_assoc, Nat.mul_comm M (M ^ burstCount isBurst k),
            ← Nat.pow_succ]
      simp only [burstCount, hb, ite_true]
      exact Nat.le_trans h1 (h3 ▸ h2)
    | false =>
      have hpow : 1 ≤ M ^ (burstCount isBurst k) :=
        Nat.one_le_pow (burstCount isBurst k) M hM
      have hB0_le : B0 ≤ M ^ (burstCount isBurst k) * B0 := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right B0 hpow
      have hYeq_le : Y_eq ≤ M ^ (burstCount isBurst k) * B0 :=
        Nat.le_trans hYeq hB0_le
      have h1 : q * Y (k + 1) ≤ (q - r) * Y k + r * Y_eq := hCalm k hb
      have h2 : (q - r) * Y k + r * Y_eq ≤
          (q - r) * (M ^ (burstCount isBurst k) * B0) +
          r * (M ^ (burstCount isBurst k) * B0) :=
        Nat.add_le_add
          (Nat.mul_le_mul_left (q - r) ih)
          (Nat.mul_le_mul_left r hYeq_le)
      have h3 : (q - r) * (M ^ (burstCount isBurst k) * B0) +
          r * (M ^ (burstCount isBurst k) * B0) =
          q * (M ^ (burstCount isBurst k) * B0) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hr]
      have hq_le : q * Y (k + 1) ≤ q * (M ^ (burstCount isBurst k) * B0) :=
        Nat.le_trans h1 (h3 ▸ h2)
      simp only [burstCount, hb]
      exact Nat.le_of_mul_le_mul_left hq_le hq

/--
**Theorem 4 (`rms_markov_volume_ceiling`)**:
Division-free Chebyshev/Markov active-set volume bound for RMS-anchored
threshold `Ω_0^2 = c_sq * Y`:
if `0 < Y`, `c_sq * Y * vol_act ≤ int_sq_act`, and `int_sq_act ≤ Y * vol_tot`,
then `c_sq * vol_act ≤ vol_tot` (independent of `||ω||_∞` spikes).
-/
theorem rms_markov_volume_ceiling
    (Y c_sq vol_act int_sq_act vol_tot : Nat)
    (hY    : 0 < Y)
    (hLow  : c_sq * Y * vol_act ≤ int_sq_act)
    (hHigh : int_sq_act ≤ Y * vol_tot) :
    c_sq * vol_act ≤ vol_tot := by
  have h1 : Y * (c_sq * vol_act) = c_sq * Y * vol_act := by
    rw [← Nat.mul_assoc, Nat.mul_comm Y c_sq]
  have h2 : Y * (c_sq * vol_act) ≤ Y * vol_tot :=
    Nat.le_trans (h1 ▸ hLow) hHigh
  exact Nat.le_of_mul_le_mul_left h2 hY

/--
**Theorem 5 (`rms_weak_floor_stretching_ceiling`)**:
Division-free bound showing that on the RMS-anchored weak floor
`|ω|^2 ≤ α_sq * Y`, the weak-floor stretching contribution satisfies
`q * S_wf ≤ c_wf * α_sq * Y * Y` regardless of `||ω||_∞ / sqrt(Y)`.
-/
theorem rms_weak_floor_stretching_ceiling
    (q S_wf c_wf α_sq Y Y_wf : Nat)
    (hBound : q * S_wf ≤ c_wf * (α_sq * Y) * Y_wf)
    (hYwf   : Y_wf ≤ Y) :
    q * S_wf ≤ c_wf * α_sq * Y * Y := by
  have h1 : c_wf * (α_sq * Y) * Y_wf = c_wf * α_sq * Y * Y_wf := by
    rw [Nat.mul_assoc c_wf α_sq Y]
  have h2 : c_wf * α_sq * Y * Y_wf ≤ c_wf * α_sq * Y * Y :=
    Nat.mul_le_mul_left (c_wf * α_sq * Y) hYwf
  exact Nat.le_trans (h1 ▸ hBound) h2

/--
**Theorem 6 (`burst_budget_rms_witness_certified`)**:
Certified concrete witness via `decide` exercising:
- interleaved burst schedule `[true, false, true, false, true, false]`
  with `burstCount sampleBurst 6 = 3 ≤ 3`,
- growth ceiling `2 ^ 3 * 10 = 80`,
- RMS Markov volume bound at `c_sq = 4`, `vol_tot = 1000`, `vol_act = 250`
  (`4 * 250 ≤ 1000`, i.e., active set ≤ 25% of volume, tight against `251`).
-/
theorem burst_budget_rms_witness_certified :
    burstCount sampleBurst 6 = 3 ∧
    burstCount sampleBurst 6 ≤ 3 ∧
    2 ^ (burstCount sampleBurst 6) * 10 = 80 ∧
    4 * 250 ≤ 1000 ∧
    1000 < 4 * 251 := by
  decide

#print axioms intermittent_burst_budget_bound
#print axioms cumulative_burst_cap_global
#print axioms intermittent_forced_attractor_cap
#print axioms rms_markov_volume_ceiling
#print axioms rms_weak_floor_stretching_ceiling
#print axioms burst_budget_rms_witness_certified

end NSForcedT3.StageAB16
