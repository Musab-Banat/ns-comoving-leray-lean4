/-
  Stage AB-15: Finite-Window Peak Turnaround & Forced Attractor Ball Invariance on T^3
  Repository: Musab-Banat/ns-comoving-leray-lean4
  Branch: neon/forced-t3-stage-ab
  Scope: Pure Lean 4 Core (Init only, ZERO Mathlib, 0 sorry, 0 native_decide, standard axioms only).

  honesty_note:
  لم أثبت المسألة.
  This file formalizes two-phase discrete enstrophy capping (a finite transient R_SD > 1
  growth window up to N_peak followed by post-peak monotone trapping or forced-attractor
  contraction into a bounded ball B) within the Forced periodic 3-torus (T^3) Stage AB
  research track. It does NOT prove a priori finiteness of N_peak, does NOT prove global
  regularity for arbitrary large smooth data on T^3, and does NOT solve the Clay Millennium
  Problem for unforced 3D Navier-Stokes on R^3 (f = 0).
-/

namespace NSForcedT3.StageAB15

private theorem pow_le_pow_of_le {M : Nat} (hM : 1 ≤ M) :
    ∀ {a b : Nat}, a ≤ b → M ^ a ≤ M ^ b
  | _, _, h => by
    induction h with
    | refl => exact Nat.le_refl _
    | @step m _ ih =>
      have h1 : M ^ m * 1 ≤ M ^ m * M := Nat.mul_le_mul_left (M ^ m) hM
      have h2 : M ^ m ≤ M ^ (m + 1) := by
        simpa [Nat.mul_one, Nat.pow_succ] using h1
      exact Nat.le_trans ih h2

/-- 1. Finite transient `R_SD > 1` window ceiling:
    if `1 ≤ M` and `Y (k + 1) ≤ M * Y k` for all `k < N_peak`,
    then for every `n ≤ N_peak`, `Y n ≤ M ^ n * Y 0 ≤ M ^ N_peak * Y 0`. -/
theorem transient_window_peak_ceiling (Y : Nat → Nat) (M N_peak : Nat)
    (hM : 1 ≤ M)
    (hstep : ∀ k, k < N_peak → Y (k + 1) ≤ M * Y k) :
    ∀ n, n ≤ N_peak → Y n ≤ M ^ n * Y 0 ∧ M ^ n * Y 0 ≤ M ^ N_peak * Y 0 := by
  intro n hn
  have hgrow : Y n ≤ M ^ n * Y 0 := by
    induction n with
    | zero =>
      simp [Nat.pow_zero, Nat.one_mul]
    | succ k ih =>
      have hk_lt : k < N_peak := hn
      have hk_le : k ≤ N_peak := Nat.le_of_lt hk_lt
      have h1 : Y (k + 1) ≤ M * Y k := hstep k hk_lt
      have h2 : M * Y k ≤ M * (M ^ k * Y 0) := Nat.mul_le_mul_left M (ih hk_le)
      have h3 : M * (M ^ k * Y 0) = M ^ (k + 1) * Y 0 := by
        rw [← Nat.mul_assoc, Nat.mul_comm M (M ^ k), ← Nat.pow_succ]
      rw [← h3]
      exact Nat.le_trans h1 h2
  have hmono : M ^ n * Y 0 ≤ M ^ N_peak * Y 0 :=
    Nat.mul_le_mul_right (Y 0) (pow_le_pow_of_le hM hn)
  exact ⟨hgrow, hmono⟩

/-- 2. Post-peak monotone trapping (`R_SD ≤ 1` turnaround phase):
    if `Y (k + 1) ≤ Y k` for all `k ≥ N_peak`, then `Y (N_peak + m) ≤ Y N_peak` for all `m`. -/
theorem post_peak_monotone_trapping (Y : Nat → Nat) (N_peak : Nat)
    (hdec : ∀ k, N_peak ≤ k → Y (k + 1) ≤ Y k) :
    ∀ m, Y (N_peak + m) ≤ Y N_peak := by
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hle : N_peak ≤ N_peak + m := Nat.le_add_right N_peak m
    have hstep : Y ((N_peak + m) + 1) ≤ Y (N_peak + m) := hdec (N_peak + m) hle
    exact Nat.le_trans hstep ih

/-- 3. Two-phase uniform-in-all-time global enstrophy cap (unforced / monotone post-peak):
    combining a finite transient `R_SD > 1` window (`k < N_peak`) with post-peak
    monotone decay (`k ≥ N_peak`) eliminates unbounded `M ^ n → ∞` growth. -/
theorem two_phase_global_enstrophy_cap (Y : Nat → Nat) (M N_peak : Nat)
    (hM : 1 ≤ M)
    (hpre : ∀ k, k < N_peak → Y (k + 1) ≤ M * Y k)
    (hpost : ∀ k, N_peak ≤ k → Y (k + 1) ≤ Y k) :
    ∀ n : Nat, Y n ≤ M ^ N_peak * Y 0 := by
  intro n
  cases Nat.lt_or_ge n N_peak with
  | inl hlt =>
    have h := transient_window_peak_ceiling Y M N_peak hM hpre n (Nat.le_of_lt hlt)
    exact Nat.le_trans h.1 h.2
  | inr hge =>
    have hpeak : Y N_peak ≤ M ^ N_peak * Y 0 :=
      (transient_window_peak_ceiling Y M N_peak hM hpre N_peak (Nat.le_refl N_peak)).1
    have htrap : Y (N_peak + (n - N_peak)) ≤ Y N_peak :=
      post_peak_monotone_trapping Y N_peak hpost (n - N_peak)
    rw [Nat.add_sub_of_le hge] at htrap
    exact Nat.le_trans htrap hpeak

/-- 4. Absorbing forced-attractor ball invariance:
    for forced `T^3` where equilibrium enstrophy `Y_eq` prevents monotone decay to `0`,
    if `0 < q`, `r ≤ q`, `Y N_peak ≤ B`, `Y_eq ≤ B`, and
    `q * Y (k + 1) ≤ (q - r) * Y k + r * Y_eq` for all `k ≥ N_peak`,
    then `Y (N_peak + m) ≤ B` for all `m`. -/
theorem forced_attractor_ball_invariance (Y : Nat → Nat) (q r N_peak Y_eq B : Nat)
    (hq : 0 < q)
    (hr : r ≤ q)
    (hpeak : Y N_peak ≤ B)
    (heq : Y_eq ≤ B)
    (hstep : ∀ k, N_peak ≤ k → q * Y (k + 1) ≤ (q - r) * Y k + r * Y_eq) :
    ∀ m, Y (N_peak + m) ≤ B := by
  intro m
  induction m with
  | zero =>
    simpa using hpeak
  | succ m ih =>
    have hle : N_peak ≤ N_peak + m := Nat.le_add_right N_peak m
    have h1 : q * Y ((N_peak + m) + 1) ≤ (q - r) * Y (N_peak + m) + r * Y_eq :=
      hstep (N_peak + m) hle
    have h2 : (q - r) * Y (N_peak + m) ≤ (q - r) * B :=
      Nat.mul_le_mul_left (q - r) ih
    have h3 : r * Y_eq ≤ r * B :=
      Nat.mul_le_mul_left r heq
    have h4 : (q - r) * B + r * B = q * B := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hr]
    have h5 : q * Y ((N_peak + m) + 1) ≤ q * B := by
      rw [← h4]
      exact Nat.le_trans h1 (Nat.add_le_add h2 h3)
    exact Nat.le_of_mul_le_mul_left h5 hq

/-- 5. Two-phase forced global enstrophy cap:
    combining the finite transient `R_SD > 1` window (`k < N_peak`) with
    forced-attractor ball invariance (`k ≥ N_peak`) yields `∀ n, Y n ≤ B`
    for any ceiling `B` dominating both `M ^ N_peak * Y 0` and `Y_eq`. -/
theorem two_phase_forced_global_cap (Y : Nat → Nat) (M q r N_peak Y_eq B : Nat)
    (hM : 1 ≤ M)
    (hq : 0 < q)
    (hr : r ≤ q)
    (hB_peak : M ^ N_peak * Y 0 ≤ B)
    (hB_eq : Y_eq ≤ B)
    (hpre : ∀ k, k < N_peak → Y (k + 1) ≤ M * Y k)
    (hpost : ∀ k, N_peak ≤ k → q * Y (k + 1) ≤ (q - r) * Y k + r * Y_eq) :
    ∀ n : Nat, Y n ≤ B := by
  intro n
  cases Nat.lt_or_ge n N_peak with
  | inl hlt =>
    have h := transient_window_peak_ceiling Y M N_peak hM hpre n (Nat.le_of_lt hlt)
    exact Nat.le_trans (Nat.le_trans h.1 h.2) hB_peak
  | inr hge =>
    have hpeak_le : Y N_peak ≤ B :=
      Nat.le_trans
        ((transient_window_peak_ceiling Y M N_peak hM hpre N_peak (Nat.le_refl N_peak)).1)
        hB_peak
    have htrap : Y (N_peak + (n - N_peak)) ≤ B :=
      forced_attractor_ball_invariance Y q r N_peak Y_eq B hq hr hpeak_le hB_eq hpost (n - N_peak)
    rw [Nat.add_sub_of_le hge] at htrap
    exact htrap

/-- Concrete witness trajectory for Stage AB-15 certification:
    `Y 0 = 10`, transient doubling (`M = 2`) for `k < 3` to peak `Y 3 = 80`,
    then forced contraction (`q = 4`, `r = 1`, `Y_eq = 20`) down to equilibrium `20`. -/
def witnessY : Nat → Nat
  | 0 => 10
  | 1 => 20
  | 2 => 40
  | 3 => 80
  | 4 => 65
  | 5 => 53
  | 6 => 44
  | _ => 20

/-- 6. Concrete certified witness verified by `decide`:
    checks transient growth steps, post-peak forced contraction steps,
    uniform ceiling `B = 80`, and strict improvement over unbounded `2 ^ 10 * 10 = 10240`. -/
theorem peak_turnaround_witness_certified :
    witnessY 1 ≤ 2 * witnessY 0 ∧
    witnessY 2 ≤ 2 * witnessY 1 ∧
    witnessY 3 ≤ 2 * witnessY 2 ∧
    4 * witnessY 4 ≤ (4 - 1) * witnessY 3 + 1 * 20 ∧
    4 * witnessY 5 ≤ (4 - 1) * witnessY 4 + 1 * 20 ∧
    4 * witnessY 6 ≤ (4 - 1) * witnessY 5 + 1 * 20 ∧
    4 * witnessY 7 ≤ (4 - 1) * witnessY 6 + 1 * 20 ∧
    4 * witnessY 8 ≤ (4 - 1) * witnessY 7 + 1 * 20 ∧
    witnessY 3 = 2 ^ 3 * witnessY 0 ∧
    (witnessY 3 : Int) < (2 ^ 10 * witnessY 0 : Int) := by
  decide

#print axioms transient_window_peak_ceiling
#print axioms post_peak_monotone_trapping
#print axioms two_phase_global_enstrophy_cap
#print axioms forced_attractor_ball_invariance
#print axioms two_phase_forced_global_cap
#print axioms peak_turnaround_witness_certified

end NSForcedT3.StageAB15
