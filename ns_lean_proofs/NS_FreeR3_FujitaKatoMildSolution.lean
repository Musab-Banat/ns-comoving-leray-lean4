/-
  NS_FreeR3_FujitaKatoMildSolution.lean
  ==============================================================================
  Domain: FREE R^3 (f ≡ 0) — Clay / Fefferman Navier-Stokes Structural Track
  STRICTLY ISOLATED from Forced T^3 (StageAB).
  Compiler: Pure Lean 4.36.0 Core (ZERO Mathlib, ZERO sorry/admit/native_decide).

  honesty_note:
    This module formalizes exact discrete/algebraic inequalities capturing the
    Fujita-Kato (1964) mild solution Picard iteration, ball self-mapping,
    cleared-denominator small-data quadratic threshold (4*C_B*‖u0‖ ≤ S ⇒
    R = 2*‖u0‖), strict contraction difference decay, fixed-point uniqueness,
    iterated geometric bounds, zero-data invariance, initial-data monotonicity,
    bilinear symmetry/ball bounds, and local-time large-data closure on free
    R^3 (f ≡ 0). It does NOT formalize the continuum Bochner/heat-semigroup
    Picard fixed-point theorem in critical spaces and does NOT solve the Clay
    Millennium Prize Problem for 3D Navier-Stokes on R^3.

  Layer 3 (Formal Statement Review):
    - Pass 1 (Separation): Target predicates
      (fkBilinearBound, fkSmallDataCondition, fkContractionFactor,
      fkPicardStep, fkDiffStep) are declared separately from all proof lemmas.
    - Pass 2 (Non-Vacuity & Domain Isolation): Explicit non-vacuous witnesses
      for (a) concrete small-data self-mapping and contraction
      (C_B = 1, S = 100, u0 = 10, R = 20: 4*1*10 ≤ 100,
      100*10 + 1*20*20 ≤ 100*20, and 40 < 100), and (b) Forced T^3 isolation
      proving that a persistent external forcing Duhamel term (0 < F_ext)
      breaks both u0 = 0 ⇒ u_next = 0 and any ball R < F_ext, strictly
      separating Forced T^3 (f ≠ 0) from free R^3 (f ≡ 0).
-/

namespace NS.FK

/-! ## Section 1: Layer 3 Pass 1 — Target Predicates (Separated from Proofs) -/

/-- Bilinear Duhamel estimate `‖B(u, v)‖ ≤ C_B ‖u‖ ‖v‖` in cleared `Nat` form. -/
def fkBilinearBound (C_B B_norm x y : Nat) : Prop :=
  B_norm ≤ C_B * x * y

/-- Small-data ball self-mapping condition `‖u0‖ + C_B R^2 ≤ R`. -/
def fkSmallDataCondition (C_B u0 R : Nat) : Prop :=
  u0 + C_B * R * R ≤ R

/-- Strict contraction factor condition `2 C_B R < q` (i.e. `2 C_B R / q < 1`). -/
def fkContractionFactor (C_B R q : Nat) : Prop :=
  2 * C_B * R < q

/-- Single Picard iteration bound `‖u_{n+1}‖ ≤ ‖u0‖ + ‖B(u_n, u_n)‖`. -/
def fkPicardStep (u_next u0 B_norm : Nat) : Prop :=
  u_next ≤ u0 + B_norm

/-- Single Picard difference contraction bound `q d_{n+1} ≤ 2 C_B R d_n`. -/
def fkDiffStep (d_next d_prev C_B R q : Nat) : Prop :=
  q * d_next ≤ 2 * C_B * R * d_prev

/-! ## Section 2: Ball Self-Mapping & Small-Data Quadratic Threshold -/

/-- 1. A single Picard step maps the closed ball `{u ≤ R}` into itself under
    the Fujita-Kato small-data condition. -/
theorem fk_ball_self_mapping
    (C_B u0 R u B_norm u_next : Nat)
    (hsmall : fkSmallDataCondition C_B u0 R)
    (hu : u ≤ R)
    (hB : fkBilinearBound C_B B_norm u u)
    (hstep : fkPicardStep u_next u0 B_norm) :
    u_next ≤ R := by
  have hmul : C_B * u * u ≤ C_B * R * R :=
    Nat.mul_le_mul (Nat.mul_le_mul_left C_B hu) hu
  have hB' : B_norm ≤ C_B * R * R := Nat.le_trans hB hmul
  have h1 : u0 + B_norm ≤ u0 + C_B * R * R := Nat.add_le_add_left hB' u0
  exact Nat.le_trans hstep (Nat.le_trans h1 hsmall)

/-- 2. By induction, all Picard iterates remain in the closed ball `{u ≤ R}`. -/
theorem fk_picard_iterates_stay_in_ball
    (C_B u0 R : Nat)
    (u : Nat → Nat)
    (hsmall : fkSmallDataCondition C_B u0 R)
    (h0 : u 0 ≤ R)
    (hstep : ∀ n, u (n + 1) ≤ u0 + C_B * u n * u n) :
    ∀ n, u n ≤ R
  | 0 => h0
  | n + 1 =>
    fk_ball_self_mapping C_B u0 R (u n) (C_B * u n * u n) (u (n + 1))
      hsmall (fk_picard_iterates_stay_in_ball C_B u0 R u hsmall h0 hstep n)
      (Nat.le_refl _) (hstep n)

/-- 3. Exact cleared-denominator Fujita-Kato quadratic threshold:
    `4 C_B u0 ≤ S` with `R = 2 u0` implies `S u0 + C_B R^2 ≤ S R`. -/
theorem fk_small_data_quadratic_threshold
    (C_B u0 R S : Nat)
    (hthresh : 4 * C_B * u0 ≤ S)
    (hR : R = 2 * u0) :
    S * u0 + C_B * R * R ≤ S * R := by
  subst hR
  have hsq : C_B * (2 * u0) * (2 * u0) = (4 * C_B * u0) * u0 := by
    simp [Nat.mul_comm, Nat.mul_left_comm]
  rw [hsq]
  have hmul : (4 * C_B * u0) * u0 ≤ S * u0 := Nat.mul_le_mul_right u0 hthresh
  have hRHS : S * (2 * u0) = S * u0 + S * u0 := by
    rw [Nat.mul_comm 2 u0, ← Nat.mul_assoc, Nat.mul_succ, Nat.mul_one]
  rw [hRHS]
  exact Nat.add_le_add_left hmul (S * u0)

/-! ## Section 3: Strict Contraction, Uniqueness & Geometric Decay -/

/-- 4. Under `2 C_B R < q`, any positive difference strictly decreases. -/
theorem fk_strict_contraction_decreases_diff
    (d_next d_prev C_B R q : Nat)
    (hdiff : fkDiffStep d_next d_prev C_B R q)
    (hcontr : fkContractionFactor C_B R q)
    (hpos : 0 < d_prev) :
    d_next < d_prev := by
  have hlt : 2 * C_B * R * d_prev < q * d_prev :=
    Nat.mul_lt_mul_of_pos_right hcontr hpos
  have hqd : q * d_next < q * d_prev := Nat.lt_of_le_of_lt hdiff hlt
  exact Nat.lt_of_mul_lt_mul_left hqd

/-- 5. A fixed point of the strict contraction has zero difference. -/
theorem fk_contraction_zero_fixed_point_unique
    (d C_B R q : Nat)
    (hdiff : fkDiffStep d d C_B R q)
    (hcontr : fkContractionFactor C_B R q) :
    d = 0 := by
  cases h : d with
  | zero => rfl
  | succ k =>
    have hpos : 0 < d := by rw [h]; exact Nat.succ_pos k
    have hlt : d < d := fk_strict_contraction_decreases_diff d d C_B R q hdiff hcontr hpos
    exact False.elim (Nat.lt_irrefl d hlt)

/-- 6. Iterated difference contraction yields the exact geometric bound
    `q^n d_n ≤ L^n d_0`. -/
theorem fk_iterated_diff_geometric_bound
    (q L : Nat)
    (d : Nat → Nat)
    (hstep : ∀ k, q * d (k + 1) ≤ L * d k) :
    ∀ n, q ^ n * d n ≤ L ^ n * d 0
  | 0 => by simp
  | n + 1 => by
    have ih : q ^ n * d n ≤ L ^ n * d 0 :=
      fk_iterated_diff_geometric_bound q L d hstep n
    have h1 : q ^ n * (q * d (n + 1)) ≤ q ^ n * (L * d n) :=
      Nat.mul_le_mul_left (q ^ n) (hstep n)
    have h2 : q ^ n * (L * d n) = L * (q ^ n * d n) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (q ^ n) L, Nat.mul_assoc]
    have h3 : L * (q ^ n * d n) ≤ L * (L ^ n * d 0) :=
      Nat.mul_le_mul_left L ih
    have h4 : L * (L ^ n * d 0) = L ^ (n + 1) * d 0 := by
      rw [Nat.pow_succ, Nat.mul_assoc, ← Nat.mul_assoc L (L ^ n) (d 0), Nat.mul_comm L (L ^ n), Nat.mul_assoc]
    have h5 : q ^ (n + 1) * d (n + 1) = q ^ n * (q * d (n + 1)) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [h5]
    exact Nat.le_trans h1 (h2 ▸ Nat.le_trans h3 (h4 ▸ Nat.le_refl _))

/-! ## Section 4: Structural Properties & Local-Time Large-Data Closure -/

/-- 7. Zero initial data remains identically zero along the homogeneous
    Picard iteration on free `R^3` (`f ≡ 0`). -/
theorem fk_zero_initial_data_stays_zero
    (C_B : Nat)
    (u : Nat → Nat)
    (h0 : u 0 = 0)
    (hstep : ∀ k, u (k + 1) ≤ C_B * u k * u k) :
    ∀ n, u n = 0
  | 0 => h0
  | n + 1 => by
    have ih : u n = 0 := fk_zero_initial_data_stays_zero C_B u h0 hstep n
    have hle : u (n + 1) ≤ 0 := by
      have hs := hstep n
      rw [ih] at hs
      simpa using hs
    exact Nat.eq_zero_of_le_zero hle

/-- 8. Small-data ball invariance is monotone decreasing in the initial norm. -/
theorem fk_monotone_in_initial_data
    (C_B u0_1 u0_2 R : Nat)
    (hle : u0_1 ≤ u0_2)
    (hsmall : fkSmallDataCondition C_B u0_2 R) :
    fkSmallDataCondition C_B u0_1 R :=
  Nat.le_trans (Nat.add_le_add_right hle (C_B * R * R)) hsmall

/-- 9. Bilinear bound factor is symmetric and bounded on the ball `{u, v ≤ R}`. -/
theorem fk_bilinear_symmetry_and_ball
    (C_B u v R : Nat)
    (hu : u ≤ R)
    (hv : v ≤ R) :
    C_B * u * v = C_B * v * u ∧ C_B * u * v ≤ C_B * R * R := by
  constructor
  · rw [Nat.mul_assoc, Nat.mul_comm u v, ← Nat.mul_assoc]
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left C_B hu) hv

/-- 10. Local-time large-data closure: choosing `T_loc` small enough so that
    `C_B R^2 T_loc ≤ S (R - u0)` closes the local Picard ball even for large `u0`. -/
theorem fk_local_time_large_data_closure
    (C_B u0 R T_loc S : Nat)
    (hu0 : u0 ≤ R)
    (hT : C_B * R * R * T_loc ≤ S * (R - u0)) :
    S * u0 + C_B * R * R * T_loc ≤ S * R := by
  have h1 : S * u0 + C_B * R * R * T_loc ≤ S * u0 + S * (R - u0) :=
    Nat.add_le_add_left hT (S * u0)
  have h2 : S * u0 + S * (R - u0) = S * R := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hu0]
  exact h2 ▸ h1

/-! ## Section 5: Layer 3 Pass 2 — Non-Vacuity & Forced-T^3 Isolation Witnesses -/

/-- 11. Concrete non-vacuous small-data & contraction witness:
    `C_B = 1, S = 100, u0 = 10, R = 20`. -/
theorem witness_fk_small_data_and_contraction :
    4 * 1 * 10 ≤ 100 ∧
    100 * 10 + 1 * 20 * 20 ≤ 100 * 20 ∧
    fkContractionFactor 1 20 100 := by
  unfold fkContractionFactor
  decide

/-- 12. Forced-`T^3` isolation witness: a persistent external forcing Duhamel
    term `0 < F_ext` breaks both `u0 = 0 ⇒ u_next = 0` (`u_next = F_ext ⇒ 0 < u_next`)
    and any ball `R < F_ext` (`¬ (u_next ≤ R)`), strictly isolating Forced `T^3`
    (`f ≠ 0`) from free `R^3` (`f ≡ 0`). -/
theorem forced_t3_persistent_force_breaks_small_data_ball
    (F_ext u_next R : Nat)
    (hF : 0 < F_ext)
    (hu : u_next = F_ext)
    (hR : R < F_ext) :
    0 < u_next ∧ ¬ (u_next ≤ R) := by
  subst hu
  exact ⟨hF, Nat.not_le_of_gt hR⟩

/-! ## Section 6: Exact Axiom Audit (1:1 for all 12 Public Theorems) -/

#print axioms NS.FK.fk_ball_self_mapping
#print axioms NS.FK.fk_picard_iterates_stay_in_ball
#print axioms NS.FK.fk_small_data_quadratic_threshold
#print axioms NS.FK.fk_strict_contraction_decreases_diff
#print axioms NS.FK.fk_contraction_zero_fixed_point_unique
#print axioms NS.FK.fk_iterated_diff_geometric_bound
#print axioms NS.FK.fk_zero_initial_data_stays_zero
#print axioms NS.FK.fk_monotone_in_initial_data
#print axioms NS.FK.fk_bilinear_symmetry_and_ball
#print axioms NS.FK.fk_local_time_large_data_closure
#print axioms NS.FK.witness_fk_small_data_and_contraction
#print axioms NS.FK.forced_t3_persistent_force_breaks_small_data_ball

end NS.FK
