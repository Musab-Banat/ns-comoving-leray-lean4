/-
  Stage AB-11: Constantin-Fefferman Active-Set / Low-Vorticity Splitting on Forced T^3
  Repository: Musab-Banat/ns-comoving-leray-lean4
  Branch: neon/forced-t3-stage-ab
  Scope: Pure Lean 4 Core (Init only, ZERO Mathlib, 0 sorry, 0 native_decide, standard axioms only).

  honesty_note:
  لم أثبت المسألة.
  This file formalizes algebraic and discrete-time splitting inequalities for the
  Constantin-Fefferman active-set / low-vorticity decomposition (|w| <= Omega0 vs |w| > Omega0)
  within the Forced periodic 3-torus (T^3) Stage AB research track. It does NOT solve
  the Clay Millennium Problem for unforced 3D Navier-Stokes on R^3 (f = 0).
-/

namespace NSForcedT3.StageAB11

/-- Helper: every integer square is nonnegative (avoids version-sensitive lemma names). -/
private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    rwa [Int.neg_mul_neg] at hmul

/-- 1. Division-free weighted Young inequality on `Int`.
    With `a = Omega0`, `b = nu`, `c = sqrt_Y`, `d = sqrt_P`:
    `2 * (Omega0 * nu) * (sqrt_Y * sqrt_P) ≤ Omega0^2 * Y + nu^2 * P`. -/
theorem young_weighted_split (a b c d : Int) :
    2 * (a * b) * (c * d) ≤ (a * a) * (c * c) + (b * b) * (d * d) := by
  have h_nonneg : 0 ≤ (a * c - b * d) * (a * c - b * d) :=
    int_sq_nonneg (a * c - b * d)
  have h_expand : (a * c - b * d) * (a * c - b * d) =
      (a * c) * (a * c) - ((a * c) * (b * d) + (b * d) * (a * c)) + (b * d) * (b * d) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h_ac : (a * c) * (a * c) = (a * a) * (c * c) := by
    rw [Int.mul_assoc, Int.mul_left_comm c a c, ← Int.mul_assoc]
  have h_bd : (b * d) * (b * d) = (b * b) * (d * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm d b d, ← Int.mul_assoc]
  have h_cross1 : (a * c) * (b * d) = (a * b) * (c * d) := by
    rw [Int.mul_assoc, Int.mul_left_comm c b d, ← Int.mul_assoc]
  have h_cross2 : (b * d) * (a * c) = (a * b) * (c * d) := by
    rw [Int.mul_comm (b * d) (a * c), h_cross1]
  rw [h_expand, h_ac, h_bd, h_cross1, h_cross2] at h_nonneg
  have h_two : 2 * (a * b) * (c * d) = 2 * ((a * b) * (c * d)) :=
    Int.mul_assoc 2 (a * b) (c * d)
  rw [h_two]
  omega

/-- 2. Low-vorticity complement bound (`|w| ≤ Omega0`), division-free.
    From `S_low ≤ 2 * Omega0 * (sqrt_Y * sqrt_P)`, `sqrt_Y^2 ≤ Y_low`, and
    `sqrt_P^2 ≤ P_low`, we obtain `nu * S_low ≤ Omega0^2 * Y_low + nu^2 * P_low`. -/
theorem cf_low_vorticity_young_bound
    (nu Omega0 S_low sqrt_Y sqrt_P Y_low P_low : Int)
    (hnu : 0 ≤ nu)
    (hS : S_low ≤ 2 * Omega0 * (sqrt_Y * sqrt_P))
    (hY : sqrt_Y * sqrt_Y ≤ Y_low)
    (hP : sqrt_P * sqrt_P ≤ P_low) :
    nu * S_low ≤ (Omega0 * Omega0) * Y_low + (nu * nu) * P_low := by
  have h1 : nu * S_low ≤ nu * (2 * Omega0 * (sqrt_Y * sqrt_P)) :=
    Int.mul_le_mul_of_nonneg_left hS hnu
  have h_rearr : nu * (2 * Omega0 * (sqrt_Y * sqrt_P)) =
      2 * (Omega0 * nu) * (sqrt_Y * sqrt_P) := by
    rw [← Int.mul_assoc nu (2 * Omega0) (sqrt_Y * sqrt_P),
        Int.mul_comm nu (2 * Omega0),
        Int.mul_assoc 2 Omega0 nu]
  rw [h_rearr] at h1
  have h2 : 2 * (Omega0 * nu) * (sqrt_Y * sqrt_P) ≤
      (Omega0 * Omega0) * (sqrt_Y * sqrt_Y) + (nu * nu) * (sqrt_P * sqrt_P) :=
    young_weighted_split Omega0 nu sqrt_Y sqrt_P
  have h3 : (Omega0 * Omega0) * (sqrt_Y * sqrt_Y) + (nu * nu) * (sqrt_P * sqrt_P) ≤
      (Omega0 * Omega0) * Y_low + (nu * nu) * P_low :=
    Int.add_le_add
      (Int.mul_le_mul_of_nonneg_left hY (int_sq_nonneg Omega0))
      (Int.mul_le_mul_of_nonneg_left hP (int_sq_nonneg nu))
  exact Int.le_trans h1 (Int.le_trans h2 h3)

/-- 3. Combined active-core / low-vorticity complement splitting.
    With viscosity budget `nu_1 + nu_2 ≤ nu`, viscous dissipation `nu^2 * P`
    absorbs the entire nonlinear palinstrophy term, leaving only `Omega0^2 * Y`. -/
theorem cf_active_complement_total_split
    (nu nu_1 nu_2 Omega0 S_low S_high Y P : Int)
    (hnu : 0 ≤ nu)
    (hP : 0 ≤ P)
    (h_budget : nu_1 + nu_2 ≤ nu)
    (h_low : nu * S_low ≤ (Omega0 * Omega0) * Y + nu_1 * nu * P)
    (h_high : S_high ≤ nu_2 * P) :
    nu * (S_low + S_high) ≤ (Omega0 * Omega0) * Y + nu * nu * P := by
  have h_high_scaled : nu * S_high ≤ nu * (nu_2 * P) :=
    Int.mul_le_mul_of_nonneg_left h_high hnu
  have h_high_rearr : nu * (nu_2 * P) = nu_2 * nu * P := by
    rw [← Int.mul_assoc, Int.mul_comm nu nu_2]
  rw [h_high_rearr] at h_high_scaled
  have h_sum : nu * S_low + nu * S_high ≤
      ((Omega0 * Omega0) * Y + nu_1 * nu * P) + nu_2 * nu * P :=
    Int.add_le_add h_low h_high_scaled
  have h_diss : nu_1 * nu * P + nu_2 * nu * P ≤ nu * nu * P := by
    rw [← Int.add_mul (nu_1 * nu) (nu_2 * nu) P, ← Int.add_mul nu_1 nu_2 nu]
    exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right h_budget hnu) hP
  rw [Int.mul_add]
  omega

/-- 4. Elimination of the cubic blow-up barrier in one discrete evolution step.
    From `nu * Y_next ≤ nu * Y + dt * (nu * (S_low + S_high) - nu^2 * P)` and
    the split bound, we get the purely linear growth step
    `nu * Y_next ≤ (nu + dt * Omega0^2) * Y`. -/
theorem cf_split_eliminates_cubic_barrier
    (nu dt Omega0 S_low S_high Y P Y_next : Int)
    (hdt : 0 ≤ dt)
    (h_split : nu * (S_low + S_high) ≤ (Omega0 * Omega0) * Y + nu * nu * P)
    (h_evol : nu * Y_next ≤ nu * Y + dt * (nu * (S_low + S_high) - nu * nu * P)) :
    nu * Y_next ≤ (nu + dt * (Omega0 * Omega0)) * Y := by
  have h_net : nu * (S_low + S_high) - nu * nu * P ≤ (Omega0 * Omega0) * Y := by omega
  have h_scaled : dt * (nu * (S_low + S_high) - nu * nu * P) ≤ dt * ((Omega0 * Omega0) * Y) :=
    Int.mul_le_mul_of_nonneg_left h_net hdt
  have h_assoc : dt * ((Omega0 * Omega0) * Y) = (dt * (Omega0 * Omega0)) * Y :=
    (Int.mul_assoc dt (Omega0 * Omega0) Y).symm
  rw [h_assoc] at h_scaled
  rw [Int.add_mul]
  omega

/-- 5. Discrete Grönwall consequence on `Nat`:
    If `d * Y (k + 1) ≤ (d + G) * Y k` (representing `d = nu`, `G = dt * Omega0^2`),
    then `d^n * Y n ≤ (d + G)^n * Y 0` for all `n` (exponential-in-time bound,
    no finite-time blow-up). -/
theorem cf_split_linear_gronwall_step
    (d G : Nat) (Y : Nat → Nat)
    (hstep : ∀ k : Nat, d * Y (k + 1) ≤ (d + G) * Y k) :
    ∀ n : Nat, d ^ n * Y n ≤ (d + G) ^ n * Y 0 := by
  intro n
  induction n with
  | zero =>
    rw [Nat.pow_zero, Nat.pow_zero, Nat.one_mul]
    exact Nat.le_refl (Y 0)
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
    have h1 : d ^ k * (d * Y (k + 1)) ≤ d ^ k * ((d + G) * Y k) :=
      Nat.mul_le_mul_left (d ^ k) (hstep k)
    have h2 : d ^ k * ((d + G) * Y k) = (d + G) * (d ^ k * Y k) :=
      Nat.mul_left_comm (d ^ k) (d + G) (Y k)
    have h3 : (d + G) * (d ^ k * Y k) ≤ (d + G) * ((d + G) ^ k * Y 0) :=
      Nat.mul_le_mul_left (d + G) ih
    have h4 : (d + G) * ((d + G) ^ k * Y 0) = (d + G) ^ k * ((d + G) * Y 0) :=
      Nat.mul_left_comm (d + G) ((d + G) ^ k) (Y 0)
    rw [h2] at h1
    rw [h4] at h3
    exact Nat.le_trans h1 h3

/-- 6. Certified concrete integer witness via `decide`.
    Parameters: `Omega0 = 2`, `nu = 10`, `nu_1 = 5`, `nu_2 = 5`,
    `sqrt_Y = 3`, `Y = 9`, `sqrt_P = 4`, `P = 16`,
    `S_low = 48 (= 2 * 2 * 3 * 4)`, `S_high = 80 (= 5 * 16)`, `dt = 1`. -/
theorem cf_active_split_witness_certified :
    let Omega0 : Int := 2
    let nu : Int := 10
    let nu_1 : Int := 5
    let nu_2 : Int := 5
    let Y : Int := 9
    let P : Int := 16
    let S_low : Int := 48
    let S_high : Int := 80
    nu_1 + nu_2 ≤ nu ∧
    nu * S_low ≤ (Omega0 * Omega0) * Y + nu_1 * nu * P ∧
    S_high ≤ nu_2 * P ∧
    nu * (S_low + S_high) ≤ (Omega0 * Omega0) * Y + nu * nu * P := by
  decide

#print axioms young_weighted_split
#print axioms cf_low_vorticity_young_bound
#print axioms cf_active_complement_total_split
#print axioms cf_split_eliminates_cubic_barrier
#print axioms cf_split_linear_gronwall_step
#print axioms cf_active_split_witness_certified

end NSForcedT3.StageAB11
