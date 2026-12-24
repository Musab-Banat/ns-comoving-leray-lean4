/-!
# Free R^3 (f === 0) Sub-Problem — Self-Similar Scaling & Certified Interval Arithmetic

Branch: neon/forced-t3-stage-ab | Directory: ns_lean_proofs/
Toolchain: leanprover/lean4:v4.36.0 (pure Lean 4 Core, ZERO Mathlib)

honesty_note:
لم أثبت المسألة.
This file provides independent pure Lean 4.36.0 Core verification infrastructure
for:
  (1) Exact rational interval arithmetic (`QInterval` with `lo ≤ hi`), supporting
      arbitrary-precision (including 128-bit and beyond) rational endpoints via
      Lean's unbounded `Int`/`Rat` representation — built strictly independently
      of any unverified external certificate (Red-Team response to the
      Nov 20-21, 2026 Alpöge-Buckmaster f = 0 claim);
  (2) Soundness theorems for interval addition, negation, subtraction, positive
      scaling, multiplication (four-corner enclosure), strict positivity /
      zero-exclusion, strict negativity, and interval separation;
  (3) Exact Leray self-similar scaling algebraic identities for the unforced 3D
      Navier-Stokes equations on free R^3 (f === 0) and a scaling obstruction
      lemma for non-zero constant-energy self-similar profiles.
These algebraic soundness theorems do NOT verify any external numerical blow-up
certificate and do NOT solve the Clay Millennium Problem on free R^3 (f === 0).
-/

namespace NS.SelfSimilarCert

def honesty_note : String :=
  "Free R^3 (f == 0) NS.SelfSimilarCert: Independent exact rational interval arithmetic soundness and Leray self-similar scaling identities in pure Lean 4.36.0 Core (zero Mathlib). Does NOT verify external claims or solve the Clay Millennium Problem."

/-- Exact closed interval `[lo, hi]` over unbounded rationals `Rat`. -/
structure QInterval where
  lo    : Rat
  hi    : Rat
  valid : lo ≤ hi

/-- Interval containment predicate `x ∈ [I.lo, I.hi]`. -/
def mem (x : Rat) (I : QInterval) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  grind

private theorem rat_mul_le_mul_of_nonpos_left {a b c : Rat} (h : a ≤ b) (hc : c ≤ 0) :
    c * b ≤ c * a := by
  have h1 : (-c) * a ≤ (-c) * b := Rat.mul_le_mul_of_nonneg_left h (by grind)
  grind

private theorem rat_mul_le_mul_of_nonpos_right {a b c : Rat} (h : a ≤ b) (hc : c ≤ 0) :
    b * c ≤ a * c := by
  have h1 : a * (-c) ≤ b * (-c) := Rat.mul_le_mul_of_nonneg_right h (by grind)
  grind

/-- Exact interval addition. -/
def QInterval.add (I J : QInterval) : QInterval where
  lo := I.lo + J.lo
  hi := I.hi + J.hi
  valid := rat_add_le_add I.valid J.valid

/-- Exact interval negation. -/
def QInterval.neg (I : QInterval) : QInterval where
  lo := -I.hi
  hi := -I.lo
  valid := Rat.neg_le_neg I.valid

/-- Exact interval subtraction. -/
def QInterval.sub (I J : QInterval) : QInterval :=
  I.add J.neg

/-- Exact interval scaling by a non-negative rational factor `c ≥ 0`. -/
def QInterval.scalePos (c : Rat) (hc : 0 ≤ c) (I : QInterval) : QInterval where
  lo := c * I.lo
  hi := c * I.hi
  valid := Rat.mul_le_mul_of_nonneg_left I.valid hc

/-- Four-value minimum over `Rat`. -/
def min4 (a b c d : Rat) : Rat :=
  min (min a b) (min c d)

/-- Four-value maximum over `Rat`. -/
def max4 (a b c d : Rat) : Rat :=
  max (max a b) (max c d)

private theorem min4_le_1 (a b c d : Rat) : min4 a b c d ≤ a := by
  unfold min4; grind

private theorem min4_le_2 (a b c d : Rat) : min4 a b c d ≤ b := by
  unfold min4; grind

private theorem min4_le_3 (a b c d : Rat) : min4 a b c d ≤ c := by
  unfold min4; grind

private theorem min4_le_4 (a b c d : Rat) : min4 a b c d ≤ d := by
  unfold min4; grind

private theorem le_max4_1 (a b c d : Rat) : a ≤ max4 a b c d := by
  unfold max4; grind

private theorem le_max4_2 (a b c d : Rat) : b ≤ max4 a b c d := by
  unfold max4; grind

private theorem le_max4_3 (a b c d : Rat) : c ≤ max4 a b c d := by
  unfold max4; grind

private theorem le_max4_4 (a b c d : Rat) : d ≤ max4 a b c d := by
  unfold max4; grind

private theorem min4_le_max4 (a b c d : Rat) : min4 a b c d ≤ max4 a b c d :=
  Rat.le_trans (min4_le_1 a b c d) (le_max4_1 a b c d)

/-- Exact four-corner interval multiplication over `Rat`. -/
def QInterval.mul (I J : QInterval) : QInterval where
  lo := min4 (I.lo * J.lo) (I.lo * J.hi) (I.hi * J.lo) (I.hi * J.hi)
  hi := max4 (I.lo * J.lo) (I.lo * J.hi) (I.hi * J.lo) (I.hi * J.hi)
  valid := min4_le_max4 _ _ _ _

/-- Soundness of interval addition. -/
theorem mem_add_sound (I J : QInterval) (x y : Rat)
    (hx : mem x I) (hy : mem y J) :
    mem (x + y) (I.add J) := by
  exact ⟨rat_add_le_add hx.1 hy.1, rat_add_le_add hx.2 hy.2⟩

/-- Soundness of interval negation. -/
theorem mem_neg_sound (I : QInterval) (x : Rat)
    (hx : mem x I) :
    mem (-x) I.neg := by
  exact ⟨Rat.neg_le_neg hx.2, Rat.neg_le_neg hx.1⟩

/-- Soundness of interval subtraction. -/
theorem mem_sub_sound (I J : QInterval) (x y : Rat)
    (hx : mem x I) (hy : mem y J) :
    mem (x - y) (I.sub J) := by
  unfold mem QInterval.sub QInterval.add QInterval.neg at *
  dsimp only
  grind

/-- Soundness of non-negative interval scaling. -/
theorem mem_scalePos_sound (c : Rat) (hc : 0 ≤ c) (I : QInterval) (x : Rat)
    (hx : mem x I) :
    mem (c * x) (I.scalePos c hc) := by
  exact ⟨Rat.mul_le_mul_of_nonneg_left hx.1 hc, Rat.mul_le_mul_of_nonneg_left hx.2 hc⟩

/-- Soundness of four-corner interval multiplication. -/
theorem mem_mul_sound (I J : QInterval) (x y : Rat)
    (hx : mem x I) (hy : mem y J) :
    mem (x * y) (I.mul J) := by
  unfold mem QInterval.mul
  dsimp only
  have hlo : min4 (I.lo * J.lo) (I.lo * J.hi) (I.hi * J.lo) (I.hi * J.hi) ≤ x * y := by
    by_cases hx0 : 0 ≤ x
    · by_cases hy0 : 0 ≤ y
      · have h1 : I.lo * y ≤ x * y := Rat.mul_le_mul_of_nonneg_right hx.1 hy0
        have h2 : I.lo * J.lo ≤ I.lo * y ∨ I.lo * J.hi ≤ I.lo * y := by
          by_cases hIlo : 0 ≤ I.lo
          · left; exact Rat.mul_le_mul_of_nonneg_left hy.1 hIlo
          · right
            have hIlo' : I.lo ≤ 0 := by grind
            exact rat_mul_le_mul_of_nonpos_left hy.2 hIlo'
        rcases h2 with h2l | h2r
        · exact Rat.le_trans (min4_le_1 _ _ _ _) (Rat.le_trans h2l h1)
        · exact Rat.le_trans (min4_le_2 _ _ _ _) (Rat.le_trans h2r h1)
      · have hy0' : y ≤ 0 := by grind
        have h1 : I.hi * y ≤ x * y := rat_mul_le_mul_of_nonpos_right hx.2 hy0'
        have h2 : I.hi * J.lo ≤ I.hi * y := by
          have hIhi : 0 ≤ I.hi := Rat.le_trans hx0 hx.2
          exact Rat.mul_le_mul_of_nonneg_left hy.1 hIhi
        exact Rat.le_trans (min4_le_3 _ _ _ _) (Rat.le_trans h2 h1)
    · have hx0' : x ≤ 0 := by grind
      by_cases hy0 : 0 ≤ y
      · have h1 : I.lo * y ≤ x * y := Rat.mul_le_mul_of_nonneg_right hx.1 hy0
        have h2 : I.lo * J.hi ≤ I.lo * y := by
          have hIlo : I.lo ≤ 0 := Rat.le_trans hx.1 hx0'
          exact rat_mul_le_mul_of_nonpos_left hy.2 hIlo
        exact Rat.le_trans (min4_le_2 _ _ _ _) (Rat.le_trans h2 h1)
      · have hy0' : y ≤ 0 := by grind
        have h1 : I.hi * y ≤ x * y := rat_mul_le_mul_of_nonpos_right hx.2 hy0'
        have h2 : I.hi * J.lo ≤ I.hi * y ∨ I.hi * J.hi ≤ I.hi * y := by
          by_cases hIhi : 0 ≤ I.hi
          · left; exact Rat.mul_le_mul_of_nonneg_left hy.1 hIhi
          · right
            have hIhi' : I.hi ≤ 0 := by grind
            exact rat_mul_le_mul_of_nonpos_left hy.2 hIhi'
        rcases h2 with h2l | h2r
        · exact Rat.le_trans (min4_le_3 _ _ _ _) (Rat.le_trans h2l h1)
        · exact Rat.le_trans (min4_le_4 _ _ _ _) (Rat.le_trans h2r h1)
  have hhi : x * y ≤ max4 (I.lo * J.lo) (I.lo * J.hi) (I.hi * J.lo) (I.hi * J.hi) := by
    by_cases hx0 : 0 ≤ x
    · by_cases hy0 : 0 ≤ y
      · have h1 : x * y ≤ I.hi * y := Rat.mul_le_mul_of_nonneg_right hx.2 hy0
        have hIhi : 0 ≤ I.hi := Rat.le_trans hx0 hx.2
        have h2 : I.hi * y ≤ I.hi * J.hi := Rat.mul_le_mul_of_nonneg_left hy.2 hIhi
        exact Rat.le_trans (Rat.le_trans h1 h2) (le_max4_4 _ _ _ _)
      · have hy0' : y ≤ 0 := by grind
        have h1 : x * y ≤ I.lo * y := rat_mul_le_mul_of_nonpos_right hx.1 hy0'
        have h2 : I.lo * y ≤ I.lo * J.lo ∨ I.lo * y ≤ I.lo * J.hi := by
          by_cases hIlo : 0 ≤ I.lo
          · right; exact Rat.mul_le_mul_of_nonneg_left hy.2 hIlo
          · left
            have hIlo' : I.lo ≤ 0 := by grind
            exact rat_mul_le_mul_of_nonpos_left hy.1 hIlo'
        rcases h2 with h2l | h2r
        · exact Rat.le_trans (Rat.le_trans h1 h2l) (le_max4_1 _ _ _ _)
        · exact Rat.le_trans (Rat.le_trans h1 h2r) (le_max4_2 _ _ _ _)
    · have hx0' : x ≤ 0 := by grind
      by_cases hy0 : 0 ≤ y
      · have h1 : x * y ≤ I.hi * y := Rat.mul_le_mul_of_nonneg_right hx.2 hy0
        have h2 : I.hi * y ≤ I.hi * J.lo ∨ I.hi * y ≤ I.hi * J.hi := by
          by_cases hIhi : 0 ≤ I.hi
          · right; exact Rat.mul_le_mul_of_nonneg_left hy.2 hIhi
          · left
            have hIhi' : I.hi ≤ 0 := by grind
            exact rat_mul_le_mul_of_nonpos_left hy.1 hIhi'
        rcases h2 with h2l | h2r
        · exact Rat.le_trans (Rat.le_trans h1 h2l) (le_max4_3 _ _ _ _)
        · exact Rat.le_trans (Rat.le_trans h1 h2r) (le_max4_4 _ _ _ _)
      · have hy0' : y ≤ 0 := by grind
        have h1 : x * y ≤ I.lo * y := rat_mul_le_mul_of_nonpos_right hx.1 hy0'
        have hIlo : I.lo ≤ 0 := Rat.le_trans hx.1 hx0'
        have h2 : I.lo * y ≤ I.lo * J.lo := rat_mul_le_mul_of_nonpos_left hy.1 hIlo
        exact Rat.le_trans (Rat.le_trans h1 h2) (le_max4_1 _ _ _ _)
  exact ⟨hlo, hhi⟩

/-- Certified strict positivity: if `0 < I.lo`, then every enclosed value is strictly positive. -/
theorem strict_pos_of_lo_pos (I : QInterval) (hpos : 0 < I.lo) (x : Rat) (hx : mem x I) :
    0 < x := by
  unfold mem at hx; grind

/-- Certified zero-exclusion: if `0 < I.lo`, then `0` cannot lie in `I`. -/
theorem zero_not_mem_of_lo_pos (I : QInterval) (hpos : 0 < I.lo) :
    ¬ mem 0 I := by
  intro h0
  have hlt : (0 : Rat) < 0 := strict_pos_of_lo_pos I hpos 0 h0
  grind

/-- Certified strict negativity: if `I.hi < 0`, then every enclosed value is strictly negative. -/
theorem strict_neg_of_hi_neg (I : QInterval) (hneg : I.hi < 0) (x : Rat) (hx : mem x I) :
    x < 0 := by
  unfold mem at hx; grind

/-- Certified strict separation between disjoint intervals. -/
theorem disjoint_strict_sep (I J : QInterval) (hsep : I.hi < J.lo)
    (x y : Rat) (hx : mem x I) (hy : mem y J) :
    x < y := by
  unfold mem at hx hy; grind

/-- Exact Leray self-similar scaling exponents for `u_λ(x,t) = λ^α u(λx, λ^β t)`
    and `p_λ(x,t) = λ^γ p(λx, λ^β t)` in 3D Navier-Stokes. -/
theorem leray_selfsimilar_balance_exponents :
    let α : Rat := 1
    let β : Rat := 2
    let γ : Rat := 2
    -- Exponents of ∂_t u, (u·∇)u, νΔu, ∇p all equal 3
    (α + β = 3) ∧ (2 * α + 1 = 3) ∧ (α + 2 = 3) ∧ (γ + 1 = 3) := by
  grind

/-- Pressure scaling exponent matches convective and diffusive scaling (`γ = 2α = β`). -/
theorem leray_selfsimilar_pressure_balance (α : Rat) :
    let β := α + 1
    let γ := 2 * α
    (α = 1) → (β = 2 ∧ γ = 2 ∧ γ = β) := by
  intro hα
  grind

/-- 3D kinetic energy scaling exponent `2α - 3` equals `-1` at the unique NS scaling `α = 1`
    (energy-supercritical in 3D, contrasting with 2D where `2α - 2 = 0`). -/
theorem leray_selfsimilar_energy_scaling :
    (2 * (1 : Rat) - 3 = -1) ∧ (2 * (1 : Rat) - 2 = 0) := by
  grind

/-- Algebraic scaling obstruction: a strictly positive finite energy `E0 > 0`
    cannot be invariant under non-trivial scaling `λ ≠ 1`. -/
theorem selfsimilar_constant_profile_energy_obstruction (E0 lam : Rat)
    (hE : 0 < E0) (hlam : lam ≠ 1) (hinv : E0 = lam * E0) :
    False := by
  grind

/-- Concrete certified interval witness demonstrating valid arithmetic enclosure
    and strict zero-exclusion on a positive bracket. -/
theorem certified_interval_witness :
    let I : QInterval := ⟨1 / 4, 1 / 2, by grind⟩
    let J : QInterval := ⟨2, 3, by grind⟩
    mem (1 / 3) I ∧
    mem (5 / 2) J ∧
    mem (5 / 6) (I.mul J) ∧
    (0 < (I.mul J).lo) ∧
    ¬ mem 0 (I.mul J) := by
  let I : QInterval := ⟨1 / 4, 1 / 2, by grind⟩
  let J : QInterval := ⟨2, 3, by grind⟩
  have hI : mem (1 / 3) I := by unfold mem; dsimp [I]; grind
  have hJ : mem (5 / 2) J := by unfold mem; dsimp [J]; grind
  have hM : mem ((1 / 3) * (5 / 2)) (I.mul J) := mem_mul_sound I J (1 / 3) (5 / 2) hI hJ
  have hEq : (1 / 3 : Rat) * (5 / 2) = 5 / 6 := by grind
  rw [hEq] at hM
  have hPos : 0 < (I.mul J).lo := by
    unfold QInterval.mul min4; dsimp [I, J]; grind
  exact ⟨hI, hJ, hM, hPos, zero_not_mem_of_lo_pos (I.mul J) hPos⟩

#print axioms NS.SelfSimilarCert.mem_add_sound
#print axioms NS.SelfSimilarCert.mem_neg_sound
#print axioms NS.SelfSimilarCert.mem_sub_sound
#print axioms NS.SelfSimilarCert.mem_scalePos_sound
#print axioms NS.SelfSimilarCert.mem_mul_sound
#print axioms NS.SelfSimilarCert.strict_pos_of_lo_pos
#print axioms NS.SelfSimilarCert.zero_not_mem_of_lo_pos
#print axioms NS.SelfSimilarCert.strict_neg_of_hi_neg
#print axioms NS.SelfSimilarCert.disjoint_strict_sep
#print axioms NS.SelfSimilarCert.leray_selfsimilar_balance_exponents
#print axioms NS.SelfSimilarCert.leray_selfsimilar_pressure_balance
#print axioms NS.SelfSimilarCert.leray_selfsimilar_energy_scaling
#print axioms NS.SelfSimilarCert.selfsimilar_constant_profile_energy_obstruction
#print axioms NS.SelfSimilarCert.certified_interval_witness

end NS.SelfSimilarCert
