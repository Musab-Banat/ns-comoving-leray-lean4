import Init.Data.Rat.Lemmas

/-!
# NS Stage A/B Red-Team Subproblems (Zero-Mathlib Lean 4.36.0)

Standalone algebraic and scaling subproblem certificates over `Rat` (`ℚ`) using
only Lean 4.36.0 Core (`Init.Data.Rat.Lemmas`). No Mathlib, no `sorry`, no
`admit`, no `native_decide`, no `bv_decide`, no `omega`.

Three namespaces corresponding to pages 9–10 of
`Millennium_Problems_Full_Delta_2026-12-26_to_2026-12-27.pdf`:
1. `NS.CFDirectionQ` — Constantin–Fefferman 3D geometric factor and bounds.
2. `NS.CKNScalingQ` — Caffarelli–Kohn–Nirenberg parabolic scaling invariance.
3. `NS.OnsagerExponentQ` — Onsager–Duchon–Robert `1/3` threshold and dyadic
   shell telescoping balance.

Honesty note: These are exact algebraic/scaling subproblem certificates over
`ℚ` in pure Lean 4.36.0 Core; they do NOT solve the Clay Navier–Stokes
Millennium Problem on free `ℝ³`.
-/

namespace NS

/-- Exact rational scalar type from Lean 4.36.0 Core. -/
abbrev Q : Type := Rat

/-! ### Minimal ordered-field helper lemmas for `Q` -/

private theorem q_sq_eq (a : Q) : a ^ 2 = a * a := by
  change a ^ (1 + 1) = a * a
  rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]

private theorem q_sq_nonneg (a : Q) : 0 ≤ a ^ 2 := by
  rw [q_sq_eq]
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have hneg : 0 ≤ -a := by
      have := (Rat.le_iff_sub_nonneg a 0).mp h
      simpa [Rat.sub_eq_add_neg, Rat.zero_add] using this
    have hprod : 0 ≤ (-a) * (-a) := Rat.mul_nonneg hneg hneg
    simpa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using hprod

private theorem q_add_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  grind

private theorem q_mul_le_of_nonneg_of_le_one {a b : Q} (ha : 0 ≤ a) (hb : b ≤ 1) :
    a * b ≤ a := by
  have h1 : 0 ≤ 1 - b := (Rat.le_iff_sub_nonneg b 1).mp hb
  have h2 : 0 ≤ a * (1 - b) := Rat.mul_nonneg ha h1
  have h3 : a * (1 - b) = a - a * b := by
    rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_one, Rat.mul_neg, ← Rat.sub_eq_add_neg]
  rw [h3] at h2
  exact (Rat.le_iff_sub_nonneg (a * b) a).mpr h2

private theorem q_le_of_sub_eq_sq {a b c : Q} (h : b - a = c ^ 2) : a ≤ b := by
  refine (Rat.le_iff_sub_nonneg a b).mpr ?_
  rw [h]
  exact q_sq_nonneg c

/-!
## 1. Constantin–Fefferman Geometric Factor (`NS.CFDirectionQ`)
-/
namespace CFDirectionQ

/-- 3D vector over `Q`. -/
structure Vec3 where
  x : Q
  y : Q
  z : Q
  deriving Repr, DecidableEq

/-- Standard Euclidean dot product in 3D over `Q`. -/
def dot3 (u v : Vec3) : Q :=
  u.x * v.x + u.y * v.y + u.z * v.z

/-- Standard Euclidean cross product in 3D over `Q`. -/
def cross3 (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y,
   u.z * v.x - u.x * v.z,
   u.x * v.y - u.y * v.x⟩

/-- Squared Euclidean norm in 3D over `Q`. -/
def normSq3 (u : Vec3) : Q :=
  dot3 u u

/-- Vector difference in 3D over `Q`. -/
def sub3 (u v : Vec3) : Vec3 :=
  ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

/-- Vector negation in 3D over `Q`. -/
def neg3 (u : Vec3) : Vec3 :=
  ⟨-u.x, -u.y, -u.z⟩

/-- Constantin–Fefferman geometric factor `(ξ × η) · r * (η · r)`. -/
def cfGeomFactor (ξ η r : Vec3) : Q :=
  dot3 (cross3 ξ η) r * dot3 η r

private theorem normSq3_nonneg (u : Vec3) : 0 ≤ normSq3 u := by
  unfold normSq3 dot3
  have h1 : 0 ≤ u.x * u.x := by simpa [q_sq_eq] using q_sq_nonneg u.x
  have h2 : 0 ≤ u.y * u.y := by simpa [q_sq_eq] using q_sq_nonneg u.y
  have h3 : 0 ≤ u.z * u.z := by simpa [q_sq_eq] using q_sq_nonneg u.z
  exact q_add_nonneg (q_add_nonneg h1 h2) h3

/-- If `η = ξ` or `η = -ξ`, then the Constantin–Fefferman geometric factor vanishes. -/
theorem cf_geometric_factor_vanishes_collinear (ξ η r : Vec3)
    (h : η = ξ ∨ η = neg3 ξ) : cfGeomFactor ξ η r = 0 := by
  rcases h with h | h
  · rw [h]
    unfold cfGeomFactor dot3 cross3
    grind
  · rw [h]
    unfold cfGeomFactor dot3 cross3 neg3
    grind

/-- Lagrange's identity in 3D: `|ξ × η|² + (ξ · η)² = |ξ|² |η|²`. -/
theorem lagrange_identity_3d (ξ η : Vec3) :
    normSq3 (cross3 ξ η) + (dot3 ξ η) ^ 2 = normSq3 ξ * normSq3 η := by
  unfold normSq3 dot3 cross3
  rw [q_sq_eq]
  grind

/-- Exact identity and inequality for unit vectors:
    `|ξ - η|² - |ξ × η|² = (1 - ξ · η)²` and `|ξ × η|² ≤ |ξ - η|²`. -/
theorem cf_unit_cross_le_direction_diff_sq (ξ η : Vec3)
    (hξ : normSq3 ξ = 1) (hη : normSq3 η = 1) :
    normSq3 (sub3 ξ η) - normSq3 (cross3 ξ η) = (1 - dot3 ξ η) ^ 2 ∧
    normSq3 (cross3 ξ η) ≤ normSq3 (sub3 ξ η) := by
  have hlag : normSq3 (cross3 ξ η) + (dot3 ξ η) ^ 2 = 1 := by
    have := lagrange_identity_3d ξ η
    rw [hξ, hη, Rat.mul_one] at this
    exact this
  have hsub_eq : normSq3 (sub3 ξ η) = 2 - 2 * dot3 ξ η := by
    have h_exp : normSq3 (sub3 ξ η) = normSq3 ξ - 2 * dot3 ξ η + normSq3 η := by
      unfold normSq3 sub3 dot3
      grind
    rw [h_exp, hξ, hη]
    grind
  have hid : normSq3 (sub3 ξ η) - normSq3 (cross3 ξ η) = (1 - dot3 ξ η) ^ 2 := by
    rw [hsub_eq, q_sq_eq]
    rw [q_sq_eq] at hlag
    grind
  exact ⟨hid, q_le_of_sub_eq_sq hid⟩

/-- Cauchy–Schwarz inequality in 3D over `Q`, derived directly from Lagrange's identity. -/
theorem cauchy_schwarz_3d (u v : Vec3) :
    (dot3 u v) ^ 2 ≤ normSq3 u * normSq3 v := by
  have hlag := lagrange_identity_3d u v
  have hnonneg : 0 ≤ normSq3 (cross3 u v) := normSq3_nonneg (cross3 u v)
  refine (Rat.le_iff_sub_nonneg ((dot3 u v) ^ 2) (normSq3 u * normSq3 v)).mpr ?_
  have hdiff : normSq3 u * normSq3 v - (dot3 u v) ^ 2 = normSq3 (cross3 u v) := by
    rw [← hlag]
    grind
  rw [hdiff]
  exact hnonneg

/-- For unit vectors `ξ, η, r`, the squared Constantin–Fefferman geometric factor satisfies
    `((ξ × η) · r * (η · r))² ≤ |ξ × η|² ≤ |ξ - η|²`. -/
theorem cf_geometric_factor_sq_le_direction_diff_sq (ξ η r : Vec3)
    (hξ : normSq3 ξ = 1) (hη : normSq3 η = 1) (hr : normSq3 r = 1) :
    (cfGeomFactor ξ η r) ^ 2 ≤ normSq3 (cross3 ξ η) ∧
    normSq3 (cross3 ξ η) ≤ normSq3 (sub3 ξ η) := by
  have hcs1 : (dot3 (cross3 ξ η) r) ^ 2 ≤ normSq3 (cross3 ξ η) := by
    have := cauchy_schwarz_3d (cross3 ξ η) r
    rw [hr, Rat.mul_one] at this
    exact this
  have hcs2 : (dot3 η r) ^ 2 ≤ 1 := by
    have := cauchy_schwarz_3d η r
    rw [hη, hr, Rat.mul_one] at this
    exact this
  have hcf_eq : (cfGeomFactor ξ η r) ^ 2 =
      (dot3 (cross3 ξ η) r) ^ 2 * (dot3 η r) ^ 2 := by
    unfold cfGeomFactor
    rw [q_sq_eq, q_sq_eq, q_sq_eq]
    grind
  have hstep1 : (cfGeomFactor ξ η r) ^ 2 ≤ (dot3 (cross3 ξ η) r) ^ 2 := by
    rw [hcf_eq]
    exact q_mul_le_of_nonneg_of_le_one (q_sq_nonneg _) hcs2
  have hbound : (cfGeomFactor ξ η r) ^ 2 ≤ normSq3 (cross3 ξ η) :=
    Rat.le_trans hstep1 hcs1
  have hstep2 : normSq3 (cross3 ξ η) ≤ normSq3 (sub3 ξ η) :=
    (cf_unit_cross_le_direction_diff_sq ξ η hξ hη).2
  exact ⟨hbound, hstep2⟩

end CFDirectionQ

/-!
## 2. Caffarelli–Kohn–Nirenberg Parabolic Scaling (`NS.CKNScalingQ`)
-/
namespace CKNScalingQ

/-- Spatial dimension `d = 3`. -/
def dSpace : Q := 3

/-- Parabolic dimension `d_par = d + 2 = 5`. -/
def dPar : Q := 5

/-- Exact scaling invariance of the four CKN local quantities `A, C, D, E`. -/
theorem ckn_local_quantities_scale_invariant :
    (-1 + dPar + 2 * (-2) = 0) ∧
    (-2 + dPar + 3 * (-1) = 0) ∧
    (-2 + dPar + (3 / 2 : Q) * (-2) = 0) ∧
    (-1 + dSpace + 2 * (-1) = 0) := by
  unfold dPar dSpace
  grind

/-- For `q > 0`, the CKN force exponent `2 - 5/q` is strictly positive iff `q > 5/2`. -/
theorem ckn_force_subcritical_iff_gt_five_halves (q : Q) (hq : 0 < q) :
    0 < 2 - 5 / q ↔ (5 / 2 : Q) < q := by
  have hq_ne : q ≠ 0 := by
    intro h
    rw [h] at hq
    exact Rat.lt_irrefl hq
  have hmul : (2 - 5 / q) * q = 2 * q - 5 := by
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.div_def, Rat.mul_assoc,
        Rat.inv_mul_cancel q hq_ne, Rat.mul_one, ← Rat.sub_eq_add_neg]
  have h_pos_iff : ∀ a b : Q, 0 < b → (0 < a ↔ 0 < a * b) := by
    intro a b hb
    constructor
    · intro ha
      exact Rat.mul_pos ha hb
    · intro hab
      have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
      have hne : b ≠ 0 := by
        intro h
        rw [h] at hb
        exact Rat.lt_irrefl hb
      have := Rat.mul_pos hab hinv
      rw [Rat.mul_assoc, Rat.mul_inv_cancel b hne, Rat.mul_one] at this
      exact this
  rw [h_pos_iff (2 - 5 / q) q hq, hmul]
  have h_two_pos : (0 : Q) < 2 := by decide
  constructor
  · intro h
    have h1 : (5 : Q) < 2 * q := (Rat.lt_iff_sub_pos 5 (2 * q)).mpr h
    have h2 : (5 / 2 : Q) < (2 * q) / 2 := by
      rw [Rat.div_def, Rat.div_def]
      exact Rat.mul_lt_mul_of_pos_right h1 (Rat.inv_pos.mpr h_two_pos)
    have hcancel : (2 * q) / 2 = q := by
      rw [Rat.div_def, Rat.mul_comm 2 q, Rat.mul_assoc,
          Rat.mul_inv_cancel 2 (by decide), Rat.mul_one]
    rw [hcancel] at h2
    exact h2
  · intro h
    have h1 : (5 / 2 : Q) * 2 < q * 2 :=
      Rat.mul_lt_mul_of_pos_right h h_two_pos
    have hcancel : (5 / 2 : Q) * 2 = 5 := by grind
    rw [hcancel, Rat.mul_comm q 2] at h1
    exact (Rat.lt_iff_sub_pos 5 (2 * q)).mp h1

/-- Exact 1D gap between CKN partial regularity (`α = 1`) and full regularity (`α = 0`),
    together with the critical energy scaling gap `dSpace - 2 = 1 > 0`. -/
theorem ckn_one_dimensional_parabolic_gap :
    (1 : Q) - 0 = 1 ∧ dSpace - 2 = 1 ∧ (0 : Q) < dSpace - 2 := by
  unfold dSpace
  grind

end CKNScalingQ

/-!
## 3. Onsager–Duchon–Robert Exponent & Dyadic Shell Balance (`NS.OnsagerExponentQ`)
-/
namespace OnsagerExponentQ

/-- Recursive prefix sum `∑_{j=0}^{n-1} f(j)` over `Q`. -/
def sumRange (f : Nat → Q) : Nat → Q
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- Onsager–Duchon–Robert flux exponent threshold: `3α - 1 > 0 ↔ α > 1/3`. -/
theorem onsager_flux_vanishes_iff_gt_one_third (α : Q) :
    0 < 3 * α - 1 ↔ (1 / 3 : Q) < α := by
  have h3_pos : (0 : Q) < 3 := by decide
  constructor
  · intro h
    have h1 : (1 : Q) < 3 * α := (Rat.lt_iff_sub_pos 1 (3 * α)).mpr h
    have h2 : (1 / 3 : Q) < (3 * α) / 3 := by
      rw [Rat.div_def, Rat.div_def]
      exact Rat.mul_lt_mul_of_pos_right h1 (Rat.inv_pos.mpr h3_pos)
    have hcancel : (3 * α) / 3 = α := by
      rw [Rat.div_def, Rat.mul_comm 3 α, Rat.mul_assoc,
          Rat.mul_inv_cancel 3 (by decide), Rat.mul_one]
    rw [hcancel] at h2
    exact h2
  · intro h
    have h1 : (1 / 3 : Q) * 3 < α * 3 :=
      Rat.mul_lt_mul_of_pos_right h h3_pos
    have hcancel : (1 / 3 : Q) * 3 = 1 := by grind
    rw [hcancel, Rat.mul_comm α 3] at h1
    exact (Rat.lt_iff_sub_pos 1 (3 * α)).mp h1

/-- Exact dyadic shell telescoping energy-flux balance:
    if `dE j = Pi j - Pi (j+1) - D j` for all `j`, then `∑_{j=0}^{N-1} (dE j + D j) = Pi 0 - Pi N`. -/
theorem dyadic_shell_telescoping_balance (dE Pi D : Nat → Q)
    (hbal : ∀ j, dE j = Pi j - Pi (j + 1) - D j) (N : Nat) :
    sumRange (fun j => dE j + D j) N = Pi 0 - Pi N := by
  induction N with
  | zero =>
    unfold sumRange
    rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
  | succ n ih =>
    unfold sumRange
    rw [ih, hbal n]
    grind

/-- Inviscid stationary conservation: if `D j = 0` and `dE j = 0` for all `j`,
    then `Pi N = Pi 0` for all `N`. -/
theorem dyadic_inviscid_flux_conservation (dE Pi D : Nat → Q)
    (hbal : ∀ j, dE j = Pi j - Pi (j + 1) - D j)
    (hinv : ∀ j, D j = 0 ∧ dE j = 0) (N : Nat) :
    Pi N = Pi 0 := by
  have hzero : sumRange (fun j => dE j + D j) N = 0 := by
    induction N with
    | zero => rfl
    | succ n ih =>
      unfold sumRange
      rw [ih, (hinv n).2, (hinv n).1, Rat.add_zero, Rat.add_zero]
  have htel := dyadic_shell_telescoping_balance dE Pi D hbal N
  rw [hzero] at htel
  have hsub : Pi 0 - Pi N = 0 := htel.symm
  grind

end OnsagerExponentQ

end NS

/-! ### Axiom Audit for Every Public Theorem -/

#print axioms NS.CFDirectionQ.cf_geometric_factor_vanishes_collinear
#print axioms NS.CFDirectionQ.lagrange_identity_3d
#print axioms NS.CFDirectionQ.cf_unit_cross_le_direction_diff_sq
#print axioms NS.CFDirectionQ.cauchy_schwarz_3d
#print axioms NS.CFDirectionQ.cf_geometric_factor_sq_le_direction_diff_sq

#print axioms NS.CKNScalingQ.ckn_local_quantities_scale_invariant
#print axioms NS.CKNScalingQ.ckn_force_subcritical_iff_gt_five_halves
#print axioms NS.CKNScalingQ.ckn_one_dimensional_parabolic_gap

#print axioms NS.OnsagerExponentQ.onsager_flux_vanishes_iff_gt_one_third
#print axioms NS.OnsagerExponentQ.dyadic_shell_telescoping_balance
#print axioms NS.OnsagerExponentQ.dyadic_inviscid_flux_conservation
