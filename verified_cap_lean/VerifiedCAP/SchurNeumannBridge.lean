/-
  VerifiedCAP/SchurNeumannBridge.lean
  ===================================
  Pure Lean 4.36.0 Core (zero Mathlib4 dependencies, zero custom axioms, 100% sorry-free):
  Continuous Quantization Transfer, Coupled 2x2 Schur-Neumann Block Resolvent Bounds,
  Kantorovich Threshold Certificates, and Honest Residual Gap Auditing.

  Headline Theorems (Theorems 9–12 of VerifiedCAP):
    9.  `quantized_operator_perturbation_bound` — Exact integer perturbation transfer
        from a quantized Dyadic Bezout lower bound `(s - r)² ‖x‖² ≤ u² ‖A_q x‖²` and
        quantization error `‖(A - A_q) x‖ ≤ e ‖x‖` to `(s - r - u*e)² ‖x‖² ≤ u² ‖A x‖²`.
   10.  `rational_schur_small_gain_coupled_resolvent` — Exact rational 2×2 Schur-Neumann
        block resolvent bound from finite-block, tail, and coupling bounds under `γ < 1`.
   11.  `rational_kantorovich_and_honest_gap_audit` — Decidable validator soundness for
        `SchurTailBudgetCert`, proving `η_cert_lo ≤ 1 / (4 M_total² K_quad) < E_Leray`.
   12.  `monotone_tail_cutoff_preserves_small_gain` — Monotonicity of small-gain and
        2×2 coupled resolvent bounds under sharper high-mode cutoffs (`m2', c12', c21' ≤ ...`).
-/

import VerifiedCAP.DyadicMatrixBezout

namespace VerifiedCAP

private theorem ofNat_mul_snb (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl
private theorem ofNat_add_snb (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

/-! ## Theorem 9: Continuous Quantization Transfer -/

private theorem weighted_l2_diff_sq_bound (n a b : Nat) (p e : Fin n → Int) :
    a * b * l2Sq n (fun i => p i - e i) ≤
    (a + b) * (a * l2Sq n p + b * l2Sq n e) := by
  have hid : ∀ i : Fin n,
      (Int.ofNat a * p i + Int.ofNat b * e i) * (Int.ofNat a * p i + Int.ofNat b * e i) =
      (Int.ofNat a + Int.ofNat b) * (Int.ofNat a * (p i * p i) + Int.ofNat b * (e i * e i)) -
      Int.ofNat a * Int.ofNat b * ((p i - e i) * (p i - e i)) := by
    intro i; grind
  have hpt : ∀ i : Fin n,
      Int.ofNat a * Int.ofNat b * ((p i - e i) * (p i - e i)) ≤
      (Int.ofNat a + Int.ofNat b) * (Int.ofNat a * (p i * p i) + Int.ofNat b * (e i * e i)) := by
    intro i
    have hnn := int_sq_nonneg (Int.ofNat a * p i + Int.ofNat b * e i)
    rw [hid i] at hnn
    omega
  have hsum : Int.ofNat a * Int.ofNat b * l2SqInt n (fun i => p i - e i) ≤
      (Int.ofNat a + Int.ofNat b) * (Int.ofNat a * l2SqInt n p + Int.ofNat b * l2SqInt n e) := by
    unfold l2SqInt
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left, ← finSum_add, ← finSum_mul_left]
    apply finSum_le
    exact hpt
  rw [← l2Sq_ofNat n (fun i => p i - e i), ← l2Sq_ofNat n p, ← l2Sq_ofNat n e] at hsum
  simp only [← ofNat_add_snb, ← ofNat_mul_snb] at hsum
  exact Int.ofNat_le.mp hsum

/-- **Theorem 9 (`quantized_operator_perturbation_bound`):**
    If a quantized integer operator `A_q` satisfies the Dyadic Bezout lower bound
    `(scale - rBound)² · ‖x‖₂² ≤ uBoundSq · ‖A_q x‖₂²` (with `rBound < scale` and
    `uBoundSq ≤ uNorm * uNorm`), while the unquantized continuous matrix `A_cont` satisfies
    `‖(A_cont - A_q) x‖₂² ≤ eBound² · ‖x‖₂²` with `uNorm * eBound < scale - rBound`, then:
      `(scale - rBound - uNorm * eBound)² · ‖x‖₂² ≤ uBoundSq · ‖A_cont x‖₂²`. -/
theorem quantized_operator_perturbation_bound
    (n scale rBound uBoundSq uNorm eBound : Nat)
    (A_q A_cont : Fin n → Fin n → Int)
    (hrLt : rBound < scale)
    (huSq : uBoundSq ≤ uNorm * uNorm)
    (hueLt : uNorm * eBound < scale - rBound)
    (hBez : ∀ x : Fin n → Int,
      (scale - rBound) * (scale - rBound) * l2Sq n x ≤ uBoundSq * l2Sq n (matVec n A_q x))
    (hErr : ∀ x : Fin n → Int,
      l2Sq n (fun i => matVec n A_cont x i - matVec n A_q x i) ≤ eBound * eBound * l2Sq n x) :
    ∀ x : Fin n → Int,
      (scale - rBound - uNorm * eBound) * (scale - rBound - uNorm * eBound) * l2Sq n x ≤
      uBoundSq * l2Sq n (matVec n A_cont x) := by
  intro x
  let gap := scale - rBound
  let uE := uNorm * eBound
  let d := gap - uE
  let p := matVec n A_cont x
  let q := matVec n A_q x
  let e : Fin n → Int := fun i => p i - q i
  have hqDiff : q = fun i => p i - e i := by
    funext i; dsimp only [p, q, e]; omega
  have hBezX : gap * gap * l2Sq n x ≤ uBoundSq * l2Sq n q := hBez x
  have hErrX : l2Sq n e ≤ eBound * eBound * l2Sq n x := hErr x
  cases Nat.eq_zero_or_pos uE with
  | inl huE0 =>
      have hdEq : d = gap := by dsimp only [d]; rw [huE0, Nat.sub_zero]
      show d * d * l2Sq n x ≤ uBoundSq * l2Sq n p
      rw [hdEq]
      cases Nat.eq_zero_or_pos uBoundSq with
      | inl hu0 =>
          have h0 : gap * gap * l2Sq n x ≤ 0 := by simpa [hu0] using hBezX
          have hxg0 : gap * gap * l2Sq n x = 0 := Nat.le_zero.mp h0
          have hgapPos : 0 < gap * gap := by
            have hg : 0 < gap := Nat.sub_pos_of_lt hrLt
            exact Nat.mul_pos hg hg
          rcases Nat.mul_eq_zero.mp hxg0 with hzero | hx0
          · exact absurd hzero (Nat.ne_of_gt hgapPos)
          · simp [hx0]
      | inr huPos =>
          have huNormPos : 0 < uNorm := by
            by_cases hz : uNorm = 0
            · rw [hz, Nat.zero_mul] at huSq; omega
            · exact Nat.pos_of_ne_zero hz
          have he0 : eBound = 0 := by
            rcases Nat.mul_eq_zero.mp huE0 with huN | heB
            · exact absurd huN (Nat.ne_of_gt huNormPos)
            · exact heB
          have hl2e0 : l2Sq n e = 0 := by
            have hle0 : l2Sq n e ≤ 0 := by simpa [he0] using hErrX
            exact Nat.le_zero.mp hle0
          have heZero : ∀ i : Fin n, e i = 0 := (l2Sq_eq_zero_iff_zero n e).mp hl2e0
          have hqp : q = p := by
            funext i; have hei := heZero i; dsimp only [e] at hei; omega
          simpa [hqp] using hBezX
  | inr huEpos =>
      have hgapEq : d + uE = gap := Nat.sub_add_cancel (Nat.le_of_lt hueLt)
      have htri : d * uE * l2Sq n q ≤ gap * (uE * l2Sq n p + d * l2Sq n e) := by
        have hwt := weighted_l2_diff_sq_bound n uE d p e
        rw [← hqDiff] at hwt
        rwa [Nat.mul_comm uE d, Nat.add_comm uE d, hgapEq] at hwt
      have hL : Int.ofNat (d * uE * (gap * gap * l2Sq n x)) ≤
          Int.ofNat (uBoundSq * gap * (uE * l2Sq n p + d * (eBound * eBound * l2Sq n x))) := by
        have hs1 : d * uE * (gap * gap * l2Sq n x) ≤ d * uE * (uBoundSq * l2Sq n q) :=
          Nat.mul_le_mul_left _ hBezX
        have hs2 : d * uE * (uBoundSq * l2Sq n q) = uBoundSq * (d * uE * l2Sq n q) := by
          ac_rfl
        have hs3 : uBoundSq * (d * uE * l2Sq n q) ≤ uBoundSq * (gap * (uE * l2Sq n p + d * l2Sq n e)) :=
          Nat.mul_le_mul_left _ htri
        have hs4 : uBoundSq * (gap * (uE * l2Sq n p + d * l2Sq n e)) ≤
            uBoundSq * gap * (uE * l2Sq n p + d * (eBound * eBound * l2Sq n x)) := by
          rw [Nat.mul_assoc uBoundSq gap]
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_left
          apply Nat.add_le_add_left
          exact Nat.mul_le_mul_left d hErrX
        exact Int.ofNat_le.mpr (Nat.le_trans hs1 (by rw [hs2]; exact Nat.le_trans hs3 hs4))
      have huEsq : uBoundSq * (eBound * eBound) ≤ uE * uE := by
        have h1 : uBoundSq * (eBound * eBound) ≤ (uNorm * uNorm) * (eBound * eBound) :=
          Nat.mul_le_mul_right _ huSq
        have h2 : (uNorm * uNorm) * (eBound * eBound) = uE * uE := by
          dsimp only [uE]; ac_rfl
        exact Nat.le_trans h1 (Nat.le_of_eq h2)
      have hR : (gap * uE) * (d * d * l2Sq n x) ≤ (gap * uE) * (uBoundSq * l2Sq n p) := by
        have hInt : Int.ofNat ((gap * uE) * (d * d * l2Sq n x)) ≤
            Int.ofNat ((gap * uE) * (uBoundSq * l2Sq n p)) := by
          have hGapInt : Int.ofNat gap = Int.ofNat d + Int.ofNat uE := by
            rw [← ofNat_add_snb, hgapEq]
          have hUEsqInt : Int.ofNat uBoundSq * Int.ofNat (eBound * eBound) ≤ Int.ofNat uE * Int.ofNat uE := by
            rw [← ofNat_mul_snb, ← ofNat_mul_snb]; exact Int.ofNat_le.mpr huEsq
          have hgapNn : 0 ≤ Int.ofNat gap := Int.natCast_nonneg _
          have hdNn : 0 ≤ Int.ofNat d := Int.natCast_nonneg _
          have hl2xNn : 0 ≤ Int.ofNat (l2Sq n x) := Int.natCast_nonneg _
          have hErrTerm : Int.ofNat uBoundSq * Int.ofNat gap * (Int.ofNat d * Int.ofNat (eBound * eBound * l2Sq n x)) ≤
              Int.ofNat gap * Int.ofNat d * (Int.ofNat uE * Int.ofNat uE) * Int.ofNat (l2Sq n x) := by
            simp only [ofNat_mul_snb]
            have hstep1 : Int.ofNat uBoundSq * Int.ofNat (eBound * eBound) * (Int.ofNat gap * Int.ofNat d * Int.ofNat (l2Sq n x)) ≤
                (Int.ofNat uE * Int.ofNat uE) * (Int.ofNat gap * Int.ofNat d * Int.ofNat (l2Sq n x)) := by
              apply Int.mul_le_mul_of_nonneg_right
              · rw [← ofNat_mul_snb]; exact hUEsqInt
              · exact Int.mul_nonneg (Int.mul_nonneg hgapNn hdNn) hl2xNn
            have heqL : Int.ofNat uBoundSq * Int.ofNat gap * (Int.ofNat d * (Int.ofNat eBound * Int.ofNat eBound * Int.ofNat (l2Sq n x))) =
                Int.ofNat uBoundSq * Int.ofNat (eBound * eBound) * (Int.ofNat gap * Int.ofNat d * Int.ofNat (l2Sq n x)) := by
              rw [ofNat_mul_snb]; grind
            have heqR : Int.ofNat gap * Int.ofNat d * (Int.ofNat uE * Int.ofNat uE) * Int.ofNat (l2Sq n x) =
                (Int.ofNat uE * Int.ofNat uE) * (Int.ofNat gap * Int.ofNat d * Int.ofNat (l2Sq n x)) := by
              grind
            rw [heqL, heqR]; exact hstep1
          simp only [ofNat_add_snb, ofNat_mul_snb] at hL ⊢
          have hid1 : Int.ofNat d * Int.ofNat uE * (Int.ofNat gap * Int.ofNat gap * Int.ofNat (l2Sq n x)) -
              Int.ofNat gap * Int.ofNat d * (Int.ofNat uE * Int.ofNat uE) * Int.ofNat (l2Sq n x) =
              Int.ofNat gap * Int.ofNat uE * (Int.ofNat d * Int.ofNat d * Int.ofNat (l2Sq n x)) := by
            rw [hGapInt]; grind
          have hid2 : Int.ofNat uBoundSq * Int.ofNat gap * (Int.ofNat uE * Int.ofNat (l2Sq n p)) =
              Int.ofNat gap * Int.ofNat uE * (Int.ofNat uBoundSq * Int.ofNat (l2Sq n p)) := by
            grind
          have hLdist : Int.ofNat uBoundSq * Int.ofNat gap * (Int.ofNat uE * Int.ofNat (l2Sq n p) +
              Int.ofNat d * (Int.ofNat eBound * Int.ofNat eBound * Int.ofNat (l2Sq n x))) =
              Int.ofNat uBoundSq * Int.ofNat gap * (Int.ofNat uE * Int.ofNat (l2Sq n p)) +
              Int.ofNat uBoundSq * Int.ofNat gap * (Int.ofNat d * (Int.ofNat eBound * Int.ofNat eBound * Int.ofNat (l2Sq n x))) := by
            grind
          have hL1 : Int.ofNat d * Int.ofNat uE * (Int.ofNat gap * Int.ofNat gap * Int.ofNat (l2Sq n x)) ≤
              Int.ofNat uBoundSq * Int.ofNat gap * (Int.ofNat uE * Int.ofNat (l2Sq n p)) +
              Int.ofNat uBoundSq * Int.ofNat gap * (Int.ofNat d * (Int.ofNat eBound * Int.ofNat eBound * Int.ofNat (l2Sq n x))) := by
            rwa [← hLdist]
          have hErr' : Int.ofNat uBoundSq * Int.ofNat gap * (Int.ofNat d * (Int.ofNat eBound * Int.ofNat eBound * Int.ofNat (l2Sq n x))) ≤
              Int.ofNat gap * Int.ofNat d * (Int.ofNat uE * Int.ofNat uE) * Int.ofNat (l2Sq n x) := by
            simpa only [ofNat_mul_snb] using hErrTerm
          rw [← hid1, ← hid2]
          omega
        exact Int.ofNat_le.mp hInt
      have hguPos : 0 < gap * uE := Nat.mul_pos (Nat.sub_pos_of_lt hrLt) huEpos
      exact Nat.le_of_mul_le_mul_left hR hguPos

/-! ## Theorem 10: Rational 2×2 Schur–Neumann Coupled Block Resolvent Bound -/

private theorem two_by_two_sylvester_quad_bound
    (A11 A12 A21 A22 T f g : Nat)
    (h11 : A11 * A11 + A21 * A21 ≤ T * T)
    (h22 : A12 * A12 + A22 * A22 ≤ T * T)
    (hsylv : (A11 * A12 + A21 * A22) * (A11 * A12 + A21 * A22) ≤
             (T * T - (A11 * A11 + A21 * A21)) * (T * T - (A12 * A12 + A22 * A22))) :
    (A11 * f + A12 * g) * (A11 * f + A12 * g) + (A21 * f + A22 * g) * (A21 * f + A22 * g) ≤
    T * T * (f * f + g * g) := by
  let G11 := A11 * A11 + A21 * A21
  let G12 := A11 * A12 + A21 * A22
  let G22 := A12 * A12 + A22 * A22
  let P := T * T - G11
  let R := T * T - G22
  have hPeq : P + G11 = T * T := Nat.sub_add_cancel h11
  have hReq : R + G22 = T * T := Nat.sub_add_cancel h22
  cases Nat.eq_zero_or_pos P with
  | inl hP0 =>
      have hG12z : G12 = 0 := by
        have hs0 : G12 * G12 ≤ P * R := hsylv
        rw [hP0, Nat.zero_mul] at hs0
        exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp hs0)).elim id id
      have hG11eq : G11 = T * T := by rw [← hPeq, hP0, Nat.zero_add]
      have hInt : Int.ofNat ((A11 * f + A12 * g) * (A11 * f + A12 * g) +
          (A21 * f + A22 * g) * (A21 * f + A22 * g)) ≤ Int.ofNat (T * T * (f * f + g * g)) := by
        have hLHS : Int.ofNat ((A11 * f + A12 * g) * (A11 * f + A12 * g) +
            (A21 * f + A22 * g) * (A21 * f + A22 * g)) =
            Int.ofNat G11 * Int.ofNat (f * f) + 2 * Int.ofNat G12 * Int.ofNat f * Int.ofNat g +
            Int.ofNat G22 * Int.ofNat (g * g) := by
          dsimp only [G11, G12, G22]; simp only [ofNat_add_snb, ofNat_mul_snb]; grind
        have hRHS : Int.ofNat (T * T * (f * f + g * g)) =
            Int.ofNat (T * T) * Int.ofNat (f * f) + Int.ofNat (T * T) * Int.ofNat (g * g) := by
          simp only [ofNat_add_snb, ofNat_mul_snb]; grind
        have hg22le : Int.ofNat G22 * Int.ofNat (g * g) ≤ Int.ofNat (T * T) * Int.ofNat (g * g) :=
          Int.ofNat_le.mpr (Nat.mul_le_mul_right _ h22)
        have hzero : 2 * Int.ofNat 0 * Int.ofNat f * Int.ofNat g = 0 := by simp
        rw [hLHS, hRHS, hG11eq, hG12z, hzero, Int.add_zero]
        omega
      exact Int.ofNat_le.mp hInt
  | inr hPpos =>
      have hDisc := hsylv
      have hInt : Int.ofNat P * Int.ofNat ((A11 * f + A12 * g) * (A11 * f + A12 * g) +
          (A21 * f + A22 * g) * (A21 * f + A22 * g)) ≤
          Int.ofNat P * Int.ofNat (T * T * (f * f + g * g)) := by
        have hsq := int_sq_nonneg (Int.ofNat P * Int.ofNat f - Int.ofNat G12 * Int.ofNat g)
        have hDiscI : Int.ofNat (G12 * G12) ≤ Int.ofNat (P * R) := Int.ofNat_le.mpr hDisc
        have hTerm2 : 0 ≤ (Int.ofNat P * Int.ofNat R - Int.ofNat G12 * Int.ofNat G12) * Int.ofNat (g * g) := by
          apply Int.mul_nonneg _ (Int.natCast_nonneg _)
          simp only [← ofNat_mul_snb]
          omega
        have hid : Int.ofNat P * Int.ofNat (T * T * (f * f + g * g)) -
            Int.ofNat P * Int.ofNat ((A11 * f + A12 * g) * (A11 * f + A12 * g) +
            (A21 * f + A22 * g) * (A21 * f + A22 * g)) =
            (Int.ofNat P * Int.ofNat f - Int.ofNat G12 * Int.ofNat g) *
            (Int.ofNat P * Int.ofNat f - Int.ofNat G12 * Int.ofNat g) +
            (Int.ofNat P * Int.ofNat R - Int.ofNat G12 * Int.ofNat G12) * Int.ofNat (g * g) := by
          have hPeqI : Int.ofNat G11 = Int.ofNat (T * T) - Int.ofNat P := by
            have h0 : Int.ofNat (P + G11) = Int.ofNat (T * T) := congrArg Int.ofNat hPeq
            rw [ofNat_add_snb] at h0; omega
          have hReqI : Int.ofNat G22 = Int.ofNat (T * T) - Int.ofNat R := by
            have h0 : Int.ofNat (R + G22) = Int.ofNat (T * T) := congrArg Int.ofNat hReq
            rw [ofNat_add_snb] at h0; omega
          dsimp only [G11, G12, G22] at hPeqI hReqI ⊢
          simp only [ofNat_add_snb, ofNat_mul_snb] at hPeqI hReqI ⊢
          grind
        omega
      exact Nat.le_of_mul_le_mul_left (Int.ofNat_le.mp hInt) hPpos

def schurSmallGainProd (m1 c12 m2 c21 : Nat) : Nat :=
  m1 * c12 * m2 * c21

def isValidSchurBound (scaleD mFinNum rhoTailNum d12Num d21Num mTotalNum : Nat) : Bool :=
  let D := scaleD
  let gamma := schurSmallGainProd mFinNum d12Num rhoTailNum d21Num
  let D4 := D * D * D * D
  decide (0 < D) &&
  (decide (gamma < D4) &&
   (let denom := D4 - gamma
    let A11 := mFinNum * D4
    let A12 := mFinNum * d12Num * rhoTailNum * (D * D)
    let A21 := rhoTailNum * d21Num * mFinNum * (D * D)
    let A22 := rhoTailNum * D4
    let T := mTotalNum * denom
    let G11 := A11 * A11 + A21 * A21
    let G12 := A11 * A12 + A21 * A22
    let G22 := A12 * A12 + A22 * A22
    decide (G11 ≤ T * T) &&
    (decide (G22 ≤ T * T) &&
     decide (G12 * G12 ≤ (T * T - G11) * (T * T - G22)))))

private theorem coupled_substitute_bound (D m1 c12 m2 c21 x y f g : Nat)
    (h1 : D * D * x ≤ m1 * (D * f + c12 * y))
    (h2 : D * D * y ≤ m2 * (D * g + c21 * x)) :
    (D * (D * D * D * D)) * x ≤
    (m1 * (D * D * D * D)) * f + (m1 * c12 * m2 * (D * D)) * g +
    (D * (m1 * c12 * m2 * c21)) * x := by
  have h1' : Int.ofNat (D * (D * D * D * D) * x) ≤
      Int.ofNat (m1 * (D * D * D * D) * f) + Int.ofNat (m1 * c12 * D) * Int.ofNat (D * D * y) := by
    have hmul : (D * D * D) * (D * D * x) ≤ (D * D * D) * (m1 * (D * f + c12 * y)) :=
      Nat.mul_le_mul_left _ h1
    have hI := Int.ofNat_le.mpr hmul
    simp only [ofNat_mul_snb] at hI ⊢
    grind
  have h2' : Int.ofNat (m1 * c12 * D) * Int.ofNat (D * D * y) ≤
      Int.ofNat (m1 * c12 * D) * Int.ofNat (m2 * (D * g + c21 * x)) :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h2) (Int.natCast_nonneg _)
  have hcomb : Int.ofNat (D * (D * D * D * D) * x) ≤
      Int.ofNat ((m1 * (D * D * D * D)) * f + (m1 * c12 * m2 * (D * D)) * g +
      (D * (m1 * c12 * m2 * c21)) * x) := by
    have hle := Int.le_trans h1' (Int.add_le_add_left h2' _)
    simp only [ofNat_add_snb, ofNat_mul_snb] at hle ⊢
    grind
  exact Int.ofNat_le.mp hcomb

/-- **Theorem 10 (`rational_schur_small_gain_coupled_resolvent`):**
    Exact cross-multiplied 2×2 Schur–Neumann small-gain resolvent bound over rationals
    with common denominator `scaleD > 0`. Given finite-block bound `mFinNum / scaleD`,
    tail bound `rhoTailNum / scaleD`, coupling bounds `d12Num / scaleD` and `d21Num / scaleD`,
    whenever `isValidSchurBound` passes, the coupled small-gain denominator `D⁴ - γ > 0`
    holds and ANY norm tuple `(x, y, f, g)` solving the coupled estimates
      `scaleD² · x ≤ mFinNum · (scaleD · f + d12Num · y)` and
      `scaleD² · y ≤ rhoTailNum · (scaleD · g + d21Num · x)`
    satisfies `scaleD² · (x² + y²) ≤ mTotalNum² · (f² + g²)`. -/
theorem rational_schur_small_gain_coupled_resolvent
    (scaleD mFinNum rhoTailNum d12Num d21Num mTotalNum : Nat)
    (hValid : isValidSchurBound scaleD mFinNum rhoTailNum d12Num d21Num mTotalNum = true) :
    0 < scaleD ∧
    schurSmallGainProd mFinNum d12Num rhoTailNum d21Num < scaleD * scaleD * scaleD * scaleD ∧
    ∀ x y f g : Nat,
      scaleD * scaleD * x ≤ mFinNum * (scaleD * f + d12Num * y) →
      scaleD * scaleD * y ≤ rhoTailNum * (scaleD * g + d21Num * x) →
      scaleD * scaleD * (x * x + y * y) ≤ mTotalNum * mTotalNum * (f * f + g * g) := by
  unfold isValidSchurBound at hValid
  dsimp only at hValid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid
  have hDpos := hValid.1
  have hGam := hValid.2.1
  have h11 := hValid.2.2.1
  have h22 := hValid.2.2.2.1
  have hsylv := hValid.2.2.2.2
  refine ⟨hDpos, hGam, ?_⟩
  intro x y f g hxy hyx
  let D := scaleD
  let D4 := D * D * D * D
  let gamma := schurSmallGainProd mFinNum d12Num rhoTailNum d21Num
  let denom := D4 - gamma
  let A11 := mFinNum * D4
  let A12 := mFinNum * d12Num * rhoTailNum * (D * D)
  let A21 := rhoTailNum * d21Num * mFinNum * (D * D)
  let A22 := rhoTailNum * D4
  let T := mTotalNum * denom
  have hDenPos : 0 < denom := Nat.sub_pos_of_lt hGam
  have hgamDen : denom + gamma = D4 := Nat.sub_add_cancel (Nat.le_of_lt hGam)
  have hxCoupled : (D * denom) * x ≤ A11 * f + A12 * g := by
    have hs := coupled_substitute_bound D mFinNum d12Num rhoTailNum d21Num x y f g hxy hyx
    have hD4split : D * (D * D * D * D) * x = (D * denom) * x + (D * gamma) * x := by
      calc D * (D * D * D * D) * x = D * D4 * x := rfl
        _ = D * (denom + gamma) * x := by rw [← hgamDen]
        _ = (D * denom) * x + (D * gamma) * x := by rw [Nat.mul_add, Nat.add_mul]
    have hR : mFinNum * (D * D * D * D) * f + mFinNum * d12Num * rhoTailNum * (D * D) * g +
        D * (mFinNum * d12Num * rhoTailNum * d21Num) * x = A11 * f + A12 * g + (D * gamma) * x := rfl
    rw [hD4split, hR] at hs
    exact Nat.le_of_add_le_add_right hs
  have hyCoupled : (D * denom) * y ≤ A21 * f + A22 * g := by
    have hs := coupled_substitute_bound D rhoTailNum d21Num mFinNum d12Num y x g f hyx hxy
    have hD4split : D * (D * D * D * D) * y = (D * denom) * y + (D * gamma) * y := by
      calc D * (D * D * D * D) * y = D * D4 * y := rfl
        _ = D * (denom + gamma) * y := by rw [← hgamDen]
        _ = (D * denom) * y + (D * gamma) * y := by rw [Nat.mul_add, Nat.add_mul]
    have hR : rhoTailNum * (D * D * D * D) * g + rhoTailNum * d21Num * mFinNum * (D * D) * f +
        D * (rhoTailNum * d21Num * mFinNum * d12Num) * y = A21 * f + A22 * g + (D * gamma) * y := by
      rw [Nat.add_comm (rhoTailNum * (D * D * D * D) * g)]
      dsimp only [A21, A22, gamma, schurSmallGainProd, D4]; ac_rfl
    rw [hD4split, hR] at hs
    exact Nat.le_of_add_le_add_right hs
  have hQuad : (D * denom) * (D * denom) * (x * x + y * y) ≤ T * T * (f * f + g * g) := by
    have hsqX := Nat.mul_le_mul hxCoupled hxCoupled
    have hsqY := Nat.mul_le_mul hyCoupled hyCoupled
    have hsum : ((D * denom) * x) * ((D * denom) * x) + ((D * denom) * y) * ((D * denom) * y) ≤
        (A11 * f + A12 * g) * (A11 * f + A12 * g) + (A21 * f + A22 * g) * (A21 * f + A22 * g) :=
      Nat.add_le_add hsqX hsqY
    have hSylv := two_by_two_sylvester_quad_bound A11 A12 A21 A22 T f g h11 h22 hsylv
    have hcomb := Nat.le_trans hsum hSylv
    have heqL : ((D * denom) * x) * ((D * denom) * x) + ((D * denom) * y) * ((D * denom) * y) =
        (D * denom) * (D * denom) * (x * x + y * y) := by
      simp only [Nat.mul_add]
      congr 1 <;> ac_rfl
    rwa [heqL] at hcomb
  have hdenSqPos : 0 < denom * denom := Nat.mul_pos hDenPos hDenPos
  have hCancel : (denom * denom) * (D * D * (x * x + y * y)) ≤
      (denom * denom) * (mTotalNum * mTotalNum * (f * f + g * g)) := by
    have heqL : (denom * denom) * (D * D * (x * x + y * y)) =
        (D * denom) * (D * denom) * (x * x + y * y) := by
      ac_rfl
    have heqR : (denom * denom) * (mTotalNum * mTotalNum * (f * f + g * g)) =
        T * T * (f * f + g * g) := by
      dsimp only [T]; ac_rfl
    rw [heqL, heqR]; exact hQuad
  exact Nat.le_of_mul_le_mul_left hCancel hdenSqPos

/-! ## Theorem 11: Kantorovich Threshold & Honest Scope-Gap Auditor -/

structure SchurTailBudgetCert where
  galerkinDim : Nat
  kCut : Nat
  scaleD : Nat
  mFinNum : Nat
  rhoTailNum : Nat
  d12Num : Nat
  d21Num : Nat
  mTotalNum : Nat
  kQuadNum : Nat
  etaCertLoNum : Nat
  eLerayResNum : Nat
  deriving Repr

def SchurTailBudgetCert.isValid (C : SchurTailBudgetCert) : Bool :=
  let D4 := C.scaleD * C.scaleD * C.scaleD * C.scaleD
  let invK := 4 * C.mTotalNum * C.mTotalNum * C.kQuadNum
  decide (0 < C.galerkinDim) &&
  (decide (0 < C.scaleD) &&
   (decide (0 < C.mTotalNum) &&
    (decide (0 < C.kQuadNum) &&
     (isValidSchurBound C.scaleD C.mFinNum C.rhoTailNum C.d12Num C.d21Num C.mTotalNum &&
      (decide (C.etaCertLoNum * invK ≤ D4) &&
       (decide (C.etaCertLoNum < C.eLerayResNum) &&
        decide (D4 < C.eLerayResNum * invK)))))))

/-- **Theorem 11 (`rational_kantorovich_and_honest_gap_audit`):**
    Soundness of `SchurTailBudgetCert.isValid`: verifies simultaneously that
    1. the 2×2 Schur–Neumann small-gain condition `γ < 1` and coupled resolvent bound
       `M_total = mTotalNum / scaleD` hold rigorously,
    2. the certified Kantorovich radius lower bound satisfies `η_cert_lo ≤ 1 / (4 M_total² K_quad)`, and
    3. the PDE Eulerian-to-Lagrange residual `E_Leray` genuinely exceeds BOTH `η_cert_lo` AND
       the exact threshold `1 / (4 M_total² K_quad)`, encoding the honest non-closure gap. -/
theorem rational_kantorovich_and_honest_gap_audit (C : SchurTailBudgetCert)
    (hv : C.isValid = true) :
    0 < C.scaleD ∧
    schurSmallGainProd C.mFinNum C.d12Num C.rhoTailNum C.d21Num <
      C.scaleD * C.scaleD * C.scaleD * C.scaleD ∧
    (∀ x y f g : Nat,
      C.scaleD * C.scaleD * x ≤ C.mFinNum * (C.scaleD * f + C.d12Num * y) →
      C.scaleD * C.scaleD * y ≤ C.rhoTailNum * (C.scaleD * g + C.d21Num * x) →
      C.scaleD * C.scaleD * (x * x + y * y) ≤ C.mTotalNum * C.mTotalNum * (f * f + g * g)) ∧
    C.etaCertLoNum * (4 * C.mTotalNum * C.mTotalNum * C.kQuadNum) ≤
      C.scaleD * C.scaleD * C.scaleD * C.scaleD ∧
    C.etaCertLoNum < C.eLerayResNum ∧
    C.scaleD * C.scaleD * C.scaleD * C.scaleD <
      C.eLerayResNum * (4 * C.mTotalNum * C.mTotalNum * C.kQuadNum) := by
  unfold SchurTailBudgetCert.isValid at hv
  dsimp only at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have hD := hv.2.1
  have hSchur := hv.2.2.2.2.1
  have hEta := hv.2.2.2.2.2.1
  have hGap1 := hv.2.2.2.2.2.2.1
  have hGap2 := hv.2.2.2.2.2.2.2
  obtain ⟨_, hGam, hRes⟩ :=
    rational_schur_small_gain_coupled_resolvent
      C.scaleD C.mFinNum C.rhoTailNum C.d12Num C.d21Num C.mTotalNum hSchur
  exact ⟨hD, hGam, hRes, hEta, hGap1, hGap2⟩

/-! ## Theorem 12: Monotone Tail-Cutoff Refinement Theorem -/

/-- **Theorem 12 (`monotone_tail_cutoff_preserves_small_gain`):**
    If increasing the high-mode cutoff strictly improves or maintains the tail resolvent
    (`m2' ≤ m2`) and cross-mode couplings (`c12' ≤ c12`, `c21' ≤ c21`), then both the
    small-gain condition `γ' < D⁴` AND the exact Sylvester 2×2 coupled resolvent bound
    `M_total = mTotalNum / scaleD` remain valid with zero degradation. -/
theorem monotone_tail_cutoff_preserves_small_gain
    (scaleD mFinNum rhoTail rhoTail' d12 d12' d21 d21' mTotalNum : Nat)
    (hm2 : rhoTail' ≤ rhoTail)
    (hc12 : d12' ≤ d12)
    (hc21 : d21' ≤ d21)
    (hValid : isValidSchurBound scaleD mFinNum rhoTail d12 d21 mTotalNum = true) :
    isValidSchurBound scaleD mFinNum rhoTail' d12' d21' mTotalNum = true := by
  unfold isValidSchurBound at hValid ⊢
  dsimp only at hValid ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid ⊢
  have hD := hValid.1
  have hGam := hValid.2.1
  have h11 := hValid.2.2.1
  have h22 := hValid.2.2.2.1
  have hsylv := hValid.2.2.2.2
  let D := scaleD
  let D4 := D * D * D * D
  let gam := schurSmallGainProd mFinNum d12 rhoTail d21
  let gam' := schurSmallGainProd mFinNum d12' rhoTail' d21'
  have hgamLe : gam' ≤ gam := by
    dsimp only [gam', gam, schurSmallGainProd]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hc12) hm2) hc21
  have hGam' : gam' < D4 := Nat.lt_of_le_of_lt hgamLe hGam
  have hDenLe : D4 - gam ≤ D4 - gam' := Nat.sub_le_sub_left hgamLe D4
  have hTle : mTotalNum * (D4 - gam) ≤ mTotalNum * (D4 - gam') :=
    Nat.mul_le_mul_left mTotalNum hDenLe
  have hTTle : (mTotalNum * (D4 - gam)) * (mTotalNum * (D4 - gam)) ≤
      (mTotalNum * (D4 - gam')) * (mTotalNum * (D4 - gam')) :=
    Nat.mul_le_mul hTle hTle
  have hA12 : mFinNum * d12' * rhoTail' * (D * D) ≤ mFinNum * d12 * rhoTail * (D * D) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hc12) hm2)
  have hA21 : rhoTail' * d21' * mFinNum * (D * D) ≤ rhoTail * d21 * mFinNum * (D * D) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hm2 hc21))
  have hA22 : rhoTail' * D4 ≤ rhoTail * D4 := Nat.mul_le_mul_right D4 hm2
  let A11 := mFinNum * D4
  let A12 := mFinNum * d12 * rhoTail * (D * D)
  let A21 := rhoTail * d21 * mFinNum * (D * D)
  let A22 := rhoTail * D4
  let A12' := mFinNum * d12' * rhoTail' * (D * D)
  let A21' := rhoTail' * d21' * mFinNum * (D * D)
  let A22' := rhoTail' * D4
  have hG11 : A11 * A11 + A21' * A21' ≤ A11 * A11 + A21 * A21 :=
    Nat.add_le_add_left (Nat.mul_le_mul hA21 hA21) _
  have hG22 : A12' * A12' + A22' * A22' ≤ A12 * A12 + A22 * A22 :=
    Nat.add_le_add (Nat.mul_le_mul hA12 hA12) (Nat.mul_le_mul hA22 hA22)
  have hG12 : A11 * A12' + A21' * A22' ≤ A11 * A12 + A21 * A22 :=
    Nat.add_le_add (Nat.mul_le_mul_left A11 hA12) (Nat.mul_le_mul hA21 hA22)
  have h11' : A11 * A11 + A21' * A21' ≤
      (mTotalNum * (D4 - gam')) * (mTotalNum * (D4 - gam')) :=
    Nat.le_trans hG11 (Nat.le_trans h11 hTTle)
  have h22' : A12' * A12' + A22' * A22' ≤
      (mTotalNum * (D4 - gam')) * (mTotalNum * (D4 - gam')) :=
    Nat.le_trans hG22 (Nat.le_trans h22 hTTle)
  have hsylv' : (A11 * A12' + A21' * A22') * (A11 * A12' + A21' * A22') ≤
      ((mTotalNum * (D4 - gam')) * (mTotalNum * (D4 - gam')) - (A11 * A11 + A21' * A21')) *
      ((mTotalNum * (D4 - gam')) * (mTotalNum * (D4 - gam')) - (A12' * A12' + A22' * A22')) := by
    have hG12sq : (A11 * A12' + A21' * A22') * (A11 * A12' + A21' * A22') ≤
        (A11 * A12 + A21 * A22) * (A11 * A12 + A21 * A22) := Nat.mul_le_mul hG12 hG12
    have hPdiff : (mTotalNum * (D4 - gam)) * (mTotalNum * (D4 - gam)) - (A11 * A11 + A21 * A21) ≤
        (mTotalNum * (D4 - gam')) * (mTotalNum * (D4 - gam')) - (A11 * A11 + A21' * A21') := by
      have s1 := Nat.sub_le_sub_right hTTle (A11 * A11 + A21 * A21)
      have s2 := Nat.sub_le_sub_left hG11 ((mTotalNum * (D4 - gam')) * (mTotalNum * (D4 - gam')))
      exact Nat.le_trans s1 s2
    have hRdiff : (mTotalNum * (D4 - gam)) * (mTotalNum * (D4 - gam)) - (A12 * A12 + A22 * A22) ≤
        (mTotalNum * (D4 - gam')) * (mTotalNum * (D4 - gam')) - (A12' * A12' + A22' * A22') := by
      have s1 := Nat.sub_le_sub_right hTTle (A12 * A12 + A22 * A22)
      have s2 := Nat.sub_le_sub_left hG22 ((mTotalNum * (D4 - gam')) * (mTotalNum * (D4 - gam')))
      exact Nat.le_trans s1 s2
    exact Nat.le_trans hG12sq (Nat.le_trans hsylv (Nat.mul_le_mul hPdiff hRdiff))
  exact ⟨hD, hGam', h11', h22', hsylv'⟩

end VerifiedCAP
