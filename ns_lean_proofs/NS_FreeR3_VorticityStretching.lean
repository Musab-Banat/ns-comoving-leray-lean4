/-!
# Free R^3 (f === 0) Sub-Problem — Exact 3D Vorticity-Stretching Ceiling (2/3)
# without Spectral Theorem or Mathlib

Branch: neon/forced-t3-stage-ab | Directory: ns_lean_proofs/
Toolchain: leanprover/lean4:v4.36.0 (pure Lean 4 Core, ZERO Mathlib)

honesty_note:
لم أثبت المسألة.
This file formalizes ONLY the exact pointwise 3D algebraic vorticity-stretching
identities over `Rat` (Q) on free R^3 (f === 0), without invoking the spectral
theorem or Mathlib:
  (1) Antisymmetric cancellation: `quadForm3 G w = quadForm3 (symPart3 G) w`,
  (2) Traceless outer-product inner product via `N = 3 (w w^T) - |w|^2 I_3`
      (equivalently `M = w w^T - (1/3) |w|^2 I_3`),
  (3) Exact Frobenius norm `||3 w w^T - |w|^2 I_3||_F^2 = 6 |w|^4`,
  (4) Pure algebraic 9-entry Frobenius Cauchy-Schwarz via Lagrange's sum-of-squares,
  (5) Sharp traceless strain stretching ceiling:
      `3 * (w^T S w)^2 ≤ 2 * ||S||_F^2 * |w|^4` for any `S` with `S.trace = 0`, and
  (6) Certified concrete witness showing sharp attainment of `2/3`.
These algebraic identities do NOT prove global regularity for 3D Navier-Stokes
and do NOT solve the Clay Millennium Problem on free R^3 (f === 0).
-/

namespace NS.Vorticity

def honesty_note : String :=
  "Free R^3 (f == 0) NS.Vorticity: Exact algebraic 3D antisymmetric cancellation and sharp 2/3 traceless stretching ceiling via M = w w^T - (1/3)|w|^2 I_3 in pure Lean 4.36.0 Core (zero Mathlib, no spectral theorem). Does NOT solve the Clay Millennium Problem."

/-- 3D vector over `Rat` (`ℚ`). -/
structure Vec3Q where
  x : Rat
  y : Rat
  z : Rat
  deriving Repr, DecidableEq

/-- General 3x3 matrix over `Rat` (`ℚ`). -/
structure Mat3Q where
  a11 : Rat
  a12 : Rat
  a13 : Rat
  a21 : Rat
  a22 : Rat
  a23 : Rat
  a31 : Rat
  a32 : Rat
  a33 : Rat
  deriving Repr, DecidableEq

/-- Trace `tr(G) = a11 + a22 + a33`. -/
def Mat3Q.trace (G : Mat3Q) : Rat :=
  G.a11 + G.a22 + G.a33

/-- Squared Euclidean norm `|w|^2 = w_x^2 + w_y^2 + w_z^2`. -/
def normSq3 (w : Vec3Q) : Rat :=
  w.x * w.x + w.y * w.y + w.z * w.z

/-- Symmetric part `sym(G) = (G + G^T) / 2`. -/
def symPart3 (G : Mat3Q) : Mat3Q where
  a11 := G.a11
  a12 := (G.a12 + G.a21) * (1 / 2 : Rat)
  a13 := (G.a13 + G.a31) * (1 / 2 : Rat)
  a21 := (G.a21 + G.a12) * (1 / 2 : Rat)
  a22 := G.a22
  a23 := (G.a23 + G.a32) * (1 / 2 : Rat)
  a31 := (G.a31 + G.a13) * (1 / 2 : Rat)
  a32 := (G.a32 + G.a23) * (1 / 2 : Rat)
  a33 := G.a33

/-- Quadratic form `w^T G w = ∑_{i,j} G_{ij} w_i w_j`. -/
def quadForm3 (G : Mat3Q) (w : Vec3Q) : Rat :=
  G.a11 * w.x * w.x + G.a12 * w.x * w.y + G.a13 * w.x * w.z +
  G.a21 * w.y * w.x + G.a22 * w.y * w.y + G.a23 * w.y * w.z +
  G.a31 * w.z * w.x + G.a32 * w.z * w.y + G.a33 * w.z * w.z

/-- Frobenius inner product `⟨A, B⟩_F = ∑_{i,j} A_{ij} B_{ij}`. -/
def frobInner3 (A B : Mat3Q) : Rat :=
  A.a11 * B.a11 + A.a12 * B.a12 + A.a13 * B.a13 +
  A.a21 * B.a21 + A.a22 * B.a22 + A.a23 * B.a23 +
  A.a31 * B.a31 + A.a32 * B.a32 + A.a33 * B.a33

/-- Frobenius squared norm `||A||_F^2 = ⟨A, A⟩_F`. -/
def frobNormSq3 (A : Mat3Q) : Rat :=
  frobInner3 A A

/-- Scaled traceless outer product `N = 3 (w w^T) - |w|^2 I_3 = 3 M`,
    where `M = w w^T - (1/3) |w|^2 I_3`. -/
def tracelessOuter3 (w : Vec3Q) : Mat3Q :=
  let n2 := normSq3 w
  { a11 := 3 * w.x * w.x - n2
    a12 := 3 * w.x * w.y
    a13 := 3 * w.x * w.z
    a21 := 3 * w.y * w.x
    a22 := 3 * w.y * w.y - n2
    a23 := 3 * w.y * w.z
    a31 := 3 * w.z * w.x
    a32 := 3 * w.z * w.y
    a33 := 3 * w.z * w.z - n2 }

/-! ## Private algebraic Cauchy-Schwarz via Lagrange's sum-of-squares -/

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases @Rat.le_total 0 x with hx | hx
  · exact Rat.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by grind
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    rw [heq] at hmul
    exact hmul

private def sumSqA : List (Rat × Rat) → Rat
  | [] => 0
  | (a, _) :: xs => a * a + sumSqA xs

private def sumSqB : List (Rat × Rat) → Rat
  | [] => 0
  | (_, b) :: xs => b * b + sumSqB xs

private def sumDot : List (Rat × Rat) → Rat
  | [] => 0
  | (a, b) :: xs => a * b + sumDot xs

private def sumCrossSq (a0 b0 : Rat) : List (Rat × Rat) → Rat
  | [] => 0
  | (a, b) :: xs => (a * b0 - b * a0) * (a * b0 - b * a0) + sumCrossSq a0 b0 xs

private theorem sumCrossSq_nonneg (a0 b0 : Rat) :
    ∀ xs : List (Rat × Rat), 0 ≤ sumCrossSq a0 b0 xs
  | [] => @Rat.le_refl 0
  | (a, b) :: xs => by
    unfold sumCrossSq
    have h1 : 0 ≤ (a * b0 - b * a0) * (a * b0 - b * a0) := rat_sq_nonneg _
    have h2 : 0 ≤ sumCrossSq a0 b0 xs := sumCrossSq_nonneg a0 b0 xs
    grind

private theorem sumCrossSq_eq (a0 b0 : Rat) :
    ∀ xs : List (Rat × Rat),
      sumCrossSq a0 b0 xs =
        b0 * b0 * sumSqA xs + a0 * a0 * sumSqB xs - 2 * a0 * b0 * sumDot xs
  | [] => by unfold sumCrossSq sumSqA sumSqB sumDot; grind
  | (a, b) :: xs => by
    unfold sumCrossSq sumSqA sumSqB sumDot
    have ih := sumCrossSq_eq a0 b0 xs
    grind

private theorem cauchy_schwarz_list :
    ∀ xs : List (Rat × Rat),
      sumDot xs * sumDot xs ≤ sumSqA xs * sumSqB xs
  | [] => by unfold sumDot sumSqA sumSqB; grind
  | (a0, b0) :: xs => by
    unfold sumDot sumSqA sumSqB
    have ih := cauchy_schwarz_list xs
    have hcr_nn : 0 ≤ sumCrossSq a0 b0 xs := sumCrossSq_nonneg a0 b0 xs
    have hcr_eq := sumCrossSq_eq a0 b0 xs
    grind

/-! ## Public Theorems (NS.Vorticity.*) -/

/-- 1. Antisymmetric cancellation in 3D vortex stretching:
       `w^T G w = w^T sym(G) w` for any `G : Mat3Q` and `w : Vec3Q`. -/
theorem antisym_stretching_cancel (G : Mat3Q) (w : Vec3Q) :
    quadForm3 G w = quadForm3 (symPart3 G) w := by
  unfold quadForm3 symPart3
  grind

/-- 2. Exact traceless outer-product inner product:
       for `tr(S) = 0`, `⟨S, 3 w w^T - |w|^2 I_3⟩_F = 3 (w^T S w)`. -/
theorem traceless_outer_inner_eq (S : Mat3Q) (w : Vec3Q) (htr : S.trace = 0) :
    frobInner3 S (tracelessOuter3 w) = 3 * quadForm3 S w := by
  unfold frobInner3 tracelessOuter3 quadForm3 normSq3 Mat3Q.trace at *
  grind

/-- 3. Exact Frobenius squared norm of `3 w w^T - |w|^2 I_3`:
       `||3 w w^T - |w|^2 I_3||_F^2 = 6 |w|^4`. -/
theorem traceless_outer_frobSq (w : Vec3Q) :
    frobNormSq3 (tracelessOuter3 w) = 6 * (normSq3 w * normSq3 w) := by
  unfold frobNormSq3 frobInner3 tracelessOuter3 normSq3
  grind

/-- 4. Pure algebraic 9-entry Frobenius Cauchy-Schwarz inequality over `ℚ`. -/
theorem cauchy_schwarz_frob3 (A B : Mat3Q) :
    frobInner3 A B * frobInner3 A B ≤ frobNormSq3 A * frobNormSq3 B := by
  let xs : List (Rat × Rat) :=
    [(A.a11, B.a11), (A.a12, B.a12), (A.a13, B.a13),
     (A.a21, B.a21), (A.a22, B.a22), (A.a23, B.a23),
     (A.a31, B.a31), (A.a32, B.a32), (A.a33, B.a33)]
  have h := cauchy_schwarz_list xs
  have hd : sumDot xs = frobInner3 A B := by
    simp only [xs, sumDot, frobInner3]; grind
  have ha : sumSqA xs = frobNormSq3 A := by
    simp only [xs, sumSqA, frobNormSq3, frobInner3]; grind
  have hb : sumSqB xs = frobNormSq3 B := by
    simp only [xs, sumSqB, frobNormSq3, frobInner3]; grind
  rw [hd, ha, hb] at h
  exact h

/-- 5. Sharp 3D traceless strain vortex-stretching ceiling (no spectral theorem, no Mathlib):
       for any `S : Mat3Q` with `S.trace = 0` and any `w : Vec3Q`,
         `3 * (w^T S w)^2 ≤ 2 * ||S||_F^2 * |w|^4`. -/
theorem traceless_strain_stretching_sharp_sq
    (S : Mat3Q) (w : Vec3Q) (htr : S.trace = 0) :
    3 * (quadForm3 S w * quadForm3 S w) ≤
      2 * frobNormSq3 S * (normSq3 w * normSq3 w) := by
  have hcs := cauchy_schwarz_frob3 S (tracelessOuter3 w)
  have hin := traceless_outer_inner_eq S w htr
  have hfn := traceless_outer_frobSq w
  rw [hin, hfn] at hcs
  grind

/-- 6. Certified concrete witness verifying sharp attainment of `2/3`
       (`S = diag(2, -1, -1)`, `w = (1, 0, 0)` -> `3 * 4 = 12 = 2 * 6 * 1`)
       and antisymmetric cancellation on a non-symmetric velocity gradient `G`. -/
theorem vorticity_stretching_witness_certified :
    let S : Mat3Q := ⟨2, 0, 0, 0, -1, 0, 0, 0, -1⟩
    let w : Vec3Q := ⟨1, 0, 0⟩
    let G : Mat3Q := ⟨1, 5, -3, -5, -1, 2, 3, -2, 0⟩
    let v : Vec3Q := ⟨1, 2, -1⟩
    S.trace = 0 ∧
    3 * (quadForm3 S w * quadForm3 S w) = 2 * frobNormSq3 S * (normSq3 w * normSq3 w) ∧
    quadForm3 G v = quadForm3 (symPart3 G) v := by
  simp only [Mat3Q.trace, quadForm3, frobNormSq3, frobInner3, normSq3, symPart3]
  grind

#print axioms antisym_stretching_cancel
#print axioms traceless_outer_inner_eq
#print axioms traceless_outer_frobSq
#print axioms cauchy_schwarz_frob3
#print axioms traceless_strain_stretching_sharp_sq
#print axioms vorticity_stretching_witness_certified

end NS.Vorticity
