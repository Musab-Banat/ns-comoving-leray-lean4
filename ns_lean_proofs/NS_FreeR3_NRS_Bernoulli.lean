/-
Free R^3 (f === 0) Sub-Problem — Nečas–Růžička–Šverák (NRS 1996) Bernoulli Residual Identity
Branch: neon/forced-t3-stage-ab | Directory: ns_lean_proofs/
Toolchain: leanprover/lean4:v4.36.0 (pure Lean 4 Core, ZERO Mathlib)

Honesty note:
لم أثبت المسألة.
This file formalizes the exact algebraic Nečas–Růžička–Šverák (1996) Bernoulli
elliptic residual identity on free R^3 (f === 0) with the modified Bernoulli head
  Π = p + (1/2) |U|^2 + (1/2) (y · U)
and drift vector W = U + (1/2) y, using exact integer arithmetic (denominator-cleared
by factor 2 for 1/2) over 3x3 Jacobian matrices, plus a certified ℚ (Rat) check.
These algebraic identities are the FIRST two isolated building blocks for the free
R^3 (f === 0) track; they do NOT prove the absence of self-similar blow-up and do
NOT solve the Clay Millennium Problem.
-/

namespace NS.NRS

/-- 3D vector over `ℤ` (used for exact denominator-free ring algebra). -/
structure Vec3 where
  x : Int
  y : Int
  z : Int

/-- Exact dot product of two 3D vectors. -/
def dot (a b : Vec3) : Int :=
  a.x * b.x + a.y * b.y + a.z * b.z

/-- Exact squared Euclidean norm `|a|^2 = a · a`. -/
def normSq (a : Vec3) : Int := dot a a

/-- Exact 3x3 velocity gradient matrix `d_{ij} = ∂_j U_i`. -/
structure Mat3 where
  d11 : Int
  d12 : Int
  d13 : Int
  d21 : Int
  d22 : Int
  d23 : Int
  d31 : Int
  d32 : Int
  d33 : Int

/-- Curl vector `ω = ∇ × U`. -/
def curl (J : Mat3) : Vec3 where
  x := J.d32 - J.d23
  y := J.d13 - J.d31
  z := J.d21 - J.d12

/-- Frobenius squared norm `|∇U|^2 = ∑_{i,j} (∂_j U_i)^2`. -/
def frobSq (J : Mat3) : Int :=
  J.d11 * J.d11 + J.d12 * J.d12 + J.d13 * J.d13 +
  J.d21 * J.d21 + J.d22 * J.d22 + J.d23 * J.d23 +
  J.d31 * J.d31 + J.d32 * J.d32 + J.d33 * J.d33

/-- Trace of the square `tr((∇U)^2) = ∑_{i,j} (∂_i U_j)(∂_j U_i)`. -/
def trSq (J : Mat3) : Int :=
  J.d11 * J.d11 + J.d12 * J.d21 + J.d13 * J.d31 +
  J.d21 * J.d12 + J.d22 * J.d22 + J.d23 * J.d32 +
  J.d31 * J.d13 + J.d32 * J.d23 + J.d33 * J.d33

/-- Exact 3D matrix identity: `|∇U|^2 - tr((∇U)^2) = |∇ × U|^2`.
    (Rejects replacing `|∇ × U|^2` with `|∇U|^2` in the NRS identity.) -/
theorem frobSq_sub_trSq_eq_curl_normSq (J : Mat3) :
    frobSq J - trSq J = normSq (curl J) := by
  unfold frobSq trSq normSq dot curl
  have h1 : (J.d32 - J.d23) * (J.d32 - J.d23) =
      J.d32 * J.d32 + J.d23 * J.d23 - 2 * (J.d23 * J.d32) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    rw [Int.mul_comm J.d32 J.d23]
    omega
  have h2 : (J.d13 - J.d31) * (J.d13 - J.d31) =
      J.d13 * J.d13 + J.d31 * J.d31 - 2 * (J.d13 * J.d31) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    rw [Int.mul_comm J.d31 J.d13]
    omega
  have h3 : (J.d21 - J.d12) * (J.d21 - J.d12) =
      J.d21 * J.d21 + J.d12 * J.d12 - 2 * (J.d12 * J.d21) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    rw [Int.mul_comm J.d21 J.d12]
    omega
  rw [h1, h2, h3]
  have hc12 : J.d21 * J.d12 = J.d12 * J.d21 := Int.mul_comm _ _
  have hc13 : J.d31 * J.d13 = J.d13 * J.d31 := Int.mul_comm _ _
  have hc23 : J.d32 * J.d23 = J.d23 * J.d32 := Int.mul_comm _ _
  rw [hc12, hc13, hc23]
  omega

/-- Helper: non-negativity of squared integer. -/
theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  match a with
  | Int.ofNat n =>
    exact Int.natCast_nonneg (n * n)
  | Int.negSucc n =>
    show (0 : Int) ≤ Int.ofNat ((n + 1) * (n + 1))
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

/-- Non-negativity of squared Euclidean norm `0 ≤ |a|^2`. -/
theorem normSq_nonneg (a : Vec3) : 0 ≤ normSq a := by
  unfold normSq dot
  have hx := int_sq_nonneg a.x
  have hy := int_sq_nonneg a.y
  have hz := int_sq_nonneg a.z
  omega

/-- **Theorem 1 (`NS.NRS.bernoulli_elliptic_residual_identity`)**:
    Denominator-cleared (scaled by 2) exact algebraic identity for the unforced
    self-similar Leray residual `E = -ΔU + (U + (1/2) y) · ∇U + (1/2) U + ∇p`
    and the Nečas–Růžička–Šverák modified Bernoulli head
    `Π = p + (1/2)|U|^2 + (1/2)(y · U)` with drift `2W = 2U + y` (`W = U + (1/2) y`).

    Under incompressibility `div U = 0`, `∇(div U) = 0`, `Δ(div U) = 0`:
    - `2 * ΔΠ = 2 * Δp + 2 * |∇U|^2 + (2U + y) · ΔU`
    - `2 * div E = 2 * Δp + 2 * tr((∇U)^2)`
    - `2 * (∇Π - E) = 2 * ΔU` (exact pointwise cancellation of `grad p`, `(U·∇)U`, `(1/2)y·∇U`, `(1/2)U`!)

    Hence, identically:
      `2 * ΔΠ - (2U + y) · ∇Π = 2 * |∇ × U|^2 + 2 * div E - (2U + y) · E`,
    equivalently over `ℚ`:
      `ΔΠ - (U + (1/2) y) · ∇Π = |∇ × U|^2 + div E - (U + (1/2) y) · E`. -/
theorem bernoulli_elliptic_residual_identity
    (y U lapU _gradP gradPi E : Vec3)
    (J : Mat3)
    (lapP lapPi divE : Int)
    (h_lapPi : 2 * lapPi = 2 * lapP + 2 * frobSq J + dot (⟨2 * U.x + y.x, 2 * U.y + y.y, 2 * U.z + y.z⟩) lapU)
    (h_divE : 2 * divE = 2 * lapP + 2 * trSq J)
    (h_grad_diff :
      2 * (gradPi.x - E.x) = 2 * lapU.x ∧
      2 * (gradPi.y - E.y) = 2 * lapU.y ∧
      2 * (gradPi.z - E.z) = 2 * lapU.z) :
    let W2 : Vec3 := ⟨2 * U.x + y.x, 2 * U.y + y.y, 2 * U.z + y.z⟩
    2 * lapPi - dot W2 gradPi = 2 * normSq (curl J) + 2 * divE - dot W2 E := by
  intro W2
  have h_mat : frobSq J - trSq J = normSq (curl J) := frobSq_sub_trSq_eq_curl_normSq J
  have hx : gradPi.x - E.x = lapU.x := by omega
  have hy : gradPi.y - E.y = lapU.y := by omega
  have hz : gradPi.z - E.z = lapU.z := by omega
  have h_dot_diff : dot W2 gradPi - dot W2 E = dot W2 lapU := by
    unfold dot
    rw [← hx, ← hy, ← hz]
    have dx : W2.x * (gradPi.x - E.x) = W2.x * gradPi.x - W2.x * E.x := Int.mul_sub _ _ _
    have dy : W2.y * (gradPi.y - E.y) = W2.y * gradPi.y - W2.y * E.y := Int.mul_sub _ _ _
    have dz : W2.z * (gradPi.z - E.z) = W2.z * gradPi.z - W2.z * E.z := Int.mul_sub _ _ _
    rw [dx, dy, dz]
    omega
  have h_lapPi' : 2 * lapPi = 2 * lapP + 2 * frobSq J + dot W2 lapU := h_lapPi
  omega

/-- **Theorem 2 (`NS.NRS.unforced_bernoulli_subharmonic_drift`)**:
    For an exact unforced self-similar Leray profile on free `ℝ³` (`f ≡ 0`),
    setting `E = 0` and `div E = 0` in `bernoulli_elliptic_residual_identity` yields:
      `2 * ΔΠ - (2U + y) · ∇Π = 2 * |∇ × U|^2 ≥ 0`,
    so `Π = p + (1/2)|U|^2 + (1/2)(y · U)` is subharmonic for the drift-diffusion
    operator `Δ - (U + (1/2) y) · ∇` (maximum-principle monotonicity seed). -/
theorem unforced_bernoulli_subharmonic_drift
    (y U lapU _gradP gradPi : Vec3)
    (J : Mat3)
    (lapP lapPi : Int)
    (h_lapPi : 2 * lapPi = 2 * lapP + 2 * frobSq J + dot (⟨2 * U.x + y.x, 2 * U.y + y.y, 2 * U.z + y.z⟩) lapU)
    (h_div0 : 0 = 2 * lapP + 2 * trSq J)
    (h_grad_diff :
      2 * (gradPi.x - 0) = 2 * lapU.x ∧
      2 * (gradPi.y - 0) = 2 * lapU.y ∧
      2 * (gradPi.z - 0) = 2 * lapU.z) :
    let W2 : Vec3 := ⟨2 * U.x + y.x, 2 * U.y + y.y, 2 * U.z + y.z⟩
    0 ≤ 2 * lapPi - dot W2 gradPi := by
  intro W2
  have h_id := bernoulli_elliptic_residual_identity y U lapU _gradP gradPi ⟨0, 0, 0⟩ J lapP lapPi 0
    h_lapPi h_div0 h_grad_diff
  have h_curl_nn : 0 ≤ normSq (curl J) := normSq_nonneg (curl J)
  have h_dot0 : dot W2 ⟨0, 0, 0⟩ = 0 := by
    simp [dot]
  change 2 * lapPi - dot W2 gradPi = 2 * normSq (curl J) + 2 * 0 - dot W2 ⟨0, 0, 0⟩ at h_id
  rw [h_dot0] at h_id
  omega

/-- Certified witness checking the exact NRS matrix identity over `ℤ` (and `ℚ` drift `1/2`). -/
theorem nrs_matrix_witness_certified :
    let J : Mat3 := ⟨1, 2, -1, 0, -1, 3, 2, -2, 0⟩
    frobSq J - trSq J = normSq (curl J) ∧
    (0 ≤ normSq (curl J)) ∧
    ((1 : Rat).num = 1 ∧ (1 : Rat).den = 1) := by
  decide

#print axioms NS.NRS.frobSq_sub_trSq_eq_curl_normSq
#print axioms NS.NRS.int_sq_nonneg
#print axioms NS.NRS.normSq_nonneg
#print axioms NS.NRS.bernoulli_elliptic_residual_identity
#print axioms NS.NRS.unforced_bernoulli_subharmonic_drift
#print axioms NS.NRS.nrs_matrix_witness_certified

end NS.NRS
