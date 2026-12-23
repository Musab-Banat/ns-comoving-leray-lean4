/-!
# Free R^3 (f === 0) Sub-Problem — Pressure Poisson & Q-Criterion Split

Branch: neon/forced-t3-stage-ab | Directory: ns_lean_proofs/
Toolchain: leanprover/lean4:v4.36.0 (pure Lean 4 Core, ZERO Mathlib)

honesty_note:
لم أثبت المسألة.
This file formalizes ONLY exact pointwise 3D algebraic identities over `Rat` (ℚ)
linking the velocity-gradient matrix `G`, its symmetric strain part `S`, the
vorticity vector `ω = curl u`, the Hunt-Wray-Moin `Q`-criterion, and the
pressure Poisson residual on free R^3 (f === 0):
  (1) `trace_sq_strain_vorticity_split`: `tr(G²) = ‖S‖_F² - (1/2) |ω|²` for EVERY `G : Mat3Q`,
  (2) `poisson_q_criterion_residual_identity`:
      `Δp = (1/2) |ω|² - ‖S‖_F² + divResidual`,
      where `divResidual = Δp + tr(G²)` captures any divergence-free residual,
  (3) `incompressible_poisson_eq_q`: when `divResidual = 0`, `Δp = Q = (1/2) |ω|² - ‖S‖_F²`, and
  (4) `pressure_q_witnesses_certified`: pure shear, pure rotation, and pure straining witnesses.
These algebraic identities do NOT solve the Clay Millennium Problem on free R^3 (f === 0).
-/

namespace NS.Pressure

def honesty_note : String :=
  "Free R^3 (f == 0) NS.Pressure: Exact algebraic tr(G^2) = ||S||_F^2 - (1/2)|w|^2 and pressure Poisson Q-criterion residual identity over Rat in pure Lean 4.36.0 Core (zero Mathlib). Does NOT solve the Clay Millennium Problem."

/-- General 3x3 velocity-gradient matrix `G = ∇u` over `Rat` (`ℚ`). -/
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

/-- 3D vector over `Rat` (`ℚ`). -/
structure Vec3Q where
  x : Rat
  y : Rat
  z : Rat
  deriving Repr, DecidableEq

/-- Squared Euclidean norm `|w|^2`. -/
def normSq3 (w : Vec3Q) : Rat :=
  w.x * w.x + w.y * w.y + w.z * w.z

/-- Trace of `G² = G * G`. -/
def traceSq3 (G : Mat3Q) : Rat :=
  (G.a11 * G.a11 + G.a22 * G.a22 + G.a33 * G.a33) +
  2 * (G.a12 * G.a21 + G.a13 * G.a31 + G.a23 * G.a32)

/-- Squared Frobenius norm `‖M‖_F^2`. -/
def frobSq3 (M : Mat3Q) : Rat :=
  M.a11 * M.a11 + M.a12 * M.a12 + M.a13 * M.a13 +
  M.a21 * M.a21 + M.a22 * M.a22 + M.a23 * M.a23 +
  M.a31 * M.a31 + M.a32 * M.a32 + M.a33 * M.a33

/-- Symmetric strain-rate tensor `S = (G + G^T) / 2`. -/
def symPart3 (G : Mat3Q) : Mat3Q where
  a11 := G.a11
  a12 := (G.a12 + G.a21) / 2
  a13 := (G.a13 + G.a31) / 2
  a21 := (G.a21 + G.a12) / 2
  a22 := G.a22
  a23 := (G.a23 + G.a32) / 2
  a31 := (G.a31 + G.a13) / 2
  a32 := (G.a32 + G.a23) / 2
  a33 := G.a33

/-- Vorticity vector `ω = (a32 - a23, a13 - a31, a21 - a12)`. -/
def curlVec3 (G : Mat3Q) : Vec3Q where
  x := G.a32 - G.a23
  y := G.a13 - G.a31
  z := G.a21 - G.a12

/-- Hunt-Wray-Moin Q-criterion `Q = (1/2) |ω|^2 - ‖S‖_F^2`. -/
def qCriterion (G : Mat3Q) : Rat :=
  normSq3 (curlVec3 G) / 2 - frobSq3 (symPart3 G)

/--
Exact 3D algebraic decomposition of `tr(G²)`:
`tr(G²) = ‖S‖_F² - (1/2) |ω|²` for ANY 3x3 matrix `G : Mat3Q`.
-/
theorem trace_sq_strain_vorticity_split (G : Mat3Q) :
    traceSq3 G = frobSq3 (symPart3 G) - normSq3 (curlVec3 G) / 2 := by
  unfold traceSq3 frobSq3 symPart3 normSq3 curlVec3
  grind

/--
Pressure Poisson Q-criterion residual identity:
for ANY `lapP : Rat` and `divResidual := lapP + tr(G²)`,
`lapP = (1/2)|ω|² - ‖S‖_F² + divResidual`.
-/
theorem poisson_q_criterion_residual_identity (G : Mat3Q) (lapP : Rat) :
    lapP = normSq3 (curlVec3 G) / 2 - frobSq3 (symPart3 G) + (lapP + traceSq3 G) := by
  have h := trace_sq_strain_vorticity_split G
  grind

/-- When the divergence residual vanishes (`lapP + tr(G²) = 0`), `Δp = Q`. -/
theorem incompressible_poisson_eq_q (G : Mat3Q) (lapP : Rat)
    (hdiv : lapP + traceSq3 G = 0) :
    lapP = qCriterion G := by
  unfold qCriterion
  have h := poisson_q_criterion_residual_identity G lapP
  grind

/-- Certified concrete witnesses: pure shear, pure rotation, and pure straining flow. -/
theorem pressure_q_witnesses_certified :
    let shear : Mat3Q := ⟨0, 2, 0, 0, 0, 0, 0, 0, 0⟩
    let rot   : Mat3Q := ⟨0, -1, 0, 1, 0, 0, 0, 0, 0⟩
    let str   : Mat3Q := ⟨1, 0, 0, 0, -1, 0, 0, 0, 0⟩
    traceSq3 shear = 0 ∧ qCriterion shear = 0 ∧
    traceSq3 rot = -2 ∧ qCriterion rot = 2 ∧
    traceSq3 str = 2 ∧ qCriterion str = -2 := by
  unfold traceSq3 qCriterion normSq3 curlVec3 frobSq3 symPart3
  grind

end NS.Pressure

#print axioms NS.Pressure.trace_sq_strain_vorticity_split
#print axioms NS.Pressure.poisson_q_criterion_residual_identity
#print axioms NS.Pressure.incompressible_poisson_eq_q
#print axioms NS.Pressure.pressure_q_witnesses_certified
