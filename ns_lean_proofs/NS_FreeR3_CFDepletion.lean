/-!
# Free R^3 (f === 0) Sub-Problem — Sharp Constantin-Fefferman Geometric Kernel (Factor 4)

Branch: neon/forced-t3-stage-ab | Directory: ns_lean_proofs/
Toolchain: leanprover/lean4:v4.36.0 (pure Lean 4 Core, ZERO Mathlib)

honesty_note:
لم أثبت المسألة.
This file formalizes ONLY exact pointwise 3D algebraic identities for the
Constantin-Fefferman geometric vortex-stretching kernel numerator over `Rat` (ℚ)
on free R^3 (f === 0):
  `cfKernel r ξ η = (r · ξ) * ((r × ξ) · η)`
  (1) `aligned_kernel_vanishes`: `cfKernel r ξ (c · ξ) = 0` for ALL `r, ξ, c`,
  (2) `lagrange_cross_norm_sq`: `|a × b|² = |a|² |b|² - (a · b)²`,
  (3) `kernel_sq_sharp_quarter_bound`: the SHARP factor-`4` bound (NOT weaker):
      `4 * (cfKernel r ξ η)² ≤ |r|⁴ * |ξ|² * (|η|² * |ξ|² - (η · ξ)²)`
      proved directly by the elementary 3D orthogonal Bessel + AM-GM identity, and
  (4) `cf_sharp_factor_four_witness_certified`: concrete witness proving EXACT equality
      `4 * (cfKernel r ξ η)² = |r|⁴ * |ξ|² * (|η|² * |ξ|² - (η · ξ)²)` (= 4)
      at `r = (1, 0, 1), ξ = (1, 0, 0), η = (0, 1, 0)`.
These algebraic identities do NOT solve the Clay Millennium Problem on free R^3 (f === 0).
-/

namespace NS.CFDepletion

def honesty_note : String :=
  "Free R^3 (f == 0) NS.CFDepletion: Exact aligned-vorticity vanishing and sharp factor-4 Constantin-Fefferman kernel bound over Rat in pure Lean 4.36.0 Core (zero Mathlib). Does NOT solve the Clay Millennium Problem."

/-- 3D vector over `Rat` (`ℚ`). -/
structure Vec3Q where
  x : Rat
  y : Rat
  z : Rat
  deriving Repr, DecidableEq

/-- Dot product `a · b`. -/
def dot3 (a b : Vec3Q) : Rat :=
  a.x * b.x + a.y * b.y + a.z * b.z

/-- Cross product `a × b`. -/
def cross3 (a b : Vec3Q) : Vec3Q where
  x := a.y * b.z - a.z * b.y
  y := a.z * b.x - a.x * b.z
  z := a.x * b.y - a.y * b.x

/-- Squared Euclidean norm `|a|^2 = a · a`. -/
def normSq3 (a : Vec3Q) : Rat :=
  dot3 a a

/-- Scalar multiplication `c · a`. -/
def smul3 (c : Rat) (a : Vec3Q) : Vec3Q where
  x := c * a.x
  y := c * a.y
  z := c * a.z

/-- Constantin-Fefferman geometric kernel numerator `D(r, ξ, η) = (r · ξ) * ((r × ξ) · η)`. -/
def cfKernel (r ξ η : Vec3Q) : Rat :=
  dot3 r ξ * dot3 (cross3 r ξ) η

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases @Rat.le_total 0 x with hx | hx
  · exact Rat.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by grind
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    exact heq ▸ hmul

private theorem normSq3_nonneg (v : Vec3Q) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3
  have hx := rat_sq_nonneg v.x
  have hy := rat_sq_nonneg v.y
  have hz := rat_sq_nonneg v.z
  grind

/-- Scalar triple product vanishes when two arguments are collinear: `cfKernel r ξ (c · ξ) = 0`. -/
theorem aligned_kernel_vanishes (r ξ : Vec3Q) (c : Rat) :
    cfKernel r ξ (smul3 c ξ) = 0 := by
  unfold cfKernel dot3 cross3 smul3
  grind

/-- Lagrange identity in 3D: `|a × b|^2 = |a|^2 |b|^2 - (a · b)^2`. -/
theorem lagrange_cross_norm_sq (a b : Vec3Q) :
    normSq3 (cross3 a b) = normSq3 a * normSq3 b - dot3 a b * dot3 a b := by
  unfold normSq3 cross3 dot3
  grind

/-- Orthogonal Bessel inequality for two perpendicular vectors `u ⊥ v`:
    `u · v = 0 → (r · u)² * |v|² + (r · v)² * |u|² ≤ |r|² * |u|² * |v|²`. -/
private theorem orthogonal_bessel_sq (r u v : Vec3Q) (horth : dot3 u v = 0) :
    (dot3 r u * dot3 r u) * normSq3 v + (dot3 r v * dot3 r v) * normSq3 u ≤
    normSq3 r * normSq3 u * normSq3 v := by
  by_cases hU : normSq3 u = 0
  · have hx : 0 ≤ u.x * u.x := rat_sq_nonneg u.x
    have hy : 0 ≤ u.y * u.y := rat_sq_nonneg u.y
    have hz : 0 ≤ u.z * u.z := rat_sq_nonneg u.z
    have hsum : u.x * u.x + u.y * u.y + u.z * u.z = 0 := hU
    have hux : u.x = 0 := by
      have : u.x * u.x = 0 := by grind
      grind
    have huy : u.y = 0 := by
      have : u.y * u.y = 0 := by grind
      grind
    have huz : u.z = 0 := by
      have : u.z * u.z = 0 := by grind
      grind
    unfold dot3 normSq3 at *
    grind
  · by_cases hV : normSq3 v = 0
    · have hx : 0 ≤ v.x * v.x := rat_sq_nonneg v.x
      have hy : 0 ≤ v.y * v.y := rat_sq_nonneg v.y
      have hz : 0 ≤ v.z * v.z := rat_sq_nonneg v.z
      have hsum : v.x * v.x + v.y * v.y + v.z * v.z = 0 := hV
      have hvx : v.x = 0 := by
        have : v.x * v.x = 0 := by grind
        grind
      have hvy : v.y = 0 := by
        have : v.y * v.y = 0 := by grind
        grind
      have hvz : v.z = 0 := by
        have : v.z * v.z = 0 := by grind
        grind
      unfold dot3 normSq3 at *
      grind
    · have hu_nn : 0 ≤ normSq3 u := normSq3_nonneg u
      have hv_nn : 0 ≤ normSq3 v := normSq3_nonneg v
      let α : Rat := dot3 r u / normSq3 u
      let β : Rat := dot3 r v / normSq3 v
      let rp : Vec3Q := ⟨r.x - α * u.x - β * v.x,
                         r.y - α * u.y - β * v.y,
                         r.z - α * u.z - β * v.z⟩
      have hrp_nn : 0 ≤ normSq3 rp := normSq3_nonneg rp
      have hα : α * normSq3 u = dot3 r u := by
        dsimp [α]; grind
      have hβ : β * normSq3 v = dot3 r v := by
        dsimp [β]; grind
      have hmul : 0 ≤ normSq3 rp * (normSq3 u * normSq3 v) :=
        Rat.mul_nonneg hrp_nn (Rat.mul_nonneg hu_nn hv_nn)
      have hsimp :
          normSq3 rp * (normSq3 u * normSq3 v) =
          normSq3 r * normSq3 u * normSq3 v -
          ((dot3 r u * dot3 r u) * normSq3 v + (dot3 r v * dot3 r v) * normSq3 u) := by
        unfold normSq3 at hα hβ ⊢
        unfold dot3 at horth hα hβ ⊢
        dsimp [rp]
        grind
      grind

/--
Sharp Constantin-Fefferman geometric kernel bound (exact factor `4`):
`4 * (cfKernel r ξ η)² ≤ |r|⁴ * |ξ|² * (|η|² * |ξ|² - (η · ξ)²)`.
-/
theorem kernel_sq_sharp_quarter_bound (r ξ η : Vec3Q) :
    4 * (cfKernel r ξ η * cfKernel r ξ η) ≤
    (normSq3 r * normSq3 r) * normSq3 ξ * (normSq3 η * normSq3 ξ - dot3 η ξ * dot3 η ξ) := by
  let w : Vec3Q := cross3 ξ η
  have htriple : dot3 (cross3 r ξ) η = dot3 r w := by
    dsimp [w]; unfold dot3 cross3; grind
  have horth : dot3 ξ w = 0 := by
    dsimp [w]; unfold dot3 cross3; grind
  have hlag : normSq3 w = normSq3 η * normSq3 ξ - dot3 η ξ * dot3 η ξ := by
    have := lagrange_cross_norm_sq ξ η
    unfold normSq3 dot3 at *; grind
  unfold cfKernel
  rw [htriple, ← hlag]
  let A : Rat := (dot3 r ξ * dot3 r ξ) * normSq3 w
  let B : Rat := (dot3 r w * dot3 r w) * normSq3 ξ
  have hbessel : A + B ≤ normSq3 r * normSq3 ξ * normSq3 w :=
    orthogonal_bessel_sq r ξ w horth
  have hAB_nn : 0 ≤ A + B := by
    dsimp [A, B]
    have h1 := Rat.mul_nonneg (rat_sq_nonneg (dot3 r ξ)) (normSq3_nonneg w)
    have h2 := Rat.mul_nonneg (rat_sq_nonneg (dot3 r w)) (normSq3_nonneg ξ)
    grind
  have hamgm : 4 * (A * B) ≤ (A + B) * (A + B) := by
    have hd : 0 ≤ (A - B) * (A - B) := rat_sq_nonneg (A - B)
    grind
  have hsq_mono : (A + B) * (A + B) ≤
      (normSq3 r * normSq3 ξ * normSq3 w) * (normSq3 r * normSq3 ξ * normSq3 w) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hbessel hAB_nn
    have hRHS_nn : 0 ≤ normSq3 r * normSq3 ξ * normSq3 w := by grind
    have h2 := Rat.mul_le_mul_of_nonneg_right hbessel hRHS_nn
    exact Rat.le_trans h1 h2
  have hchain : 4 * (A * B) ≤
      (normSq3 r * normSq3 ξ * normSq3 w) * (normSq3 r * normSq3 ξ * normSq3 w) :=
    Rat.le_trans hamgm hsq_mono
  by_cases hXW : normSq3 ξ * normSq3 w = 0
  · rcases Rat.mul_eq_zero.mp hXW with hξ | hw
    · have h1 := rat_sq_nonneg ξ.x; have h2 := rat_sq_nonneg ξ.y; have h3 := rat_sq_nonneg ξ.z
      have hsum : ξ.x * ξ.x + ξ.y * ξ.y + ξ.z * ξ.z = 0 := hξ
      have hxx : ξ.x = 0 := by
        have : ξ.x * ξ.x = 0 := by grind
        grind
      have hyy : ξ.y = 0 := by
        have : ξ.y * ξ.y = 0 := by grind
        grind
      have hzz : ξ.z = 0 := by
        have : ξ.z * ξ.z = 0 := by grind
        grind
      unfold dot3 normSq3 at *; grind
    · have h1 := rat_sq_nonneg w.x; have h2 := rat_sq_nonneg w.y; have h3 := rat_sq_nonneg w.z
      have hsum : w.x * w.x + w.y * w.y + w.z * w.z = 0 := hw
      have hwx : w.x = 0 := by
        have : w.x * w.x = 0 := by grind
        grind
      have hwy : w.y = 0 := by
        have : w.y * w.y = 0 := by grind
        grind
      have hwz : w.z = 0 := by
        have : w.z * w.z = 0 := by grind
        grind
      unfold dot3 normSq3 at *; grind
  · have hXW_nn : 0 ≤ normSq3 ξ * normSq3 w :=
      Rat.mul_nonneg (normSq3_nonneg ξ) (normSq3_nonneg w)
    have hXW_pos : 0 < normSq3 ξ * normSq3 w := by grind
    have hdiff :
        0 ≤ ((normSq3 r * normSq3 r) * normSq3 ξ * normSq3 w -
             4 * (dot3 r ξ * dot3 r w * (dot3 r ξ * dot3 r w))) *
            (normSq3 ξ * normSq3 w) := by
      dsimp [A, B] at hchain
      grind
    have hinv_nn : 0 ≤ (normSq3 ξ * normSq3 w)⁻¹ := by
      rcases @Rat.le_total 0 (normSq3 ξ * normSq3 w)⁻¹ with h | h
      · exact h
      · have hprod : (normSq3 ξ * normSq3 w) * (-(normSq3 ξ * normSq3 w)⁻¹) = -1 := by grind
        have hnn_p : 0 ≤ (normSq3 ξ * normSq3 w) * (-(normSq3 ξ * normSq3 w)⁻¹) :=
          Rat.mul_nonneg hXW_nn (by grind)
        grind
    have hres := Rat.mul_le_mul_of_nonneg_right hdiff hinv_nn
    have hcancel :
        (((normSq3 r * normSq3 r) * normSq3 ξ * normSq3 w -
          4 * (dot3 r ξ * dot3 r w * (dot3 r ξ * dot3 r w))) *
          (normSq3 ξ * normSq3 w)) * (normSq3 ξ * normSq3 w)⁻¹ =
        (normSq3 r * normSq3 r) * normSq3 ξ * normSq3 w -
          4 * (dot3 r ξ * dot3 r w * (dot3 r ξ * dot3 r w)) := by
      grind
    rw [hcancel, Rat.zero_mul] at hres
    grind

/-- Exact sharpness witness: equality holds with factor `4` at `r=(1,0,1), ξ=(1,0,0), η=(0,1,0)`. -/
theorem cf_sharp_factor_four_witness_certified :
    let r : Vec3Q := ⟨1, 0, 1⟩
    let ξ : Vec3Q := ⟨1, 0, 0⟩
    let η : Vec3Q := ⟨0, 1, 0⟩
    cfKernel r ξ (smul3 7 ξ) = 0 ∧
    4 * (cfKernel r ξ η * cfKernel r ξ η) = 4 ∧
    (normSq3 r * normSq3 r) * normSq3 ξ * (normSq3 η * normSq3 ξ - dot3 η ξ * dot3 η ξ) = 4 := by
  unfold cfKernel normSq3 dot3 cross3 smul3
  grind

end NS.CFDepletion

#print axioms NS.CFDepletion.aligned_kernel_vanishes
#print axioms NS.CFDepletion.lagrange_cross_norm_sq
#print axioms NS.CFDepletion.kernel_sq_sharp_quarter_bound
#print axioms NS.CFDepletion.cf_sharp_factor_four_witness_certified
