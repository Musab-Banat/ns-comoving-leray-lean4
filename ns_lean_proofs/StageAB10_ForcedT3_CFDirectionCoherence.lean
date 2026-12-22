/-
  Stage AB-10 (Forced T^3): Constantin-Fefferman (1993) Geometric Biot-Savart
  Vorticity-Direction Cancellation Kernel & Coherence-Depletion Bridge.
  Pure Lean 4 Core (Nat/Int, zero Mathlib, zero sorry, zero admit, zero native_decide,
  zero bv_decide, standard axioms only).

  Honesty statement: لم أثبت المسألة
  These algebraic/discrete lemmas apply strictly to the Forced T^3 Constantin-Fefferman
  direction-coherence and Riccati envelope track (Stage AB). They do NOT prove global
  regularity for arbitrary large smooth data on T^3 and do NOT solve the Clay Millennium
  Problem on free R^3 (f == 0).
-/

namespace NSForcedT3.StageAB10

def honesty_note : String :=
  "لم أثبت المسألة — Stage AB-10 (Forced T^3): Formalizes the Constantin-Fefferman (1993) geometric Biot-Savart kernel D(a,b,y) = (y·a)*det(a,b,y), parallel/anti-parallel filament vanishing, exact |D(a,b,y)|^2 <= |a|^2 |a x b|^2 |y|^4 (sin^2 theta) bound, coherence-to-StageAB9 Riccati bridge, and certified witnesses. Does NOT solve the Clay Millennium Problem on free R^3 (f == 0)."

/-- 3D integer vector representing vorticity, displacement, or direction vectors. -/
structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving Repr, DecidableEq

def dot (a b : Vec3) : Int :=
  a.x * b.x + a.y * b.y + a.z * b.z

def normSq (a : Vec3) : Int :=
  dot a a

def cross (a b : Vec3) : Vec3 :=
  { x := a.y * b.z - a.z * b.y
    y := a.z * b.x - a.x * b.z
    z := a.x * b.y - a.y * b.x }

def smul (k : Int) (a : Vec3) : Vec3 :=
  { x := k * a.x
    y := k * a.y
    z := k * a.z }

/-- Scalar triple product `det(a, b, c) = (a × b) · c`. -/
def det3 (a b c : Vec3) : Int :=
  dot (cross a b) c

/-- Unnormalized Constantin-Fefferman (1993) geometric Biot-Savart kernel
    `D(a, b, y) = (y · a) * det(a, b, y)`. -/
def cfKernel (a b y : Vec3) : Int :=
  dot y a * det3 a b y

private theorem int_sq_nonneg (t : Int) : 0 ≤ t * t := by
  cases t with
  | ofNat n =>
    change 0 ≤ Int.ofNat (n * n)
    exact Int.ofNat_le.mpr (Nat.zero_le (n * n))
  | negSucc n =>
    change 0 ≤ Int.ofNat ((n + 1) * (n + 1))
    exact Int.ofNat_le.mpr (Nat.zero_le ((n + 1) * (n + 1)))

private theorem normSq_nonneg (u : Vec3) : 0 ≤ normSq u := by
  unfold normSq dot
  have hx := int_sq_nonneg u.x
  have hy := int_sq_nonneg u.y
  have hz := int_sq_nonneg u.z
  omega

private theorem sq_sub (p q : Int) :
    (p - q) * (p - q) = p * p + q * q - 2 * (p * q) := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
             Int.mul_neg, Int.neg_mul]
  have h : q * p = p * q := Int.mul_comm q p
  omega

private theorem sq_add3 (p q r : Int) :
    (p + q + r) * (p + q + r) =
      p * p + q * q + r * r + 2 * (p * q) + 2 * (p * r) + 2 * (q * r) := by
  simp only [Int.mul_add, Int.add_mul]
  have hqp : q * p = p * q := Int.mul_comm q p
  have hrp : r * p = p * r := Int.mul_comm r p
  have hrq : r * q = q * r := Int.mul_comm r q
  omega

private theorem mul_sq_pair (a b : Int) :
    (a * b) * (a * b) = (a * a) * (b * b) := by
  rw [Int.mul_assoc, Int.mul_left_comm b a b, ← Int.mul_assoc]

private theorem cross_prod_pair (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, Int.mul_left_comm b c d, ← Int.mul_assoc]

private theorem lagrange3 (u v : Vec3) :
    normSq u * normSq v = dot u v * dot u v + normSq (cross u v) := by
  unfold normSq dot cross
  rw [sq_add3 (u.x * v.x) (u.y * v.y) (u.z * v.z)]
  simp only [Int.mul_add, Int.add_mul]
  rw [sq_sub (u.y * v.z) (u.z * v.y)]
  rw [sq_sub (u.z * v.x) (u.x * v.z)]
  rw [sq_sub (u.x * v.y) (u.y * v.x)]
  rw [mul_sq_pair u.x v.x, mul_sq_pair u.y v.y, mul_sq_pair u.z v.z]
  rw [mul_sq_pair u.y v.z, mul_sq_pair u.z v.y]
  rw [mul_sq_pair u.z v.x, mul_sq_pair u.x v.z]
  rw [mul_sq_pair u.x v.y, mul_sq_pair u.y v.x]
  rw [cross_prod_pair u.x v.x u.y v.y]
  rw [cross_prod_pair u.x v.x u.z v.z]
  rw [cross_prod_pair u.y v.y u.z v.z]
  rw [cross_prod_pair u.y v.z u.z v.y]
  rw [cross_prod_pair u.z v.x u.x v.z]
  rw [cross_prod_pair u.x v.y u.y v.x]
  rw [Int.mul_comm v.z v.y, Int.mul_comm u.z u.x, Int.mul_comm v.y v.x]
  omega

private theorem dot_sq_le_normSq_mul (u v : Vec3) :
    dot u v * dot u v ≤ normSq u * normSq v := by
  have hlag := lagrange3 u v
  have hc := normSq_nonneg (cross u v)
  omega

/-- Theorem 1 (Parallel & anti-parallel vanishing of `det3`):
    For any `w, y : Vec3` and `k : Int` (including `k = -1` anti-parallel),
    `det(w, k • w, y) = 0`. -/
theorem cf_kernel_parallel_vanishes (w y : Vec3) (k : Int) :
    det3 w (smul k w) y = 0 := by
  unfold det3 dot cross smul
  have hx : w.y * (k * w.z) = w.z * (k * w.y) := by
    rw [Int.mul_left_comm w.y k w.z, Int.mul_left_comm w.z k w.y, Int.mul_comm w.y w.z]
  have hy : w.z * (k * w.x) = w.x * (k * w.z) := by
    rw [Int.mul_left_comm w.z k w.x, Int.mul_left_comm w.x k w.z, Int.mul_comm w.z w.x]
  have hz : w.x * (k * w.y) = w.y * (k * w.x) := by
    rw [Int.mul_left_comm w.x k w.y, Int.mul_left_comm w.y k w.x, Int.mul_comm w.x w.y]
  rw [hx, hy, hz, Int.sub_self, Int.sub_self, Int.sub_self]
  simp only [Int.zero_mul, Int.add_zero]

/-- Theorem 2 (Full CF geometric kernel vanishing for parallel/anti-parallel filaments). -/
theorem cf_kernel_parallel_zero (w y : Vec3) (k : Int) :
    cfKernel w (smul k w) y = 0 := by
  unfold cfKernel
  rw [cf_kernel_parallel_vanishes, Int.mul_zero]

/-- Theorem 3 (Exact algebraic Cauchy-Schwarz bound on `det3`):
    `det(a, b, c)^2 ≤ |a × b|^2 * |c|^2`, i.e., proportional to `|sin θ(a, b)|`. -/
theorem cf_det_sq_le_cross_norm_sq (a b c : Vec3) :
    det3 a b c * det3 a b c ≤ normSq (cross a b) * normSq c := by
  exact dot_sq_le_normSq_mul (cross a b) c

/-- Theorem 4 (Division-free Constantin-Fefferman 1993 geometric kernel bound):
    `D(a, b, y)^2 ≤ |a|^2 * |a × b|^2 * |y|^4`,
    yielding `|D(ξ, ξ', ŷ)| ≤ |sin θ(ξ, ξ')|` after normalization. -/
theorem cf_kernel_sq_le_sin_sq (a b y : Vec3) :
    cfKernel a b y * cfKernel a b y ≤
      normSq a * normSq (cross a b) * (normSq y * normSq y) := by
  unfold cfKernel
  have h1 : dot y a * dot y a ≤ normSq y * normSq a := dot_sq_le_normSq_mul y a
  have h2 : det3 a b y * det3 a b y ≤ normSq (cross a b) * normSq y :=
    cf_det_sq_le_cross_norm_sq a b y
  have hdet_nn : 0 ≤ det3 a b y * det3 a b y := int_sq_nonneg (det3 a b y)
  have hya_nn : 0 ≤ normSq y * normSq a := Int.mul_nonneg (normSq_nonneg y) (normSq_nonneg a)
  have hmul :
      (dot y a * dot y a) * (det3 a b y * det3 a b y) ≤
        (normSq y * normSq a) * (normSq (cross a b) * normSq y) :=
    Int.mul_le_mul h1 h2 hdet_nn hya_nn
  have hlhs :
      (dot y a * det3 a b y) * (dot y a * det3 a b y) =
        (dot y a * dot y a) * (det3 a b y * det3 a b y) :=
    cross_prod_pair (dot y a) (det3 a b y) (dot y a) (det3 a b y)
  have hrhs :
      (normSq y * normSq a) * (normSq (cross a b) * normSq y) =
        normSq a * normSq (cross a b) * (normSq y * normSq y) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [hlhs, ← hrhs]
  exact hmul

/-- Theorem 5 (CF coherence-to-StageAB9 Riccati depletion bridge):
    If direction coherence bounds the CF stretching term by `(p^2 / q^2) * S_max`,
    and the depleted budget satisfies `p^2 * S_max ≤ q^2 * (visc * diss)`, then `S_cf ≤ visc * diss`. -/
theorem cf_coherence_depletion_riccati_bridge
    (p q S_cf S_max visc diss : Int)
    (hq : 0 < q)
    (hcf : q * q * S_cf ≤ p * p * S_max)
    (hdiss : p * p * S_max ≤ q * q * (visc * diss)) :
    S_cf ≤ visc * diss := by
  have hqq : 0 < q * q := Int.mul_pos hq hq
  have hchain : q * q * S_cf ≤ q * q * (visc * diss) := Int.le_trans hcf hdiss
  exact Int.le_of_mul_le_mul_left hchain hqq

/-- Theorem 6 (Certified integer witnesses via `decide`):
    parallel & anti-parallel vanishing, `|sin θ| ≤ 1/14` pair `(14,0,0)` & `(14,1,0)`,
    and explicit CF kernel inequality verification. -/
theorem cf_witness_certified :
    cfKernel ⟨3, 4, 0⟩ ⟨6, 8, 0⟩ ⟨1, 2, 5⟩ = 0 ∧
    cfKernel ⟨3, 4, 0⟩ ⟨-3, -4, 0⟩ ⟨1, 2, 5⟩ = 0 ∧
    14 * 14 * normSq (cross ⟨14, 0, 0⟩ ⟨14, 1, 0⟩) ≤
      normSq ⟨14, 0, 0⟩ * normSq ⟨14, 1, 0⟩ ∧
    cfKernel ⟨14, 0, 0⟩ ⟨14, 1, 0⟩ ⟨1, 0, 1⟩ *
      cfKernel ⟨14, 0, 0⟩ ⟨14, 1, 0⟩ ⟨1, 0, 1⟩ ≤
      normSq ⟨14, 0, 0⟩ * normSq (cross ⟨14, 0, 0⟩ ⟨14, 1, 0⟩) *
        (normSq ⟨1, 0, 1⟩ * normSq ⟨1, 0, 1⟩) := by
  decide

#print axioms cf_kernel_parallel_vanishes
#print axioms cf_kernel_parallel_zero
#print axioms cf_det_sq_le_cross_norm_sq
#print axioms cf_kernel_sq_le_sin_sq
#print axioms cf_coherence_depletion_riccati_bridge
#print axioms cf_witness_certified

end NSForcedT3.StageAB10
