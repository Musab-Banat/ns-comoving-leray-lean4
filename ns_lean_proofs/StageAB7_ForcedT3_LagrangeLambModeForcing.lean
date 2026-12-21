/-!
# Stage AB-7: 3D Lagrange Lamb-Helicity Identity, Beltrami Lamb Vanishing,
#             Helicity-Induced Lamb Depletion & Mode-Restricted Forcing Bernstein Bound on Forced T^3

honesty_note:
This file formalizes ONLY:
  (1) The exact 3D Lagrange identity `|u × ω|^2 + (u · ω)^2 = |u|^2 |ω|^2` for all `u, ω ∈ Z^3`,
  (2) Exact vanishing of the Lamb vector `|u × (κ u)|^2 = 0` for Beltrami-aligned fields,
  (3) 75% squared-Lamb depletion (`4 |u × ω|^2 ≤ |u|^2 |ω|^2`) whenever `4 (u · ω)^2 ≥ 3 |u|^2 |ω|^2`, and
  (4) The iterated inverse Bernstein inequality `k2^m * f_mode ≤ Kf2^m * f_mode` for band-limited forcing
      supported on `|k|^2 ≤ Kf^2` on Forced T^3.
It does NOT prove global regularity for arbitrary large smooth data on T^3,
and it does NOT solve the Clay Millennium Problem on free R^3 (f ≡ 0).
-/

namespace NSForcedT3.StageAB7

def honesty_note : String :=
  "Stage AB-7 (Forced T^3): Formalizes the 3D Lagrange Lamb-helicity identity, Beltrami Lamb vanishing, helicity-induced Lamb depletion, and mode-restricted forcing Bernstein inequality on T^3. Does NOT solve the Clay Millennium Problem on free R^3 (f == 0)."

structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving Repr, DecidableEq

def dot (u w : Vec3) : Int :=
  u.x * w.x + u.y * w.y + u.z * w.z

def normSq (u : Vec3) : Int :=
  u.x * u.x + u.y * u.y + u.z * u.z

def cross (u w : Vec3) : Vec3 :=
  ⟨u.y * w.z - u.z * w.y, u.z * w.x - u.x * w.z, u.x * w.y - u.y * w.x⟩

private theorem expand_add_sq (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  have h1 : (a + b) * (a + b) = a * (a + b) + b * (a + b) := Int.add_mul a b (a + b)
  have h2 : a * (a + b) = a * a + a * b := Int.mul_add a a b
  have h3 : b * (a + b) = b * a + b * b := Int.mul_add b a b
  have h4 : b * a = a * b := Int.mul_comm b a
  omega

private theorem expand_sub_sq (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  have h1 : (a - b) * (a - b) = a * (a - b) - b * (a - b) := Int.sub_mul a b (a - b)
  have h2 : a * (a - b) = a * a - a * b := Int.mul_sub a a b
  have h3 : b * (a - b) = b * a - b * b := Int.mul_sub b a b
  have h4 : b * a = a * b := Int.mul_comm b a
  omega

private theorem expand_add3_sq (p q r : Int) :
    (p + q + r) * (p + q + r) =
      p * p + q * q + r * r + 2 * (p * q) + 2 * (p * r) + 2 * (q * r) := by
  have h1 := expand_add_sq (p + q) r
  have h2 := expand_add_sq p q
  have h3 : (p + q) * r = p * r + q * r := Int.add_mul p q r
  omega

private theorem expand_mul33 (a1 a2 a3 b1 b2 b3 : Int) :
    (a1 + a2 + a3) * (b1 + b2 + b3) =
      a1 * b1 + a1 * b2 + a1 * b3 +
      a2 * b1 + a2 * b2 + a2 * b3 +
      a3 * b1 + a3 * b2 + a3 * b3 := by
  have h1 : (a1 + a2 + a3) * (b1 + b2 + b3) = (a1 + a2) * (b1 + b2 + b3) + a3 * (b1 + b2 + b3) :=
    Int.add_mul (a1 + a2) a3 (b1 + b2 + b3)
  have h2 : (a1 + a2) * (b1 + b2 + b3) = a1 * (b1 + b2 + b3) + a2 * (b1 + b2 + b3) :=
    Int.add_mul a1 a2 (b1 + b2 + b3)
  have ha1 : a1 * (b1 + b2 + b3) = a1 * b1 + a1 * b2 + a1 * b3 := by
    rw [Int.mul_add, Int.mul_add]
  have ha2 : a2 * (b1 + b2 + b3) = a2 * b1 + a2 * b2 + a2 * b3 := by
    rw [Int.mul_add, Int.mul_add]
  have ha3 : a3 * (b1 + b2 + b3) = a3 * b1 + a3 * b2 + a3 * b3 := by
    rw [Int.mul_add, Int.mul_add]
  omega

private theorem mul_pair (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b (c * d), Int.mul_left_comm b c d, ← Int.mul_assoc a c (b * d)]

private theorem cross_pair_eq (a b c d : Int) : (a * d) * (c * b) = (a * b) * (c * d) := by
  rw [mul_pair a d c b, mul_pair a b c d, Int.mul_comm d b]

/-- Exact 3D Lagrange Lamb-Helicity Identity:
    `|u × ω|^2 + (u · ω)^2 = |u|^2 * |ω|^2`. -/
theorem lagrange_lamb_helicity_identity (u w : Vec3) :
    normSq (cross u w) + dot u w * dot u w = normSq u * normSq w := by
  unfold normSq cross dot
  dsimp only
  have hc1 := expand_sub_sq (u.y * w.z) (u.z * w.y)
  have hc2 := expand_sub_sq (u.z * w.x) (u.x * w.z)
  have hc3 := expand_sub_sq (u.x * w.y) (u.y * w.x)
  have hd  := expand_add3_sq (u.x * w.x) (u.y * w.y) (u.z * w.z)
  have hp  := expand_mul33 (u.x * u.x) (u.y * u.y) (u.z * u.z) (w.x * w.x) (w.y * w.y) (w.z * w.z)
  have s11 := mul_pair u.x w.x u.x w.x
  have s12 := mul_pair u.x w.y u.x w.y
  have s13 := mul_pair u.x w.z u.x w.z
  have s21 := mul_pair u.y w.x u.y w.x
  have s22 := mul_pair u.y w.y u.y w.y
  have s23 := mul_pair u.y w.z u.y w.z
  have s31 := mul_pair u.z w.x u.z w.x
  have s32 := mul_pair u.z w.y u.z w.y
  have s33 := mul_pair u.z w.z u.z w.z
  have x12 := cross_pair_eq u.x w.x u.y w.y
  have x13 := cross_pair_eq u.x w.x u.z w.z
  have x23 := cross_pair_eq u.y w.y u.z w.z
  have x31 : (u.z * w.x) * (u.x * w.z) = (u.x * w.x) * (u.z * w.z) := by
    rw [Int.mul_comm (u.z * w.x) (u.x * w.z), x13]
  omega

/-- Beltrami Lamb Vanishing:
    If `ω = κ u` (exact Beltrami alignment, e.g. ABC eigenfunctions on T^3),
    then the nonlinear Lamb vector vanishes identically: `|u × (κ u)|^2 = 0`. -/
theorem beltrami_lamb_vanishes (u : Vec3) (k : Int) :
    normSq (cross u ⟨k * u.x, k * u.y, k * u.z⟩) = 0 := by
  unfold normSq cross
  dsimp only
  have h1 : u.y * (k * u.z) = u.z * (k * u.y) := by
    rw [Int.mul_left_comm u.y k u.z, Int.mul_left_comm u.z k u.y, Int.mul_comm u.y u.z]
  have h2 : u.z * (k * u.x) = u.x * (k * u.z) := by
    rw [Int.mul_left_comm u.z k u.x, Int.mul_left_comm u.x k u.z, Int.mul_comm u.z u.x]
  have h3 : u.x * (k * u.y) = u.y * (k * u.x) := by
    rw [Int.mul_left_comm u.x k u.y, Int.mul_left_comm u.y k u.x, Int.mul_comm u.x u.y]
  rw [h1, h2, h3]
  omega

/-- Helicity-Induced Lamb Depletion:
    Whenever relative helicity satisfies `4 * (u · ω)^2 ≥ 3 * |u|^2 * |ω|^2` (`cos^2 α ≥ 3/4`),
    the squared Lamb vector is depleted by at least 75%: `4 * |u × ω|^2 ≤ |u|^2 * |ω|^2`. -/
theorem lamb_depletion_from_helicity (u w : Vec3)
    (hhel : 3 * (normSq u * normSq w) ≤ 4 * (dot u w * dot u w)) :
    4 * normSq (cross u w) ≤ normSq u * normSq w := by
  have hid := lagrange_lamb_helicity_identity u w
  omega

/-- Iterated Inverse Bernstein Inequality for Band-Limited Forcing on T^3:
    If a Fourier mode satisfies `k2 ≤ Kf2`, then for every Sobolev order `m ∈ Nat`,
    `k2^m * f_mode ≤ Kf2^m * f_mode`. -/
theorem mode_restricted_forcing_bernstein (k2 Kf2 m f_mode : Nat)
    (hband : k2 ≤ Kf2) :
    k2 ^ m * f_mode ≤ Kf2 ^ m * f_mode := by
  exact Nat.mul_le_mul_right f_mode (Nat.pow_le_pow_left hband m)

#print axioms lagrange_lamb_helicity_identity
#print axioms beltrami_lamb_vanishes
#print axioms lamb_depletion_from_helicity
#print axioms mode_restricted_forcing_bernstein

end NSForcedT3.StageAB7
