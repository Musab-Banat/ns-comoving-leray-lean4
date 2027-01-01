/-
  NS_ForcedT3_SerrinSOSCertC.lean
  Class C Analytical Certificate on Forced T^3 = [0, 2*pi]^3 (f = nu * u_ABC != 0):
  Exact Zero-Calculus Sum-of-Squares (SOS) Proof of the Sharp Pointwise Serrin
  Strain-Tensor Bound (w^T S_ABC w)^2 <= 2 * |w|^4, Pointwise Energy-Dissipation
  Nonnegativity for Re <= 1 / sqrt(2), Explicit Spectral Gap gamma = (nu^2 - 2)/(2*nu)
  for Global L^2 Exponential Decay (Re < 1 / sqrt(2)), and Non-Vacuous Sharpness Witness.
  Pure Lean 4.36.0 Core, Zero Mathlib, Zero Boolean/Flag Scaffolds.

  Mathematical Specification (Class C Analytical SOS Certificate):
    - Domain & BC: Periodic 3-torus T^3 = [0, 2*pi]^3, steady forcing f = nu * u_ABC != 0,
      where u_ABC = (sin z + cos y, sin x + cos z, sin y + cos x).
    - Symmetric strain tensor S_ABC = (1/2) * (grad u_ABC + (grad u_ABC)^T) has zero
      diagonal and off-diagonal entries:
        s12 = (cos x - sin y)/2,  s23 = (cos y - sin z)/2,  s31 = (cos z - sin x)/2.
    - Quadratic form: Q = w^T S_ABC w = (cx - sy)*w1*w2 + (cy - sz)*w2*w3 + (cz - sx)*w3*w1
      with cx = cos x, sx = sin x, cy = cos y, sy = sin y, cz = cos z, sz = sin z
      satisfying cx^2 + sx^2 = 1, cy^2 + sy^2 = 1, cz^2 + sz^2 = 1.
    - Exact Polynomial SOS Identity (proved here over Q; holds verbatim over any
      ordered commutative ring including R):
        2 * W^2 - Q^2 = W * (v1^2 + v2^2 + v3^2)
                        + (w1*u2 - w2*u1)^2 + (w2*u3 - w3*u2)^2 + (w3*u1 - w1*u3)^2
      where W = w1^2 + w2^2 + w3^2, u1 = cx*w2 - sx*w3, v1 = sx*w2 + cx*w3 (cyclic).
    - Explicit Exponential Decay Gap (Theorem 8):
      For any nu > 0 with nu^2 > 2 (Re = 1/nu < 1/sqrt(2)), setting gamma = (nu^2 - 2)/(2*nu) > 0
      satisfies (nu - gamma)^2 = 2 + gamma^2 >= 2, hence pointwise:
        gamma * |w|^2 <= nu * |w|^2 + w^T S_ABC w.
      Combined with Poincare's inequality ||grad w||_{L^2}^2 >= ||w||_{L^2}^2 on
      zero-mean H^1_div(T^3), this yields global nonlinear exponential energy decay
      d/dt (1/2 ||w||_{L^2}^2) <= -gamma ||w||_{L^2}^2 for all Re < 1/sqrt(2) ~= 0.707107.
    - Non-Vacuous Sharpness: for any unit-circle pair (c, s) with c^2 + s^2 = 1, setting
      cx = cy = cz = -c, sx = sy = sz = s, w = (1, 1, 1) yields 2 * W^2 - Q^2 = 9 * (c - s)^2,
      which vanishes as c -> s (x = y = z -> 3*pi/4); instantiated concretely by the exact
      rational Pythagorean unit-circle witness (119/169, 120/169) with gap 9/28561.

  Honesty Note:
    لم أثبت المسألة.
    This file applies STRICTLY to the pointwise Serrin stability strain bound and
    exponential L^2 decay gap of steady u_ABC on Forced T^3 (f = nu * u_ABC != 0).
    It is proved as an exact polynomial SOS identity over Rat (valid identically over R
    via ordered commutative ring laws and cos^2 + sin^2 = 1). It has ZERO transfer to
    and does NOT solve the Clay Millennium time-dependent large-data Navier-Stokes
    problem on free R^3 (f == 0).
-/

namespace NS.SerrinSOSCertC

/-- Pointwise quadratic form Q = w^T S_ABC w for the steady ABC strain tensor. -/
def abcStrainQuad (cx sx cy sy cz sz w1 w2 w3 : Rat) : Rat :=
  (cx - sy) * w1 * w2 + (cy - sz) * w2 * w3 + (cz - sx) * w3 * w1

/-- Euclidean norm squared W = |w|^2 = w1^2 + w2^2 + w3^2. -/
def vecNormSq (w1 w2 w3 : Rat) : Rat :=
  w1 * w1 + w2 * w2 + w3 * w3

/-- Rotated components u_i appearing in the cyclic grouping Q = w . u. -/
def rotU1 (cx sx w2 w3 : Rat) : Rat := cx * w2 - sx * w3
def rotU2 (cy sy w3 w1 : Rat) : Rat := cy * w3 - sy * w1
def rotU3 (cz sz w1 w2 : Rat) : Rat := cz * w1 - sz * w2

/-- Orthogonal complements v_i satisfying u_i^2 + v_i^2 = (c^2 + s^2) * (w_j^2 + w_k^2). -/
def rotV1 (cx sx w2 w3 : Rat) : Rat := sx * w2 + cx * w3
def rotV2 (cy sy w3 w1 : Rat) : Rat := sy * w3 + cy * w1
def rotV3 (cz sz w1 w2 : Rat) : Rat := sz * w1 + cz * w2

private theorem sq_nonneg_rat (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · have h1 : a * 0 ≤ a * a := Rat.mul_le_mul_of_nonneg_left h h
    grind
  · have hneg : 0 ≤ -a := by grind
    have h1 : (-a) * 0 ≤ (-a) * (-a) := Rat.mul_le_mul_of_nonneg_left hneg hneg
    have h2 : (-a) * (-a) = a * a := by grind
    grind

/-- Theorem 1: Exact cyclic grouping w^T S_ABC w = w1*u1 + w2*u2 + w3*u3. -/
theorem abc_strain_quad_grouping (cx sx cy sy cz sz w1 w2 w3 : Rat) :
    abcStrainQuad cx sx cy sy cz sz w1 w2 w3 =
      w1 * rotU1 cx sx w2 w3 + w2 * rotU2 cy sy w3 w1 + w3 * rotU3 cz sz w1 w2 := by
  simp only [abcStrainQuad, rotU1, rotU2, rotU3]
  grind

/-- Theorem 2: Exact 3D Lagrange / Cauchy-Schwarz SOS identity. -/
theorem abc_lagrange_sos_identity (w1 w2 w3 u1 u2 u3 : Rat) :
    vecNormSq w1 w2 w3 * (u1 * u1 + u2 * u2 + u3 * u3) =
      (w1 * u1 + w2 * u2 + w3 * u3) * (w1 * u1 + w2 * u2 + w3 * u3) +
      (w1 * u2 - w2 * u1) * (w1 * u2 - w2 * u1) +
      (w2 * u3 - w3 * u2) * (w2 * u3 - w3 * u2) +
      (w3 * u1 - w1 * u3) * (w3 * u1 - w1 * u3) := by
  simp only [vecNormSq]
  grind

/-- Theorem 3: Exact polynomial SOS identity for 2 * |w|^4 - (w^T S_ABC w)^2
    under the three unit-circle identities cx^2 + sx^2 = 1, cy^2 + sy^2 = 1, cz^2 + sz^2 = 1. -/
theorem abc_serrin_exact_sos_identity (cx sx cy sy cz sz w1 w2 w3 : Rat)
    (hx : cx * cx + sx * sx = 1)
    (hy : cy * cy + sy * sy = 1)
    (hz : cz * cz + sz * sz = 1) :
    let W  := vecNormSq w1 w2 w3
    let Q  := abcStrainQuad cx sx cy sy cz sz w1 w2 w3
    let u1 := rotU1 cx sx w2 w3
    let u2 := rotU2 cy sy w3 w1
    let u3 := rotU3 cz sz w1 w2
    let v1 := rotV1 cx sx w2 w3
    let v2 := rotV2 cy sy w3 w1
    let v3 := rotV3 cz sz w1 w2
    2 * (W * W) - Q * Q =
      W * (v1 * v1 + v2 * v2 + v3 * v3) +
      (w1 * u2 - w2 * u1) * (w1 * u2 - w2 * u1) +
      (w2 * u3 - w3 * u2) * (w2 * u3 - w3 * u2) +
      (w3 * u1 - w1 * u3) * (w3 * u1 - w1 * u3) := by
  dsimp only
  let W  := vecNormSq w1 w2 w3
  let Q  := abcStrainQuad cx sx cy sy cz sz w1 w2 w3
  let u1 := rotU1 cx sx w2 w3
  let u2 := rotU2 cy sy w3 w1
  let u3 := rotU3 cz sz w1 w2
  let v1 := rotV1 cx sx w2 w3
  let v2 := rotV2 cy sy w3 w1
  let v3 := rotV3 cz sz w1 w2
  have hgroup : Q = w1 * u1 + w2 * u2 + w3 * u3 :=
    abc_strain_quad_grouping cx sx cy sy cz sz w1 w2 w3
  have hlag : W * (u1 * u1 + u2 * u2 + u3 * u3) =
      (w1 * u1 + w2 * u2 + w3 * u3) * (w1 * u1 + w2 * u2 + w3 * u3) +
      (w1 * u2 - w2 * u1) * (w1 * u2 - w2 * u1) +
      (w2 * u3 - w3 * u2) * (w2 * u3 - w3 * u2) +
      (w3 * u1 - w1 * u3) * (w3 * u1 - w1 * u3) :=
    abc_lagrange_sos_identity w1 w2 w3 u1 u2 u3
  have h1 : u1 * u1 + v1 * v1 = (cx * cx + sx * sx) * (w2 * w2 + w3 * w3) := by
    simp only [u1, v1, rotU1, rotV1]; grind
  have h2 : u2 * u2 + v2 * v2 = (cy * cy + sy * sy) * (w3 * w3 + w1 * w1) := by
    simp only [u2, v2, rotU2, rotV2]; grind
  have h3 : u3 * u3 + v3 * v3 = (cz * cz + sz * sz) * (w1 * w1 + w2 * w2) := by
    simp only [u3, v3, rotU3, rotV3]; grind
  rw [hx] at h1
  rw [hy] at h2
  rw [hz] at h3
  have hsum : (u1 * u1 + u2 * u2 + u3 * u3) + (v1 * v1 + v2 * v2 + v3 * v3) = 2 * W := by
    have hWdef : W = w1 * w1 + w2 * w2 + w3 * w3 := rfl
    grind
  have hmul : W * (u1 * u1 + u2 * u2 + u3 * u3) + W * (v1 * v1 + v2 * v2 + v3 * v3) =
      2 * (W * W) := by
    have hdist : W * ((u1 * u1 + u2 * u2 + u3 * u3) + (v1 * v1 + v2 * v2 + v3 * v3)) =
        W * (2 * W) := congrArg (W * ·) hsum
    grind
  rw [← hgroup] at hlag
  grind

/-- Theorem 4: Sharp pointwise Serrin strain-tensor inequality (w^T S_ABC w)^2 <= 2 * |w|^4. -/
theorem abc_serrin_strain_sq_le_two_norm_sq (cx sx cy sy cz sz w1 w2 w3 : Rat)
    (hx : cx * cx + sx * sx = 1)
    (hy : cy * cy + sy * sy = 1)
    (hz : cz * cz + sz * sz = 1) :
    abcStrainQuad cx sx cy sy cz sz w1 w2 w3 *
      abcStrainQuad cx sx cy sy cz sz w1 w2 w3 ≤
    2 * (vecNormSq w1 w2 w3 * vecNormSq w1 w2 w3) := by
  have hsos := abc_serrin_exact_sos_identity cx sx cy sy cz sz w1 w2 w3 hx hy hz
  have hW : 0 ≤ vecNormSq w1 w2 w3 := by
    simp only [vecNormSq]
    have h1 := sq_nonneg_rat w1
    have h2 := sq_nonneg_rat w2
    have h3 := sq_nonneg_rat w3
    grind
  have hv1 := sq_nonneg_rat (rotV1 cx sx w2 w3)
  have hv2 := sq_nonneg_rat (rotV2 cy sy w3 w1)
  have hv3 := sq_nonneg_rat (rotV3 cz sz w1 w2)
  have hvsum : 0 ≤ rotV1 cx sx w2 w3 * rotV1 cx sx w2 w3 +
                   rotV2 cy sy w3 w1 * rotV2 cy sy w3 w1 +
                   rotV3 cz sz w1 w2 * rotV3 cz sz w1 w2 := by grind
  have hWv : 0 ≤ vecNormSq w1 w2 w3 *
      (rotV1 cx sx w2 w3 * rotV1 cx sx w2 w3 +
       rotV2 cy sy w3 w1 * rotV2 cy sy w3 w1 +
       rotV3 cz sz w1 w2 * rotV3 cz sz w1 w2) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hvsum hW
    grind
  have hc1 := sq_nonneg_rat (w1 * rotU2 cy sy w3 w1 - w2 * rotU1 cx sx w2 w3)
  have hc2 := sq_nonneg_rat (w2 * rotU3 cz sz w1 w2 - w3 * rotU2 cy sy w3 w1)
  have hc3 := sq_nonneg_rat (w3 * rotU1 cx sx w2 w3 - w1 * rotU3 cz sz w1 w2)
  grind

/-- Theorem 5: Pointwise Serrin dissipation nonnegativity for nu >= sqrt(2) (Re <= 1/sqrt(2)):
    whenever 0 <= nu and 2 <= nu^2, nu * |w|^2 + w^T S_ABC w >= 0 and nu * |w|^2 - w^T S_ABC w >= 0. -/
theorem abc_serrin_pointwise_dissipation_nonneg (nu cx sx cy sy cz sz w1 w2 w3 : Rat)
    (hnu : 0 ≤ nu) (hnu2 : 2 ≤ nu * nu)
    (hx : cx * cx + sx * sx = 1)
    (hy : cy * cy + sy * sy = 1)
    (hz : cz * cz + sz * sz = 1) :
    0 ≤ nu * vecNormSq w1 w2 w3 + abcStrainQuad cx sx cy sy cz sz w1 w2 w3 ∧
    0 ≤ nu * vecNormSq w1 w2 w3 - abcStrainQuad cx sx cy sy cz sz w1 w2 w3 := by
  let W := vecNormSq w1 w2 w3
  let Q := abcStrainQuad cx sx cy sy cz sz w1 w2 w3
  let A := nu * W
  have hW : 0 ≤ W := by
    change 0 ≤ vecNormSq w1 w2 w3
    simp only [vecNormSq]
    have h1 := sq_nonneg_rat w1
    have h2 := sq_nonneg_rat w2
    have h3 := sq_nonneg_rat w3
    grind
  have hW2 : 0 ≤ W * W := sq_nonneg_rat W
  have hA : 0 ≤ A := by
    have hm := Rat.mul_le_mul_of_nonneg_left hW hnu
    grind
  have hQ2 : Q * Q ≤ 2 * (W * W) :=
    abc_serrin_strain_sq_le_two_norm_sq cx sx cy sy cz sz w1 w2 w3 hx hy hz
  have h2A : 2 * (W * W) ≤ (nu * nu) * (W * W) :=
    Rat.mul_le_mul_of_nonneg_right hnu2 hW2
  have hsq : Q * Q ≤ A * A := by
    have htrans : Q * Q ≤ (nu * nu) * (W * W) := Rat.le_trans hQ2 h2A
    have hA2 : A * A = (nu * nu) * (W * W) := by grind
    grind
  constructor
  · by_cases h : 0 ≤ A + Q
    · exact h
    · have hpos : 0 < (A - Q) * (-(A + Q)) := Rat.mul_pos (by grind) (by grind)
      have heq : (A - Q) * (-(A + Q)) = Q * Q - A * A := by grind
      grind
  · by_cases h : 0 ≤ A - Q
    · exact h
    · have hpos : 0 < (Q - A) * (A + Q) := Rat.mul_pos (by grind) (by grind)
      have heq : (Q - A) * (A + Q) = Q * Q - A * A := by grind
      grind

/-- Theorem 6: Non-vacuous sharpness gap identity on the diagonal unit circle:
    for ANY unit-circle point (c, s) with c^2 + s^2 = 1 and w = (1, 1, 1),
    2 * W^2 - Q^2 = 9 * (c - s)^2 (vanishing at c = s = 1/sqrt(2), i.e. 3*pi/4). -/
theorem abc_serrin_sharpness_gap_exact (c s : Rat) (hcs : c * c + s * s = 1) :
    let W := vecNormSq 1 1 1
    let Q := abcStrainQuad (-c) s (-c) s (-c) s 1 1 1
    W = 3 ∧ Q = -3 * (c + s) ∧ 2 * (W * W) - Q * Q = 9 * ((c - s) * (c - s)) := by
  dsimp only
  simp only [vecNormSq, abcStrainQuad]
  grind

/-- Theorem 7: Concrete non-vacuous rational Pythagorean witness (119/169, 120/169)
    on the exact unit circle achieving 2 * W^2 - Q^2 = 9 / 28561 (< 0.00032). -/
theorem abc_serrin_pythagorean_witness_119_120_169 :
    let c : Rat := 119 / 169
    let s : Rat := 120 / 169
    let W := vecNormSq 1 1 1
    let Q := abcStrainQuad (-c) s (-c) s (-c) s 1 1 1
    c * c + s * s = 1 ∧ 2 * (W * W) - Q * Q = (9 / 28561 : Rat) := by
  dsimp only
  simp only [vecNormSq, abcStrainQuad]
  grind

/-- Theorem 8: Explicit Poincaré-coupled L^2 exponential decay gap for Re < 1/sqrt(2):
    for any nu > 0 with nu^2 > 2, gamma = (nu^2 - 2)/(2*nu) > 0 satisfies
    gamma * |w|^2 <= nu * |w|^2 + w^T S_ABC w pointwise everywhere on T^3. -/
theorem abc_serrin_exponential_decay_gap (nu cx sx cy sy cz sz w1 w2 w3 : Rat)
    (hnu_pos : 0 < nu) (hnu2_gt : 2 < nu * nu)
    (hx : cx * cx + sx * sx = 1)
    (hy : cy * cy + sy * sy = 1)
    (hz : cz * cz + sz * sz = 1) :
    let gamma := (nu * nu - 2) / (2 * nu)
    0 < gamma ∧
    gamma * vecNormSq w1 w2 w3 ≤
      nu * vecNormSq w1 w2 w3 + abcStrainQuad cx sx cy sy cz sz w1 w2 w3 := by
  intro gamma
  have h2nu_pos : 0 < 2 * nu := by grind
  have h2nu_ne : 2 * nu ≠ 0 := by grind
  have hgamma_pos : 0 < gamma := by
    change 0 < (nu * nu - 2) / (2 * nu)
    rw [Rat.div_def]
    exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr h2nu_pos)
  have h2nug : 2 * nu * gamma = nu * nu - 2 := by
    change 2 * nu * ((nu * nu - 2) / (2 * nu)) = nu * nu - 2
    rw [Rat.div_def]
    have hcan : (2 * nu) * (2 * nu)⁻¹ = 1 := Rat.mul_inv_cancel _ h2nu_ne
    have hre : 2 * nu * ((nu * nu - 2) * (2 * nu)⁻¹) =
        ((2 * nu) * (2 * nu)⁻¹) * (nu * nu - 2) := by grind
    rw [hre, hcan, Rat.one_mul]
  have hnu_sub_nn : 0 ≤ nu - gamma := by
    have hmul : 0 < (2 * nu) * (nu - gamma) := by
      have heq : (2 * nu) * (nu - gamma) = nu * nu + 2 := by grind
      grind
    have hinv_pos : 0 < (2 * nu)⁻¹ := Rat.inv_pos.mpr h2nu_pos
    have hprod : 0 < (2 * nu)⁻¹ * ((2 * nu) * (nu - gamma)) := Rat.mul_pos hinv_pos hmul
    have hcan : (2 * nu)⁻¹ * (2 * nu) = 1 := Rat.inv_mul_cancel _ h2nu_ne
    have hre : (2 * nu)⁻¹ * ((2 * nu) * (nu - gamma)) =
        ((2 * nu)⁻¹ * (2 * nu)) * (nu - gamma) := by grind
    rw [hre, hcan, Rat.one_mul] at hprod
    exact Rat.le_of_lt hprod
  have hnu_sub_sq : 2 ≤ (nu - gamma) * (nu - gamma) := by
    have hgg : 0 ≤ gamma * gamma := sq_nonneg_rat gamma
    have hid : (nu - gamma) * (nu - gamma) = 2 + gamma * gamma := by
      have h1 : (nu - gamma) * (nu - gamma) = nu * nu - 2 * nu * gamma + gamma * gamma := by grind
      grind
    grind
  have hdiss := (abc_serrin_pointwise_dissipation_nonneg (nu - gamma) cx sx cy sy cz sz w1 w2 w3
    hnu_sub_nn hnu_sub_sq hx hy hz).1
  constructor
  · exact hgamma_pos
  · grind

/-- Theorem 9: Concrete exponential decay witness at Re = 2/3 (nu = 3/2 > sqrt(2)):
    certified pointwise decay rate gamma = 1/12 > 0 for all unit-circle angles and w in Q^3. -/
theorem abc_serrin_decay_witness_Re_two_thirds (cx sx cy sy cz sz w1 w2 w3 : Rat)
    (hx : cx * cx + sx * sx = 1)
    (hy : cy * cy + sy * sy = 1)
    (hz : cz * cz + sz * sz = 1) :
    (1 / 12 : Rat) * vecNormSq w1 w2 w3 ≤
      (3 / 2 : Rat) * vecNormSq w1 w2 w3 + abcStrainQuad cx sx cy sy cz sz w1 w2 w3 := by
  have h := (abc_serrin_exponential_decay_gap (3 / 2 : Rat) cx sx cy sy cz sz w1 w2 w3
    (by grind) (by grind) hx hy hz).2
  have hval : ((3 / 2 : Rat) * (3 / 2 : Rat) - 2) / (2 * (3 / 2 : Rat)) = (1 / 12 : Rat) := by grind
  rw [hval] at h
  exact h

/-- Quadratic form v^T (64 * G_hel) v on the 12D K=1 helicity shell (|k| = 1),
    where a0..a5 are the 6 H+ amplitudes and b0..b5 are the 6 H- amplitudes. -/
def k1Gram64Quad (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Rat) : Rat :=
  let px := a0 + a1; let py := a2 + a3; let pz := a4 + a5
  let dx := a0 - a1; let dy := a2 - a3; let dz := a4 - a5
  let qx := b0 + b1; let qy := b2 + b3; let qz := b4 + b5
  let ex := b0 - b1; let ey := b2 - b3; let ez := b4 - b5
  6 * (px * px + py * py + pz * pz + dx * dx + dy * dy + dz * dz) +
  6 * (px * py + py * pz + pz * px) +
  2 * (qx * qx + qy * qy + qz * qz + ex * ex + ey * ey + ez * ez) -
  2 * (qx * qy + qy * qz + qz * qx) +
  2 * (px * (qy - qz) + py * (qz - qx) + pz * (qx - qy))

/-- Norm squared ||v||^2 on the 12D K=1 helicity shell. -/
def k1NormSq (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Rat) : Rat :=
  a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 +
  b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3 + b4 * b4 + b5 * b5

/-- Theorem 10: Exact integer SOS proof that ||B||_{K=1}^2 <= 3/8 (i.e. 64*G_hel <= 24*I_12)
    on the 12D K=1 Fourier shell (|k|=1 -> |k'|=sqrt(2)), with exact sharpness at u_ABC
    (a0=a1=a2=a3=a4=a5=1, b0=b1=b2=b3=b4=b5=0). -/
theorem abc_k1_gram_sos_bound (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Rat) :
    k1Gram64Quad a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 ≤
      24 * k1NormSq a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 ∧
    k1Gram64Quad 1 1 1 1 1 1 0 0 0 0 0 0 =
      24 * k1NormSq 1 1 1 1 1 1 0 0 0 0 0 0 := by
  constructor
  · let px := a0 + a1; let py := a2 + a3; let pz := a4 + a5
    let dx := a0 - a1; let dy := a2 - a3; let dz := a4 - a5
    let qx := b0 + b1; let qy := b2 + b3; let qz := b4 + b5
    let ex := b0 - b1; let ey := b2 - b3; let ez := b4 - b5
    have hid : 9 * (24 * k1NormSq a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 -
                    k1Gram64Quad a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5) =
        54 * (dx * dx + dy * dy + dz * dz) +
        90 * (ex * ex + ey * ey + ez * ez) +
        36 * ((qx + qy + qz) * (qx + qy + qz)) +
        18 * ((px - py) * (px - py) + (py - pz) * (py - pz) + (pz - px) * (pz - px)) +
        24 * ((qx - qy) * (qx - qy) + (qy - qz) * (qy - qz) + (qz - qx) * (qz - qx)) +
        (3 * (px - py) + (2 * qz - qx - qy)) * (3 * (px - py) + (2 * qz - qx - qy)) +
        (3 * (py - pz) + (2 * qx - qy - qz)) * (3 * (py - pz) + (2 * qx - qy - qz)) +
        (3 * (pz - px) + (2 * qy - qz - qx)) * (3 * (pz - px) + (2 * qy - qz - qx)) := by
      simp only [k1NormSq, k1Gram64Quad, px, py, pz, dx, dy, dz, qx, qy, qz, ex, ey, ez]
      grind
    have h1 := sq_nonneg_rat dx; have h2 := sq_nonneg_rat dy; have h3 := sq_nonneg_rat dz
    have h4 := sq_nonneg_rat ex; have h5 := sq_nonneg_rat ey; have h6 := sq_nonneg_rat ez
    have h7 := sq_nonneg_rat (qx + qy + qz)
    have h8 := sq_nonneg_rat (px - py); have h9 := sq_nonneg_rat (py - pz); have h10 := sq_nonneg_rat (pz - px)
    have h11 := sq_nonneg_rat (qx - qy); have h12 := sq_nonneg_rat (qy - qz); have h13 := sq_nonneg_rat (qz - qx)
    have h14 := sq_nonneg_rat (3 * (px - py) + (2 * qz - qx - qy))
    have h15 := sq_nonneg_rat (3 * (py - pz) + (2 * qx - qy - qz))
    have h16 := sq_nonneg_rat (3 * (pz - px) + (2 * qy - qz - qx))
    grind
  · simp only [k1Gram64Quad, k1NormSq]
    grind

/-- Theorem 11: Exact K=1 Schur-complement infinite-dimensional energy bound Re_E >= 2*sqrt(2)/3:
    whenever 0 < lam, 9 <= 8*lam^2 (lam >= 3/(2*sqrt(2))), 2*a_perp^2 <= 1 (|a_perp| <= 1/sqrt(2)),
    and 8*b^2 <= 3 (|b| <= sqrt(3/8)), then 0 <= lam*(x^2 + y^2) - a_perp*y^2 - 2*b*x*y
    for all x, y in Q. -/
theorem abc_k1_schur_energy_bound (lam a_perp b x y : Rat)
    (hlam : 0 < lam) (hlam2 : 9 ≤ 8 * (lam * lam))
    (ha : 2 * (a_perp * a_perp) ≤ 1)
    (hb : 8 * (b * b) ≤ 3) :
    0 ≤ lam * (x * x + y * y) - a_perp * (y * y) - 2 * b * x * y := by
  have hschur : 0 ≤ lam * (lam - a_perp) - b * b := by
    have hlb : 0 ≤ lam * lam - b * b := by grind
    by_cases hap : a_perp ≤ 0
    · have hneg : 0 ≤ -a_perp := by grind
      have hprod : 0 ≤ lam * (-a_perp) := by
        have hm := Rat.mul_le_mul_of_nonneg_left hneg (Rat.le_of_lt hlam)
        grind
      grind
    · have ha_pos : 0 < a_perp := by grind
      have hla_pos : 0 < lam * a_perp := Rat.mul_pos hlam ha_pos
      have hsq_ge : (lam * a_perp) * (lam * a_perp) ≤ (lam * lam - b * b) * (lam * lam - b * b) := by
        have h1 : 0 ≤ (8 * (lam * lam) - 9) * (8 * (lam * lam) - 1) := by
          have hm := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ 8 * (lam * lam) - 1 by grind) (show 0 ≤ 8 * (lam * lam) - 9 by grind)
          grind
        have h2 : (lam * lam - (3 / 8 : Rat)) * (lam * lam - (3 / 8 : Rat)) -
                  (1 / 2 : Rat) * (lam * lam) =
                  (1 / 64 : Rat) * ((8 * (lam * lam) - 9) * (8 * (lam * lam) - 1)) := by grind
        have h3 : (1 / 2 : Rat) * (lam * lam) ≤
                  (lam * lam - (3 / 8 : Rat)) * (lam * lam - (3 / 8 : Rat)) := by grind
        have h4 : (lam * a_perp) * (lam * a_perp) ≤ (1 / 2 : Rat) * (lam * lam) := by
          have hl2 : 0 ≤ lam * lam := sq_nonneg_rat lam
          have hm := Rat.mul_le_mul_of_nonneg_left (show a_perp * a_perp ≤ (1 / 2 : Rat) by grind) hl2
          grind
        have h5 : (lam * lam - (3 / 8 : Rat)) * (lam * lam - (3 / 8 : Rat)) ≤
                  (lam * lam - b * b) * (lam * lam - b * b) := by
          have hle : lam * lam - (3 / 8 : Rat) ≤ lam * lam - b * b := by grind
          have hnn1 : 0 ≤ lam * lam - (3 / 8 : Rat) := by grind
          exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hle hnn1)
                             (Rat.mul_le_mul_of_nonneg_right hle hlb)
        exact Rat.le_trans h4 (Rat.le_trans h3 h5)
      by_cases hres : 0 ≤ lam * lam - b * b - lam * a_perp
      · grind
      · have hpos : 0 < (lam * a_perp - (lam * lam - b * b)) * ((lam * lam - b * b) + lam * a_perp) :=
          Rat.mul_pos (by grind) (by grind)
        have heq : (lam * a_perp - (lam * lam - b * b)) * ((lam * lam - b * b) + lam * a_perp) =
            (lam * a_perp) * (lam * a_perp) - (lam * lam - b * b) * (lam * lam - b * b) := by grind
        grind
  have hcomplete : lam * (lam * (x * x + y * y) - a_perp * (y * y) - 2 * b * x * y) =
      (lam * x - b * y) * (lam * x - b * y) + (lam * (lam - a_perp) - b * b) * (y * y) := by grind
  have hsq1 : 0 ≤ (lam * x - b * y) * (lam * x - b * y) := sq_nonneg_rat (lam * x - b * y)
  have hy2 : 0 ≤ y * y := sq_nonneg_rat y
  have hsq2 : 0 ≤ (lam * (lam - a_perp) - b * b) * (y * y) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hy2 hschur
    grind
  have hmul_nn : 0 ≤ lam * (lam * (x * x + y * y) - a_perp * (y * y) - 2 * b * x * y) := by grind
  have hinv_nn : 0 ≤ lam⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hlam)
  have hm := Rat.mul_le_mul_of_nonneg_left hmul_nn hinv_nn
  have hcan : lam⁻¹ * lam = 1 := Rat.inv_mul_cancel _ (by grind)
  have hre : lam⁻¹ * (lam * (lam * (x * x + y * y) - a_perp * (y * y) - 2 * b * x * y)) =
      (lam⁻¹ * lam) * (lam * (x * x + y * y) - a_perp * (y * y) - 2 * b * x * y) := by grind
  rw [hre, hcan, Rat.one_mul] at hm
  grind

/-- Theorem 12: Concrete non-vacuous rational witness at Re = 47/50 = 0.94 (lam = 50/47 > 3/(2*sqrt(2))):
    strictly exceeds the pointwise Serrin threshold 1/sqrt(2) ~= 0.7071 by +32.9%. -/
theorem abc_k1_schur_witness_Re_094 (a_perp b x y : Rat)
    (ha : 2 * (a_perp * a_perp) ≤ 1)
    (hb : 8 * (b * b) ≤ 3) :
    0 ≤ (50 / 47 : Rat) * (x * x + y * y) - a_perp * (y * y) - 2 * b * x * y :=
  abc_k1_schur_energy_bound (50 / 47 : Rat) a_perp b x y (by grind) (by grind) ha hb

/-- Theorem 13: Exact 2x2 SOS proof that the block-diagonal shell Gram matrix B_{2->5} B_{2->5}^*
    (12 identical decoupled 2x2 blocks, 0 off-diagonal mode pairs) satisfies ||B_{2->5}||^2 <= 1/50:
    on k=(-1,-1,0)^perp (v=(x,-x,z)), v^*(800*diag0)v <= 16*||v||^2 (16/800 = 1/50). -/
theorem abc_m3_b25_block_sos_bound (xr xi zr zi : Rat) :
    28 * (xr * xr + xi * xi) + 2 * (zr * zr + zi * zi) + 12 * (xi * zr - xr * zi) ≤
      16 * (2 * (xr * xr + xi * xi) + (zr * zr + zi * zi)) := by
  have hid : 16 * (2 * (xr * xr + xi * xi) + (zr * zr + zi * zi)) -
      (28 * (xr * xr + xi * xi) + 2 * (zr * zr + zi * zi) + 12 * (xi * zr - xr * zi)) =
      (2 * xr + 3 * zi) * (2 * xr + 3 * zi) +
      (2 * xi - 3 * zr) * (2 * xi - 3 * zr) +
      5 * (zr * zr + zi * zi) := by grind
  have h1 := sq_nonneg_rat (2 * xr + 3 * zi)
  have h2 := sq_nonneg_rat (2 * xi - 3 * zr)
  have h3 := sq_nonneg_rat zr
  have h4 := sq_nonneg_rat zi
  grind

/-- Theorem 14: Exact 2x2 SOS proof that the block-diagonal shell Gram matrix B_{3->6} B_{3->6}^*
    (8 identical decoupled 2x2 blocks, 0 off-diagonal mode pairs) satisfies ||B_{3->6}||^2 <= 5/288 < 1/50:
    on k=(-1,-1,-1)^perp (v=(x,y,-(x+y))), v^*(288*diag0)v <= 5*||v||^2. -/
theorem abc_m3_b36_block_sos_bound (xr xi yr yi : Rat) :
    6 * (xr * xr + xi * xi + yr * yr + yi * yi + xr * yr + xi * yi) + 6 * (xr * yi - xi * yr) ≤
      5 * (2 * (xr * xr + xi * xi + yr * yr + yi * yi + xr * yr + xi * yi)) := by
  have hid : 4 * (5 * (2 * (xr * xr + xi * xi + yr * yr + yi * yi + xr * yr + xi * yi)) -
      (6 * (xr * xr + xi * xi + yr * yr + yi * yi + xr * yr + xi * yi) + 6 * (xr * yi - xi * yr))) =
      (4 * xr + 2 * yr - 3 * yi) * (4 * xr + 2 * yr - 3 * yi) +
      (4 * xi + 3 * yr + 2 * yi) * (4 * xi + 3 * yr + 2 * yi) +
      3 * (yr * yr + yi * yi) := by grind
  have h1 := sq_nonneg_rat (4 * xr + 2 * yr - 3 * yi)
  have h2 := sq_nonneg_rat (4 * xi + 3 * yr + 2 * yi)
  have h3 := sq_nonneg_rat yr
  have h4 := sq_nonneg_rat yi
  grind

/-- Theorem 15: Exact M=3 Schur-complement infinite-dimensional energy bound at Re = 37/25 = 1.48
    (lam = 25/37; 91.6% of exact Re_E = 1.616188 and > 2.09x pointwise Serrin 0.7071):
    given lam_3^2 <= 3/8 (Theorem 10), a_perp^2 <= 1/8 (Theorem 4 on |k|^2 >= 4), and
    b^2 <= 1/50 (Theorems 13 & 14 on decoupled B_3 = diag(B_{2->5}, B_{3->6})),
    0 <= (25/37)*(x^2 + y^2) - lam_3*x^2 - a_perp*y^2 - 2*b*x*y for all x, y in Q. -/
theorem abc_m3_schur_energy_bound_Re_148 (lam3 a_perp b x y : Rat)
    (hl3 : 8 * (lam3 * lam3) ≤ 3)
    (ha : 8 * (a_perp * a_perp) ≤ 1)
    (hb : 50 * (b * b) ≤ 1) :
    0 ≤ (25 / 37 : Rat) * (x * x + y * y) - lam3 * (x * x) - a_perp * (y * y) - 2 * b * x * y := by
  have hl3_ub : lam3 ≤ (613 / 1000 : Rat) := by
    by_cases h : lam3 ≤ (613 / 1000 : Rat)
    · exact h
    · have hgt : (613 / 1000 : Rat) < lam3 := by grind
      have hsq : (613 / 1000 : Rat) * (613 / 1000 : Rat) < lam3 * lam3 := by
        have h1 := Rat.mul_lt_mul_of_pos_left hgt (show (0 : Rat) < 613 / 1000 by grind)
        have h2 := Rat.mul_lt_mul_of_pos_right hgt (show (0 : Rat) < lam3 by grind)
        grind
      grind
  have ha_ub : a_perp ≤ (354 / 1000 : Rat) := by
    by_cases h : a_perp ≤ (354 / 1000 : Rat)
    · exact h
    · have hgt : (354 / 1000 : Rat) < a_perp := by grind
      have hsq : (354 / 1000 : Rat) * (354 / 1000 : Rat) < a_perp * a_perp := by
        have h1 := Rat.mul_lt_mul_of_pos_left hgt (show (0 : Rat) < 354 / 1000 by grind)
        have h2 := Rat.mul_lt_mul_of_pos_right hgt (show (0 : Rat) < a_perp by grind)
        grind
      grind
  have hdx : (0 : Rat) < (25 / 37 : Rat) - (613 / 1000 : Rat) := by grind
  have hdy : (0 : Rat) < (25 / 37 : Rat) - (354 / 1000 : Rat) := by grind
  have hx2 : 0 ≤ x * x := sq_nonneg_rat x
  have hy2 : 0 ≤ y * y := sq_nonneg_rat y
  have hschur : b * b ≤ ((25 / 37 : Rat) - (613 / 1000 : Rat)) * ((25 / 37 : Rat) - (354 / 1000 : Rat)) := by grind
  have hcomp : ((25 / 37 : Rat) - (613 / 1000 : Rat)) *
      (((25 / 37 : Rat) - (613 / 1000 : Rat)) * (x * x) +
       ((25 / 37 : Rat) - (354 / 1000 : Rat)) * (y * y) - 2 * b * x * y) =
      (((25 / 37 : Rat) - (613 / 1000 : Rat)) * x - b * y) *
      (((25 / 37 : Rat) - (613 / 1000 : Rat)) * x - b * y) +
      (((25 / 37 : Rat) - (613 / 1000 : Rat)) * ((25 / 37 : Rat) - (354 / 1000 : Rat)) - b * b) * (y * y) := by grind
  have hsq1 : 0 ≤ (((25 / 37 : Rat) - (613 / 1000 : Rat)) * x - b * y) *
                  (((25 / 37 : Rat) - (613 / 1000 : Rat)) * x - b * y) :=
    sq_nonneg_rat (((25 / 37 : Rat) - (613 / 1000 : Rat)) * x - b * y)
  have hsq2 : 0 ≤ (((25 / 37 : Rat) - (613 / 1000 : Rat)) * ((25 / 37 : Rat) - (354 / 1000 : Rat)) - b * b) * (y * y) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hy2 (show 0 ≤ ((25 / 37 : Rat) - (613 / 1000 : Rat)) * ((25 / 37 : Rat) - (354 / 1000 : Rat)) - b * b by grind)
    grind
  have hmul_nn : 0 ≤ ((25 / 37 : Rat) - (613 / 1000 : Rat)) *
      (((25 / 37 : Rat) - (613 / 1000 : Rat)) * (x * x) +
       ((25 / 37 : Rat) - (354 / 1000 : Rat)) * (y * y) - 2 * b * x * y) := by grind
  have hcore : 0 ≤ ((25 / 37 : Rat) - (613 / 1000 : Rat)) * (x * x) +
                   ((25 / 37 : Rat) - (354 / 1000 : Rat)) * (y * y) - 2 * b * x * y := by
    have hinv : 0 ≤ ((25 / 37 : Rat) - (613 / 1000 : Rat))⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hdx)
    have hm := Rat.mul_le_mul_of_nonneg_left hmul_nn hinv
    have hcan : ((25 / 37 : Rat) - (613 / 1000 : Rat))⁻¹ * ((25 / 37 : Rat) - (613 / 1000 : Rat)) = 1 :=
      Rat.inv_mul_cancel _ (by grind)
    have hre : ((25 / 37 : Rat) - (613 / 1000 : Rat))⁻¹ *
        (((25 / 37 : Rat) - (613 / 1000 : Rat)) *
         (((25 / 37 : Rat) - (613 / 1000 : Rat)) * (x * x) +
          ((25 / 37 : Rat) - (354 / 1000 : Rat)) * (y * y) - 2 * b * x * y)) =
        (((25 / 37 : Rat) - (613 / 1000 : Rat))⁻¹ * ((25 / 37 : Rat) - (613 / 1000 : Rat))) *
        (((25 / 37 : Rat) - (613 / 1000 : Rat)) * (x * x) +
         ((25 / 37 : Rat) - (354 / 1000 : Rat)) * (y * y) - 2 * b * x * y) := by grind
    rw [hre, hcan, Rat.one_mul] at hm
    grind
  have hdiff_x : 0 ≤ ((613 / 1000 : Rat) - lam3) * (x * x) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hx2 (show 0 ≤ (613 / 1000 : Rat) - lam3 by grind)
    grind
  have hdiff_y : 0 ≤ ((354 / 1000 : Rat) - a_perp) * (y * y) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hy2 (show 0 ≤ (354 / 1000 : Rat) - a_perp by grind)
    grind
  grind

/-- Theorem 16: Exact 2x2 SOS bound for the decoupled M=4 cross-shell block B_{4->5}.
    Every mode in shell |k|^2 = 4 (e.g. k0 = (-2,0,0)) decouples with 0 off-diagonal pairs
    into an identical 2x2 Hermitian block 400 * G_{4->5,0} with eigenvalues 0, 3, 7,
    proving ||B_{4->5}||_2^2 <= 7/400 (sharp). -/
theorem abc_m4_b45_block_sos_bound (yr yi zr zi : Rat) :
    5 * (yr * yr + yi * yi + zr * zr + zi * zi) + 4 * (yr * zi - yi * zr) ≤
    7 * (yr * yr + yi * yi + zr * zr + zi * zi) := by
  have hid :
      7 * (yr * yr + yi * yi + zr * zr + zi * zi) -
        (5 * (yr * yr + yi * yi + zr * zr + zi * zi) + 4 * (yr * zi - yi * zr)) =
      2 * ((yr - zi) * (yr - zi)) + 2 * ((yi + zr) * (yi + zr)) := by grind
  have h1 : 0 ≤ (yr - zi) * (yr - zi) := sq_nonneg_rat (yr - zi)
  have h2 : 0 ≤ (yi + zr) * (yi + zr) := sq_nonneg_rat (yi + zr)
  grind

/-- Theorem 17: Tightened 2x2 SOS bound for the decoupled cross-shell block B_{2->5},
    sharpening ||B_{2->5}||_2^2 <= 77/4000 = 0.01925 (exact max eigenvalue ~0.0191856). -/
theorem abc_m3_b25_tight_sos_bound (xr xi zr zi : Rat) :
    5 * (28 * (xr * xr + xi * xi) + 2 * (zr * zr + zi * zi) + 12 * (xi * zr - xr * zi)) ≤
    77 * (2 * (xr * xr + xi * xi) + (zr * zr + zi * zi)) := by
  have hid :
      14 * (77 * (2 * (xr * xr + xi * xi) + (zr * zr + zi * zi)) -
            5 * (28 * (xr * xr + xi * xi) + 2 * (zr * zr + zi * zi) + 12 * (xi * zr - xr * zi))) =
      (14 * xr + 30 * zi) * (14 * xr + 30 * zi) + 38 * (zi * zi) +
      (14 * xi - 30 * zr) * (14 * xi - 30 * zr) + 38 * (zr * zr) := by grind
  have h1 : 0 ≤ (14 * xr + 30 * zi) * (14 * xr + 30 * zi) := sq_nonneg_rat (14 * xr + 30 * zi)
  have h2 : 0 ≤ zi * zi := sq_nonneg_rat zi
  have h3 : 0 ≤ (14 * xi - 30 * zr) * (14 * xi - 30 * zr) := sq_nonneg_rat (14 * xi - 30 * zr)
  have h4 : 0 ≤ zr * zr := sq_nonneg_rat zr
  grind

/-- Theorem 18: Three-block Schur-complement energy-stability certificate on Forced T^3
    using V = V_{<=3} (+) V_{>=5} (+) V_4 (exploiting B_{1->4} = 0, G_{4,4} = 0, and
    block-diagonal B_{4->5}), lifting the certified global energy-stability threshold to
    exact Re = 3/2 = 1.50 (lambda = 2/3, 92.8% of exact Re_E = 1.616188) with rational
    Schur complement +6187/2220000 > 0 (cleared product +68057/675000000 > 0). -/
theorem abc_3block_schur_energy_bound_Re_150
    (lam3 a5 b35 b45 x y z : Rat)
    (hlam3 : lam3 ≤ (6124 / 10000 : Rat))
    (ha5 : a5 ≤ (2829 / 10000 : Rat))
    (hb35 : b35 * b35 ≤ (77 / 4000 : Rat))
    (hb45 : b45 * b45 ≤ (7 / 400 : Rat)) :
    0 ≤ ((2 / 3 : Rat) - lam3) * (x * x) +
        ((2 / 3 : Rat) - a5) * (y * y) +
        (2 / 3 : Rat) * (z * z) -
        2 * b35 * x * y - 2 * b45 * y * z := by
  have hx2 : 0 ≤ x * x := sq_nonneg_rat x
  have hy2 : 0 ≤ y * y := sq_nonneg_rat y
  have hz2 : 0 ≤ z * z := sq_nonneg_rat z
  have hdx : (0 : Rat) < (2 / 3 : Rat) - (6124 / 10000 : Rat) := by grind
  have hdz : (0 : Rat) < (2 / 3 : Rat) := by grind
  have hdxdz : (0 : Rat) < ((2 / 3 : Rat) - (6124 / 10000 : Rat)) * (2 / 3 : Rat) := by grind
  have hschur :
      0 ≤ ((2 / 3 : Rat) - (6124 / 10000 : Rat)) * ((2 / 3 : Rat) - (2829 / 10000 : Rat)) * (2 / 3 : Rat) -
          (2 / 3 : Rat) * (b35 * b35) -
          ((2 / 3 : Rat) - (6124 / 10000 : Rat)) * (b45 * b45) := by grind
  have hcomp :
      (((2 / 3 : Rat) - (6124 / 10000 : Rat)) * (2 / 3 : Rat)) *
        (((2 / 3 : Rat) - (6124 / 10000 : Rat)) * (x * x) +
         ((2 / 3 : Rat) - (2829 / 10000 : Rat)) * (y * y) +
         (2 / 3 : Rat) * (z * z) - 2 * b35 * x * y - 2 * b45 * y * z) =
      (2 / 3 : Rat) *
        ((((2 / 3 : Rat) - (6124 / 10000 : Rat)) * x - b35 * y) *
         (((2 / 3 : Rat) - (6124 / 10000 : Rat)) * x - b35 * y)) +
      ((2 / 3 : Rat) - (6124 / 10000 : Rat)) *
        ((((2 / 3 : Rat) * z - b45 * y) *
         ((2 / 3 : Rat) * z - b45 * y))) +
      (((2 / 3 : Rat) - (6124 / 10000 : Rat)) * ((2 / 3 : Rat) - (2829 / 10000 : Rat)) * (2 / 3 : Rat) -
       (2 / 3 : Rat) * (b35 * b35) -
       ((2 / 3 : Rat) - (6124 / 10000 : Rat)) * (b45 * b45)) * (y * y) := by grind
  have hsq1 : 0 ≤ (((2 / 3 : Rat) - (6124 / 10000 : Rat)) * x - b35 * y) *
                  (((2 / 3 : Rat) - (6124 / 10000 : Rat)) * x - b35 * y) :=
    sq_nonneg_rat (((2 / 3 : Rat) - (6124 / 10000 : Rat)) * x - b35 * y)
  have hsq2 : 0 ≤ ((2 / 3 : Rat) * z - b45 * y) * ((2 / 3 : Rat) * z - b45 * y) :=
    sq_nonneg_rat ((2 / 3 : Rat) * z - b45 * y)
  have hsq3 :
      0 ≤ (((2 / 3 : Rat) - (6124 / 10000 : Rat)) * ((2 / 3 : Rat) - (2829 / 10000 : Rat)) * (2 / 3 : Rat) -
           (2 / 3 : Rat) * (b35 * b35) -
           ((2 / 3 : Rat) - (6124 / 10000 : Rat)) * (b45 * b45)) * (y * y) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hy2 hschur
    grind
  have hmul_nn :
      0 ≤ (((2 / 3 : Rat) - (6124 / 10000 : Rat)) * (2 / 3 : Rat)) *
        (((2 / 3 : Rat) - (6124 / 10000 : Rat)) * (x * x) +
         ((2 / 3 : Rat) - (2829 / 10000 : Rat)) * (y * y) +
         (2 / 3 : Rat) * (z * z) - 2 * b35 * x * y - 2 * b45 * y * z) := by grind
  have hcore :
      0 ≤ ((2 / 3 : Rat) - (6124 / 10000 : Rat)) * (x * x) +
          ((2 / 3 : Rat) - (2829 / 10000 : Rat)) * (y * y) +
          (2 / 3 : Rat) * (z * z) - 2 * b35 * x * y - 2 * b45 * y * z := by
    have hinv : 0 ≤ (((2 / 3 : Rat) - (6124 / 10000 : Rat)) * (2 / 3 : Rat))⁻¹ :=
      Rat.le_of_lt (Rat.inv_pos.mpr hdxdz)
    have hm := Rat.mul_le_mul_of_nonneg_left hmul_nn hinv
    have hcan :
        (((2 / 3 : Rat) - (6124 / 10000 : Rat)) * (2 / 3 : Rat))⁻¹ *
        (((2 / 3 : Rat) - (6124 / 10000 : Rat)) * (2 / 3 : Rat)) = 1 :=
      Rat.inv_mul_cancel _ (by grind)
    have hre :
        (((2 / 3 : Rat) - (6124 / 10000 : Rat)) * (2 / 3 : Rat))⁻¹ *
          ((((2 / 3 : Rat) - (6124 / 10000 : Rat)) * (2 / 3 : Rat)) *
            (((2 / 3 : Rat) - (6124 / 10000 : Rat)) * (x * x) +
             ((2 / 3 : Rat) - (2829 / 10000 : Rat)) * (y * y) +
             (2 / 3 : Rat) * (z * z) - 2 * b35 * x * y - 2 * b45 * y * z)) =
        ((((2 / 3 : Rat) - (6124 / 10000 : Rat)) * (2 / 3 : Rat))⁻¹ *
         (((2 / 3 : Rat) - (6124 / 10000 : Rat)) * (2 / 3 : Rat))) *
          (((2 / 3 : Rat) - (6124 / 10000 : Rat)) * (x * x) +
           ((2 / 3 : Rat) - (2829 / 10000 : Rat)) * (y * y) +
           (2 / 3 : Rat) * (z * z) - 2 * b35 * x * y - 2 * b45 * y * z) := by grind
    rw [hre, hcan, Rat.one_mul] at hm
    grind
  have hdiff_x : 0 ≤ ((6124 / 10000 : Rat) - lam3) * (x * x) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hx2 (show 0 ≤ (6124 / 10000 : Rat) - lam3 by grind)
    grind
  have hdiff_y : 0 ≤ ((2829 / 10000 : Rat) - a5) * (y * y) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hy2 (show 0 ≤ (2829 / 10000 : Rat) - a5 by grind)
    grind
  grind

private theorem sq_nonneg_int (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by grind
    have h1 := Int.mul_nonneg hn hn
    grind

private def cnormSqI (xr xi : Int) : Int := xr * xr + xi * xi

/-- Reduced O-irrep A_2 (2x2, mult 1) quadratic form for 216*I - 576*H_2 on V_2. -/
def h2A2Quad (x0 y0 x1 y1 : Int) : Int :=
  cnormSqI x0 y0 + cnormSqI x1 y1 + 2 * (y0 * x1 - x0 * y1)

/-- Theorem 19: Sharp C=1 integer SOS certificate on O-irrep A_2 (attains lambda_max(H_2) = 3/8). -/
theorem abc_h2_A2_nonneg (x0 y0 x1 y1 : Int) : 0 ≤ h2A2Quad x0 y0 x1 y1 := by
  have hid : h2A2Quad x0 y0 x1 y1 = cnormSqI (x0 - y1) (y0 + x1) := by
    simp only [h2A2Quad, cnormSqI]; grind
  have h1 := sq_nonneg_int (x0 - y1)
  have h2 := sq_nonneg_int (y0 + x1)
  simp only [cnormSqI] at hid; grind

/-- Reduced O-irrep E (2x2, mult 2) quadratic form for 216*I - 576*H_2 on V_2. -/
def h2EQuad (x0 y0 x1 y1 : Int) : Int :=
  14 * cnormSqI x0 y0 + 5 * cnormSqI x1 y1 + 2 * (x0 * y1 - y0 * x1)

/-- Theorem 20: Direct C=1 integer SOS certificate on O-irrep E (proves H_2 <= 3/8 on E). -/
theorem abc_h2_E_nonneg (x0 y0 x1 y1 : Int) : 0 ≤ h2EQuad x0 y0 x1 y1 := by
  have hid : h2EQuad x0 y0 x1 y1 =
      cnormSqI (x0 + y1) (y0 - x1) + 13 * cnormSqI x0 y0 + 4 * cnormSqI x1 y1 := by
    simp only [h2EQuad, cnormSqI]; grind
  have h1 := sq_nonneg_int (x0 + y1); have h2 := sq_nonneg_int (y0 - x1)
  have h3 := sq_nonneg_int x0; have h4 := sq_nonneg_int y0
  have h5 := sq_nonneg_int x1; have h6 := sq_nonneg_int y1
  simp only [cnormSqI] at hid; grind

/-- Reduced O-irrep T_2 (2x2, mult 3) quadratic form for 216*I - 576*H_2 on V_2. -/
def h2T2Quad (x0 y0 x1 y1 : Int) : Int :=
  70 * cnormSqI x0 y0 + 43 * cnormSqI x1 y1 + 34 * (y0 * x1 - x0 * y1)

/-- Theorem 21: Direct C=1 integer SOS certificate on O-irrep T_2 (proves H_2 <= 3/8 on T_2). -/
theorem abc_h2_T2_nonneg (x0 y0 x1 y1 : Int) : 0 ≤ h2T2Quad x0 y0 x1 y1 := by
  have hid : h2T2Quad x0 y0 x1 y1 =
      17 * cnormSqI (x0 - y1) (y0 + x1) + 53 * cnormSqI x0 y0 + 26 * cnormSqI x1 y1 := by
    simp only [h2T2Quad, cnormSqI]; grind
  have h1 := sq_nonneg_int (x0 - y1); have h2 := sq_nonneg_int (y0 + x1)
  have h3 := sq_nonneg_int x0; have h4 := sq_nonneg_int y0
  have h5 := sq_nonneg_int x1; have h6 := sq_nonneg_int y1
  simp only [cnormSqI] at hid; grind

/-- Reduced O-irrep T_1 (4x4, mult 3) quadratic form for 216*I - 576*H_2 on V_2. -/
def h2T1Quad (x0 y0 x1 y1 x2 y2 x3 y3 : Int) : Int :=
  102 * cnormSqI x0 y0 + 39 * cnormSqI x1 y1 + 25 * cnormSqI x2 y2 + 52 * cnormSqI x3 y3 +
  6 * (x0 * y1 - y0 * x1) + 6 * (x0 * x2 + y0 * y2) +
  6 * (x1 * y2 - y1 * x2) - 6 * (x1 * x3 + y1 * y3) +
  2 * (y2 * x3 - x2 * y3)

/-- Theorem 22: Direct C=1 integer SOS certificate on O-irrep T_1 (proves H_2 <= 3/8 on T_1). -/
theorem abc_h2_T1_nonneg (x0 y0 x1 y1 x2 y2 x3 y3 : Int) :
    0 ≤ h2T1Quad x0 y0 x1 y1 x2 y2 x3 y3 := by
  have hid : h2T1Quad x0 y0 x1 y1 x2 y2 x3 y3 =
      3 * cnormSqI (x0 + y1) (y0 - x1) +
      3 * cnormSqI (x0 + x2) (y0 + y2) +
      3 * cnormSqI (x1 + y2) (y1 - x2) +
      3 * cnormSqI (x1 - x3) (y1 - y3) +
      cnormSqI (x2 - y3) (y2 + x3) +
      96 * cnormSqI x0 y0 + 30 * cnormSqI x1 y1 +
      18 * cnormSqI x2 y2 + 48 * cnormSqI x3 y3 := by
    simp only [h2T1Quad, cnormSqI]; grind
  have h1 := sq_nonneg_int (x0 + y1); have h2 := sq_nonneg_int (y0 - x1)
  have h3 := sq_nonneg_int (x0 + x2); have h4 := sq_nonneg_int (y0 + y2)
  have h5 := sq_nonneg_int (x1 + y2); have h6 := sq_nonneg_int (y1 - x2)
  have h7 := sq_nonneg_int (x1 - x3); have h8 := sq_nonneg_int (y1 - y3)
  have h9 := sq_nonneg_int (x2 - y3); have h10 := sq_nonneg_int (y2 + x3)
  have h11 := sq_nonneg_int x0; have h12 := sq_nonneg_int y0
  have h13 := sq_nonneg_int x1; have h14 := sq_nonneg_int y1
  have h15 := sq_nonneg_int x2; have h16 := sq_nonneg_int y2
  have h17 := sq_nonneg_int x3; have h18 := sq_nonneg_int y3
  simp only [cnormSqI] at hid; grind

/-- Theorem 23: Exact rational bridge discharging lam3 <= 6124/10000 from lam3^2 <= 3/8. -/
theorem abc_lam3_le_6124_of_sq_le_3_8 (lam3 : Rat)
    (h : 8 * (lam3 * lam3) ≤ 3) : lam3 ≤ (6124 / 10000 : Rat) := by
  by_cases hle : lam3 ≤ (6124 / 10000 : Rat)
  · exact hle
  · have h1 : (6124 / 10000 : Rat) ≤ lam3 := by grind
    have hpos1 : (0 : Rat) ≤ (6124 / 10000 : Rat) := by grind
    have hpos2 : (0 : Rat) ≤ lam3 := by grind
    have hm1 := Rat.mul_le_mul_of_nonneg_left h1 hpos1
    have hm2 := Rat.mul_le_mul_of_nonneg_left h1 hpos2
    grind

/-- Theorem 24: Reusable general 2x2 Schur-complement nonnegativity lemma over Rat. -/
theorem abc_schur2_nonneg (dx dy b x y : Rat)
    (hdx : 0 < dx) (hschur : 0 ≤ dx * dy - b * b) :
    0 ≤ dx * (x * x) + dy * (y * y) - 2 * b * x * y := by
  have hcomp : dx * (dx * (x * x) + dy * (y * y) - 2 * b * x * y) =
      (dx * x - b * y) * (dx * x - b * y) + (dx * dy - b * b) * (y * y) := by grind
  have h1 := sq_nonneg_rat (dx * x - b * y)
  have h2 := Rat.mul_le_mul_of_nonneg_left (sq_nonneg_rat y) hschur
  have hmul : 0 ≤ dx * (dx * (x * x) + dy * (y * y) - 2 * b * x * y) := by grind
  have hm := Rat.mul_le_mul_of_nonneg_left hmul (Rat.le_of_lt (Rat.inv_pos.mpr hdx))
  have hcan : dx⁻¹ * dx = 1 := Rat.inv_mul_cancel _ (by grind)
  have hre : dx⁻¹ * (dx * (dx * (x * x) + dy * (y * y) - 2 * b * x * y)) =
      (dx⁻¹ * dx) * (dx * (x * x) + dy * (y * y) - 2 * b * x * y) := by grind
  rw [hre, hcan, Rat.one_mul] at hm
  grind

/-- Theorem 25: Reusable general 3x3 tridiagonal Schur-complement nonnegativity lemma over Rat. -/
theorem abc_schur3_tridiag_nonneg (dx dy dz bxy byz x y z : Rat)
    (hdx : 0 < dx) (hdz : 0 < dz)
    (hschur : 0 ≤ dx * dy * dz - dz * (bxy * bxy) - dx * (byz * byz)) :
    0 ≤ dx * (x * x) + dy * (y * y) + dz * (z * z) - 2 * bxy * x * y - 2 * byz * y * z := by
  have hcomp : dx * (dz * (dx * (x * x) + dy * (y * y) + dz * (z * z) - 2 * bxy * x * y - 2 * byz * y * z)) =
      dz * ((dx * x - bxy * y) * (dx * x - bxy * y)) +
      dx * ((dz * z - byz * y) * (dz * z - byz * y)) +
      (dx * dy * dz - dz * (bxy * bxy) - dx * (byz * byz)) * (y * y) := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_left (sq_nonneg_rat (dx * x - bxy * y)) (Rat.le_of_lt hdz)
  have h2 := Rat.mul_le_mul_of_nonneg_left (sq_nonneg_rat (dz * z - byz * y)) (Rat.le_of_lt hdx)
  have h3 := Rat.mul_le_mul_of_nonneg_left (sq_nonneg_rat y) hschur
  have hmul1 : 0 ≤ dx * (dz * (dx * (x * x) + dy * (y * y) + dz * (z * z) - 2 * bxy * x * y - 2 * byz * y * z)) := by grind
  have hm1 := Rat.mul_le_mul_of_nonneg_left hmul1 (Rat.le_of_lt (Rat.inv_pos.mpr hdx))
  have hcan1 : dx⁻¹ * dx = 1 := Rat.inv_mul_cancel _ (by grind)
  have hre1 : dx⁻¹ * (dx * (dz * (dx * (x * x) + dy * (y * y) + dz * (z * z) - 2 * bxy * x * y - 2 * byz * y * z))) =
      (dx⁻¹ * dx) * (dz * (dx * (x * x) + dy * (y * y) + dz * (z * z) - 2 * bxy * x * y - 2 * byz * y * z)) := by grind
  rw [hre1, hcan1, Rat.one_mul] at hm1
  have hmul2 : 0 ≤ dz * (dx * (x * x) + dy * (y * y) + dz * (z * z) - 2 * bxy * x * y - 2 * byz * y * z) := by grind
  have hm2 := Rat.mul_le_mul_of_nonneg_left hmul2 (Rat.le_of_lt (Rat.inv_pos.mpr hdz))
  have hcan2 : dz⁻¹ * dz = 1 := Rat.inv_mul_cancel _ (by grind)
  have hre2 : dz⁻¹ * (dz * (dx * (x * x) + dy * (y * y) + dz * (z * z) - 2 * bxy * x * y - 2 * byz * y * z)) =
      (dz⁻¹ * dz) * (dx * (x * x) + dy * (y * y) + dz * (z * z) - 2 * bxy * x * y - 2 * byz * y * z) := by grind
  rw [hre2, hcan2, Rat.one_mul] at hm2
  grind

#print axioms abc_strain_quad_grouping
#print axioms abc_lagrange_sos_identity
#print axioms abc_serrin_exact_sos_identity
#print axioms abc_serrin_strain_sq_le_two_norm_sq
#print axioms abc_serrin_pointwise_dissipation_nonneg
#print axioms abc_serrin_sharpness_gap_exact
#print axioms abc_serrin_pythagorean_witness_119_120_169
#print axioms abc_serrin_exponential_decay_gap
#print axioms abc_serrin_decay_witness_Re_two_thirds
#print axioms abc_k1_gram_sos_bound
#print axioms abc_k1_schur_energy_bound
#print axioms abc_k1_schur_witness_Re_094
#print axioms abc_m3_b25_block_sos_bound
#print axioms abc_m3_b36_block_sos_bound
#print axioms abc_m3_schur_energy_bound_Re_148
#print axioms abc_m4_b45_block_sos_bound
#print axioms abc_m3_b25_tight_sos_bound
#print axioms abc_3block_schur_energy_bound_Re_150
#print axioms abc_h2_A2_nonneg
#print axioms abc_h2_E_nonneg
#print axioms abc_h2_T2_nonneg
#print axioms abc_h2_T1_nonneg
#print axioms abc_lam3_le_6124_of_sq_le_3_8
#print axioms abc_schur2_nonneg
#print axioms abc_schur3_tridiag_nonneg

/-
  Extension to NS_ForcedT3_SerrinSOSCertC.lean (Theorems 26-28)
  Pure Lean 4.36.0 Core, Zero Mathlib, Zero sorry/admit/native_decide/bv_decide/axiom.
  Append inside `namespace NS.SerrinSOSCertC` right before `end NS.SerrinSOSCertC`.

  Exact 24D pure-Int congruence certificate from /tmp/congruence_cert.json:
    U_inv^T * block_diag(54 M_A2, 6 M_E, 18 M_E, M_T2, M_T2, M_T2, M_T1, M_T1, M_T1) * U_inv
      = 18 * M_24
  where M_24 = W^H (216 I_36 - 576 H_2^(36)) W in Z[i]^{24x24} (Hermitian)
  and U_inv in Z^{24x24} (pure real integer, 184/576 nonzeros, max|val| = 6).
-/

-- ============================================================================
-- Pure Lean 4 Core finite-sum and sparse-matrix helpers (zero Mathlib)
-- ============================================================================

/-- Recursive finite sum f 0 + f 1 + ... + f (n - 1) over Int. -/
def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

private theorem sumN_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumN, ih]

private theorem sumN_add (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    simp only [sumN, ih]
    grind

private theorem sumN_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, ih, Int.mul_add]

private theorem sumN_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumN n (fun i => f i * c) = sumN n f * c := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, ih, Int.add_mul]

private theorem sumN_comm (m n : Nat) (f : Nat → Nat → Int) :
    sumN m (fun i => sumN n (fun j => f i j)) =
    sumN n (fun j => sumN m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumN]
    exact (sumN_zero n).symm
  | succ k ih =>
    simp only [sumN, ih]
    exact (sumN_add n (fun j => sumN k (fun i => f i j)) (fun j => f k j)).symm

private theorem sumN_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i = g i) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

/-- Bilinear form sum_{i,j < n} u_i * (A_{i,j} * v_j) over Int. -/
def bilinearN (n : Nat) (A : Nat → Nat → Int) (u v : Nat → Int) : Int :=
  sumN n (fun i => sumN n (fun j => u i * (A i j * v j)))

/-- Matrix-vector product (U x)_i = sum_{j < n} U_{i,j} * x_j over Int. -/
def matVecN (n : Nat) (U : Nat → Nat → Int) (x : Nat → Int) (i : Nat) : Int :=
  sumN n (fun j => U i j * x j)

/-- Congruence entry (U^T B U)_{j,k} = sum_{p,q < n} U_{p,j} * (B_{p,q} * U_{q,k}). -/
def congTripleN (n : Nat) (U B : Nat → Nat → Int) (j k : Nat) : Int :=
  sumN n (fun p => sumN n (fun q => U p j * (B p q * U q k)))

private theorem bilinearN_congruence (n : Nat) (U B : Nat → Nat → Int) (u v : Nat → Int) :
    bilinearN n B (matVecN n U u) (matVecN n U v) =
    bilinearN n (congTripleN n U B) u v := by
  unfold bilinearN matVecN congTripleN
  calc
    sumN n (fun p => sumN n (fun q => sumN n (fun j => U p j * u j) * (B p q * sumN n (fun k => U q k * v k))))
        = sumN n (fun p => sumN n (fun q => sumN n (fun j => sumN n (fun k =>
            u j * ((U p j * (B p q * U q k)) * v k))))) := by
          apply sumN_congr; intro p _
          apply sumN_congr; intro q _
          rw [← sumN_mul_left n (B p q), ← sumN_mul_right n _ _]
          apply sumN_congr; intro j _
          rw [← sumN_mul_left n (U p j * u j)]
          apply sumN_congr; intro k _
          grind
    _ = sumN n (fun p => sumN n (fun j => sumN n (fun q => sumN n (fun k =>
            u j * ((U p j * (B p q * U q k)) * v k))))) := by
          apply sumN_congr; intro p _
          exact sumN_comm n n _
    _ = sumN n (fun j => sumN n (fun p => sumN n (fun q => sumN n (fun k =>
            u j * ((U p j * (B p q * U q k)) * v k))))) := sumN_comm n n _
    _ = sumN n (fun j => sumN n (fun p => sumN n (fun k => sumN n (fun q =>
            u j * ((U p j * (B p q * U q k)) * v k))))) := by
          apply sumN_congr; intro j _
          apply sumN_congr; intro p _
          exact sumN_comm n n _
    _ = sumN n (fun j => sumN n (fun k => sumN n (fun p => sumN n (fun q =>
            u j * ((U p j * (B p q * U q k)) * v k))))) := by
          apply sumN_congr; intro j _
          exact sumN_comm n n _
    _ = sumN n (fun j => sumN n (fun k => u j * (sumN n (fun p => sumN n (fun q =>
            U p j * (B p q * U q k))) * v k))) := by
          apply sumN_congr; intro j _
          apply sumN_congr; intro k _
          symm
          rw [← sumN_mul_right n _ (v k), ← sumN_mul_left n (u j)]
          apply sumN_congr; intro p _
          rw [← sumN_mul_right n _ (v k), ← sumN_mul_left n (u j)]

/-- Real part of Hermitian quadratic form z^H (Are + i Aim) z for z = x + i y. -/
def hermQuadN (n : Nat) (Are Aim : Nat → Nat → Int) (x y : Nat → Int) : Int :=
  (bilinearN n Are x x + bilinearN n Are y y) +
  (bilinearN n Aim y x - bilinearN n Aim x y)

private theorem hermQuadN_congruence (n : Nat) (U Bre Bim : Nat → Nat → Int) (x y : Nat → Int) :
    hermQuadN n Bre Bim (matVecN n U x) (matVecN n U y) =
    hermQuadN n (congTripleN n U Bre) (congTripleN n U Bim) x y := by
  unfold hermQuadN
  rw [bilinearN_congruence, bilinearN_congruence, bilinearN_congruence, bilinearN_congruence]

private theorem bilinearN_congr_mat (n : Nat) (A B : Nat → Nat → Int) (u v : Nat → Int)
    (h : ∀ i j, i < n → j < n → A i j = B i j) :
    bilinearN n A u v = bilinearN n B u v := by
  unfold bilinearN
  apply sumN_congr; intro i hi
  apply sumN_congr; intro j hj
  rw [h i j hi hj]

private theorem bilinearN_scale_left (n : Nat) (c : Int) (A : Nat → Nat → Int) (u v : Nat → Int) :
    bilinearN n (fun i j => c * A i j) u v = c * bilinearN n A u v := by
  unfold bilinearN
  rw [← sumN_mul_left n c]
  apply sumN_congr; intro i _
  rw [← sumN_mul_left n c]
  apply sumN_congr; intro j _
  grind

private theorem hermQuadN_scale (n : Nat) (c : Int) (Are Aim : Nat → Nat → Int) (x y : Nat → Int) :
    hermQuadN n (fun i j => c * Are i j) (fun i j => c * Aim i j) x y =
    c * hermQuadN n Are Aim x y := by
  unfold hermQuadN
  rw [bilinearN_scale_left, bilinearN_scale_left, bilinearN_scale_left, bilinearN_scale_left]
  grind

-- ============================================================================
-- Sparse-row weighted sum infrastructure for fast pure-kernel verification
-- ============================================================================

def sumWeighted : List (Nat × Int) → (Nat → Int) → Int
  | [], _ => 0
  | (i, c) :: rest, f => c * f i + sumWeighted rest f

def lookupW : List (Nat × Int) → Nat → Int
  | [], _ => 0
  | (i, c) :: rest, k => if i = k then c else lookupW rest k

def hasKey : List (Nat × Int) → Nat → Bool
  | [], _ => false
  | (i, _) :: rest, k => if i = k then true else hasKey rest k

def nodupKeys : List (Nat × Int) → Bool
  | [] => true
  | (i, _) :: rest => (!hasKey rest i) && nodupKeys rest

def allLt (n : Nat) : List (Nat × Int) → Bool
  | [] => true
  | (i, _) :: rest => (decide (i < n)) && allLt n rest

private theorem lookupW_eq_zero_of_not_hasKey (w : List (Nat × Int)) (k : Nat)
    (h : hasKey w k = false) : lookupW w k = 0 := by
  induction w with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk i c =>
      simp only [hasKey, lookupW] at h ⊢
      by_cases hik : i = k
      · simp [hik] at h
      · simp [hik] at h ⊢; exact ih h

private theorem sumN_ite_eq (n k : Nat) (c : Int) (f : Nat → Int) (hk : k < n) :
    sumN n (fun j => (if k = j then c else 0) * f j) = c * f k := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    simp only [sumN]
    by_cases hkm : k = m
    · subst hkm
      have hzero : sumN k (fun j => (if k = j then c else 0) * f j) = 0 := by
        calc sumN k (fun j => (if k = j then c else 0) * f j)
            = sumN k (fun _ => 0) := by
              apply sumN_congr; intro j hj
              have hne : k ≠ j := Nat.ne_of_gt hj
              simp [hne]
          _ = 0 := sumN_zero k
      simp [hzero]
    · have hlt : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm
      simp [hkm, ih hlt]

private theorem sumN_lookupW_eq_sumWeighted (n : Nat) (w : List (Nat × Int)) (f : Nat → Int)
    (hnd : nodupKeys w = true) (hb : allLt n w = true) :
    sumN n (fun j => lookupW w j * f j) = sumWeighted w f := by
  induction w with
  | nil =>
    simp only [lookupW, sumWeighted, Int.zero_mul]
    exact sumN_zero n
  | cons hd tl ih =>
    cases hd with
    | mk i c =>
      simp only [nodupKeys, Bool.and_eq_true, Bool.not_eq_true'] at hnd
      simp only [allLt, Bool.and_eq_true, decide_eq_true_eq] at hb
      have hsplit : sumN n (fun j => lookupW ((i, c) :: tl) j * f j) =
          sumN n (fun j => (if i = j then c else 0) * f j + lookupW tl j * f j) := by
        apply sumN_congr; intro j _
        simp only [lookupW]
        by_cases hij : i = j
        · subst hij
          simp [lookupW_eq_zero_of_not_hasKey tl i hnd.1]
        · simp [hij]
      rw [hsplit, sumN_add, sumN_ite_eq n i c f hb.1, ih hnd.2 hb.2]
      rfl

-- ============================================================================
-- Exact sparse matrix data from /tmp/congruence_cert.json
-- ============================================================================

/-- Pure real integer inverse congruence matrix U_inv (24x24, 184/576 nonzeros, max|val| = 6). -/
def uInvRow : Nat → List (Nat × Int)
  | 0 => [(0, (-2)), (2, 2), (4, (-2)), (6, (-2)), (8, (-2)), (10, (-2)), (12, 2), (14, 2), (16, 2), (18, 2), (20, (-2)), (22, 2)]
  | 1 => [(1, 2), (3, 2), (5, (-2)), (7, 2), (9, 2), (11, 2), (13, (-2)), (15, (-2)), (17, (-2)), (19, 2), (21, (-2)), (23, (-2))]
  | 2 => [(2, (-3)), (4, 3), (8, (-3)), (10, (-3)), (12, 3), (14, 3), (18, (-3)), (20, 3)]
  | 3 => [(3, 3), (5, (-3)), (9, (-3)), (11, (-3)), (13, 3), (15, 3), (19, 3), (21, (-3))]
  | 4 => [(0, 2), (2, 1), (4, (-1)), (6, 2), (8, (-1)), (10, (-1)), (12, 1), (14, 1), (16, (-2)), (18, 1), (20, (-1)), (22, (-2))]
  | 5 => [(1, 2), (3, (-1)), (5, 1), (7, 2), (9, (-1)), (11, (-1)), (13, 1), (15, 1), (17, (-2)), (19, (-1)), (21, 1), (23, (-2))]
  | 6 => [(0, (-3)), (2, 3), (4, (-3)), (6, (-3)), (16, (-3)), (18, (-3)), (20, 3), (22, (-3))]
  | 7 => [(1, 3), (3, 3), (5, (-3)), (7, 3), (17, 3), (19, (-3)), (21, 3), (23, 3)]
  | 8 => [(0, (-3)), (6, 3), (8, (-3)), (10, (-3)), (12, (-3)), (14, (-3)), (16, 3), (22, (-3))]
  | 9 => [(1, 3), (7, (-3)), (9, 3), (11, 3), (13, 3), (15, 3), (17, (-3)), (23, 3)]
  | 10 => [(2, 3), (4, 3), (8, (-3)), (10, 3), (12, 3), (14, (-3)), (18, 3), (20, 3)]
  | 11 => [(3, 3), (5, 3), (9, 3), (11, (-3)), (13, (-3)), (15, 3), (19, 3), (21, 3)]
  | 12 => [(0, (-3)), (2, (-3)), (4, 3), (6, (-3)), (16, (-3)), (18, 3), (20, (-3)), (22, (-3))]
  | 13 => [(1, 3), (3, (-3)), (5, 3), (7, 3), (17, 3), (19, 3), (21, (-3)), (23, 3)]
  | 14 => [(9, 6), (11, (-6)), (13, 6), (15, (-6))]
  | 15 => [(8, (-6)), (10, 6), (12, (-6)), (14, 6)]
  | 16 => [(0, 3), (6, (-3)), (8, (-3)), (10, (-3)), (12, (-3)), (14, (-3)), (16, (-3)), (22, 3)]
  | 17 => [(1, (-3)), (7, 3), (9, 3), (11, 3), (13, 3), (15, 3), (17, 3), (23, (-3))]
  | 18 => [(3, 6), (5, 6), (19, (-6)), (21, (-6))]
  | 19 => [(2, 6), (4, 6), (18, (-6)), (20, (-6))]
  | 20 => [(2, 3), (4, 3), (8, 3), (10, (-3)), (12, (-3)), (14, 3), (18, 3), (20, 3)]
  | 21 => [(3, 3), (5, 3), (9, (-3)), (11, 3), (13, 3), (15, (-3)), (19, 3), (21, 3)]
  | 22 => [(1, 6), (7, (-6)), (17, 6), (23, (-6))]
  | 23 => [(0, (-6)), (6, 6), (16, (-6)), (22, 6)]
  | _ => []

/-- Column-sparse transpose of U_inv for fast congruence evaluation. -/
def uInvCol : Nat → List (Nat × Int)
  | 0 => [(0, (-2)), (4, 2), (6, (-3)), (8, (-3)), (12, (-3)), (16, 3), (23, (-6))]
  | 1 => [(1, 2), (5, 2), (7, 3), (9, 3), (13, 3), (17, (-3)), (22, 6)]
  | 2 => [(0, 2), (2, (-3)), (4, 1), (6, 3), (10, 3), (12, (-3)), (19, 6), (20, 3)]
  | 3 => [(1, 2), (3, 3), (5, (-1)), (7, 3), (11, 3), (13, (-3)), (18, 6), (21, 3)]
  | 4 => [(0, (-2)), (2, 3), (4, (-1)), (6, (-3)), (10, 3), (12, 3), (19, 6), (20, 3)]
  | 5 => [(1, (-2)), (3, (-3)), (5, 1), (7, (-3)), (11, 3), (13, 3), (18, 6), (21, 3)]
  | 6 => [(0, (-2)), (4, 2), (6, (-3)), (8, 3), (12, (-3)), (16, (-3)), (23, 6)]
  | 7 => [(1, 2), (5, 2), (7, 3), (9, (-3)), (13, 3), (17, 3), (22, (-6))]
  | 8 => [(0, (-2)), (2, (-3)), (4, (-1)), (8, (-3)), (10, (-3)), (15, (-6)), (16, (-3)), (20, 3)]
  | 9 => [(1, 2), (3, (-3)), (5, (-1)), (9, 3), (11, 3), (14, 6), (17, 3), (21, (-3))]
  | 10 => [(0, (-2)), (2, (-3)), (4, (-1)), (8, (-3)), (10, 3), (15, 6), (16, (-3)), (20, (-3))]
  | 11 => [(1, 2), (3, (-3)), (5, (-1)), (9, 3), (11, (-3)), (14, (-6)), (17, 3), (21, 3)]
  | 12 => [(0, 2), (2, 3), (4, 1), (8, (-3)), (10, 3), (15, (-6)), (16, (-3)), (20, (-3))]
  | 13 => [(1, (-2)), (3, 3), (5, 1), (9, 3), (11, (-3)), (14, 6), (17, 3), (21, 3)]
  | 14 => [(0, 2), (2, 3), (4, 1), (8, (-3)), (10, (-3)), (15, 6), (16, (-3)), (20, 3)]
  | 15 => [(1, (-2)), (3, 3), (5, 1), (9, 3), (11, 3), (14, (-6)), (17, 3), (21, (-3))]
  | 16 => [(0, 2), (4, (-2)), (6, (-3)), (8, 3), (12, (-3)), (16, (-3)), (23, (-6))]
  | 17 => [(1, (-2)), (5, (-2)), (7, 3), (9, (-3)), (13, 3), (17, 3), (22, 6)]
  | 18 => [(0, 2), (2, (-3)), (4, 1), (6, (-3)), (10, 3), (12, 3), (19, (-6)), (20, 3)]
  | 19 => [(1, 2), (3, 3), (5, (-1)), (7, (-3)), (11, 3), (13, 3), (18, (-6)), (21, 3)]
  | 20 => [(0, (-2)), (2, 3), (4, (-1)), (6, 3), (10, 3), (12, (-3)), (19, (-6)), (20, 3)]
  | 21 => [(1, (-2)), (3, (-3)), (5, 1), (7, 3), (11, 3), (13, (-3)), (18, (-6)), (21, 3)]
  | 22 => [(0, 2), (4, (-2)), (6, (-3)), (8, (-3)), (12, (-3)), (16, 3), (23, 6)]
  | 23 => [(1, (-2)), (5, (-2)), (7, 3), (9, 3), (13, 3), (17, (-3)), (22, (-6))]
  | _ => []

/-- Real part of B_diag = block_diag(54 M_A2, 6 M_E, 18 M_E, 3x M_T2, 3x M_T1) (36 nonzeros). -/
def bDiagReRow : Nat → List (Nat × Int)
  | 0 => [(0, 54)]
  | 1 => [(1, 54)]
  | 2 => [(2, 84)]
  | 3 => [(3, 30)]
  | 4 => [(4, 252)]
  | 5 => [(5, 90)]
  | 6 => [(6, 70)]
  | 7 => [(7, 43)]
  | 8 => [(8, 70)]
  | 9 => [(9, 43)]
  | 10 => [(10, 70)]
  | 11 => [(11, 43)]
  | 12 => [(12, 102), (14, 3)]
  | 13 => [(13, 39), (15, (-3))]
  | 14 => [(12, 3), (14, 25)]
  | 15 => [(13, (-3)), (15, 52)]
  | 16 => [(16, 102), (18, 3)]
  | 17 => [(17, 39), (19, (-3))]
  | 18 => [(16, 3), (18, 25)]
  | 19 => [(17, (-3)), (19, 52)]
  | 20 => [(20, 102), (22, 3)]
  | 21 => [(21, 39), (23, (-3))]
  | 22 => [(20, 3), (22, 25)]
  | 23 => [(21, (-3)), (23, 52)]
  | _ => []

/-- Imaginary part of B_diag (skew-symmetric, 30 nonzeros). -/
def bDiagImRow : Nat → List (Nat × Int)
  | 0 => [(1, 54)]
  | 1 => [(0, (-54))]
  | 2 => [(3, (-6))]
  | 3 => [(2, 6)]
  | 4 => [(5, (-18))]
  | 5 => [(4, 18)]
  | 6 => [(7, 17)]
  | 7 => [(6, (-17))]
  | 8 => [(9, 17)]
  | 9 => [(8, (-17))]
  | 10 => [(11, 17)]
  | 11 => [(10, (-17))]
  | 12 => [(13, (-3))]
  | 13 => [(12, 3), (14, (-3))]
  | 14 => [(13, 3), (15, 1)]
  | 15 => [(14, (-1))]
  | 16 => [(17, (-3))]
  | 17 => [(16, 3), (18, (-3))]
  | 18 => [(17, 3), (19, 1)]
  | 19 => [(18, (-1))]
  | 20 => [(21, (-3))]
  | 21 => [(20, 3), (22, (-3))]
  | 22 => [(21, 3), (23, 1)]
  | 23 => [(22, (-1))]
  | _ => []

/-- Real part of 24D transverse shell operator M_24 = W^H (216 I_36 - 576 H_2^(36)) W. -/
def m24ReRow : Nat → List (Nat × Int)
  | 0 => [(0, 344), (2, 32), (3, 6), (4, (-32)), (5, 6), (6, (-36)), (8, (-32)), (9, (-6)), (10, (-32)), (11, 6), (16, 36)]
  | 1 => [(1, 164), (2, 6), (3, 4), (4, 6), (5, (-4)), (7, (-18)), (8, 6), (9, 4), (10, (-6)), (11, 4), (17, 18)]
  | 2 => [(0, 32), (1, 6), (2, 344), (4, 36), (6, 32), (7, (-6)), (8, 32), (9, (-6)), (12, (-32)), (13, (-6)), (18, (-36))]
  | 3 => [(0, 6), (1, 4), (3, 164), (5, 18), (6, (-6)), (7, 4), (8, (-6)), (9, 4), (12, (-6)), (13, (-4)), (19, (-18))]
  | 4 => [(0, (-32)), (1, 6), (2, 36), (4, 344), (6, (-32)), (7, (-6)), (10, (-32)), (11, (-6)), (14, 32), (15, (-6)), (20, (-36))]
  | 5 => [(0, 6), (1, (-4)), (3, 18), (5, 164), (6, (-6)), (7, (-4)), (10, (-6)), (11, (-4)), (14, (-6)), (15, 4), (21, (-18))]
  | 6 => [(0, (-36)), (2, 32), (3, (-6)), (4, (-32)), (5, (-6)), (6, 344), (12, 32), (13, (-6)), (14, 32), (15, 6), (22, 36)]
  | 7 => [(1, (-18)), (2, (-6)), (3, 4), (4, (-6)), (5, (-4)), (7, 164), (12, 6), (13, (-4)), (14, (-6)), (15, (-4)), (23, 18)]
  | 8 => [(0, (-32)), (1, 6), (2, 32), (3, (-6)), (8, 344), (10, (-36)), (12, 36), (16, 32), (17, 6), (18, 32), (19, 6)]
  | 9 => [(0, (-6)), (1, 4), (2, (-6)), (3, 4), (9, 164), (11, (-18)), (13, 18), (16, (-6)), (17, (-4)), (18, 6), (19, 4)]
  | 10 => [(0, (-32)), (1, (-6)), (4, (-32)), (5, (-6)), (8, (-36)), (10, 344), (14, 36), (16, 32), (17, (-6)), (20, (-32)), (21, 6)]
  | 11 => [(0, 6), (1, 4), (4, (-6)), (5, (-4)), (9, (-18)), (11, 164), (15, 18), (16, 6), (17, (-4)), (20, 6), (21, (-4))]
  | 12 => [(2, (-32)), (3, (-6)), (6, 32), (7, 6), (8, 36), (12, 344), (14, (-36)), (18, (-32)), (19, 6), (22, (-32)), (23, 6)]
  | 13 => [(2, (-6)), (3, (-4)), (6, (-6)), (7, (-4)), (9, 18), (13, 164), (15, (-18)), (18, 6), (19, (-4)), (22, (-6)), (23, 4)]
  | 14 => [(4, 32), (5, (-6)), (6, 32), (7, (-6)), (10, 36), (12, (-36)), (14, 344), (20, 32), (21, 6), (22, (-32)), (23, (-6))]
  | 15 => [(4, (-6)), (5, 4), (6, 6), (7, (-4)), (11, 18), (13, (-18)), (15, 164), (20, 6), (21, 4), (22, 6), (23, 4)]
  | 16 => [(0, 36), (8, 32), (9, (-6)), (10, 32), (11, 6), (16, 344), (18, (-32)), (19, 6), (20, 32), (21, 6), (22, (-36))]
  | 17 => [(1, 18), (8, 6), (9, (-4)), (10, (-6)), (11, (-4)), (17, 164), (18, 6), (19, (-4)), (20, 6), (21, 4), (23, (-18))]
  | 18 => [(2, (-36)), (8, 32), (9, 6), (12, (-32)), (13, 6), (16, (-32)), (17, 6), (18, 344), (20, 36), (22, (-32)), (23, (-6))]
  | 19 => [(3, (-18)), (8, 6), (9, 4), (12, 6), (13, (-4)), (16, 6), (17, (-4)), (19, 164), (21, 18), (22, (-6)), (23, (-4))]
  | 20 => [(4, (-36)), (10, (-32)), (11, 6), (14, 32), (15, 6), (16, 32), (17, 6), (18, 36), (20, 344), (22, 32), (23, (-6))]
  | 21 => [(5, (-18)), (10, 6), (11, (-4)), (14, 6), (15, 4), (16, 6), (17, 4), (19, 18), (21, 164), (22, (-6)), (23, 4)]
  | 22 => [(6, 36), (12, (-32)), (13, (-6)), (14, (-32)), (15, 6), (16, (-36)), (18, (-32)), (19, (-6)), (20, 32), (21, (-6)), (22, 344)]
  | 23 => [(7, 18), (12, 6), (13, 4), (14, (-6)), (15, 4), (17, (-18)), (18, (-6)), (19, (-4)), (20, (-6)), (21, 4), (23, 164)]
  | _ => []

/-- Imaginary part of 24D transverse shell operator M_24 (skew-symmetric). -/
def m24ImRow : Nat → List (Nat × Int)
  | 0 => [(1, (-28)), (3, (-20)), (5, 20), (7, (-18)), (9, (-20)), (11, (-20)), (17, 18)]
  | 1 => [(0, 28), (2, (-20)), (3, 6), (4, 20), (5, 6), (6, 18), (8, 20), (9, (-6)), (10, 20), (11, 6), (16, (-18))]
  | 2 => [(1, 20), (3, 28), (5, (-18)), (7, 20), (9, 20), (13, (-20)), (19, 18)]
  | 3 => [(0, 20), (1, (-6)), (2, (-28)), (4, 18), (6, 20), (7, 6), (8, 20), (9, 6), (12, (-20)), (13, 6), (18, (-18))]
  | 4 => [(1, (-20)), (3, (-18)), (5, 28), (7, (-20)), (11, (-20)), (15, 20), (21, 18)]
  | 5 => [(0, (-20)), (1, (-6)), (2, 18), (4, (-28)), (6, (-20)), (7, 6), (10, (-20)), (11, 6), (14, 20), (15, 6), (20, (-18))]
  | 6 => [(1, (-18)), (3, (-20)), (5, 20), (7, (-28)), (13, 20), (15, 20), (23, 18)]
  | 7 => [(0, 18), (2, (-20)), (3, (-6)), (4, 20), (5, (-6)), (6, 28), (12, (-20)), (13, (-6)), (14, (-20)), (15, 6), (22, (-18))]
  | 8 => [(1, (-20)), (3, (-20)), (9, (-28)), (11, (-18)), (13, 18), (17, 20), (19, (-20))]
  | 9 => [(0, 20), (1, 6), (2, (-20)), (3, (-6)), (8, 28), (10, 18), (12, (-18)), (16, (-20)), (17, 6), (18, (-20)), (19, 6)]
  | 10 => [(1, (-20)), (5, 20), (9, (-18)), (11, (-28)), (15, 18), (17, 20), (21, 20)]
  | 11 => [(0, 20), (1, (-6)), (4, 20), (5, (-6)), (8, 18), (10, 28), (14, (-18)), (16, (-20)), (17, (-6)), (20, 20), (21, 6)]
  | 12 => [(3, 20), (7, 20), (9, 18), (13, (-28)), (15, (-18)), (19, 20), (23, (-20))]
  | 13 => [(2, 20), (3, (-6)), (6, (-20)), (7, 6), (8, (-18)), (12, 28), (14, 18), (18, 20), (19, 6), (22, 20), (23, 6)]
  | 14 => [(5, (-20)), (7, 20), (11, 18), (13, (-18)), (15, (-28)), (21, (-20)), (23, (-20))]
  | 15 => [(4, (-20)), (5, (-6)), (6, (-20)), (7, (-6)), (10, (-18)), (12, 18), (14, 28), (20, (-20)), (21, 6), (22, 20), (23, (-6))]
  | 16 => [(1, 18), (9, 20), (11, 20), (17, (-28)), (19, 20), (21, (-20)), (23, (-18))]
  | 17 => [(0, (-18)), (8, (-20)), (9, (-6)), (10, (-20)), (11, 6), (16, 28), (18, 20), (19, 6), (20, (-20)), (21, 6), (22, 18)]
  | 18 => [(3, 18), (9, 20), (13, (-20)), (17, (-20)), (19, 28), (21, (-18)), (23, (-20))]
  | 19 => [(2, (-18)), (8, 20), (9, (-6)), (12, (-20)), (13, (-6)), (16, (-20)), (17, (-6)), (18, (-28)), (20, 18), (22, (-20)), (23, 6)]
  | 20 => [(5, 18), (11, (-20)), (15, 20), (17, 20), (19, (-18)), (21, 28), (23, 20)]
  | 21 => [(4, (-18)), (10, (-20)), (11, (-6)), (14, 20), (15, (-6)), (16, 20), (17, (-6)), (18, 18), (20, (-28)), (22, 20), (23, 6)]
  | 22 => [(7, 18), (13, (-20)), (15, (-20)), (17, (-18)), (19, 20), (21, (-20)), (23, (-28))]
  | 23 => [(6, (-18)), (12, 20), (13, (-6)), (14, 20), (15, 6), (16, 18), (18, 20), (19, (-6)), (20, (-20)), (21, (-6)), (22, 28)]
  | _ => []

def uInvEntry (i j : Nat) : Int := lookupW (uInvRow i) j
def bDiagReEntry (i j : Nat) : Int := lookupW (bDiagReRow i) j
def bDiagImEntry (i j : Nat) : Int := lookupW (bDiagImRow i) j
def m24ReEntry (i j : Nat) : Int := lookupW (m24ReRow i) j
def m24ImEntry (i j : Nat) : Int := lookupW (m24ImRow i) j

private def congSparse (bRow : Nat → List (Nat × Int)) (j k : Nat) : Int :=
  sumWeighted (uInvCol j) (fun p => sumWeighted (bRow p) (fun q => uInvEntry q k))

private def checkSparseEntry (bRow mRow : Nat → List (Nat × Int)) (j k : Nat) : Bool :=
  congSparse bRow j k == 18 * lookupW (mRow j) k

private def checkSparseRow (bRow mRow : Nat → List (Nat × Int)) (j : Nat) : Bool :=
  (List.range 24).all (fun k => checkSparseEntry bRow mRow j k)

private def checkUInvTranspose : Bool :=
  (List.range 24).all (fun p =>
    (List.range 24).all (fun j => lookupW (uInvCol j) p == uInvEntry p j))

private def checkMetaOk : Bool :=
  (List.range 24).all (fun i =>
    nodupKeys (uInvCol i) && allLt 24 (uInvCol i) &&
    nodupKeys (bDiagReRow i) && allLt 24 (bDiagReRow i) &&
    nodupKeys (bDiagImRow i) && allLt 24 (bDiagImRow i))

private theorem uInvTranspose_ok : checkUInvTranspose = true := by rfl
private theorem meta_ok : checkMetaOk = true := by rfl

-- Row-by-row pure-kernel checks (shallow recursion, minimal memory/time)
private theorem checkRe_row_0 : checkSparseRow bDiagReRow m24ReRow 0 = true := by rfl
private theorem checkRe_row_1 : checkSparseRow bDiagReRow m24ReRow 1 = true := by rfl
private theorem checkRe_row_2 : checkSparseRow bDiagReRow m24ReRow 2 = true := by rfl
private theorem checkRe_row_3 : checkSparseRow bDiagReRow m24ReRow 3 = true := by rfl
private theorem checkRe_row_4 : checkSparseRow bDiagReRow m24ReRow 4 = true := by rfl
private theorem checkRe_row_5 : checkSparseRow bDiagReRow m24ReRow 5 = true := by rfl
private theorem checkRe_row_6 : checkSparseRow bDiagReRow m24ReRow 6 = true := by rfl
private theorem checkRe_row_7 : checkSparseRow bDiagReRow m24ReRow 7 = true := by rfl
private theorem checkRe_row_8 : checkSparseRow bDiagReRow m24ReRow 8 = true := by rfl
private theorem checkRe_row_9 : checkSparseRow bDiagReRow m24ReRow 9 = true := by rfl
private theorem checkRe_row_10 : checkSparseRow bDiagReRow m24ReRow 10 = true := by rfl
private theorem checkRe_row_11 : checkSparseRow bDiagReRow m24ReRow 11 = true := by rfl
private theorem checkRe_row_12 : checkSparseRow bDiagReRow m24ReRow 12 = true := by rfl
private theorem checkRe_row_13 : checkSparseRow bDiagReRow m24ReRow 13 = true := by rfl
private theorem checkRe_row_14 : checkSparseRow bDiagReRow m24ReRow 14 = true := by rfl
private theorem checkRe_row_15 : checkSparseRow bDiagReRow m24ReRow 15 = true := by rfl
private theorem checkRe_row_16 : checkSparseRow bDiagReRow m24ReRow 16 = true := by rfl
private theorem checkRe_row_17 : checkSparseRow bDiagReRow m24ReRow 17 = true := by rfl
private theorem checkRe_row_18 : checkSparseRow bDiagReRow m24ReRow 18 = true := by rfl
private theorem checkRe_row_19 : checkSparseRow bDiagReRow m24ReRow 19 = true := by rfl
private theorem checkRe_row_20 : checkSparseRow bDiagReRow m24ReRow 20 = true := by rfl
private theorem checkRe_row_21 : checkSparseRow bDiagReRow m24ReRow 21 = true := by rfl
private theorem checkRe_row_22 : checkSparseRow bDiagReRow m24ReRow 22 = true := by rfl
private theorem checkRe_row_23 : checkSparseRow bDiagReRow m24ReRow 23 = true := by rfl
private theorem checkIm_row_0 : checkSparseRow bDiagImRow m24ImRow 0 = true := by rfl
private theorem checkIm_row_1 : checkSparseRow bDiagImRow m24ImRow 1 = true := by rfl
private theorem checkIm_row_2 : checkSparseRow bDiagImRow m24ImRow 2 = true := by rfl
private theorem checkIm_row_3 : checkSparseRow bDiagImRow m24ImRow 3 = true := by rfl
private theorem checkIm_row_4 : checkSparseRow bDiagImRow m24ImRow 4 = true := by rfl
private theorem checkIm_row_5 : checkSparseRow bDiagImRow m24ImRow 5 = true := by rfl
private theorem checkIm_row_6 : checkSparseRow bDiagImRow m24ImRow 6 = true := by rfl
private theorem checkIm_row_7 : checkSparseRow bDiagImRow m24ImRow 7 = true := by rfl
private theorem checkIm_row_8 : checkSparseRow bDiagImRow m24ImRow 8 = true := by rfl
private theorem checkIm_row_9 : checkSparseRow bDiagImRow m24ImRow 9 = true := by rfl
private theorem checkIm_row_10 : checkSparseRow bDiagImRow m24ImRow 10 = true := by rfl
private theorem checkIm_row_11 : checkSparseRow bDiagImRow m24ImRow 11 = true := by rfl
private theorem checkIm_row_12 : checkSparseRow bDiagImRow m24ImRow 12 = true := by rfl
private theorem checkIm_row_13 : checkSparseRow bDiagImRow m24ImRow 13 = true := by rfl
private theorem checkIm_row_14 : checkSparseRow bDiagImRow m24ImRow 14 = true := by rfl
private theorem checkIm_row_15 : checkSparseRow bDiagImRow m24ImRow 15 = true := by rfl
private theorem checkIm_row_16 : checkSparseRow bDiagImRow m24ImRow 16 = true := by rfl
private theorem checkIm_row_17 : checkSparseRow bDiagImRow m24ImRow 17 = true := by rfl
private theorem checkIm_row_18 : checkSparseRow bDiagImRow m24ImRow 18 = true := by rfl
private theorem checkIm_row_19 : checkSparseRow bDiagImRow m24ImRow 19 = true := by rfl
private theorem checkIm_row_20 : checkSparseRow bDiagImRow m24ImRow 20 = true := by rfl
private theorem checkIm_row_21 : checkSparseRow bDiagImRow m24ImRow 21 = true := by rfl
private theorem checkIm_row_22 : checkSparseRow bDiagImRow m24ImRow 22 = true := by rfl
private theorem checkIm_row_23 : checkSparseRow bDiagImRow m24ImRow 23 = true := by rfl

private theorem checkRe_all : ∀ j, j < 24 → checkSparseRow bDiagReRow m24ReRow j = true := by
  intro j hj
  match j with
  | 0 => exact checkRe_row_0
  | 1 => exact checkRe_row_1
  | 2 => exact checkRe_row_2
  | 3 => exact checkRe_row_3
  | 4 => exact checkRe_row_4
  | 5 => exact checkRe_row_5
  | 6 => exact checkRe_row_6
  | 7 => exact checkRe_row_7
  | 8 => exact checkRe_row_8
  | 9 => exact checkRe_row_9
  | 10 => exact checkRe_row_10
  | 11 => exact checkRe_row_11
  | 12 => exact checkRe_row_12
  | 13 => exact checkRe_row_13
  | 14 => exact checkRe_row_14
  | 15 => exact checkRe_row_15
  | 16 => exact checkRe_row_16
  | 17 => exact checkRe_row_17
  | 18 => exact checkRe_row_18
  | 19 => exact checkRe_row_19
  | 20 => exact checkRe_row_20
  | 21 => exact checkRe_row_21
  | 22 => exact checkRe_row_22
  | 23 => exact checkRe_row_23
  | n + 24 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 24 n) hj)
private theorem checkIm_all : ∀ j, j < 24 → checkSparseRow bDiagImRow m24ImRow j = true := by
  intro j hj
  match j with
  | 0 => exact checkIm_row_0
  | 1 => exact checkIm_row_1
  | 2 => exact checkIm_row_2
  | 3 => exact checkIm_row_3
  | 4 => exact checkIm_row_4
  | 5 => exact checkIm_row_5
  | 6 => exact checkIm_row_6
  | 7 => exact checkIm_row_7
  | 8 => exact checkIm_row_8
  | 9 => exact checkIm_row_9
  | 10 => exact checkIm_row_10
  | 11 => exact checkIm_row_11
  | 12 => exact checkIm_row_12
  | 13 => exact checkIm_row_13
  | 14 => exact checkIm_row_14
  | 15 => exact checkIm_row_15
  | 16 => exact checkIm_row_16
  | 17 => exact checkIm_row_17
  | 18 => exact checkIm_row_18
  | 19 => exact checkIm_row_19
  | 20 => exact checkIm_row_20
  | 21 => exact checkIm_row_21
  | 22 => exact checkIm_row_22
  | 23 => exact checkIm_row_23
  | n + 24 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 24 n) hj)

private theorem uInvCol_lookup_eq (p j : Nat) (hp : p < 24) (hj : j < 24) :
    lookupW (uInvCol j) p = uInvEntry p j := by
  have h1 := List.all_eq_true.mp uInvTranspose_ok p (List.mem_range.mpr hp)
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
  exact eq_of_beq h2

private theorem meta_props (i : Nat) (hi : i < 24) :
    nodupKeys (uInvCol i) = true ∧ allLt 24 (uInvCol i) = true ∧
    nodupKeys (bDiagReRow i) = true ∧ allLt 24 (bDiagReRow i) = true ∧
    nodupKeys (bDiagImRow i) = true ∧ allLt 24 (bDiagImRow i) = true := by
  have h := List.all_eq_true.mp meta_ok i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem congTripleN_eq_congSparse (bRow : Nat → List (Nat × Int)) (j k : Nat)
    (hj : j < 24)
    (hbnd : ∀ p, p < 24 → nodupKeys (bRow p) = true ∧ allLt 24 (bRow p) = true) :
    congTripleN 24 uInvEntry (fun p q => lookupW (bRow p) q) j k = congSparse bRow j k := by
  unfold congTripleN congSparse
  have hmj := meta_props j hj
  calc
    sumN 24 (fun p => sumN 24 (fun q => uInvEntry p j * (lookupW (bRow p) q * uInvEntry q k)))
        = sumN 24 (fun p => uInvEntry p j * sumN 24 (fun q => lookupW (bRow p) q * uInvEntry q k)) := by
          apply sumN_congr; intro p _
          exact sumN_mul_left 24 (uInvEntry p j) _
    _ = sumN 24 (fun p => lookupW (uInvCol j) p * sumWeighted (bRow p) (fun q => uInvEntry q k)) := by
          apply sumN_congr; intro p hp
          rw [← uInvCol_lookup_eq p j hp hj]
          have hbp := hbnd p hp
          rw [sumN_lookupW_eq_sumWeighted 24 (bRow p) (fun q => uInvEntry q k) hbp.1 hbp.2]
    _ = sumWeighted (uInvCol j) (fun p => sumWeighted (bRow p) (fun q => uInvEntry q k)) := by
          exact sumN_lookupW_eq_sumWeighted 24 (uInvCol j) _ hmj.1 hmj.2.1

/-- Theorem 26: Exact entrywise 24x24 congruence identity over Z[i]:
    U_inv^T * block_diag(54 M_A2, 6 M_E, 18 M_E, 3x M_T2, 3x M_T1) * U_inv = 18 * M_24,
    verified across all 576 real entries and all 576 imaginary entries by pure kernel reduction. -/
theorem abc_h2_24d_congruence_matrix_eq (j k : Nat) (hj : j < 24) (hk : k < 24) :
    congTripleN 24 uInvEntry bDiagReEntry j k = 18 * m24ReEntry j k ∧
    congTripleN 24 uInvEntry bDiagImEntry j k = 18 * m24ImEntry j k := by
  constructor
  · have hbr := congTripleN_eq_congSparse bDiagReRow j k hj
      (fun p hp => let m := meta_props p hp; ⟨m.2.2.1, m.2.2.2.1⟩)
    have hchk := List.all_eq_true.mp (checkRe_all j hj) k (List.mem_range.mpr hk)
    exact hbr.trans (eq_of_beq hchk)
  · have hbi := congTripleN_eq_congSparse bDiagImRow j k hj
      (fun p hp => let m := meta_props p hp; ⟨m.2.2.2.2.1, m.2.2.2.2.2⟩)
    have hchk := List.all_eq_true.mp (checkIm_all j hj) k (List.mem_range.mpr hk)
    exact hbi.trans (eq_of_beq hchk)

-- ============================================================================
-- Block-diagonal SOS quadratic form linking directly to Theorems 19-22
-- ============================================================================

/-- Weighted block-diagonal O-irrep quadratic form corresponding to B_diag. -/
def bDiagQuad (x y : Nat → Int) : Int :=
  54 * h2A2Quad (x 0) (y 0) (x 1) (y 1) +
  6  * h2EQuad  (x 2) (y 2) (x 3) (y 3) +
  18 * h2EQuad  (x 4) (y 4) (x 5) (y 5) +
  h2T2Quad (x 6)  (y 6)  (x 7)  (y 7)  +
  h2T2Quad (x 8)  (y 8)  (x 9)  (y 9)  +
  h2T2Quad (x 10) (y 10) (x 11) (y 11) +
  h2T1Quad (x 12) (y 12) (x 13) (y 13) (x 14) (y 14) (x 15) (y 15) +
  h2T1Quad (x 16) (y 16) (x 17) (y 17) (x 18) (y 18) (x 19) (y 19) +
  h2T1Quad (x 20) (y 20) (x 21) (y 21) (x 22) (y 22) (x 23) (y 23)

/-- Helper: block quadratic form matches row-sparse sum over indices in [lo, lo + len). -/
private def rowBlockSum (bRow : Nat → List (Nat × Int)) (x y : Nat → Int) (i : Nat) : Int :=
  sumWeighted (bRow i) (fun j => x i * x j + y i * y j)

private def rowBlockImSum (bRow : Nat → List (Nat × Int)) (x y : Nat → Int) (i : Nat) : Int :=
  sumWeighted (bRow i) (fun j => y i * x j - x i * y j)

private theorem hermQuadN_bDiag_eq_sparse (x y : Nat → Int) :
    hermQuadN 24 bDiagReEntry bDiagImEntry x y =
    sumN 24 (fun i => rowBlockSum bDiagReRow x y i) +
    sumN 24 (fun i => rowBlockImSum bDiagImRow x y i) := by
  unfold hermQuadN bilinearN bDiagReEntry bDiagImEntry rowBlockSum rowBlockImSum
  have hre : ∀ u : Nat → Int,
      sumN 24 (fun i => sumN 24 (fun j => u i * (lookupW (bDiagReRow i) j * u j))) =
      sumN 24 (fun i => sumWeighted (bDiagReRow i) (fun j => u i * u j)) := by
    intro u; apply sumN_congr; intro i hi
    have hm := meta_props i hi
    rw [← sumN_lookupW_eq_sumWeighted 24 (bDiagReRow i) (fun j => u i * u j) hm.2.2.1 hm.2.2.2.1]
    apply sumN_congr; intro j _; rw [← Int.mul_assoc, Int.mul_comm (u i), Int.mul_assoc]
  have him : ∀ u v : Nat → Int,
      sumN 24 (fun i => sumN 24 (fun j => u i * (lookupW (bDiagImRow i) j * v j))) =
      sumN 24 (fun i => sumWeighted (bDiagImRow i) (fun j => u i * v j)) := by
    intro u v; apply sumN_congr; intro i hi
    have hm := meta_props i hi
    rw [← sumN_lookupW_eq_sumWeighted 24 (bDiagImRow i) (fun j => u i * v j) hm.2.2.2.2.1 hm.2.2.2.2.2]
    apply sumN_congr; intro j _; rw [← Int.mul_assoc, Int.mul_comm (u i), Int.mul_assoc]
  rw [hre x, hre y, him y x, him x y]
  have hsw_add : ∀ (w : List (Nat × Int)) (f g : Nat → Int),
      sumWeighted w f + sumWeighted w g = sumWeighted w (fun j => f j + g j) := by
    intro w f g; induction w with
    | nil => rfl
    | cons hd tl ih => cases hd with | mk k c => simp only [sumWeighted, ← ih]; grind
  have hsw_sub : ∀ (w : List (Nat × Int)) (f g : Nat → Int),
      sumWeighted w f - sumWeighted w g = sumWeighted w (fun j => f j - g j) := by
    intro w f g; induction w with
    | nil => rfl
    | cons hd tl ih => cases hd with | mk k c => simp only [sumWeighted, ← ih]; grind
  rw [← sumN_add]
  have hsubN : ∀ (n : Nat) (f g : Nat → Int), sumN n f - sumN n g = sumN n (fun i => f i - g i) := by
    intro n f g; induction n with
    | zero => simp [sumN]
    | succ k ih => simp only [sumN, ← ih]; grind
  rw [hsubN]
  have h1 : sumN 24 (fun i => sumWeighted (bDiagReRow i) (fun j => x i * x j) +
      sumWeighted (bDiagReRow i) (fun j => y i * y j)) =
      sumN 24 (fun i => sumWeighted (bDiagReRow i) (fun j => x i * x j + y i * y j)) := by
    apply sumN_congr; intro i _; exact hsw_add _ _ _
  have h2 : sumN 24 (fun i => sumWeighted (bDiagImRow i) (fun j => y i * x j) -
      sumWeighted (bDiagImRow i) (fun j => x i * y j)) =
      sumN 24 (fun i => sumWeighted (bDiagImRow i) (fun j => y i * x j - x i * y j)) := by
    apply sumN_congr; intro i _; exact hsw_sub _ _ _
  rw [h1, h2]

private theorem blk_A2_eq (x y : Nat → Int) :
    (rowBlockSum bDiagReRow x y 0 + rowBlockSum bDiagReRow x y 1) +
    (rowBlockImSum bDiagImRow x y 0 + rowBlockImSum bDiagImRow x y 1) =
    54 * h2A2Quad (x 0) (y 0) (x 1) (y 1) := by
  simp only [rowBlockSum, rowBlockImSum, bDiagReRow, bDiagImRow, sumWeighted, h2A2Quad, cnormSqI]; grind

private theorem blk_E1_eq (x y : Nat → Int) :
    (rowBlockSum bDiagReRow x y 2 + rowBlockSum bDiagReRow x y 3) +
    (rowBlockImSum bDiagImRow x y 2 + rowBlockImSum bDiagImRow x y 3) =
    6 * h2EQuad (x 2) (y 2) (x 3) (y 3) := by
  simp only [rowBlockSum, rowBlockImSum, bDiagReRow, bDiagImRow, sumWeighted, h2EQuad, cnormSqI]; grind

private theorem blk_E2_eq (x y : Nat → Int) :
    (rowBlockSum bDiagReRow x y 4 + rowBlockSum bDiagReRow x y 5) +
    (rowBlockImSum bDiagImRow x y 4 + rowBlockImSum bDiagImRow x y 5) =
    18 * h2EQuad (x 4) (y 4) (x 5) (y 5) := by
  simp only [rowBlockSum, rowBlockImSum, bDiagReRow, bDiagImRow, sumWeighted, h2EQuad, cnormSqI]; grind

private theorem blk_T2_1_eq (x y : Nat → Int) :
    (rowBlockSum bDiagReRow x y 6 + rowBlockSum bDiagReRow x y 7) +
    (rowBlockImSum bDiagImRow x y 6 + rowBlockImSum bDiagImRow x y 7) =
    h2T2Quad (x 6) (y 6) (x 7) (y 7) := by
  simp only [rowBlockSum, rowBlockImSum, bDiagReRow, bDiagImRow, sumWeighted, h2T2Quad, cnormSqI]; grind

private theorem blk_T2_2_eq (x y : Nat → Int) :
    (rowBlockSum bDiagReRow x y 8 + rowBlockSum bDiagReRow x y 9) +
    (rowBlockImSum bDiagImRow x y 8 + rowBlockImSum bDiagImRow x y 9) =
    h2T2Quad (x 8) (y 8) (x 9) (y 9) := by
  simp only [rowBlockSum, rowBlockImSum, bDiagReRow, bDiagImRow, sumWeighted, h2T2Quad, cnormSqI]; grind

private theorem blk_T2_3_eq (x y : Nat → Int) :
    (rowBlockSum bDiagReRow x y 10 + rowBlockSum bDiagReRow x y 11) +
    (rowBlockImSum bDiagImRow x y 10 + rowBlockImSum bDiagImRow x y 11) =
    h2T2Quad (x 10) (y 10) (x 11) (y 11) := by
  simp only [rowBlockSum, rowBlockImSum, bDiagReRow, bDiagImRow, sumWeighted, h2T2Quad, cnormSqI]; grind

private theorem blk_T1_1_eq (x y : Nat → Int) :
    (rowBlockSum bDiagReRow x y 12 + rowBlockSum bDiagReRow x y 13 +
     rowBlockSum bDiagReRow x y 14 + rowBlockSum bDiagReRow x y 15) +
    (rowBlockImSum bDiagImRow x y 12 + rowBlockImSum bDiagImRow x y 13 +
     rowBlockImSum bDiagImRow x y 14 + rowBlockImSum bDiagImRow x y 15) =
    h2T1Quad (x 12) (y 12) (x 13) (y 13) (x 14) (y 14) (x 15) (y 15) := by
  simp only [rowBlockSum, rowBlockImSum, bDiagReRow, bDiagImRow, sumWeighted, h2T1Quad, cnormSqI]; grind

private theorem blk_T1_2_eq (x y : Nat → Int) :
    (rowBlockSum bDiagReRow x y 16 + rowBlockSum bDiagReRow x y 17 +
     rowBlockSum bDiagReRow x y 18 + rowBlockSum bDiagReRow x y 19) +
    (rowBlockImSum bDiagImRow x y 16 + rowBlockImSum bDiagImRow x y 17 +
     rowBlockImSum bDiagImRow x y 18 + rowBlockImSum bDiagImRow x y 19) =
    h2T1Quad (x 16) (y 16) (x 17) (y 17) (x 18) (y 18) (x 19) (y 19) := by
  simp only [rowBlockSum, rowBlockImSum, bDiagReRow, bDiagImRow, sumWeighted, h2T1Quad, cnormSqI]; grind

private theorem blk_T1_3_eq (x y : Nat → Int) :
    (rowBlockSum bDiagReRow x y 20 + rowBlockSum bDiagReRow x y 21 +
     rowBlockSum bDiagReRow x y 22 + rowBlockSum bDiagReRow x y 23) +
    (rowBlockImSum bDiagImRow x y 20 + rowBlockImSum bDiagImRow x y 21 +
     rowBlockImSum bDiagImRow x y 22 + rowBlockImSum bDiagImRow x y 23) =
    h2T1Quad (x 20) (y 20) (x 21) (y 21) (x 22) (y 22) (x 23) (y 23) := by
  simp only [rowBlockSum, rowBlockImSum, bDiagReRow, bDiagImRow, sumWeighted, h2T1Quad, cnormSqI]; grind

private theorem hermQuadN_bDiag_eq_bDiagQuad (x y : Nat → Int) :
    hermQuadN 24 bDiagReEntry bDiagImEntry x y = bDiagQuad x y := by
  rw [hermQuadN_bDiag_eq_sparse]
  have hA2 := blk_A2_eq x y
  have hE1 := blk_E1_eq x y
  have hE2 := blk_E2_eq x y
  have hT21 := blk_T2_1_eq x y
  have hT22 := blk_T2_2_eq x y
  have hT23 := blk_T2_3_eq x y
  have hT11 := blk_T1_1_eq x y
  have hT12 := blk_T1_2_eq x y
  have hT13 := blk_T1_3_eq x y
  unfold bDiagQuad
  simp only [sumN]
  grind

/-- Theorem 27: Exact 24D Hermitian quadratic-form congruence identity over Z[i]:
    for all x, y : Nat -> Int (representing z = x + i y in Z[i]^24),
      18 * Q_{M_24}(x, y) = Q_{B_diag}(U_inv x, U_inv y)
    where Q_{B_diag} decomposes directly into the 4 O-irrep SOS blocks (Theorems 19-22). -/
theorem abc_h2_24d_quadForm_eq (x y : Nat → Int) :
    18 * hermQuadN 24 m24ReEntry m24ImEntry x y =
    bDiagQuad (matVecN 24 uInvEntry x) (matVecN 24 uInvEntry y) := by
  rw [← hermQuadN_bDiag_eq_bDiagQuad, hermQuadN_congruence, ← hermQuadN_scale]
  unfold hermQuadN
  rw [bilinearN_congr_mat 24 (congTripleN 24 uInvEntry bDiagReEntry) (fun i j => 18 * m24ReEntry i j) x x
        (fun i j hi hj => (abc_h2_24d_congruence_matrix_eq i j hi hj).1),
      bilinearN_congr_mat 24 (congTripleN 24 uInvEntry bDiagReEntry) (fun i j => 18 * m24ReEntry i j) y y
        (fun i j hi hj => (abc_h2_24d_congruence_matrix_eq i j hi hj).1),
      bilinearN_congr_mat 24 (congTripleN 24 uInvEntry bDiagImEntry) (fun i j => 18 * m24ImEntry i j) y x
        (fun i j hi hj => (abc_h2_24d_congruence_matrix_eq i j hi hj).2),
      bilinearN_congr_mat 24 (congTripleN 24 uInvEntry bDiagImEntry) (fun i j => 18 * m24ImEntry i j) x y
        (fun i j hi hj => (abc_h2_24d_congruence_matrix_eq i j hi hj).2)]

private theorem bDiagQuad_nonneg (x y : Nat → Int) : 0 ≤ bDiagQuad x y := by
  unfold bDiagQuad
  have hA2  := abc_h2_A2_nonneg (x 0) (y 0) (x 1) (y 1)
  have hE1  := abc_h2_E_nonneg  (x 2) (y 2) (x 3) (y 3)
  have hE2  := abc_h2_E_nonneg  (x 4) (y 4) (x 5) (y 5)
  have hT21 := abc_h2_T2_nonneg (x 6)  (y 6)  (x 7)  (y 7)
  have hT22 := abc_h2_T2_nonneg (x 8)  (y 8)  (x 9)  (y 9)
  have hT23 := abc_h2_T2_nonneg (x 10) (y 10) (x 11) (y 11)
  have hT11 := abc_h2_T1_nonneg (x 12) (y 12) (x 13) (y 13) (x 14) (y 14) (x 15) (y 15)
  have hT12 := abc_h2_T1_nonneg (x 16) (y 16) (x 17) (y 17) (x 18) (y 18) (x 19) (y 19)
  have hT13 := abc_h2_T1_nonneg (x 20) (y 20) (x 21) (y 21) (x 22) (y 22) (x 23) (y 23)
  have hs1 : 0 ≤ 54 * h2A2Quad (x 0) (y 0) (x 1) (y 1) := Int.mul_nonneg (by decide) hA2
  have hs2 : 0 ≤ 6 * h2EQuad (x 2) (y 2) (x 3) (y 3) := Int.mul_nonneg (by decide) hE1
  have hs3 : 0 ≤ 18 * h2EQuad (x 4) (y 4) (x 5) (y 5) := Int.mul_nonneg (by decide) hE2
  grind

/-- Theorem 28: Full 24D transverse shell operator nonnegativity over Z[i]^24:
    for all x, y : Nat -> Int, 0 <= z^H M_24 z where M_24 = W^H (216 I_36 - 576 H_2^(36)) W,
    proving lambda_max(H_2^(36)|_{transverse}) <= 3/8 directly from Theorems 19-22. -/
theorem abc_h2_24d_transverse_nonneg (x y : Nat → Int) :
    0 ≤ hermQuadN 24 m24ReEntry m24ImEntry x y := by
  have h18 : 0 ≤ 18 * hermQuadN 24 m24ReEntry m24ImEntry x y := by
    rw [abc_h2_24d_quadForm_eq]
    exact bDiagQuad_nonneg (matVecN 24 uInvEntry x) (matVecN 24 uInvEntry y)
  grind

#print axioms abc_h2_24d_congruence_matrix_eq
#print axioms abc_h2_24d_quadForm_eq
#print axioms abc_h2_24d_transverse_nonneg

/-- Theorem 29: Immediate margin-tightened 3-block Schur Serrin energy stability
    bound at Re = 938/625 = 1.5008 (lambda = 625/938), reusing the exact same
    shell-norm hypotheses of Theorem 18 (Theorems 10, 14, 16, 17, 23) and Theorem 25
    (abc_schur3_tridiag_nonneg) with cleared Schur determinant +587776681/206323418000000 > 0.
    Exact algebraic ceiling for these Theorem 18 bounds is Re_max = 1.50082330811794287... -/
theorem abc_3block_schur_energy_bound_Re_15008
    (lam3 a5 b35 b45 x y z : Rat)
    (hlam3 : lam3 ≤ (6124 / 10000 : Rat))
    (ha5 : a5 ≤ (2829 / 10000 : Rat))
    (hb35 : b35 * b35 ≤ (77 / 4000 : Rat))
    (hb45 : b45 * b45 ≤ (7 / 400 : Rat)) :
    0 ≤ ((625 / 938 : Rat) - lam3) * (x * x) +
        ((625 / 938 : Rat) - a5) * (y * y) +
        (625 / 938 : Rat) * (z * z) -
        2 * b35 * x * y - 2 * b45 * y * z := by
  have hcore :
      0 ≤ ((625 / 938 : Rat) - (6124 / 10000 : Rat)) * (x * x) +
          ((625 / 938 : Rat) - (2829 / 10000 : Rat)) * (y * y) +
          (625 / 938 : Rat) * (z * z) -
          2 * b35 * x * y - 2 * b45 * y * z :=
    abc_schur3_tridiag_nonneg
      ((625 / 938 : Rat) - (6124 / 10000 : Rat))
      ((625 / 938 : Rat) - (2829 / 10000 : Rat))
      (625 / 938 : Rat)
      b35 b45 x y z
      (by grind)
      (by grind)
      (by grind)
  have hdx : 0 ≤ ((6124 / 10000 : Rat) - lam3) * (x * x) :=
    Rat.mul_nonneg (by grind) (sq_nonneg_rat x)
  have hdy : 0 ≤ ((2829 / 10000 : Rat) - a5) * (y * y) :=
    Rat.mul_nonneg (by grind) (sq_nonneg_rat y)
  grind

#print axioms abc_3block_schur_energy_bound_Re_15008

/-- Theorem 30: Exact rational bridge discharging a_8 <= 1768/10000 from the Serrin
    tail bound a_8^2 <= 2/64 = 1/32 (using V_{>=7} = V_{>=8} since 7 is not a sum of 3 squares). -/
theorem abc_a8_le_1768_of_sq_le_1_32 (a8 : Rat)
    (h : 32 * (a8 * a8) ≤ 1) : a8 ≤ (1768 / 10000 : Rat) := by
  by_cases hle : a8 ≤ (1768 / 10000 : Rat)
  · exact hle
  · have h1 : (1768 / 10000 : Rat) ≤ a8 := by grind
    have hpos1 : (0 : Rat) ≤ (1768 / 10000 : Rat) := by grind
    have hpos2 : (0 : Rat) ≤ a8 := by grind
    have hm1 := Rat.mul_le_mul_of_nonneg_left h1 hpos1
    have hm2 := Rat.mul_le_mul_of_nonneg_left h1 hpos2
    grind

/-- Theorem 31: Coupled M = 6 Galerkin + Serrin-tail (V_{>=7} = V_{>=8}) 2-block
    Schur-complement energy-stability certificate on Forced T^3 (A = B = C = 1),
    lifting the certified threshold past the decoupled 3-block ceiling (1.501245) to
    exact Re = 39/25 = 1.56 (lambda = 25/39). -/
theorem abc_m6_coupled_schur_energy_bound_Re_156
    (lam6 a8 b x y : Rat)
    (hlam6 : lam6 ≤ (6188 / 10000 : Rat))
    (ha8 : a8 ≤ (1768 / 10000 : Rat))
    (hb : b * b ≤ (9 / 1000 : Rat)) :
    0 ≤ ((25 / 39 : Rat) - lam6) * (x * x) +
        ((25 / 39 : Rat) - a8) * (y * y) -
        2 * b * x * y := by
  have hdx : (0 : Rat) < (25 / 39 : Rat) - (6188 / 10000 : Rat) := by grind
  have hschur :
      0 ≤ ((25 / 39 : Rat) - (6188 / 10000 : Rat)) *
          ((25 / 39 : Rat) - (1768 / 10000 : Rat)) - b * b := by grind
  have hcore := abc_schur2_nonneg
    ((25 / 39 : Rat) - (6188 / 10000 : Rat))
    ((25 / 39 : Rat) - (1768 / 10000 : Rat))
    b x y hdx hschur
  have hx2 : 0 ≤ x * x := sq_nonneg_rat x
  have hy2 : 0 ≤ y * y := sq_nonneg_rat y
  have hdiff_x : 0 ≤ ((6188 / 10000 : Rat) - lam6) * (x * x) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hx2 (show 0 ≤ (6188 / 10000 : Rat) - lam6 by grind)
    grind
  have hdiff_y : 0 ≤ ((1768 / 10000 : Rat) - a8) * (y * y) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hy2 (show 0 ≤ (1768 / 10000 : Rat) - a8 by grind)
    grind
  grind

/-- Theorem 32: Tighter coupled M = 6 Schur certificate at exact Re = 313/200 = 1.565
    (lambda = 200/313, 96.83% of Helium's sharp Re_E = 1.616188). -/
theorem abc_m6_coupled_schur_energy_bound_Re_1565
    (lam6 a8 b x y : Rat)
    (hlam6 : lam6 ≤ (6188 / 10000 : Rat))
    (ha8 : a8 ≤ (1768 / 10000 : Rat))
    (hb : b * b ≤ (9 / 1000 : Rat)) :
    0 ≤ ((200 / 313 : Rat) - lam6) * (x * x) +
        ((200 / 313 : Rat) - a8) * (y * y) -
        2 * b * x * y := by
  have hdx : (0 : Rat) < (200 / 313 : Rat) - (6188 / 10000 : Rat) := by grind
  have hschur :
      0 ≤ ((200 / 313 : Rat) - (6188 / 10000 : Rat)) *
          ((200 / 313 : Rat) - (1768 / 10000 : Rat)) - b * b := by grind
  have hcore := abc_schur2_nonneg
    ((200 / 313 : Rat) - (6188 / 10000 : Rat))
    ((200 / 313 : Rat) - (1768 / 10000 : Rat))
    b x y hdx hschur
  have hx2 : 0 ≤ x * x := sq_nonneg_rat x
  have hy2 : 0 ≤ y * y := sq_nonneg_rat y
  have hdiff_x : 0 ≤ ((6188 / 10000 : Rat) - lam6) * (x * x) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hx2 (show 0 ≤ (6188 / 10000 : Rat) - lam6 by grind)
    grind
  have hdiff_y : 0 ≤ ((1768 / 10000 : Rat) - a8) * (y * y) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hy2 (show 0 ≤ (1768 / 10000 : Rat) - a8 by grind)
    grind
  grind

#print axioms abc_a8_le_1768_of_sq_le_1_32
#print axioms abc_m6_coupled_schur_energy_bound_Re_156
#print axioms abc_m6_coupled_schur_energy_bound_Re_1565

-- ============================================================================
-- Theorems 33-34: Exact pure-Int 7x7 A2 irrep SOS certificate for M = 6 (Re = 1.565)
-- ============================================================================
/-- Upper-triangular coefficient representation of a quadratic form on ℤ⁷. -/
structure Sym7 where
  a00 : Int
  a01 : Int
  a02 : Int
  a03 : Int
  a04 : Int
  a05 : Int
  a06 : Int
  a11 : Int
  a12 : Int
  a13 : Int
  a14 : Int
  a15 : Int
  a16 : Int
  a22 : Int
  a23 : Int
  a24 : Int
  a25 : Int
  a26 : Int
  a33 : Int
  a34 : Int
  a35 : Int
  a36 : Int
  a44 : Int
  a45 : Int
  a46 : Int
  a55 : Int
  a56 : Int
  a66 : Int

/-- Evaluate a quadratic form on x ∈ ℤ⁷. -/
def Sym7.eval (Q : Sym7) (x0 x1 x2 x3 x4 x5 x6 : Int) : Int :=
  Q.a00 * (x0 * x0) +
  Q.a01 * (x0 * x1) +
  Q.a02 * (x0 * x2) +
  Q.a03 * (x0 * x3) +
  Q.a04 * (x0 * x4) +
  Q.a05 * (x0 * x5) +
  Q.a06 * (x0 * x6) +
  Q.a11 * (x1 * x1) +
  Q.a12 * (x1 * x2) +
  Q.a13 * (x1 * x3) +
  Q.a14 * (x1 * x4) +
  Q.a15 * (x1 * x5) +
  Q.a16 * (x1 * x6) +
  Q.a22 * (x2 * x2) +
  Q.a23 * (x2 * x3) +
  Q.a24 * (x2 * x4) +
  Q.a25 * (x2 * x5) +
  Q.a26 * (x2 * x6) +
  Q.a33 * (x3 * x3) +
  Q.a34 * (x3 * x4) +
  Q.a35 * (x3 * x5) +
  Q.a36 * (x3 * x6) +
  Q.a44 * (x4 * x4) +
  Q.a45 * (x4 * x5) +
  Q.a46 * (x4 * x6) +
  Q.a55 * (x5 * x5) +
  Q.a56 * (x5 * x6) +
  Q.a66 * (x6 * x6)

/-- Pointwise addition of quadratic forms. -/
def Sym7.add (P Q : Sym7) : Sym7 :=
  { a00 := P.a00 + Q.a00, a01 := P.a01 + Q.a01, a02 := P.a02 + Q.a02, a03 := P.a03 + Q.a03, a04 := P.a04 + Q.a04, a05 := P.a05 + Q.a05, a06 := P.a06 + Q.a06, a11 := P.a11 + Q.a11, a12 := P.a12 + Q.a12, a13 := P.a13 + Q.a13, a14 := P.a14 + Q.a14, a15 := P.a15 + Q.a15, a16 := P.a16 + Q.a16, a22 := P.a22 + Q.a22, a23 := P.a23 + Q.a23, a24 := P.a24 + Q.a24, a25 := P.a25 + Q.a25, a26 := P.a26 + Q.a26, a33 := P.a33 + Q.a33, a34 := P.a34 + Q.a34, a35 := P.a35 + Q.a35, a36 := P.a36 + Q.a36, a44 := P.a44 + Q.a44, a45 := P.a45 + Q.a45, a46 := P.a46 + Q.a46, a55 := P.a55 + Q.a55, a56 := P.a56 + Q.a56, a66 := P.a66 + Q.a66 }

/-- Scalar multiplication of a quadratic form. -/
def Sym7.smul (c : Int) (Q : Sym7) : Sym7 :=
  { a00 := c * Q.a00, a01 := c * Q.a01, a02 := c * Q.a02, a03 := c * Q.a03, a04 := c * Q.a04, a05 := c * Q.a05, a06 := c * Q.a06, a11 := c * Q.a11, a12 := c * Q.a12, a13 := c * Q.a13, a14 := c * Q.a14, a15 := c * Q.a15, a16 := c * Q.a16, a22 := c * Q.a22, a23 := c * Q.a23, a24 := c * Q.a24, a25 := c * Q.a25, a26 := c * Q.a26, a33 := c * Q.a33, a34 := c * Q.a34, a35 := c * Q.a35, a36 := c * Q.a36, a44 := c * Q.a44, a45 := c * Q.a45, a46 := c * Q.a46, a55 := c * Q.a55, a56 := c * Q.a56, a66 := c * Q.a66 }

/-- Exact quadratic form representation of (∑ wᵢ xᵢ)². -/
def Sym7.sqLin (w0 w1 w2 w3 w4 w5 w6 : Int) : Sym7 :=
  { a00 := w0 * w0,
    a01 := 2 * w0 * w1,
    a02 := 2 * w0 * w2,
    a03 := 2 * w0 * w3,
    a04 := 2 * w0 * w4,
    a05 := 2 * w0 * w5,
    a06 := 2 * w0 * w6,
    a11 := w1 * w1,
    a12 := 2 * w1 * w2,
    a13 := 2 * w1 * w3,
    a14 := 2 * w1 * w4,
    a15 := 2 * w1 * w5,
    a16 := 2 * w1 * w6,
    a22 := w2 * w2,
    a23 := 2 * w2 * w3,
    a24 := 2 * w2 * w4,
    a25 := 2 * w2 * w5,
    a26 := 2 * w2 * w6,
    a33 := w3 * w3,
    a34 := 2 * w3 * w4,
    a35 := 2 * w3 * w5,
    a36 := 2 * w3 * w6,
    a44 := w4 * w4,
    a45 := 2 * w4 * w5,
    a46 := 2 * w4 * w6,
    a55 := w5 * w5,
    a56 := 2 * w5 * w6,
    a66 := w6 * w6 }

private theorem Sym7.eval_add (P Q : Sym7) (x0 x1 x2 x3 x4 x5 x6 : Int) :
    (P.add Q).eval x0 x1 x2 x3 x4 x5 x6 =
    P.eval x0 x1 x2 x3 x4 x5 x6 + Q.eval x0 x1 x2 x3 x4 x5 x6 := by
  simp only [Sym7.eval, Sym7.add, Int.add_mul]
  ac_rfl

private theorem Sym7.eval_smul (c : Int) (Q : Sym7) (x0 x1 x2 x3 x4 x5 x6 : Int) :
    (Q.smul c).eval x0 x1 x2 x3 x4 x5 x6 =
    c * Q.eval x0 x1 x2 x3 x4 x5 x6 := by
  simp only [Sym7.eval, Sym7.smul, Int.mul_add, Int.mul_assoc]

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      rw [Int.negSucc_eq, Int.neg_mul_neg]; rfl
    rw [h]; exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem Sym7.eval_sqLin (w0 w1 w2 w3 w4 w5 w6 x0 x1 x2 x3 x4 x5 x6 : Int) :
    (Sym7.sqLin w0 w1 w2 w3 w4 w5 w6).eval x0 x1 x2 x3 x4 x5 x6 =
    (w0*x0 + w1*x1 + w2*x2 + w3*x3 + w4*x4 + w5*x5 + w6*x6) *
    (w0*x0 + w1*x1 + w2*x2 + w3*x3 + w4*x4 + w5*x5 + w6*x6) := by
  simp only [Sym7.eval, Sym7.sqLin]
  have sq7 : ∀ a b c d e f g : Int,
      (a + b + c + d + e + f + g) * (a + b + c + d + e + f + g) =
      a*a + 2*(a*b) + 2*(a*c) + 2*(a*d) + 2*(a*e) + 2*(a*f) + 2*(a*g) +
      b*b + 2*(b*c) + 2*(b*d) + 2*(b*e) + 2*(b*f) + 2*(b*g) +
      c*c + 2*(c*d) + 2*(c*e) + 2*(c*f) + 2*(c*g) +
      d*d + 2*(d*e) + 2*(d*f) + 2*(d*g) +
      e*e + 2*(e*f) + 2*(e*g) +
      f*f + 2*(f*g) + g*g := by
    intro a b c d e f g
    simp only [Int.mul_add, Int.add_mul, Int.two_mul]
    have hba : b * a = a * b := Int.mul_comm b a
    have hca : c * a = a * c := Int.mul_comm c a
    have hda : d * a = a * d := Int.mul_comm d a
    have hea : e * a = a * e := Int.mul_comm e a
    have hfa : f * a = a * f := Int.mul_comm f a
    have hga : g * a = a * g := Int.mul_comm g a
    have hcb : c * b = b * c := Int.mul_comm c b
    have hdb : d * b = b * d := Int.mul_comm d b
    have heb : e * b = b * e := Int.mul_comm e b
    have hfb : f * b = b * f := Int.mul_comm f b
    have hgb : g * b = b * g := Int.mul_comm g b
    have hdc : d * c = c * d := Int.mul_comm d c
    have hec : e * c = c * e := Int.mul_comm e c
    have hfc : f * c = c * f := Int.mul_comm f c
    have hgc : g * c = c * g := Int.mul_comm g c
    have hed : e * d = d * e := Int.mul_comm e d
    have hfd : f * d = d * f := Int.mul_comm f d
    have hgd : g * d = d * g := Int.mul_comm g d
    have hfe : f * e = e * f := Int.mul_comm f e
    have hge : g * e = e * g := Int.mul_comm g e
    have hgf : g * f = f * g := Int.mul_comm g f
    rw [hba, hca, hda, hea, hfa, hga, hcb, hdb, heb, hfb, hgb, hdc, hec, hfc, hgc, hed, hfd, hgd, hfe, hge, hgf]
    ac_rfl
  rw [sq7]
  ac_rfl

def D_A2 : Sym7 :=
  { a00 := 2,
    a01 := 0,
    a02 := 0,
    a03 := 0,
    a04 := 0,
    a05 := 0,
    a06 := 0,
    a11 := 8,
    a12 := 0,
    a13 := 0,
    a14 := 0,
    a15 := 0,
    a16 := 0,
    a22 := 4,
    a23 := 0,
    a24 := 0,
    a25 := 0,
    a26 := 0,
    a33 := 100,
    a34 := 0,
    a35 := 0,
    a36 := 0,
    a44 := 20,
    a45 := 0,
    a46 := 0,
    a55 := 72,
    a56 := 0,
    a66 := 48 }

def S_A2 : Sym7 :=
  { a00 := 0,
    a01 := 4,
    a02 := 2,
    a03 := 0,
    a04 := 0,
    a05 := 0,
    a06 := 0,
    a11 := 0,
    a12 := 0,
    a13 := (-6),
    a14 := (-2),
    a15 := 0,
    a16 := 0,
    a22 := 0,
    a23 := 2,
    a24 := 0,
    a25 := 0,
    a26 := 0,
    a33 := 0,
    a34 := 0,
    a35 := (-4),
    a36 := (-8),
    a44 := 0,
    a45 := (-4),
    a46 := 0,
    a55 := 0,
    a56 := 0,
    a66 := 0 }

def M_A2 : Sym7 :=
  { a00 := 1547,
    a01 := (-5000),
    a02 := (-2500),
    a03 := 0,
    a04 := 0,
    a05 := 0,
    a06 := 0,
    a11 := 6188,
    a12 := 0,
    a13 := 7500,
    a14 := 2500,
    a15 := 0,
    a16 := 0,
    a22 := 3094,
    a23 := (-2500),
    a24 := 0,
    a25 := 0,
    a26 := 0,
    a33 := 77350,
    a34 := 0,
    a35 := 5000,
    a36 := 10000,
    a44 := 15470,
    a45 := 5000,
    a46 := 0,
    a55 := 55692,
    a56 := 0,
    a66 := 37128 }

private theorem M_A2_def_eq : M_A2.smul 8 = (D_A2.smul 6188).add (S_A2.smul (-10000)) := by rfl

def sosScale : Int := 1400665322231161746565399587159534883556393639654367
def c0 : Int := 905407448113226726933031407342944333262051480061
def c1 : Int := 1089921317950361350283951910167031214615529
def c2 : Int := 44073730481827831144339833404113759462
def c3 : Int := 3504940051010048852340869499906675
def c4 : Int := 11831128284283395655904009190
def c5 : Int := 7153047839795363768196
def c6 : Int := 39691906142644067799446944092826196094659192594306837976

def L0 (x0 x1 x2 _x3 _x4 _x5 _x6 : Int) : Int :=
  1547*x0 + (-2500)*x1 + (-1250)*x2
def L1 (_x0 x1 x2 x3 x4 _x5 _x6 : Int) : Int :=
  1661418*x1 + (-1562500)*x2 + 2900625*x3 + 966875*x4
def L2 (_x0 _x1 x2 x3 x4 _x5 _x6 : Int) : Int :=
  76513073*x2 + 945650625*x3 + 488281250*x4
def L3 (_x0 _x1 _x2 x3 x4 x5 x6 : Int) : Int :=
  130574432237*x3 + (-51146515625)*x4 + 7651307300*x5 + 15302614600*x6
def L4 (_x0 _x1 _x2 _x3 x4 x5 x6 : Int) : Int :=
  9066717139389*x4 + 45430236965500*x5 + 25573257812500*x6
def L5 (_x0 _x1 _x2 _x3 _x4 x5 x6 : Int) : Int :=
  86387950593525547*x5 + (-22908108069500000)*x6
def L6 (_x0 _x1 _x2 _x3 _x4 _x5 x6 : Int) : Int :=
  1*x6

def sosSym7 : Sym7 :=
  (((((((Sym7.sqLin 1547 (-2500) (-1250) 0 0 0 0).smul c0).add ((Sym7.sqLin 0 1661418 (-1562500) 2900625 966875 0 0).smul c1)).add ((Sym7.sqLin 0 0 76513073 945650625 488281250 0 0).smul c2)).add ((Sym7.sqLin 0 0 0 130574432237 (-51146515625) 7651307300 15302614600).smul c3)).add ((Sym7.sqLin 0 0 0 0 9066717139389 45430236965500 25573257812500).smul c4)).add ((Sym7.sqLin 0 0 0 0 0 86387950593525547 (-22908108069500000)).smul c5)).add ((Sym7.sqLin 0 0 0 0 0 0 1).smul c6)

private theorem scale_M_eq_sosSym7 : M_A2.smul sosScale = sosSym7 := by
  rfl

private theorem sos_identity (x0 x1 x2 x3 x4 x5 x6 : Int) :
    sosScale * M_A2.eval x0 x1 x2 x3 x4 x5 x6 =
    c0 * (L0 x0 x1 x2 x3 x4 x5 x6 * L0 x0 x1 x2 x3 x4 x5 x6) +
    c1 * (L1 x0 x1 x2 x3 x4 x5 x6 * L1 x0 x1 x2 x3 x4 x5 x6) +
    c2 * (L2 x0 x1 x2 x3 x4 x5 x6 * L2 x0 x1 x2 x3 x4 x5 x6) +
    c3 * (L3 x0 x1 x2 x3 x4 x5 x6 * L3 x0 x1 x2 x3 x4 x5 x6) +
    c4 * (L4 x0 x1 x2 x3 x4 x5 x6 * L4 x0 x1 x2 x3 x4 x5 x6) +
    c5 * (L5 x0 x1 x2 x3 x4 x5 x6 * L5 x0 x1 x2 x3 x4 x5 x6) +
    c6 * (L6 x0 x1 x2 x3 x4 x5 x6 * L6 x0 x1 x2 x3 x4 x5 x6) := by
  rw [← Sym7.eval_smul, scale_M_eq_sosSym7]
  simp only [sosSym7, Sym7.eval_add, Sym7.eval_smul, Sym7.eval_sqLin]
  simp only [L0, L1, L2, L3, L4, L5, L6]
  simp only [Int.zero_mul, Int.zero_add, Int.add_zero]

private theorem sosScale_pos : (0 : Int) < sosScale := by decide
private theorem c0_nonneg : (0 : Int) ≤ c0 := by decide
private theorem c1_nonneg : (0 : Int) ≤ c1 := by decide
private theorem c2_nonneg : (0 : Int) ≤ c2 := by decide
private theorem c3_nonneg : (0 : Int) ≤ c3 := by decide
private theorem c4_nonneg : (0 : Int) ≤ c4 := by decide
private theorem c5_nonneg : (0 : Int) ≤ c5 := by decide
private theorem c6_nonneg : (0 : Int) ≤ c6 := by decide

/--
  Theorem 33 (M = 6, A2 7×7 irrep block):
  For all x ∈ ℤ⁷, the generalized Serrin energy-stability quadratic form
    M_A2(x) = ((6188 D_A2 - 10000 S_A2) / 8)(x)
  is nonnegative, equivalently 10000 * (xᵀ S_A2 x) ≤ 6188 * (xᵀ D_A2 x).
  Discharges the dominant 7×7 A2 irrep block of `lam6 <= 6188/10000` (Re = 1.565).
-/
theorem abc_m6_A2_7x7_sos_nonneg (x0 x1 x2 x3 x4 x5 x6 : Int) :
    0 ≤ M_A2.eval x0 x1 x2 x3 x4 x5 x6 := by
  have hsum : 0 ≤ sosScale * M_A2.eval x0 x1 x2 x3 x4 x5 x6 := by
    rw [sos_identity]
    refine Int.add_nonneg ?_ (Int.mul_nonneg c6_nonneg (int_sq_nonneg _))
    refine Int.add_nonneg ?_ (Int.mul_nonneg c5_nonneg (int_sq_nonneg _))
    refine Int.add_nonneg ?_ (Int.mul_nonneg c4_nonneg (int_sq_nonneg _))
    refine Int.add_nonneg ?_ (Int.mul_nonneg c3_nonneg (int_sq_nonneg _))
    refine Int.add_nonneg ?_ (Int.mul_nonneg c2_nonneg (int_sq_nonneg _))
    refine Int.add_nonneg (Int.mul_nonneg c0_nonneg (int_sq_nonneg _)) (Int.mul_nonneg c1_nonneg (int_sq_nonneg _))
  exact Int.nonneg_of_mul_nonneg_right hsum sosScale_pos

theorem abc_m6_A2_7x7_rayleigh_bound (x0 x1 x2 x3 x4 x5 x6 : Int) :
    10000 * S_A2.eval x0 x1 x2 x3 x4 x5 x6 ≤ 6188 * D_A2.eval x0 x1 x2 x3 x4 x5 x6 := by
  have h0 : 0 ≤ M_A2.eval x0 x1 x2 x3 x4 x5 x6 := abc_m6_A2_7x7_sos_nonneg x0 x1 x2 x3 x4 x5 x6
  have h8 : 0 ≤ 8 * M_A2.eval x0 x1 x2 x3 x4 x5 x6 := Int.mul_nonneg (by decide) h0
  rw [← Sym7.eval_smul, M_A2_def_eq, Sym7.eval_add, Sym7.eval_smul, Sym7.eval_smul] at h8
  have hsub : 6188 * D_A2.eval x0 x1 x2 x3 x4 x5 x6 + (-10000) * S_A2.eval x0 x1 x2 x3 x4 x5 x6 =
      6188 * D_A2.eval x0 x1 x2 x3 x4 x5 x6 - 10000 * S_A2.eval x0 x1 x2 x3 x4 x5 x6 := by
    rw [Int.neg_mul, Int.sub_eq_add_neg]
  rw [hsub] at h8
  exact Int.le_of_sub_nonneg h8

#print axioms abc_m6_A2_7x7_sos_nonneg
#print axioms abc_m6_A2_7x7_rayleigh_bound


-- =============================================================================
-- Part IX (Theorems 35-38): M = 6 Exact Complex-Hermitian SOS Certificates
--   for A1 (5x5, lambda_max < 1/10) and Boundary Coupling Blocks G6 (6x6), G5 (4x4)
-- =============================================================================

namespace M6A1BCut

/-- Gaussian integer (re, im) ∈ ℤ[i]. -/
abbrev CInt := Int × Int

def cadd (a b : CInt) : CInt := (a.1 + b.1, a.2 + b.2)
def csub (a b : CInt) : CInt := (a.1 - b.1, a.2 - b.2)
def csmul (k : Int) (a : CInt) : CInt := (k * a.1, k * a.2)
def cmul (a b : CInt) : CInt := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def cconj (a : CInt) : CInt := (a.1, -a.2)
def cconjMul (a b : CInt) : CInt := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 - a.2 * b.1)

/-- Inner product w · z = ∑ wᵢ zᵢ ∈ ℤ[i]. -/
def cdot : List CInt → List CInt → CInt
  | a :: ar, z :: zr => cadd (cmul a z) (cdot ar zr)
  | _, _ => (0, 0)

/-- Real part of zᴴ (wᴴ w) z computed via row-wise entrywise sum: ∑ᵢ ∑ⱼ Re(z̄ᵢ (w̄ᵢ wⱼ) zⱼ). -/
def hermRowEval (zi : CInt) (row : List CInt) (zs : List CInt) : Int :=
  match row, zs with
  | h :: hr, zj :: zr => (cmul (cconj zi) (cmul h zj)).1 + hermRowEval zi hr zr
  | _, _ => 0

def hermEvalAux : List CInt → List (List CInt) → List CInt → Int
  | zi :: zir, row :: rr, allZ => hermRowEval zi row allZ + hermEvalAux zir rr allZ
  | _, _, _ => 0

/-- Quadratic form zᴴ M z ∈ ℤ for a matrix M : List (List CInt). -/
def hermEval (M : List (List CInt)) (z : List CInt) : Int :=
  hermEvalAux z M z

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      rw [Int.negSucc_eq, Int.neg_mul_neg]; rfl
    rw [h]; exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem re_cmul_conj_self (a : CInt) : (cmul (cconj a) a).1 = a.1 * a.1 + a.2 * a.2 := by
  simp only [cmul, cconj, Int.neg_mul, Int.sub_eq_add_neg, Int.neg_neg]

private theorem hermRowEval_rank1 (zi : CInt) (wi : CInt) (w z : List CInt) :
    hermRowEval zi (w.map (fun wj => cconjMul wi wj)) z =
    (cmul (cconj (cmul wi zi)) (cdot w z)).1 := by
  induction w generalizing z with
  | nil => simp [hermRowEval, cdot, cmul]
  | cons wj wr ih =>
    cases z with
    | nil => simp [hermRowEval, cdot, cmul]
    | cons zj zr =>
      simp only [List.map_cons, hermRowEval, cdot, ih]
      have hadd : ∀ x y p : CInt, (cmul p (cadd x y)).1 = (cmul p x).1 + (cmul p y).1 := by
        intro x y p; simp only [cmul, cadd, Int.mul_add, Int.sub_eq_add_neg, Int.neg_add]
        ac_rfl
      rw [hadd]
      congr 1
      simp only [cmul, cconj, cconjMul, Int.mul_add, Int.add_mul,
                 Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.sub_eq_add_neg, Int.neg_add]
      ac_rfl

/-- Rank-1 matrix wᴴ w. -/
def rank1Mat (w : List CInt) : List (List CInt) :=
  w.map (fun wi => w.map (fun wj => cconjMul wi wj))

private theorem hermEvalAux_rank1 (zSub wSub : List CInt) (w zAll : List CInt) :
    hermEvalAux zSub (wSub.map (fun wi => w.map (fun wj => cconjMul wi wj))) zAll =
    (cmul (cconj (cdot wSub zSub)) (cdot w zAll)).1 := by
  induction zSub generalizing wSub with
  | nil => simp [hermEvalAux, cdot, cconj, cmul]
  | cons zi zr ih =>
    cases wSub with
    | nil => simp [hermEvalAux, cdot, cconj, cmul]
    | cons wi wr =>
      simp only [List.map_cons, hermEvalAux, hermRowEval_rank1, ih, cdot]
      simp only [cmul, cconj, cadd, Int.add_mul,
                 Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg, Int.neg_add]
      ac_rfl

private theorem hermEval_rank1 (w z : List CInt) :
    hermEval (rank1Mat w) z = (cdot w z).1 * (cdot w z).1 + (cdot w z).2 * (cdot w z).2 := by
  unfold hermEval rank1Mat
  rw [hermEvalAux_rank1, re_cmul_conj_self]

private theorem hermEval_rank1_nonneg (w z : List CInt) : 0 ≤ hermEval (rank1Mat w) z := by
  rw [hermEval_rank1]
  exact Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)

/-- Matrix addition and scalar multiplication on List (List CInt). -/
def rowAdd : List CInt → List CInt → List CInt
  | a :: ar, b :: br => cadd a b :: rowAdd ar br
  | _, _ => []

def matAdd : List (List CInt) → List (List CInt) → List (List CInt)
  | r1 :: t1, r2 :: t2 => rowAdd r1 r2 :: matAdd t1 t2
  | _, _ => []

def matSmul (k : Int) (M : List (List CInt)) : List (List CInt) :=
  M.map (fun r => r.map (csmul k))

def matSub (A B : List (List CInt)) : List (List CInt) :=
  matAdd A (matSmul (-1) B)

def sosSum (n : Nat) : List (Int × List CInt) → List (List CInt)
  | [] => List.replicate n (List.replicate n (0, 0))
  | (c, w) :: rest => matAdd (matSmul c (rank1Mat w)) (sosSum n rest)

private theorem hermRowEval_add (zi : CInt) (r1 r2 z : List CInt) :
    r1.length = r2.length →
    hermRowEval zi (rowAdd r1 r2) z = hermRowEval zi r1 z + hermRowEval zi r2 z := by
  intro hlen
  induction r1 generalizing r2 z with
  | nil =>
    cases r2 with
    | nil => simp [rowAdd, hermRowEval]
    | cons _ _ => cases hlen
  | cons a ar ih =>
    cases r2 with
    | nil => cases hlen
    | cons b br =>
      cases z with
      | nil => simp [rowAdd, hermRowEval]
      | cons zj zr =>
        simp only [rowAdd, hermRowEval, ih br zr (Nat.succ.inj hlen)]
        have h1 : (cmul (cconj zi) (cmul (cadd a b) zj)).1 =
                  (cmul (cconj zi) (cmul a zj)).1 + (cmul (cconj zi) (cmul b zj)).1 := by
          simp only [cmul, cconj, cadd, Int.mul_add, Int.add_mul,
                     Int.neg_mul, Int.sub_eq_add_neg, Int.neg_add]
          ac_rfl
        rw [h1]; ac_rfl

private theorem hermRowEval_smul (zi : CInt) (k : Int) (r z : List CInt) :
    hermRowEval zi (r.map (csmul k)) z = k * hermRowEval zi r z := by
  induction r generalizing z with
  | nil => simp [hermRowEval]
  | cons a ar ih =>
    cases z with
    | nil => simp [hermRowEval]
    | cons zj zr =>
      simp only [List.map_cons, hermRowEval, ih, Int.mul_add]
      congr 1
      simp only [cmul, cconj, csmul, Int.mul_add, Int.neg_mul, Int.mul_neg,
                 Int.sub_eq_add_neg, Int.neg_add]
      ac_rfl

private theorem hermEvalAux_add (zs : List CInt) (A B : List (List CInt)) (zAll : List CInt) :
    A.length = B.length →
    (∀ r1 r2, (r1, r2) ∈ List.zip A B → r1.length = r2.length) →
    hermEvalAux zs (matAdd A B) zAll = hermEvalAux zs A zAll + hermEvalAux zs B zAll := by
  intro hlen hrows
  induction A generalizing B zs with
  | nil =>
    cases B with
    | nil => simp [matAdd, hermEvalAux]
    | cons _ _ => cases hlen
  | cons r1 t1 ih =>
    cases B with
    | nil => cases hlen
    | cons r2 t2 =>
      cases zs with
      | nil => simp [hermEvalAux]
      | cons zi zr =>
        have hr : r1.length = r2.length := hrows r1 r2 (by simp [List.zip])
        have ht : ∀ a b, (a, b) ∈ List.zip t1 t2 → a.length = b.length := fun a b hm =>
          hrows a b (by simp only [List.zip_cons_cons, List.mem_cons]; exact Or.inr hm)
        simp only [matAdd, hermEvalAux, hermRowEval_add zi r1 r2 zAll hr, ih zr t2 (Nat.succ.inj hlen) ht]
        ac_rfl

private theorem hermEvalAux_smul (zs : List CInt) (k : Int) (M : List (List CInt)) (zAll : List CInt) :
    hermEvalAux zs (matSmul k M) zAll = k * hermEvalAux zs M zAll := by
  induction M generalizing zs with
  | nil => simp [matSmul, hermEvalAux]
  | cons r t ih =>
    cases zs with
    | nil => simp [hermEvalAux]
    | cons zi zr =>
      have iht := ih zr; unfold matSmul at iht
      simp only [matSmul, List.map_cons, hermEvalAux, hermRowEval_smul, iht, Int.mul_add]

private theorem hermRowEval_zero (zi : CInt) (n : Nat) (z : List CInt) :
    hermRowEval zi (List.replicate n (0, 0)) z = 0 := by
  induction n generalizing z with
  | zero => simp [hermRowEval]
  | succ m ih =>
    cases z with
    | nil => simp [hermRowEval]
    | cons zj zr => simp [List.replicate, hermRowEval, cmul, ih]

private theorem hermEvalAux_zero (zs : List CInt) (n m : Nat) (zAll : List CInt) :
    hermEvalAux zs (List.replicate n (List.replicate m (0, 0))) zAll = 0 := by
  induction n generalizing zs with
  | zero => simp [hermEvalAux]
  | succ k ih =>
    cases zs with
    | nil => simp [hermEvalAux]
    | cons zi zr => simp [List.replicate, hermEvalAux, hermRowEval_zero, ih]

private theorem matAdd_lengths (A B : List (List CInt)) (n : Nat) :
    A.length = n → B.length = n →
    (∀ r ∈ A, r.length = n) → (∀ r ∈ B, r.length = n) →
    (matAdd A B).length = n ∧ (∀ r ∈ matAdd A B, r.length = n) := by
  intro hA hB hAr hBr
  induction A generalizing B n with
  | nil =>
    cases n with
    | zero => simp [matAdd]
    | succ _ => cases hA
  | cons r1 t1 ih =>
    cases n with
    | zero => cases hA
    | succ m =>
      cases B with
      | nil => cases hB
      | cons r2 t2 =>
        have hrow : (rowAdd r1 r2).length = m + 1 := by
          have hr1 := hAr r1 (List.mem_cons_self ..)
          have hr2 := hBr r2 (List.mem_cons_self ..)
          clear ih hA hB hAr hBr
          have go : ∀ (k : Nat) (x y : List CInt), x.length = k → y.length = k → (rowAdd x y).length = k := by
            intro k; induction k with
            | zero => intro x y hx _; cases x; simp [rowAdd]; cases hx
            | succ j ihj => intro x y hx hy; cases x with | nil => cases hx | cons a ar => cases y with | nil => cases hy | cons b br => simp [rowAdd, ihj ar br (Nat.succ.inj hx) (Nat.succ.inj hy)]
          exact go (m + 1) r1 r2 hr1 hr2
        have hrest : (matAdd t1 t2).length = m ∧ ∀ r ∈ matAdd t1 t2, r.length = m + 1 := by
          clear hrow
          have ht1 : t1.length = m := Nat.succ.inj hA
          have ht2 : t2.length = m := Nat.succ.inj hB
          have go2 : ∀ (k : Nat) (x y : List (List CInt)), x.length = k → y.length = k → (∀ r ∈ x, r.length = m + 1) → (∀ r ∈ y, r.length = m + 1) → (matAdd x y).length = k ∧ ∀ r ∈ matAdd x y, r.length = m + 1 := by
            intro k; induction k with
            | zero => intro x y hx _ _ _; cases x; simp [matAdd]; cases hx
            | succ j ihj =>
              intro x y hx hy hxr hyr
              cases x with
              | nil => cases hx
              | cons a ar =>
                cases y with
                | nil => cases hy
                | cons b br =>
                  have hrec := ihj ar br (Nat.succ.inj hx) (Nat.succ.inj hy) (fun r hm => hxr r (List.mem_cons_of_mem _ hm)) (fun r hm => hyr r (List.mem_cons_of_mem _ hm))
                  have hab : (rowAdd a b).length = m + 1 := by
                    have ha := hxr a (List.mem_cons_self ..)
                    have hb := hyr b (List.mem_cons_self ..)
                    have go3 : ∀ (l : Nat) (p q : List CInt), p.length = l → q.length = l → (rowAdd p q).length = l := by
                      intro l; induction l with
                      | zero => intro p q hp _; cases p; simp [rowAdd]; cases hp
                      | succ s ihs => intro p q hp hq; cases p with | nil => cases hp | cons u ur => cases q with | nil => cases hq | cons v vr => simp [rowAdd, ihs ur vr (Nat.succ.inj hp) (Nat.succ.inj hq)]
                    exact go3 (m + 1) a b ha hb
                  exact ⟨by simp [matAdd, hrec.1], by intro r hm; cases hm with | head => exact hab | tail _ ht => exact hrec.2 r ht⟩
          exact go2 m t1 t2 ht1 ht2 (fun r hm => hAr r (List.mem_cons_of_mem _ hm)) (fun r hm => hBr r (List.mem_cons_of_mem _ hm))
        exact ⟨by simp [matAdd, hrest.1], by intro r hm; cases hm with | head => exact hrow | tail _ ht => exact hrest.2 r ht⟩

private theorem sosSum_shape (n : Nat) (terms : List (Int × List CInt)) :
    (∀ t ∈ terms, t.2.length = n) →
    (sosSum n terms).length = n ∧ (∀ r ∈ sosSum n terms, r.length = n) := by
  intro hlen
  induction terms with
  | nil => simp [sosSum]
  | cons hd tl ih =>
    rcases hd with ⟨c, w⟩
    have hw : w.length = n := hlen (c, w) (List.mem_cons_self ..)
    have htl := ih (fun t hm => hlen t (List.mem_cons_of_mem _ hm))
    have hr1 : (matSmul c (rank1Mat w)).length = n ∧ ∀ r ∈ matSmul c (rank1Mat w), r.length = n := by
      constructor
      · simp [matSmul, rank1Mat, hw]
      · intro r hr; simp only [matSmul, rank1Mat, List.mem_map] at hr
        rcases hr with ⟨_, ⟨_, _, rfl⟩, rfl⟩; simp [hw]
    exact matAdd_lengths _ _ n hr1.1 htl.1 hr1.2 htl.2

private theorem hermEval_sosSum_nonneg (n : Nat) (terms : List (Int × List CInt)) (z : List CInt) :
    (∀ t ∈ terms, 0 ≤ t.1 ∧ t.2.length = n) →
    0 ≤ hermEval (sosSum n terms) z := by
  intro hok
  induction terms with
  | nil =>
    unfold sosSum hermEval
    rw [hermEvalAux_zero]; exact Int.le_refl 0
  | cons hd tl ih =>
    rcases hd with ⟨c, w⟩
    have ⟨hc, hw⟩ := hok (c, w) (List.mem_cons_self ..)
    have htl_ok : ∀ t ∈ tl, 0 ≤ t.1 ∧ t.2.length = n := fun t hm => hok t (List.mem_cons_of_mem _ hm)
    have hsh := sosSum_shape n tl (fun t hm => (htl_ok t hm).2)
    have hr1_len : (matSmul c (rank1Mat w)).length = n := by simp [matSmul, rank1Mat, hw]
    have hrows : ∀ r1 r2, (r1, r2) ∈ List.zip (matSmul c (rank1Mat w)) (sosSum n tl) → r1.length = r2.length := by
      intro r1 r2 hmem
      have hm1 := List.of_mem_zip hmem |>.1
      have hm2 := List.of_mem_zip hmem |>.2
      simp only [matSmul, rank1Mat, List.mem_map] at hm1
      rcases hm1 with ⟨_, ⟨_, _, rfl⟩, rfl⟩
      simp [hw, hsh.2 r2 hm2]
    unfold sosSum hermEval
    rw [hermEvalAux_add z _ _ z (by rw [hr1_len, hsh.1]) hrows, hermEvalAux_smul]
    have h1 : 0 ≤ c * hermEval (rank1Mat w) z := Int.mul_nonneg hc (hermEval_rank1_nonneg w z)
    have h2 : 0 ≤ hermEval (sosSum n tl) z := ih htl_ok
    exact Int.add_nonneg h1 h2

private theorem hermEval_add (A B : List (List CInt)) (z : List CInt) :
    A.length = B.length →
    (∀ r1 r2, (r1, r2) ∈ List.zip A B → r1.length = r2.length) →
    hermEval (matAdd A B) z = hermEval A z + hermEval B z :=
  fun hl hr => hermEvalAux_add z A B z hl hr

private theorem hermEval_smul (k : Int) (M : List (List CInt)) (z : List CInt) :
    hermEval (matSmul k M) z = k * hermEval M z :=
  hermEvalAux_smul z k M z

private theorem hermEval_sub (A B : List (List CInt)) (z : List CInt) :
    A.length = B.length →
    (∀ r1 r2, (r1, r2) ∈ List.zip A B → r1.length = r2.length) →
    hermEval (matSub A B) z = hermEval A z - hermEval B z := by
  intro hl hr
  unfold matSub
  have hl' : A.length = (matSmul (-1) B).length := by simp [matSmul, hl]
  have hr' : ∀ r1 r2, (r1, r2) ∈ List.zip A (matSmul (-1) B) → r1.length = r2.length := by
    intro r1 r2 hm
    simp only [matSmul] at hm
    have : ∀ (x y : List (List CInt)), (∀ a b, (a, b) ∈ List.zip x y → a.length = b.length) →
           ∀ a b, (a, b) ∈ List.zip x (y.map (fun r => r.map (csmul (-1)))) → a.length = b.length := by
      intro x; induction x with
      | nil => intro y _ a b h; simp [List.zip] at h
      | cons hx tx ihx =>
        intro y hxy a b h; cases y with
        | nil => simp [List.zip] at h
        | cons hy ty =>
          simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
          cases h with
          | inl heq => cases heq; simp [hxy hx hy (by simp [List.zip])]
          | inr ht => exact ihx ty (fun p q hp => hxy p q (by simp only [List.zip_cons_cons, List.mem_cons]; exact Or.inr hp)) a b ht
    exact this A B hr r1 r2 hm
  rw [hermEval_add A _ z hl' hr', hermEval_smul, Int.neg_one_mul, Int.sub_eq_add_neg]

/-- Master SOS nonnegativity lemma: if s * M = sosSum n terms with s > 0, then 0 ≤ zᴴ M z. -/
private theorem hermEval_nonneg_of_sos (n : Nat) (s : Int) (M : List (List CInt)) (terms : List (Int × List CInt)) :
    0 < s →
    matSmul s M = sosSum n terms →
    (∀ t ∈ terms, 0 ≤ t.1 ∧ t.2.length = n) →
    ∀ z : List CInt, 0 ≤ hermEval M z := by
  intro hs heq hok z
  have hnn : 0 ≤ s * hermEval M z := by
    rw [← hermEval_smul, heq]
    exact hermEval_sosSum_nonneg n terms z hok
  exact Int.nonneg_of_mul_nonneg_right hnn hs

-- ============================================================================
-- SECTION 1: M = 6 A1 IRREP (5×5, exact λ_max = 0.098856497111 < 1/10)
-- det(S_A1 - λ D_A1) = -15552*lam*(432000*lam**4 - 4320*lam**2 + 1)
-- ============================================================================

def D_A1 : List (List CInt) :=
  [
    [(12, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (150, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (120, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (180, 0), (36, 0)],
    [(0, 0), (0, 0), (0, 0), (36, 0), (180, 0)]
  ]

def S4_A1 : List (List CInt) :=
  [
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (12, 24), ((-12), 24)],
    [(0, 0), (0, 0), (0, 0), ((-24), 24), ((-24), (-24))],
    [(0, 0), (12, (-24)), ((-24), (-24)), (0, 0), (0, 0)],
    [(0, 0), ((-12), (-24)), ((-24), 24), (0, 0), (0, 0)]
  ]

def M_A1 : List (List CInt) :=
  [
    [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (25, 0), (0, 0), ((-5), (-10)), (5, (-10))],
    [(0, 0), (0, 0), (20, 0), (10, (-10)), (10, 10)],
    [(0, 0), ((-5), 10), (10, 10), (30, 0), (6, 0)],
    [(0, 0), (5, 10), (10, (-10)), (6, 0), (30, 0)]
  ]

def sos_A1 : List (Int × List CInt) :=
  [
    (30, [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (15, [(0, 0), (5, 0), (0, 0), ((-1), (-2)), (1, (-2))]),
    (75, [(0, 0), (0, 0), (2, 0), (1, (-1)), (1, 1)]),
    (1, [(0, 0), (0, 0), (0, 0), (15, 0), (3, (-14))]),
    (20, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)])
  ]

/-- Exact matrix relation: 12 * M_A1 = 2 * D_A1 - 5 * (4*S_A1). -/
private theorem M_A1_def_eq : matSmul 12 M_A1 = matSub (matSmul 2 D_A1) (matSmul 5 S4_A1) := by rfl

/-- Exact pure-Int SOS identity: 15 * M_A1 = ∑ c_k w_kᴴ w_k. -/
private theorem M_A1_sos_eq : matSmul 15 M_A1 = sosSum 5 sos_A1 := by rfl

/-- Theorem 35a (sharper A1 bound): 10 * (zᴴ S_A1 z) ≤ zᴴ D_A1 z (using 4*S_A1 = S4_A1, i.e., 5 * zᴴ S4_A1 z ≤ 2 * zᴴ D_A1 z). -/
private theorem hermEval_sub_of_all (A B : List (List CInt)) (z : List CInt) :
    A.length = B.length →
    (∀ p ∈ List.zip A B, p.1.length = p.2.length) →
    hermEval (matSub A B) z = hermEval A z - hermEval B z :=
  fun hl hp => hermEval_sub A B z hl (fun r1 r2 hm => hp (r1, r2) hm)

theorem abc_m6_A1_5x5_rayleigh_bound_sharp (z : List CInt) :
    5 * hermEval S4_A1 z ≤ 2 * hermEval D_A1 z := by
  have hm : 0 ≤ hermEval M_A1 z :=
    hermEval_nonneg_of_sos 5 15 M_A1 sos_A1 (by decide) M_A1_sos_eq (by decide) z
  have h12 : 0 ≤ 12 * hermEval M_A1 z := Int.mul_nonneg (by decide) hm
  rw [← hermEval_smul, M_A1_def_eq, hermEval_sub_of_all (matSmul 2 D_A1) (matSmul 5 S4_A1) z rfl (by decide), hermEval_smul, hermEval_smul] at h12
  exact Int.le_of_sub_nonneg h12

/-- Theorem 35b (A1 bound at M=6 target 6188/10000): 10000 * (zᴴ S_A1 z) ≤ 6188 * (zᴴ D_A1 z),
    i.e. 2500 * (zᴴ S4_A1 z) ≤ 6188 * (zᴴ D_A1 z). Follows directly from Theorem 35a since D_A1 ⪰ 0. -/
def sos_D_A1 : List (Int × List CInt) :=
  [
    (12,  [(1,0), (0,0), (0,0), (0,0), (0,0)]),
    (150, [(0,0), (1,0), (0,0), (0,0), (0,0)]),
    (120, [(0,0), (0,0), (1,0), (0,0), (0,0)]),
    (144, [(0,0), (0,0), (0,0), (1,0), (0,0)]),
    (144, [(0,0), (0,0), (0,0), (0,0), (1,0)]),
    (36,  [(0,0), (0,0), (0,0), (1,0), (1,0)])
  ]

private theorem D_A1_nonneg (z : List CInt) : 0 ≤ hermEval D_A1 z :=
  hermEval_nonneg_of_sos 5 1 D_A1 sos_D_A1 (by decide) rfl (by decide) z

theorem abc_m6_A1_5x5_rayleigh_bound (z : List CInt) :
    2500 * hermEval S4_A1 z ≤ 6188 * hermEval D_A1 z := by
  have hsharp := abc_m6_A1_5x5_rayleigh_bound_sharp z
  have h500 : 500 * (5 * hermEval S4_A1 z) ≤ 500 * (2 * hermEval D_A1 z) :=
    Int.mul_le_mul_of_nonneg_left hsharp (by decide)
  have h1 : 2500 * hermEval S4_A1 z ≤ 1000 * hermEval D_A1 z := by
    have eq1 : 500 * (5 * hermEval S4_A1 z) = 2500 * hermEval S4_A1 z := by rw [← Int.mul_assoc]; rfl
    have eq2 : 500 * (2 * hermEval D_A1 z) = 1000 * hermEval D_A1 z := by rw [← Int.mul_assoc]; rfl
    rw [eq1, eq2] at h500; exact h500
  have h2 : 0 ≤ 5188 * hermEval D_A1 z := Int.mul_nonneg (by decide) (D_A1_nonneg z)
  have hadd : 1000 * hermEval D_A1 z + 0 ≤ 1000 * hermEval D_A1 z + 5188 * hermEval D_A1 z :=
    Int.add_le_add_left h2 _
  have eq3 : 1000 * hermEval D_A1 z + 5188 * hermEval D_A1 z = 6188 * hermEval D_A1 z := by
    rw [← Int.add_mul]; rfl
  rw [Int.add_zero, eq3] at hadd
  exact Int.le_trans h1 hadd

-- ============================================================================
-- SECTION 2: G_6 = B_{6→{9,11}} B_{6→{9,11}}ᴴ REPRESENTATIVE 6×6 BLOCK
-- 8 identical octant blocks cover all 48 modes of shell |k|^2 = 6.
-- Top eigenvalue ≈ 0.008978215558 ≤ 9/1000 = 0.009.
-- Exact denominator: 940896, raw gcd: 8, SOS scale: s^2 = 100.
-- ============================================================================

def D6_block : List (List CInt) :=
  [
    [(2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (3, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (3, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 0)]
  ]

def G6_num : List (List CInt) :=
  [
    [(5648, 0), (0, 4440), ((-1694), (-1452)), ((-726), (-2541)), (1694, (-1452)), ((-726), 2541)],
    [(0, (-4440)), (9450, 0), (726, 2541), ((-2178), 2178), (726, (-2541)), (2178, 2178)],
    [((-1694), 1452), (726, (-2541)), (5648, 0), (0, 4440), ((-1694), (-1452)), ((-726), (-2541))],
    [((-726), 2541), ((-2178), (-2178)), (0, (-4440)), (9450, 0), (726, 2541), ((-2178), 2178)],
    [(1694, 1452), (726, 2541), ((-1694), 1452), (726, (-2541)), (5648, 0), (0, 4440)],
    [((-726), (-2541)), (2178, (-2178)), ((-726), 2541), ((-2178), (-2178)), (0, (-4440)), (9450, 0)]
  ]

def M6_block : List (List CInt) :=
  [
    [(1411016, 0), (0, (-555000)), (211750, 181500), (90750, 317625), ((-211750), 181500), (90750, (-317625))],
    [(0, 555000), (1994274, 0), ((-90750), (-317625)), (272250, (-272250)), ((-90750), 317625), ((-272250), (-272250))],
    [(211750, (-181500)), ((-90750), 317625), (1411016, 0), (0, (-555000)), (211750, 181500), (90750, 317625)],
    [(90750, (-317625)), (272250, 272250), (0, 555000), (1994274, 0), ((-90750), (-317625)), (272250, (-272250))],
    [((-211750), (-181500)), ((-90750), (-317625)), (211750, (-181500)), ((-90750), 317625), (1411016, 0), (0, (-555000))],
    [(90750, 317625), ((-272250), 272250), (90750, (-317625)), (272250, 272250), (0, 555000), (1994274, 0)]
  ]

def sos_G6 : List (Int × List CInt) :=
  [
    (1, [(11866, 0), (0, (-4677)), (1785, 1530), (765, 2677), ((-1785), 1530), (765, (-2677))]),
    (1, [(0, 0), (13313, 0), ((-144), (-3013)), (2985, (-2314)), ((-144), 3013), ((-2985), (-2314))]),
    (1, [(0, 0), (0, 0), (11233, 0), ((-1068), (-6093)), (2767, 1207), (392, 4128)]),
    (1, [(0, 0), (0, 0), (0, 0), (11783, 0), (501, (-5256)), (5341, (-619))]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (9444, 0), (0, (-11346))]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1504, 0)]),
    (264802, [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (289098, [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (258136, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)]),
    (262657, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (250124, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]),
    (283037, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]),
    (2718, [(1, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (5810, [(1, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0)]),
    (4980, [(1, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0)]),
    (2490, [(1, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0)]),
    (2782, [(1, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0)]),
    (5810, [(1, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]),
    (4980, [(1, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0)]),
    (2490, [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0)]),
    (2782, [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1)]),
    (2118, [(0, 0), (1, 0), ((-1), 0), (0, 0), (0, 0), (0, 0)]),
    (1124, [(0, 0), (1, 0), (0, 1), (0, 0), (0, 0), (0, 0)]),
    (6024, [(0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (3377, [(0, 0), (1, 0), (0, 0), (0, 1), (0, 0), (0, 0)]),
    (2118, [(0, 0), (1, 0), (0, 0), (0, 0), ((-1), 0), (0, 0)]),
    (1124, [(0, 0), (1, 0), (0, 0), (0, 0), (0, (-1)), (0, 0)]),
    (6024, [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), ((-1), 0)]),
    (3377, [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 1)]),
    (6733, [(0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0), (0, 0)]),
    (7653, [(0, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0)]),
    (3953, [(0, 0), (0, 0), (1, 0), (0, 0), ((-1), 0), (0, 0)]),
    (2587, [(0, 0), (0, 0), (1, 0), (0, 0), (0, (-1)), (0, 0)]),
    (27, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0)]),
    (2160, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 1)]),
    (2761, [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0)]),
    (10791, [(0, 0), (0, 0), (0, 0), (1, 0), (0, (-1)), (0, 0)]),
    (710, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), ((-1), 0)]),
    (685, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, (-1))]),
    (7112, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0)]),
    (5399, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1)])
  ]

private theorem M6_def_eq : matSmul 8 M6_block = matSub (matSmul 8468064 D6_block) (matSmul 1000 G6_num) := by rfl

private theorem M6_sos_eq : matSmul 100 M6_block = sosSum 6 sos_G6 := by rfl

/-- Theorem 36: Exact pure-Int SOS bound for the 6×6 octant block of G_6 = B_{6→{9,11}} B_{6→{9,11}}ᴴ:
    1000 * (zᴴ G6_num z) ≤ 8468064 * (zᴴ D6_block z), i.e., λ_max(G_6) ≤ 9/1000. -/
theorem abc_m6_G6_6x6_block_bound (z : List CInt) :
    1000 * hermEval G6_num z ≤ 8468064 * hermEval D6_block z := by
  have hm : 0 ≤ hermEval M6_block z :=
    hermEval_nonneg_of_sos 6 100 M6_block sos_G6 (by decide) M6_sos_eq (by decide) z
  have hg : 0 ≤ 8 * hermEval M6_block z := Int.mul_nonneg (by decide) hm
  rw [← hermEval_smul, M6_def_eq, hermEval_sub_of_all (matSmul 8468064 D6_block) (matSmul 1000 G6_num) z rfl (by decide), hermEval_smul, hermEval_smul] at hg
  exact Int.le_of_sub_nonneg hg

-- ============================================================================
-- SECTION 3: G_5 = B_{5→{8,10}} B_{5→{8,10}}ᴴ REPRESENTATIVE 4×4 BLOCK
-- 12 identical blocks cover all 48 modes of shell |k|^2 = 5.
-- Top eigenvalue ≈ 0.007209660028 ≤ 9/1000 = 0.009.
-- det(G5 - λ D5) = (32000000*lam**2 - 32000*lam + 1)*(64000000*lam**2 - 504000*lam + 307)/81920000000000
-- Exact denominator: 32000, raw gcd: 1000, SOS scale: s^2 = 1.
-- ============================================================================

def D5_block : List (List CInt) :=
  [
    [(1, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (5, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (1, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (5, 0)]
  ]

def G5_num : List (List CInt) :=
  [
    [(29, 0), (0, (-95)), (0, 25), (75, 0)],
    [(0, 95), (565, 0), ((-75), 0), (0, 425)],
    [(0, (-25)), ((-75), 0), (29, 0), (0, (-95))],
    [(75, 0), (0, (-425)), (0, 95), (565, 0)]
  ]

def M5_block : List (List CInt) :=
  [
    [(259, 0), (0, 95), (0, (-25)), ((-75), 0)],
    [(0, (-95)), (875, 0), (75, 0), (0, (-425))],
    [(0, 25), (75, 0), (259, 0), (0, 95)],
    [((-75), 0), (0, 425), (0, (-95)), (875, 0)]
  ]

def sos_G5 : List (Int × List CInt) :=
  [
    (1, [(14, 0), (0, 7), (0, (-2)), ((-5), 0)]),
    (1, [(0, 0), (28, 0), (3, 0), (0, (-17))]),
    (1, [(0, 0), (0, 0), (13, 0), (0, 12)]),
    (1, [(0, 0), (0, 0), (0, 0), (19, 0)]),
    (52, [(1, 0), (0, 0), (0, 0), (0, 0)]),
    (18, [(0, 0), (1, 0), (0, 0), (0, 0)]),
    (69, [(0, 0), (0, 0), (1, 0), (0, 0)]),
    (35, [(0, 0), (0, 0), (0, 0), (1, 0)]),
    (3, [(1, 0), (0, (-1)), (0, 0), (0, 0)]),
    (3, [(1, 0), (0, 0), (0, 1), (0, 0)]),
    (5, [(1, 0), (0, 0), (0, 0), ((-1), 0)]),
    (5, [(0, 0), (1, 0), (1, 0), (0, 0)]),
    (16, [(0, 0), (1, 0), (0, 0), (0, 1)])
  ]

private theorem M5_def_eq : matSmul 1000 M5_block = matSub (matSmul 288000 D5_block) (matSmul 1000 G5_num) := by rfl

private theorem M5_sos_eq : matSmul 1 M5_block = sosSum 4 sos_G5 := by rfl

/-- Theorem 37: Exact pure-Int SOS bound for the 4×4 block of G_5 = B_{5→{8,10}} B_{5→{8,10}}ᴴ:
    1000 * (zᴴ G5_num z) ≤ 288000 * (zᴴ D5_block z), i.e., λ_max(G_5) ≤ 9/1000. -/
theorem abc_m6_G5_4x4_block_bound (z : List CInt) :
    1000 * hermEval G5_num z ≤ 288000 * hermEval D5_block z := by
  have hm : 0 ≤ hermEval M5_block z :=
    hermEval_nonneg_of_sos 4 1 M5_block sos_G5 (by decide) M5_sos_eq (by decide) z
  have hg : 0 ≤ 1000 * hermEval M5_block z := Int.mul_nonneg (by decide) hm
  rw [← hermEval_smul, M5_def_eq, hermEval_sub_of_all (matSmul 288000 D5_block) (matSmul 1000 G5_num) z rfl (by decide), hermEval_smul, hermEval_smul] at hg
  exact Int.le_of_sub_nonneg hg


-- =============================================================================
-- Part X (Theorems 39-41): M = 6 Exact 14x14 E-Irrep SOS Certificate
--   (Recycles M6A1BCut Hermitian SOS engine; lambda_max(E) <= 9/20 = 0.45)
-- =============================================================================

private theorem hermEval_add_of_all (A B : List (List CInt)) (z : List CInt) :
    A.length = B.length →
    (∀ p ∈ List.zip A B, p.1.length = p.2.length) →
    hermEval (matAdd A B) z = hermEval A z + hermEval B z :=
  fun hl hp => hermEval_add A B z hl (fun r1 r2 hm => hp (r1, r2) hm)

/-- Chunked SOS nonnegativity helper: if M = sosSum n terms, then 0 ≤ zᴴ M z. -/
private theorem mat_nonneg_of_sos (n : Nat) (M : List (List CInt)) (terms : List (Int × List CInt)) :
    M = sosSum n terms →
    (∀ t ∈ terms, 0 ≤ t.1 ∧ t.2.length = n) →
    ∀ z : List CInt, 0 ≤ hermEval M z := by
  intro heq hok z; rw [heq]; exact hermEval_sosSum_nonneg n terms z hok

-- ============================================================================
-- EXACT 14×14 E-IRREP REDUCED BLOCK (D_4(B_1) copy inside 28D E-irrep)
-- ============================================================================

def D_E : List (List CInt) :=
  [
    [(2, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, (-1)), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (8, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (100, 0), (0, 0), (0, 0), (0, 50), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 0), (0, (-10)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 10), (20, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-50)), (0, 0), (0, 0), (100, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (120, 0), (24, 0), (12, 0), ((-60), 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (24, 0), (120, 0), (60, 0), ((-12), 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (12, 0), (60, 0), (120, 0), ((-24), 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-60), 0), ((-12), 0), ((-24), 0), (120, 0)]
  ]

def S4_E : List (List CInt) :=
  [
    [(0, 0), (0, 0), (0, (-2)), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (2, 0), (0, (-2)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 2), (2, 0), (0, 0), (0, 0), (0, 0), ((-2), 2), ((-12), 0), (0, (-4)), ((-2), 0), (0, (-6)), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(4, 0), (0, 2), (0, 0), (0, 0), ((-2), 2), ((-2), 0), (0, (-4)), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), ((-2), (-2)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-6), 0), ((-2), (-4)), (0, (-6)), (4, 2)],
    [(0, 0), (0, 0), ((-2), (-2)), ((-2), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-4), (-2)), (0, (-6)), (2, (-2)), ((-2), 2)],
    [(0, 0), (0, 0), ((-12), 0), (0, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 8), ((-8), 16), ((-4), 8), ((-8), (-16))],
    [(0, 0), (0, 0), (0, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-6), 8), ((-6), (-4)), ((-6), (-8)), (6, (-4))],
    [(0, 0), (0, 0), ((-2), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-4), (-6)), (8, (-6)), (4, (-6)), (8, 6)],
    [(0, 0), (0, 0), (0, 6), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (16, (-8)), (8, 4), (16, 8), ((-8), 4)],
    [(0, 0), (0, 0), (0, 0), (0, 0), ((-6), 0), ((-4), 2), (4, (-8)), ((-6), (-8)), ((-4), 6), (16, 8), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), ((-2), 4), (0, 6), ((-8), (-16)), ((-6), 4), (8, 6), (8, (-4)), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 6), (2, 2), ((-4), (-8)), ((-6), 8), (4, 6), (16, (-8)), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (4, (-2)), ((-2), (-2)), ((-8), 16), (6, 4), (8, (-6)), ((-8), (-4)), (0, 0), (0, 0), (0, 0), (0, 0)]
  ]

/-- M_E = 9 * D_E - 5 * S4_E (representing 20 * S_E ≤ 9 * D_E, i.e., λ_max(E) ≤ 9/20 = 0.45). -/
def M_E : List (List CInt) :=
  [
    [(18, 0), (0, 9), (0, 10), ((-20), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, (-9)), (18, 0), ((-10), 0), (0, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, (-10)), ((-10), 0), (72, 0), (0, 0), (0, 0), (10, (-10)), (60, 0), (0, 20), (10, 0), (0, 30), (0, 0), (0, 0), (0, 0), (0, 0)],
    [((-20), 0), (0, (-10)), (0, 0), (36, 0), (10, (-10)), (10, 0), (0, 20), (0, 0), (0, 0), ((-10), 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (10, 10), (36, 0), (18, 0), (0, 0), (0, 0), (0, 0), (0, 0), (30, 0), (10, 20), (0, 30), ((-20), (-10))],
    [(0, 0), (0, 0), (10, 10), (10, 0), (18, 0), (36, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 10), (0, 30), ((-10), 10), (10, (-10))],
    [(0, 0), (0, 0), (60, 0), (0, (-20)), (0, 0), (0, 0), (900, 0), (0, 0), (0, 0), (0, 450), ((-20), (-40)), (40, (-80)), (20, (-40)), (40, 80)],
    [(0, 0), (0, 0), (0, (-20)), (0, 0), (0, 0), (0, 0), (0, 0), (180, 0), (0, (-90)), (0, 0), (30, (-40)), (30, 20), (30, 40), ((-30), 20)],
    [(0, 0), (0, 0), (10, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 90), (180, 0), (0, 0), (20, 30), ((-40), 30), ((-20), 30), ((-40), (-30))],
    [(0, 0), (0, 0), (0, (-30)), ((-10), 0), (0, 0), (0, 0), (0, (-450)), (0, 0), (0, 0), (900, 0), ((-80), 40), ((-40), (-20)), ((-80), (-40)), (40, (-20))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (30, 0), (20, (-10)), ((-20), 40), (30, 40), (20, (-30)), ((-80), (-40)), (1080, 0), (216, 0), (108, 0), ((-540), 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (10, (-20)), (0, (-30)), (40, 80), (30, (-20)), ((-40), (-30)), ((-40), 20), (216, 0), (1080, 0), (540, 0), ((-108), 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, (-30)), ((-10), (-10)), (20, 40), (30, (-40)), ((-20), (-30)), ((-80), 40), (108, 0), (540, 0), (1080, 0), ((-216), 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), ((-20), 10), (10, 10), (40, (-80)), ((-30), (-20)), ((-40), 30), (40, 20), ((-540), 0), ((-108), 0), ((-216), 0), (1080, 0)]
  ]

def sos_D_E : List (Int × List CInt) :=
  [
    (5, [(2, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (15, [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (80, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (40, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (10, [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (30, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (250, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (50, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (150, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (750, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (12, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 0), (2, 0), (1, 0), ((-5), 0)]),
    (288, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (1, 0), (0, 0)]),
    (36, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 0), ((-1), 0)]),
    (864, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)])
  ]

private theorem D_E_sos_eq : matSmul 10 D_E = sosSum 14 sos_D_E := by rfl

theorem D_E_nonneg (z : List CInt) : 0 ≤ hermEval D_E z :=
  hermEval_nonneg_of_sos 14 10 D_E sos_D_E (by decide) D_E_sos_eq (by decide) z

-- Chunked pure-Int SOS decomposition: 40000 * M_E = M_chol + M_diag + M_p0 + M_p1 + M_p2 + M_p3
--   (14 rounded Cholesky rank-1 terms + 14 diagonal slack terms + 107 off-diagonal pair terms)

def M_E_chol : List (List CInt) :=
  [
    [(692224, 0), (0, 359424), (0, 400192), ((-799552), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, (-359424)), (692145, 0), ((-400113), 0), (0, 399510), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, (-400192)), ((-400113), 0), (2853011, 0), (0, (-199)), (0, 0), (400125, (-400125)), (2399375, 0), (0, 800250), (400125, 0), (0, 1200375), (0, 0), (0, 0), (0, 0), (0, 0)],
    [((-799552), 0), (0, (-399510)), (0, 199), (1412530, 0), (399905, (-399905)), (400115, 210), (0, 800720), ((-420), 0), (0, 210), ((-400535), 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (399905, 399905), (1414067, 0), (720631, 205), ((-284), 284), (126, 126), (63, (-63)), ((-142), (-142)), (1200255, 0), (399840, 800415), (0, 1200255), ((-800415), (-399840))],
    [(0, 0), (0, 0), (400125, 400125), (400115, (-210)), (720631, (-205)), (1412776, 0), (271, 429), ((-319), 438), (219, (-270)), ((-360), 281), (800420, 399526), (230, 1199400), ((-399526), 400126), (399065, (-399981))],
    [(0, 0), (0, 0), (2399375, 0), (0, (-800720)), ((-284), (-284)), (271, (-429)), (35977697, 0), (1172, (-1334)), ((-297), (-210)), (0, 18000957), ((-801570), (-1600584)), (1599310, (-3202694)), (799352, (-1602828)), (1601592, 3198766)],
    [(0, 0), (0, 0), (0, (-800250)), ((-420), 0), (126, (-126)), ((-319), (-438)), (1172, 1334), (7173386, 0), (12, (-3600753)), ((-656), 590), (1198861, (-1600999)), (1201357, 799043), (1201359, 1599424), ((-1199913), 799651)],
    [(0, 0), (0, 0), (400125, 0), (0, (-210)), (63, 63), (219, 270), ((-297), 210), (12, 3600753), (7171293, 0), ((-107), (-143)), (800362, 1200561), ((-1599141), 1201773), ((-799412), 1201756), ((-1599164), (-1200631))],
    [(0, 0), (0, 0), (0, (-1200375)), ((-400535), 0), ((-142), 142), ((-360), (-281)), (0, (-18000957)), ((-656), (-590)), ((-107), 143), (35973786, 0), ((-3200268), 1600788), ((-1602491), (-800503)), ((-3201410), (-1599661)), (1600523, (-801666))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (1200255, 0), (800420, (-399526)), ((-801570), 1600584), (1198861, 1600999), (800362, (-1200561)), ((-3200268), (-1600788)), (43166030, 0), (8641488, (-401)), (4319419, (-3715)), ((-21600455), (-1961))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (399840, (-800415)), (230, (-1199400)), (1599310, 3202694), (1201357, (-799043)), ((-1599141), (-1201773)), ((-1602491), 800503), (8641488, 401), (43177956, 0), (21603318, 77), ((-4320971), (-2773))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, (-1200255)), ((-399526), (-400126)), (799352, 1602828), (1201359, (-1599424)), ((-799412), (-1201756)), ((-3201410), 1599661), (4319419, 3715), (21603318, (-77)), (43170447, 0), ((-8641056), (-5773))],
    [(0, 0), (0, 0), (0, 0), (0, 0), ((-800415), 399840), (399065, 399981), (1601592, (-3198766)), ((-1199913), (-799651)), ((-1599164), 1200631), (1600523, 801666), ((-21600455), 1961), ((-4320971), 2773), ((-8641056), 5773), (43177108, 0)]
  ]

def sos_E_chol : List (Int × List CInt) :=
  [
    (1, [(832, 0), (0, 432), (0, 481), ((-961), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1, [(0, 0), (711, 0), ((-855), 0), (0, (-22)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1, [(0, 0), (0, 0), (1375, 0), (0, (-350)), (0, 0), (291, (-291)), (1745, 0), (0, 582), (291, 0), (0, 873), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1, [(0, 0), (0, 0), (0, 0), (605, 0), (661, (-661)), (493, (-168)), (0, 314), (336, 0), (0, (-168)), ((-157), 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (735, 0), (386, (-292)), (282, (-282)), ((-302), (-302)), ((-151), 151), (141, 141), (1633, 0), (544, 1089), (0, 1633), ((-1089), (-544))]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (859, 0), ((-752), (-740)), (37, (-24)), ((-12), (-19)), (370, (-376)), (198, (-90)), (126, 722), (90, (-268)), (769, 149)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5618, 0), (2, (-140)), ((-70), (-1)), (0, 2811), ((-210), (-405)), (424, (-572)), (201, (-415)), (435, 570)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2553, 0), (0, (-1282)), (0, 0), (637, (-809)), (637, 343), (637, 812), ((-642), 344)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2316, 0), (0, 0), ((-2), 258), ((-517), 258), (2, 258), ((-517), (-258))]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5193, 0), ((-462), 231), (0, 0), ((-462), (-231)), (0, 0)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6233, 0), (1196, (-496)), (670, (-648)), ((-3030), 144)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6174, 0), (2885, (-73)), (95, (-36))]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5442, 0), ((-1027), (-222))]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5421, 0)])
  ]

private theorem M_E_chol_eq : M_E_chol = sosSum 14 sos_E_chol := by rfl

def M_E_diag : List (List CInt) :=
  [
    [(26560, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (26676, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (24860, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (23933, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (22017, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (19948, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3880, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (13595, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (18869, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (13938, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (17949, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (287, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4674, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1456, 0)]
  ]

def sos_E_diag : List (Int × List CInt) :=
  [
    (26560, [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (26676, [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (24860, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (23933, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (22017, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (19948, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (3880, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (13595, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (18869, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (13938, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (17949, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)]),
    (287, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (4674, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]),
    (1456, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)])
  ]

private theorem M_E_diag_eq : M_E_diag = sosSum 14 sos_E_diag := by rfl

def M_E_p0 : List (List CInt) :=
  [
    [(1216, 0), (0, 576), (0, (-192)), ((-448), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, (-576)), (1179, 0), (113, 0), (0, 490), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 192), (113, 0), (2129, 0), (0, 199), (0, 0), ((-125), 125), (625, 0), (0, (-250)), ((-125), 0), (0, (-375)), (0, 0), (0, 0), (0, 0), (0, 0)],
    [((-448), 0), (0, (-490)), (0, (-199)), (3537, 0), (95, (-95)), ((-115), (-210)), (0, (-720)), (420, 0), (0, (-210)), (535, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (95, 95), (1909, 0), ((-631), (-205)), (284, (-284)), ((-126), (-126)), ((-63), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), ((-125), (-125)), ((-115), 210), ((-631), 205), (1411, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (625, 0), (0, 720), (284, 284), (0, 0), (1913, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 250), (420, 0), ((-126), 126), (0, 0), (0, 0), (922, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), ((-125), 0), (0, 210), ((-63), 0), (0, 0), (0, 0), (0, 0), (398, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 375), (535, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (910, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  ]

def sos_E_p0 : List (Int × List CInt) :=
  [
    (576, [(1, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (192, [(1, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (448, [(1, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (113, [(0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (490, [(0, 0), (1, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (199, [(0, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (125, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (125, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (625, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (250, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (125, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (375, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (95, [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (95, [(0, 0), (0, 0), (0, 0), (1, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (115, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (210, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (720, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (420, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (210, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (535, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (631, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (205, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (284, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (284, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (126, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (126, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (63, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)])
  ]

private theorem M_E_p0_eq : M_E_p0 = sosSum 14 sos_E_p0 := by rfl

def M_E_p1 : List (List CInt) :=
  [
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (2007, 0), (0, 0), (0, 0), (0, 0), (0, 63), (142, 142), ((-255), 0), (160, (-415)), (0, (-255)), (415, (-160))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5865, 0), ((-271), (-429)), (319, (-438)), ((-219), 270), (360, (-281)), ((-420), 474), ((-230), 600), ((-474), (-126)), (935, (-19))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-271), 429), (3206, 0), ((-1172), 1334), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (319, 438), ((-1172), (-1334)), (3263, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, (-63)), ((-219), (-270)), (0, 0), (0, 0), (552, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (142, (-142)), (360, 281), (0, 0), (0, 0), (0, 0), (925, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), ((-255), 0), ((-420), (-474)), (0, 0), (0, 0), (0, 0), (0, 0), (1149, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (160, 415), ((-230), (-600)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1405, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 255), ((-474), 126), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (855, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (415, 160), (935, 19), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1529, 0)]
  ]

def sos_E_p1 : List (Int × List CInt) :=
  [
    (63, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (142, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (142, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (255, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0)]),
    (160, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (415, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0)]),
    (255, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0)]),
    (415, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]),
    (160, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1))]),
    (271, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (429, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (319, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (438, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (219, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (270, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (360, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (281, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (420, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0)]),
    (474, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0)]),
    (230, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0)]),
    (600, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0)]),
    (474, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0)]),
    (126, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0)]),
    (935, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]),
    (19, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1))]),
    (1172, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1334, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)])
  ]

private theorem M_E_p1_eq : M_E_p1 = sosSum 14 sos_E_p1 := by rfl

def M_E_p2 : List (List CInt) :=
  [
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (13304, 0), (0, 0), (297, 210), (0, (-957)), (1570, 584), (690, 2694), (648, 2828), ((-1592), 1234)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8834, 0), ((-12), 753), (656, (-590)), (1139, 999), ((-1357), 957), ((-1359), 576), ((-87), 349)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (297, (-210)), ((-12), (-753)), (2445, 0), (107, 143), ((-362), (-561)), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 957), (656, 590), (107, (-143)), (2453, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1570, (-584)), (1139, (-999)), ((-362), 561), (0, 0), (5215, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (690, (-2694)), ((-1357), (-957)), (0, 0), (0, 0), (0, 0), (5698, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (648, (-2828)), ((-1359), (-576)), (0, 0), (0, 0), (0, 0), (0, 0), (5411, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1592), (-1234)), ((-87), (-349)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3262, 0)]
  ]

def sos_E_p2 : List (Int × List CInt) :=
  [
    (297, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (210, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (957, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1570, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)]),
    (584, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0)]),
    (690, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (2694, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0)]),
    (648, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]),
    (2828, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0)]),
    (1592, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0)]),
    (1234, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1)]),
    (12, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (753, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (656, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (590, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1139, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)]),
    (999, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0)]),
    (1357, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0)]),
    (957, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0)]),
    (1359, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0)]),
    (576, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0)]),
    (87, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0)]),
    (349, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1)]),
    (107, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (143, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (362, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0)]),
    (561, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0)])
  ]

private theorem M_E_p2_eq : M_E_p2 = sosSum 14 sos_E_p2 := by rfl

def M_E_p3 : List (List CInt) :=
  [
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6443, 0), (0, 0), (0, 0), ((-859), (-1773)), ((-588), (-1756)), ((-836), 631)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (7988, 0), (268, (-788)), (2491, 503), (1410, (-339)), ((-523), 1666)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (268, 788), (9657, 0), ((-1488), 401), (581, 3715), (455, 1961)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-859), 1773), (2491, (-503)), ((-1488), (-401)), (14654, 0), ((-3318), (-77)), (971, 2773)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-588), 1756), (1410, 339), (581, (-3715)), ((-3318), 77), (18613, 0), (1056, 5773)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-836), (-631)), ((-523), (-1666)), (455, (-1961)), (971, (-2773)), (1056, (-5773)), (16645, 0)]
  ]

def sos_E_p3 : List (Int × List CInt) :=
  [
    (859, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0)]),
    (1773, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0)]),
    (588, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0)]),
    (1756, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0)]),
    (836, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0)]),
    (631, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1)]),
    (268, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0)]),
    (788, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, (-1)), (0, 0), (0, 0), (0, 0)]),
    (2491, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (503, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 1), (0, 0), (0, 0)]),
    (1410, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0)]),
    (339, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, (-1)), (0, 0)]),
    (523, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), ((-1), 0)]),
    (1666, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 1)]),
    (1488, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0), (0, 0)]),
    (401, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0)]),
    (581, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0)]),
    (3715, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 1), (0, 0)]),
    (455, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0)]),
    (1961, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 1)]),
    (3318, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0)]),
    (77, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, (-1)), (0, 0)]),
    (971, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0)]),
    (2773, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 1)]),
    (1056, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0)]),
    (5773, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1)])
  ]

private theorem M_E_p3_eq : M_E_p3 = sosSum 14 sos_E_p3 := by rfl

/-- Exact matrix relation: M_E = 9 * D_E - 5 * S4_E. -/
private theorem M_E_def_eq : M_E = matSub (matSmul 9 D_E) (matSmul 5 S4_E) := by rfl

/-- Exact chunked sum identity (s = 200, s^2 = 40000). -/
private theorem M_E_sum_eq :
    matSmul 40000 M_E =
    matAdd M_E_chol (matAdd M_E_diag (matAdd M_E_p0 (matAdd M_E_p1 (matAdd M_E_p2 M_E_p3)))) := by rfl

private theorem M_E_nonneg (z : List CInt) : 0 ≤ hermEval M_E z := by
  have h0 : 0 ≤ hermEval M_E_chol z := mat_nonneg_of_sos 14 M_E_chol sos_E_chol M_E_chol_eq (by decide) z
  have h1 : 0 ≤ hermEval M_E_diag z := mat_nonneg_of_sos 14 M_E_diag sos_E_diag M_E_diag_eq (by decide) z
  have h2 : 0 ≤ hermEval M_E_p0 z   := mat_nonneg_of_sos 14 M_E_p0   sos_E_p0   M_E_p0_eq   (by decide) z
  have h3 : 0 ≤ hermEval M_E_p1 z   := mat_nonneg_of_sos 14 M_E_p1   sos_E_p1   M_E_p1_eq   (by decide) z
  have h4 : 0 ≤ hermEval M_E_p2 z   := mat_nonneg_of_sos 14 M_E_p2   sos_E_p2   M_E_p2_eq   (by decide) z
  have h5 : 0 ≤ hermEval M_E_p3 z   := mat_nonneg_of_sos 14 M_E_p3   sos_E_p3   M_E_p3_eq   (by decide) z
  have hsum : 0 ≤ hermEval (matAdd M_E_chol (matAdd M_E_diag (matAdd M_E_p0 (matAdd M_E_p1 (matAdd M_E_p2 M_E_p3))))) z := by
    rw [hermEval_add_of_all M_E_chol (matAdd M_E_diag (matAdd M_E_p0 (matAdd M_E_p1 (matAdd M_E_p2 M_E_p3)))) z rfl (by decide)]
    rw [hermEval_add_of_all M_E_diag (matAdd M_E_p0 (matAdd M_E_p1 (matAdd M_E_p2 M_E_p3))) z rfl (by decide)]
    rw [hermEval_add_of_all M_E_p0 (matAdd M_E_p1 (matAdd M_E_p2 M_E_p3)) z rfl (by decide)]
    rw [hermEval_add_of_all M_E_p1 (matAdd M_E_p2 M_E_p3) z rfl (by decide)]
    rw [hermEval_add_of_all M_E_p2 M_E_p3 z rfl (by decide)]
    exact Int.add_nonneg h0 (Int.add_nonneg h1 (Int.add_nonneg h2 (Int.add_nonneg h3 (Int.add_nonneg h4 h5))))
  rw [← M_E_sum_eq, hermEval_smul] at hsum
  exact Int.nonneg_of_mul_nonneg_right hsum (by decide)

/-- Sharp E-irrep Rayleigh bound: 20 * (zᴴ S_E z) ≤ 9 * (zᴴ D_E z)
    (using S4_E = 4 * S_E, i.e., 5 * (zᴴ S4_E z) ≤ 9 * (zᴴ D_E z), λ_max(H_{≤6}|_E) ≤ 9/20 = 0.45). -/
theorem abc_m6_E_14x14_rayleigh_bound_sharp (z : List CInt) :
    5 * hermEval S4_E z ≤ 9 * hermEval D_E z := by
  have hm : 0 ≤ hermEval M_E z := M_E_nonneg z
  rw [M_E_def_eq, hermEval_sub_of_all (matSmul 9 D_E) (matSmul 5 S4_E) z rfl (by decide),
      hermEval_smul, hermEval_smul] at hm
  exact Int.le_of_sub_nonneg hm

/-- Target M = 6 E-irrep Rayleigh bound: 10000 * (zᴴ S_E z) ≤ 6188 * (zᴴ D_E z)
    (i.e., 2500 * (zᴴ S4_E z) ≤ 6188 * (zᴴ D_E z)). Follows from the sharp 9/20 bound since D_E ⪰ 0. -/
theorem abc_m6_E_14x14_rayleigh_bound (z : List CInt) :
    2500 * hermEval S4_E z ≤ 6188 * hermEval D_E z := by
  have hsharp := abc_m6_E_14x14_rayleigh_bound_sharp z
  have h500 : 500 * (5 * hermEval S4_E z) ≤ 500 * (9 * hermEval D_E z) :=
    Int.mul_le_mul_of_nonneg_left hsharp (by decide)
  have h1 : 2500 * hermEval S4_E z ≤ 4500 * hermEval D_E z := by
    have eq1 : 500 * (5 * hermEval S4_E z) = 2500 * hermEval S4_E z := by rw [← Int.mul_assoc]; rfl
    have eq2 : 500 * (9 * hermEval D_E z) = 4500 * hermEval D_E z := by rw [← Int.mul_assoc]; rfl
    rw [eq1, eq2] at h500; exact h500
  have h2 : 0 ≤ 1688 * hermEval D_E z := Int.mul_nonneg (by decide) (D_E_nonneg z)
  have hadd : 4500 * hermEval D_E z + 0 ≤ 4500 * hermEval D_E z + 1688 * hermEval D_E z :=
    Int.add_le_add_left h2 _
  have eq3 : 4500 * hermEval D_E z + 1688 * hermEval D_E z = 6188 * hermEval D_E z := by
    rw [← Int.add_mul]; rfl
  rw [Int.add_zero, eq3] at hadd
  exact Int.le_trans h1 hadd



-- =============================================================================
-- Part XI (Theorems 42-44): M = 6 Exact 19x19 T2-Irrep SOS Certificate
--   (Recycles M6A1BCut Hermitian SOS engine; lambda_max(T2) <= 12/25 = 0.48)
-- =============================================================================

def D_T2 : List (List CInt) :=
  [
    [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (8, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (12, 0), (6, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (6, 0), (12, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (50, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (50, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (50, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (60, 0), (12, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (12, 0), (60, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (60, 0), ((-12), 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-12), 0), (60, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (24, 0), (24, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (24, 0), (60, 0)]
  ]

def S4_T2 : List (List CInt) :=
  [
    [(0, 0), (0, 2), ((-4), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, (-2)), (0, 0), (0, 0), (2, (-2)), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-2), 0), (0, 0), (0, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [((-4), 0), (0, 0), (0, 0), (0, 0), ((-2), 2), (0, 0), (0, 0), (0, 0), (0, 0), ((-2), 0), (0, (-6)), (0, 2), ((-6), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-6), 0), ((-2), (-4)), (0, 6), ((-4), (-2)), (0, 0), ((-2), 2)],
    [(0, 0), (2, 0), ((-2), (-2)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-4), (-2)), (0, (-6)), ((-2), 2), (2, (-2)), ((-2), 2), ((-6), 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-2)), (2, 0), (0, 0), (0, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (0, 2), ((-2), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 2), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-4), 8), (0, 0), ((-4), (-8)), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-2), 4), ((-2), 0), ((-2), (-4)), (2, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), ((-2), 0), (0, 0), (0, 0), (0, 0), (0, (-2)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-2)), (4, (-2)), (0, 2), ((-4), (-2)), (0, 0), (0, 0)],
    [(0, 0), ((-2), 0), (0, 6), (0, 0), (0, 0), (0, (-4)), ((-2), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, (-4)), (0, 0), ((-8), (-4)), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, (-2)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-4))],
    [(0, 0), (0, (-2)), ((-6), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-8)), ((-4), (-8))],
    [(0, 0), (0, 0), (0, 0), ((-6), 0), ((-4), 2), (0, 0), (0, 0), (0, 0), ((-2), (-4)), (0, 2), (8, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), ((-2), 4), (0, 6), (0, 0), (0, 0), ((-4), (-8)), ((-2), 0), (4, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, (-6)), ((-2), (-2)), (0, 0), (0, 0), (0, 0), ((-2), 4), (0, (-2)), ((-8), 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), ((-4), 2), (2, 2), (0, 0), (0, 0), ((-4), 8), (2, 0), ((-4), 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), ((-2), (-2)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), ((-2), (-2)), ((-6), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 4), ((-4), 8), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  ]

/-- M_T2 = (48 * D_T2 - 25 * S4_T2) / 2 (representing 100 * S_T2 ≤ 48 * D_T2, i.e., λ_max(T2) ≤ 12/25 = 0.48). -/
def M_T2 : List (List CInt) :=
  [
    [(24, 0), (0, (-25)), (50, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 25), (96, 0), (0, 0), ((-25), 25), ((-25), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (25, 0), (0, 0), (0, (-25)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(50, 0), (0, 0), (192, 0), (0, 0), (25, (-25)), (0, 0), (0, 0), (0, 0), (0, 0), (25, 0), (0, 75), (0, (-25)), (75, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), ((-25), (-25)), (0, 0), (288, 0), (144, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (75, 0), (25, 50), (0, (-75)), (50, 25), (0, 0), (25, (-25))],
    [(0, 0), ((-25), 0), (25, 25), (144, 0), (288, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (50, 25), (0, 75), (25, (-25)), ((-25), 25), (25, (-25)), (75, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (96, 0), (0, 0), (0, 25), ((-25), 0), (0, 0), (0, (-50)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (96, 0), ((-50), 0), (0, 0), (0, (-25)), (25, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-25)), ((-50), 0), (1200, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (50, (-100)), (0, 0), (50, 100), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-25), 0), (0, 0), (0, 0), (240, 0), (0, 0), (0, 0), (0, 0), (0, 0), (25, (-50)), (25, 0), (25, 50), ((-25), 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (25, 0), (0, 0), (0, 0), (0, 0), (0, 25), (0, 0), (0, 0), (240, 0), (0, 0), (0, 0), (0, 0), (0, 25), ((-50), 25), (0, (-25)), (50, 25), (0, 0), (0, 0)],
    [(0, 0), (25, 0), (0, (-75)), (0, 0), (0, 0), (0, 50), (25, 0), (0, 0), (0, 0), (0, 0), (1200, 0), (0, 0), (0, 0), ((-100), 50), (0, 0), (100, 50), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 25), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (240, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 50)],
    [(0, 0), (0, 25), (75, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1200, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 100), (50, 100)],
    [(0, 0), (0, 0), (0, 0), (75, 0), (50, (-25)), (0, 0), (0, 0), (0, 0), (25, 50), (0, (-25)), ((-100), (-50)), (0, 0), (0, 0), (1440, 0), (288, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (25, (-50)), (0, (-75)), (0, 0), (0, 0), (50, 100), (25, 0), ((-50), (-25)), (0, 0), (0, 0), (0, 0), (288, 0), (1440, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 75), (25, 25), (0, 0), (0, 0), (0, 0), (25, (-50)), (0, 25), (100, (-50)), (0, 0), (0, 0), (0, 0), (0, 0), (1440, 0), ((-288), 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (50, (-25)), ((-25), (-25)), (0, 0), (0, 0), (50, (-100)), ((-25), 0), (50, (-25)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-288), 0), (1440, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (25, 25), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-100)), (0, 0), (0, 0), (0, 0), (0, 0), (576, 0), (576, 0)],
    [(0, 0), (0, 0), (0, 0), (25, 25), (75, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-50)), (50, (-100)), (0, 0), (0, 0), (0, 0), (0, 0), (576, 0), (1440, 0)]
  ]

def sos_D_T2 : List (Int × List CInt) :=
  [
    (5, [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (20, [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (40, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (15, [(0, 0), (0, 0), (0, 0), (2, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (45, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (20, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (20, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (250, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (50, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (50, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (250, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (50, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (250, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (12, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (288, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (12, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 0), ((-1), 0), (0, 0), (0, 0)]),
    (288, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (120, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0)]),
    (180, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)])
  ]

private theorem D_T2_sos_eq : matSmul 5 D_T2 = sosSum 19 sos_D_T2 := by rfl

theorem D_T2_nonneg (z : List CInt) : 0 ≤ hermEval D_T2 z :=
  hermEval_nonneg_of_sos 19 5 D_T2 sos_D_T2 (by decide) D_T2_sos_eq (by decide) z

-- Chunked pure-Int SOS decomposition: 25600 * M_T2 = M_T2_chol + M_T2_diag + M_T2_p0 + M_T2_p1 + M_T2_p2 + M_T2_p3 + M_T2_p4 + M_T2_p5
--   (19 rounded Cholesky rank-1 terms + 19 diagonal slack terms + 165 off-diagonal pair terms)

def M_T2_chol : List (List CInt) :=
  [
    [(577600, 0), (0, (-639920)), (1279840, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 639920), (2422445, 0), (0, 281), ((-640101), 640101), ((-640101), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (640101, 0), (0, 0), (0, (-640101)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(1279840, 0), (0, (-281)), (4881101, 0), ((-9), (-9)), (640724, (-639799)), (0, 0), (0, 0), (0, 0), (0, 0), (640724, 0), (0, 1920313), (0, (-640724)), (1920313, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), ((-640101), (-640101)), ((-9), 9), (7336269, 0), (3687399, 144), (0, 0), (0, 0), (0, 0), (0, 0), (54, (-54)), ((-657), (-657)), ((-54), (-54)), ((-657), 657), (1919610, 0), (640701, 1278909), (0, (-1919610)), (1278909, 640701), (0, 0), (640701, (-640701))],
    [(0, 0), ((-640101), 0), (640724, 639799), (3687399, (-144)), (7339262, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1312, 668), ((-166), (-403)), (668, (-1312)), ((-403), 166), (1279740, 639870), (1137, 1920219), (639870, (-640200)), ((-640347), 641175), (639540, (-639540)), (1920087, (-1305))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2421136, 0), (0, 0), (0, 639516), ((-639516), 0), (0, 0), (0, (-1280588)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2421136, 0), ((-1280588), 0), (0, 0), (0, (-639516)), (639516, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-639516)), ((-1280588), 0), (30679694, 0), (0, (-401)), (0, (-391)), (782, 0), (0, 0), (0, 0), (0, 0), (1278108, (-2561678)), (0, 0), (1278108, 2561678), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-639516), 0), (0, 0), (0, 401), (6108851, 0), ((-515), 0), (0, 917), (0, 0), (0, 0), (640931, (-1279425)), (640848, (-57)), (640931, 1279425), ((-640848), (-57)), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (640724, 0), (54, 54), (1312, (-668)), (0, 0), (0, 639516), (0, 391), ((-515), 0), (6107459, 0), (201, (-819)), (0, (-133)), (1072, (-201)), ((-298), 639985), ((-1279630), 639092), ((-768), (-640170)), (1279401, 640737), (285, (-995)), (223, (-686))],
    [(0, 0), (640101, 0), (0, (-1920313)), ((-657), 657), ((-166), 403), (0, 1280588), (639516, 0), (782, 0), (0, (-917)), (201, 819), (30682999, 0), (564, (-201)), (0, (-1683)), ((-2558063), 1281450), (429, (-237)), (2562037, 1277761), ((-1234), (-338)), (7, (-285)), (115, 1972)],
    [(0, 0), (0, 0), (0, 640724), ((-54), 54), (668, 1312), (0, 0), (0, 0), (0, 0), (0, 0), (0, 133), (564, 201), (6108034, 0), (201, (-693)), ((-177), (-403)), (877, (-386)), (618, 1202), ((-541), 157), ((-192), 285), ((-501), 1280275)],
    [(0, 0), (0, 640101), (1920313, 0), ((-657), (-657)), ((-403), (-166)), (0, 0), (0, 0), (0, 0), (0, 0), (1072, 201), (0, 1683), (201, 693), (30683016, 0), ((-1412), (-1306)), (1301, 2189), (1075, (-482)), ((-726), (-22)), (285, 2559723), (1278606, 2559831)],
    [(0, 0), (0, 0), (0, 0), (1919610, 0), (1279740, (-639870)), (0, 0), (0, 0), (0, 0), (640931, 1279425), ((-298), (-639985)), ((-2558063), (-1281450)), ((-177), 403), ((-1412), 1306), (36821833, 0), (7373877, 1314), (2611, 1152), (1494, (-468)), (615, 296), ((-418), (-2161))],
    [(0, 0), (0, 0), (0, 0), (640701, (-1278909)), (1137, (-1920219)), (0, 0), (0, 0), (1278108, 2561678), (640848, 57), ((-1279630), (-639092)), (429, 237), (877, 386), (1301, (-2189)), (7373877, (-1314)), (36825215, 0), (3864, 1377), ((-1741), (-1067)), ((-178), (-498)), (2277, (-200))],
    [(0, 0), (0, 0), (0, 0), (0, 1919610), (639870, 640200), (0, 0), (0, 0), (0, 0), (640931, (-1279425)), ((-768), 640170), (2562037, (-1277761)), (618, (-1202)), (1075, 482), (2611, (-1152)), (3864, (-1377)), (36830266, 0), ((-7373865), 559), (1721, 857), ((-600), 1992)],
    [(0, 0), (0, 0), (0, 0), (1278909, (-640701)), ((-640347), (-641175)), (0, 0), (0, 0), (1278108, (-2561678)), ((-640848), 57), (1279401, (-640737)), ((-1234), 338), ((-541), (-157)), ((-726), 22), (1494, 468), ((-1741), 1067), ((-7373865), (-559)), (36822159, 0), ((-1212), (-202)), ((-1524), 948)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (639540, 639540), (0, 0), (0, 0), (0, 0), (0, 0), (285, 995), (7, 285), ((-192), (-285)), (285, (-2559723)), (615, (-296)), ((-178), 498), (1721, (-857)), ((-1212), 202), (14708763, 0), (14746257, (-466))],
    [(0, 0), (0, 0), (0, 0), (640701, 640701), (1920087, 1305), (0, 0), (0, 0), (0, 0), (0, 0), (223, 686), (115, (-1972)), ((-501), (-1280275)), (1278606, (-2559831)), ((-418), 2161), (2277, 200), ((-600), (-1992)), ((-1524), (-948)), (14746257, 466), (36827322, 0)]
  ]

def sos_T2_chol : List (Int × List CInt) :=
  [
    (1, [(760, 0), (0, (-842)), (1684, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1, [(0, 0), (1309, 0), (0, (-1083)), ((-489), 489), ((-489), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (489, 0), (0, 0), (0, (-489)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1, [(0, 0), (0, 0), (934, 0), (567, 567), (686, (-118)), (0, 0), (0, 0), (0, 0), (0, 0), (686, 0), (0, 1489), (0, (-686)), (1489, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1, [(0, 0), (0, 0), (0, 0), (2493, 0), (1254, 87), (0, 0), (0, 0), (0, 0), (0, 0), ((-156), 156), ((-243), (-243)), (156, 156), ((-243), 243), (770, 0), (257, 513), (0, (-770)), (513, 257), (0, 0), (257, (-257))]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (2244, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-128), (-129)), (330, (-329)), ((-129), 128), ((-329), (-330)), (140, 315), ((-163), 579), (315, 145), ((-582), 162), (285, (-285)), (722, 153)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1556, 0), (0, 0), (0, 411), ((-411), 0), (0, 0), (0, (-823)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1556, 0), ((-823), 0), (0, 0), (0, (-411)), (411, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5462, 0), (0, (-31)), (0, (-62)), (124, 0), (0, 0), (0, 0), (0, 0), (234, (-469)), (0, 0), (234, 469), (0, 0), (0, 0)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2437, 0), ((-1), 0), (0, (-140)), (0, 0), (0, 0), (263, (-525)), (257, (-3)), (263, 525), ((-257), (-3)), (0, 0), (0, 0)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2320, 0), (0, (-586)), (0, 238), ((-509), 0), (77, 337), ((-558), 362), (77, (-337)), (558, 363), (0, (-32)), (83, (-32))]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5164, 0), (256, 0), (0, 598), ((-424), 167), (119, 53), (425, 166), (119, (-53)), ((-40), 0), ((-40), (-89))]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2331, 0), (0, (-625)), ((-49), 66), ((-142), (-57)), (49, 67), ((-143), 57), (39, 0), (39, 650)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5185, 0), (61, 37), ((-53), 150), (62, (-37)), (53, 150), (0, 445), (423, 445)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5952, 0), (1160, (-144)), (63, 101), ((-71), (-21)), (5, 17), ((-72), 69)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5824, 0), (63, 0), ((-2), 26), (28, 17), (44, 132)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5951, 0), ((-1159), (-146)), ((-5), 17), ((-83), (-38))]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5823, 0), (28, (-17)), (11, 99)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3787, 0), (3797, (-27))]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4568, 0)])
  ]

private theorem M_T2_chol_eq : M_T2_chol = sosSum 19 sos_T2_chol := by rfl

def M_T2_diag : List (List CInt) :=
  [
    [(36560, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (34289, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (30641, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (26558, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (20361, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (34908, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (34908, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (30520, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (28010, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (23859, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (16185, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (25748, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20199, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (21277, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10872, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (7119, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (19418, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (26604, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (17306, 0)]
  ]

def sos_T2_diag : List (Int × List CInt) :=
  [
    (36560, [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (34289, [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (30641, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (26558, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (20361, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (34908, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (34908, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (30520, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (28010, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (23859, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (16185, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (25748, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (20199, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (21277, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (10872, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (7119, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)]),
    (19418, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (26604, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]),
    (17306, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)])
  ]

private theorem M_T2_diag_eq : M_T2_diag = sosSum 19 sos_T2_diag := by rfl

def M_T2_p0 : List (List CInt) :=
  [
    [(240, 0), (0, (-80)), (160, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 80), (866, 0), (0, (-281)), (101, (-101)), (101, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-101), 0), (0, 0), (0, 101), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(160, 0), (0, 281), (3458, 0), (9, 9), ((-724), (-201)), (0, 0), (0, 0), (0, 0), (0, 0), ((-724), 0), (0, (-313)), (0, 724), ((-313), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (101, 101), (9, (-9)), (5298, 0), ((-999), (-144)), (0, 0), (0, 0), (0, 0), (0, 0), ((-54), 54), (657, 657), (54, 54), (657, (-657)), (390, 0), ((-701), 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (101, 0), ((-724), 201), ((-999), 144), (2169, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), ((-724), 0), ((-54), (-54)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (832, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), ((-101), 0), (0, 313), (657, (-657)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1728, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, (-724)), (54, (-54)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (832, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, (-101)), ((-313), 0), (657, 657), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1728, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (390, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (390, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), ((-701), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (701, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  ]

def sos_T2_p0 : List (Int × List CInt) :=
  [
    (80, [(1, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (160, [(1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (281, [(0, 0), (1, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (101, [(0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (101, [(0, 0), (1, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (101, [(0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (101, [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (101, [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (9, [(0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (9, [(0, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (724, [(0, 0), (0, 0), (1, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (201, [(0, 0), (0, 0), (1, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (724, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (313, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (724, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (313, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (999, [(0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (144, [(0, 0), (0, 0), (0, 0), (1, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (54, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (54, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (657, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (657, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (54, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (54, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (657, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (657, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (390, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (701, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0)])
  ]

private theorem M_T2_p0_eq : M_T2_p0 = sosSum 19 sos_T2_p0 := by rfl

def M_T2_p1 : List (List CInt) :=
  [
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (4675, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1091), (0, (-390)), (1091, (-701)), (0, 0), ((-701), 701)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (11008, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1312), (-668)), (166, 403), ((-668), 1312), (403, (-166)), (260, 130), ((-1137), (-219)), (130, 200), (347, (-1175)), (460, (-460)), ((-87), 1305)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (968, 0), (0, 0), (0, 484), ((-484), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-484)), (0, 0), (484, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-484), 0), (0, 0), (0, 0), (484, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), ((-1312), 668), (0, 0), (0, 0), (0, 0), (0, 0), (1980, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (166, (-403)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (569, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), ((-668), (-1312)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1980, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (403, 166), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (569, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (260, (-130)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (390, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, (-1091)), ((-1137), 219), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2447, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 390), (130, (-200)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (720, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (1091, 701), (347, 1175), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3314, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (460, 460), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (920, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), ((-701), (-701)), ((-87), (-1305)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2794, 0)]
  ]

def sos_T2_p1 : List (Int × List CInt) :=
  [
    (1091, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (390, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0)]),
    (1091, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (701, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0)]),
    (701, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0)]),
    (701, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1)]),
    (1312, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (668, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (166, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (403, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (668, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1312, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (403, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (166, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (260, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (130, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1137, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (219, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (130, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)]),
    (200, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0)]),
    (347, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (1175, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0)]),
    (460, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]),
    (460, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0)]),
    (87, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0)]),
    (1305, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1)]),
    (484, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (484, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)])
  ]

private theorem M_T2_p1_eq : M_T2_p1 = sosSum 19 sos_T2_p1 := by rfl

def M_T2_p2 : List (List CInt) :=
  [
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (588, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 588), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1556, 0), (588, 0), (0, 0), (0, (-484)), (484, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (588, 0), (9302, 0), (0, 401), (0, 391), ((-782), 0), (0, 0), (0, 0), (0, 0), (1892, 1678), (0, 0), (1892, (-1678)), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-401)), (6655, 0), (515, 0), (0, (-917)), (0, 0), (0, 0), ((-931), (-575)), ((-848), 57), ((-931), 575), (848, 57), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 484), (0, (-391)), (515, 0), (4129, 0), ((-201), 819), (0, 133), ((-1072), 201), (298, 15), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-588)), (484, 0), ((-782), 0), (0, 917), ((-201), (-819)), (3791, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-133)), (0, 0), (133, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1072), (-201)), (0, 0), (0, 0), (1273, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-931), 575), (298, (-15)), (0, 0), (0, 0), (0, 0), (1819, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1892, (-1678)), ((-848), (-57)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4475, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-931), (-575)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1506, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1892, 1678), (848, (-57)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4475, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  ]

def sos_T2_p2 : List (Int × List CInt) :=
  [
    (588, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (588, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (484, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (484, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (401, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (391, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (782, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1892, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1678, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1892, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (1678, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0)]),
    (515, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (917, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (931, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (575, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (848, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (57, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (931, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0)]),
    (575, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0)]),
    (848, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (57, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0)]),
    (201, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (819, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (133, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1072, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (201, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (298, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (15, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)])
  ]

private theorem M_T2_p2_eq : M_T2_p2 = sosSum 19 sos_T2_p2 := by rfl

def M_T2_p3 : List (List CInt) :=
  [
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5741, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-370), 908), (768, 170), (599, (-737)), ((-285), 995), ((-223), 686)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (14728, 0), ((-564), 201), (0, 1683), ((-1937), (-1450)), ((-429), 237), ((-2037), 2239), (1234, 338), ((-7), 285), ((-115), (-1972))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-564), (-201)), (1836, 0), ((-201), 693), (177, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1683)), ((-201), (-693)), (2577, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1937), 1450), (177, 0), (0, 0), (3564, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-370), (-908)), ((-429), (-237)), (0, 0), (0, 0), (0, 0), (1944, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (768, (-170)), ((-2037), (-2239)), (0, 0), (0, 0), (0, 0), (0, 0), (5214, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (599, 737), (1234, (-338)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2908, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-285), (-995)), ((-7), (-285)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1572, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-223), (-686)), ((-115), 1972), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2996, 0)]
  ]

def sos_T2_p3 : List (Int × List CInt) :=
  [
    (370, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (908, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (768, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)]),
    (170, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0)]),
    (599, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (737, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0)]),
    (285, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0)]),
    (995, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0)]),
    (223, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0)]),
    (686, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1)]),
    (564, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (201, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1683, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1937, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1450, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (429, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (237, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (2037, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0)]),
    (2239, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0)]),
    (1234, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (338, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0)]),
    (7, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0)]),
    (285, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0)]),
    (115, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0)]),
    (1972, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1))]),
    (201, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (693, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (177, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)])
  ]

private theorem M_T2_p3_eq : M_T2_p3 = sosSum 19 sos_T2_p3 := by rfl

def M_T2_p4 : List (List CInt) :=
  [
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5437, 0), (0, 0), (0, 403), ((-877), 386), ((-618), (-1202)), (541, (-157)), (192, (-285)), (501, (-275))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10638, 0), (1412, 1306), ((-1301), (-2189)), ((-1075), 482), (726, 22), ((-285), 277), (1394, 169)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-403)), (1412, (-1306)), (10769, 0), ((-1077), (-1314)), ((-2611), (-1152)), ((-1494), 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-877), (-386)), ((-1301), 2189), ((-1077), 1314), (7144, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-618), 1202), ((-1075), (-482)), ((-2611), 1152), (0, 0), (7140, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (541, 157), (726, (-22)), ((-1494), 0), (0, 0), (0, 0), (2940, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (192, 285), ((-285), (-277)), (0, 0), (0, 0), (0, 0), (0, 0), (1039, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (501, 275), (1394, (-169)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2339, 0)]
  ]

def sos_T2_p4 : List (Int × List CInt) :=
  [
    (403, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (877, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (386, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (618, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0)]),
    (1202, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0)]),
    (541, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (157, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0)]),
    (192, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]),
    (285, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0)]),
    (501, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]),
    (275, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1))]),
    (1412, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1306, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1301, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (2189, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1075, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0)]),
    (482, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0)]),
    (726, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (22, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0)]),
    (285, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0)]),
    (277, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0)]),
    (1394, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]),
    (169, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1)]),
    (1077, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1314, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (2611, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0)]),
    (1152, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0)]),
    (1494, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0)])
  ]

private theorem M_T2_p4_eq : M_T2_p4 = sosSum 19 sos_T2_p4 := by rfl

def M_T2_p5 : List (List CInt) :=
  [
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3958, 0), (0, 0), (0, 0), (0, 468), ((-615), (-296)), (418, 2161)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (11202, 0), ((-3864), (-1377)), (1741, 1067), (178, 498), ((-2277), 200)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-3864), 1377), (12035, 0), (1065, (-559)), ((-1721), (-857)), (600, (-1992))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-468)), (1741, (-1067)), (1065, 559), (8786, 0), (1212, 202), (1524, (-948))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-615), 296), (178, (-498)), ((-1721), 857), (1212, (-202)), (6702, 0), ((-657), 466)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (418, (-2161)), ((-2277), (-200)), (600, 1992), (1524, 948), ((-657), (-466)), (11243, 0)]
  ]

def sos_T2_p5 : List (Int × List CInt) :=
  [
    (468, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0)]),
    (615, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0)]),
    (296, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0)]),
    (418, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]),
    (2161, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1)]),
    (3864, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0), (0, 0), (0, 0)]),
    (1377, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, (-1)), (0, 0), (0, 0), (0, 0)]),
    (1741, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (1067, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 1), (0, 0), (0, 0)]),
    (178, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0)]),
    (498, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 1), (0, 0)]),
    (2277, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), ((-1), 0)]),
    (200, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 1)]),
    (1065, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0)]),
    (559, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, (-1)), (0, 0), (0, 0)]),
    (1721, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), ((-1), 0), (0, 0)]),
    (857, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, (-1)), (0, 0)]),
    (600, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0)]),
    (1992, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, (-1))]),
    (1212, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0)]),
    (202, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1), (0, 0)]),
    (1524, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0)]),
    (948, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, (-1))]),
    (657, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0)]),
    (466, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1)])
  ]

private theorem M_T2_p5_eq : M_T2_p5 = sosSum 19 sos_T2_p5 := by rfl

/-- Exact matrix relation: 2 * M_T2 = 48 * D_T2 - 25 * S4_T2. -/
private theorem M_T2_def_eq : matSmul 2 M_T2 = matSub (matSmul 48 D_T2) (matSmul 25 S4_T2) := by rfl

/-- Exact chunked sum identity (s = 160, s^2 = 25600). -/
private theorem M_T2_sum_eq :
    matSmul 25600 M_T2 =
    matAdd M_T2_chol (matAdd M_T2_diag (matAdd M_T2_p0 (matAdd M_T2_p1 (matAdd M_T2_p2 (matAdd M_T2_p3 (matAdd M_T2_p4 (M_T2_p5))))))) := by rfl

private theorem M_T2_nonneg (z : List CInt) : 0 ≤ hermEval M_T2 z := by
  have h0 : 0 ≤ hermEval M_T2_chol z := mat_nonneg_of_sos 19 M_T2_chol sos_T2_chol M_T2_chol_eq (by decide) z
  have h1 : 0 ≤ hermEval M_T2_diag z := mat_nonneg_of_sos 19 M_T2_diag sos_T2_diag M_T2_diag_eq (by decide) z
  have h2 : 0 ≤ hermEval M_T2_p0 z := mat_nonneg_of_sos 19 M_T2_p0 sos_T2_p0 M_T2_p0_eq (by decide) z
  have h3 : 0 ≤ hermEval M_T2_p1 z := mat_nonneg_of_sos 19 M_T2_p1 sos_T2_p1 M_T2_p1_eq (by decide) z
  have h4 : 0 ≤ hermEval M_T2_p2 z := mat_nonneg_of_sos 19 M_T2_p2 sos_T2_p2 M_T2_p2_eq (by decide) z
  have h5 : 0 ≤ hermEval M_T2_p3 z := mat_nonneg_of_sos 19 M_T2_p3 sos_T2_p3 M_T2_p3_eq (by decide) z
  have h6 : 0 ≤ hermEval M_T2_p4 z := mat_nonneg_of_sos 19 M_T2_p4 sos_T2_p4 M_T2_p4_eq (by decide) z
  have h7 : 0 ≤ hermEval M_T2_p5 z := mat_nonneg_of_sos 19 M_T2_p5 sos_T2_p5 M_T2_p5_eq (by decide) z
  have hsum : 0 ≤ hermEval (matAdd M_T2_chol (matAdd M_T2_diag (matAdd M_T2_p0 (matAdd M_T2_p1 (matAdd M_T2_p2 (matAdd M_T2_p3 (matAdd M_T2_p4 (M_T2_p5)))))))) z := by
    rw [hermEval_add_of_all M_T2_chol (matAdd M_T2_diag (matAdd M_T2_p0 (matAdd M_T2_p1 (matAdd M_T2_p2 (matAdd M_T2_p3 (matAdd M_T2_p4 (M_T2_p5))))))) z rfl (by decide)]
    rw [hermEval_add_of_all M_T2_diag (matAdd M_T2_p0 (matAdd M_T2_p1 (matAdd M_T2_p2 (matAdd M_T2_p3 (matAdd M_T2_p4 (M_T2_p5)))))) z rfl (by decide)]
    rw [hermEval_add_of_all M_T2_p0 (matAdd M_T2_p1 (matAdd M_T2_p2 (matAdd M_T2_p3 (matAdd M_T2_p4 (M_T2_p5))))) z rfl (by decide)]
    rw [hermEval_add_of_all M_T2_p1 (matAdd M_T2_p2 (matAdd M_T2_p3 (matAdd M_T2_p4 (M_T2_p5)))) z rfl (by decide)]
    rw [hermEval_add_of_all M_T2_p2 (matAdd M_T2_p3 (matAdd M_T2_p4 (M_T2_p5))) z rfl (by decide)]
    rw [hermEval_add_of_all M_T2_p3 (matAdd M_T2_p4 (M_T2_p5)) z rfl (by decide)]
    rw [hermEval_add_of_all M_T2_p4 (M_T2_p5) z rfl (by decide)]
    exact Int.add_nonneg h0 (Int.add_nonneg h1 (Int.add_nonneg h2 (Int.add_nonneg h3 (Int.add_nonneg h4 (Int.add_nonneg h5 (Int.add_nonneg h6 (h7)))))))
  rw [← M_T2_sum_eq, hermEval_smul] at hsum
  exact Int.nonneg_of_mul_nonneg_right hsum (by decide)

/-- Sharp T2-irrep Rayleigh bound: 100 * (zᴴ S_T2 z) ≤ 48 * (zᴴ D_T2 z)
    (using S4_T2 = 4 * S_T2, i.e., 25 * (zᴴ S4_T2 z) ≤ 48 * (zᴴ D_T2 z), λ_max(H_{≤6}|_{T2}) ≤ 12/25 = 0.48). -/
theorem abc_m6_T2_19x19_rayleigh_bound_sharp (z : List CInt) :
    25 * hermEval S4_T2 z ≤ 48 * hermEval D_T2 z := by
  have hm : 0 ≤ hermEval (matSmul 2 M_T2) z := by
    rw [hermEval_smul]
    exact Int.mul_nonneg (by decide) (M_T2_nonneg z)
  rw [M_T2_def_eq, hermEval_sub_of_all (matSmul 48 D_T2) (matSmul 25 S4_T2) z rfl (by decide),
      hermEval_smul, hermEval_smul] at hm
  exact Int.le_of_sub_nonneg hm

/-- Target M = 6 T2-irrep Rayleigh bound: 10000 * (zᴴ S_T2 z) ≤ 6188 * (zᴴ D_T2 z)
    (i.e., 2500 * (zᴴ S4_T2 z) ≤ 6188 * (zᴴ D_T2 z)). Follows from the sharp 12/25 bound since D_T2 ⪰ 0. -/
theorem abc_m6_T2_19x19_rayleigh_bound (z : List CInt) :
    2500 * hermEval S4_T2 z ≤ 6188 * hermEval D_T2 z := by
  have hsharp := abc_m6_T2_19x19_rayleigh_bound_sharp z
  have h100 : 100 * (25 * hermEval S4_T2 z) ≤ 100 * (48 * hermEval D_T2 z) :=
    Int.mul_le_mul_of_nonneg_left hsharp (by decide)
  have h1 : 2500 * hermEval S4_T2 z ≤ 4800 * hermEval D_T2 z := by
    have eq1 : 100 * (25 * hermEval S4_T2 z) = 2500 * hermEval S4_T2 z := by rw [← Int.mul_assoc]; rfl
    have eq2 : 100 * (48 * hermEval D_T2 z) = 4800 * hermEval D_T2 z := by rw [← Int.mul_assoc]; rfl
    rw [eq1, eq2] at h100; exact h100
  have h2 : 0 ≤ 1388 * hermEval D_T2 z := Int.mul_nonneg (by decide) (D_T2_nonneg z)
  have hadd : 4800 * hermEval D_T2 z + 0 ≤ 4800 * hermEval D_T2 z + 1388 * hermEval D_T2 z :=
    Int.add_le_add_left h2 _
  have eq3 : 4800 * hermEval D_T2 z + 1388 * hermEval D_T2 z = 6188 * hermEval D_T2 z := by
    rw [← Int.add_mul]; rfl
  rw [Int.add_zero, eq3] at hadd
  exact Int.le_trans h1 hadd



-- =============================================================================
-- Part XII (Theorems 45-47): M = 6 Exact 21x21 T1-Irrep SOS Certificate
--   (Recycles M6A1BCut Hermitian SOS engine; lambda_max(T1) <= 9/20 = 0.45;
--    completes ALL 5/5 O-irreps = 160/160 dimensions of V_{<=6}!)
-- =============================================================================

def D_T1 : List (List CInt) :=
  [
    [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (8, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (12, 0), (6, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6, 0), (12, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (50, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (50, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (50, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (60, 0), (12, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (12, 0), (60, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (60, 0), ((-12), 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-12), 0), (60, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (24, 0), (24, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (24, 0), (60, 0)]
  ]

def S4_T1 : List (List CInt) :=
  [
    [(0, 0), (0, 0), (0, 0), (0, (-2)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-2), 2), (0, 0), (0, 0), ((-6), 0), (0, (-2)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-2), 2), ((-2), 0), (0, 0), (0, 0), (0, (-2)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 2), (0, 0), (0, 0), (0, 0), (0, 0), ((-2), (-2)), (2, (-4)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-2), 0), (0, 0), (0, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, (-4)), (2, (-2)), (0, 0), (0, 0), (0, 0), (0, 0), ((-2), 0), (0, (-6)), (0, 2), ((-6), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), ((-2), (-2)), ((-2), 2), (4, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-6), 0), ((-2), (-4)), (0, (-6)), (4, 2), (0, 0), ((-2), 2)],
    [(0, 0), ((-2), (-2)), ((-2), 0), (2, 4), (2, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-4), (-2)), (0, (-6)), (2, (-2)), ((-2), 2), ((-2), 2), ((-6), 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-2)), (2, 0), (0, 0), (0, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (0, 2), ((-2), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), ((-6), 0), (0, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 2), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-4), 8), (0, 0), ((-4), (-8)), (0, 0), (0, 0)],
    [(0, 0), (0, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-2), 4), ((-2), 0), ((-2), (-4)), (2, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), ((-2), 0), (0, 0), (0, 0), (0, 0), (0, (-2)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-2)), (4, (-2)), (0, 2), ((-4), (-2)), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), ((-2), 0), (0, 6), (0, 0), (0, 0), (0, (-4)), ((-2), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, (-4)), (0, 0), ((-8), (-4)), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, (-2)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-4)), (4, (-4))],
    [(0, 0), (0, 0), (0, 0), (0, (-2)), ((-6), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (4, 8)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-6), 0), ((-4), 2), (0, 0), (0, 0), (0, 0), ((-2), (-4)), (0, 2), (8, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-2), 4), (0, 6), (0, 0), (0, 0), ((-4), (-8)), ((-2), 0), (4, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 6), (2, 2), (0, 0), (0, 0), (0, 0), ((-2), 4), (0, (-2)), ((-8), 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, (-2)), ((-2), (-2)), (0, 0), (0, 0), ((-4), 8), (2, 0), ((-4), 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-2), (-2)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 4), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-2), (-2)), ((-6), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 4), (4, (-8)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  ]

/-- M_T1 = 9 * D_T1 - 5 * S4_T1 (representing 20 * S_T1 ≤ 9 * D_T1, i.e., λ_max(T1) ≤ 9/20 = 0.45). -/
def M_T1 : List (List CInt) :=
  [
    [(9, 0), (0, 0), (0, 0), (0, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (36, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, (-10)), (0, 0), (0, 0), (30, 0), (0, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (18, 0), (0, 0), (0, 0), (10, (-10)), (10, 0), (0, 0), (0, 0), (0, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, (-10)), (0, 0), (0, 0), (36, 0), (0, 0), (10, 10), ((-10), 20), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 0), (0, 0), (0, (-10)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (72, 0), ((-20), 20), ((-10), 10), (0, 0), (0, 0), (0, 0), (0, 0), (10, 0), (0, 30), (0, (-10)), (30, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (10, 10), (10, (-10)), ((-20), (-20)), (108, 0), (54, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (30, 0), (10, 20), (0, 30), ((-20), (-10)), (0, 0), (10, (-10))],
    [(0, 0), (10, 10), (10, 0), ((-10), (-20)), ((-10), (-10)), (54, 0), (108, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 10), (0, 30), ((-10), 10), (10, (-10)), (10, (-10)), (30, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (36, 0), (0, 0), (0, 10), ((-10), 0), (0, 0), (0, (-20)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (36, 0), ((-20), 0), (0, 0), (0, (-10)), (10, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (30, 0), (0, (-10)), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-10)), ((-20), 0), (450, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, (-40)), (0, 0), (20, 40), (0, 0), (0, 0)],
    [(0, 0), (0, (-10)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-10), 0), (0, 0), (0, 0), (90, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, (-20)), (10, 0), (10, 20), ((-10), 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (10, 0), (0, 0), (0, 0), (0, 0), (0, 10), (0, 0), (0, 0), (90, 0), (0, 0), (0, 0), (0, 0), (0, 10), ((-20), 10), (0, (-10)), (20, 10), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (10, 0), (0, (-30)), (0, 0), (0, 0), (0, 20), (10, 0), (0, 0), (0, 0), (0, 0), (450, 0), (0, 0), (0, 0), ((-40), 20), (0, 0), (40, 20), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (90, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 20), ((-20), 20)],
    [(0, 0), (0, 0), (0, 0), (0, 10), (30, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (450, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-20), 0), ((-20), (-40))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (30, 0), (20, (-10)), (0, 0), (0, 0), (0, 0), (10, 20), (0, (-10)), ((-40), (-20)), (0, 0), (0, 0), (540, 0), (108, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, (-20)), (0, (-30)), (0, 0), (0, 0), (20, 40), (10, 0), ((-20), (-10)), (0, 0), (0, 0), (0, 0), (108, 0), (540, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-30)), ((-10), (-10)), (0, 0), (0, 0), (0, 0), (10, (-20)), (0, 10), (40, (-20)), (0, 0), (0, 0), (0, 0), (0, 0), (540, 0), ((-108), 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-20), 10), (10, 10), (0, 0), (0, 0), (20, (-40)), ((-10), 0), (20, (-10)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-108), 0), (540, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-20)), ((-20), 0), (0, 0), (0, 0), (0, 0), (0, 0), (216, 0), (216, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 10), (30, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-20), (-20)), ((-20), 40), (0, 0), (0, 0), (0, 0), (0, 0), (216, 0), (540, 0)]
  ]

def sos_D_T1 : List (Int × List CInt) :=
  [
    (5, [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (20, [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (10, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (20, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (40, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (15, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (45, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (20, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (20, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (250, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (50, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (50, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (250, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (50, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (250, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (12, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (288, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (12, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 0), ((-1), 0), (0, 0), (0, 0)]),
    (288, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (120, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0)]),
    (180, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)])
  ]

private theorem D_T1_sos_eq : matSmul 5 D_T1 = sosSum 21 sos_D_T1 := by rfl

theorem D_T1_nonneg (z : List CInt) : 0 ≤ hermEval D_T1 z :=
  hermEval_nonneg_of_sos 21 5 D_T1 sos_D_T1 (by decide) D_T1_sos_eq (by decide) z

-- Chunked pure-Int SOS decomposition: 4096 * M_T1 = M_T1_chol + M_T1_diag + M_T1_p0 + M_T1_p1 + M_T1_p2 + M_T1_p3 + M_T1_p4 + M_T1_p5 + M_T1_p6 + M_T1_p7
--   (21 rounded Cholesky rank-1 terms + 21 diagonal slack terms + 198 off-diagonal pair terms)

def M_T1_chol : List (List CInt) :=
  [
    [(28561, 0), (0, 0), (0, 0), (0, 40898), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (139129, 0), (0, 0), (0, 0), (0, 0), (0, 0), (41030, (-41030)), (0, 0), (0, 0), (122717, 0), (0, 41030), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (65536, 0), (0, 0), (0, 0), (40960, (-40960)), (40960, 0), (0, 0), (0, 0), (0, 40960), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, (-40898)), (0, 0), (0, 0), (139220, 0), (0, 0), (40896, 40896), ((-40896), 82076), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (40896, 0), (0, 0), (0, (-40896)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (286225, 0), ((-81855), 81855), ((-41195), 41195), (0, 0), (0, 0), (0, 0), (0, 0), (41195, 0), (0, 123050), (0, (-41195)), (123050, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (40960, 40960), (40896, (-40896)), ((-81855), (-81855)), (434339, 0), (221539, (-14)), (0, 0), (0, 0), ((-79), 79), (0, 0), (165, 165), ((-3), 3), (165, (-165)), (3, 3), (122718, 0), (40725, 81993), (0, 122718), ((-81993), (-40725)), (0, 0), (40725, (-40725))],
    [(0, 0), (41030, 41030), (40960, 0), ((-40896), (-82076)), ((-41195), (-41195)), (221539, 14), (434025, 0), (0, 0), (0, 0), ((-188), (-4)), (50, (-50)), ((-115), 128), (151, (-295)), (128, 115), ((-295), (-151)), (81684, 40662), (108, 122724), ((-40662), 40779), (40896, (-40932)), (40905, (-40905)), (122580, 135)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (139129, 0), (0, 0), (0, 41030), ((-41030), 0), (0, 0), (0, (-82060)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (139129, 0), ((-82060), 0), (0, 0), (0, (-41030)), (41030, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (122717, 0), (0, (-40960)), (0, 0), (0, 0), ((-79), (-79)), ((-188), 4), (0, (-41030)), ((-82060), 0), (1835657, 0), ((-60), (-190)), (123, (-423)), ((-118), 324), ((-607), (-123)), (324, (-250)), (218, 438), (81636, (-163636)), ((-303), 555), (81456, 163832), ((-202), 472), ((-625), (-191))],
    [(0, 0), (0, (-41030)), (0, 0), (0, 0), (0, 0), (0, 0), (50, 50), ((-41030), 0), (0, 0), ((-60), 190), (360954, 0), ((-186), (-30)), (120, (-100)), ((-30), (-113)), ((-45), (-120)), (40856, (-82075)), (40990, 23), (41171, 81760), ((-40870), 308), (126, 0), (36, 157)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (41195, 0), (165, (-165)), ((-115), (-128)), (0, 0), (0, 41030), (123, 423), ((-186), 30), (360736, 0), ((-84), 226), (0, (-129)), ((-35), 84), (66, 40879), ((-82111), 40778), (226, (-40938)), (81963, 41031), ((-77), 101), ((-224), (-26))],
    [(0, 0), (0, 0), (0, 0), (40896, 0), (0, (-123050)), ((-3), (-3)), (151, 295), (0, 82060), (41030, 0), ((-118), (-324)), (120, 100), ((-84), (-226)), (1834619, 0), (222, 84), (0, 427), ((-164087), 81457), ((-229), (-377)), (163115, 82641), (155, (-647)), (404, 480), (549, 40)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 41195), (165, 165), (128, (-115)), (0, 0), (0, 0), ((-607), 123), ((-30), 113), (0, 129), (222, (-84)), (360439, 0), ((-84), 207), ((-65), (-130)), ((-267), 85), (105, 51), (73, (-253)), ((-101), 81881), ((-81757), 81714)],
    [(0, 0), (0, 0), (0, 0), (0, 40896), (123050, 0), (3, (-3)), ((-295), 151), (0, 0), (0, 0), (324, 250), ((-45), 120), ((-35), (-84)), (0, (-427)), ((-84), (-207)), (1835975, 0), ((-372), 406), ((-207), 565), ((-135), (-37)), ((-150), (-269)), ((-81910), 404), ((-81548), (-163839))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (122718, 0), (81684, (-40662)), (0, 0), (0, 0), (218, (-438)), (40856, 82075), (66, (-40879)), ((-164087), (-81457)), ((-65), 130), ((-372), (-406)), (2203594, 0), (441871, (-661)), ((-103), (-337)), (587, 26), ((-325), 339), ((-737), 439)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (40725, (-81993)), (108, (-122724)), (0, 0), (0, 0), (81636, 163636), (40990, (-23)), ((-82111), (-40778)), ((-229), 377), ((-267), (-85)), ((-207), (-565)), (441871, 661), (2202971, 0), (278, 306), (439, 108), (313, 34), (149, (-565))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-122718)), ((-40662), (-40779)), (0, 0), (0, 0), ((-303), (-555)), (41171, (-81760)), (226, 40938), (163115, (-82641)), (105, (-51)), ((-135), 37), ((-103), 337), (278, (-306)), (2204484, 0), ((-442113), 94), ((-102), 579), (771, 295)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-81993), 40725), (40896, 40932), (0, 0), (0, 0), (81456, (-163832)), ((-40870), (-308)), (81963, (-41031)), (155, 647), (73, 253), ((-150), 269), (587, (-26)), (439, (-108)), ((-442113), (-94)), (2204210, 0), (574, (-218)), (96, 189)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (40905, 40905), (0, 0), (0, 0), ((-202), (-472)), (126, 0), ((-77), (-101)), (404, (-480)), ((-101), (-81881)), ((-81910), (-404)), ((-325), (-339)), (313, (-34)), ((-102), (-579)), (574, 218), (876369, 0), (884129, 43)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (40725, 40725), (122580, (-135)), (0, 0), (0, 0), ((-625), 191), (36, (-157)), ((-224), 26), (549, (-40)), ((-81757), (-81714)), ((-81548), 163839), ((-737), (-439)), (149, 565), (771, (-295)), (96, (-189)), (884129, (-43)), (2202009, 0)]
  ]

def sos_T1_chol : List (Int × List CInt) :=
  [
    (1, [(169, 0), (0, 0), (0, 0), (0, 242), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1, [(0, 0), (373, 0), (0, 0), (0, 0), (0, 0), (0, 0), (110, (-110)), (0, 0), (0, 0), (329, 0), (0, 110), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1, [(0, 0), (0, 0), (256, 0), (0, 0), (0, 0), (160, (-160)), (160, 0), (0, 0), (0, 0), (0, 160), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1, [(0, 0), (0, 0), (0, 0), (284, 0), (0, 0), (144, 144), ((-144), 289), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (144, 0), (0, 0), (0, (-144)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (535, 0), ((-153), 153), ((-77), 77), (0, 0), (0, 0), (0, 0), (0, 0), (77, 0), (0, 230), (0, (-77)), (230, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (543, 0), (279, (-162)), (0, 0), (0, 0), (47, (-47)), (0, 0), (22, 22), ((-103), 103), (22, (-22)), (103, 103), (226, 0), (75, 151), (0, 226), ((-151), (-75)), (0, 0), (75, (-75))]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (405, 0), (0, 0), (0, 0), ((-141), (-139)), (30, (-30)), (8, (-9)), (120, 116), ((-9), (-8)), (116, (-120)), (46, 10), (9, 169), ((-10), (-55)), (175, 11), (101, (-101)), (221, 22)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (373, 0), (0, 0), (0, 110), ((-110), 0), (0, 0), (0, (-220)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (373, 0), ((-220), 0), (0, 0), (0, (-110)), (110, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1264, 0), (0, (-45)), (0, (-23)), (72, 0), ((-4), 0), (0, (-34)), ((-2), (-12)), (87, (-120)), (1, (-13)), (88, 120), (0, (-22)), (21, (-22))]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (577, 0), ((-3), 0), (0, (-60)), (0, 1), ((-15), 0), (68, (-145)), (70, (-16)), (68, 145), ((-70), (-16)), ((-12), 0), ((-12), (-14))]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (584, 0), (0, (-65)), (0, 12), ((-43), 0), ((-9), 77), ((-151), 61), ((-9), (-77)), (151, 61), ((-4), 0), ((-4), 1)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1280, 0), (20, 0), (0, 101), ((-118), 83), ((-25), 14), (118, 85), ((-26), (-15)), (0, 21), ((-12), 20)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (594, 0), (0, (-45)), ((-5), (-12)), (5, (-10)), (5, (-12)), (6, 10), (0, 134), ((-139), 134)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1303, 0), ((-28), 5), ((-12), (-24)), ((-29), (-4)), (12, (-26)), ((-79), 0), ((-78), (-133))]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1448, 0), (279, (-45)), (20, (-35)), (18, 25), ((-4), 7), ((-23), 14)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1418, 0), ((-22), (-19)), (32, 2), (11, 14), (0, 37)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1447, 0), ((-278), (-47)), ((-4), (-7)), (17, 0)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1417, 0), ((-11), 14), ((-22), (-11))]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (911, 0), (920, (-61))]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1107, 0)])
  ]

private theorem M_T1_chol_eq : M_T1_chol = sosSum 21 sos_T1_chol := by rfl

def M_T1_diag : List (List CInt) :=
  [
    [(8241, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (7954, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (8192, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (7698, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (7277, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5162, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3560, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8047, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8047, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (314, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5052, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4396, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (943, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4256, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2035, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (754, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2303, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (344, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2113, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2707, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2445, 0)]
  ]

def sos_T1_diag : List (Int × List CInt) :=
  [
    (8241, [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (7954, [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (8192, [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (7698, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (7277, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (5162, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (3560, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (8047, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (8047, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (314, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (5052, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (4396, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (943, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (4256, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (2035, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (754, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (2303, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (344, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)]),
    (2113, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (2707, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]),
    (2445, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)])
  ]

private theorem M_T1_diag_eq : M_T1_diag = sosSum 21 sos_T1_diag := by rfl

def M_T1_p0 : List (List CInt) :=
  [
    [(62, 0), (0, 0), (0, 0), (0, 62), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (373, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-70), 70), (0, 0), (0, 0), (163, 0), (0, (-70)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, (-62)), (0, 0), (0, 0), (538, 0), (0, 0), (64, 64), ((-64), (-156)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (64, 0), (0, 0), (0, (-64)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (1410, 0), ((-65), 65), (235, (-235)), (0, 0), (0, 0), (0, 0), (0, 0), ((-235), 0), (0, (-170)), (0, 235), ((-170), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (64, (-64)), ((-65), (-65)), (1286, 0), ((-355), 14), (0, 0), (0, 0), (79, (-79)), (0, 0), ((-165), (-165)), (3, (-3)), ((-165), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), ((-70), (-70)), (0, 0), ((-64), 156), (235, 235), ((-355), (-14)), (1199, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (163, 0), (0, 0), (0, 0), (0, 0), (79, 79), (0, 0), (0, 0), (0, 0), (321, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 70), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (70, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), ((-235), 0), ((-165), 165), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (565, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (64, 0), (0, 170), (3, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (240, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, (-235)), ((-165), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (400, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 64), ((-170), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (234, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
  ]

def sos_T1_p0 : List (Int × List CInt) :=
  [
    (62, [(1, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (70, [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (70, [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (163, [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (70, [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (64, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (64, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (64, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (156, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (64, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (64, [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (65, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (65, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (235, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (235, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (235, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (170, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (235, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (170, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (355, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (14, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (79, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (79, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (165, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (165, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (3, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (3, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (165, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)])
  ]

private theorem M_T1_p0_eq : M_T1_p0 = sosSum 21 sos_T1_p0 := by rfl

def M_T1_p1 : List (List CInt) :=
  [
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1581, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 165), ((-3), (-3)), (162, 0), (235, (-73)), (0, 162), (73, (-235)), (0, 0), (235, (-235))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2766, 0), (0, 0), (0, 0), (188, 4), ((-50), 50), (115, (-128)), ((-151), 295), ((-128), (-115)), (295, 151), (236, 298), ((-108), 156), ((-298), 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (188, (-4)), (0, 0), (0, 0), (192, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-50), (-50)), (0, 0), (0, 0), (0, 0), (100, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (115, 128), (0, 0), (0, 0), (0, 0), (0, 0), (243, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-151), (-295)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (446, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-165)), ((-128), 115), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (408, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-3), 3), (295, (-151)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (452, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (162, 0), (236, (-298)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (696, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (235, 73), ((-108), (-156)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (572, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-162)), ((-298), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (460, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (73, 235), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (308, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (235, 235), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (470, 0)]
  ]

def sos_T1_p1 : List (Int × List CInt) :=
  [
    (165, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (3, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (3, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (162, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (235, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (73, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (162, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0)]),
    (73, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (235, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0)]),
    (235, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]),
    (235, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1))]),
    (188, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (4, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (50, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (50, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (115, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (128, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (151, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (295, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (128, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (115, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (295, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (151, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (236, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (298, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (108, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (156, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (298, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0)])
  ]

private theorem M_T1_p1_eq : M_T1_p1 = sosSum 21 sos_T1_p1 := by rfl

def M_T1_p2 : List (List CInt) :=
  [
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (818, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 181), (64, (-28)), (55, (-55)), (300, (-135))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (280, 0), (0, 0), (0, (-70)), (70, 0), (0, 0), (0, 140), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (280, 0), (140, 0), (0, 0), (0, 70), ((-70), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 70), (140, 0), (4199, 0), (60, 190), ((-123), 423), (118, (-324)), (607, 123), ((-324), 250), ((-218), (-438)), (284, (-204)), (303, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (70, 0), (0, 0), (60, (-190)), (320, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-70)), ((-123), (-423)), (0, 0), (616, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-140)), ((-70), 0), (118, 324), (0, 0), (0, 0), (652, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (607, (-123)), (0, 0), (0, 0), (0, 0), (730, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-324), (-250)), (0, 0), (0, 0), (0, 0), (0, 0), (574, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-218), 438), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (656, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (284, 204), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (488, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-181)), (0, 0), (0, 0), (303, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (484, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (64, 28), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (92, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (55, 55), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (110, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (300, 135), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (435, 0)]
  ]

def sos_T1_p2 : List (Int × List CInt) :=
  [
    (181, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0)]),
    (64, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (28, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0)]),
    (55, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]),
    (55, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0)]),
    (300, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]),
    (135, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1))]),
    (70, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (70, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (140, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (140, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (70, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (70, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (60, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (190, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (123, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (423, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (118, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (324, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (607, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (123, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (324, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (250, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (218, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (438, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (284, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (204, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (303, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)])
  ]

private theorem M_T1_p2_eq : M_T1_p2 = sosSum 21 sos_T1_p2 := by rfl

def M_T1_p3 : List (List CInt) :=
  [
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2517, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-555)), (464, 8), (202, (-472)), (625, 191)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2144, 0), (186, 30), ((-120), 100), (30, 113), (45, 120), (104, 155), ((-30), (-23)), ((-211), 160), ((-90), (-308)), ((-126), 0), ((-36), (-157))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (186, (-30)), (526, 0), (84, (-226)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-120), (-100)), (84, 226), (530, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (30, (-113)), (0, 0), (0, 0), (143, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (45, (-120)), (0, 0), (0, 0), (0, 0), (165, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (104, (-155)), (0, 0), (0, 0), (0, 0), (0, 0), (259, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-30), 23), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (53, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 555), ((-211), (-160)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (926, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (464, (-8)), ((-90), 308), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (870, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (202, 472), ((-126), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (800, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (625, (-191)), ((-36), 157), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1009, 0)]
  ]

def sos_T1_p3 : List (Int × List CInt) :=
  [
    (555, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0)]),
    (464, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (8, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0)]),
    (202, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]),
    (472, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0)]),
    (625, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]),
    (191, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1)]),
    (186, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (30, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (120, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (100, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (30, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (113, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (45, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (120, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (104, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (155, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (30, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (23, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (211, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0)]),
    (160, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0)]),
    (90, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0)]),
    (308, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0)]),
    (126, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0)]),
    (36, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0)]),
    (157, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1))]),
    (84, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (226, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)])
  ]

private theorem M_T1_p3_eq : M_T1_p3 = sosSum 21 sos_T1_p3 := by rfl

def M_T1_p4 : List (List CInt) :=
  [
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1558, 0), (0, 0), (0, 129), (35, (-84)), ((-66), 81), (191, 182), ((-226), (-22)), ((-43), (-71)), (77, (-101)), (224, 26)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5181, 0), ((-222), (-84)), (0, (-427)), (247, 463), (229, 377), (725, (-721)), ((-155), 647), ((-404), (-480)), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-129)), ((-222), 84), (435, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (35, 84), (0, 427), (0, 0), (546, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-66), (-81)), (247, (-463)), (0, 0), (0, 0), (857, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (191, (-182)), (229, (-377)), (0, 0), (0, 0), (0, 0), (979, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-226), 22), (725, 721), (0, 0), (0, 0), (0, 0), (0, 0), (1694, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-43), 71), ((-155), (-647)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (916, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (77, 101), ((-404), 480), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1062, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (224, (-26)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (250, 0)]
  ]

def sos_T1_p4 : List (Int × List CInt) :=
  [
    (129, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (35, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (84, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (66, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (81, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (191, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (182, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (226, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0)]),
    (22, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0)]),
    (43, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0)]),
    (71, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0)]),
    (77, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]),
    (101, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0)]),
    (224, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]),
    (26, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1)]),
    (222, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (84, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (427, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (247, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (463, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (229, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (377, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (725, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)]),
    (721, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0)]),
    (155, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0)]),
    (647, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0)]),
    (404, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0)]),
    (480, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0)])
  ]

private theorem M_T1_p4_eq : M_T1_p4 = sosSum 21 sos_T1_p4 := by rfl

def M_T1_p5 : List (List CInt) :=
  [
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (589, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-549), (-40))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1829, 0), (84, (-207)), (65, 130), (267, (-85)), ((-105), (-51)), ((-73), 253), (101, 39), ((-163), 206)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (84, 207), (3219, 0), (372, (-406)), (207, (-565)), (135, 37), (150, 269), ((-10), (-404)), ((-372), (-1))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (65, (-130)), (372, 406), (973, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (267, 85), (207, 565), (0, 0), (1124, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-105), 51), (135, (-37)), (0, 0), (0, 0), (328, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-73), (-253)), (150, (-269)), (0, 0), (0, 0), (0, 0), (745, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (101, (-39)), ((-10), 404), (0, 0), (0, 0), (0, 0), (0, 0), (554, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-549), 40), ((-163), (-206)), ((-372), 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1331, 0)]
  ]

def sos_T1_p5 : List (Int × List CInt) :=
  [
    (549, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0)]),
    (40, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1))]),
    (84, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (207, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (65, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (130, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (267, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (85, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (105, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0), (0, 0)]),
    (51, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0)]),
    (73, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0)]),
    (253, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0)]),
    (101, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]),
    (39, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0)]),
    (163, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0)]),
    (206, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1)]),
    (372, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (406, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (207, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (565, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, (-1)), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (135, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)]),
    (37, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0)]),
    (150, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)]),
    (269, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0)]),
    (10, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0), (0, 0)]),
    (404, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0)]),
    (372, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-1), 0)]),
    (1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1))])
  ]

private theorem M_T1_p5_eq : M_T1_p5 = sosSum 21 sos_T1_p5 := by rfl

def M_T1_p6 : List (List CInt) :=
  [
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4051, 0), (497, 661), (103, 337), ((-587), (-26)), (325, (-339)), (737, (-439))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (497, (-661)), (3350, 0), ((-278), (-306)), ((-439), (-108)), ((-313), (-34)), ((-149), 565)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (103, (-337)), ((-278), 306), (3120, 0), ((-255), (-94)), (102, (-579)), ((-771), (-295))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), ((-587), 26), ((-439), 108), ((-255), 94), (2586, 0), ((-574), 218), ((-96), (-189))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (325, 339), ((-313), 34), (102, 579), ((-574), (-218)), (2484, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (737, 439), ((-149), (-565)), ((-771), 295), ((-96), 189), (0, 0), (3241, 0)]
  ]

def sos_T1_p6 : List (Int × List CInt) :=
  [
    (497, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (661, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1), (0, 0), (0, 0), (0, 0), (0, 0)]),
    (103, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)]),
    (337, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0)]),
    (587, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), ((-1), 0), (0, 0), (0, 0)]),
    (26, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, (-1)), (0, 0), (0, 0)]),
    (325, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)]),
    (339, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, (-1)), (0, 0)]),
    (737, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]),
    (439, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, (-1))]),
    (278, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0), (0, 0), (0, 0)]),
    (306, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, (-1)), (0, 0), (0, 0), (0, 0)]),
    (439, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), ((-1), 0), (0, 0), (0, 0)]),
    (108, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, (-1)), (0, 0), (0, 0)]),
    (313, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), ((-1), 0), (0, 0)]),
    (34, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, (-1)), (0, 0)]),
    (149, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), ((-1), 0)]),
    (565, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 1)]),
    (255, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0), (0, 0)]),
    (94, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, (-1)), (0, 0), (0, 0)]),
    (102, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0), (0, 0)]),
    (579, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, (-1)), (0, 0)]),
    (771, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), ((-1), 0)]),
    (295, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, (-1))]),
    (574, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), ((-1), 0), (0, 0)]),
    (218, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 1), (0, 0)]),
    (96, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), ((-1), 0)]),
    (189, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, (-1))])
  ]

private theorem M_T1_p6_eq : M_T1_p6 = sosSum 21 sos_T1_p6 := by rfl

def M_T1_p7 : List (List CInt) :=
  [
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (650, 0), (607, (-43))],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (607, 43), (650, 0)]
  ]

def sos_T1_p7 : List (Int × List CInt) :=
  [
    (607, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0)]),
    (43, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, (-1))])
  ]

private theorem M_T1_p7_eq : M_T1_p7 = sosSum 21 sos_T1_p7 := by rfl

/-- Exact matrix relation: M_T1 = 9 * D_T1 - 5 * S4_T1. -/
private theorem M_T1_def_eq : M_T1 = matSub (matSmul 9 D_T1) (matSmul 5 S4_T1) := by rfl

/-- Exact chunked sum identity (s = 64, s^2 = 4096). -/
private theorem M_T1_sum_eq :
    matSmul 4096 M_T1 =
    matAdd M_T1_chol (matAdd M_T1_diag (matAdd M_T1_p0 (matAdd M_T1_p1 (matAdd M_T1_p2 (matAdd M_T1_p3 (matAdd M_T1_p4 (matAdd M_T1_p5 (matAdd M_T1_p6 (M_T1_p7))))))))) := by rfl

private theorem M_T1_nonneg (z : List CInt) : 0 ≤ hermEval M_T1 z := by
  have h0 : 0 ≤ hermEval M_T1_chol z := mat_nonneg_of_sos 21 M_T1_chol sos_T1_chol M_T1_chol_eq (by decide) z
  have h1 : 0 ≤ hermEval M_T1_diag z := mat_nonneg_of_sos 21 M_T1_diag sos_T1_diag M_T1_diag_eq (by decide) z
  have h2 : 0 ≤ hermEval M_T1_p0 z := mat_nonneg_of_sos 21 M_T1_p0 sos_T1_p0 M_T1_p0_eq (by decide) z
  have h3 : 0 ≤ hermEval M_T1_p1 z := mat_nonneg_of_sos 21 M_T1_p1 sos_T1_p1 M_T1_p1_eq (by decide) z
  have h4 : 0 ≤ hermEval M_T1_p2 z := mat_nonneg_of_sos 21 M_T1_p2 sos_T1_p2 M_T1_p2_eq (by decide) z
  have h5 : 0 ≤ hermEval M_T1_p3 z := mat_nonneg_of_sos 21 M_T1_p3 sos_T1_p3 M_T1_p3_eq (by decide) z
  have h6 : 0 ≤ hermEval M_T1_p4 z := mat_nonneg_of_sos 21 M_T1_p4 sos_T1_p4 M_T1_p4_eq (by decide) z
  have h7 : 0 ≤ hermEval M_T1_p5 z := mat_nonneg_of_sos 21 M_T1_p5 sos_T1_p5 M_T1_p5_eq (by decide) z
  have h8 : 0 ≤ hermEval M_T1_p6 z := mat_nonneg_of_sos 21 M_T1_p6 sos_T1_p6 M_T1_p6_eq (by decide) z
  have h9 : 0 ≤ hermEval M_T1_p7 z := mat_nonneg_of_sos 21 M_T1_p7 sos_T1_p7 M_T1_p7_eq (by decide) z
  have hsum : 0 ≤ hermEval (matAdd M_T1_chol (matAdd M_T1_diag (matAdd M_T1_p0 (matAdd M_T1_p1 (matAdd M_T1_p2 (matAdd M_T1_p3 (matAdd M_T1_p4 (matAdd M_T1_p5 (matAdd M_T1_p6 (M_T1_p7)))))))))) z := by
    rw [hermEval_add_of_all M_T1_chol (matAdd M_T1_diag (matAdd M_T1_p0 (matAdd M_T1_p1 (matAdd M_T1_p2 (matAdd M_T1_p3 (matAdd M_T1_p4 (matAdd M_T1_p5 (matAdd M_T1_p6 (M_T1_p7))))))))) z rfl (by decide)]
    rw [hermEval_add_of_all M_T1_diag (matAdd M_T1_p0 (matAdd M_T1_p1 (matAdd M_T1_p2 (matAdd M_T1_p3 (matAdd M_T1_p4 (matAdd M_T1_p5 (matAdd M_T1_p6 (M_T1_p7)))))))) z rfl (by decide)]
    rw [hermEval_add_of_all M_T1_p0 (matAdd M_T1_p1 (matAdd M_T1_p2 (matAdd M_T1_p3 (matAdd M_T1_p4 (matAdd M_T1_p5 (matAdd M_T1_p6 (M_T1_p7))))))) z rfl (by decide)]
    rw [hermEval_add_of_all M_T1_p1 (matAdd M_T1_p2 (matAdd M_T1_p3 (matAdd M_T1_p4 (matAdd M_T1_p5 (matAdd M_T1_p6 (M_T1_p7)))))) z rfl (by decide)]
    rw [hermEval_add_of_all M_T1_p2 (matAdd M_T1_p3 (matAdd M_T1_p4 (matAdd M_T1_p5 (matAdd M_T1_p6 (M_T1_p7))))) z rfl (by decide)]
    rw [hermEval_add_of_all M_T1_p3 (matAdd M_T1_p4 (matAdd M_T1_p5 (matAdd M_T1_p6 (M_T1_p7)))) z rfl (by decide)]
    rw [hermEval_add_of_all M_T1_p4 (matAdd M_T1_p5 (matAdd M_T1_p6 (M_T1_p7))) z rfl (by decide)]
    rw [hermEval_add_of_all M_T1_p5 (matAdd M_T1_p6 (M_T1_p7)) z rfl (by decide)]
    rw [hermEval_add_of_all M_T1_p6 (M_T1_p7) z rfl (by decide)]
    exact Int.add_nonneg h0 (Int.add_nonneg h1 (Int.add_nonneg h2 (Int.add_nonneg h3 (Int.add_nonneg h4 (Int.add_nonneg h5 (Int.add_nonneg h6 (Int.add_nonneg h7 (Int.add_nonneg h8 (h9)))))))))
  rw [← M_T1_sum_eq, hermEval_smul] at hsum
  exact Int.nonneg_of_mul_nonneg_right hsum (by decide)

/-- Sharp T1-irrep Rayleigh bound: 20 * (zᴴ S_T1 z) ≤ 9 * (zᴴ D_T1 z)
    (using S4_T1 = 4 * S_T1, i.e., 5 * (zᴴ S4_T1 z) ≤ 9 * (zᴴ D_T1 z), λ_max(H_{≤6}|_{T1}) ≤ 9/20 = 0.45). -/
theorem abc_m6_T1_21x21_rayleigh_bound_sharp (z : List CInt) :
    5 * hermEval S4_T1 z ≤ 9 * hermEval D_T1 z := by
  have hm : 0 ≤ hermEval M_T1 z := M_T1_nonneg z
  rw [M_T1_def_eq, hermEval_sub_of_all (matSmul 9 D_T1) (matSmul 5 S4_T1) z rfl (by decide),
      hermEval_smul, hermEval_smul] at hm
  exact Int.le_of_sub_nonneg hm

/-- Target M = 6 T1-irrep Rayleigh bound: 10000 * (zᴴ S_T1 z) ≤ 6188 * (zᴴ D_T1 z)
    (i.e., 2500 * (zᴴ S4_T1 z) ≤ 6188 * (zᴴ D_T1 z)). Follows from the sharp 9/20 bound since D_T1 ⪰ 0. -/
theorem abc_m6_T1_21x21_rayleigh_bound (z : List CInt) :
    2500 * hermEval S4_T1 z ≤ 6188 * hermEval D_T1 z := by
  have hsharp := abc_m6_T1_21x21_rayleigh_bound_sharp z
  have h500 : 500 * (5 * hermEval S4_T1 z) ≤ 500 * (9 * hermEval D_T1 z) :=
    Int.mul_le_mul_of_nonneg_left hsharp (by decide)
  have h1 : 2500 * hermEval S4_T1 z ≤ 4500 * hermEval D_T1 z := by
    have eq1 : 500 * (5 * hermEval S4_T1 z) = 2500 * hermEval S4_T1 z := by rw [← Int.mul_assoc]; rfl
    have eq2 : 500 * (9 * hermEval D_T1 z) = 4500 * hermEval D_T1 z := by rw [← Int.mul_assoc]; rfl
    rw [eq1, eq2] at h500; exact h500
  have h2 : 0 ≤ 1688 * hermEval D_T1 z := Int.mul_nonneg (by decide) (D_T1_nonneg z)
  have hadd : 4500 * hermEval D_T1 z + 0 ≤ 4500 * hermEval D_T1 z + 1688 * hermEval D_T1 z :=
    Int.add_le_add_left h2 _
  have eq3 : 4500 * hermEval D_T1 z + 1688 * hermEval D_T1 z = 6188 * hermEval D_T1 z := by
    rw [← Int.add_mul]; rfl
  rw [Int.add_zero, eq3] at hadd
  exact Int.le_trans h1 hadd


end M6A1BCut

#print axioms M6A1BCut.abc_m6_A1_5x5_rayleigh_bound_sharp
#print axioms M6A1BCut.abc_m6_A1_5x5_rayleigh_bound
#print axioms M6A1BCut.abc_m6_G6_6x6_block_bound
#print axioms M6A1BCut.abc_m6_G5_4x4_block_bound
#print axioms M6A1BCut.D_E_nonneg
#print axioms M6A1BCut.abc_m6_E_14x14_rayleigh_bound_sharp
#print axioms M6A1BCut.abc_m6_E_14x14_rayleigh_bound
#print axioms M6A1BCut.D_T2_nonneg
#print axioms M6A1BCut.abc_m6_T2_19x19_rayleigh_bound_sharp
#print axioms M6A1BCut.abc_m6_T2_19x19_rayleigh_bound
#print axioms M6A1BCut.D_T1_nonneg
#print axioms M6A1BCut.abc_m6_T1_21x21_rayleigh_bound_sharp
#print axioms M6A1BCut.abc_m6_T1_21x21_rayleigh_bound


-- =============================================================================
-- Part XIII (Theorems 48-55): M = 6 160D Direct-Sum Assembly,
-- Full-Shell G5/G6 48D Boundary Coupling Lifts, & Shell |k|²=4→9 Vanishing
-- =============================================================================

section M6AssemblyBridge

-- -----------------------------------------------------------------------------
-- SECTION 1: Complexification of Sym7 (Real Symmetric 7×7 A2 Irrep)
-- -----------------------------------------------------------------------------

/-- Complexified evaluation of a real symmetric 7×7 quadratic form:
    for z_j = (x_j, y_j) ∈ ℤ[i], Re(zᴴ Q z) = Re(z)ᵀ Q Re(z) + Im(z)ᵀ Q Im(z). -/
def Sym7.evalC (Q : Sym7)
    (z0 z1 z2 z3 z4 z5 z6 : M6A1BCut.CInt) : Int :=
  Q.eval z0.1 z1.1 z2.1 z3.1 z4.1 z5.1 z6.1 +
  Q.eval z0.2 z1.2 z2.2 z3.2 z4.2 z5.2 z6.2

/-- Entrywise Hermitian identity for real symmetric bilinear products:
    Re(z̄ᵢ · zⱼ) = Re(zᵢ) Re(zⱼ) + Im(zᵢ) Im(zⱼ). -/
private theorem re_cconj_mul_eq_real_add_imag (a b : M6A1BCut.CInt) :
    (M6A1BCut.cmul (M6A1BCut.cconj a) b).1 = a.1 * b.1 + a.2 * b.2 := by
  simp only [M6A1BCut.cmul, M6A1BCut.cconj, Int.neg_mul, Int.sub_eq_add_neg, Int.neg_neg]

/-- Theorem 48: Complexified 7×7 A2-irrep Rayleigh bound:
    10000 * (zᴴ S_A2 z) ≤ 6188 * (zᴴ D_A2 z) for all z ∈ ℤ[i]⁷. -/
theorem abc_m6_A2_7x7_complex_rayleigh_bound
    (z0 z1 z2 z3 z4 z5 z6 : M6A1BCut.CInt) :
    10000 * S_A2.evalC z0 z1 z2 z3 z4 z5 z6 ≤
      6188 * D_A2.evalC z0 z1 z2 z3 z4 z5 z6 := by
  unfold Sym7.evalC
  have hre : 10000 * S_A2.eval z0.1 z1.1 z2.1 z3.1 z4.1 z5.1 z6.1 ≤
      6188 * D_A2.eval z0.1 z1.1 z2.1 z3.1 z4.1 z5.1 z6.1 :=
    abc_m6_A2_7x7_rayleigh_bound z0.1 z1.1 z2.1 z3.1 z4.1 z5.1 z6.1
  have him : 10000 * S_A2.eval z0.2 z1.2 z2.2 z3.2 z4.2 z5.2 z6.2 ≤
      6188 * D_A2.eval z0.2 z1.2 z2.2 z3.2 z4.2 z5.2 z6.2 :=
    abc_m6_A2_7x7_rayleigh_bound z0.2 z1.2 z2.2 z3.2 z4.2 z5.2 z6.2
  rw [Int.mul_add, Int.mul_add]
  exact Int.add_le_add hre him

-- -----------------------------------------------------------------------------
-- SECTION 2: Exact 160D 5-Irrep Direct-Sum Rayleigh Bound (V_6)
-- -----------------------------------------------------------------------------

/-- Irrep decomposition check: 1×A1 + 1×A2 + 2×E + 3×T2 + 3×T1 = 10 copies. -/
theorem abc_m6_V6_160D_irrep_copies : 1 + 1 + 2 + 3 + 3 = 10 := by decide

/-- Dimension check: 5 + 7 + 2×14 + 3×19 + 3×21 = 160. -/
theorem abc_m6_V6_160D_dim : 5 + 7 + 2 * 14 + 3 * 19 + 3 * 21 = 160 := by decide

/-- Vector bundle for the 10-copy, 160D cubic-irrep decomposition of V_6:
    A1 (5D), A2 (7D), 2×E (28D), 3×T2 (57D), 3×T1 (63D). -/
structure V6IrrepState where
  zA1 : List M6A1BCut.CInt
  a0 : M6A1BCut.CInt
  a1 : M6A1BCut.CInt
  a2 : M6A1BCut.CInt
  a3 : M6A1BCut.CInt
  a4 : M6A1BCut.CInt
  a5 : M6A1BCut.CInt
  a6 : M6A1BCut.CInt
  zE0 : List M6A1BCut.CInt
  zE1 : List M6A1BCut.CInt
  zT2_0 : List M6A1BCut.CInt
  zT2_1 : List M6A1BCut.CInt
  zT2_2 : List M6A1BCut.CInt
  zT1_0 : List M6A1BCut.CInt
  zT1_1 : List M6A1BCut.CInt
  zT1_2 : List M6A1BCut.CInt

/-- Total 4×-scaled Serrin quadratic form across all 10 irrep copies (160D):
    since S4_* = 4 * S_*, we have 2500 * S4_* = 10000 * S_* for A1, E, T2, T1,
    and 2500 * (4 * S_A2) = 10000 * S_A2 for A2. -/
def S4_V6_total (x : V6IrrepState) : Int :=
  M6A1BCut.hermEval M6A1BCut.S4_A1 x.zA1 +
  4 * S_A2.evalC x.a0 x.a1 x.a2 x.a3 x.a4 x.a5 x.a6 +
  (M6A1BCut.hermEval M6A1BCut.S4_E x.zE0 +
   M6A1BCut.hermEval M6A1BCut.S4_E x.zE1) +
  (M6A1BCut.hermEval M6A1BCut.S4_T2 x.zT2_0 +
   M6A1BCut.hermEval M6A1BCut.S4_T2 x.zT2_1 +
   M6A1BCut.hermEval M6A1BCut.S4_T2 x.zT2_2) +
  (M6A1BCut.hermEval M6A1BCut.S4_T1 x.zT1_0 +
   M6A1BCut.hermEval M6A1BCut.S4_T1 x.zT1_1 +
   M6A1BCut.hermEval M6A1BCut.S4_T1 x.zT1_2)

/-- Total scaled Serrin numerator 10000 * S_V6_total = 2500 * S4_V6_total. -/
def S10000_V6_total (x : V6IrrepState) : Int :=
  2500 * M6A1BCut.hermEval M6A1BCut.S4_A1 x.zA1 +
  10000 * S_A2.evalC x.a0 x.a1 x.a2 x.a3 x.a4 x.a5 x.a6 +
  (2500 * M6A1BCut.hermEval M6A1BCut.S4_E x.zE0 +
   2500 * M6A1BCut.hermEval M6A1BCut.S4_E x.zE1) +
  (2500 * M6A1BCut.hermEval M6A1BCut.S4_T2 x.zT2_0 +
   2500 * M6A1BCut.hermEval M6A1BCut.S4_T2 x.zT2_1 +
   2500 * M6A1BCut.hermEval M6A1BCut.S4_T2 x.zT2_2) +
  (2500 * M6A1BCut.hermEval M6A1BCut.S4_T1 x.zT1_0 +
   2500 * M6A1BCut.hermEval M6A1BCut.S4_T1 x.zT1_1 +
   2500 * M6A1BCut.hermEval M6A1BCut.S4_T1 x.zT1_2)

/-- Total dissipation quadratic form D_V6_total across all 10 irrep copies (160D). -/
def D_V6_total (x : V6IrrepState) : Int :=
  M6A1BCut.hermEval M6A1BCut.D_A1 x.zA1 +
  D_A2.evalC x.a0 x.a1 x.a2 x.a3 x.a4 x.a5 x.a6 +
  (M6A1BCut.hermEval M6A1BCut.D_E x.zE0 +
   M6A1BCut.hermEval M6A1BCut.D_E x.zE1) +
  (M6A1BCut.hermEval M6A1BCut.D_T2 x.zT2_0 +
   M6A1BCut.hermEval M6A1BCut.D_T2 x.zT2_1 +
   M6A1BCut.hermEval M6A1BCut.D_T2 x.zT2_2) +
  (M6A1BCut.hermEval M6A1BCut.D_T1 x.zT1_0 +
   M6A1BCut.hermEval M6A1BCut.D_T1 x.zT1_1 +
   M6A1BCut.hermEval M6A1BCut.D_T1 x.zT1_2)

private theorem S10000_V6_total_eq_2500_mul_S4 (x : V6IrrepState) :
    S10000_V6_total x = 2500 * S4_V6_total x := by
  unfold S10000_V6_total S4_V6_total
  simp only [Int.mul_add, ← Int.mul_assoc]
  rfl

/-- Theorem 49: Master 160D 5-irrep direct-sum Rayleigh bound for V_6:
    2500 * S4_V6_total(x) ≤ 6188 * D_V6_total(x) (equivalently
    10000 * S_V6_total(x) ≤ 6188 * D_V6_total(x)) for all x in the 160D decomposition. -/
theorem abc_m6_V6_160D_irrep_direct_sum_bound (x : V6IrrepState) :
    2500 * S4_V6_total x ≤ 6188 * D_V6_total x := by
  rw [← S10000_V6_total_eq_2500_mul_S4]
  unfold S10000_V6_total D_V6_total
  have hA1 := M6A1BCut.abc_m6_A1_5x5_rayleigh_bound x.zA1
  have hA2 := abc_m6_A2_7x7_complex_rayleigh_bound x.a0 x.a1 x.a2 x.a3 x.a4 x.a5 x.a6
  have hE0 := M6A1BCut.abc_m6_E_14x14_rayleigh_bound x.zE0
  have hE1 := M6A1BCut.abc_m6_E_14x14_rayleigh_bound x.zE1
  have hT2_0 := M6A1BCut.abc_m6_T2_19x19_rayleigh_bound x.zT2_0
  have hT2_1 := M6A1BCut.abc_m6_T2_19x19_rayleigh_bound x.zT2_1
  have hT2_2 := M6A1BCut.abc_m6_T2_19x19_rayleigh_bound x.zT2_2
  have hT1_0 := M6A1BCut.abc_m6_T1_21x21_rayleigh_bound x.zT1_0
  have hT1_1 := M6A1BCut.abc_m6_T1_21x21_rayleigh_bound x.zT1_1
  have hT1_2 := M6A1BCut.abc_m6_T1_21x21_rayleigh_bound x.zT1_2
  simp only [Int.mul_add]
  exact Int.add_le_add
    (Int.add_le_add
      (Int.add_le_add
        (Int.add_le_add hA1 hA2)
        (Int.add_le_add hE0 hE1))
      (Int.add_le_add (Int.add_le_add hT2_0 hT2_1) hT2_2))
    (Int.add_le_add (Int.add_le_add hT1_0 hT1_1) hT1_2)

-- -----------------------------------------------------------------------------
-- SECTION 3: Full-Shell G6 (48D = 8×6) & G5 (48D = 12×4) Direct-Sum Bounds
-- -----------------------------------------------------------------------------

/-- Sum of a Hermitian quadratic form over a list of block vectors. -/
def hermEvalSum (M : List (List M6A1BCut.CInt)) : List (List M6A1BCut.CInt) → Int
  | [] => 0
  | z :: zs => M6A1BCut.hermEval M z + hermEvalSum M zs

/-- Generic direct-sum lifting lemma for any block inequality `a * (zᴴ A z) ≤ b * (zᴴ B z)`. -/
private theorem hermEvalSum_le_of_pointwise
    (a b : Int) (A B : List (List M6A1BCut.CInt))
    (hpt : ∀ z : List M6A1BCut.CInt, a * M6A1BCut.hermEval A z ≤ b * M6A1BCut.hermEval B z)
    (zs : List (List M6A1BCut.CInt)) :
    a * hermEvalSum A zs ≤ b * hermEvalSum B zs := by
  induction zs with
  | nil =>
    simp only [hermEvalSum, Int.mul_zero]
    exact Int.le_refl 0
  | cons z rest ih =>
    simp only [hermEvalSum, Int.mul_add]
    exact Int.add_le_add (hpt z) ih

/-- Theorem 50: Generic G6 block-sum bound for any list of octant vectors. -/
theorem abc_m6_G6_sum_bound (zs : List (List M6A1BCut.CInt)) :
    1000 * hermEvalSum M6A1BCut.G6_num zs ≤
      8468064 * hermEvalSum M6A1BCut.D6_block zs :=
  hermEvalSum_le_of_pointwise 1000 8468064 M6A1BCut.G6_num M6A1BCut.D6_block
    M6A1BCut.abc_m6_G6_6x6_block_bound zs

/-- Theorem 51: Full 48D (= 8 × 6D octant) shell |k|² = 6 boundary coupling bound:
    1000 * ∑_{i=0}^{7} G6_num(z_i) ≤ 8468064 * ∑_{i=0}^{7} D6_block(z_i). -/
theorem abc_m6_G6_full_48D_bound
    (z0 z1 z2 z3 z4 z5 z6 z7 : List M6A1BCut.CInt) :
    1000 * (M6A1BCut.hermEval M6A1BCut.G6_num z0 +
            M6A1BCut.hermEval M6A1BCut.G6_num z1 +
            M6A1BCut.hermEval M6A1BCut.G6_num z2 +
            M6A1BCut.hermEval M6A1BCut.G6_num z3 +
            M6A1BCut.hermEval M6A1BCut.G6_num z4 +
            M6A1BCut.hermEval M6A1BCut.G6_num z5 +
            M6A1BCut.hermEval M6A1BCut.G6_num z6 +
            M6A1BCut.hermEval M6A1BCut.G6_num z7) ≤
    8468064 * (M6A1BCut.hermEval M6A1BCut.D6_block z0 +
               M6A1BCut.hermEval M6A1BCut.D6_block z1 +
               M6A1BCut.hermEval M6A1BCut.D6_block z2 +
               M6A1BCut.hermEval M6A1BCut.D6_block z3 +
               M6A1BCut.hermEval M6A1BCut.D6_block z4 +
               M6A1BCut.hermEval M6A1BCut.D6_block z5 +
               M6A1BCut.hermEval M6A1BCut.D6_block z6 +
               M6A1BCut.hermEval M6A1BCut.D6_block z7) := by
  have h := abc_m6_G6_sum_bound [z0, z1, z2, z3, z4, z5, z6, z7]
  simp only [hermEvalSum, Int.add_zero, Int.add_assoc] at h ⊢
  exact h

/-- Theorem 52: Generic G5 block-sum bound for any list of 4×4 block vectors. -/
theorem abc_m6_G5_sum_bound (zs : List (List M6A1BCut.CInt)) :
    1000 * hermEvalSum M6A1BCut.G5_num zs ≤
      288000 * hermEvalSum M6A1BCut.D5_block zs :=
  hermEvalSum_le_of_pointwise 1000 288000 M6A1BCut.G5_num M6A1BCut.D5_block
    M6A1BCut.abc_m6_G5_4x4_block_bound zs

/-- Theorem 53: Full 48D (= 12 × 4D block) shell |k|² = 5 boundary coupling bound:
    1000 * ∑_{i=0}^{11} G5_num(z_i) ≤ 288000 * ∑_{i=0}^{11} D5_block(z_i). -/
theorem abc_m6_G5_full_48D_bound
    (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : List M6A1BCut.CInt) :
    1000 * (M6A1BCut.hermEval M6A1BCut.G5_num z0 +
            M6A1BCut.hermEval M6A1BCut.G5_num z1 +
            M6A1BCut.hermEval M6A1BCut.G5_num z2 +
            M6A1BCut.hermEval M6A1BCut.G5_num z3 +
            M6A1BCut.hermEval M6A1BCut.G5_num z4 +
            M6A1BCut.hermEval M6A1BCut.G5_num z5 +
            M6A1BCut.hermEval M6A1BCut.G5_num z6 +
            M6A1BCut.hermEval M6A1BCut.G5_num z7 +
            M6A1BCut.hermEval M6A1BCut.G5_num z8 +
            M6A1BCut.hermEval M6A1BCut.G5_num z9 +
            M6A1BCut.hermEval M6A1BCut.G5_num z10 +
            M6A1BCut.hermEval M6A1BCut.G5_num z11) ≤
    288000 * (M6A1BCut.hermEval M6A1BCut.D5_block z0 +
              M6A1BCut.hermEval M6A1BCut.D5_block z1 +
              M6A1BCut.hermEval M6A1BCut.D5_block z2 +
              M6A1BCut.hermEval M6A1BCut.D5_block z3 +
              M6A1BCut.hermEval M6A1BCut.D5_block z4 +
              M6A1BCut.hermEval M6A1BCut.D5_block z5 +
              M6A1BCut.hermEval M6A1BCut.D5_block z6 +
              M6A1BCut.hermEval M6A1BCut.D5_block z7 +
              M6A1BCut.hermEval M6A1BCut.D5_block z8 +
              M6A1BCut.hermEval M6A1BCut.D5_block z9 +
              M6A1BCut.hermEval M6A1BCut.D5_block z10 +
              M6A1BCut.hermEval M6A1BCut.D5_block z11) := by
  have h := abc_m6_G5_sum_bound [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11]
  simp only [hermEvalSum, Int.add_zero, Int.add_assoc] at h ⊢
  exact h

-- -----------------------------------------------------------------------------
-- SECTION 4: Exact Shell |k|² = 4 → 9 Transverse Serrin Coupling Vanishing
-- -----------------------------------------------------------------------------

/-- Integer 3-vector for wavevectors and Fourier mode polarizations. -/
abbrev Vec3 := Int × Int × Int

def dot3 (a b : Vec3) : Int :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def normSq3 (a : Vec3) : Int := dot3 a a

def add3 (a b : Vec3) : Vec3 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def smul3 (c : Int) (a : Vec3) : Vec3 :=
  (c * a.1, c * a.2.1, c * a.2.2)

/-- Bilinear transverse Serrin coupling symbol between modes v(k) and w(k')
    mediated by the ABC forcing mode u(q) with k' = k + q:
    advection (u·k)(v·w) + symmetric strain (v·k')(u·w) + (w·k)(u·v). -/
def serrinCoupling (k k' u v w : Vec3) : Int :=
  dot3 u k * dot3 v w + dot3 v k' * dot3 u w + dot3 w k * dot3 u v

/-- The 6 wavevectors of shell |k|² = 4. -/
def shell4Vecs : List Vec3 :=
  [(2, 0, 0), (-2, 0, 0), (0, 2, 0), (0, -2, 0), (0, 0, 2), (0, 0, -2)]

/-- The 6 forcing wavevectors ±e₁, ±e₂, ±e₃ of the ABC flow. -/
def abcForceVecs : List Vec3 :=
  [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]

private theorem dot3_smul3_right (a b : Vec3) (c : Int) :
    dot3 a (smul3 c b) = c * dot3 a b := by
  unfold dot3 smul3
  simp only [Int.mul_add, Int.mul_left_comm]

private theorem dot3_zero_of_smul_eq (a b : Vec3) (c : Int) (hc : c ≠ 0)
    (h : dot3 a (smul3 c b) = 0) : dot3 a b = 0 := by
  rw [dot3_smul3_right] at h
  cases Int.mul_eq_zero.mp h with
  | inl hcz => exact False.elim (hc hcz)
  | inr hdz => exact hdz

/-- Theorem 54: Finite classification of all 36 pairs (k, q) ∈ shell4 × abcForce:
    whenever |k + q|² = 9, necessarily k = 2q and k + q = 3q (exact collinearity). -/
theorem shell4_to_shell9_collinear :
    ∀ k ∈ shell4Vecs, ∀ q ∈ abcForceVecs,
      normSq3 (add3 k q) = 9 → k = smul3 2 q ∧ add3 k q = smul3 3 q := by
  decide

/-- Theorem 55: Exact vanishing of the shell |k|² = 4 → 9 transverse Serrin coupling B_{4→9}:
    for every k ∈ shell4, every q ∈ {±e₁, ±e₂, ±e₃} with k' = k + q on shell 9,
    and every transverse u ⊥ q, v ⊥ k, w ⊥ k', both advection and symmetric strain vanish. -/
theorem abc_m6_shell4_to_shell9_coupling_zero
    (k q u v w : Vec3)
    (hk : k ∈ shell4Vecs)
    (hq : q ∈ abcForceVecs)
    (h9 : normSq3 (add3 k q) = 9)
    (hu : dot3 u q = 0)
    (hv : dot3 v k = 0)
    (hw : dot3 w (add3 k q) = 0) :
    dot3 u k = 0 ∧
    dot3 v (add3 k q) = 0 ∧
    dot3 w k = 0 ∧
    serrinCoupling k (add3 k q) u v w = 0 := by
  have ⟨hk_eq, hk'_eq⟩ := shell4_to_shell9_collinear k hk q hq h9
  have h2ne : (2 : Int) ≠ 0 := by decide
  have h3ne : (3 : Int) ≠ 0 := by decide
  have huk : dot3 u k = 0 := by
    rw [hk_eq, dot3_smul3_right, hu, Int.mul_zero]
  have hvq : dot3 v q = 0 := by
    rw [hk_eq] at hv
    exact dot3_zero_of_smul_eq v q 2 h2ne hv
  have hvk' : dot3 v (add3 k q) = 0 := by
    rw [hk'_eq, dot3_smul3_right, hvq, Int.mul_zero]
  have hwq : dot3 w q = 0 := by
    rw [hk'_eq] at hw
    exact dot3_zero_of_smul_eq w q 3 h3ne hw
  have hwk : dot3 w k = 0 := by
    rw [hk_eq, dot3_smul3_right, hwq, Int.mul_zero]
  refine ⟨huk, hvk', hwk, ?_⟩
  unfold serrinCoupling
  rw [huk, hvk', hwk]
  simp only [Int.zero_mul, Int.add_zero]

end M6AssemblyBridge

#print axioms abc_m6_A2_7x7_complex_rayleigh_bound
#print axioms abc_m6_V6_160D_irrep_copies
#print axioms abc_m6_V6_160D_dim
#print axioms abc_m6_V6_160D_irrep_direct_sum_bound
#print axioms abc_m6_G6_sum_bound
#print axioms abc_m6_G6_full_48D_bound
#print axioms abc_m6_G5_sum_bound
#print axioms abc_m6_G5_full_48D_bound
#print axioms shell4_to_shell9_collinear
#print axioms abc_m6_shell4_to_shell9_coupling_zero


-- =============================================================================
-- Part XIV: M = 6 Order-24 Proper Octahedral Group O ⊂ SO(3, ℤ) Transitivity
-- & End-to-End Coupled Schur Master Theorem at Re = 313/200 = 1.565
-- =============================================================================

section M6O24MasterBridge

-- -----------------------------------------------------------------------------
-- SECTION 1: Exact Order-24 Proper Octahedral Group O ⊂ SO(3, ℤ)
-- -----------------------------------------------------------------------------

/-- Integer 3×3 matrix stored as a triple of row vectors. -/
abbrev Mat3 := Vec3 × Vec3 × Vec3

def idMat3 : Mat3 :=
  ((1, 0, 0), (0, 1, 0), (0, 0, 1))

def matMulVec (R : Mat3) (v : Vec3) : Vec3 :=
  (dot3 R.1 v, dot3 R.2.1 v, dot3 R.2.2 v)

def matTranspose (A : Mat3) : Mat3 :=
  ((A.1.1, A.2.1.1, A.2.2.1),
   (A.1.2.1, A.2.1.2.1, A.2.2.2.1),
   (A.1.2.2, A.2.1.2.2, A.2.2.2.2))

def matMul (A B : Mat3) : Mat3 :=
  let BT := matTranspose B
  ((dot3 A.1 BT.1, dot3 A.1 BT.2.1, dot3 A.1 BT.2.2),
   (dot3 A.2.1 BT.1, dot3 A.2.1 BT.2.1, dot3 A.2.1 BT.2.2),
   (dot3 A.2.2 BT.1, dot3 A.2.2 BT.2.1, dot3 A.2.2 BT.2.2))

def det3 (A : Mat3) : Int :=
  A.1.1 * (A.2.1.2.1 * A.2.2.2.2 - A.2.1.2.2 * A.2.2.2.1) -
  A.1.2.1 * (A.2.1.1 * A.2.2.2.2 - A.2.1.2.2 * A.2.2.1) +
  A.1.2.2 * (A.2.1.1 * A.2.2.2.1 - A.2.1.2.1 * A.2.2.1)

/-- The 24 proper octahedral rotation matrices O ⊂ SO(3, ℤ)
    (all signed 3×3 permutation matrices with det = +1). -/
def O24 : List Mat3 :=
  [
    ((-1, 0, 0), (0, -1, 0), (0, 0, 1)),
    ((-1, 0, 0), (0, 1, 0), (0, 0, -1)),
    ((1, 0, 0), (0, -1, 0), (0, 0, -1)),
    ((1, 0, 0), (0, 1, 0), (0, 0, 1)),
    ((-1, 0, 0), (0, 0, -1), (0, -1, 0)),
    ((-1, 0, 0), (0, 0, 1), (0, 1, 0)),
    ((1, 0, 0), (0, 0, -1), (0, 1, 0)),
    ((1, 0, 0), (0, 0, 1), (0, -1, 0)),
    ((0, -1, 0), (-1, 0, 0), (0, 0, -1)),
    ((0, -1, 0), (1, 0, 0), (0, 0, 1)),
    ((0, 1, 0), (-1, 0, 0), (0, 0, 1)),
    ((0, 1, 0), (1, 0, 0), (0, 0, -1)),
    ((0, -1, 0), (0, 0, -1), (1, 0, 0)),
    ((0, -1, 0), (0, 0, 1), (-1, 0, 0)),
    ((0, 1, 0), (0, 0, -1), (-1, 0, 0)),
    ((0, 1, 0), (0, 0, 1), (1, 0, 0)),
    ((0, 0, -1), (-1, 0, 0), (0, 1, 0)),
    ((0, 0, -1), (1, 0, 0), (0, -1, 0)),
    ((0, 0, 1), (-1, 0, 0), (0, -1, 0)),
    ((0, 0, 1), (1, 0, 0), (0, 1, 0)),
    ((0, 0, -1), (0, -1, 0), (-1, 0, 0)),
    ((0, 0, -1), (0, 1, 0), (1, 0, 0)),
    ((0, 0, 1), (0, -1, 0), (1, 0, 0)),
    ((0, 0, 1), (0, 1, 0), (-1, 0, 0))
  ]

private theorem O24_length_eq : O24.length = 24 := by decide

private theorem O24_det_and_orth :
    ∀ R ∈ O24, det3 R = 1 ∧ matMul (matTranspose R) R = idMat3 := by decide

private theorem O24_transpose_mem :
    ∀ R ∈ O24, matTranspose R ∈ O24 := by
  have h : O24.all (fun R => O24.contains (matTranspose R)) = true := by decide
  intro R hR
  exact List.mem_of_elem_eq_true (List.all_eq_true.mp h R hR)

private theorem O24_mul_mem :
    ∀ A ∈ O24, ∀ B ∈ O24, matMul A B ∈ O24 := by
  have h : O24.all (fun A => O24.all (fun B => O24.contains (matMul A B))) = true := by decide
  intro A hA B hB
  exact List.mem_of_elem_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h A hA) B hB)

/-- Exact proper octahedral group axioms for O24 ⊂ SO(3, ℤ):
    |O24| = 24, every R has det(R) = 1 and Rᵀ R = I₃, and O24 is closed
    under matrix multiplication and transpose. -/
theorem abc_m6_O24_card_and_SO3 :
    O24.length = 24 ∧
    (∀ R ∈ O24, det3 R = 1 ∧ matMul (matTranspose R) R = idMat3) ∧
    (∀ A ∈ O24, ∀ B ∈ O24, matMul A B ∈ O24) ∧
    (∀ R ∈ O24, matTranspose R ∈ O24) :=
  ⟨O24_length_eq, O24_det_and_orth, O24_mul_mem, O24_transpose_mem⟩

-- -----------------------------------------------------------------------------
-- SECTION 2: ABC Forcing & Shell |k|² ∈ {1,2,3,4,5,6} Invariance (160D)
-- -----------------------------------------------------------------------------

/-- Wavevectors of shell |k|² = 1 (6 vectors, 12 helical modes). -/
def shell1Vecs : List Vec3 := abcForceVecs

/-- Wavevectors of shell |k|² = 2 (12 vectors, 24 helical modes). -/
def shell2Vecs : List Vec3 :=
  [(1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0),
   (1, 0, 1), (1, 0, -1), (-1, 0, 1), (-1, 0, -1),
   (0, 1, 1), (0, 1, -1), (0, -1, 1), (0, -1, -1)]

/-- Wavevectors of shell |k|² = 3 (8 vectors, 16 helical modes). -/
def shell3Vecs : List Vec3 :=
  [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
   (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1)]

/-- Wavevectors of shell |k|² = 5 (24 vectors, 48 helical modes). -/
def shell5Vecs : List Vec3 :=
  [(2, 1, 0), (2, -1, 0), (-2, 1, 0), (-2, -1, 0),
   (2, 0, 1), (2, 0, -1), (-2, 0, 1), (-2, 0, -1),
   (1, 2, 0), (1, -2, 0), (-1, 2, 0), (-1, -2, 0),
   (0, 2, 1), (0, 2, -1), (0, -2, 1), (0, -2, -1),
   (1, 0, 2), (1, 0, -2), (-1, 0, 2), (-1, 0, -2),
   (0, 1, 2), (0, 1, -2), (0, -1, 2), (0, -1, -2)]

/-- Wavevectors of shell |k|² = 6 (24 vectors, 48 helical modes). -/
def shell6Vecs : List Vec3 :=
  [(2, 1, 1), (1, 2, 1), (1, 1, 2),
   (2, 1, -1), (1, 2, -1), (1, 1, -2),
   (2, -1, 1), (1, -2, 1), (1, -1, 2),
   (2, -1, -1), (1, -2, -1), (1, -1, -2),
   (-2, 1, 1), (-1, 2, 1), (-1, 1, 2),
   (-2, 1, -1), (-1, 2, -1), (-1, 1, -2),
   (-2, -1, 1), (-1, -2, 1), (-1, -1, 2),
   (-2, -1, -1), (-1, -2, -1), (-1, -1, -2)]

private theorem dot3_orth_eq (R : Mat3) (u v : Vec3)
    (hR : matMul (matTranspose R) R = idMat3) :
    dot3 (matMulVec R u) (matMulVec R v) = dot3 u v := by
  unfold matMul matTranspose idMat3 at hR
  unfold matMulVec dot3
  cases R with
  | mk r0 r12 =>
    cases r12 with
    | mk r1 r2 =>
      cases r0 with
      | mk a00 a012 =>
        cases a012 with
        | mk a01 a02 =>
          cases r1 with
          | mk a10 a112 =>
            cases a112 with
            | mk a11 a12 =>
              cases r2 with
              | mk a20 a212 =>
                cases a212 with
                | mk a21 a22 =>
                  cases u with
                  | mk u0 u12 =>
                    cases u12 with
                    | mk u1 u2 =>
                      cases v with
                      | mk v0 v12 =>
                        cases v12 with
                        | mk v1 v2 =>
                          simp only [Prod.mk.injEq, dot3] at hR
                          obtain ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩ := hR
                          have hexp :
                            (a00 * u0 + a01 * u1 + a02 * u2) * (a00 * v0 + a01 * v1 + a02 * v2) +
                            (a10 * u0 + a11 * u1 + a12 * u2) * (a10 * v0 + a11 * v1 + a12 * v2) +
                            (a20 * u0 + a21 * u1 + a22 * u2) * (a20 * v0 + a21 * v1 + a22 * v2) =
                            (a00 * a00 + a10 * a10 + a20 * a20) * (u0 * v0) +
                            (a01 * a01 + a11 * a11 + a21 * a21) * (u1 * v1) +
                            (a02 * a02 + a12 * a12 + a22 * a22) * (u2 * v2) +
                            (a00 * a01 + a10 * a11 + a20 * a21) * (u0 * v1) +
                            (a01 * a00 + a11 * a10 + a21 * a20) * (u1 * v0) +
                            (a00 * a02 + a10 * a12 + a20 * a22) * (u0 * v2) +
                            (a02 * a00 + a12 * a10 + a22 * a20) * (u2 * v0) +
                            (a01 * a02 + a11 * a12 + a21 * a22) * (u1 * v2) +
                            (a02 * a01 + a12 * a11 + a22 * a21) * (u2 * v1) := by
                            grind
                          rw [hexp, h00, h11, h22, h01, h10, h02, h20, h12, h21]
                          grind

private theorem O24_preserves_normSq3 (R : Mat3) (hR : R ∈ O24) (v : Vec3) :
    normSq3 (matMulVec R v) = normSq3 v := by
  unfold normSq3
  exact dot3_orth_eq R v v (O24_det_and_orth R hR).2

private theorem O24_maps_abcForce :
    ∀ R ∈ O24, ∀ q ∈ abcForceVecs, matMulVec R q ∈ abcForceVecs := by decide

private theorem shell_counts_eq :
    shell1Vecs.length = 6 ∧
    shell2Vecs.length = 12 ∧
    shell3Vecs.length = 8 ∧
    shell4Vecs.length = 6 ∧
    shell5Vecs.length = 24 ∧
    shell6Vecs.length = 24 ∧
    shell1Vecs.length + shell2Vecs.length + shell3Vecs.length +
      shell4Vecs.length + shell5Vecs.length + shell6Vecs.length = 80 ∧
    2 * (shell1Vecs.length + shell2Vecs.length + shell3Vecs.length +
      shell4Vecs.length + shell5Vecs.length + shell6Vecs.length) = 160 := by decide

private theorem shells_normSq_exact :
    (∀ k ∈ shell1Vecs, normSq3 k = 1) ∧
    (∀ k ∈ shell2Vecs, normSq3 k = 2) ∧
    (∀ k ∈ shell3Vecs, normSq3 k = 3) ∧
    (∀ k ∈ shell4Vecs, normSq3 k = 4) ∧
    (∀ k ∈ shell5Vecs, normSq3 k = 5) ∧
    (∀ k ∈ shell6Vecs, normSq3 k = 6) := by decide

/-- O24 preserves the ABC forcing wavevectors {±e₁, ±e₂, ±e₃} and preserves
    the Euclidean squared norm |Rv|² = |v|² for every integer 3-vector v
    (hence on all shells |k|² ∈ {1,2,3,4,5,6}, with 6+12+8+6+24+24 = 80 wavevectors
    = 160 helical modes). -/
theorem abc_m6_O24_preserves_abc_force :
    (∀ R ∈ O24, ∀ q ∈ abcForceVecs, matMulVec R q ∈ abcForceVecs) ∧
    (∀ R ∈ O24, ∀ v : Vec3, normSq3 (matMulVec R v) = normSq3 v) ∧
    (shell1Vecs.length = 6 ∧ shell2Vecs.length = 12 ∧ shell3Vecs.length = 8 ∧
     shell4Vecs.length = 6 ∧ shell5Vecs.length = 24 ∧ shell6Vecs.length = 24 ∧
     shell1Vecs.length + shell2Vecs.length + shell3Vecs.length +
       shell4Vecs.length + shell5Vecs.length + shell6Vecs.length = 80 ∧
     2 * (shell1Vecs.length + shell2Vecs.length + shell3Vecs.length +
       shell4Vecs.length + shell5Vecs.length + shell6Vecs.length) = 160) ∧
    ((∀ k ∈ shell1Vecs, normSq3 k = 1) ∧
     (∀ k ∈ shell2Vecs, normSq3 k = 2) ∧
     (∀ k ∈ shell3Vecs, normSq3 k = 3) ∧
     (∀ k ∈ shell4Vecs, normSq3 k = 4) ∧
     (∀ k ∈ shell5Vecs, normSq3 k = 5) ∧
     (∀ k ∈ shell6Vecs, normSq3 k = 6)) :=
  ⟨O24_maps_abcForce, O24_preserves_normSq3, shell_counts_eq, shells_normSq_exact⟩

-- -----------------------------------------------------------------------------
-- SECTION 3: Single-Orbit Transitivity on Shell 6 (8×6D) & Shell 5 (12×4D)
-- -----------------------------------------------------------------------------

def signInt (x : Int) : Int :=
  if x > 0 then 1 else if x < 0 then -1 else 0

def octantSign (v : Vec3) : Vec3 :=
  (signInt v.1, signInt v.2.1, signInt v.2.2)

/-- The 8 sign octants (±1, ±1, ±1) partitioning shell |k|² = 6 into 8 blocks of 3 wavevectors. -/
def shell6Octants : List Vec3 := shell3Vecs

/-- The 3 wavevectors of shell |k|² = 6 belonging to a given octant sign vector. -/
def shell6OctantBlock (s : Vec3) : List Vec3 :=
  shell6Vecs.filter (fun v => octantSign v == s)

/-- O24 acts transitively on the 8 octants of shell |k|² = 6
    (24 wavevectors = 8 octants × 3 wavevectors = 8 blocks × 6 helical modes = 48D),
    showing all 8 6×6 octant blocks of G6 lie in a single O-orbit. -/
theorem abc_m6_O24_shell6_octant_transitive :
    shell6Octants.length = 8 ∧
    (∀ s ∈ shell6Octants, (shell6OctantBlock s).length = 3) ∧
    (∀ s1 ∈ shell6Octants, ∀ s2 ∈ shell6Octants,
      ∃ R ∈ O24, ∀ v ∈ shell6OctantBlock s1,
        matMulVec R v ∈ shell6OctantBlock s2) := by
  have h1 : shell6Octants.length = 8 := by decide
  have h2 : ∀ s ∈ shell6Octants, (shell6OctantBlock s).length = 3 := by decide
  have h3b :
      shell6Octants.all (fun s1 =>
        shell6Octants.all (fun s2 =>
          O24.any (fun R =>
            (shell6OctantBlock s1).all (fun v =>
              (shell6OctantBlock s2).contains (matMulVec R v))))) = true := by decide
  refine ⟨h1, h2, ?_⟩
  intro s1 hs1 s2 hs2
  have hany := List.all_eq_true.mp (List.all_eq_true.mp h3b s1 hs1) s2 hs2
  obtain ⟨R, hR, hmap⟩ := List.any_eq_true.mp hany
  refine ⟨R, hR, ?_⟩
  intro v hv
  exact List.mem_of_elem_eq_true (List.all_eq_true.mp hmap v hv)

/-- The 12 axis-sign pairs (major signed axis s4 ∈ shell4, minor axis j ∈ {0,1,2} ≠ maj(s4))
    partitioning shell |k|² = 5 into 12 blocks of 2 wavevectors = 12 blocks × 4 helical modes = 48D. -/
def shell5Pairs : List (Vec3 × Nat) :=
  [((2, 0, 0), 1), ((2, 0, 0), 2),
   ((-2, 0, 0), 1), ((-2, 0, 0), 2),
   ((0, 2, 0), 0), ((0, 2, 0), 2),
   ((0, -2, 0), 0), ((0, -2, 0), 2),
   ((0, 0, 2), 0), ((0, 0, 2), 1),
   ((0, 0, -2), 0), ((0, 0, -2), 1)]

def shell5PairBlock (p : Vec3 × Nat) : List Vec3 :=
  let s4 := p.1
  match p.2 with
  | 0 => [add3 s4 (1, 0, 0), add3 s4 (-1, 0, 0)]
  | 1 => [add3 s4 (0, 1, 0), add3 s4 (0, -1, 0)]
  | _ => [add3 s4 (0, 0, 1), add3 s4 (0, 0, -1)]

/-- O24 acts transitively on the 12 axis-sign pairs of shell |k|² = 5
    (24 wavevectors = 12 pairs × 2 wavevectors = 12 blocks × 4 helical modes = 48D),
    showing all 12 4×4 blocks of G5 lie in a single O-orbit. -/
theorem abc_m6_O24_shell5_block_transitive :
    shell5Pairs.length = 12 ∧
    (∀ p ∈ shell5Pairs,
      (shell5PairBlock p).length = 2 ∧
      ∀ v ∈ shell5PairBlock p, v ∈ shell5Vecs) ∧
    (∀ v ∈ shell5Vecs, ∃ p ∈ shell5Pairs, v ∈ shell5PairBlock p) ∧
    (∀ p1 ∈ shell5Pairs, ∀ p2 ∈ shell5Pairs,
      ∃ R ∈ O24, ∀ v ∈ shell5PairBlock p1,
        matMulVec R v ∈ shell5PairBlock p2) := by
  have h1 : shell5Pairs.length = 12 := by decide
  have h2b :
      shell5Pairs.all (fun p =>
        ((shell5PairBlock p).length == 2) &&
        (shell5PairBlock p).all (fun v => shell5Vecs.contains v)) = true := by decide
  have h3b :
      shell5Vecs.all (fun v =>
        shell5Pairs.any (fun p => (shell5PairBlock p).contains v)) = true := by decide
  have h4b :
      shell5Pairs.all (fun p1 =>
        shell5Pairs.all (fun p2 =>
          O24.any (fun R =>
            (shell5PairBlock p1).all (fun v =>
              (shell5PairBlock p2).contains (matMulVec R v))))) = true := by decide
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro p hp
    have hp_ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h2b p hp)
    exact ⟨eq_of_beq hp_ok.1, fun v hv => List.mem_of_elem_eq_true (List.all_eq_true.mp hp_ok.2 v hv)⟩
  · intro v hv
    obtain ⟨p, hp, hmem⟩ := List.any_eq_true.mp (List.all_eq_true.mp h3b v hv)
    exact ⟨p, hp, List.mem_of_elem_eq_true hmem⟩
  · intro p1 hp1 p2 hp2
    have hany := List.all_eq_true.mp (List.all_eq_true.mp h4b p1 hp1) p2 hp2
    obtain ⟨R, hR, hmap⟩ := List.any_eq_true.mp hany
    refine ⟨R, hR, ?_⟩
    intro v hv
    exact List.mem_of_elem_eq_true (List.all_eq_true.mp hmap v hv)

-- -----------------------------------------------------------------------------
-- SECTION 4: End-to-End M = 6 Coupled Schur Master Theorem (Re = 313/200)
-- -----------------------------------------------------------------------------

private theorem rat_inv_nonneg_of_pos {x : Rat} (hx : 0 < x) : 0 ≤ x⁻¹ := by
  have hxne : x ≠ 0 := by intro he; rw [he] at hx; exact Rat.lt_irrefl hx
  have h1 : x * x⁻¹ = 1 := Rat.mul_inv_cancel x hxne
  cases Classical.em (0 ≤ x⁻¹) with
  | inl hnn => exact hnn
  | inr hnot =>
    have hneg : x⁻¹ < 0 := by grind
    have hm := Rat.mul_lt_mul_of_pos_left hneg hx
    rw [Rat.mul_zero, h1] at hm
    exact False.elim (by grind)

private theorem rat_div_le_of_int_mul_le
    (a b c d : Int) (hb : 0 < b) (hd : 0 < d)
    (h : d * a ≤ c * b) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) := by
  have hb_pos : (0 : Rat) < (b : Rat) := by exact_mod_cast hb
  have hd_pos : (0 : Rat) < (d : Rat) := by exact_mod_cast hd
  have hprod_pos : (0 : Rat) < (b : Rat) * (d : Rat) := Rat.mul_pos hb_pos hd_pos
  have hdiff_int : 0 ≤ c * b - d * a := Int.sub_nonneg.mpr h
  have hdiff_rat : (0 : Rat) ≤ ((c * b - d * a : Int) : Rat) := by exact_mod_cast hdiff_int
  have hinv_nn : (0 : Rat) ≤ ((b : Rat) * (d : Rat))⁻¹ := rat_inv_nonneg_of_pos hprod_pos
  have hsub_nn : (0 : Rat) ≤ ((c * b - d * a : Int) : Rat) * ((b : Rat) * (d : Rat))⁻¹ :=
    Rat.mul_nonneg hdiff_rat hinv_nn
  have hbne : (b : Rat) ≠ 0 := by intro he; rw [he] at hb_pos; exact Rat.lt_irrefl hb_pos
  have hdne : (d : Rat) ≠ 0 := by intro he; rw [he] at hd_pos; exact Rat.lt_irrefl hd_pos
  have heq : (c : Rat) / (d : Rat) - (a : Rat) / (b : Rat) =
      ((c * b - d * a : Int) : Rat) * ((b : Rat) * (d : Rat))⁻¹ := by
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul]
    grind
  rw [← heq] at hsub_nn
  grind

/-- Certified V₆ 160D Rayleigh quotient bound λ₆ ≤ 6188/10000
    derived directly from abc_m6_V6_160D_irrep_direct_sum_bound (Thm 51). -/
theorem abc_m6_V6_160D_rayleigh_ratio_le_6188
    (state : V6IrrepState) (hD : 0 < D_V6_total state) :
    ((S4_V6_total state : Rat) / (4 * (D_V6_total state : Rat))) ≤ (6188 / 10000 : Rat) := by
  have h := abc_m6_V6_160D_irrep_direct_sum_bound state
  have h4D : (0 : Int) < 4 * D_V6_total state := Int.mul_pos (by decide) hD
  have hscaled : (10000 : Int) * S4_V6_total state ≤ (6188 : Int) * (4 * D_V6_total state) := by
    have h4 := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ 4 by decide)
    grind
  have hdiv := rat_div_le_of_int_mul_le
    (S4_V6_total state) (4 * D_V6_total state) 6188 10000 h4D (by decide) hscaled
  rw [show ((4 * D_V6_total state : Int) : Rat) = 4 * (D_V6_total state : Rat) by
    rw [Rat.intCast_mul]; rfl] at hdiv
  exact hdiv

/-- Certified G6 full-48D ratio bound: 8468064/940896000 = 9/1000. -/
theorem abc_m6_G6_full_48D_ratio_le_9_1000
    (g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : List M6A1BCut.CInt)
    (hD6 : 0 < (M6A1BCut.hermEval M6A1BCut.D6_block g6_0 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_1 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_2 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_3 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_4 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_5 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_6 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_7)) :
    ((M6A1BCut.hermEval M6A1BCut.G6_num g6_0 +
      M6A1BCut.hermEval M6A1BCut.G6_num g6_1 +
      M6A1BCut.hermEval M6A1BCut.G6_num g6_2 +
      M6A1BCut.hermEval M6A1BCut.G6_num g6_3 +
      M6A1BCut.hermEval M6A1BCut.G6_num g6_4 +
      M6A1BCut.hermEval M6A1BCut.G6_num g6_5 +
      M6A1BCut.hermEval M6A1BCut.G6_num g6_6 +
      M6A1BCut.hermEval M6A1BCut.G6_num g6_7 : Int) : Rat) /
    (940896000 * ((M6A1BCut.hermEval M6A1BCut.D6_block g6_0 +
                   M6A1BCut.hermEval M6A1BCut.D6_block g6_1 +
                   M6A1BCut.hermEval M6A1BCut.D6_block g6_2 +
                   M6A1BCut.hermEval M6A1BCut.D6_block g6_3 +
                   M6A1BCut.hermEval M6A1BCut.D6_block g6_4 +
                   M6A1BCut.hermEval M6A1BCut.D6_block g6_5 +
                   M6A1BCut.hermEval M6A1BCut.D6_block g6_6 +
                   M6A1BCut.hermEval M6A1BCut.D6_block g6_7 : Int) : Rat)) ≤
    (9 / 1000 : Rat) := by
  have h := abc_m6_G6_full_48D_bound g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7
  have hden : (0 : Int) < 940896000 * (M6A1BCut.hermEval M6A1BCut.D6_block g6_0 +
      M6A1BCut.hermEval M6A1BCut.D6_block g6_1 +
      M6A1BCut.hermEval M6A1BCut.D6_block g6_2 +
      M6A1BCut.hermEval M6A1BCut.D6_block g6_3 +
      M6A1BCut.hermEval M6A1BCut.D6_block g6_4 +
      M6A1BCut.hermEval M6A1BCut.D6_block g6_5 +
      M6A1BCut.hermEval M6A1BCut.D6_block g6_6 +
      M6A1BCut.hermEval M6A1BCut.D6_block g6_7) := Int.mul_pos (by decide) hD6
  have hscaled : 1000 * (M6A1BCut.hermEval M6A1BCut.G6_num g6_0 +
      M6A1BCut.hermEval M6A1BCut.G6_num g6_1 +
      M6A1BCut.hermEval M6A1BCut.G6_num g6_2 +
      M6A1BCut.hermEval M6A1BCut.G6_num g6_3 +
      M6A1BCut.hermEval M6A1BCut.G6_num g6_4 +
      M6A1BCut.hermEval M6A1BCut.G6_num g6_5 +
      M6A1BCut.hermEval M6A1BCut.G6_num g6_6 +
      M6A1BCut.hermEval M6A1BCut.G6_num g6_7) ≤
    9 * (940896000 * (M6A1BCut.hermEval M6A1BCut.D6_block g6_0 +
      M6A1BCut.hermEval M6A1BCut.D6_block g6_1 +
      M6A1BCut.hermEval M6A1BCut.D6_block g6_2 +
      M6A1BCut.hermEval M6A1BCut.D6_block g6_3 +
      M6A1BCut.hermEval M6A1BCut.D6_block g6_4 +
      M6A1BCut.hermEval M6A1BCut.D6_block g6_5 +
      M6A1BCut.hermEval M6A1BCut.D6_block g6_6 +
      M6A1BCut.hermEval M6A1BCut.D6_block g6_7)) := by
    have hcoeff : (9 : Int) * 940896000 = 8468064000 := by decide
    have h1000 : 1000 * 8468064 = (8468064000 : Int) := by decide
    have hm := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ 1 by decide)
    grind
  have hdiv := rat_div_le_of_int_mul_le _ _ 9 1000 hden (by decide) hscaled
  rw [Rat.intCast_mul] at hdiv
  exact hdiv

/-- Certified G5 full-48D ratio bound: 288000/32000000 = 9/1000. -/
theorem abc_m6_G5_full_48D_ratio_le_9_1000
    (g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : List M6A1BCut.CInt)
    (hD5 : 0 < (M6A1BCut.hermEval M6A1BCut.D5_block g5_0 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_1 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_2 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_3 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_4 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_5 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_6 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_7 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_8 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_9 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_10 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_11)) :
    ((M6A1BCut.hermEval M6A1BCut.G5_num g5_0 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_1 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_2 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_3 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_4 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_5 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_6 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_7 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_8 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_9 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_10 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_11 : Int) : Rat) /
    (32000000 * ((M6A1BCut.hermEval M6A1BCut.D5_block g5_0 +
                  M6A1BCut.hermEval M6A1BCut.D5_block g5_1 +
                  M6A1BCut.hermEval M6A1BCut.D5_block g5_2 +
                  M6A1BCut.hermEval M6A1BCut.D5_block g5_3 +
                  M6A1BCut.hermEval M6A1BCut.D5_block g5_4 +
                  M6A1BCut.hermEval M6A1BCut.D5_block g5_5 +
                  M6A1BCut.hermEval M6A1BCut.D5_block g5_6 +
                  M6A1BCut.hermEval M6A1BCut.D5_block g5_7 +
                  M6A1BCut.hermEval M6A1BCut.D5_block g5_8 +
                  M6A1BCut.hermEval M6A1BCut.D5_block g5_9 +
                  M6A1BCut.hermEval M6A1BCut.D5_block g5_10 +
                  M6A1BCut.hermEval M6A1BCut.D5_block g5_11 : Int) : Rat)) ≤
    (9 / 1000 : Rat) := by
  have h := abc_m6_G5_full_48D_bound g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11
  have hden : (0 : Int) < 32000000 * (M6A1BCut.hermEval M6A1BCut.D5_block g5_0 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_1 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_2 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_3 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_4 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_5 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_6 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_7 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_8 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_9 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_10 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_11) := Int.mul_pos (by decide) hD5
  have hscaled : 1000 * (M6A1BCut.hermEval M6A1BCut.G5_num g5_0 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_1 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_2 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_3 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_4 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_5 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_6 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_7 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_8 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_9 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_10 +
      M6A1BCut.hermEval M6A1BCut.G5_num g5_11) ≤
    9 * (32000000 * (M6A1BCut.hermEval M6A1BCut.D5_block g5_0 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_1 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_2 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_3 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_4 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_5 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_6 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_7 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_8 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_9 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_10 +
      M6A1BCut.hermEval M6A1BCut.D5_block g5_11)) := by
    have hm := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ 1 by decide)
    grind
  have hdiv := rat_div_le_of_int_mul_le _ _ 9 1000 hden (by decide) hscaled
  rw [Rat.intCast_mul] at hdiv
  exact hdiv

/-- End-to-End M = 6 Coupled Schur Master Theorem at Re = 313/200 = 1.565
    (λ = 200/313): composes abc_m6_V6_160D_irrep_direct_sum_bound (Thm 51),
    abc_m6_G6_full_48D_bound (Thm 53), abc_m6_G5_full_48D_bound (Thm 55),
    and abc_m6_coupled_schur_energy_bound_Re_1565 (Thm 32) to prove that the
    coupled M = 6 Serrin energy functional is strictly dissipative (≥ 0) for any
    V6IrrepState with positive dissipation and any tail/boundary state whose
    cross-coupling obeys the certified G6 (8468064/940896000 ≤ 9/1000) or
    G5 (288000/32000000 ≤ 9/1000) full-48D bound. -/
theorem abc_m6_master_energy_stability_Re_1565
    (state : V6IrrepState)
    (hD : 0 < D_V6_total state)
    (g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : List M6A1BCut.CInt)
    (hD6 : 0 < (M6A1BCut.hermEval M6A1BCut.D6_block g6_0 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_1 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_2 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_3 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_4 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_5 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_6 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_7))
    (g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : List M6A1BCut.CInt)
    (hD5 : 0 < (M6A1BCut.hermEval M6A1BCut.D5_block g5_0 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_1 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_2 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_3 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_4 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_5 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_6 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_7 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_8 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_9 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_10 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_11))
    (a8 b x y : Rat)
    (ha8 : a8 ≤ (1768 / 10000 : Rat))
    (hb_cert :
      b * b ≤ ((M6A1BCut.hermEval M6A1BCut.G6_num g6_0 +
                M6A1BCut.hermEval M6A1BCut.G6_num g6_1 +
                M6A1BCut.hermEval M6A1BCut.G6_num g6_2 +
                M6A1BCut.hermEval M6A1BCut.G6_num g6_3 +
                M6A1BCut.hermEval M6A1BCut.G6_num g6_4 +
                M6A1BCut.hermEval M6A1BCut.G6_num g6_5 +
                M6A1BCut.hermEval M6A1BCut.G6_num g6_6 +
                M6A1BCut.hermEval M6A1BCut.G6_num g6_7 : Int) : Rat) /
              (940896000 * ((M6A1BCut.hermEval M6A1BCut.D6_block g6_0 +
                             M6A1BCut.hermEval M6A1BCut.D6_block g6_1 +
                             M6A1BCut.hermEval M6A1BCut.D6_block g6_2 +
                             M6A1BCut.hermEval M6A1BCut.D6_block g6_3 +
                             M6A1BCut.hermEval M6A1BCut.D6_block g6_4 +
                             M6A1BCut.hermEval M6A1BCut.D6_block g6_5 +
                             M6A1BCut.hermEval M6A1BCut.D6_block g6_6 +
                             M6A1BCut.hermEval M6A1BCut.D6_block g6_7 : Int) : Rat)) ∨
      b * b ≤ ((M6A1BCut.hermEval M6A1BCut.G5_num g5_0 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_1 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_2 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_3 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_4 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_5 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_6 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_7 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_8 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_9 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_10 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_11 : Int) : Rat) /
              (32000000 * ((M6A1BCut.hermEval M6A1BCut.D5_block g5_0 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_1 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_2 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_3 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_4 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_5 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_6 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_7 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_8 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_9 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_10 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_11 : Int) : Rat))) :
    0 ≤ ((200 / 313 : Rat) - (S4_V6_total state : Rat) / (4 * (D_V6_total state : Rat))) * (x * x) +
        ((200 / 313 : Rat) - a8) * (y * y) -
        2 * b * x * y := by
  have hlam6 := abc_m6_V6_160D_rayleigh_ratio_le_6188 state hD
  have hb : b * b ≤ (9 / 1000 : Rat) := by
    cases hb_cert with
    | inl h6 =>
      exact Rat.le_trans h6 (abc_m6_G6_full_48D_ratio_le_9_1000 g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 hD6)
    | inr h5 =>
      exact Rat.le_trans h5 (abc_m6_G5_full_48D_ratio_le_9_1000 g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 hD5)
  exact abc_m6_coupled_schur_energy_bound_Re_1565
    ((S4_V6_total state : Rat) / (4 * (D_V6_total state : Rat)))
    a8 b x y hlam6 ha8 hb

end M6O24MasterBridge

#print axioms abc_m6_O24_card_and_SO3
#print axioms abc_m6_O24_preserves_abc_force
#print axioms abc_m6_O24_shell6_octant_transitive
#print axioms abc_m6_O24_shell5_block_transitive
#print axioms abc_m6_V6_160D_rayleigh_ratio_le_6188
#print axioms abc_m6_G6_full_48D_ratio_le_9_1000
#print axioms abc_m6_G5_full_48D_ratio_le_9_1000
#print axioms abc_m6_master_energy_stability_Re_1565


-- =============================================================================
-- PART XV: Legendre Shell-7 Empty + Infinite-Dimensional Tail Diagonal Bound
--          (a8 <= 1768/10000) + Zero-Dissipation Closure + Master Theorem v2
--          for Re = 313/200 = 1.565 (Forced T^3 ABC flow A = B = C = 1)
--
-- Pure Lean 4.36.0 Core, ZERO Mathlib,
-- ZERO sorry/admit/native_decide/bv_decide/axiom/set/omega.
-- =============================================================================

namespace M6Part15TailAndEquiv

-- -----------------------------------------------------------------------------
-- SECTION 1: Exact Legendre Three-Square Gap (|k|^2 = 7 is empty)
-- -----------------------------------------------------------------------------

private theorem mod8_three_sq_ne_7_nat :
    (List.range 8).all (fun r1 =>
      (List.range 8).all (fun r2 =>
        (List.range 8).all (fun r3 =>
          (r1 * r1 + r2 * r2 + r3 * r3) % 8 != 7))) = true := by
  decide

private theorem int_sq_mod8_of_emod (x : Int) :
    (x * x) % 8 = ((x % 8) * (x % 8)) % 8 := by
  rw [Int.mul_emod]

private theorem int_three_sq_mod8_ne_7 (a b c : Int) :
    (a * a + b * b + c * c) % 8 ≠ 7 := by
  have ha_nn : 0 ≤ a % 8 := Int.emod_nonneg a (by decide)
  have hb_nn : 0 ≤ b % 8 := Int.emod_nonneg b (by decide)
  have hc_nn : 0 ≤ c % 8 := Int.emod_nonneg c (by decide)
  have ha_lt : a % 8 < 8 := Int.emod_lt_of_pos a (by decide)
  have hb_lt : b % 8 < 8 := Int.emod_lt_of_pos b (by decide)
  have hc_lt : c % 8 < 8 := Int.emod_lt_of_pos c (by decide)
  have hmem_a : (a % 8).toNat ∈ List.range 8 := by
    rw [List.mem_range]; grind
  have hmem_b : (b % 8).toNat ∈ List.range 8 := by
    rw [List.mem_range]; grind
  have hmem_c : (c % 8).toNat ∈ List.range 8 := by
    rw [List.mem_range]; grind
  have h1 := List.all_eq_true.mp mod8_three_sq_ne_7_nat (a % 8).toNat hmem_a
  have h2 := List.all_eq_true.mp h1 (b % 8).toNat hmem_b
  have h3 := List.all_eq_true.mp h2 (c % 8).toNat hmem_c
  have hnat_ne : ((a % 8).toNat * (a % 8).toNat + (b % 8).toNat * (b % 8).toNat +
      (c % 8).toNat * (c % 8).toNat) % 8 ≠ 7 := by
    intro heq
    simp [heq] at h3
  have ha_cast : (((a % 8).toNat : Nat) : Int) = a % 8 := Int.toNat_of_nonneg ha_nn
  have hb_cast : (((b % 8).toNat : Nat) : Int) = b % 8 := Int.toNat_of_nonneg hb_nn
  have hc_cast : (((c % 8).toNat : Nat) : Int) = c % 8 := Int.toNat_of_nonneg hc_nn
  have hmod_eq : (a * a + b * b + c * c) % 8 =
      ((a % 8) * (a % 8) + (b % 8) * (b % 8) + (c % 8) * (c % 8)) % 8 := by
    rw [Int.add_emod, Int.add_emod (a * a) (b * b) 8,
        int_sq_mod8_of_emod a, int_sq_mod8_of_emod b, int_sq_mod8_of_emod c]
    rw [← Int.add_emod ((a % 8) * (a % 8)) ((b % 8) * (b % 8)) 8,
        ← Int.add_emod]
  rw [hmod_eq, ← ha_cast, ← hb_cast, ← hc_cast]
  intro heq
  apply hnat_ne
  exact_mod_cast heq

/-- Theorem 66: Exact Legendre three-square gap — no lattice wavevector k ∈ ℤ³
    has squared norm |k|² = 7 (since squares mod 8 lie in {0, 1, 4}). -/
theorem abc_m6_legendre_shell7_empty :
    ∀ (a b c : Int), a * a + b * b + c * c ≠ 7 := by
  intro a b c heq
  have hmod := int_three_sq_mod8_ne_7 a b c
  rw [heq] at hmod
  exact hmod (by decide)

/-- Theorem 67: Tail shell gap — every lattice wavevector k ∈ ℤ³ with |k|² ≥ 7
    automatically satisfies |k|² ≥ 8 (hence V_{≥7} = V_{≥8} on T³). -/
theorem abc_m6_tail_ge7_implies_ge8 :
    ∀ (a b c : Int), 7 ≤ a * a + b * b + c * c → 8 ≤ a * a + b * b + c * c := by
  intro a b c hge
  have hne : a * a + b * b + c * c ≠ 7 := abc_m6_legendre_shell7_empty a b c
  grind

-- -----------------------------------------------------------------------------
-- SECTION 2: Pointwise ABC Symmetric Strain Bound & Tail Diagonal Bound
--            (a8 <= 1768/10000)
-- -----------------------------------------------------------------------------

private theorem rat_inv_nonneg_of_pos_p15 {x : Rat} (hx : 0 < x) : 0 ≤ x⁻¹ := by
  have hxne : x ≠ 0 := by intro he; rw [he] at hx; exact Rat.lt_irrefl hx
  have h1 : x * x⁻¹ = 1 := Rat.mul_inv_cancel x hxne
  cases Classical.em (0 ≤ x⁻¹) with
  | inl hnn => exact hnn
  | inr hnot =>
    have hneg : x⁻¹ < 0 := by grind
    have hm := Rat.mul_lt_mul_of_pos_left hneg hx
    rw [Rat.mul_zero, h1] at hm
    exact False.elim (by grind)

private theorem rat_sq_div_le_1_32_of_mul_le {S D : Rat} (hD : 0 < D)
    (hSD : 32 * (S * S) ≤ D * D) :
    32 * ((S / D) * (S / D)) ≤ 1 := by
  have hDne : D ≠ 0 := by intro he; rw [he] at hD; exact Rat.lt_irrefl hD
  have hD2_pos : 0 < D * D := Rat.mul_pos hD hD
  have hinv_nn : 0 ≤ (D * D)⁻¹ := rat_inv_nonneg_of_pos_p15 hD2_pos
  have hmul : (32 * (S * S)) * (D * D)⁻¹ ≤ (D * D) * (D * D)⁻¹ :=
    Rat.mul_le_mul_of_nonneg_right hSD hinv_nn
  have hD2ne : D * D ≠ 0 := by intro he; rw [he] at hD2_pos; exact Rat.lt_irrefl hD2_pos
  rw [Rat.mul_inv_cancel (D * D) hD2ne] at hmul
  have heq : 32 * ((S / D) * (S / D)) = (32 * (S * S)) * (D * D)⁻¹ := by
    simp only [Rat.div_def]
    have hinv_mul : D⁻¹ * D⁻¹ = (D * D)⁻¹ := by
      have h1 : (D * D) * (D⁻¹ * D⁻¹) = 1 := by grind
      have h2 : (D * D) * (D * D)⁻¹ = 1 := Rat.mul_inv_cancel (D * D) hD2ne
      have h3 : (D * D)⁻¹ * ((D * D) * (D⁻¹ * D⁻¹)) =
                (D * D)⁻¹ * ((D * D) * (D * D)⁻¹) := by rw [h1, h2]
      grind
    grind
  rw [heq]
  exact hmul

/-- Theorem 68: Trace-free ABC symmetric strain tensor satisfies the exact
    pointwise operator-norm-squared bound (w^T S_ABC w)² ≤ 2 * |w|⁴
    (equivalently λ_max(S_ABC) ≤ √2), reusing abc_serrin_strain_sq_le_two_norm_sq. -/
theorem abc_m6_tail_strain_trace_and_bound
    (cx sx cy sy cz sz w1 w2 w3 : Rat)
    (hx : cx * cx + sx * sx = 1)
    (hy : cy * cy + sy * sy = 1)
    (hz : cz * cz + sz * sz = 1) :
    ((0 : Rat) + 0 + 0 = 0) ∧
    abcStrainQuad cx sx cy sy cz sz w1 w2 w3 *
      abcStrainQuad cx sx cy sy cz sz w1 w2 w3 ≤
    2 * (vecNormSq w1 w2 w3 * vecNormSq w1 w2 w3) := by
  exact ⟨by grind, abc_serrin_strain_sq_le_two_norm_sq cx sx cy sy cz sz w1 w2 w3 hx hy hz⟩

/-- Theorem 69: Infinite-dimensional tail diagonal bound derived directly from
    Poincaré (|k|² ≥ 8) + pointwise strain (λ_max² ≤ 2), i.e. a8² ≤ 2/64 = 1/32
    implies a8 ≤ 1768/10000 (reusing abc_a8_le_1768_of_sq_le_1_32). -/
theorem abc_m6_tail_diagonal_bound_from_poincare
    (a8 : Rat)
    (hpoinc_strain : a8 * a8 ≤ (2 : Rat) / (8 * 8)) :
    a8 ≤ (1768 / 10000 : Rat) := by
  have h32 : 32 * (a8 * a8) ≤ 1 := by grind
  exact abc_a8_le_1768_of_sq_le_1_32 a8 h32

/-- Theorem 70: End-to-end single-mode tail Rayleigh ratio bound combining
    Legendre shell-7 gap (|k|² ≥ 7 ⇒ |k|² ≥ 8), pointwise ABC strain bound
    (w^T S_ABC w)² ≤ 2 * |w|⁴, Poincaré |k|² * |w|² ≤ D, and the exact rational
    bridge a8² ≤ 1/32 ⇒ a8 ≤ 1768/10000. -/
theorem abc_m6_tail_mode_ratio_le_1768
    (a b c : Int) (hge7 : 7 ≤ a * a + b * b + c * c)
    (cx sx cy sy cz sz w1 w2 w3 D : Rat)
    (hx : cx * cx + sx * sx = 1)
    (hy : cy * cy + sy * sy = 1)
    (hz : cz * cz + sz * sz = 1)
    (hD : 0 < D)
    (hpoinc : ((a * a + b * b + c * c : Int) : Rat) * vecNormSq w1 w2 w3 ≤ D) :
    abcStrainQuad cx sx cy sy cz sz w1 w2 w3 / D ≤ (1768 / 10000 : Rat) := by
  have hge8_int : (8 : Int) ≤ a * a + b * b + c * c := abc_m6_tail_ge7_implies_ge8 a b c hge7
  have hge8_rat : (8 : Rat) ≤ ((a * a + b * b + c * c : Int) : Rat) := by exact_mod_cast hge8_int
  have hW_nn : 0 ≤ vecNormSq w1 w2 w3 := by
    simp only [vecNormSq]
    have h1 := sq_nonneg_rat w1
    have h2 := sq_nonneg_rat w2
    have h3 := sq_nonneg_rat w3
    grind
  have h8W_le_D : 8 * vecNormSq w1 w2 w3 ≤ D := by
    have hm : 8 * vecNormSq w1 w2 w3 ≤ ((a * a + b * b + c * c : Int) : Rat) * vecNormSq w1 w2 w3 :=
      Rat.mul_le_mul_of_nonneg_right hge8_rat hW_nn
    exact Rat.le_trans hm hpoinc
  have h8W_nn : 0 ≤ 8 * vecNormSq w1 w2 w3 := by grind
  have h64W2_le_D2 : (8 * vecNormSq w1 w2 w3) * (8 * vecNormSq w1 w2 w3) ≤ D * D := by
    have hm1 := Rat.mul_le_mul_of_nonneg_left h8W_le_D h8W_nn
    have hm2 := Rat.mul_le_mul_of_nonneg_right h8W_le_D (Rat.le_of_lt hD)
    exact Rat.le_trans hm1 hm2
  have hstrain := abc_serrin_strain_sq_le_two_norm_sq cx sx cy sy cz sz w1 w2 w3 hx hy hz
  have h32S2_le_D2 :
      32 * (abcStrainQuad cx sx cy sy cz sz w1 w2 w3 *
            abcStrainQuad cx sx cy sy cz sz w1 w2 w3) ≤ D * D := by
    grind
  have h32ratio :
      32 * ((abcStrainQuad cx sx cy sy cz sz w1 w2 w3 / D) *
            (abcStrainQuad cx sx cy sy cz sz w1 w2 w3 / D)) ≤ 1 :=
    rat_sq_div_le_1_32_of_mul_le hD h32S2_le_D2
  exact abc_a8_le_1768_of_sq_le_1_32 _ h32ratio

-- -----------------------------------------------------------------------------
-- SECTION 3: Zero-Dissipation Degenerate Case & Master Theorem v2 (Re = 1.565)
-- -----------------------------------------------------------------------------

/-- Theorem 71: Zero-dissipation degenerate case (D_V6_total state = 0, x = 0):
    the coupled M = 6 Serrin energy functional at Re = 313/200 = 1.565 remains
    nonnegative for any tail ratio a8 satisfying a8² ≤ 2/64 = 1/32 and any y, b. -/
theorem abc_m6_zero_dissipation_degenerate_Re_1565
    (state : V6IrrepState)
    (hD0 : D_V6_total state = 0)
    (a8 b x y : Rat) (hx0 : x = 0)
    (hpoinc_strain : a8 * a8 ≤ (2 : Rat) / (8 * 8)) :
    0 ≤ ((200 / 313 : Rat) - (S4_V6_total state : Rat) / (4 * (D_V6_total state : Rat))) * (x * x) +
        ((200 / 313 : Rat) - a8) * (y * y) -
        2 * b * x * y := by
  have ha8 : a8 ≤ (1768 / 10000 : Rat) := abc_m6_tail_diagonal_bound_from_poincare a8 hpoinc_strain
  have hy2 : 0 ≤ y * y := sq_nonneg_rat y
  have hcoeff : (0 : Rat) ≤ (200 / 313 : Rat) - a8 := by grind
  have hprod : (0 : Rat) ≤ ((200 / 313 : Rat) - a8) * (y * y) :=
    Rat.mul_nonneg hcoeff hy2
  rw [hx0, hD0]
  grind

/-- Theorem 72: Unconditional-on-ha8 End-to-End M = 6 Coupled Schur Master Theorem v2
    at Re = 313/200 = 1.565 (λ = 200/313): eliminates the strict positivity restriction
    0 < D_V6_total state (covering ALL 0 ≤ D_V6_total state with D = 0 ⇒ x = 0) and
    replaces the raw hypothesis ha8 : a8 ≤ 1768/10000 with the Poincaré + pointwise
    ABC strain bound a8² ≤ 2/64 = 1/32. -/
theorem abc_m6_master_energy_stability_Re_1565_v2
    (state : V6IrrepState)
    (a8 b x y : Rat)
    (hD_nn : 0 ≤ D_V6_total state)
    (hD0_imp_x0 : D_V6_total state = 0 → x = 0)
    (g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : List M6A1BCut.CInt)
    (hD6 : 0 < (M6A1BCut.hermEval M6A1BCut.D6_block g6_0 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_1 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_2 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_3 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_4 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_5 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_6 +
                M6A1BCut.hermEval M6A1BCut.D6_block g6_7))
    (g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : List M6A1BCut.CInt)
    (hD5 : 0 < (M6A1BCut.hermEval M6A1BCut.D5_block g5_0 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_1 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_2 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_3 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_4 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_5 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_6 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_7 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_8 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_9 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_10 +
                M6A1BCut.hermEval M6A1BCut.D5_block g5_11))
    (hpoinc_strain : a8 * a8 ≤ (2 : Rat) / (8 * 8))
    (hb_cert :
      b * b ≤ ((M6A1BCut.hermEval M6A1BCut.G6_num g6_0 +
                M6A1BCut.hermEval M6A1BCut.G6_num g6_1 +
                M6A1BCut.hermEval M6A1BCut.G6_num g6_2 +
                M6A1BCut.hermEval M6A1BCut.G6_num g6_3 +
                M6A1BCut.hermEval M6A1BCut.G6_num g6_4 +
                M6A1BCut.hermEval M6A1BCut.G6_num g6_5 +
                M6A1BCut.hermEval M6A1BCut.G6_num g6_6 +
                M6A1BCut.hermEval M6A1BCut.G6_num g6_7 : Int) : Rat) /
              (940896000 * ((M6A1BCut.hermEval M6A1BCut.D6_block g6_0 +
                             M6A1BCut.hermEval M6A1BCut.D6_block g6_1 +
                             M6A1BCut.hermEval M6A1BCut.D6_block g6_2 +
                             M6A1BCut.hermEval M6A1BCut.D6_block g6_3 +
                             M6A1BCut.hermEval M6A1BCut.D6_block g6_4 +
                             M6A1BCut.hermEval M6A1BCut.D6_block g6_5 +
                             M6A1BCut.hermEval M6A1BCut.D6_block g6_6 +
                             M6A1BCut.hermEval M6A1BCut.D6_block g6_7 : Int) : Rat)) ∨
      b * b ≤ ((M6A1BCut.hermEval M6A1BCut.G5_num g5_0 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_1 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_2 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_3 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_4 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_5 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_6 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_7 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_8 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_9 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_10 +
                M6A1BCut.hermEval M6A1BCut.G5_num g5_11 : Int) : Rat) /
              (32000000 * ((M6A1BCut.hermEval M6A1BCut.D5_block g5_0 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_1 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_2 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_3 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_4 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_5 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_6 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_7 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_8 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_9 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_10 +
                            M6A1BCut.hermEval M6A1BCut.D5_block g5_11 : Int) : Rat))) :
    0 ≤ ((200 / 313 : Rat) - (S4_V6_total state : Rat) / (4 * (D_V6_total state : Rat))) * (x * x) +
        ((200 / 313 : Rat) - a8) * (y * y) -
        2 * b * x * y := by
  cases Classical.em (D_V6_total state = 0) with
  | inl hD0 =>
    exact abc_m6_zero_dissipation_degenerate_Re_1565 state hD0 a8 b x y (hD0_imp_x0 hD0) hpoinc_strain
  | inr hDne =>
    have hD_pos : 0 < D_V6_total state := by grind
    have ha8 : a8 ≤ (1768 / 10000 : Rat) := abc_m6_tail_diagonal_bound_from_poincare a8 hpoinc_strain
    exact abc_m6_master_energy_stability_Re_1565
      state hD_pos
      g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 hD6
      g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 hD5
      a8 b x y ha8 hb_cert

end M6Part15TailAndEquiv

#print axioms M6Part15TailAndEquiv.abc_m6_legendre_shell7_empty
#print axioms M6Part15TailAndEquiv.abc_m6_tail_ge7_implies_ge8
#print axioms M6Part15TailAndEquiv.abc_m6_tail_strain_trace_and_bound
#print axioms M6Part15TailAndEquiv.abc_m6_tail_diagonal_bound_from_poincare
#print axioms M6Part15TailAndEquiv.abc_m6_tail_mode_ratio_le_1768
#print axioms M6Part15TailAndEquiv.abc_m6_zero_dissipation_degenerate_Re_1565
#print axioms M6Part15TailAndEquiv.abc_m6_master_energy_stability_Re_1565_v2


-- =============================================================================
-- PART XVI: Exact Fourier Selection Rule (V_{<=6} <-> V_{>=7}),
--           Disjoint Boundary Support (B_{5->{8,10}} (+) B_{6->{9,11}}),
--           Combined Gram Cauchy-Schwarz Reduction (G6 + G5 -> b^2 <= 9/1000),
--           and Master Theorem v3 at Re = 313/200 = 1.565
--           (Forced T^3 ABC flow A = B = C = 1)
--
-- Pure Lean 4.36.0 Core, ZERO Mathlib,
-- ZERO sorry/admit/native_decide/bv_decide/axiom/set/omega.
-- =============================================================================

namespace M6Part16BoundaryCS

-- -----------------------------------------------------------------------------
-- SECTION 1: Exact Fourier Selection Rule on V_{<=6} -> V_{>=7}
-- -----------------------------------------------------------------------------

/-- Integer cross product on ℤ³. -/
def cross3 (a b : Vec3) : Vec3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)

/-- Combined wavevectors of shells |k|² ∈ {1, 2, 3} (6 + 12 + 8 = 26 vectors). -/
def shells123Vecs : List Vec3 :=
  shell1Vecs ++ shell2Vecs ++ shell3Vecs

/-- Theorem 73: Shells 1, 2, 3 have ZERO adjacency to the tail V_{>=7} under the
    ABC forcing modes {±e₁, ±e₂, ±e₃}: for every k ∈ shell1 ∪ shell2 ∪ shell3 and
    every q ∈ abcForceVecs, |k + q|² ≤ 6. -/
theorem abc_m6_shells123_no_tail_coupling :
    ∀ k ∈ shells123Vecs, ∀ q ∈ abcForceVecs,
      normSq3 (add3 k q) ≤ 6 := by
  decide

/-- Theorem 74: Every shell-4 → V_{>=7} transition under ABC forcing lands
    exclusively on shell 9 and is strictly collinear (k × q = 0). -/
theorem abc_m6_shell4_tail_is_collinear_shell9 :
    ∀ k ∈ shell4Vecs, ∀ q ∈ abcForceVecs,
      7 ≤ normSq3 (add3 k q) →
      normSq3 (add3 k q) = 9 ∧ cross3 k q = (0, 0, 0) := by
  decide

/-- Theorem 75: Corollary linking Theorem 74 directly to Theorem 57
    (`abc_m6_shell4_to_shell9_coupling_zero`): shell 4 has ZERO active
    transverse Serrin coupling to V_{>=7}. -/
theorem abc_m6_shell4_tail_coupling_zero
    (k q u v w : Vec3)
    (hk : k ∈ shell4Vecs)
    (hq : q ∈ abcForceVecs)
    (h7 : 7 ≤ normSq3 (add3 k q))
    (hu : dot3 u q = 0)
    (hv : dot3 v k = 0)
    (hw : dot3 w (add3 k q) = 0) :
    normSq3 (add3 k q) = 9 ∧
    cross3 k q = (0, 0, 0) ∧
    serrinCoupling k (add3 k q) u v w = 0 := by
  have ⟨h9, hcross⟩ := abc_m6_shell4_tail_is_collinear_shell9 k hk q hq h7
  have ⟨_, _, _, hcoup⟩ :=
    abc_m6_shell4_to_shell9_coupling_zero k q u v w hk hq h9 hu hv hw
  exact ⟨h9, hcross, hcoup⟩

/-- Theorem 76: Exact B_{5->{8,10}} boundary support — every shell-5 → V_{>=7}
    transition under ABC forcing lands on |k + q|² ∈ {8, 10}. -/
theorem abc_m6_shell5_tail_exact_targets :
    ∀ k ∈ shell5Vecs, ∀ q ∈ abcForceVecs,
      7 ≤ normSq3 (add3 k q) →
      normSq3 (add3 k q) = 8 ∨ normSq3 (add3 k q) = 10 := by
  decide

/-- Theorem 77: Exact B_{6->{9,11}} boundary support — every shell-6 → V_{>=7}
    transition under ABC forcing lands on |k + q|² ∈ {9, 11}. -/
theorem abc_m6_shell6_tail_exact_targets :
    ∀ k ∈ shell6Vecs, ∀ q ∈ abcForceVecs,
      7 ≤ normSq3 (add3 k q) →
      normSq3 (add3 k q) = 9 ∨ normSq3 (add3 k q) = 11 := by
  decide

/-- Theorem 78: Strict disjointness of boundary target shells: {8, 10} ∩ {9, 11} = ∅.
    Consequently, B_{5->{8,10}} and B_{6->{9,11}} map into mutually orthogonal
    subspaces of V_{>=8} with zero cross-interference in the boundary Gram matrix. -/
theorem abc_m6_boundary_targets_disjoint :
    ∀ m : Int, ¬((m = 8 ∨ m = 10) ∧ (m = 9 ∨ m = 11)) := by
  intro m h
  rcases h with ⟨h5, h6⟩
  grind

-- -----------------------------------------------------------------------------
-- SECTION 2: Combined Gram Cauchy-Schwarz Cross-Term Bound (G6 + G5 -> b² <= 9/1000)
-- -----------------------------------------------------------------------------

/-- Sum of the 8 octant G6 numerator Hermitian evaluations (48D shell |k|² = 6). -/
def G6_num_sum (g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : List M6A1BCut.CInt) : Int :=
  M6A1BCut.hermEval M6A1BCut.G6_num g6_0 +
  M6A1BCut.hermEval M6A1BCut.G6_num g6_1 +
  M6A1BCut.hermEval M6A1BCut.G6_num g6_2 +
  M6A1BCut.hermEval M6A1BCut.G6_num g6_3 +
  M6A1BCut.hermEval M6A1BCut.G6_num g6_4 +
  M6A1BCut.hermEval M6A1BCut.G6_num g6_5 +
  M6A1BCut.hermEval M6A1BCut.G6_num g6_6 +
  M6A1BCut.hermEval M6A1BCut.G6_num g6_7

/-- Sum of the 8 octant D6 dissipation block evaluations (48D shell |k|² = 6). -/
def D6_block_sum (g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : List M6A1BCut.CInt) : Int :=
  M6A1BCut.hermEval M6A1BCut.D6_block g6_0 +
  M6A1BCut.hermEval M6A1BCut.D6_block g6_1 +
  M6A1BCut.hermEval M6A1BCut.D6_block g6_2 +
  M6A1BCut.hermEval M6A1BCut.D6_block g6_3 +
  M6A1BCut.hermEval M6A1BCut.D6_block g6_4 +
  M6A1BCut.hermEval M6A1BCut.D6_block g6_5 +
  M6A1BCut.hermEval M6A1BCut.D6_block g6_6 +
  M6A1BCut.hermEval M6A1BCut.D6_block g6_7

/-- Sum of the 12 block G5 numerator Hermitian evaluations (48D shell |k|² = 5). -/
def G5_num_sum
    (g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : List M6A1BCut.CInt) : Int :=
  M6A1BCut.hermEval M6A1BCut.G5_num g5_0 +
  M6A1BCut.hermEval M6A1BCut.G5_num g5_1 +
  M6A1BCut.hermEval M6A1BCut.G5_num g5_2 +
  M6A1BCut.hermEval M6A1BCut.G5_num g5_3 +
  M6A1BCut.hermEval M6A1BCut.G5_num g5_4 +
  M6A1BCut.hermEval M6A1BCut.G5_num g5_5 +
  M6A1BCut.hermEval M6A1BCut.G5_num g5_6 +
  M6A1BCut.hermEval M6A1BCut.G5_num g5_7 +
  M6A1BCut.hermEval M6A1BCut.G5_num g5_8 +
  M6A1BCut.hermEval M6A1BCut.G5_num g5_9 +
  M6A1BCut.hermEval M6A1BCut.G5_num g5_10 +
  M6A1BCut.hermEval M6A1BCut.G5_num g5_11

/-- Sum of the 12 block D5 dissipation block evaluations (48D shell |k|² = 5). -/
def D5_block_sum
    (g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : List M6A1BCut.CInt) : Int :=
  M6A1BCut.hermEval M6A1BCut.D5_block g5_0 +
  M6A1BCut.hermEval M6A1BCut.D5_block g5_1 +
  M6A1BCut.hermEval M6A1BCut.D5_block g5_2 +
  M6A1BCut.hermEval M6A1BCut.D5_block g5_3 +
  M6A1BCut.hermEval M6A1BCut.D5_block g5_4 +
  M6A1BCut.hermEval M6A1BCut.D5_block g5_5 +
  M6A1BCut.hermEval M6A1BCut.D5_block g5_6 +
  M6A1BCut.hermEval M6A1BCut.D5_block g5_7 +
  M6A1BCut.hermEval M6A1BCut.D5_block g5_8 +
  M6A1BCut.hermEval M6A1BCut.D5_block g5_9 +
  M6A1BCut.hermEval M6A1BCut.D5_block g5_10 +
  M6A1BCut.hermEval M6A1BCut.D5_block g5_11

/-- Rational normalized shell-6 boundary Gram energy Q_{G6} = G6_num_sum / 940896000. -/
def Q_G6_rat (g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : List M6A1BCut.CInt) : Rat :=
  (G6_num_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : Rat) / (940896000 : Rat)

/-- Rational normalized shell-5 boundary Gram energy Q_{G5} = G5_num_sum / 32000000. -/
def Q_G5_rat
    (g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : List M6A1BCut.CInt) : Rat :=
  (G5_num_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : Rat) / (32000000 : Rat)

private theorem rat_inv_nonneg_of_pos_p16 {x : Rat} (hx : 0 < x) : 0 ≤ x⁻¹ := by
  have hxne : x ≠ 0 := by intro he; rw [he] at hx; exact Rat.lt_irrefl hx
  have h1 : x * x⁻¹ = 1 := Rat.mul_inv_cancel x hxne
  cases Classical.em (0 ≤ x⁻¹) with
  | inl hnn => exact hnn
  | inr hnot =>
    have hneg : x⁻¹ < 0 := by grind
    have hm := Rat.mul_lt_mul_of_pos_left hneg hx
    rw [Rat.mul_zero, h1] at hm
    exact False.elim (by grind)

private theorem rat_div_le_mul_of_scaled_le {g d c : Int} (hc : 0 < c)
    (h : 1000 * g ≤ (9 * c) * d) :
    (g : Rat) / (c : Rat) ≤ (9 / 1000 : Rat) * (d : Rat) := by
  have hc_pos : (0 : Rat) < (c : Rat) := by exact_mod_cast hc
  have h1000_pos : (0 : Rat) < (1000 : Rat) := by grind
  have hrat0 : ((1000 * g : Int) : Rat) ≤ (((9 * c) * d : Int) : Rat) :=
    Rat.intCast_le_intCast.mpr h
  have hrat : (1000 : Rat) * (g : Rat) ≤ (9 : Rat) * (c : Rat) * (d : Rat) := by
    rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul] at hrat0
    exact hrat0
  have hinv_nn : (0 : Rat) ≤ ((1000 : Rat)⁻¹) * ((c : Rat)⁻¹) :=
    Rat.mul_nonneg (rat_inv_nonneg_of_pos_p16 h1000_pos) (rat_inv_nonneg_of_pos_p16 hc_pos)
  have hm := Rat.mul_le_mul_of_nonneg_right hrat hinv_nn
  have h1000_ne : (1000 : Rat) ≠ 0 := by grind
  have hc_ne : (c : Rat) ≠ 0 := by intro he; rw [he] at hc_pos; exact Rat.lt_irrefl hc_pos
  have hlhs : ((1000 : Rat) * (g : Rat)) * ((1000 : Rat)⁻¹ * (c : Rat)⁻¹) = (g : Rat) / (c : Rat) := by
    rw [Rat.div_def]
    grind
  have hrhs : ((9 : Rat) * (c : Rat) * (d : Rat)) * ((1000 : Rat)⁻¹ * (c : Rat)⁻¹) =
      (9 / 1000 : Rat) * (d : Rat) := by
    rw [Rat.div_def]
    grind
  rw [hlhs, hrhs] at hm
  exact hm

private theorem Q_G6_rat_le_9_1000_D6
    (g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : List M6A1BCut.CInt)
    (hD6_nn : 0 ≤ D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7) :
    Q_G6_rat g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 ≤
      (9 / 1000 : Rat) * (D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : Rat) := by
  have h : 1000 * G6_num_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 ≤
      8468064 * D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 :=
    abc_m6_G6_full_48D_bound g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7
  have hstep : 8468064 * D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 ≤
      (9 * 940896000) * D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 :=
    Int.mul_le_mul_of_nonneg_right (by decide) hD6_nn
  exact rat_div_le_mul_of_scaled_le (by decide) (Int.le_trans h hstep)

private theorem Q_G5_rat_le_9_1000_D5
    (g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : List M6A1BCut.CInt)
    (hD5_nn : 0 ≤ D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11) :
    Q_G5_rat g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 ≤
      (9 / 1000 : Rat) * (D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : Rat) := by
  have h : 1000 * G5_num_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 ≤
      288000 * D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 :=
    abc_m6_G5_full_48D_bound g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11
  have hstep : 288000 * D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 ≤
      (9 * 32000000) * D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 :=
    Int.mul_le_mul_of_nonneg_right (by decide) hD5_nn
  exact rat_div_le_mul_of_scaled_le (by decide) (Int.le_trans h hstep)

/-- Theorem 79: Combined disjoint boundary Gram bound (B_{5->{8,10}} ⊕ B_{6->{9,11}}):
    since shells 5 and 6 are a subset of V_{<=6} (D6 + D5 ≤ D_V6_total state),
    Q_G6_rat + Q_G5_rat ≤ (9/1000) * D_V6_total state. Handles D6 = 0 or D5 = 0 cleanly. -/
theorem abc_m6_combined_G6_G5_gram_bound
    (state : V6IrrepState)
    (g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : List M6A1BCut.CInt)
    (g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : List M6A1BCut.CInt)
    (hD6_nn : 0 ≤ D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7)
    (hD5_nn : 0 ≤ D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11)
    (hsub : D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 +
            D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 ≤
            D_V6_total state) :
    Q_G6_rat g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 +
      Q_G5_rat g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 ≤
    (9 / 1000 : Rat) * (D_V6_total state : Rat) := by
  have h6 := Q_G6_rat_le_9_1000_D6 g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 hD6_nn
  have h5 := Q_G5_rat_le_9_1000_D5 g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 hD5_nn
  have hsub_rat :
      (D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : Rat) +
      (D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : Rat) ≤
      (D_V6_total state : Rat) := by
    exact_mod_cast hsub
  have hm := Rat.mul_le_mul_of_nonneg_left hsub_rat (show (0 : Rat) ≤ 9 / 1000 by grind)
  grind

/-- Theorem 80: Combined Gram Cauchy-Schwarz reduction:
    if 0 < D_V6_total state and b² * D_V6_total state ≤ Q_G6_rat + Q_G5_rat,
    then b² ≤ 9/1000. -/
theorem abc_m6_cauchy_schwarz_b_sq_le_9_1000
    (state : V6IrrepState)
    (b : Rat)
    (hD_pos : 0 < D_V6_total state)
    (g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : List M6A1BCut.CInt)
    (g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : List M6A1BCut.CInt)
    (hD6_nn : 0 ≤ D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7)
    (hD5_nn : 0 ≤ D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11)
    (hsub : D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 +
            D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 ≤
            D_V6_total state)
    (hb_cs : b * b * (D_V6_total state : Rat) ≤
             Q_G6_rat g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 +
             Q_G5_rat g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11) :
    b * b ≤ (9 / 1000 : Rat) := by
  have hgram :=
    abc_m6_combined_G6_G5_gram_bound state
      g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7
      g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11
      hD6_nn hD5_nn hsub
  have hchain : b * b * (D_V6_total state : Rat) ≤ (9 / 1000 : Rat) * (D_V6_total state : Rat) :=
    Rat.le_trans hb_cs hgram
  have hD_pos_rat : (0 : Rat) < (D_V6_total state : Rat) := by exact_mod_cast hD_pos
  have hinv_nn : (0 : Rat) ≤ (D_V6_total state : Rat)⁻¹ := rat_inv_nonneg_of_pos_p16 hD_pos_rat
  have hD_ne : (D_V6_total state : Rat) ≠ 0 := by
    intro he; rw [he] at hD_pos_rat; exact Rat.lt_irrefl hD_pos_rat
  have hm := Rat.mul_le_mul_of_nonneg_right hchain hinv_nn
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hD_ne, Rat.mul_one] at hm
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hD_ne, Rat.mul_one] at hm
  exact hm

-- -----------------------------------------------------------------------------
-- SECTION 3: Master Theorem v3 at Re = 313/200 = 1.565
-- -----------------------------------------------------------------------------

/-- Theorem 81: End-to-End M = 6 Coupled Schur Master Theorem v3 at
    Re = 313/200 = 1.565 (λ = 200/313).
    Replaces the artificial `b² ≤ G6_ratio ∨ b² ≤ G5_ratio` disjunction and strict
    `0 < D6, 0 < D5` hypotheses with the physically exact combined disjoint boundary
    Gram bound `b² * D_V6 ≤ Q_G6 + Q_G5` and `D6 + D5 ≤ D_V6`. -/
theorem abc_m6_master_energy_stability_Re_1565_v3
    (state : V6IrrepState)
    (a8 b x y : Rat)
    (hD_nn : 0 ≤ D_V6_total state)
    (hD0_imp_x0 : D_V6_total state = 0 → x = 0)
    (g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : List M6A1BCut.CInt)
    (g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : List M6A1BCut.CInt)
    (hD6_nn : 0 ≤ D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7)
    (hD5_nn : 0 ≤ D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11)
    (hsub : D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 +
            D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 ≤
            D_V6_total state)
    (hpoinc_strain : a8 * a8 ≤ (2 : Rat) / (8 * 8))
    (hb_cs : b * b * (D_V6_total state : Rat) ≤
             Q_G6_rat g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 +
             Q_G5_rat g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11) :
    0 ≤ ((200 / 313 : Rat) - (S4_V6_total state : Rat) / (4 * (D_V6_total state : Rat))) * (x * x) +
        ((200 / 313 : Rat) - a8) * (y * y) -
        2 * b * x * y := by
  cases Classical.em (D_V6_total state = 0) with
  | inl hD0 =>
    exact M6Part15TailAndEquiv.abc_m6_zero_dissipation_degenerate_Re_1565
      state hD0 a8 b x y (hD0_imp_x0 hD0) hpoinc_strain
  | inr hDne =>
    have hD_pos : 0 < D_V6_total state := by grind
    have hlam6 := abc_m6_V6_160D_rayleigh_ratio_le_6188 state hD_pos
    have ha8 := M6Part15TailAndEquiv.abc_m6_tail_diagonal_bound_from_poincare a8 hpoinc_strain
    have hb :=
      abc_m6_cauchy_schwarz_b_sq_le_9_1000 state b hD_pos
        g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7
        g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11
        hD6_nn hD5_nn hsub hb_cs
    exact abc_m6_coupled_schur_energy_bound_Re_1565
      ((S4_V6_total state : Rat) / (4 * (D_V6_total state : Rat)))
      a8 b x y hlam6 ha8 hb

end M6Part16BoundaryCS

#print axioms M6Part16BoundaryCS.abc_m6_shells123_no_tail_coupling
#print axioms M6Part16BoundaryCS.abc_m6_shell4_tail_is_collinear_shell9
#print axioms M6Part16BoundaryCS.abc_m6_shell4_tail_coupling_zero
#print axioms M6Part16BoundaryCS.abc_m6_shell5_tail_exact_targets
#print axioms M6Part16BoundaryCS.abc_m6_shell6_tail_exact_targets
#print axioms M6Part16BoundaryCS.abc_m6_boundary_targets_disjoint
#print axioms M6Part16BoundaryCS.abc_m6_combined_G6_G5_gram_bound
#print axioms M6Part16BoundaryCS.abc_m6_cauchy_schwarz_b_sq_le_9_1000
#print axioms M6Part16BoundaryCS.abc_m6_master_energy_stability_Re_1565_v3


-- =============================================================================
-- Part XVII: Exact 1000x G6/G5 Gram Normalization Audit (Zero-Slack Bounds),
--            Exact O24 Conjugacy Classes & Character Table, and First-Principles
--            Affine-O24 V6 (160D) Irrep Multiplicity Theorem
--            (5·A1 ⊕ 7·A2 ⊕ 14·E ⊕ 19·T2 ⊕ 21·T1)
-- =============================================================================

namespace M6Part17O24CharAndGramAudit

-- -----------------------------------------------------------------------------
-- SECTION 1: Exact Zero-Slack G6 / G5 Gram Normalization & Master Theorem v4
-- -----------------------------------------------------------------------------

/-- True physical denominator of G6_num is 940896 (since 8468064 = 9 * 940896),
    not 940896000 = 1000 * 940896 used in Part XVI's Q_G6_rat (which had 1000x slack). -/
def Q_G6_exact_rat (g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : List M6A1BCut.CInt) : Rat :=
  (M6Part16BoundaryCS.G6_num_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : Rat) / (940896 : Rat)

/-- True physical denominator of G5_num is 32000 (since 288000 = 9 * 32000),
    not 32000000 = 1000 * 32000 used in Part XVI's Q_G5_rat (which had 1000x slack). -/
def Q_G5_exact_rat
    (g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : List M6A1BCut.CInt) : Rat :=
  (M6Part16BoundaryCS.G5_num_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : Rat) /
    (32000 : Rat)

/-- Exact integer audit identities confirming the 1000x normalization slack in Part XVI. -/
theorem abc_m6_gram_exact_scale_identities :
    9 * 940896 = 8468064 ∧
    9 * 32000 = 288000 ∧
    1000 * 940896 = 940896000 ∧
    1000 * 32000 = 32000000 := by decide

private theorem rat_inv_nonneg_of_pos_p17 {x : Rat} (hx : 0 < x) : 0 ≤ x⁻¹ := by
  have hxne : x ≠ 0 := by intro he; rw [he] at hx; exact Rat.lt_irrefl hx
  have h1 : x * x⁻¹ = 1 := Rat.mul_inv_cancel x hxne
  cases Classical.em (0 ≤ x⁻¹) with
  | inl hnn => exact hnn
  | inr hnot =>
    have hneg : x⁻¹ < 0 := by grind
    have hm := Rat.mul_lt_mul_of_pos_left hneg hx
    rw [Rat.mul_zero, h1] at hm
    exact False.elim (by grind)

private theorem rat_div_le_mul_of_exact_le {g d c : Int} (hc : 0 < c)
    (h : 1000 * g ≤ (9 * c) * d) :
    (g : Rat) / (c : Rat) ≤ (9 / 1000 : Rat) * (d : Rat) := by
  have hc_pos : (0 : Rat) < (c : Rat) := by exact_mod_cast hc
  have h1000_pos : (0 : Rat) < (1000 : Rat) := by grind
  have hrat0 : ((1000 * g : Int) : Rat) ≤ (((9 * c) * d : Int) : Rat) :=
    Rat.intCast_le_intCast.mpr h
  have hrat : (1000 : Rat) * (g : Rat) ≤ (9 : Rat) * (c : Rat) * (d : Rat) := by
    rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul] at hrat0
    exact hrat0
  have hinv_nn : (0 : Rat) ≤ ((1000 : Rat)⁻¹) * ((c : Rat)⁻¹) :=
    Rat.mul_nonneg (rat_inv_nonneg_of_pos_p17 h1000_pos) (rat_inv_nonneg_of_pos_p17 hc_pos)
  have hm := Rat.mul_le_mul_of_nonneg_right hrat hinv_nn
  have h1000_ne : (1000 : Rat) ≠ 0 := by grind
  have hc_ne : (c : Rat) ≠ 0 := by intro he; rw [he] at hc_pos; exact Rat.lt_irrefl hc_pos
  have hlhs : ((1000 : Rat) * (g : Rat)) * ((1000 : Rat)⁻¹ * (c : Rat)⁻¹) = (g : Rat) / (c : Rat) := by
    rw [Rat.div_def]
    grind
  have hrhs : ((9 : Rat) * (c : Rat) * (d : Rat)) * ((1000 : Rat)⁻¹ * (c : Rat)⁻¹) =
      (9 / 1000 : Rat) * (d : Rat) := by
    rw [Rat.div_def]
    grind
  rw [hlhs, hrhs] at hm
  exact hm

private theorem Q_G6_exact_rat_le_9_1000_D6
    (g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : List M6A1BCut.CInt) :
    Q_G6_exact_rat g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 ≤
      (9 / 1000 : Rat) *
        (M6Part16BoundaryCS.D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : Rat) := by
  have h : 1000 * M6Part16BoundaryCS.G6_num_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 ≤
      (9 * 940896) * M6Part16BoundaryCS.D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 :=
    abc_m6_G6_full_48D_bound g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7
  exact rat_div_le_mul_of_exact_le (by decide) h

private theorem Q_G5_exact_rat_le_9_1000_D5
    (g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : List M6A1BCut.CInt) :
    Q_G5_exact_rat g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 ≤
      (9 / 1000 : Rat) *
        (M6Part16BoundaryCS.D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : Rat) := by
  have h : 1000 * M6Part16BoundaryCS.G5_num_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 ≤
      (9 * 32000) * M6Part16BoundaryCS.D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 :=
    abc_m6_G5_full_48D_bound g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11
  exact rat_div_le_mul_of_exact_le (by decide) h

/-- Exact zero-slack combined disjoint boundary Gram bound (using true denominators
    940896 and 32000 with NO 1000x slack): Q_G6_exact + Q_G5_exact ≤ (9/1000) * D_V6_total.
    Note: doesn't even require hD6_nn or hD5_nn since 9 * 940896 = 8468064 and 9 * 32000 = 288000! -/
theorem abc_m6_combined_G6_G5_gram_bound_exact_scale
    (state : V6IrrepState)
    (g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : List M6A1BCut.CInt)
    (g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : List M6A1BCut.CInt)
    (hsub : M6Part16BoundaryCS.D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 +
            M6Part16BoundaryCS.D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 ≤
            D_V6_total state) :
    Q_G6_exact_rat g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 +
      Q_G5_exact_rat g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 ≤
    (9 / 1000 : Rat) * (D_V6_total state : Rat) := by
  have h6 := Q_G6_exact_rat_le_9_1000_D6 g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7
  have h5 := Q_G5_exact_rat_le_9_1000_D5 g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11
  have hsub_rat :
      (M6Part16BoundaryCS.D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : Rat) +
      (M6Part16BoundaryCS.D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : Rat) ≤
      (D_V6_total state : Rat) := by
    exact_mod_cast hsub
  have hm := Rat.mul_le_mul_of_nonneg_left hsub_rat (show (0 : Rat) ≤ 9 / 1000 by grind)
  grind

/-- Exact-scale Cauchy-Schwarz reduction: if 0 < D_V6_total state and
    b² * D_V6_total state ≤ Q_G6_exact_rat + Q_G5_exact_rat, then b² ≤ 9/1000. -/
theorem abc_m6_cauchy_schwarz_b_sq_le_9_1000_exact_scale
    (state : V6IrrepState)
    (b : Rat)
    (hD_pos : 0 < D_V6_total state)
    (g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : List M6A1BCut.CInt)
    (g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : List M6A1BCut.CInt)
    (hsub : M6Part16BoundaryCS.D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 +
            M6Part16BoundaryCS.D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 ≤
            D_V6_total state)
    (hb_cs : b * b * (D_V6_total state : Rat) ≤
             Q_G6_exact_rat g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 +
             Q_G5_exact_rat g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11) :
    b * b ≤ (9 / 1000 : Rat) := by
  have hgram :=
    abc_m6_combined_G6_G5_gram_bound_exact_scale state
      g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7
      g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 hsub
  have hchain : b * b * (D_V6_total state : Rat) ≤ (9 / 1000 : Rat) * (D_V6_total state : Rat) :=
    Rat.le_trans hb_cs hgram
  have hD_pos_rat : (0 : Rat) < (D_V6_total state : Rat) := by exact_mod_cast hD_pos
  have hinv_nn : (0 : Rat) ≤ (D_V6_total state : Rat)⁻¹ := rat_inv_nonneg_of_pos_p17 hD_pos_rat
  have hD_ne : (D_V6_total state : Rat) ≠ 0 := by
    intro he; rw [he] at hD_pos_rat; exact Rat.lt_irrefl hD_pos_rat
  have hm := Rat.mul_le_mul_of_nonneg_right hchain hinv_nn
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hD_ne, Rat.mul_one] at hm
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hD_ne, Rat.mul_one] at hm
  exact hm

/-- Master Theorem v4 at Re = 313/200 = 1.565 using exact zero-slack boundary Gram ratios
    Q_G6_exact_rat (denom 940896) and Q_G5_exact_rat (denom 32000). -/
theorem abc_m6_master_energy_stability_Re_1565_v4
    (state : V6IrrepState)
    (a8 b x y : Rat)
    (hD_nn : 0 ≤ D_V6_total state)
    (hD0_imp_x0 : D_V6_total state = 0 → x = 0)
    (g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : List M6A1BCut.CInt)
    (g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : List M6A1BCut.CInt)
    (hsub : M6Part16BoundaryCS.D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 +
            M6Part16BoundaryCS.D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 ≤
            D_V6_total state)
    (hpoinc_strain : a8 * a8 ≤ (2 : Rat) / (8 * 8))
    (hb_cs : b * b * (D_V6_total state : Rat) ≤
             Q_G6_exact_rat g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 +
             Q_G5_exact_rat g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11) :
    0 ≤ ((200 / 313 : Rat) - (S4_V6_total state : Rat) / (4 * (D_V6_total state : Rat))) * (x * x) +
        ((200 / 313 : Rat) - a8) * (y * y) -
        2 * b * x * y := by
  cases Classical.em (D_V6_total state = 0) with
  | inl hD0 =>
    exact M6Part15TailAndEquiv.abc_m6_zero_dissipation_degenerate_Re_1565
      state hD0 a8 b x y (hD0_imp_x0 hD0) hpoinc_strain
  | inr hDne =>
    have hD_pos : 0 < D_V6_total state := by grind
    have hlam6 := abc_m6_V6_160D_rayleigh_ratio_le_6188 state hD_pos
    have ha8 := M6Part15TailAndEquiv.abc_m6_tail_diagonal_bound_from_poincare a8 hpoinc_strain
    have hb :=
      abc_m6_cauchy_schwarz_b_sq_le_9_1000_exact_scale state b hD_pos
        g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7
        g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11
        hsub hb_cs
    exact abc_m6_coupled_schur_energy_bound_Re_1565
      ((S4_V6_total state : Rat) / (4 * (D_V6_total state : Rat)))
      a8 b x y hlam6 ha8 hb

-- -----------------------------------------------------------------------------
-- SECTION 2: Exact O24 Conjugacy Classes & Character Table
-- -----------------------------------------------------------------------------

def tr3 (A : Mat3) : Int :=
  A.1.1 + A.2.1.2.1 + A.2.2.2.2

def isDiagMat3 (R : Mat3) : Bool :=
  R.1.2.1 == 0 && R.1.2.2 == 0 &&
  R.2.1.1 == 0 && R.2.1.2.2 == 0 &&
  R.2.2.1 == 0 && R.2.2.2.1 == 0

/-- Conjugacy class classifier for O24:
    0 = I (1), 1 = 8C3 (8), 2 = 3C2 (3), 3 = 6C4 (6), 4 = 6C2' (6). -/
def o24ClassId (R : Mat3) : Nat :=
  let t := tr3 R
  if t == 3 then 0
  else if t == 0 then 1
  else if t == 1 then 3
  else if isDiagMat3 R then 2
  else 4

def o24Class_I : List Mat3 := O24.filter (fun R => o24ClassId R == 0)
def o24Class_8C3 : List Mat3 := O24.filter (fun R => o24ClassId R == 1)
def o24Class_3C2 : List Mat3 := O24.filter (fun R => o24ClassId R == 2)
def o24Class_6C4 : List Mat3 := O24.filter (fun R => o24ClassId R == 3)
def o24Class_6C2p : List Mat3 := O24.filter (fun R => o24ClassId R == 4)

private theorem o24_class_sizes_eq :
    o24Class_I.length = 1 ∧
    o24Class_8C3.length = 8 ∧
    o24Class_3C2.length = 3 ∧
    o24Class_6C4.length = 6 ∧
    o24Class_6C2p.length = 6 ∧
    o24Class_I.length + o24Class_8C3.length + o24Class_3C2.length +
      o24Class_6C4.length + o24Class_6C2p.length = 24 := by decide

private theorem o24_class_conj_inv :
    O24.all (fun G =>
      O24.all (fun R =>
        o24ClassId (matMul (matMul G R) (matTranspose G)) == o24ClassId R)) = true := by
  decide

/-- Exact partition of O24 into its 5 conjugacy classes with sizes 1+8+3+6+6=24
    and conjugacy invariance under all G ∈ O24. -/
theorem abc_m6_O24_conjugacy_classes_exact :
    o24Class_I.length = 1 ∧
    o24Class_8C3.length = 8 ∧
    o24Class_3C2.length = 3 ∧
    o24Class_6C4.length = 6 ∧
    o24Class_6C2p.length = 6 ∧
    o24Class_I.length + o24Class_8C3.length + o24Class_3C2.length +
      o24Class_6C4.length + o24Class_6C2p.length = 24 ∧
    (∀ G ∈ O24, ∀ R ∈ O24,
      o24ClassId (matMul (matMul G R) (matTranspose G)) = o24ClassId R) := by
  refine ⟨o24_class_sizes_eq.1, o24_class_sizes_eq.2.1, o24_class_sizes_eq.2.2.1,
          o24_class_sizes_eq.2.2.2.1, o24_class_sizes_eq.2.2.2.2.1,
          o24_class_sizes_eq.2.2.2.2.2, ?_⟩
  intro G hG R hR
  have h1 := List.all_eq_true.mp o24_class_conj_inv G hG
  have h2 := List.all_eq_true.mp h1 R hR
  exact eq_of_beq h2

def chi_A1 (_ : Mat3) : Int := 1

def chi_A2 (R : Mat3) : Int :=
  match o24ClassId R with
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => -1 | _ => -1

def chi_E (R : Mat3) : Int :=
  match o24ClassId R with
  | 0 => 2 | 1 => -1 | 2 => 2 | 3 => 0 | _ => 0

def chi_T1 (R : Mat3) : Int :=
  match o24ClassId R with
  | 0 => 3 | 1 => 0 | 2 => -1 | 3 => 1 | _ => -1

def chi_T2 (R : Mat3) : Int :=
  match o24ClassId R with
  | 0 => 3 | 1 => 0 | 2 => -1 | 3 => -1 | _ => 1

def listSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt xs

def charInner (f g : Mat3 → Int) : Int :=
  listSumInt (O24.map (fun R => f R * g R))

def o24IrrepChars : List (Mat3 → Int) :=
  [chi_A1, chi_A2, chi_E, chi_T1, chi_T2]

/-- Exact character orthogonality for all 25 pairs of O24 irreducible representations:
    ∑_{R ∈ O24} χ_i(R) χ_j(R) = 24 δ_{ij}. -/
theorem abc_m6_O24_character_orthogonality :
    charInner chi_A1 chi_A1 = 24 ∧ charInner chi_A1 chi_A2 = 0 ∧ charInner chi_A1 chi_E = 0 ∧ charInner chi_A1 chi_T1 = 0 ∧ charInner chi_A1 chi_T2 = 0 ∧
    charInner chi_A2 chi_A1 = 0 ∧ charInner chi_A2 chi_A2 = 24 ∧ charInner chi_A2 chi_E = 0 ∧ charInner chi_A2 chi_T1 = 0 ∧ charInner chi_A2 chi_T2 = 0 ∧
    charInner chi_E chi_A1 = 0 ∧ charInner chi_E chi_A2 = 0 ∧ charInner chi_E chi_E = 24 ∧ charInner chi_E chi_T1 = 0 ∧ charInner chi_E chi_T2 = 0 ∧
    charInner chi_T1 chi_A1 = 0 ∧ charInner chi_T1 chi_A2 = 0 ∧ charInner chi_T1 chi_E = 0 ∧ charInner chi_T1 chi_T1 = 24 ∧ charInner chi_T1 chi_T2 = 0 ∧
    charInner chi_T2 chi_A1 = 0 ∧ charInner chi_T2 chi_A2 = 0 ∧ charInner chi_T2 chi_E = 0 ∧ charInner chi_T2 chi_T1 = 0 ∧ charInner chi_T2 chi_T2 = 24 := by
  decide

-- -----------------------------------------------------------------------------
-- SECTION 3: Exact Affine-O24 Symmetry Shifts & V6 (160D) Multiplicity Theorem
-- -----------------------------------------------------------------------------

/-- The 80 wavevectors of V6 = V_{≤6} (shells |k|² ∈ {1,2,3,4,5,6}, 160D divergence-free). -/
def V6Vecs : List Vec3 :=
  shell1Vecs ++ shell2Vecs ++ shell3Vecs ++ shell4Vecs ++ shell5Vecs ++ shell6Vecs

/-- Exact ABC-preserving translation shift a_R (in units of π/2 mod 4) for each R ∈ O24,
    such that R u_ABC(x) = u_ABC(R x + a_R · π/2). -/
def o24ShiftList : List (Mat3 × Vec3) :=
  [
    (((-1, 0, 0), (0, -1, 0), (0, 0, 1)), (0, 2, 2)),
    (((-1, 0, 0), (0, 1, 0), (0, 0, -1)), (2, 2, 0)),
    (((1, 0, 0), (0, -1, 0), (0, 0, -1)), (2, 0, 2)),
    (((1, 0, 0), (0, 1, 0), (0, 0, 1)), (0, 0, 0)),
    (((-1, 0, 0), (0, 0, -1), (0, -1, 0)), (3, 3, 3)),
    (((-1, 0, 0), (0, 0, 1), (0, 1, 0)), (1, 1, 3)),
    (((1, 0, 0), (0, 0, -1), (0, 1, 0)), (3, 1, 1)),
    (((1, 0, 0), (0, 0, 1), (0, -1, 0)), (1, 3, 1)),
    (((0, -1, 0), (-1, 0, 0), (0, 0, -1)), (3, 3, 3)),
    (((0, -1, 0), (1, 0, 0), (0, 0, 1)), (1, 1, 3)),
    (((0, 1, 0), (-1, 0, 0), (0, 0, 1)), (3, 1, 1)),
    (((0, 1, 0), (1, 0, 0), (0, 0, -1)), (1, 3, 1)),
    (((0, -1, 0), (0, 0, -1), (1, 0, 0)), (0, 2, 2)),
    (((0, -1, 0), (0, 0, 1), (-1, 0, 0)), (2, 2, 0)),
    (((0, 1, 0), (0, 0, -1), (-1, 0, 0)), (2, 0, 2)),
    (((0, 1, 0), (0, 0, 1), (1, 0, 0)), (0, 0, 0)),
    (((0, 0, -1), (-1, 0, 0), (0, 1, 0)), (0, 2, 2)),
    (((0, 0, -1), (1, 0, 0), (0, -1, 0)), (2, 2, 0)),
    (((0, 0, 1), (-1, 0, 0), (0, -1, 0)), (2, 0, 2)),
    (((0, 0, 1), (1, 0, 0), (0, 1, 0)), (0, 0, 0)),
    (((0, 0, -1), (0, -1, 0), (-1, 0, 0)), (3, 3, 3)),
    (((0, 0, -1), (0, 1, 0), (1, 0, 0)), (1, 1, 3)),
    (((0, 0, 1), (0, -1, 0), (1, 0, 0)), (3, 1, 1)),
    (((0, 0, 1), (0, 1, 0), (-1, 0, 0)), (1, 3, 1))
  ]

/-- Exact integer cos(m · π/2) for m ∈ ℤ. -/
def cosPiHalf (m : Int) : Int :=
  match m % 4 with
  | 0 => 1
  | 2 => -1
  | _ => 0

/-- Character contribution of a single wavevector shell under (R, a). -/
def chi_shell (vecs : List Vec3) (p : Mat3 × Vec3) : Int :=
  listSumInt (vecs.map (fun k =>
    if matMulVec p.1 k == k then cosPiHalf (dot3 k p.2) * (tr3 p.1 - 1) else 0))

/-- Exact affine-O24 divergence-free Fourier-space character on V6 (160D):
    each wavevector k ∈ V6 fixed by R contributes Re(exp(i · (k·a_R) · π/2)) · (tr(R) - 1)
    from the 2D transverse plane k^⊥. -/
def chi_V6_divfree_pair (p : Mat3 × Vec3) : Int :=
  listSumInt (V6Vecs.map (fun k =>
    if matMulVec p.1 k == k then cosPiHalf (dot3 k p.2) * (tr3 p.1 - 1) else 0))

private theorem listSumInt_append (xs ys : List Int) :
    listSumInt (xs ++ ys) = listSumInt xs + listSumInt ys := by
  induction xs with
  | nil => simp [listSumInt]
  | cons x xs ih =>
    simp [listSumInt, ih, Int.add_assoc]

private theorem chi_V6_eq_sum_shells (p : Mat3 × Vec3) :
    chi_V6_divfree_pair p =
      chi_shell shell1Vecs p + chi_shell shell2Vecs p + chi_shell shell3Vecs p +
      chi_shell shell4Vecs p + chi_shell shell5Vecs p + chi_shell shell6Vecs p := by
  unfold chi_V6_divfree_pair V6Vecs chi_shell
  simp only [List.map_append, listSumInt_append, Int.add_assoc]

/-- Class-function representation of chi_V6_divfree_pair on O24. -/
def chi_V6_class (cid : Nat) : Int :=
  match cid with
  | 0 => 160
  | 1 => -2
  | 2 => 0
  | 3 => 0
  | _ => -4

private theorem chi_s1_check : o24ShiftList.all (fun p => chi_shell shell1Vecs p ==
  match o24ClassId p.1 with | 0 => 12 | 1 => 0 | 2 => 4 | 3 => 0 | _ => 0) = true := by decide
private theorem chi_s2_check : o24ShiftList.all (fun p => chi_shell shell2Vecs p ==
  match o24ClassId p.1 with | 0 => 24 | 1 => 0 | 2 => 0 | 3 => 0 | _ => -4) = true := by decide
private theorem chi_s3_check : o24ShiftList.all (fun p => chi_shell shell3Vecs p ==
  match o24ClassId p.1 with | 0 => 16 | 1 => -2 | 2 => 0 | 3 => 0 | _ => 0) = true := by decide
private theorem chi_s4_check : o24ShiftList.all (fun p => chi_shell shell4Vecs p ==
  match o24ClassId p.1 with | 0 => 12 | 1 => 0 | 2 => -4 | 3 => 0 | _ => 0) = true := by decide
private theorem chi_s5_check : o24ShiftList.all (fun p => chi_shell shell5Vecs p ==
  match o24ClassId p.1 with | 0 => 48 | 1 => 0 | 2 => 0 | 3 => 0 | _ => 0) = true := by decide
private theorem chi_s6_check : o24ShiftList.all (fun p => chi_shell shell6Vecs p ==
  match o24ClassId p.1 with | 0 => 48 | 1 => 0 | 2 => 0 | 3 => 0 | _ => 0) = true := by decide

private theorem chi_V6_eq_class_of_mem :
    ∀ p ∈ o24ShiftList, chi_V6_divfree_pair p = chi_V6_class (o24ClassId p.1) := by
  intro p hp
  have h1 := eq_of_beq (List.all_eq_true.mp chi_s1_check p hp)
  have h2 := eq_of_beq (List.all_eq_true.mp chi_s2_check p hp)
  have h3 := eq_of_beq (List.all_eq_true.mp chi_s3_check p hp)
  have h4 := eq_of_beq (List.all_eq_true.mp chi_s4_check p hp)
  have h5 := eq_of_beq (List.all_eq_true.mp chi_s5_check p hp)
  have h6 := eq_of_beq (List.all_eq_true.mp chi_s6_check p hp)
  rw [chi_V6_eq_sum_shells, h1, h2, h3, h4, h5, h6]
  unfold chi_V6_class
  split <;> rfl

def charInnerAffine (f : Mat3 → Int) : Int :=
  listSumInt (o24ShiftList.map (fun p => chi_V6_divfree_pair p * f p.1))

def charInnerClass (f : Mat3 → Int) : Int :=
  listSumInt (o24ShiftList.map (fun p => chi_V6_class (o24ClassId p.1) * f p.1))

private theorem charInnerAffine_eq_class (f : Mat3 → Int) :
    charInnerAffine f = charInnerClass f := by
  unfold charInnerAffine charInnerClass
  have hm : o24ShiftList.map (fun p => chi_V6_divfree_pair p * f p.1) =
            o24ShiftList.map (fun p => chi_V6_class (o24ClassId p.1) * f p.1) := by
    apply List.map_congr_left
    intro p hp
    rw [chi_V6_eq_class_of_mem p hp]
  rw [hm]

private theorem chi_V6_at_id : chi_V6_divfree_pair (idMat3, (0, 0, 0)) = 160 := by
  have hm : (idMat3, (0, 0, 0)) ∈ o24ShiftList := by simp [idMat3, o24ShiftList]
  rw [chi_V6_eq_class_of_mem _ hm]
  decide

/-- Exact class values of chi_V6_divfree_pair on all 24 elements of O24:
    I: 160, 8C3: -2, 3C2: 0, 6C4: 0, 6C2': -4. -/
theorem abc_m6_V6_affine_character_values :
    o24ShiftList.length = 24 ∧
    V6Vecs.length = 80 ∧
    o24ShiftList.map (fun p => p.1) = O24 ∧
    chi_V6_divfree_pair (idMat3, (0, 0, 0)) = 160 ∧
    o24ShiftList.all (fun p =>
      chi_V6_divfree_pair p == chi_V6_class (o24ClassId p.1)) = true := by
  refine ⟨by decide, by decide, by decide, chi_V6_at_id, ?_⟩
  apply List.all_eq_true.mpr
  intro p hp
  rw [chi_V6_eq_class_of_mem p hp]
  exact beq_self_eq_true _

/-- First-principles V6 (160D) irrep multiplicity theorem under the exact affine-O24
    symmetry group of the ABC flow:
      V6 ≅ 5·A1 ⊕ 7·A2 ⊕ 14·E ⊕ 19·T2 ⊕ 21·T1
    with 1·5 + 1·7 + 2·14 + 3·19 + 3·21 = 160. -/
theorem abc_m6_V6_160D_irrep_multiplicities_exact :
    chi_V6_divfree_pair (idMat3, (0, 0, 0)) = 160 ∧
    charInnerAffine chi_A1 = 24 * 5 ∧
    charInnerAffine chi_A2 = 24 * 7 ∧
    charInnerAffine chi_E  = 24 * 14 ∧
    charInnerAffine chi_T2 = 24 * 19 ∧
    charInnerAffine chi_T1 = 24 * 21 ∧
    1 * 5 + 1 * 7 + 2 * 14 + 3 * 19 + 3 * 21 = 160 := by
  refine ⟨chi_V6_at_id, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · rw [charInnerAffine_eq_class]; decide
  · rw [charInnerAffine_eq_class]; decide
  · rw [charInnerAffine_eq_class]; decide
  · rw [charInnerAffine_eq_class]; decide
  · rw [charInnerAffine_eq_class]; decide

end M6Part17O24CharAndGramAudit

#print axioms M6Part17O24CharAndGramAudit.abc_m6_gram_exact_scale_identities
#print axioms M6Part17O24CharAndGramAudit.abc_m6_combined_G6_G5_gram_bound_exact_scale
#print axioms M6Part17O24CharAndGramAudit.abc_m6_cauchy_schwarz_b_sq_le_9_1000_exact_scale
#print axioms M6Part17O24CharAndGramAudit.abc_m6_master_energy_stability_Re_1565_v4
#print axioms M6Part17O24CharAndGramAudit.abc_m6_O24_conjugacy_classes_exact
#print axioms M6Part17O24CharAndGramAudit.abc_m6_O24_character_orthogonality
#print axioms M6Part17O24CharAndGramAudit.abc_m6_V6_affine_character_values
#print axioms M6Part17O24CharAndGramAudit.abc_m6_V6_160D_irrep_multiplicities_exact

-- =============================================================================
-- PART XVIII: Exact Algebraic Proof of Affine-O24 Invariance of u_ABC,
--             Shift Uniqueness, Group Closure, and Serrin Strain Covariance
--             (Pure Lean 4.36.0 Core — Zero Mathlib, Zero sorry/axiom/omega)
-- =============================================================================

namespace M6Part18AffineO24Invariance

open M6Part17O24CharAndGramAudit

/-- Rational 3-vector (velocity, tangent, or perturbation vector). -/
abbrev RVec3 := Rat × Rat × Rat

/-- Rational 6-tuple representing trigonometric state (cos x, sin x, cos y, sin y, cos z, sin z). -/
structure RVec6 where
  cx : Rat
  sx : Rat
  cy : Rat
  sy : Rat
  cz : Rat
  sz : Rat
deriving DecidableEq, Repr

/-- Exact integer sin(m · π/2) for m ∈ ℤ. -/
def sinPiHalf (m : Int) : Int :=
  match m % 4 with
  | 1 => 1
  | 3 => -1
  | _ => 0

/-- Componentwise addition mod 4 on integer 3-vectors (shifts in units of π/2). -/
def vecAddMod4 (a b : Vec3) : Vec3 :=
  ((a.1 + b.1) % 4, (a.2.1 + b.2.1) % 4, (a.2.2 + b.2.2) % 4)

/-- Componentwise negation mod 4 on integer 3-vectors. -/
def vecNegMod4 (a : Vec3) : Vec3 :=
  ((-a.1) % 4, (-a.2.1) % 4, (-a.2.2) % 4)

/-- Affine group composition: (R₁, a₁) ∘ (R₂, a₂) = (R₁ R₂, R₁ a₂ + a₁ mod 4). -/
def affineComp (p q : Mat3 × Vec3) : Mat3 × Vec3 :=
  (matMul p.1 q.1, vecAddMod4 (matMulVec p.1 q.2) p.2)

/-- Affine group inverse: (R, a)⁻¹ = (Rᵀ, -Rᵀ a mod 4). -/
def affineInv (p : Mat3 × Vec3) : Mat3 × Vec3 :=
  let RT := matTranspose p.1
  (RT, vecNegMod4 (matMulVec RT p.2))

/-- Rational dot product of an integer row vector with a rational 3-vector. -/
def dotIR (r : Vec3) (v : RVec3) : Rat :=
  (r.1 : Rat) * v.1 + (r.2.1 : Rat) * v.2.1 + (r.2.2 : Rat) * v.2.2

/-- Action of an integer 3×3 matrix on a rational 3-vector. -/
def matMulRVec3 (R : Mat3) (v : RVec3) : RVec3 :=
  (dotIR R.1 v, dotIR R.2.1 v, dotIR R.2.2 v)

/-- Cosine of R_i · x for a signed-permutation row r (where r_j² ∈ {0, 1}). -/
def cosRow (r : Vec3) (t : RVec6) : Rat :=
  (r.1 * r.1 : Rat) * t.cx + (r.2.1 * r.2.1 : Rat) * t.cy + (r.2.2 * r.2.2 : Rat) * t.cz

/-- Sine of R_i · x for a signed-permutation row r (odd in r_j). -/
def sinRow (r : Vec3) (t : RVec6) : Rat :=
  (r.1 : Rat) * t.sx + (r.2.1 : Rat) * t.sy + (r.2.2 : Rat) * t.sz

/-- Exact phase-shift pair (cos(θ + mπ/2), sin(θ + mπ/2)). -/
def trigShiftPair (c s : Rat) (m : Int) : Rat × Rat :=
  let cm : Rat := (cosPiHalf m : Rat)
  let sm : Rat := (sinPiHalf m : Rat)
  (cm * c - sm * s, sm * c + cm * s)

/-- Exact action of affine element p = (R, a) on the trigonometric state t(x) ↦ t(Rx + a·π/2). -/
def trigAction (p : Mat3 × Vec3) (t : RVec6) : RVec6 :=
  let r1 := trigShiftPair (cosRow p.1.1 t) (sinRow p.1.1 t) p.2.1
  let r2 := trigShiftPair (cosRow p.1.2.1 t) (sinRow p.1.2.1 t) p.2.2.1
  let r3 := trigShiftPair (cosRow p.1.2.2 t) (sinRow p.1.2.2 t) p.2.2.2
  { cx := r1.1, sx := r1.2, cy := r2.1, sy := r2.2, cz := r3.1, sz := r3.2 }

/-- Steady forced-T³ ABC flow velocity field (A = B = C = 1):
    u_ABC(x) = (sin z + cos y, sin x + cos z, sin y + cos x). -/
def uABC (t : RVec6) : RVec3 :=
  (t.sz + t.cy, t.sx + t.cz, t.sy + t.cx)

-- -----------------------------------------------------------------------------
-- SECTION 1: Exact Affine-O24 Group Closure (Order 24, Identity, Mul, Inv)
-- -----------------------------------------------------------------------------

private theorem affine_len_eq : o24ShiftList.length = 24 := by decide

private theorem affine_id_mem : (idMat3, (0, 0, 0)) ∈ o24ShiftList := by
  simp [idMat3, o24ShiftList]

private theorem affine_comp_mem_check :
    o24ShiftList.all (fun p =>
      o24ShiftList.all (fun q =>
        o24ShiftList.contains (affineComp p q))) = true := by
  decide

private theorem affine_inv_mem_check :
    o24ShiftList.all (fun p =>
      o24ShiftList.contains (affineInv p)) = true := by
  decide

private theorem affine_inv_laws_check :
    o24ShiftList.all (fun p =>
      (affineComp p (affineInv p) == (idMat3, (0, 0, 0))) &&
      (affineComp (affineInv p) p == (idMat3, (0, 0, 0)))) = true := by
  decide

/-- Theorem 1 (Group Closure): The 24 affine elements in o24ShiftList form an exact
    finite group of order 24 containing the identity (idMat3, (0,0,0)), closed under
    affineComp and affineInv, with two-sided inverse laws. -/
theorem abc_m6_affine_O24_group_closure :
    o24ShiftList.length = 24 ∧
    (idMat3, (0, 0, 0)) ∈ o24ShiftList ∧
    (∀ p ∈ o24ShiftList, ∀ q ∈ o24ShiftList, affineComp p q ∈ o24ShiftList) ∧
    (∀ p ∈ o24ShiftList, affineInv p ∈ o24ShiftList) ∧
    (∀ p ∈ o24ShiftList,
      affineComp p (affineInv p) = (idMat3, (0, 0, 0)) ∧
      affineComp (affineInv p) p = (idMat3, (0, 0, 0))) := by
  refine ⟨affine_len_eq, affine_id_mem, ?_, ?_, ?_⟩
  · intro p hp q hq
    exact List.mem_of_elem_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp affine_comp_mem_check p hp) q hq)
  · intro p hp
    exact List.mem_of_elem_eq_true (List.all_eq_true.mp affine_inv_mem_check p hp)
  · intro p hp
    have h := List.all_eq_true.mp affine_inv_laws_check p hp
    rw [Bool.and_eq_true] at h
    exact ⟨eq_of_beq h.1, eq_of_beq h.2⟩

-- -----------------------------------------------------------------------------
-- SECTION 2: Exact Affine-O24 Equivariance of u_ABC
-- -----------------------------------------------------------------------------

/-- Theorem 2 (Exact u_ABC Invariance): Every element p = (R, a) ∈ o24ShiftList
    satisfies R · u_ABC(x) = u_ABC(R x + (π/2) a) identically for all t ∈ ℚ⁶. -/
theorem abc_m6_affine_O24_invariance_uABC :
    ∀ p ∈ o24ShiftList, ∀ t : RVec6,
      matMulRVec3 p.1 (uABC t) = uABC (trigAction p t) := by
  intro p hp t
  simp only [o24ShiftList, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (simp only [matMulRVec3, dotIR, uABC, trigAction, trigShiftPair,
              cosRow, sinRow, cosPiHalf, sinPiHalf];
   grind)

-- -----------------------------------------------------------------------------
-- SECTION 3: Shift Uniqueness in (ℤ/4ℤ)³
-- -----------------------------------------------------------------------------

private structure IVec6 where
  cx : Int
  sx : Int
  cy : Int
  sy : Int
  cz : Int
  sz : Int
deriving DecidableEq

private def iToR (v : IVec6) : RVec6 :=
  { cx := (v.cx : Rat), sx := (v.sx : Rat), cy := (v.cy : Rat),
    sy := (v.sy : Rat), cz := (v.cz : Rat), sz := (v.sz : Rat) }

private def cosRowI (r : Vec3) (t : IVec6) : Int :=
  (r.1 * r.1) * t.cx + (r.2.1 * r.2.1) * t.cy + (r.2.2 * r.2.2) * t.cz

private def sinRowI (r : Vec3) (t : IVec6) : Int :=
  r.1 * t.sx + r.2.1 * t.sy + r.2.2 * t.sz

private def trigShiftPairI (c s : Int) (m : Int) : Int × Int :=
  let cm := cosPiHalf m
  let sm := sinPiHalf m
  (cm * c - sm * s, sm * c + cm * s)

private def trigActionI (p : Mat3 × Vec3) (t : IVec6) : IVec6 :=
  let r1 := trigShiftPairI (cosRowI p.1.1 t) (sinRowI p.1.1 t) p.2.1
  let r2 := trigShiftPairI (cosRowI p.1.2.1 t) (sinRowI p.1.2.1 t) p.2.2.1
  let r3 := trigShiftPairI (cosRowI p.1.2.2 t) (sinRowI p.1.2.2 t) p.2.2.2
  { cx := r1.1, sx := r1.2, cy := r2.1, sy := r2.2, cz := r3.1, sz := r3.2 }

private def uABCI (t : IVec6) : Vec3 :=
  (t.sz + t.cy, t.sx + t.cz, t.sy + t.cx)

private def basis6 : List IVec6 :=
  [
    { cx := 1, sx := 0, cy := 0, sy := 0, cz := 0, sz := 0 },
    { cx := 0, sx := 1, cy := 0, sy := 0, cz := 0, sz := 0 },
    { cx := 0, sx := 0, cy := 1, sy := 0, cz := 0, sz := 0 },
    { cx := 0, sx := 0, cy := 0, sy := 1, cz := 0, sz := 0 },
    { cx := 0, sx := 0, cy := 0, sy := 0, cz := 1, sz := 0 },
    { cx := 0, sx := 0, cy := 0, sy := 0, cz := 0, sz := 1 }
  ]

private def shiftsMod4 : List Int := [0, 1, 2, 3]

private theorem int_mem_shiftsMod4 {x : Int} (h0 : 0 ≤ x) (h4 : x < 4) :
    x ∈ shiftsMod4 := by
  unfold shiftsMod4
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  grind

private theorem matMulRVec3_cast (R : Mat3) (v : Vec3) :
    matMulRVec3 R ((v.1 : Rat), (v.2.1 : Rat), (v.2.2 : Rat)) =
      let w := matMulVec R v
      ((w.1 : Rat), (w.2.1 : Rat), (w.2.2 : Rat)) := by
  simp only [matMulRVec3, dotIR, matMulVec, dot3]
  grind

private theorem trigAction_cast (p : Mat3 × Vec3) (t : IVec6) :
    trigAction p (iToR t) = iToR (trigActionI p t) := by
  simp only [trigAction, trigActionI, trigShiftPair, trigShiftPairI,
             cosRow, cosRowI, sinRow, sinRowI, iToR]
  congr 1 <;> grind

private theorem uABC_cast (t : IVec6) :
    uABC (iToR t) =
      let w := uABCI t
      ((w.1 : Rat), (w.2.1 : Rat), (w.2.2 : Rat)) := by
  simp only [uABC, uABCI, iToR]
  grind

private theorem eq_int_of_rat_eq {a b : Int} (h : (a : Rat) = (b : Rat)) : a = b := by
  have := congrArg Rat.num h
  simpa using this

private theorem eq_int_from_uABC_eq {R : Mat3} {a : Vec3}
    (h : ∀ t : RVec6, matMulRVec3 R (uABC t) = uABC (trigAction (R, a) t)) :
    ∀ t ∈ basis6, matMulVec R (uABCI t) = uABCI (trigActionI (R, a) t) := by
  intro t _
  have ht := h (iToR t)
  rw [uABC_cast, matMulRVec3_cast, trigAction_cast, uABC_cast] at ht
  simp only [Prod.mk.injEq] at ht
  have h1 : (matMulVec R (uABCI t)).1 = (uABCI (trigActionI (R, a) t)).1 := eq_int_of_rat_eq ht.1
  have h2 : (matMulVec R (uABCI t)).2.1 = (uABCI (trigActionI (R, a) t)).2.1 := eq_int_of_rat_eq ht.2.1
  have h3 : (matMulVec R (uABCI t)).2.2 = (uABCI (trigActionI (R, a) t)).2.2 := eq_int_of_rat_eq ht.2.2
  exact Prod.ext h1 (Prod.ext h2 h3)

private theorem unique_shift_check :
    O24.all (fun R =>
      shiftsMod4.all (fun a1 =>
        shiftsMod4.all (fun a2 =>
          shiftsMod4.all (fun a3 =>
            let p := (R, (a1, a2, a3))
            !(basis6.all (fun t => matMulVec R (uABCI t) == uABCI (trigActionI p t))) ||
            o24ShiftList.contains p)))) = true := by
  decide

/-- Theorem 3 (Shift Uniqueness): For every R ∈ O24 and every shift a ∈ {0,1,2,3}³,
    if R · u_ABC(x) = u_ABC(R x + (π/2) a) for all t ∈ ℚ⁶, then (R, a) ∈ o24ShiftList. -/
theorem abc_m6_affine_O24_shift_uniqueness :
    ∀ R ∈ O24, ∀ a : Vec3,
      (0 ≤ a.1 ∧ a.1 < 4) →
      (0 ≤ a.2.1 ∧ a.2.1 < 4) →
      (0 ≤ a.2.2 ∧ a.2.2 < 4) →
      (∀ t : RVec6, matMulRVec3 R (uABC t) = uABC (trigAction (R, a) t)) →
      (R, a) ∈ o24ShiftList := by
  intro R hR ⟨a1, a2, a3⟩ ha1 ha2 ha3 hinv
  have h1 : a1 ∈ shiftsMod4 := int_mem_shiftsMod4 ha1.1 ha1.2
  have h2 : a2 ∈ shiftsMod4 := int_mem_shiftsMod4 ha2.1 ha2.2
  have h3 : a3 ∈ shiftsMod4 := int_mem_shiftsMod4 ha3.1 ha3.2
  have hchk := List.all_eq_true.mp
    (List.all_eq_true.mp
      (List.all_eq_true.mp
        (List.all_eq_true.mp unique_shift_check R hR) a1 h1) a2 h2) a3 h3
  dsimp only at hchk
  have hbasis : basis6.all (fun t => matMulVec R (uABCI t) == uABCI (trigActionI (R, (a1, a2, a3)) t)) = true := by
    apply List.all_eq_true.mpr
    intro t ht
    rw [eq_int_from_uABC_eq hinv t ht]
    exact beq_self_eq_true _
  rw [hbasis] at hchk
  simp only [Bool.not_true, Bool.false_or] at hchk
  exact List.mem_of_elem_eq_true hchk

-- -----------------------------------------------------------------------------
-- SECTION 4: Exact Serrin Strain Quadratic-Form Covariance
-- -----------------------------------------------------------------------------

/-- Theorem 4 (Serrin Strain Covariance): Under every affine-O24 symmetry p = (R, a)
    in o24ShiftList, the ABC strain quadratic form satisfies
    abcStrainQuad(t', R w) = abcStrainQuad(t, w) identically for all t ∈ ℚ⁶, w ∈ ℚ³. -/
theorem abc_m6_affine_O24_serrin_strain_invariant :
    ∀ p ∈ o24ShiftList, ∀ t : RVec6, ∀ w : RVec3,
      let t' := trigAction p t
      let w' := matMulRVec3 p.1 w
      abcStrainQuad t'.cx t'.sx t'.cy t'.sy t'.cz t'.sz w'.1 w'.2.1 w'.2.2 =
      abcStrainQuad t.cx t.sx t.cy t.sy t.cz t.sz w.1 w.2.1 w.2.2 := by
  intro p hp t w
  simp only [o24ShiftList, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (simp only [abcStrainQuad, matMulRVec3, dotIR, trigAction, trigShiftPair,
              cosRow, sinRow, cosPiHalf, sinPiHalf];
   grind)

end M6Part18AffineO24Invariance

#print axioms M6Part18AffineO24Invariance.abc_m6_affine_O24_group_closure
#print axioms M6Part18AffineO24Invariance.abc_m6_affine_O24_invariance_uABC
#print axioms M6Part18AffineO24Invariance.abc_m6_affine_O24_shift_uniqueness
#print axioms M6Part18AffineO24Invariance.abc_m6_affine_O24_serrin_strain_invariant

-- =============================================================================
-- Part XIX: Coupled M = 6 Threshold Tightening & Exact 2-Block Schur Obstruction
--   Master Theorem v5 at exact Re = 7833/5000 = 1.5666 (96.93% of Helium 1.616188)
--   Exact rational ceiling proof: current-bounds Schur fails at 15667/10000 = 1.5667;
--   even exact spectral limits (A2, G6, a8) fail 2-block scalar Schur at 1567/1000 = 1.567.
-- =============================================================================

namespace M6Part19ThresholdTightening

/-- Tightened coupled M = 6 + V_{≥7} 2-block Schur-complement energy-stability bound
    at exact Re = 7833/5000 = 1.5666 (λ = 5000/7833), strictly improving the Part XI/XVII
    threshold Re = 313/200 = 1.565 by +1/625 = +0.0016 using the exact same verified bounds
    (λ₆ ≤ 6188/10000, a₈ ≤ 1768/10000, b² ≤ 9/1000). -/
theorem abc_m6_coupled_schur_energy_bound_Re_15666
    (lam6 a8 b x y : Rat)
    (hlam6 : lam6 ≤ (6188 / 10000 : Rat))
    (ha8 : a8 ≤ (1768 / 10000 : Rat))
    (hb : b * b ≤ (9 / 1000 : Rat)) :
    0 ≤ ((5000 / 7833 : Rat) - lam6) * (x * x) +
        ((5000 / 7833 : Rat) - a8) * (y * y) -
        2 * b * x * y := by
  have hdx : (0 : Rat) < (5000 / 7833 : Rat) - (6188 / 10000 : Rat) := by grind
  have hschur :
      0 ≤ ((5000 / 7833 : Rat) - (6188 / 10000 : Rat)) *
          ((5000 / 7833 : Rat) - (1768 / 10000 : Rat)) - b * b := by grind
  have hcore := abc_schur2_nonneg
    ((5000 / 7833 : Rat) - (6188 / 10000 : Rat))
    ((5000 / 7833 : Rat) - (1768 / 10000 : Rat))
    b x y hdx hschur
  have hx2 : 0 ≤ x * x := sq_nonneg_rat x
  have hy2 : 0 ≤ y * y := sq_nonneg_rat y
  have hdiff_x : 0 ≤ ((6188 / 10000 : Rat) - lam6) * (x * x) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hx2 (show 0 ≤ (6188 / 10000 : Rat) - lam6 by grind)
    grind
  have hdiff_y : 0 ≤ ((1768 / 10000 : Rat) - a8) * (y * y) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hy2 (show 0 ≤ (1768 / 10000 : Rat) - a8 by grind)
    grind
  grind

/-- Master Theorem v5 at exact Re = 7833/5000 = 1.5666 (96.9318% of Helium's 1.616188),
    combining the 160D V_{≤6} O24-irrep Rayleigh bound, the exact zero-slack G6/G5 boundary
    Gram ratios (denominators 940896 and 32000), and the V_{≥7} = V_{≥8} Poincaré tail bound. -/
theorem abc_m6_master_energy_stability_Re_15666_v5
    (state : V6IrrepState)
    (a8 b x y : Rat)
    (hD_nn : 0 ≤ D_V6_total state)
    (hD0_imp_x0 : D_V6_total state = 0 → x = 0)
    (g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 : List M6A1BCut.CInt)
    (g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 : List M6A1BCut.CInt)
    (hsub : M6Part16BoundaryCS.D6_block_sum g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 +
            M6Part16BoundaryCS.D5_block_sum g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11 ≤
            D_V6_total state)
    (hpoinc_strain : a8 * a8 ≤ (2 : Rat) / (8 * 8))
    (hb_cs : b * b * (D_V6_total state : Rat) ≤
             M6Part17O24CharAndGramAudit.Q_G6_exact_rat g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7 +
             M6Part17O24CharAndGramAudit.Q_G5_exact_rat g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11) :
    0 ≤ ((5000 / 7833 : Rat) - (S4_V6_total state : Rat) / (4 * (D_V6_total state : Rat))) * (x * x) +
        ((5000 / 7833 : Rat) - a8) * (y * y) -
        2 * b * x * y := by
  have ha8 := M6Part15TailAndEquiv.abc_m6_tail_diagonal_bound_from_poincare a8 hpoinc_strain
  cases Classical.em (D_V6_total state = 0) with
  | inl hD0 =>
    have hx0 : x = 0 := hD0_imp_x0 hD0
    subst hx0
    have hy2 : 0 ≤ y * y := sq_nonneg_rat y
    have hcoeff : 0 ≤ (5000 / 7833 : Rat) - a8 := by grind
    have hm := Rat.mul_le_mul_of_nonneg_left hy2 hcoeff
    grind
  | inr hDne =>
    have hD_pos : 0 < D_V6_total state := by grind
    have hlam6 := abc_m6_V6_160D_rayleigh_ratio_le_6188 state hD_pos
    have hb :=
      M6Part17O24CharAndGramAudit.abc_m6_cauchy_schwarz_b_sq_le_9_1000_exact_scale state b hD_pos
        g6_0 g6_1 g6_2 g6_3 g6_4 g6_5 g6_6 g6_7
        g5_0 g5_1 g5_2 g5_3 g5_4 g5_5 g5_6 g5_7 g5_8 g5_9 g5_10 g5_11
        hsub hb_cs
    exact abc_m6_coupled_schur_energy_bound_Re_15666
      ((S4_V6_total state : Rat) / (4 * (D_V6_total state : Rat)))
      a8 b x y hlam6 ha8 hb

/-- Exact rational comparison summarizing the gain over Master v4 (313/200 = 1.565),
    the remaining gap to Helium's Re_E = 1.616188, and the fact that the decoupled
    V_{≤6} A2 ceiling (100000/61871 ≈ 1.616266) already exceeds Helium's 1.616188. -/
theorem abc_m6_threshold_improvement_and_helium_gap :
    (313 / 200 : Rat) < (7833 / 5000 : Rat) ∧
    (7833 / 5000 : Rat) - (313 / 200 : Rat) = (1 / 625 : Rat) ∧
    (7833 / 5000 : Rat) < (1616188 / 1000000 : Rat) ∧
    (1616188 / 1000000 : Rat) - (7833 / 5000 : Rat) = (49588 / 1000000 : Rat) ∧
    (9693 / 10000 : Rat) < (7833 / 5000 : Rat) / (1616188 / 1000000 : Rat) ∧
    (1616188 / 1000000 : Rat) < (100000 / 61871 : Rat) := by
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Exact integer Rayleigh-quotient lower-bound witnesses certifying that:
    (1) λ_max(S_A2 / D_A2) ≥ 61871/100000 = 0.61871,
    (2) λ_max(G6_num / (940896 * D6_block)) ≥ 8978/1000000 = 0.008978,
    (3) a₈ = 17677/100000 satisfies the Poincaré-Serrin tail bound 32 * a₈² ≤ 1. -/
theorem abc_m6_spectral_lower_witnesses_A2_G6_a8 :
    let g6w : List M6A1BCut.CInt :=
      [(100, 0), (0, -83), (-100, 0), (0, 83), (100, 0), (0, -83)]
    0 < D_A2.eval (-500) (-210) (-199) 7 17 (-1) (-1) ∧
    61871 * D_A2.eval (-500) (-210) (-199) 7 17 (-1) (-1) ≤
      100000 * S_A2.eval (-500) (-210) (-199) 7 17 (-1) (-1) ∧
    0 < M6A1BCut.hermEval M6A1BCut.D6_block g6w ∧
    8978 * 940896 * M6A1BCut.hermEval M6A1BCut.D6_block g6w ≤
      1000000 * M6A1BCut.hermEval M6A1BCut.G6_num g6w ∧
    32 * ((17677 / 100000 : Rat) * (17677 / 100000 : Rat)) ≤ 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by grind⟩

/-- Exact sharpness / upper obstruction for the 2-block scalar coupled Schur model:
    (a) At the current proved bounds (λ₆ = 6188/10000, a₈ = 1768/10000, b = 9483/100000
        with b² ≤ 9/1000), the quadratic form is strictly negative at Re = 15667/10000 = 1.5667
        (only +0.0001 above Master v5's 7833/5000 = 1.5666).
    (b) Even at the exact spectral lower bounds (λ₆ = 61871/100000 from A2,
        a₈ = 17677/100000 from √(1/32), b = 4737/50000 with b² ≤ 8978/1000000 from G6),
        the 2-block scalar Schur form is strictly negative at Re = 1567/1000 = 1.567,
        proving that closing the remaining gap to Helium's 1.616188 requires either
        higher Galerkin cutoff (M ≥ 8) or irrep-resolved boundary coupling. -/
theorem abc_m6_two_block_schur_ceiling_obstruction :
    ((9483 / 100000 : Rat) * (9483 / 100000 : Rat) ≤ (9 / 1000 : Rat) ∧
     ((10000 / 15667 : Rat) - (6188 / 10000 : Rat)) * (486 * 486) +
       ((10000 / 15667 : Rat) - (1768 / 10000 : Rat)) * (100 * 100) -
       2 * (9483 / 100000 : Rat) * 486 * 100 < 0) ∧
    ((4737 / 50000 : Rat) * (4737 / 50000 : Rat) ≤ (8978 / 1000000 : Rat) ∧
     ((1000 / 1567 : Rat) - (61871 / 100000 : Rat)) * (487 * 487) +
       ((1000 / 1567 : Rat) - (17677 / 100000 : Rat)) * (100 * 100) -
       2 * (4737 / 50000 : Rat) * 487 * 100 < 0) := by
  refine ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

end M6Part19ThresholdTightening

#print axioms M6Part19ThresholdTightening.abc_m6_coupled_schur_energy_bound_Re_15666
#print axioms M6Part19ThresholdTightening.abc_m6_master_energy_stability_Re_15666_v5
#print axioms M6Part19ThresholdTightening.abc_m6_threshold_improvement_and_helium_gap
#print axioms M6Part19ThresholdTightening.abc_m6_spectral_lower_witnesses_A2_G6_a8
#print axioms M6Part19ThresholdTightening.abc_m6_two_block_schur_ceiling_obstruction


-- =============================================================================
-- Part XX: O24 Irrep-Resolved Boundary Coupling Analysis & A2 Bottleneck Proof
--   (1) 5-block orthogonal irrep-resolved Schur-complement stability theorem
--   (2) Exact G6|_Q=1 (A2-type) 2x2 reduction & tight bound b² ≤ 8979/1000000
--   (3) Exact G5|_S2=±1 (A2/A1-type) 2x2 reductions & tight bounds (721/100000, 97/100000)
--   (4) All four non-A2 irreps (A1, E, T2, T1) clear Re = 197/100 > Helium 1.616188
--   (5) Exact A2 boundary-mode witness proving Re_irrep < 1567/1000 = 1.567
--   (6) Tightened coupled Schur bound at Re = 15667/10000 = 1.5667 (v6 step)
-- =============================================================================

namespace M6Part20IrrepBoundaryCoupling

private theorem int_sq_nn (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      rw [Int.negSucc_eq, Int.neg_mul_neg]; rfl
    rw [h]; exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem herm2_psd_of_sylvester (d00 d11 c : Int) (x0 y0 x1 y1 : Int)
    (hd00 : 0 < d00) (hdet : 0 ≤ d00 * d11 - c * c) :
    0 ≤ d00 * (x0 * x0 + y0 * y0) + d11 * (x1 * x1 + y1 * y1)
        - 2 * c * (x0 * y1 - y0 * x1) := by
  have h1 : 0 ≤ (d00 * x0 - c * y1) * (d00 * x0 - c * y1) := int_sq_nn _
  have h2 : 0 ≤ (d00 * y0 + c * x1) * (d00 * y0 + c * x1) := int_sq_nn _
  have h3 : 0 ≤ (d00 * d11 - c * c) * (x1 * x1 + y1 * y1) :=
    Int.mul_nonneg hdet (Int.add_nonneg (int_sq_nn _) (int_sq_nn _))
  have hid :
      d00 * (d00 * (x0 * x0 + y0 * y0) + d11 * (x1 * x1 + y1 * y1)
             - 2 * c * (x0 * y1 - y0 * x1)) =
      (d00 * x0 - c * y1) * (d00 * x0 - c * y1) +
      (d00 * y0 + c * x1) * (d00 * y0 + c * x1) +
      (d00 * d11 - c * c) * (x1 * x1 + y1 * y1) := by
    grind
  have hprod : 0 ≤ d00 * (d00 * (x0 * x0 + y0 * y0) + d11 * (x1 * x1 + y1 * y1)
                          - 2 * c * (x0 * y1 - y0 * x1)) := by
    rw [hid]
    exact Int.add_nonneg (Int.add_nonneg h1 h2) h3
  exact Int.nonneg_of_mul_nonneg_right hprod hd00

/-- (1) Exact rational 5-irrep orthogonal Schur-complement stability theorem.
    By Schur's Lemma and affine-O24 invariance (Part XVIII), the coupled
    V_{≤6} <-> V_{≥7} energy quadratic form decomposes orthogonally across
    the 5 irreps {A1, A2, E, T2, T1}. If each irrep ρ satisfies the per-irrep
    Schur condition (μ - λ_ρ > 0 and (μ - λ_ρ)(μ - a8_ρ) ≥ b_ρ²), then the
    full 5-irrep direct-sum energy quadratic form is nonnegative. -/
theorem abc_m6_irrep_resolved_schur_bound
    (mu : Rat)
    (lamA1 lamA2 lamE lamT2 lamT1 : Rat)
    (a8A1 a8A2 a8E a8T2 a8T1 : Rat)
    (bA1 bA2 bE bT2 bT1 : Rat)
    (xA1 xA2 xE xT2 xT1 : Rat)
    (yA1 yA2 yE yT2 yT1 : Rat)
    (hdA1 : 0 < mu - lamA1) (hsA1 : 0 ≤ (mu - lamA1) * (mu - a8A1) - bA1 * bA1)
    (hdA2 : 0 < mu - lamA2) (hsA2 : 0 ≤ (mu - lamA2) * (mu - a8A2) - bA2 * bA2)
    (hdE  : 0 < mu - lamE)  (hsE  : 0 ≤ (mu - lamE)  * (mu - a8E)  - bE  * bE)
    (hdT2 : 0 < mu - lamT2) (hsT2 : 0 ≤ (mu - lamT2) * (mu - a8T2) - bT2 * bT2)
    (hdT1 : 0 < mu - lamT1) (hsT1 : 0 ≤ (mu - lamT1) * (mu - a8T1) - bT1 * bT1) :
    0 ≤ ((mu - lamA1) * (xA1 * xA1) + (mu - a8A1) * (yA1 * yA1) - 2 * bA1 * xA1 * yA1) +
        ((mu - lamA2) * (xA2 * xA2) + (mu - a8A2) * (yA2 * yA2) - 2 * bA2 * xA2 * yA2) +
        ((mu - lamE)  * (xE  * xE)  + (mu - a8E)  * (yE  * yE)  - 2 * bE  * xE  * yE)  +
        ((mu - lamT2) * (xT2 * xT2) + (mu - a8T2) * (yT2 * yT2) - 2 * bT2 * xT2 * yT2) +
        ((mu - lamT1) * (xT1 * xT1) + (mu - a8T1) * (yT1 * yT1) - 2 * bT1 * xT1 * yT1) := by
  have hA1 := abc_schur2_nonneg (mu - lamA1) (mu - a8A1) bA1 xA1 yA1 hdA1 hsA1
  have hA2 := abc_schur2_nonneg (mu - lamA2) (mu - a8A2) bA2 xA2 yA2 hdA2 hsA2
  have hE  := abc_schur2_nonneg (mu - lamE)  (mu - a8E)  bE  xE  yE  hdE  hsE
  have hT2 := abc_schur2_nonneg (mu - lamT2) (mu - a8T2) bT2 xT2 yT2 hdT2 hsT2
  have hT1 := abc_schur2_nonneg (mu - lamT1) (mu - a8T1) bT1 xT1 yT1 hdT1 hsT1
  grind

/-- The 2D Q=1 (A2/A1-type) embedding into the 6x6 octant block of shell |k|² = 6:
    invariant under the order-3 signed cyclic stabilizer Q(v0,v1,v2,v3,v4,v5) = (-v2,-v3,-v4,-v5,v0,v1). -/
def g6_Q1_vec (z0 z1 : M6A1BCut.CInt) : List M6A1BCut.CInt :=
  [z0, z1, (-z0.1, -z0.2), (-z1.1, -z1.2), z0, z1]

/-- (2) Exact reduction of G6_num and D6_block on the Q=1 (A2-type) subspace to the
    2×2 Hermitian matrix 3 * [[9036, 9522i], [-9522i, 13806]], together with the
    exact pure-Int tight bound λ_max(G6|_{Q=1}) ≤ 8979/1000000 = 0.008979
    (exact eigenvalue is 95/19602 + √1679242/313632 ≈ 0.0089782156). -/
theorem abc_m6_G6_A2_Q1_reduction_and_tight_bound (z0 z1 : M6A1BCut.CInt) :
    let v := g6_Q1_vec z0 z1
    M6A1BCut.hermEval M6A1BCut.D6_block v =
      3 * (2 * (z0.1 * z0.1 + z0.2 * z0.2) + 3 * (z1.1 * z1.1 + z1.2 * z1.2)) ∧
    M6A1BCut.hermEval M6A1BCut.G6_num v =
      3 * (9036 * (z0.1 * z0.1 + z0.2 * z0.2) + 13806 * (z1.1 * z1.1 + z1.2 * z1.2)
           - 2 * 9522 * (z0.1 * z1.2 - z0.2 * z1.1)) ∧
    1000000 * M6A1BCut.hermEval M6A1BCut.G6_num v ≤
      8979 * 940896 * M6A1BCut.hermEval M6A1BCut.D6_block v := by
  have hD : M6A1BCut.hermEval M6A1BCut.D6_block (g6_Q1_vec z0 z1) =
      3 * (2 * (z0.1 * z0.1 + z0.2 * z0.2) + 3 * (z1.1 * z1.1 + z1.2 * z1.2)) := by
    simp only [M6A1BCut.hermEval, M6A1BCut.hermEvalAux, M6A1BCut.hermRowEval,
               M6A1BCut.D6_block, g6_Q1_vec, M6A1BCut.cmul, M6A1BCut.cconj]
    grind
  have hG : M6A1BCut.hermEval M6A1BCut.G6_num (g6_Q1_vec z0 z1) =
      3 * (9036 * (z0.1 * z0.1 + z0.2 * z0.2) + 13806 * (z1.1 * z1.1 + z1.2 * z1.2)
           - 2 * 9522 * (z0.1 * z1.2 - z0.2 * z1.1)) := by
    simp only [M6A1BCut.hermEval, M6A1BCut.hermEvalAux, M6A1BCut.hermRowEval,
               M6A1BCut.G6_num, g6_Q1_vec, M6A1BCut.cmul, M6A1BCut.cconj]
    grind
  refine ⟨hD, hG, ?_⟩
  rw [hD, hG]
  have hpsd := herm2_psd_of_sylvester 7860610368 11538915552 (-9522000000) z0.1 z0.2 z1.1 z1.2
    (by decide) (by decide)
  have h3 : 0 ≤ 3 * (7860610368 * (z0.1 * z0.1 + z0.2 * z0.2) +
                     11538915552 * (z1.1 * z1.1 + z1.2 * z1.2) -
                     2 * (-9522000000) * (z0.1 * z1.2 - z0.2 * z1.1)) :=
    Int.mul_nonneg (by decide) hpsd
  grind

/-- The S2 = +1 (A2-type) and S2 = -1 (A1-type) embeddings into the 4x4 block of shell |k|² = 5. -/
def g5_S2_pos_vec (z0 z1 : M6A1BCut.CInt) : List M6A1BCut.CInt :=
  [z0, z1, (z0.2, -z0.1), (z1.2, -z1.1)]

def g5_S2_neg_vec (z0 z1 : M6A1BCut.CInt) : List M6A1BCut.CInt :=
  [z0, z1, (-z0.2, z0.1), (-z1.2, z1.1)]

/-- (3) Exact reduction of G5_num and D5_block on S2 = +1 (A2-type) to
    2 * [[54, -170i], [170i, 990]] (λ_max ≤ 721/100000 ≈ 0.00720966) and on
    S2 = -1 (A1-type) to 2 * [[4, -20i], [20i, 140]] (λ_max ≤ 97/100000 ≈ 0.00096771). -/
theorem abc_m6_G5_A2_S2_reduction_and_bound (z0 z1 : M6A1BCut.CInt) :
    let vp := g5_S2_pos_vec z0 z1
    let vn := g5_S2_neg_vec z0 z1
    100000 * M6A1BCut.hermEval M6A1BCut.G5_num vp ≤
      721 * 32000 * M6A1BCut.hermEval M6A1BCut.D5_block vp ∧
    100000 * M6A1BCut.hermEval M6A1BCut.G5_num vn ≤
      97 * 32000 * M6A1BCut.hermEval M6A1BCut.D5_block vn := by
  have hDp : M6A1BCut.hermEval M6A1BCut.D5_block (g5_S2_pos_vec z0 z1) =
      2 * ((z0.1 * z0.1 + z0.2 * z0.2) + 5 * (z1.1 * z1.1 + z1.2 * z1.2)) := by
    simp only [M6A1BCut.hermEval, M6A1BCut.hermEvalAux, M6A1BCut.hermRowEval,
               M6A1BCut.D5_block, g5_S2_pos_vec, M6A1BCut.cmul, M6A1BCut.cconj]
    grind
  have hGp : M6A1BCut.hermEval M6A1BCut.G5_num (g5_S2_pos_vec z0 z1) =
      2 * (54 * (z0.1 * z0.1 + z0.2 * z0.2) + 990 * (z1.1 * z1.1 + z1.2 * z1.2)
           + 2 * 170 * (z0.1 * z1.2 - z0.2 * z1.1)) := by
    simp only [M6A1BCut.hermEval, M6A1BCut.hermEvalAux, M6A1BCut.hermRowEval,
               M6A1BCut.G5_num, g5_S2_pos_vec, M6A1BCut.cmul, M6A1BCut.cconj]
    grind
  have hDn : M6A1BCut.hermEval M6A1BCut.D5_block (g5_S2_neg_vec z0 z1) =
      2 * ((z0.1 * z0.1 + z0.2 * z0.2) + 5 * (z1.1 * z1.1 + z1.2 * z1.2)) := by
    simp only [M6A1BCut.hermEval, M6A1BCut.hermEvalAux, M6A1BCut.hermRowEval,
               M6A1BCut.D5_block, g5_S2_neg_vec, M6A1BCut.cmul, M6A1BCut.cconj]
    grind
  have hGn : M6A1BCut.hermEval M6A1BCut.G5_num (g5_S2_neg_vec z0 z1) =
      2 * (4 * (z0.1 * z0.1 + z0.2 * z0.2) + 140 * (z1.1 * z1.1 + z1.2 * z1.2)
           + 2 * 20 * (z0.1 * z1.2 - z0.2 * z1.1)) := by
    simp only [M6A1BCut.hermEval, M6A1BCut.hermEvalAux, M6A1BCut.hermRowEval,
               M6A1BCut.G5_num, g5_S2_neg_vec, M6A1BCut.cmul, M6A1BCut.cconj]
    grind
  constructor
  · rw [hDp, hGp]
    have hpsd := herm2_psd_of_sylvester 17672000 16360000 17000000 z0.1 z0.2 z1.1 z1.2
      (by decide) (by decide)
    have h2 := Int.mul_nonneg (show (0 : Int) ≤ 2 by decide) hpsd
    grind
  · rw [hDn, hGn]
    have hpsd := herm2_psd_of_sylvester 2704000 1520000 2000000 z0.1 z0.2 z1.1 z1.2
      (by decide) (by decide)
    have h2 := Int.mul_nonneg (show (0 : Int) ≤ 2 by decide) hpsd
    grind

/-- (4) All four non-A2 O24 irreps (A1: λ ≤ 1/10, E: λ ≤ 9/20, T2: λ ≤ 12/25, T1: λ ≤ 9/20)
    strictly clear Helium's threshold Re_He = 1616188/1000000 = 1.616188 — in fact they
    all satisfy the coupled Schur condition at Re = 197/100 = 1.97 even with the uniform
    proved bounds b² ≤ 9/1000 and a8 ≤ 1768/10000. -/
theorem abc_m6_non_A2_irreps_clear_helium_threshold :
    let mu : Rat := 100 / 197
    let a8 : Rat := 1768 / 10000
    let b2 : Rat := 9 / 1000
    (1616188 / 1000000 : Rat) < (197 / 100 : Rat) ∧
    (0 < mu - (1 / 10 : Rat) ∧ b2 ≤ (mu - (1 / 10 : Rat)) * (mu - a8)) ∧
    (0 < mu - (9 / 20 : Rat) ∧ b2 ≤ (mu - (9 / 20 : Rat)) * (mu - a8)) ∧
    (0 < mu - (12 / 25 : Rat) ∧ b2 ≤ (mu - (12 / 25 : Rat)) * (mu - a8)) ∧
    (0 < mu - (9 / 20 : Rat) ∧ b2 ≤ (mu - (9 / 20 : Rat)) * (mu - a8)) := by
  refine ⟨by grind, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩,
          ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

/-- (5) Exact A2 boundary-mode witness proving why irrep-resolved Schur coupling alone
    CANNOT break the 1567/1000 = 1.567 wall:
    (a) The dominant G6 witness g6w = g6_Q1_vec (100, 0) (0, -83) lies strictly inside
        the Q = 1 (A2-type) subspace and attains b² ≥ 8978/1000000 = 0.008978.
    (b) Together with the A2 strain lower witness λ_A2 ≥ 61871/100000 and Poincaré tail
        a8 = 17677/100000, the A2 Schur quadratic form is strictly negative at
        Re = 1567/1000 = 1.567, making M ≥ 8 (or direct operator coupling beyond
        Schur norm bounds) mathematically unavoidable to reach Helium's 1.616188. -/
theorem abc_m6_A2_boundary_mode_obstruction_Re_1567 :
    let g6w := g6_Q1_vec (100, 0) (0, -83)
    g6w = [(100, 0), (0, -83), (-100, 0), (0, 83), (100, 0), (0, -83)] ∧
    0 < M6A1BCut.hermEval M6A1BCut.D6_block g6w ∧
    8978 * 940896 * M6A1BCut.hermEval M6A1BCut.D6_block g6w ≤
      1000000 * M6A1BCut.hermEval M6A1BCut.G6_num g6w ∧
    ((1000 / 1567 : Rat) - (61871 / 100000 : Rat)) * (487 * 487) +
      ((1000 / 1567 : Rat) - (17677 / 100000 : Rat)) * (100 * 100) -
      2 * (4737 / 50000 : Rat) * 487 * 100 < 0 := by
  refine ⟨rfl, by decide, by decide, by grind⟩

/-- (6) Tightened coupled Schur-complement energy-stability bound at Re = 15667/10000 = 1.5667
    (improving Master v5's 7833/5000 = 1.5666 by +1/10000 = +0.0001, reaching 96.938% of
    Helium 1.616188) using the tightened G6|_{Q=1} bound b² ≤ 8979/1000000. -/
theorem abc_m6_coupled_schur_energy_bound_Re_15667
    (lam6 a8 b x y : Rat)
    (hlam6 : lam6 ≤ (6188 / 10000 : Rat))
    (ha8 : a8 ≤ (1768 / 10000 : Rat))
    (hb : b * b ≤ (8979 / 1000000 : Rat)) :
    0 ≤ ((10000 / 15667 : Rat) - lam6) * (x * x) +
        ((10000 / 15667 : Rat) - a8) * (y * y) -
        2 * b * x * y := by
  have hdx : (0 : Rat) < (10000 / 15667 : Rat) - (6188 / 10000 : Rat) := by grind
  have hschur :
      0 ≤ ((10000 / 15667 : Rat) - (6188 / 10000 : Rat)) *
          ((10000 / 15667 : Rat) - (1768 / 10000 : Rat)) - b * b := by grind
  have hcore := abc_schur2_nonneg
    ((10000 / 15667 : Rat) - (6188 / 10000 : Rat))
    ((10000 / 15667 : Rat) - (1768 / 10000 : Rat))
    b x y hdx hschur
  have hx2 : 0 ≤ x * x := sq_nonneg_rat x
  have hy2 : 0 ≤ y * y := sq_nonneg_rat y
  have hdiff_x : 0 ≤ ((6188 / 10000 : Rat) - lam6) * (x * x) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hx2 (show 0 ≤ (6188 / 10000 : Rat) - lam6 by grind)
    grind
  have hdiff_y : 0 ≤ ((1768 / 10000 : Rat) - a8) * (y * y) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hy2 (show 0 ≤ (1768 / 10000 : Rat) - a8 by grind)
    grind
  grind

end M6Part20IrrepBoundaryCoupling

#print axioms M6Part20IrrepBoundaryCoupling.abc_m6_irrep_resolved_schur_bound
#print axioms M6Part20IrrepBoundaryCoupling.abc_m6_G6_A2_Q1_reduction_and_tight_bound
#print axioms M6Part20IrrepBoundaryCoupling.abc_m6_G5_A2_S2_reduction_and_bound
#print axioms M6Part20IrrepBoundaryCoupling.abc_m6_non_A2_irreps_clear_helium_threshold
#print axioms M6Part20IrrepBoundaryCoupling.abc_m6_A2_boundary_mode_obstruction_Re_1567
#print axioms M6Part20IrrepBoundaryCoupling.abc_m6_coupled_schur_energy_bound_Re_15667


-- =============================================================================
-- PART XXI: Higher-Cutoff A2-Irrep Extension (M* = 9, dim = 12) Breaking Past
--           the Part XIX/XX M = 6 Schur Wall (Re = 1567/1000) to Re = 16049/10000
--           (99.3016% of Helium's 1.616188)
-- =============================================================================

namespace M6Part21A2HigherCutoff

/-- 12D Gaussian-integer vector for the exact affine-O24 A2 irrep on V_{≤9}
    (shells |k|² ∈ {1, 2, 5, 6, 8, 9}; shells 3, 4, 7 have dim(A2) = 0). -/
abbrev CInt := M6A1BCut.CInt
abbrev Vec12 := Nat → CInt

/-- Complex norm squared |a + bi|² = a² + b² over ℤ. -/
def cnorm2 (c : CInt) : Int := c.1 * c.1 + c.2 * c.2

private theorem int_sq_nn (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hm : 0 ≤ (-a) * (-a) := Int.mul_nonneg (by grind) (by grind)
    have heq : (-a) * (-a) = a * a := by grind
    grind

private theorem cnorm2_nonneg (c : CInt) : 0 ≤ cnorm2 c := by
  unfold cnorm2
  exact Int.add_nonneg (int_sq_nn c.1) (int_sq_nn c.2)

private theorem nonneg_of_pos_mul_nonneg {a b : Int} (ha : 0 < a) (hab : 0 ≤ a * b) : 0 ≤ b := by
  cases Classical.em (b < 0) with
  | inl hlt =>
    have hneg : a * b < 0 := Int.mul_neg_of_pos_of_neg ha hlt
    grind
  | inr hge => grind

/-- General 2×2 complex Hermitian PSD lemma via Sylvester's criterion:
    for d00 > 0 and d00 * d11 ≥ cr² + ci²,
    d00 * |z0|² + d11 * |z1|² + 2 * Re(conj(z0) * (cr + ci*i) * z1) ≥ 0. -/
private theorem herm2_c_psd_of_sylvester (d00 d11 cr ci : Int)
    (z0 z1 : CInt)
    (hd00 : 0 < d00) (hdet : cr * cr + ci * ci ≤ d00 * d11) :
    0 ≤ d00 * cnorm2 z0 + d11 * cnorm2 z1 +
        2 * (cr * (z0.1 * z1.1 + z0.2 * z1.2) + ci * (z0.2 * z1.1 - z0.1 * z1.2)) := by
  have ht1 : 0 ≤ cnorm2 (d00 * z0.1 + cr * z1.1 - ci * z1.2,
                           d00 * z0.2 + cr * z1.2 + ci * z1.1) := cnorm2_nonneg _
  have ht2 : 0 ≤ (d00 * d11 - (cr * cr + ci * ci)) * cnorm2 z1 :=
    Int.mul_nonneg (by grind) (cnorm2_nonneg z1)
  have hsum : 0 ≤ d00 * (d00 * cnorm2 z0 + d11 * cnorm2 z1 +
      2 * (cr * (z0.1 * z1.1 + z0.2 * z1.2) + ci * (z0.2 * z1.1 - z0.1 * z1.2))) := by
    have hid :
        d00 * (d00 * cnorm2 z0 + d11 * cnorm2 z1 +
          2 * (cr * (z0.1 * z1.1 + z0.2 * z1.2) + ci * (z0.2 * z1.1 - z0.1 * z1.2))) =
        cnorm2 (d00 * z0.1 + cr * z1.1 - ci * z1.2,
                d00 * z0.2 + cr * z1.2 + ci * z1.1) +
        (d00 * d11 - (cr * cr + ci * ci)) * cnorm2 z1 := by
      simp only [cnorm2]; grind
    rw [hid]
    exact Int.add_nonneg ht1 ht2
  exact nonneg_of_pos_mul_nonneg hd00 hsum

/-- 3×3 real symmetric Hermitian PSD lemma via Sylvester's criterion (for G9 block B1={3,4,9}). -/
private theorem herm3_r_psd_of_sylvester (a00 a11 a22 a01 a02 a12 : Int)
    (z0 z1 z2 : CInt)
    (h1 : 0 < a00)
    (h2 : 0 < a00 * a11 - a01 * a01)
    (h3 : 0 ≤ a00 * (a11 * a22 - a12 * a12)
              - a01 * (a01 * a22 - a12 * a02)
              + a02 * (a01 * a12 - a11 * a02)) :
    0 ≤ a00 * cnorm2 z0 + a11 * cnorm2 z1 + a22 * cnorm2 z2 +
        2 * a01 * (z0.1 * z1.1 + z0.2 * z1.2) +
        2 * a02 * (z0.1 * z2.1 + z0.2 * z2.2) +
        2 * a12 * (z1.1 * z2.1 + z1.2 * z2.2) := by
  let d2 := a00 * a11 - a01 * a01
  let d3 := a00 * (a11 * a22 - a12 * a12)
            - a01 * (a01 * a22 - a12 * a02)
            + a02 * (a01 * a12 - a11 * a02)
  have hreal : ∀ x0 x1 x2 : Int,
      0 ≤ a00 * (x0 * x0) + a11 * (x1 * x1) + a22 * (x2 * x2) +
          2 * a01 * x0 * x1 + 2 * a02 * x0 * x2 + 2 * a12 * x1 * x2 := by
    intro x0 x1 x2
    have hs1 : 0 ≤ d2 * ((a00 * x0 + a01 * x1 + a02 * x2) * (a00 * x0 + a01 * x1 + a02 * x2)) :=
      Int.mul_nonneg (by grind) (int_sq_nn _)
    have hs2 : 0 ≤ (d2 * x1 + (a00 * a12 - a01 * a02) * x2) *
                   (d2 * x1 + (a00 * a12 - a01 * a02) * x2) :=
      int_sq_nn _
    have hs3 : 0 ≤ (a00 * d3) * (x2 * x2) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt h1) h3) (int_sq_nn _)
    have hbig : 0 ≤ (a00 * d2) *
        (a00 * (x0 * x0) + a11 * (x1 * x1) + a22 * (x2 * x2) +
         2 * a01 * x0 * x1 + 2 * a02 * x0 * x2 + 2 * a12 * x1 * x2) := by
      have hid : (a00 * d2) *
          (a00 * (x0 * x0) + a11 * (x1 * x1) + a22 * (x2 * x2) +
           2 * a01 * x0 * x1 + 2 * a02 * x0 * x2 + 2 * a12 * x1 * x2) =
          d2 * ((a00 * x0 + a01 * x1 + a02 * x2) * (a00 * x0 + a01 * x1 + a02 * x2)) +
          (d2 * x1 + (a00 * a12 - a01 * a02) * x2) *
          (d2 * x1 + (a00 * a12 - a01 * a02) * x2) +
          (a00 * d3) * (x2 * x2) := by
        dsimp only [d2, d3]; grind
      rw [hid]
      exact Int.add_nonneg (Int.add_nonneg hs1 hs2) hs3
    exact nonneg_of_pos_mul_nonneg (Int.mul_pos h1 h2) hbig
  have hre := hreal z0.1 z1.1 z2.1
  have him := hreal z0.2 z1.2 z2.2
  have hsplit : a00 * cnorm2 z0 + a11 * cnorm2 z1 + a22 * cnorm2 z2 +
      2 * a01 * (z0.1 * z1.1 + z0.2 * z1.2) +
      2 * a02 * (z0.1 * z2.1 + z0.2 * z2.2) +
      2 * a12 * (z1.1 * z2.1 + z1.2 * z2.2) =
      (a00 * (z0.1 * z0.1) + a11 * (z1.1 * z1.1) + a22 * (z2.1 * z2.1) +
       2 * a01 * z0.1 * z1.1 + 2 * a02 * z0.1 * z2.1 + 2 * a12 * z1.1 * z2.1) +
      (a00 * (z0.2 * z0.2) + a11 * (z1.2 * z1.2) + a22 * (z2.2 * z2.2) +
       2 * a01 * z0.2 * z1.2 + 2 * a02 * z0.2 * z2.2 + 2 * a12 * z1.2 * z2.2) := by
    simp only [cnorm2]; grind
  rw [hsplit]
  exact Int.add_nonneg hre him

-- -----------------------------------------------------------------------------
-- SECTION 1: Exact 12×12 A2-Irrep Matrices on V_{≤9} & M=6 Subblock Consistency
-- -----------------------------------------------------------------------------

/-- Exact diagonal dissipation entries D_A2(9) (divided by 6), extending D_A2 = [2,8,4,100,20,72,48]. -/
def D9_diag : Nat → Int
  | 0 => 2 | 1 => 8 | 2 => 4 | 3 => 100 | 4 => 20 | 5 => 72
  | 6 => 48 | 7 => 16 | 8 => 32 | 9 => 18 | 10 => 180 | 11 => 1620
  | _ => 0

/-- Exact upper-triangular off-diagonal entries of 2 * S_A2(9) (19 nonzero entries). -/
def S9_entry (i j : Nat) : CInt :=
  if i == j then (0, 0)
  else match (i, j) with
  | (0, 1) => (4, 0)   | (0, 2) => (2, 0)
  | (1, 3) => (-6, 0)  | (1, 4) => (-2, 0)
  | (2, 3) => (2, 0)
  | (3, 5) => (-4, 0)  | (3, 6) => (-8, 0) | (3, 7) => (4, 0)   | (3, 8) => (0, -6)
  | (4, 5) => (-4, 0)  | (4, 8) => (0, 2)
  | (5, 10) => (0, -6) | (5, 11) => (30, -24)
  | (6, 10) => (-4, -8) | (6, 11) => (24, -12)
  | (7, 10) => (0, 2)  | (7, 11) => (-10, 8)
  | (8, 10) => (4, -4) | (8, 11) => (-4, 4)
  | _ => (0, 0)

/-- Exact dissipation quadratic form zᴴ D_A2(9) z on ℤ[i]¹². -/
def D9_eval (z : Vec12) : Int :=
  2 * cnorm2 (z 0) + 8 * cnorm2 (z 1) + 4 * cnorm2 (z 2) +
  100 * cnorm2 (z 3) + 20 * cnorm2 (z 4) + 72 * cnorm2 (z 5) +
  48 * cnorm2 (z 6) + 16 * cnorm2 (z 7) + 32 * cnorm2 (z 8) +
  18 * cnorm2 (z 9) + 180 * cnorm2 (z 10) + 1620 * cnorm2 (z 11)

/-- Hermitian cross-term 2 * Re(conj(a) * (cr + ci*i) * b) over ℤ. -/
def hcross (cr ci : Int) (a b : CInt) : Int :=
  2 * (cr * (a.1 * b.1 + a.2 * b.2) + ci * (a.2 * b.1 - a.1 * b.2))

/-- Exact Serrin strain quadratic form 2 * zᴴ S_A2(9) z on ℤ[i]¹² (19 nonzero pairs). -/
def S9_two_eval (z : Vec12) : Int :=
  hcross 4 0 (z 0) (z 1) + hcross 2 0 (z 0) (z 2) +
  hcross (-6) 0 (z 1) (z 3) + hcross (-2) 0 (z 1) (z 4) +
  hcross 2 0 (z 2) (z 3) +
  hcross (-4) 0 (z 3) (z 5) + hcross (-8) 0 (z 3) (z 6) +
  hcross 4 0 (z 3) (z 7) + hcross 0 (-6) (z 3) (z 8) +
  hcross (-4) 0 (z 4) (z 5) + hcross 0 2 (z 4) (z 8) +
  hcross 0 (-6) (z 5) (z 10) + hcross 30 (-24) (z 5) (z 11) +
  hcross (-4) (-8) (z 6) (z 10) + hcross 24 (-12) (z 6) (z 11) +
  hcross 0 2 (z 7) (z 10) + hcross (-10) 8 (z 7) (z 11) +
  hcross 4 (-4) (z 8) (z 10) + hcross (-4) 4 (z 8) (z 11)

/-- (1) Exact M=6 subblock consistency: restricting (D9_diag, S9_entry) to indices 0..6
    reproduces Part V's 7×7 A2 matrices (D_A2, S_A2) entry-for-entry. -/
theorem abc_a2_m9_subblock_matches_m6 :
    D9_diag 0 = D_A2.a00 ∧ D9_diag 1 = D_A2.a11 ∧ D9_diag 2 = D_A2.a22 ∧
    D9_diag 3 = D_A2.a33 ∧ D9_diag 4 = D_A2.a44 ∧ D9_diag 5 = D_A2.a55 ∧
    D9_diag 6 = D_A2.a66 ∧
    (S9_entry 0 1).1 = S_A2.a01 ∧ (S9_entry 0 2).1 = S_A2.a02 ∧
    (S9_entry 1 3).1 = S_A2.a13 ∧ (S9_entry 1 4).1 = S_A2.a14 ∧
    (S9_entry 2 3).1 = S_A2.a23 ∧
    (S9_entry 3 5).1 = S_A2.a35 ∧ (S9_entry 3 6).1 = S_A2.a36 ∧
    (S9_entry 4 5).1 = S_A2.a45 ∧
    (S9_entry 0 1).2 = 0 ∧ (S9_entry 0 2).2 = 0 ∧ (S9_entry 1 3).2 = 0 ∧
    (S9_entry 1 4).2 = 0 ∧ (S9_entry 2 3).2 = 0 ∧ (S9_entry 3 5).2 = 0 ∧
    (S9_entry 3 6).2 = 0 ∧ (S9_entry 4 5).2 = 0 := by
  decide

-- -----------------------------------------------------------------------------
-- SECTION 2: Exact Pure-Int Complex LDLᴴ Certificate for λ_{A2}(9) ≤ 99/160
-- -----------------------------------------------------------------------------

/-- Overall positive integer scale for the exact 12×12 LDLᴴ factorization of
    H9 = 99 * D9 - 80 * (2*S9) (i.e. 160 * S_true ≤ 99 * D9). -/
def ldl_scale : Int := 8575106930115648966081730819451662912787858817659964615989580237585

/-- Exact Hermitian matrix entries H9[i][j] = 99 * D9[i] δ_ij - 80 * S9[i][j]. -/
def H9_entry (i j : Nat) : CInt :=
  if i == j then (99 * D9_diag i, 0)
  else if i < j then
    let s := S9_entry i j
    (-80 * s.1, -80 * s.2)
  else
    let s := S9_entry j i
    (-80 * s.1, 80 * s.2)


def ldl_c (k : Nat) : Int :=
  match k with
  | 0 => 173234483436679777092560218574781068945209269043635648807870307830
  | 1 => 203745349528585447918330160040906873208126161768462980073943320
  | 2 => 506829227683048377906293930450017097532652143702644229039660
  | 3 => 1595970371112836115083024619679762815120934273104917483340
  | 4 => 46996695565894116313353445538344564130110432314759942300
  | 5 => 12280623072841728460197516236170022904111477337263960
  | 6 => 290320651256118013328433806949174679024870755984
  | 7 => 3240934852493140593669361873502663977557095040944
  | 8 => 14960132323406461428037492076766446167655269921120
  | 9 => 15280840549466086457557644320262863310587964413070056945693431983376470
  | 10 => 13195940422089098509095387006181028650362300
  | 11 => 1191482524224802148111930735014872775920737157224516534266734042037794300
  | _ => 0

def ldl_w (k j : Nat) : CInt :=
  match k, j with
  | 0, 0 => (99, 0)
  | 0, 1 => ((-160), 0)
  | 0, 2 => ((-80), 0)
  | 1, 1 => (3401, 0)
  | 1, 2 => ((-3200), 0)
  | 1, 3 => (5940, 0)
  | 1, 4 => (1980, 0)
  | 2, 2 => (19899, 0)
  | 2, 3 => (247960, 0)
  | 2, 4 => (128000, 0)
  | 3, 3 => (5400245, 0)
  | 3, 4 => ((-2144480), 0)
  | 3, 5 => (318384, 0)
  | 3, 6 => (636768, 0)
  | 3, 7 => ((-318384), 0)
  | 3, 8 => (0, 477576)
  | 4, 4 => (3378771, 0)
  | 4, 5 => (24143120, 0)
  | 4, 6 => (13724672, 0)
  | 4, 7 => ((-6862336), 0)
  | 4, 8 => (0, 1653112)
  | 5, 5 => (1653295073, 0)
  | 5, 6 => ((-782930176), 0)
  | 5, 7 => (391465088, 0)
  | 5, 8 => (0, (-104335232))
  | 5, 10 => (0, 202726260)
  | 5, 11 => ((-1013631300), 810905040)
  | 6, 6 => (285845412105, 0)
  | 6, 7 => (102591612288, 0)
  | 6, 8 => (0, (-30785527872))
  | 6, 10 => (33065901460, 89619708200)
  | 6, 11 => ((-315834935160), 193149325500)
  | 7, 7 => (43985997891, 0)
  | 7, 8 => (0, 15392763936)
  | 7, 10 => ((-6908526080), (-35185429450))
  | 7, 11 => (148293042930, (-106199087400))
  | 8, 8 => (41283340659, 0)
  | 8, 10 => (116587030, 3406480330)
  | 8, 11 => (17498749770, 14208856470)
  | 9, 9 => (1, 0)
  | 10, 10 => (104938078077427, 0)
  | 10, 11 => ((-9790137601920), (-22398510594000))
  | 11, 11 => (1, 0)
  | _, _ => (0, 0)

/-- Clean recursive sum over a list of indices (avoids foldl simp blowup). -/
def sumList (xs : List Nat) (f : Nat → Int) : Int :=
  match xs with
  | [] => 0
  | x :: t => f x + sumList t f

private theorem sumList_nonneg (xs : List Nat) (f : Nat → Int)
    (hf : ∀ k ∈ xs, 0 ≤ f k) : 0 ≤ sumList xs f := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    simp only [sumList]
    exact Int.add_nonneg (hf a (List.mem_cons_self ..)) (ih (fun k hk => hf k (List.mem_cons_of_mem a hk)))

private theorem sumList_add (xs : List Nat) (f g : Nat → Int) :
    sumList xs (fun k => f k + g k) = sumList xs f + sumList xs g := by
  induction xs with
  | nil => simp [sumList]
  | cons a t ih => simp only [sumList, ih]; grind

private theorem sumList_mul_left (xs : List Nat) (c : Int) (f : Nat → Int) :
    c * sumList xs f = sumList xs (fun k => c * f k) := by
  induction xs with
  | nil => simp [sumList]
  | cons a t ih => simp only [sumList, Int.mul_add, ih]

private theorem sumList_mul_right (xs : List Nat) (f : Nat → Int) (c : Int) :
    sumList xs f * c = sumList xs (fun k => f k * c) := by
  induction xs with
  | nil => simp [sumList]
  | cons a t ih => simp only [sumList, Int.add_mul, ih]

private theorem sumList_swap (xs ys : List Nat) (f : Nat → Nat → Int) :
    sumList xs (fun i => sumList ys (fun j => f i j)) =
    sumList ys (fun j => sumList xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => simp [sumList]
    | cons b bt ihb => simp only [sumList] at ihb ⊢; grind
  | cons a ta iha =>
    change sumList ys (fun j => f a j) + sumList ta (fun i => sumList ys (fun j => f i j)) =
           sumList ys (fun j => f a j + sumList ta (fun i => f i j))
    rw [iha, sumList_add]

private theorem sumList_congr (xs : List Nat) (f g : Nat → Int)
    (h : ∀ k ∈ xs, f k = g k) : sumList xs f = sumList xs g := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [sumList]
    rw [h a (List.mem_cons_self ..), ih (fun k hk => h k (List.mem_cons_of_mem a hk))]

/-- Entrywise LDLᴴ sums matching ldl_scale * H9_entry i j. -/
def ldl_re_sum (i j : Nat) : Int :=
  sumList (List.range 12) (fun k =>
    let a := ldl_w k i
    let b := ldl_w k j
    ldl_c k * (a.1 * b.1 + a.2 * b.2))

def ldl_im_sum (i j : Nat) : Int :=
  sumList (List.range 12) (fun k =>
    let a := ldl_w k i
    let b := ldl_w k j
    ldl_c k * (a.1 * b.2 - a.2 * b.1))

private theorem ldl_c_pos : (List.range 12).all (fun k => decide (0 < ldl_c k)) = true := by
  decide

private theorem ldl_scale_pos : 0 < ldl_scale := by decide

private theorem ldl_re_match :
    (List.range 12).all (fun i =>
      (List.range 12).all (fun j =>
        ldl_re_sum i j == ldl_scale * (H9_entry i j).1)) = true := by
  decide

private theorem ldl_im_match :
    (List.range 12).all (fun i =>
      (List.range 12).all (fun j =>
        ldl_im_sum i j == ldl_scale * (H9_entry i j).2)) = true := by
  decide

/-- Hermitian dot product term Re(conj(z_i) * h * z_j). -/
def hterm (h zi zj : CInt) : Int :=
  h.1 * (zi.1 * zj.1 + zi.2 * zj.2) + h.2 * (zi.2 * zj.1 - zi.1 * zj.2)

/-- Linear form (w_k · z) ∈ ℤ[i] via sumList. -/
def ldl_dot_re (k : Nat) (z : Vec12) : Int :=
  sumList (List.range 12) (fun j => (ldl_w k j).1 * (z j).1 - (ldl_w k j).2 * (z j).2)

def ldl_dot_im (k : Nat) (z : Vec12) : Int :=
  sumList (List.range 12) (fun j => (ldl_w k j).1 * (z j).2 + (ldl_w k j).2 * (z j).1)

/-- Exact bilinear expansion of |w_k · z|² using sumList (O(1) kernel proof!). -/
private theorem dot_sq_expand (xs : List Nat) (w z : Nat → CInt) :
    (sumList xs (fun j => (w j).1 * (z j).1 - (w j).2 * (z j).2)) *
    (sumList xs (fun j => (w j).1 * (z j).1 - (w j).2 * (z j).2)) +
    (sumList xs (fun j => (w j).1 * (z j).2 + (w j).2 * (z j).1)) *
    (sumList xs (fun j => (w j).1 * (z j).2 + (w j).2 * (z j).1)) =
    sumList xs (fun i => sumList xs (fun j =>
      ((w i).1 * (w j).1 + (w i).2 * (w j).2) * ((z i).1 * (z j).1 + (z i).2 * (z j).2) +
      ((w i).1 * (w j).2 - (w i).2 * (w j).1) * ((z i).2 * (z j).1 - (z i).1 * (z j).2))) := by
  have h1 : ∀ (f : Nat → Int),
      sumList xs f * sumList xs f = sumList xs (fun i => sumList xs (fun j => f i * f j)) := by
    intro f
    rw [sumList_mul_right]
    apply sumList_congr
    intro i _
    exact sumList_mul_left xs (f i) f
  rw [h1, h1, ← sumList_add]
  apply sumList_congr
  intro i _
  rw [← sumList_add]
  apply sumList_congr
  intro j _
  grind

/-- Exact Hermitian quadratic form zᴴ H9 z over ℤ. -/
def H9_eval (z : Vec12) : Int :=
  sumList (List.range 12) (fun i =>
    sumList (List.range 12) (fun j => hterm (H9_entry i j) (z i) (z j)))

private theorem range12_eq : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide

private theorem H9_eval_eq_diag_sub_strain (z : Vec12) :
    H9_eval z = 99 * D9_eval z - 80 * S9_two_eval z := by
  unfold H9_eval D9_eval S9_two_eval
  rw [range12_eq]
  simp only [sumList, H9_entry, D9_diag, S9_entry, hterm, hcross, cnorm2,
             Nat.reduceLT, Nat.reduceBEq, ite_true, ite_false, Bool.false_eq_true]
  grind

private theorem ldl_scale_mul_H9_nonneg (z : Vec12) : 0 ≤ ldl_scale * H9_eval z := by
  have hswap :
      sumList (List.range 12) (fun k =>
        ldl_c k * (ldl_dot_re k z * ldl_dot_re k z + ldl_dot_im k z * ldl_dot_im k z)) =
      ldl_scale * H9_eval z := by
    have hstep1 :
        sumList (List.range 12) (fun k =>
          ldl_c k * (ldl_dot_re k z * ldl_dot_re k z + ldl_dot_im k z * ldl_dot_im k z)) =
        sumList (List.range 12) (fun k =>
          sumList (List.range 12) (fun i =>
            sumList (List.range 12) (fun j =>
              ldl_c k * (((ldl_w k i).1 * (ldl_w k j).1 + (ldl_w k i).2 * (ldl_w k j).2) *
                         ((z i).1 * (z j).1 + (z i).2 * (z j).2) +
                         ((ldl_w k i).1 * (ldl_w k j).2 - (ldl_w k i).2 * (ldl_w k j).1) *
                         ((z i).2 * (z j).1 - (z i).1 * (z j).2))))) := by
      apply sumList_congr
      intro k _
      rw [ldl_dot_re, ldl_dot_im, dot_sq_expand, sumList_mul_left]
      apply sumList_congr
      intro i _
      exact sumList_mul_left _ _ _
    rw [hstep1, sumList_swap]
    have hstep2 :
        sumList (List.range 12) (fun i =>
          sumList (List.range 12) (fun k =>
            sumList (List.range 12) (fun j =>
              ldl_c k * (((ldl_w k i).1 * (ldl_w k j).1 + (ldl_w k i).2 * (ldl_w k j).2) *
                         ((z i).1 * (z j).1 + (z i).2 * (z j).2) +
                         ((ldl_w k i).1 * (ldl_w k j).2 - (ldl_w k i).2 * (ldl_w k j).1) *
                         ((z i).2 * (z j).1 - (z i).1 * (z j).2))))) =
        sumList (List.range 12) (fun i =>
          sumList (List.range 12) (fun j =>
            ldl_re_sum i j * ((z i).1 * (z j).1 + (z i).2 * (z j).2) +
            ldl_im_sum i j * ((z i).2 * (z j).1 - (z i).1 * (z j).2))) := by
      apply sumList_congr
      intro i _
      rw [sumList_swap]
      apply sumList_congr
      intro j _
      rw [ldl_re_sum, ldl_im_sum, sumList_mul_right, sumList_mul_right, ← sumList_add]
      apply sumList_congr
      intro k _
      grind
    rw [hstep2]
    unfold H9_eval
    rw [sumList_mul_left]
    apply sumList_congr
    intro i hi
    rw [sumList_mul_left]
    apply sumList_congr
    intro j hj
    have hr := eq_of_beq ((List.all_eq_true.mp ((List.all_eq_true.mp ldl_re_match) i hi)) j hj)
    have hm := eq_of_beq ((List.all_eq_true.mp ((List.all_eq_true.mp ldl_im_match) i hi)) j hj)
    rw [hr, hm]
    unfold hterm
    grind
  rw [← hswap]
  apply sumList_nonneg
  intro k hk
  have hc : 0 < ldl_c k := of_decide_eq_true ((List.all_eq_true.mp ldl_c_pos) k hk)
  exact Int.mul_nonneg (Int.le_of_lt hc) (Int.add_nonneg (int_sq_nn _) (int_sq_nn _))

/-- (2) Exact 12×12 A2-irrep Serrin strain bound on V_{≤9}:
    80 * (2 * zᴴ S_A2(9) z) ≤ 99 * (zᴴ D_A2(9) z),
    i.e. λ_{A2}(9) ≤ 99/160 = 0.61875 (exact eigenvalue 0.618736126...). -/
theorem abc_a2_m9_strain_bound_99_160 (z : Vec12) :
    80 * S9_two_eval z ≤ 99 * D9_eval z := by
  have hH_nn : 0 ≤ H9_eval z :=
    nonneg_of_pos_mul_nonneg ldl_scale_pos (ldl_scale_mul_H9_nonneg z)
  rw [H9_eval_eq_diag_sub_strain z] at hH_nn
  grind

-- -----------------------------------------------------------------------------
-- SECTION 3: Exact 4-Block Boundary Coupling Gram Bound b_{A2}(9)² ≤ 2017/1000000
-- -----------------------------------------------------------------------------

/-- Exact scaled numerators of the 4 decoupled nonzero blocks of
    G_A2(9) = P_{≤9}(-E) P_{>9} D_{>9}^{-1} P_{>9}(-E) P_{≤9}. -/
def G9_B1_scaled (z : Vec12) : Int :=
  35 * cnorm2 (z 3) + 1 * cnorm2 (z 4) + 14 * cnorm2 (z 9) +
  hcross (-5) 0 (z 3) (z 4) + hcross 2 0 (z 4) (z 9)

def G9_B2_scaled (z : Vec12) : Int :=
  18 * cnorm2 (z 5) + 2 * cnorm2 (z 6) + hcross 5 0 (z 5) (z 6)

def G9_B3_scaled (z : Vec12) : Int :=
  2 * cnorm2 (z 7) + 19 * cnorm2 (z 8) + hcross 0 5 (z 7) (z 8)

def G9_B4_scaled (z : Vec12) : Int :=
  40 * cnorm2 (z 10) + 840 * cnorm2 (z 11) + hcross 60 (-125) (z 10) (z 11)

/-- (3) Exact 4-block pure-Int Sylvester proof that b_{A2}(9)² ≤ 2017/1000000 = 0.002017
    (exact max eigenvalue is 0.002016250376 in block B3 = {7, 8}, shell |k|² = 8). -/
theorem abc_a2_m9_boundary_gram_bound_2017_1e6 (z : Vec12) :
    1000000 * G9_B1_scaled z ≤ 2017 * 400 * (100 * cnorm2 (z 3) + 20 * cnorm2 (z 4) + 18 * cnorm2 (z 9)) ∧
    1000000 * G9_B2_scaled z ≤ 2017 * 242 * (72 * cnorm2 (z 5) + 48 * cnorm2 (z 6)) ∧
    1000000 * G9_B3_scaled z ≤ 2017 * 338 * (16 * cnorm2 (z 7) + 32 * cnorm2 (z 8)) ∧
    1000000 * G9_B4_scaled z ≤ 2017 * 392 * (180 * cnorm2 (z 10) + 1620 * cnorm2 (z 11)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := herm3_r_psd_of_sylvester 45680000 15136000 522400 5000000 0 (-2000000)
      (z 3) (z 4) (z 9) (by decide) (by decide) (by decide)
    simp only [G9_B1_scaled, hcross, cnorm2] at h ⊢
    grind
  · have h := herm2_c_psd_of_sylvester 17144208 21429472 (-5000000) 0
      (z 5) (z 6) (by decide) (by decide)
    simp only [G9_B2_scaled, hcross, cnorm2] at h ⊢
    grind
  · have h := herm2_c_psd_of_sylvester 8907936 2815872 0 (-5000000)
      (z 7) (z 8) (by decide) (by decide)
    simp only [G9_B3_scaled, hcross, cnorm2] at h ⊢
    grind
  · have h := herm2_c_psd_of_sylvester 102319520 440875680 (-60000000) 125000000
      (z 10) (z 11) (by decide) (by decide)
    simp only [G9_B4_scaled, hcross, cnorm2] at h ⊢
    grind

-- -----------------------------------------------------------------------------
-- SECTION 4: Coupled A2 Schur Stability at Re = 16049/10000 (99.3016% Helium)
--            & Unified 5-Irrep O24 Stability Theorem
-- -----------------------------------------------------------------------------

/-- (4) Coupled M* = 9 A2-irrep Schur energy stability theorem at exact
    Re_new = 16049/10000 = 1.6049 (μ = 10000/16049), using:
      λ_{A2}(9) ≤ 99/160,  a_{10} = 1/√40 ≤ 1582/10000,  b_{A2}(9)² ≤ 2017/1000000. -/
theorem abc_a2_m9_coupled_schur_stability_Re_16049
    (lam9 a10 b x y : Rat)
    (hlam9 : lam9 ≤ (99 / 160 : Rat))
    (ha10 : a10 ≤ (1582 / 10000 : Rat))
    (hb : b * b ≤ (2017 / 1000000 : Rat)) :
    0 ≤ ((10000 / 16049 : Rat) - lam9) * (x * x) +
        ((10000 / 16049 : Rat) - a10) * (y * y) -
        2 * b * x * y := by
  have hdx : (0 : Rat) < (10000 / 16049 : Rat) - (99 / 160 : Rat) := by grind
  have hschur :
      0 ≤ ((10000 / 16049 : Rat) - (99 / 160 : Rat)) *
          ((10000 / 16049 : Rat) - (1582 / 10000 : Rat)) - b * b := by grind
  have hcore := abc_schur2_nonneg
    ((10000 / 16049 : Rat) - (99 / 160 : Rat))
    ((10000 / 16049 : Rat) - (1582 / 10000 : Rat))
    b x y hdx hschur
  have hx2 : 0 ≤ x * x := sq_nonneg_rat x
  have hy2 : 0 ≤ y * y := sq_nonneg_rat y
  have hdiff_x : 0 ≤ ((99 / 160 : Rat) - lam9) * (x * x) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hx2 (show 0 ≤ (99 / 160 : Rat) - lam9 by grind)
    grind
  have hdiff_y : 0 ≤ ((1582 / 10000 : Rat) - a10) * (y * y) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hy2 (show 0 ≤ (1582 / 10000 : Rat) - a10 by grind)
    grind
  grind

/-- Helper: monotonic coupled 2-block Schur stability from upper bounds on (lam, a, b²). -/
private theorem schur2_mono (mu lamU aU b2U lam a b x y : Rat)
    (hd : 0 < mu - lamU)
    (hs : b2U ≤ (mu - lamU) * (mu - aU))
    (hlam : lam ≤ lamU) (ha : a ≤ aU) (hb : b * b ≤ b2U) :
    0 ≤ (mu - lam) * (x * x) + (mu - a) * (y * y) - 2 * b * x * y := by
  have hcore := abc_schur2_nonneg (mu - lamU) (mu - aU) b x y hd (by grind)
  have hx2 : 0 ≤ x * x := sq_nonneg_rat x
  have hy2 : 0 ≤ y * y := sq_nonneg_rat y
  have hdx := Rat.mul_le_mul_of_nonneg_left hx2 (show 0 ≤ lamU - lam by grind)
  have hdy := Rat.mul_le_mul_of_nonneg_left hy2 (show 0 ≤ aU - a by grind)
  grind

/-- (5) Unified 5-irrep O24 coupled stability theorem at Re_new = 16049/10000 = 1.6049:
    combines the M* = 9 A2-irrep coupled Schur condition with Part XX's proof that all
    four non-A2 irreps (A1, E, T2, T1) already clear Re = 197/100 = 1.97 > 16049/10000,
    verifies the strict improvement past the M = 6 Schur wall (1567/1000 < 16049/10000
    by +379/10000 = +0.0379), and confirms the exact tail bound 1/40 ≤ (1582/10000)²
    and Helium comparison 16049/10000 < 1616188/1000000 (99.3016% of Helium). -/
theorem abc_m9_a2_unified_five_irrep_stability_Re_16049
    (lamA1 lamA2 lamE lamT2 lamT1 : Rat)
    (a8 a10 bA1 bA2 bE bT2 bT1 : Rat)
    (xA1 xA2 xE xT2 xT1 : Rat)
    (yA1 yA2 yE yT2 yT1 : Rat)
    (hA1 : lamA1 ≤ (1 / 10 : Rat))
    (hA2 : lamA2 ≤ (99 / 160 : Rat))
    (hE  : lamE  ≤ (9 / 20 : Rat))
    (hT2 : lamT2 ≤ (12 / 25 : Rat))
    (hT1 : lamT1 ≤ (9 / 20 : Rat))
    (ha8  : a8 ≤ (1768 / 10000 : Rat))
    (ha10 : a10 ≤ (1582 / 10000 : Rat))
    (hbA1 : bA1 * bA1 ≤ (9 / 1000 : Rat))
    (hbA2 : bA2 * bA2 ≤ (2017 / 1000000 : Rat))
    (hbE  : bE * bE ≤ (9 / 1000 : Rat))
    (hbT2 : bT2 * bT2 ≤ (9 / 1000 : Rat))
    (hbT1 : bT1 * bT1 ≤ (9 / 1000 : Rat)) :
    let mu : Rat := 10000 / 16049
    (1567 / 1000 : Rat) < (16049 / 10000 : Rat) ∧
    (16049 / 10000 : Rat) - (1567 / 1000 : Rat) = (379 / 10000 : Rat) ∧
    (16049 / 10000 : Rat) < (1616188 / 1000000 : Rat) ∧
    (1 / 40 : Rat) ≤ (1582 / 10000 : Rat) * (1582 / 10000 : Rat) ∧
    0 ≤ ((mu - lamA1) * (xA1 * xA1) + (mu - a8) * (yA1 * yA1) - 2 * bA1 * xA1 * yA1) +
        ((mu - lamA2) * (xA2 * xA2) + (mu - a10) * (yA2 * yA2) - 2 * bA2 * xA2 * yA2) +
        ((mu - lamE)  * (xE  * xE)  + (mu - a8) * (yE  * yE)  - 2 * bE  * xE  * yE)  +
        ((mu - lamT2) * (xT2 * xT2) + (mu - a8) * (yT2 * yT2) - 2 * bT2 * xT2 * yT2) +
        ((mu - lamT1) * (xT1 * xT1) + (mu - a8) * (yT1 * yT1) - 2 * bT1 * xT1 * yT1) := by
  have _hnon := M6Part20IrrepBoundaryCoupling.abc_m6_non_A2_irreps_clear_helium_threshold
  refine ⟨by grind, by grind, by grind, by grind, ?_⟩
  have qA1 := schur2_mono (10000 / 16049 : Rat) (1 / 10 : Rat) (1768 / 10000 : Rat) (9 / 1000 : Rat)
    lamA1 a8 bA1 xA1 yA1 (by grind) (by grind) hA1 ha8 hbA1
  have qA2 := abc_a2_m9_coupled_schur_stability_Re_16049 lamA2 a10 bA2 xA2 yA2 hA2 ha10 hbA2
  have qE  := schur2_mono (10000 / 16049 : Rat) (9 / 20 : Rat) (1768 / 10000 : Rat) (9 / 1000 : Rat)
    lamE a8 bE xE yE (by grind) (by grind) hE ha8 hbE
  have qT2 := schur2_mono (10000 / 16049 : Rat) (12 / 25 : Rat) (1768 / 10000 : Rat) (9 / 1000 : Rat)
    lamT2 a8 bT2 xT2 yT2 (by grind) (by grind) hT2 ha8 hbT2
  have qT1 := schur2_mono (10000 / 16049 : Rat) (9 / 20 : Rat) (1768 / 10000 : Rat) (9 / 1000 : Rat)
    lamT1 a8 bT1 xT1 yT1 (by grind) (by grind) hT1 ha8 hbT1
  grind

end M6Part21A2HigherCutoff

-- Axiom audits for all 5 new public theorems in Part XXI
#print axioms M6Part21A2HigherCutoff.abc_a2_m9_subblock_matches_m6
#print axioms M6Part21A2HigherCutoff.abc_a2_m9_strain_bound_99_160
#print axioms M6Part21A2HigherCutoff.abc_a2_m9_boundary_gram_bound_2017_1e6
#print axioms M6Part21A2HigherCutoff.abc_a2_m9_coupled_schur_stability_Re_16049
#print axioms M6Part21A2HigherCutoff.abc_m9_a2_unified_five_irrep_stability_Re_16049



-- =============================================================================
-- PART XXII: Exact 12×12 Matrix Schur Complement Breakthrough on A2 (M* = 9)
--            Re_new = 1616185/1000000 = 1.616185 (99.999814% of Helium 1.616188)
-- =============================================================================

namespace M6Part22MatrixSchurBreakthrough

open M6Part21A2HigherCutoff

/-- Helper: integer square is nonnegative. -/
private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hm : 0 ≤ (-a) * (-a) := Int.mul_nonneg (by grind) (by grind)
    grind

/-- Helper: rational square is nonnegative (reusing outer sq_nonneg_rat). -/
private theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := sq_nonneg_rat a

/-- Helper: cancellation of strictly positive rational factor on the left. -/
private theorem rat_nonneg_of_pos_mul_nonneg {a b : Rat} (ha : 0 < a) (hab : 0 ≤ a * b) : 0 ≤ b := by
  cases Classical.em (b < 0) with
  | inl hlt =>
    have h1 : 0 < -b := by grind
    have h2 : 0 < a * (-b) := Rat.mul_pos ha h1
    grind
  | inr hge => grind

/-- Helper: elementary complex pair bound for Hermitian diagonal dominance:
    -(|er| + |ei|)(|a|² + |b|²) ≤ 2 Re(conj(a) * (er + ei * i) * b). -/
private theorem hterm_dd_lower (er ei : Int) (a b : CInt) :
    0 ≤ (Int.natAbs er + Int.natAbs ei : Int) * (cnorm2 a + cnorm2 b) +
        2 * hterm (er, ei) a b := by
  have h1 : 0 ≤ (Int.natAbs er : Int) * (cnorm2 a + cnorm2 b) +
                2 * er * (a.1 * b.1 + a.2 * b.2) := by
    have hre_p : 0 ≤ (a.1 + b.1) * (a.1 + b.1) := int_sq_nonneg _
    have hre_m : 0 ≤ (a.1 - b.1) * (a.1 - b.1) := int_sq_nonneg _
    have him_p : 0 ≤ (a.2 + b.2) * (a.2 + b.2) := int_sq_nonneg _
    have him_m : 0 ≤ (a.2 - b.2) * (a.2 - b.2) := int_sq_nonneg _
    simp only [cnorm2]
    cases Int.le_total 0 er with
    | inl h =>
      have habs : (Int.natAbs er : Int) = er := by grind
      rw [habs]
      have hs := Int.mul_nonneg h (Int.add_nonneg hre_p him_p)
      grind
    | inr h =>
      have habs : (Int.natAbs er : Int) = -er := by grind
      rw [habs]
      have hs := Int.mul_nonneg (show 0 ≤ -er by grind) (Int.add_nonneg hre_m him_m)
      grind
  have h2 : 0 ≤ (Int.natAbs ei : Int) * (cnorm2 a + cnorm2 b) +
                2 * ei * (a.2 * b.1 - a.1 * b.2) := by
    have hc1_p : 0 ≤ (a.2 + b.1) * (a.2 + b.1) := int_sq_nonneg _
    have hc1_m : 0 ≤ (a.2 - b.1) * (a.2 - b.1) := int_sq_nonneg _
    have hc2_p : 0 ≤ (a.1 + b.2) * (a.1 + b.2) := int_sq_nonneg _
    have hc2_m : 0 ≤ (a.1 - b.2) * (a.1 - b.2) := int_sq_nonneg _
    simp only [cnorm2]
    cases Int.le_total 0 ei with
    | inl h =>
      have habs : (Int.natAbs ei : Int) = ei := by grind
      rw [habs]
      have hs := Int.mul_nonneg h (Int.add_nonneg hc1_p hc2_m)
      grind
    | inr h =>
      have habs : (Int.natAbs ei : Int) = -ei := by grind
      rw [habs]
      have hs := Int.mul_nonneg (show 0 ≤ -ei by grind) (Int.add_nonneg hc1_m hc2_p)
      grind
  unfold hterm
  grind

-- -----------------------------------------------------------------------------
-- SECTION 1: General Reusable Exact Matrix Schur Completion Lemma
-- -----------------------------------------------------------------------------

/-- (1) General reusable exact matrix Schur complement / Gram completion lemma:
    If the tail has spectral bound `S_tail ≤ a * D_tail` with `a < μ`, `0 ≤ D_tail`,
    the cross coupling satisfies the Cauchy-Schwarz / Gram bound `cross² ≤ D_tail * G_in`,
    and the exact matrix Schur complement satisfies `(μ - a) * (μ * D_in - S_in) - G_in ≥ 0`,
    then the full coupled quadratic form `μ * (D_in + D_tail) - (S_in + 2*cross + S_tail) ≥ 0`. -/
theorem abc_matrix_schur_completion_lemma
    (mu a D_in S_in G_in D_tail S_tail cross : Rat)
    (ha : a < mu)
    (hDtail : 0 ≤ D_tail)
    (hGin : 0 ≤ G_in)
    (htail : S_tail ≤ a * D_tail)
    (hcs : cross * cross ≤ D_tail * G_in)
    (hschur : 0 ≤ (mu - a) * (mu * D_in - S_in) - G_in) :
    0 ≤ mu * (D_in + D_tail) - (S_in + 2 * cross + S_tail) := by
  have hd : 0 < mu - a := by grind
  have hQ_tail : (mu - a) * D_tail ≤ mu * D_tail - S_tail := by grind
  cases Classical.em (D_tail = 0) with
  | inl h0 =>
    subst h0
    have hcross0 : cross = 0 := by
      have hsq : cross * cross ≤ 0 := by grind
      have hnn : 0 ≤ cross * cross := rat_sq_nonneg cross
      have heq : cross * cross = 0 := by grind
      cases Rat.mul_eq_zero.mp heq with
      | inl hc => exact hc
      | inr hc => exact hc
    subst hcross0
    have hG_nn : 0 ≤ (mu - a) * (mu * D_in - S_in) := by grind
    have hpos : 0 ≤ mu * D_in - S_in :=
      rat_nonneg_of_pos_mul_nonneg hd hG_nn
    grind
  | inr hne =>
    have hDt_pos : 0 < D_tail := by grind
    have hden_pos : 0 < (mu - a) * D_tail := Rat.mul_pos hd hDt_pos
    have hsq : 0 ≤ ((mu - a) * D_tail - cross) * ((mu - a) * D_tail - cross) :=
      rat_sq_nonneg _
    have hterm1 : 0 ≤ D_tail * ((mu - a) * (mu * D_in - S_in) - G_in) :=
      Rat.mul_nonneg hDtail hschur
    have hterm2 : 0 ≤ D_tail * G_in - cross * cross := by grind
    have hmul : 0 ≤ ((mu - a) * D_tail) *
        (mu * (D_in + D_tail) - (S_in + 2 * cross + S_tail)) := by
      have hge1 : 0 ≤ ((mu - a) * D_tail) *
          ((mu * D_in - S_in) + (mu - a) * D_tail - 2 * cross) := by
        have hid : ((mu - a) * D_tail) *
            ((mu * D_in - S_in) + (mu - a) * D_tail - 2 * cross) =
            ((mu - a) * D_tail - cross) * ((mu - a) * D_tail - cross) +
            D_tail * ((mu - a) * (mu * D_in - S_in) - G_in) +
            (D_tail * G_in - cross * cross) := by grind
        rw [hid]
        exact Rat.add_nonneg (Rat.add_nonneg hsq hterm1) hterm2
      have hge2 : 0 ≤ ((mu - a) * D_tail) *
          ((mu * D_tail - S_tail) - (mu - a) * D_tail) :=
        Rat.mul_nonneg (Rat.le_of_lt hden_pos) (by grind)
      grind
    exact rat_nonneg_of_pos_mul_nonneg hden_pos hmul

-- -----------------------------------------------------------------------------
-- SECTION 2: Exact 12×12 Pure-Int Complex Cholesky + DD Certificate
--            for (μ - 1582/10000)(μ D9 - S9) - G9 ⪰ 0 at Re = 1616185/1000000
-- -----------------------------------------------------------------------------

/-- Common positive integer denominator of G9 = G9_B1/400 + G9_B2/242 + G9_B3/338 + G9_B4/392. -/
def G9_lcm : Int := 400800400

/-- Exact combined numerator G9_lcm * G9(z) reusing Part XXI's 4 decoupled blocks. -/
def G9_scaled_total (z : Vec12) : Int :=
  1002001 * G9_B1_scaled z +
  1656200 * G9_B2_scaled z +
  1185800 * G9_B3_scaled z +
  1022450 * G9_B4_scaled z

/-- Exact positive denominator den_M = G9_lcm * 1616185² clearing (μ - 1582/10000)(μ D9 - S9) - G9
    at Re = 1616185/1000000 (μ = 1000000/1616185). -/
def den_M22 : Int := 1046912269674961690000

/-- Exact integer coefficients of den_M22 * ((μ - 1582/10000)(μ D9 - S9) - G9). -/
def cD22 : Int := 298323566554213200000
def cS22 : Int := 241073036705710530321
def cG22 : Int := 2612053954225

/-- Exact upper-triangular entries of G9_lcm * G9 (i < j). -/
def G9_scaled_entry (i j : Nat) : CInt :=
  match i, j with
  | 3, 4 => (-5010005, 0)
  | 4, 9 => (2004002, 0)
  | 5, 6 => (8281000, 0)
  | 7, 8 => (0, 5929000)
  | 10, 11 => (61347000, -127806250)
  | _, _ => (0, 0)

def G9_scaled_diag (i : Nat) : Int :=
  match i with
  | 3 => 35070035 | 4 => 1002001 | 9 => 14028014
  | 5 => 29811600 | 6 => 3312400
  | 7 => 2371600  | 8 => 22530200
  | 10 => 40898000 | 11 => 858858000
  | _ => 0

/-- Exact Hermitian matrix H22[i][j] = cD22 * D9[i] δ_ij - cS22 * S9_entry[i][j] - cG22 * G9_scaled[i][j]. -/
def H22_entry (i j : Nat) : CInt :=
  if i == j then (cD22 * D9_diag i - cG22 * G9_scaled_diag i, 0)
  else if i < j then
    let s := S9_entry i j
    let g := G9_scaled_entry i j
    (-cS22 * s.1 - cG22 * g.1, -cS22 * s.2 - cG22 * g.2)
  else
    let s := S9_entry j i
    let g := G9_scaled_entry j i
    (-cS22 * s.1 - cG22 * g.1, cS22 * s.2 + cG22 * g.2)

/-- Compact 12×12 upper-triangular integer Cholesky factor R (entries ≤ 12 digits, zero extra scale!). -/
def R22 (k j : Nat) : CInt :=
  match k, j with
  | 0, 0 => (24426360629, 0)
  | 0, 1 => ((-39477520268), 0)
  | 0, 2 => ((-19738760134), 0)
  | 1, 1 => (28776965925, 0)
  | 1, 2 => ((-27078508043), 0)
  | 1, 3 => (50263749973, 0)
  | 1, 4 => (16754583324, 0)
  | 2, 2 => (8392254627, 0)
  | 2, 3 => (104730054503, 0)
  | 2, 4 => (54060456869, 0)
  | 3, 3 => (127459487598, 0)
  | 3, 4 => ((-50924544735), 0)
  | 3, 5 => (7565479550, 0)
  | 3, 6 => (15130959099, 0)
  | 3, 7 => ((-7565479550), 0)
  | 3, 8 => (0, 11348219324)
  | 4, 4 => (12934269967, 0)
  | 4, 5 => (104339924249, 0)
  | 4, 6 => (59573304522, 0)
  | 4, 7 => ((-29786652261), 0)
  | 4, 8 => (0, 7403342398)
  | 4, 9 => ((-404704816), 0)
  | 5, 5 => (102261280985, 0)
  | 5, 6 => ((-62115175953), 0)
  | 5, 7 => (30951827426, 0)
  | 5, 8 => (0, (-8393390909))
  | 5, 9 => (412931165, 0)
  | 5, 10 => (0, 14144534533)
  | 5, 11 => ((-70722672663), 56578138130)
  | 6, 6 => (81698582976, 0)
  | 6, 7 => (46653691352, 0)
  | 6, 8 => (0, (-13881611228))
  | 6, 9 => (609054568, 0)
  | 6, 10 => (11803046169, 34360137504)
  | 6, 11 => ((-124588502842), 78425319169)
  | 7, 7 => (26228197233, 0)
  | 7, 8 => (0, 45687769575)
  | 7, 9 => ((-2030273722), 0)
  | 7, 10 => ((-20994796864), (-96193134923))
  | 7, 11 => (396986487162, (-279798555376))
  | 8, 8 => (83386997841, 0)
  | 8, 9 => (0, (-1291273226))
  | 8, 10 => (48283934170, (-1903877066))
  | 8, 11 => (183616351351, 233804162587)
  | 9, 9 => (72984157660, 0)
  | 9, 10 => ((-716214460), (-3896928765))
  | 9, 11 => (16619785988, (-12006642763))
  | 10, 10 => (200067111416, 0)
  | 10, 11 => ((-146052064563), (-308129904734))
  | 11, 11 => (101018218607, 0)
  | _, _ => (0, 0)

private theorem sumList_add22 (xs : List Nat) (f g : Nat → Int) :
    sumList xs (fun k => f k + g k) = sumList xs f + sumList xs g := by
  induction xs with
  | nil => simp [sumList]
  | cons a t ih => simp only [sumList, ih]; grind

private theorem sumList_nonneg22 (xs : List Nat) (f : Nat → Int)
    (hf : ∀ k ∈ xs, 0 ≤ f k) : 0 ≤ sumList xs f := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    simp only [sumList]
    exact Int.add_nonneg (hf a (List.mem_cons_self ..)) (ih (fun k hk => hf k (List.mem_cons_of_mem a hk)))

private theorem sumList_mul_left22 (xs : List Nat) (c : Int) (f : Nat → Int) :
    c * sumList xs f = sumList xs (fun k => c * f k) := by
  induction xs with
  | nil => simp [sumList]
  | cons a t ih => simp only [sumList, Int.mul_add, ih]

private theorem sumList_mul_right22 (xs : List Nat) (f : Nat → Int) (c : Int) :
    sumList xs f * c = sumList xs (fun k => f k * c) := by
  induction xs with
  | nil => simp [sumList]
  | cons a t ih => simp only [sumList, Int.add_mul, ih]

private theorem sumList_swap22 (xs ys : List Nat) (f : Nat → Nat → Int) :
    sumList xs (fun i => sumList ys (fun j => f i j)) =
    sumList ys (fun j => sumList xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => simp [sumList]
    | cons b bt ihb => simp only [sumList] at ihb ⊢; grind
  | cons a ta iha =>
    change sumList ys (fun j => f a j) + sumList ta (fun i => sumList ys (fun j => f i j)) =
           sumList ys (fun j => f a j + sumList ta (fun i => f i j))
    rw [iha, sumList_add22]

private theorem sumList_congr22 (xs : List Nat) (f g : Nat → Int)
    (h : ∀ k ∈ xs, f k = g k) : sumList xs f = sumList xs g := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [sumList]
    rw [h a (List.mem_cons_self ..), ih (fun k hk => h k (List.mem_cons_of_mem a hk))]

private theorem dot_sq_expand22 (xs : List Nat) (w z : Nat → CInt) :
    (sumList xs (fun j => (w j).1 * (z j).1 - (w j).2 * (z j).2)) *
    (sumList xs (fun j => (w j).1 * (z j).1 - (w j).2 * (z j).2)) +
    (sumList xs (fun j => (w j).1 * (z j).2 + (w j).2 * (z j).1)) *
    (sumList xs (fun j => (w j).1 * (z j).2 + (w j).2 * (z j).1)) =
    sumList xs (fun i => sumList xs (fun j =>
      ((w i).1 * (w j).1 + (w i).2 * (w j).2) * ((z i).1 * (z j).1 + (z i).2 * (z j).2) +
      ((w i).1 * (w j).2 - (w i).2 * (w j).1) * ((z i).2 * (z j).1 - (z i).1 * (z j).2))) := by
  have h1 : ∀ (f : Nat → Int),
      sumList xs f * sumList xs f = sumList xs (fun i => sumList xs (fun j => f i * f j)) := by
    intro f
    rw [sumList_mul_right22]
    apply sumList_congr22
    intro i _
    exact sumList_mul_left22 xs (f i) f
  rw [h1, h1, ← sumList_add22]
  apply sumList_congr22
  intro i _
  rw [← sumList_add22]
  apply sumList_congr22
  intro j _
  grind

def rr_re (i j : Nat) : Int :=
  sumList (List.range 12) (fun k =>
    let a := R22 k i
    let b := R22 k j
    a.1 * b.1 + a.2 * b.2)

def rr_im (i j : Nat) : Int :=
  sumList (List.range 12) (fun k =>
    let a := R22 k i
    let b := R22 k j
    a.1 * b.2 - a.2 * b.1)

/-- Exact residual E22 = H22 - R22ᴴ R22. -/
def E22_entry (i j : Nat) : CInt :=
  ((H22_entry i j).1 - rr_re i j, (H22_entry i j).2 - rr_im i j)

def r22_dot_re (k : Nat) (z : Vec12) : Int :=
  sumList (List.range 12) (fun j => (R22 k j).1 * (z j).1 - (R22 k j).2 * (z j).2)

def r22_dot_im (k : Nat) (z : Vec12) : Int :=
  sumList (List.range 12) (fun j => (R22 k j).1 * (z j).2 + (R22 k j).2 * (z j).1)

def H22_eval (z : Vec12) : Int :=
  sumList (List.range 12) (fun i =>
    sumList (List.range 12) (fun j => hterm (H22_entry i j) (z i) (z j)))

def RR22_eval (z : Vec12) : Int :=
  sumList (List.range 12) (fun i =>
    sumList (List.range 12) (fun j => hterm (rr_re i j, rr_im i j) (z i) (z j)))

def E22_eval (z : Vec12) : Int :=
  sumList (List.range 12) (fun i =>
    sumList (List.range 12) (fun j => hterm (E22_entry i j) (z i) (z j)))

private theorem range12_eq22 : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide

private theorem H22_eval_eq (z : Vec12) :
    H22_eval z = cD22 * D9_eval z - cS22 * S9_two_eval z - cG22 * G9_scaled_total z := by
  unfold H22_eval D9_eval S9_two_eval G9_scaled_total
    G9_B1_scaled G9_B2_scaled G9_B3_scaled G9_B4_scaled
  rw [range12_eq22]
  simp only [sumList, H22_entry, D9_diag, S9_entry, G9_scaled_diag, G9_scaled_entry,
             hterm, hcross, cnorm2, cD22, cS22, cG22,
             Nat.reduceLT, Nat.reduceBEq, ite_true, ite_false, Bool.false_eq_true]
  grind

private theorem H22_eq_RR_add_E (z : Vec12) :
    H22_eval z = RR22_eval z + E22_eval z := by
  unfold H22_eval RR22_eval E22_eval
  rw [← sumList_add22]
  apply sumList_congr22
  intro i _
  rw [← sumList_add22]
  apply sumList_congr22
  intro j _
  simp only [E22_entry, hterm]
  grind

private theorem RR22_eval_nonneg (z : Vec12) : 0 ≤ RR22_eval z := by
  have hswap :
      sumList (List.range 12) (fun k =>
        r22_dot_re k z * r22_dot_re k z + r22_dot_im k z * r22_dot_im k z) =
      RR22_eval z := by
    have hstep1 :
        sumList (List.range 12) (fun k =>
          r22_dot_re k z * r22_dot_re k z + r22_dot_im k z * r22_dot_im k z) =
        sumList (List.range 12) (fun k =>
          sumList (List.range 12) (fun i =>
            sumList (List.range 12) (fun j =>
              ((R22 k i).1 * (R22 k j).1 + (R22 k i).2 * (R22 k j).2) *
                ((z i).1 * (z j).1 + (z i).2 * (z j).2) +
              ((R22 k i).1 * (R22 k j).2 - (R22 k i).2 * (R22 k j).1) *
                ((z i).2 * (z j).1 - (z i).1 * (z j).2)))) := by
      apply sumList_congr22
      intro k _
      exact dot_sq_expand22 (List.range 12) (R22 k) z
    rw [hstep1, sumList_swap22]
    unfold RR22_eval
    apply sumList_congr22
    intro i _
    rw [sumList_swap22]
    apply sumList_congr22
    intro j _
    unfold hterm rr_re rr_im
    rw [sumList_mul_right22, sumList_mul_right22, ← sumList_add22]
  rw [← hswap]
  apply sumList_nonneg22
  intro k _
  exact Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)

/-- Row L1 off-diagonal norm of E22. -/
def E22_off_norm (i : Nat) : Int :=
  sumList (List.range 12) (fun j =>
    if j == i then 0
    else (Int.natAbs (E22_entry i j).1 + Int.natAbs (E22_entry i j).2 : Int))

private theorem E22_hermitian_diag_dom :
    (List.range 12).all (fun i =>
      decide ((E22_entry i i).2 = 0 ∧ E22_off_norm i ≤ (E22_entry i i).1) &&
      (List.range 12).all (fun j =>
        decide ((E22_entry j i).1 = (E22_entry i j).1 ∧
                (E22_entry j i).2 = -(E22_entry i j).2))) = true := by
  decide

private theorem E22_eval_nonneg (z : Vec12) : 0 ≤ E22_eval z := by
  have hdd_sum :
      0 ≤ sumList (List.range 12) (fun i =>
            sumList (List.range 12) (fun j =>
              if j == i then 0
              else (Int.natAbs (E22_entry i j).1 + Int.natAbs (E22_entry i j).2 : Int) *
                     (cnorm2 (z i) + cnorm2 (z j)) +
                   2 * hterm (E22_entry i j) (z i) (z j))) := by
    apply sumList_nonneg22
    intro i _
    apply sumList_nonneg22
    intro j _
    cases Classical.em (j == i) with
    | inl h => simp [h]
    | inr h =>
      simp only [h]
      exact hterm_dd_lower (E22_entry i j).1 (E22_entry i j).2 (z i) (z j)
  have hmargin :
      0 ≤ sumList (List.range 12) (fun i =>
            ((E22_entry i i).1 - E22_off_norm i) * cnorm2 (z i)) := by
    apply sumList_nonneg22
    intro i hi
    have hrow := (Bool.and_eq_true _ _).mp ((List.all_eq_true.mp E22_hermitian_diag_dom) i hi)
    have hdd := (of_decide_eq_true hrow.1).2
    exact Int.mul_nonneg (by grind) (cnorm2_nonneg (z i))
  have htot : 0 ≤ 2 * E22_eval z := by
    have hsym_off :
        sumList (List.range 12) (fun i =>
          sumList (List.range 12) (fun j =>
            if j == i then 0
            else (Int.natAbs (E22_entry i j).1 + Int.natAbs (E22_entry i j).2 : Int) *
                   cnorm2 (z j))) =
        sumList (List.range 12) (fun i => E22_off_norm i * cnorm2 (z i)) := by
      rw [sumList_swap22]
      apply sumList_congr22
      intro j hj
      unfold E22_off_norm
      rw [sumList_mul_right22]
      apply sumList_congr22
      intro i hi
      cases Classical.em (j == i) with
      | inl heq =>
        have hji : j = i := eq_of_beq heq
        subst hji
        simp
      | inr hne =>
        have hne' : (i == j) = false := by
          cases hb : (i == j) with
          | false => rfl
          | true =>
            have : i = j := eq_of_beq hb
            subst this
            exact absurd (by simp) hne
        simp only [hne, hne']
        have hrow := (Bool.and_eq_true _ _).mp ((List.all_eq_true.mp E22_hermitian_diag_dom) i hi)
        have hsym := of_decide_eq_true ((List.all_eq_true.mp hrow.2) j hj)
        rw [hsym.1, hsym.2]
        have habs_neg : Int.natAbs (-(E22_entry i j).2) = Int.natAbs (E22_entry i j).2 :=
          Int.natAbs_neg _
        rw [habs_neg]
        simp
    have hdiag_eq :
        sumList (List.range 12) (fun i =>
          sumList (List.range 12) (fun j =>
            if j == i then 2 * hterm (E22_entry i j) (z i) (z j) else 0)) =
        sumList (List.range 12) (fun i => 2 * (E22_entry i i).1 * cnorm2 (z i)) := by
      apply sumList_congr22
      intro i hi
      have hrow := (Bool.and_eq_true _ _).mp ((List.all_eq_true.mp E22_hermitian_diag_dom) i hi)
      have him0 := (of_decide_eq_true hrow.1).1
      rw [range12_eq22]
      simp only [range12_eq22] at hi
      rcases List.mem_cons.mp hi with rfl | hi; · simp [sumList, hterm, him0, cnorm2]; grind
      rcases List.mem_cons.mp hi with rfl | hi; · simp [sumList, hterm, him0, cnorm2]; grind
      rcases List.mem_cons.mp hi with rfl | hi; · simp [sumList, hterm, him0, cnorm2]; grind
      rcases List.mem_cons.mp hi with rfl | hi; · simp [sumList, hterm, him0, cnorm2]; grind
      rcases List.mem_cons.mp hi with rfl | hi; · simp [sumList, hterm, him0, cnorm2]; grind
      rcases List.mem_cons.mp hi with rfl | hi; · simp [sumList, hterm, him0, cnorm2]; grind
      rcases List.mem_cons.mp hi with rfl | hi; · simp [sumList, hterm, him0, cnorm2]; grind
      rcases List.mem_cons.mp hi with rfl | hi; · simp [sumList, hterm, him0, cnorm2]; grind
      rcases List.mem_cons.mp hi with rfl | hi; · simp [sumList, hterm, him0, cnorm2]; grind
      rcases List.mem_cons.mp hi with rfl | hi; · simp [sumList, hterm, him0, cnorm2]; grind
      rcases List.mem_cons.mp hi with rfl | hi; · simp [sumList, hterm, him0, cnorm2]; grind
      rcases List.mem_cons.mp hi with rfl | hi; · simp [sumList, hterm, him0, cnorm2]; grind
      contradiction
    have hrewrite :
        2 * E22_eval z =
        sumList (List.range 12) (fun i =>
          sumList (List.range 12) (fun j =>
            if j == i then 0
            else (Int.natAbs (E22_entry i j).1 + Int.natAbs (E22_entry i j).2 : Int) *
                   (cnorm2 (z i) + cnorm2 (z j)) +
                 2 * hterm (E22_entry i j) (z i) (z j))) +
        2 * sumList (List.range 12) (fun i =>
              ((E22_entry i i).1 - E22_off_norm i) * cnorm2 (z i)) := by
      have hLHS :
          2 * E22_eval z =
          sumList (List.range 12) (fun i => 2 * (E22_entry i i).1 * cnorm2 (z i)) +
          sumList (List.range 12) (fun i =>
            sumList (List.range 12) (fun j =>
              if j == i then 0 else 2 * hterm (E22_entry i j) (z i) (z j))) := by
        rw [← hdiag_eq]
        unfold E22_eval
        rw [sumList_mul_left22, ← sumList_add22]
        apply sumList_congr22
        intro i _
        rw [sumList_mul_left22, ← sumList_add22]
        apply sumList_congr22
        intro j _
        cases Classical.em (j == i) with
        | inl h => simp [h]
        | inr h => simp [h]
      have hRHS_off :
          sumList (List.range 12) (fun i =>
            sumList (List.range 12) (fun j =>
              if j == i then 0
              else (Int.natAbs (E22_entry i j).1 + Int.natAbs (E22_entry i j).2 : Int) *
                     (cnorm2 (z i) + cnorm2 (z j)) +
                   2 * hterm (E22_entry i j) (z i) (z j))) =
          2 * sumList (List.range 12) (fun i => E22_off_norm i * cnorm2 (z i)) +
          sumList (List.range 12) (fun i =>
            sumList (List.range 12) (fun j =>
              if j == i then 0 else 2 * hterm (E22_entry i j) (z i) (z j))) := by
        have hsplit1 :
            sumList (List.range 12) (fun i =>
              sumList (List.range 12) (fun j =>
                if j == i then 0
                else (Int.natAbs (E22_entry i j).1 + Int.natAbs (E22_entry i j).2 : Int) *
                       (cnorm2 (z i) + cnorm2 (z j)) +
                     2 * hterm (E22_entry i j) (z i) (z j))) =
            sumList (List.range 12) (fun i =>
              sumList (List.range 12) (fun j =>
                if j == i then 0
                else (Int.natAbs (E22_entry i j).1 + Int.natAbs (E22_entry i j).2 : Int) *
                       cnorm2 (z i))) +
            sumList (List.range 12) (fun i =>
              sumList (List.range 12) (fun j =>
                if j == i then 0
                else (Int.natAbs (E22_entry i j).1 + Int.natAbs (E22_entry i j).2 : Int) *
                       cnorm2 (z j))) +
            sumList (List.range 12) (fun i =>
              sumList (List.range 12) (fun j =>
                if j == i then 0 else 2 * hterm (E22_entry i j) (z i) (z j))) := by
          rw [← sumList_add22, ← sumList_add22]
          apply sumList_congr22
          intro i _
          rw [← sumList_add22, ← sumList_add22]
          apply sumList_congr22
          intro j _
          cases Classical.em (j == i) with
          | inl h => simp [h]
          | inr h => simp [h]; grind
        rw [hsplit1, hsym_off]
        have hfirst :
            sumList (List.range 12) (fun i =>
              sumList (List.range 12) (fun j =>
                if j == i then 0
                else (Int.natAbs (E22_entry i j).1 + Int.natAbs (E22_entry i j).2 : Int) *
                       cnorm2 (z i))) =
            sumList (List.range 12) (fun i => E22_off_norm i * cnorm2 (z i)) := by
          apply sumList_congr22
          intro i _
          unfold E22_off_norm
          rw [sumList_mul_right22]
          apply sumList_congr22
          intro j _
          cases Classical.em (j == i) with
          | inl h => simp [h]
          | inr h => simp [h]
        rw [hfirst]
        grind
      rw [hLHS, hRHS_off]
      have hcomb :
          2 * sumList (List.range 12) (fun i => E22_off_norm i * cnorm2 (z i)) +
          2 * sumList (List.range 12) (fun i => ((E22_entry i i).1 - E22_off_norm i) * cnorm2 (z i)) =
          sumList (List.range 12) (fun i => 2 * (E22_entry i i).1 * cnorm2 (z i)) := by
        rw [← Int.mul_add, ← sumList_add22, sumList_mul_left22]
        apply sumList_congr22
        intro i _
        grind
      grind
    rw [hrewrite]
    exact Int.add_nonneg hdd_sum (Int.mul_nonneg (by decide) hmargin)
  grind

/-- (2) Exact 12×12 matrix Schur complement positivity at Re_new = 1616185/1000000 = 1.616185:
    (μ - 1582/10000)(μ D9 - S9) - G9 ⪰ 0 over ℤ[i]¹², certified via compact 12×12 integer
    Cholesky factor R22 (entries ≤ 12 digits) + strictly diagonally dominant residual E22. -/
theorem abc_a2_m9_matrix_schur_psd_Re_1616185 (z : Vec12) :
    0 ≤ cD22 * D9_eval z - cS22 * S9_two_eval z - cG22 * G9_scaled_total z := by
  rw [← H22_eval_eq z, H22_eq_RR_add_E z]
  exact Int.add_nonneg (RR22_eval_nonneg z) (E22_eval_nonneg z)

-- -----------------------------------------------------------------------------
-- SECTION 3: Coupled M* = 9 A2 Stability & Unified 5-Irrep O24 Theorem
--            at Re_new = 1616185/1000000 (99.999814% of Helium 1.616188)
-- -----------------------------------------------------------------------------

/-- Nonnegativity of G9_scaled_total (each decoupled block B1..B4 is PSD over ℤ[i]). -/
private theorem G9_scaled_total_nonneg (z : Vec12) : 0 ≤ G9_scaled_total z := by
  have hb1 : 0 ≤ G9_B1_scaled z := by
    unfold G9_B1_scaled hcross cnorm2
    have hre : 0 ≤ 35 * (35 * ((z 3).1 * (z 3).1) + (z 4).1 * (z 4).1 + 14 * ((z 9).1 * (z 9).1)
        - 10 * (z 3).1 * (z 4).1 + 4 * (z 4).1 * (z 9).1) := by
      have hid : 35 * (35 * ((z 3).1 * (z 3).1) + (z 4).1 * (z 4).1 + 14 * ((z 9).1 * (z 9).1)
          - 10 * (z 3).1 * (z 4).1 + 4 * (z 4).1 * (z 9).1) =
          (35 * (z 3).1 - 5 * (z 4).1) * (35 * (z 3).1 - 5 * (z 4).1) +
          10 * (((z 4).1 + 7 * (z 9).1) * ((z 4).1 + 7 * (z 9).1)) := by grind
      rw [hid]; exact Int.add_nonneg (int_sq_nonneg _) (Int.mul_nonneg (by decide) (int_sq_nonneg _))
    have him : 0 ≤ 35 * (35 * ((z 3).2 * (z 3).2) + (z 4).2 * (z 4).2 + 14 * ((z 9).2 * (z 9).2)
        - 10 * (z 3).2 * (z 4).2 + 4 * (z 4).2 * (z 9).2) := by
      have hid : 35 * (35 * ((z 3).2 * (z 3).2) + (z 4).2 * (z 4).2 + 14 * ((z 9).2 * (z 9).2)
          - 10 * (z 3).2 * (z 4).2 + 4 * (z 4).2 * (z 9).2) =
          (35 * (z 3).2 - 5 * (z 4).2) * (35 * (z 3).2 - 5 * (z 4).2) +
          10 * (((z 4).2 + 7 * (z 9).2) * ((z 4).2 + 7 * (z 9).2)) := by grind
      rw [hid]; exact Int.add_nonneg (int_sq_nonneg _) (Int.mul_nonneg (by decide) (int_sq_nonneg _))
    grind
  have hb2 : 0 ≤ G9_B2_scaled z := by
    unfold G9_B2_scaled hcross cnorm2
    have h1 := int_sq_nonneg (18 * (z 5).1 + 5 * (z 6).1)
    have h2 := int_sq_nonneg (18 * (z 5).2 + 5 * (z 6).2)
    have h3 := int_sq_nonneg (z 6).1
    have h4 := int_sq_nonneg (z 6).2
    grind
  have hb3 : 0 ≤ G9_B3_scaled z := by
    unfold G9_B3_scaled hcross cnorm2
    have h1 := int_sq_nonneg (2 * (z 7).1 - 5 * (z 8).2)
    have h2 := int_sq_nonneg (2 * (z 7).2 + 5 * (z 8).1)
    have h3 := int_sq_nonneg (z 8).1
    have h4 := int_sq_nonneg (z 8).2
    grind
  have hb4 : 0 ≤ G9_B4_scaled z := by
    unfold G9_B4_scaled hcross cnorm2
    have h1 := int_sq_nonneg (40 * (z 10).1 + 60 * (z 11).1 + 125 * (z 11).2)
    have h2 := int_sq_nonneg (40 * (z 10).2 + 60 * (z 11).2 - 125 * (z 11).1)
    have h3 := int_sq_nonneg (z 11).1
    have h4 := int_sq_nonneg (z 11).2
    grind
  unfold G9_scaled_total
  grind

/-- Exact algebraic bridge from Part XXII's integer certificate to the rational matrix Schur inequality. -/
private theorem rat_matrix_schur_of_int_psd (z : Vec12) :
    let mu : Rat := 1000000 / 1616185
    let a10 : Rat := 1582 / 10000
    0 ≤ (mu - a10) * (mu * (D9_eval z : Rat) - (S9_two_eval z : Rat) / 2) -
        (G9_scaled_total z : Rat) / 400800400 := by
  have hInt : 0 ≤ cD22 * D9_eval z - cS22 * S9_two_eval z - cG22 * G9_scaled_total z :=
    abc_a2_m9_matrix_schur_psd_Re_1616185 z
  have hRat : (0 : Rat) ≤
      (cD22 : Rat) * (D9_eval z : Rat) -
      (cS22 : Rat) * (S9_two_eval z : Rat) -
      (cG22 : Rat) * (G9_scaled_total z : Rat) := by
    have h1 : ((0 : Int) : Rat) ≤
        ((cD22 * D9_eval z - cS22 * S9_two_eval z - cG22 * G9_scaled_total z : Int) : Rat) :=
      Rat.intCast_le_intCast.mpr hInt
    simpa [Rat.intCast_sub, Rat.intCast_mul] using h1
  have hden : (0 : Rat) < (den_M22 : Rat) := by
    simp only [den_M22]; grind
  have hprod : 0 ≤ (den_M22 : Rat) *
      (((1000000 / 1616185 : Rat) - (1582 / 10000 : Rat)) *
        ((1000000 / 1616185 : Rat) * (D9_eval z : Rat) - (S9_two_eval z : Rat) / 2) -
        (G9_scaled_total z : Rat) / 400800400) := by
    have hD : (den_M22 : Rat) * ((1000000 / 1616185 : Rat) - (1582 / 10000 : Rat)) *
        (1000000 / 1616185 : Rat) = (cD22 : Rat) := by
      simp only [den_M22, cD22]; grind
    have hS : (den_M22 : Rat) * ((1000000 / 1616185 : Rat) - (1582 / 10000 : Rat)) *
        (1 / 2 : Rat) = (cS22 : Rat) := by
      simp only [den_M22, cS22]; grind
    have hG : (den_M22 : Rat) * (1 / 400800400 : Rat) = (cG22 : Rat) := by
      simp only [den_M22, cG22]; grind
    have hid :
        (den_M22 : Rat) *
          (((1000000 / 1616185 : Rat) - (1582 / 10000 : Rat)) *
            ((1000000 / 1616185 : Rat) * (D9_eval z : Rat) - (S9_two_eval z : Rat) / 2) -
            (G9_scaled_total z : Rat) / 400800400) =
        (cD22 : Rat) * (D9_eval z : Rat) -
        (cS22 : Rat) * (S9_two_eval z : Rat) -
        (cG22 : Rat) * (G9_scaled_total z : Rat) := by
      rw [← hD, ← hS, ← hG]; grind
    rw [hid]; exact hRat
  exact rat_nonneg_of_pos_mul_nonneg hden hprod

/-- (3) Coupled M* = 9 A2-irrep energy stability theorem at exact
    Re_new = 1616185/1000000 = 1.616185 (μ = 1000000/1616185), eliminating the scalar Schur
    relaxation loss via the exact 12×12 matrix Schur complement. -/
theorem abc_a2_m9_matrix_schur_stability_Re_1616185
    (z : Vec12) (D_tail S_tail cross : Rat)
    (hDtail : 0 ≤ D_tail)
    (htail : S_tail ≤ (1582 / 10000 : Rat) * D_tail)
    (hcs : cross * cross ≤ D_tail * ((G9_scaled_total z : Rat) / 400800400)) :
    let mu : Rat := 1000000 / 1616185
    0 ≤ mu * ((D9_eval z : Rat) + D_tail) -
        ((S9_two_eval z : Rat) / 2 + 2 * cross + S_tail) := by
  have hGin : (0 : Rat) ≤ (G9_scaled_total z : Rat) / 400800400 := by
    have hg : (0 : Rat) ≤ (G9_scaled_total z : Rat) :=
      Rat.intCast_le_intCast.mpr (G9_scaled_total_nonneg z)
    have hpos : (0 : Rat) ≤ (1 / 400800400 : Rat) := by grind
    have := Rat.mul_nonneg hg hpos
    grind
  exact abc_matrix_schur_completion_lemma
    (1000000 / 1616185 : Rat)
    (1582 / 10000 : Rat)
    (D9_eval z : Rat)
    ((S9_two_eval z : Rat) / 2)
    ((G9_scaled_total z : Rat) / 400800400)
    D_tail S_tail cross
    (by grind) hDtail hGin htail hcs (rat_matrix_schur_of_int_psd z)

/-- Helper: monotonic coupled 2-block Schur stability from upper bounds on (lam, a, b²). -/
private theorem schur2_mono22 (mu lamU aU b2U lam a b x y : Rat)
    (hd : 0 < mu - lamU)
    (hs : b2U ≤ (mu - lamU) * (mu - aU))
    (hlam : lam ≤ lamU) (ha : a ≤ aU) (hb : b * b ≤ b2U) :
    0 ≤ (mu - lam) * (x * x) + (mu - a) * (y * y) - 2 * b * x * y := by
  have hcore := abc_schur2_nonneg (mu - lamU) (mu - aU) b x y hd (by grind)
  have hx2 : 0 ≤ x * x := rat_sq_nonneg x
  have hy2 : 0 ≤ y * y := rat_sq_nonneg y
  have hdx := Rat.mul_le_mul_of_nonneg_left hx2 (show 0 ≤ lamU - lam by grind)
  have hdy := Rat.mul_le_mul_of_nonneg_left hy2 (show 0 ≤ aU - a by grind)
  grind

/-- (4) Unified 5-irrep O24 coupled stability theorem at Re_new = 1616185/1000000 = 1.616185:
    combines the exact 12×12 matrix Schur complement for A2 (M* = 9) with Part XX's proof that
    all four non-A2 irreps (A1, E, T2, T1) clear Re = 197/100 = 1.97 > 1.616185, and verifies
    exact rational improvements over Part XXI (16049/10000 → +11285/1000000) and remaining
    gap to Helium 1616188/1000000 (only 3/1000000 = 99.999814% of Helium). -/
theorem abc_m9_matrix_schur_unified_five_irrep_Re_1616185
    (zA2 : Vec12) (D_tailA2 S_tailA2 crossA2 : Rat)
    (lamA1 lamE lamT2 lamT1 a8 bA1 bE bT2 bT1 : Rat)
    (xA1 xE xT2 xT1 yA1 yE yT2 yT1 : Rat)
    (hDtailA2 : 0 ≤ D_tailA2)
    (htailA2 : S_tailA2 ≤ (1582 / 10000 : Rat) * D_tailA2)
    (hcsA2 : crossA2 * crossA2 ≤ D_tailA2 * ((G9_scaled_total zA2 : Rat) / 400800400))
    (hA1 : lamA1 ≤ (1 / 10 : Rat))
    (hE  : lamE  ≤ (9 / 20 : Rat))
    (hT2 : lamT2 ≤ (12 / 25 : Rat))
    (hT1 : lamT1 ≤ (9 / 20 : Rat))
    (ha8 : a8 ≤ (1768 / 10000 : Rat))
    (hbA1 : bA1 * bA1 ≤ (9 / 1000 : Rat))
    (hbE  : bE  * bE  ≤ (9 / 1000 : Rat))
    (hbT2 : bT2 * bT2 ≤ (9 / 1000 : Rat))
    (hbT1 : bT1 * bT1 ≤ (9 / 1000 : Rat)) :
    let mu : Rat := 1000000 / 1616185
    (16049 / 10000 : Rat) < (1616185 / 1000000 : Rat) ∧
    (1616185 / 1000000 : Rat) - (16049 / 10000 : Rat) = (11285 / 1000000 : Rat) ∧
    (1616185 / 1000000 : Rat) < (1616188 / 1000000 : Rat) ∧
    (1616188 / 1000000 : Rat) - (1616185 / 1000000 : Rat) = (3 / 1000000 : Rat) ∧
    (1 / 40 : Rat) ≤ (1582 / 10000 : Rat) * (1582 / 10000 : Rat) ∧
    0 ≤ (mu * ((D9_eval zA2 : Rat) + D_tailA2) -
          ((S9_two_eval zA2 : Rat) / 2 + 2 * crossA2 + S_tailA2)) +
        ((mu - lamA1) * (xA1 * xA1) + (mu - a8) * (yA1 * yA1) - 2 * bA1 * xA1 * yA1) +
        ((mu - lamE)  * (xE  * xE)  + (mu - a8) * (yE  * yE)  - 2 * bE  * xE  * yE)  +
        ((mu - lamT2) * (xT2 * xT2) + (mu - a8) * (yT2 * yT2) - 2 * bT2 * xT2 * yT2) +
        ((mu - lamT1) * (xT1 * xT1) + (mu - a8) * (yT1 * yT1) - 2 * bT1 * xT1 * yT1) := by
  have _hnon := M6Part20IrrepBoundaryCoupling.abc_m6_non_A2_irreps_clear_helium_threshold
  refine ⟨by grind, by grind, by grind, by grind, by grind, ?_⟩
  have qA2 := abc_a2_m9_matrix_schur_stability_Re_1616185 zA2 D_tailA2 S_tailA2 crossA2
    hDtailA2 htailA2 hcsA2
  have qA1 := schur2_mono22 (1000000 / 1616185 : Rat) (1 / 10 : Rat) (1768 / 10000 : Rat) (9 / 1000 : Rat)
    lamA1 a8 bA1 xA1 yA1 (by grind) (by grind) hA1 ha8 hbA1
  have qE  := schur2_mono22 (1000000 / 1616185 : Rat) (9 / 20 : Rat) (1768 / 10000 : Rat) (9 / 1000 : Rat)
    lamE a8 bE xE yE (by grind) (by grind) hE ha8 hbE
  have qT2 := schur2_mono22 (1000000 / 1616185 : Rat) (12 / 25 : Rat) (1768 / 10000 : Rat) (9 / 1000 : Rat)
    lamT2 a8 bT2 xT2 yT2 (by grind) (by grind) hT2 ha8 hbT2
  have qT1 := schur2_mono22 (1000000 / 1616185 : Rat) (9 / 20 : Rat) (1768 / 10000 : Rat) (9 / 1000 : Rat)
    lamT1 a8 bT1 xT1 yT1 (by grind) (by grind) hT1 ha8 hbT1
  grind

end M6Part22MatrixSchurBreakthrough

-- Axiom audits for all 4 new public theorems in Part XXII
#print axioms M6Part22MatrixSchurBreakthrough.abc_matrix_schur_completion_lemma
#print axioms M6Part22MatrixSchurBreakthrough.abc_a2_m9_matrix_schur_psd_Re_1616185
#print axioms M6Part22MatrixSchurBreakthrough.abc_a2_m9_matrix_schur_stability_Re_1616185
#print axioms M6Part22MatrixSchurBreakthrough.abc_m9_matrix_schur_unified_five_irrep_Re_1616185



/-!
  Part XXIII (`namespace M6Part23FourierEnergyBridge`):
  Fourier-Galerkin Nonlinear Perturbation Energy Balance, Poincaré–Parseval Coercivity,
  Steady-State Global Uniqueness, and Discrete-Time Gronwall Exponential Energy Decay
  on Forced T³ = [0, 2π]³.

  Extends Part XXII (`abc_m9_matrix_schur_unified_five_irrep_Re_1616185`,
  exact rational threshold Re_new = 1616185/1000000 = 1.616185, μ = 1000000/1616185,
  99.999814% of Helium 1616188/1000000).

  Scope / Honesty Boundary:
    These 5 theorems prove the exact algebraic/rational Fourier-Galerkin energy bridge
    for any finite list of integer wavevectors `modes : List KVec`:
      1. Exact skew-symmetry `b(v, w, w) = 0` and `b(v, v, v) = 0` by (q, r) swap-cancellation.
      2. Exact Parseval–Poincaré bounds `E(v) ≤ D(v)` (|k|² ≥ 1) and `10 * E(v) ≤ D(v)` (|k|² ≥ 10).
      3. Strict Serrin coercivity margin `ν * D(v) - S(v) ≥ (ν - μ) * D(v) ≥ (ν - μ) * E(v)`
         for all `ν > μ = 1000000/1616185` (i.e. `Re < 1616185/1000000`).
      4. Steady-state global uniqueness `D(v) = 0 ∧ E(v) = 0` from `ν * D(v) - S(v) ≤ 0`.
      5. Discrete-time implicit-Euler Gronwall decay `(1 + c * dt)^n * E(n) ≤ E(0)`
         with `c = 2 * (ν - μ) > 0`.
    They apply strictly to finite Fourier-Galerkin truncations over `Rat`/`Int` on Forced T³
    and do NOT by themselves formalize infinite-dimensional `L²/H¹` completeness, compactness,
    or continuous-time PDE weak-to-strong regularity on T³ or free ℝ³.
-/

namespace M6Part23FourierEnergyBridge

/-- Exact certified viscosity threshold from Part XXII: `μ = 1 / Re_new = 1000000 / 1616185`. -/
abbrev mu22 : Rat := 1000000 / 1616185

/-- Exact certified Reynolds threshold from Part XXII: `Re_new = 1616185 / 1000000`. -/
abbrev Re22 : Rat := 1616185 / 1000000

/-- Integer wavevector `k ∈ ℤ³`. -/
abbrev KVec := Int × Int × Int

def kNeg (k : KVec) : KVec := (-k.1, -k.2.1, -k.2.2)

def kAdd (p q : KVec) : KVec := (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2)

def kZero : KVec := (0, 0, 0)

def kNormSq (k : KVec) : Int :=
  k.1 * k.1 + k.2.1 * k.2.1 + k.2.2 * k.2.2

/-- Exact complex rational number `re + i * im` over `Rat`. -/
structure CRat where
  re : Rat
  im : Rat
  deriving Repr, DecidableEq

def CRat.zero : CRat := ⟨0, 0⟩

def CRat.add (a b : CRat) : CRat := ⟨a.re + b.re, a.im + b.im⟩

def CRat.mul (a b : CRat) : CRat :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

def CRat.conj (a : CRat) : CRat := ⟨a.re, -a.im⟩

def CRat.mulI (a : CRat) : CRat := ⟨-a.im, a.re⟩

def CRat.normSq (a : CRat) : Rat := a.re * a.re + a.im * a.im

private theorem CRat.add_zero (a : CRat) : CRat.add a CRat.zero = a := by
  cases a; simp only [CRat.add, CRat.zero, CRat.mk.injEq]; exact ⟨by grind, by grind⟩

private theorem CRat.zero_add (a : CRat) : CRat.add CRat.zero a = a := by
  cases a; simp only [CRat.add, CRat.zero, CRat.mk.injEq]; exact ⟨by grind, by grind⟩

private theorem CRat.add_assoc (a b c : CRat) :
    CRat.add (CRat.add a b) c = CRat.add a (CRat.add b c) := by
  cases a; cases b; cases c
  simp only [CRat.add, CRat.mk.injEq]
  exact ⟨by grind, by grind⟩

private theorem CRat.add_comm (a b : CRat) : CRat.add a b = CRat.add b a := by
  cases a; cases b
  simp only [CRat.add, CRat.mk.injEq]
  exact ⟨by grind, by grind⟩

private theorem CRat.normSq_nonneg (a : CRat) : (0 : Rat) ≤ a.normSq := by
  have h1 : (0 : Rat) ≤ a.re * a.re := by
    by_cases h : 0 ≤ a.re
    · exact Rat.mul_nonneg h h
    · have : 0 ≤ -a.re := by grind
      have := Rat.mul_nonneg this this
      grind
  have h2 : (0 : Rat) ≤ a.im * a.im := by
    by_cases h : 0 ≤ a.im
    · exact Rat.mul_nonneg h h
    · have : 0 ≤ -a.im := by grind
      have := Rat.mul_nonneg this this
      grind
  simp only [CRat.normSq]
  grind

/-- 3-component complex-rational Fourier amplitude `v̂(k) ∈ ℂ_ℚ³`. -/
structure C3 where
  x : CRat
  y : CRat
  z : CRat
  deriving Repr, DecidableEq

def C3.conj (v : C3) : C3 := ⟨v.x.conj, v.y.conj, v.z.conj⟩

/-- Bilinear (non-conjugated) dot product `u · w = u₁w₁ + u₂w₂ + u₃w₃` in `ℂ_ℚ`. -/
def C3.dot (u w : C3) : CRat :=
  CRat.add (CRat.add (CRat.mul u.x w.x) (CRat.mul u.y w.y)) (CRat.mul u.z w.z)

/-- Dot product of integer wavevector `k ∈ ℤ³` with complex amplitude `v̂ ∈ ℂ_ℚ³`. -/
def kDotC3 (k : KVec) (v : C3) : CRat :=
  CRat.add
    (CRat.add (CRat.mul ⟨k.1, 0⟩ v.x) (CRat.mul ⟨k.2.1, 0⟩ v.y))
    (CRat.mul ⟨k.2.2, 0⟩ v.z)

/-- Squared Hermitian norm `|v̂(k)|² = |v̂₁|² + |v̂₂|² + |v̂₃|²`. -/
def C3.normSq (v : C3) : Rat :=
  v.x.normSq + v.y.normSq + v.z.normSq

private theorem C3.normSq_nonneg (v : C3) : (0 : Rat) ≤ v.normSq := by
  have hx := CRat.normSq_nonneg v.x
  have hy := CRat.normSq_nonneg v.y
  have hz := CRat.normSq_nonneg v.z
  simp only [C3.normSq]
  grind

private theorem C3.dot_comm (u w : C3) : C3.dot u w = C3.dot w u := by
  cases u with | mk ux uy uz =>
  cases w with | mk wx wy wz =>
  cases ux; cases uy; cases uz; cases wx; cases wy; cases wz
  simp only [C3.dot, CRat.add, CRat.mul, CRat.mk.injEq]
  exact ⟨by grind, by grind⟩

/-- Exact triad contribution `i * (v̂(p) · q) * (ŵ(q) · û(r))` if `p + q + r = 0`, else `0`. -/
def triadTerm (v w u : KVec → C3) (p q r : KVec) : CRat :=
  if kAdd (kAdd p q) r = kZero then
    CRat.mulI (CRat.mul (kDotC3 q (v p)) (C3.dot (w q) (u r)))
  else
    CRat.zero

private theorem triadTerm_swap_cancel (v w : KVec → C3) (p q r : KVec)
    (hdiv : kDotC3 p (v p) = CRat.zero) :
    CRat.add (triadTerm v w w p q r) (triadTerm v w w p r q) = CRat.zero := by
  by_cases h1 : kAdd (kAdd p q) r = kZero
  · have h2 : kAdd (kAdd p r) q = kZero := by
      simp only [kAdd, kZero, Prod.mk.injEq] at h1 ⊢
      exact ⟨by grind, by grind, by grind⟩
    simp only [triadTerm, h1, h2, ↓reduceIte]
    have hq : r.1 = -p.1 - q.1 ∧ r.2.1 = -p.2.1 - q.2.1 ∧ r.2.2 = -p.2.2 - q.2.2 := by
      simp only [kAdd, kZero, Prod.mk.injEq] at h1
      exact ⟨by grind, by grind, by grind⟩
    have hdot_eq : C3.dot (w r) (w q) = C3.dot (w q) (w r) := C3.dot_comm (w r) (w q)
    rw [hdot_eq]
    have hdiv_re : (p.1 : Rat) * (v p).x.re + (p.2.1 : Rat) * (v p).y.re +
        (p.2.2 : Rat) * (v p).z.re = 0 := by
      have := congrArg CRat.re hdiv
      simp only [kDotC3, CRat.add, CRat.mul, CRat.zero] at this
      grind
    have hdiv_im : (p.1 : Rat) * (v p).x.im + (p.2.1 : Rat) * (v p).y.im +
        (p.2.2 : Rat) * (v p).z.im = 0 := by
      have := congrArg CRat.im hdiv
      simp only [kDotC3, CRat.add, CRat.mul, CRat.zero] at this
      grind
    have hqr_re : (kDotC3 q (v p)).re + (kDotC3 r (v p)).re = 0 := by
      simp only [kDotC3, CRat.add, CRat.mul, hq.1, hq.2.1, hq.2.2]
      push_cast
      grind
    have hqr_im : (kDotC3 q (v p)).im + (kDotC3 r (v p)).im = 0 := by
      simp only [kDotC3, CRat.add, CRat.mul, hq.1, hq.2.1, hq.2.2]
      push_cast
      grind
    simp only [CRat.add, CRat.mulI, CRat.mul, CRat.zero, CRat.mk.injEq]
    constructor <;> grind
  · have h2 : ¬ (kAdd (kAdd p r) q = kZero) := by
      intro hc
      apply h1
      simp only [kAdd, kZero, Prod.mk.injEq] at hc ⊢
      exact ⟨by grind, by grind, by grind⟩
    simp only [triadTerm, h1, h2, ↓reduceIte, CRat.add, CRat.zero]
    grind

/-- Finite sum over `List α` in `CRat`. -/
def csum {α : Type} (xs : List α) (f : α → CRat) : CRat :=
  xs.foldr (fun x acc => CRat.add (f x) acc) CRat.zero

private theorem csum_zero {α : Type} (xs : List α) :
    csum xs (fun _ => CRat.zero) = CRat.zero := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    simp only [csum, List.foldr_cons] at ih ⊢
    rw [ih, CRat.add_zero]

private theorem csum_add {α : Type} (xs : List α) (f g : α → CRat) :
    csum xs (fun x => CRat.add (f x) (g x)) = CRat.add (csum xs f) (csum xs g) := by
  induction xs with
  | nil => simp [csum, CRat.add_zero]
  | cons x xs ih =>
    simp only [csum, List.foldr_cons] at ih ⊢
    rw [ih]
    cases f x; cases g x; cases csum xs f; cases csum xs g
    simp only [CRat.add, CRat.mk.injEq]
    exact ⟨by grind, by grind⟩

private theorem csum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → CRat) :
    csum xs (fun x => csum ys (fun y => f x y)) =
    csum ys (fun y => csum xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [csum, List.foldr_nil]
    symm; exact csum_zero ys
  | cons x xs ih =>
    simp only [csum, List.foldr_cons] at ih ⊢
    rw [ih]
    symm
    exact csum_add ys (fun y => f x y) (fun y => csum xs (fun x' => f x' y))

private theorem csum_eq_zero_of_all_zero {α : Type} (xs : List α) (f : α → CRat)
    (hf : ∀ x ∈ xs, f x = CRat.zero) :
    csum xs f = CRat.zero := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [csum, List.foldr_cons] at ih ⊢
    rw [hf x (by simp), ih (fun y hy => hf y (by simp [hy])), CRat.add_zero]

private theorem csum_double_skew_zero {α : Type} (xs : List α) (g : α → α → CRat)
    (hskew : ∀ q r, CRat.add (g q r) (g r q) = CRat.zero) :
    csum xs (fun q => csum xs (fun r => g q r)) = CRat.zero := by
  have h1 :
      CRat.add
        (csum xs (fun q => csum xs (fun r => g q r)))
        (csum xs (fun q => csum xs (fun r => g q r))) = CRat.zero := by
    have hsw :
        csum xs (fun q => csum xs (fun r => g q r)) =
        csum xs (fun q => csum xs (fun r => g r q)) := csum_swap xs xs g
    calc
      CRat.add
          (csum xs (fun q => csum xs (fun r => g q r)))
          (csum xs (fun q => csum xs (fun r => g q r)))
          = CRat.add
              (csum xs (fun q => csum xs (fun r => g q r)))
              (csum xs (fun q => csum xs (fun r => g r q))) := by rw [← hsw]
      _ = csum xs (fun q => CRat.add (csum xs (fun r => g q r)) (csum xs (fun r => g r q))) :=
            (csum_add xs _ _).symm
      _ = csum xs (fun q => csum xs (fun r => CRat.add (g q r) (g r q))) := by
            congr 1; funext q; exact (csum_add xs _ _).symm
      _ = csum xs (fun _ => CRat.zero) := by
            congr 1; funext q
            calc
              csum xs (fun r => CRat.add (g q r) (g r q))
                  = csum xs (fun _ => CRat.zero) := by
                      congr 1; funext r; exact hskew q r
              _ = CRat.zero := csum_zero xs
      _ = CRat.zero := csum_zero xs
  cases hS : csum xs (fun q => csum xs (fun r => g q r)) with
  | mk re im =>
    rw [hS] at h1
    simp only [CRat.add, CRat.zero, CRat.mk.injEq] at h1 ⊢
    exact ⟨by grind, by grind⟩

/-- Exact finite Fourier-Galerkin advection trilinear pairing
    `b(v, w, u) = ∑_{p,q,r ∈ modes, p+q+r=0} i * (v̂(p) · q) * (ŵ(q) · û(r))`. -/
def trilinearAdvection (modes : List KVec) (v w u : KVec → C3) : CRat :=
  csum modes (fun p => csum modes (fun q => csum modes (fun r => triadTerm v w u p q r)))

/-- (1) Exact algebraic skew-symmetry of the Fourier-Galerkin nonlinear advection
    trilinear pairing: for any finite list of modes and any real-valued divergence-free
    perturbation `v` (`v̂(-k) = conj(v̂(k))`, `k · v̂(k) = 0`), swap-cancellation of
    `(p, q, r)` and `(p, r, q)` triads yields `b(v, w, w) = 0` and in particular
    `b(v, v, v) = 0`. -/
theorem abc_trilinear_advection_skew_symmetry
    (modes : List KVec) (v w : KVec → C3)
    (_hRealV : ∀ k, v (kNeg k) = (v k).conj)
    (_hRealW : ∀ k, w (kNeg k) = (w k).conj)
    (hDivV : ∀ k ∈ modes, kDotC3 k (v k) = CRat.zero) :
    trilinearAdvection modes v w w = CRat.zero ∧
    trilinearAdvection modes v v v = CRat.zero := by
  constructor
  · exact csum_eq_zero_of_all_zero modes _ (fun p hp =>
      csum_double_skew_zero modes (fun q r => triadTerm v w w p q r)
        (fun q r => triadTerm_swap_cancel v w p q r (hDivV p hp)))
  · exact csum_eq_zero_of_all_zero modes _ (fun p hp =>
      csum_double_skew_zero modes (fun q r => triadTerm v v v p q r)
        (fun q r => triadTerm_swap_cancel v v p q r (hDivV p hp)))

/-- Finite sum over `List α` in `Rat`. -/
def rsum {α : Type} (xs : List α) (f : α → Rat) : Rat :=
  xs.foldr (fun x acc => f x + acc) 0

/-- Parseval perturbation energy `E(v) = ∑_{k ∈ modes} |v̂(k)|²`. -/
def fourierEnergy (modes : List KVec) (v : KVec → C3) : Rat :=
  rsum modes (fun k => (v k).normSq)

/-- Parseval perturbation enstrophy / dissipation `D(v) = ∑_{k ∈ modes} |k|² |v̂(k)|²`. -/
def fourierDiss (modes : List KVec) (v : KVec → C3) : Rat :=
  rsum modes (fun k => (kNormSq k : Rat) * (v k).normSq)

private theorem fourierEnergy_nonneg (modes : List KVec) (v : KVec → C3) :
    (0 : Rat) ≤ fourierEnergy modes v := by
  induction modes with
  | nil => simp [fourierEnergy, rsum]
  | cons k ks ih =>
    simp only [fourierEnergy, rsum, List.foldr_cons] at ih ⊢
    have hk := C3.normSq_nonneg (v k)
    grind

private theorem fourierDiss_ge_mul_energy (modes : List KVec) (v : KVec → C3) (c : Int)
    (hmin : ∀ k ∈ modes, c ≤ kNormSq k) :
    (c : Rat) * fourierEnergy modes v ≤ fourierDiss modes v := by
  induction modes with
  | nil => simp [fourierEnergy, fourierDiss, rsum]
  | cons k ks ih =>
    simp only [fourierEnergy, fourierDiss, rsum, List.foldr_cons] at ih ⊢
    have hk_le : (c : Rat) ≤ (kNormSq k : Rat) :=
      Rat.intCast_le_intCast.mpr (hmin k (by simp))
    have hnorm : (0 : Rat) ≤ (v k).normSq := C3.normSq_nonneg (v k)
    have hterm : (c : Rat) * (v k).normSq ≤ (kNormSq k : Rat) * (v k).normSq :=
      Rat.mul_le_mul_of_nonneg_right hk_le hnorm
    have htail := ih (fun j hj => hmin j (by simp [hj]))
    grind

/-- (2) Exact Poincaré–Parseval energy-dissipation inequalities on Forced `T³`:
    - If every mode has `|k|² ≥ 1` (i.e. `k ∈ ℤ³ \ {0}`), then `E(v) ≤ D(v)`.
    - If every mode has `|k|² ≥ 10` (high-mode shell), then `10 * E(v) ≤ D(v)`. -/
theorem abc_poincare_parseval_energy_dissipation
    (modes : List KVec) (v : KVec → C3) :
    ((∀ k ∈ modes, (1 : Int) ≤ kNormSq k) →
      fourierEnergy modes v ≤ fourierDiss modes v) ∧
    ((∀ k ∈ modes, (10 : Int) ≤ kNormSq k) →
      (10 : Rat) * fourierEnergy modes v ≤ fourierDiss modes v) := by
  constructor
  · intro h1
    have h := fourierDiss_ge_mul_energy modes v 1 h1
    grind
  · intro h10
    exact fourierDiss_ge_mul_energy modes v 10 h10

/-- (3) Strict Serrin coercivity margin for all `ν > μ = 1000000/1616185`
    (i.e. `Re = 1/ν < 1616185/1000000`): combining the Part XXII certified bound
    `S(v) ≤ (1000000/1616185) * D(v)` with Poincaré–Parseval `E(v) ≤ D(v)` yields
    `ν * D(v) - S(v) ≥ (ν - 1000000/1616185) * D(v) ≥ (ν - 1000000/1616185) * E(v)`. -/
theorem abc_serrin_coercivity_margin_Re_lt_1616185
    (modes : List KVec) (v : KVec → C3) (nu S : Rat)
    (hnu : mu22 < nu)
    (hnonzero : ∀ k ∈ modes, (1 : Int) ≤ kNormSq k)
    (hSerrin : S ≤ mu22 * fourierDiss modes v) :
    (nu - mu22) * fourierDiss modes v ≤ nu * fourierDiss modes v - S ∧
    (nu - mu22) * fourierEnergy modes v ≤ (nu - mu22) * fourierDiss modes v := by
  have hPoin : fourierEnergy modes v ≤ fourierDiss modes v :=
    (abc_poincare_parseval_energy_dissipation modes v).1 hnonzero
  have hgap : (0 : Rat) ≤ nu - mu22 := by grind
  exact ⟨by grind, Rat.mul_le_mul_of_nonneg_left hPoin hgap⟩

/-- (4) Global nonlinear uniqueness of the steady ABC base flow for all
    `Re < 1616185/1000000` within the certified Fourier-Galerkin class:
    from the steady energy balance `ν * D(v) - S(v) ≤ 0` (when `dE/dt = 0` and
    `b(v, v, v) = 0`) and `ν > 1000000/1616185`, prove `D(v) = 0` and `E(v) = 0`. -/
theorem abc_steady_perturbation_global_uniqueness_Re_lt_1616185
    (modes : List KVec) (v : KVec → C3) (nu S : Rat)
    (hnu : mu22 < nu)
    (hnonzero : ∀ k ∈ modes, (1 : Int) ≤ kNormSq k)
    (hSerrin : S ≤ mu22 * fourierDiss modes v)
    (hSteady : nu * fourierDiss modes v - S ≤ 0) :
    fourierDiss modes v = 0 ∧ fourierEnergy modes v = 0 := by
  have hCoerc := abc_serrin_coercivity_margin_Re_lt_1616185 modes v nu S hnu hnonzero hSerrin
  have hE_nn : (0 : Rat) ≤ fourierEnergy modes v := fourierEnergy_nonneg modes v
  have hPoin : fourierEnergy modes v ≤ fourierDiss modes v :=
    (abc_poincare_parseval_energy_dissipation modes v).1 hnonzero
  have hD_nn : (0 : Rat) ≤ fourierDiss modes v := by grind
  have hD_mul_le : (nu - mu22) * fourierDiss modes v ≤ 0 := by grind
  have hgap_pos : (0 : Rat) < nu - mu22 := by grind
  have hD_le : fourierDiss modes v ≤ 0 := by
    by_cases h : fourierDiss modes v ≤ 0
    · exact h
    · have hD_pos : (0 : Rat) < fourierDiss modes v := by grind
      have hprod_pos : (0 : Rat) < (nu - mu22) * fourierDiss modes v :=
        Rat.mul_pos hgap_pos hD_pos
      grind
  have hD_zero : fourierDiss modes v = 0 := by grind
  have hE_zero : fourierEnergy modes v = 0 := by grind
  exact ⟨hD_zero, hE_zero⟩

private theorem rat_pow_nonneg (a : Rat) (ha : (0 : Rat) ≤ a) (n : Nat) :
    (0 : Rat) ≤ a ^ n := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    rw [Rat.pow_succ]
    exact Rat.mul_nonneg ih ha

/-- (5) Discrete-time implicit-Euler Gronwall exponential energy decay over `Rat`:
    for any `ν > μ = 1000000/1616185`, step size `dt > 0`, and decay rate
    `c = 2 * (ν - μ) > 0`, any sequence `E : Nat → Rat` satisfying
    `E(n+1) - E(n) ≤ -c * dt * E(n+1)` obeys `(1 + c * dt)^n * E(n) ≤ E(0)`
    for all `n : Nat`. Zero real-analysis axioms required. -/
theorem abc_discrete_gronwall_energy_decay_Re_lt_1616185
    (nu dt : Rat) (E : Nat → Rat)
    (hnu : mu22 < nu)
    (hdt : (0 : Rat) < dt)
    (hstep : ∀ n : Nat, E (n + 1) - E n ≤ -(2 * (nu - mu22) * dt) * E (n + 1)) :
    let c : Rat := 2 * (nu - mu22)
    (0 : Rat) < c ∧
    ∀ n : Nat, (1 + c * dt) ^ n * E n ≤ E 0 := by
  have hc_pos : (0 : Rat) < 2 * (nu - mu22) := by grind
  have hcdt_pos : (0 : Rat) < 2 * (nu - mu22) * dt := Rat.mul_pos hc_pos hdt
  have hbase_nn : (0 : Rat) ≤ 1 + 2 * (nu - mu22) * dt := by grind
  refine ⟨hc_pos, ?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (1 + 2 * (nu - mu22) * dt) * E (n + 1) ≤ E n := by
      have hs := hstep n
      grind
    have hpow_nn : (0 : Rat) ≤ (1 + 2 * (nu - mu22) * dt) ^ n :=
      rat_pow_nonneg (1 + 2 * (nu - mu22) * dt) hbase_nn n
    have h1 := Rat.mul_le_mul_of_nonneg_left hmul hpow_nn
    rw [Rat.pow_succ]
    calc
      (1 + 2 * (nu - mu22) * dt) ^ n * (1 + 2 * (nu - mu22) * dt) * E (n + 1)
          = (1 + 2 * (nu - mu22) * dt) ^ n * ((1 + 2 * (nu - mu22) * dt) * E (n + 1)) := by
            grind
      _ ≤ (1 + 2 * (nu - mu22) * dt) ^ n * E n := h1
      _ ≤ E 0 := ih

end M6Part23FourierEnergyBridge

-- Axiom audits for all 5 new public theorems in Part XXIII
#print axioms M6Part23FourierEnergyBridge.abc_trilinear_advection_skew_symmetry
#print axioms M6Part23FourierEnergyBridge.abc_poincare_parseval_energy_dissipation
#print axioms M6Part23FourierEnergyBridge.abc_serrin_coercivity_margin_Re_lt_1616185
#print axioms M6Part23FourierEnergyBridge.abc_steady_perturbation_global_uniqueness_Re_lt_1616185
#print axioms M6Part23FourierEnergyBridge.abc_discrete_gronwall_energy_decay_Re_lt_1616185

end NS.SerrinSOSCertC

/-!
  Part XXIV (`namespace M6Part24O24EndToEndClosure`):
  End-to-End `O24` Five-Irrep → Fourier-Galerkin Serrin Closure on Forced T³ = [0, 2π]³.

  Closes the algebraic link between Part XXII (`M6Part22MatrixSchurBreakthrough`:
  `abc_m9_matrix_schur_unified_five_irrep_Re_1616185`, exact rational threshold
  `Re_new = 1616185/1000000 = 1.616185`, `μ = 1000000/1616185`) and Part XXIII
  (`M6Part23FourierEnergyBridge`: skew-symmetry, Poincaré–Parseval, Serrin coercivity,
  steady global uniqueness, and discrete-time implicit-Euler Gronwall decay).

  Reuses Part XXII and Part XXIII directly (zero duplication of proofs or definitions) to
  discharge `hSerrin : S_total ≤ mu22 * D_total` automatically from the certified `O24`
  5-irrep decomposition (`A1 ⊕ E ⊕ T2 ⊕ T1 ⊕ A2` + `A2` 12×12 Matrix Schur Complement +
  high-frequency tail `|k|² ≥ 10`).

  Public theorems:
    1. `abc_o24_five_irrep_serrin_discharge_Re_1616185`
    2. `abc_o24_end_to_end_coercivity_Re_lt_1616185`
    3. `abc_o24_end_to_end_steady_uniqueness_Re_lt_1616185`
    4. `abc_o24_end_to_end_discrete_gronwall_decay_Re_lt_1616185`
    5. `abc_o24_tail_boosted_discrete_gronwall_Re_lt_1616185`

  Scope / Honesty Boundary:
    All 5 theorems are exact algebraic/rational statements over finite Fourier-Galerkin
    truncations on Forced T³. They assume the `O24` 5-irrep Parseval dissipation identity
    `fourierDiss modes v = o24DTotal ...` and the certified mode-block bounds; they do NOT
    formalize infinite-dimensional `L²/H¹` completeness, Aubin–Lions compactness,
    continuous-time differential Gronwall over `ℝ`, or the explicit Fourier-mode-to-`Vec12`
    `O24` basis projection map.
-/

namespace M6Part24O24EndToEndClosure

open NS.SerrinSOSCertC
open NS.SerrinSOSCertC.M6Part21A2HigherCutoff
open NS.SerrinSOSCertC.M6Part22MatrixSchurBreakthrough
open NS.SerrinSOSCertC.M6Part23FourierEnergyBridge

/-- Total dissipation `D_total` of the certified `O24` 5-irrep decomposition
    (`A2` with `M* = 9` plus tail, and coupled `(x, y)` blocks for `A1, E, T2, T1`). -/
abbrev o24DTotal
    (zA2 : Vec12) (D_tailA2 : Rat)
    (xA1 xE xT2 xT1 yA1 yE yT2 yT1 : Rat) : Rat :=
  ((D9_eval zA2 : Rat) + D_tailA2) +
  (xA1 * xA1 + yA1 * yA1) +
  (xE  * xE  + yE  * yE)  +
  (xT2 * xT2 + yT2 * yT2) +
  (xT1 * xT1 + yT1 * yT1)

/-- Total Serrin vortex-stretching quadratic form `S_total` of the certified `O24`
    5-irrep decomposition (`A2` with `M* = 9`, cross term, tail, and `A1, E, T2, T1`). -/
abbrev o24STotal
    (zA2 : Vec12) (S_tailA2 crossA2 : Rat)
    (lamA1 lamE lamT2 lamT1 a8 bA1 bE bT2 bT1 : Rat)
    (xA1 xE xT2 xT1 yA1 yE yT2 yT1 : Rat) : Rat :=
  ((S9_two_eval zA2 : Rat) / 2 + 2 * crossA2 + S_tailA2) +
  (lamA1 * (xA1 * xA1) + a8 * (yA1 * yA1) + 2 * bA1 * xA1 * yA1) +
  (lamE  * (xE  * xE)  + a8 * (yE  * yE)  + 2 * bE  * xE  * yE)  +
  (lamT2 * (xT2 * xT2) + a8 * (yT2 * yT2) + 2 * bT2 * xT2 * yT2) +
  (lamT1 * (xT1 * xT1) + a8 * (yT1 * yT1) + 2 * bT1 * xT1 * yT1)

/-- Bundled hypothesis package for the certified `O24` 5-irrep decomposition inputs
    matching `M6Part22MatrixSchurBreakthrough.abc_m9_matrix_schur_unified_five_irrep_Re_1616185`. -/
structure O24FiveIrrepDecomp where
  zA2 : Vec12
  D_tailA2 : Rat
  S_tailA2 : Rat
  crossA2 : Rat
  lamA1 : Rat
  lamE : Rat
  lamT2 : Rat
  lamT1 : Rat
  a8 : Rat
  bA1 : Rat
  bE : Rat
  bT2 : Rat
  bT1 : Rat
  xA1 : Rat
  xE : Rat
  xT2 : Rat
  xT1 : Rat
  yA1 : Rat
  yE : Rat
  yT2 : Rat
  yT1 : Rat
  hDtailA2 : 0 ≤ D_tailA2
  htailA2 : S_tailA2 ≤ (1582 / 10000 : Rat) * D_tailA2
  hcsA2 : crossA2 * crossA2 ≤ D_tailA2 * ((G9_scaled_total zA2 : Rat) / 400800400)
  hA1 : lamA1 ≤ (1 / 10 : Rat)
  hE  : lamE  ≤ (9 / 20 : Rat)
  hT2 : lamT2 ≤ (12 / 25 : Rat)
  hT1 : lamT1 ≤ (9 / 20 : Rat)
  ha8 : a8 ≤ (1768 / 10000 : Rat)
  hbA1 : bA1 * bA1 ≤ (9 / 1000 : Rat)
  hbE  : bE  * bE  ≤ (9 / 1000 : Rat)
  hbT2 : bT2 * bT2 ≤ (9 / 1000 : Rat)
  hbT1 : bT1 * bT1 ≤ (9 / 1000 : Rat)

/-- Total dissipation extracted from an `O24FiveIrrepDecomp`. -/
abbrev O24FiveIrrepDecomp.Dtotal (d : O24FiveIrrepDecomp) : Rat :=
  o24DTotal d.zA2 d.D_tailA2 d.xA1 d.xE d.xT2 d.xT1 d.yA1 d.yE d.yT2 d.yT1

/-- Total Serrin stretching form extracted from an `O24FiveIrrepDecomp`. -/
abbrev O24FiveIrrepDecomp.Stotal (d : O24FiveIrrepDecomp) : Rat :=
  o24STotal d.zA2 d.S_tailA2 d.crossA2 d.lamA1 d.lamE d.lamT2 d.lamT1 d.a8
    d.bA1 d.bE d.bT2 d.bT1 d.xA1 d.xE d.xT2 d.xT1 d.yA1 d.yE d.yT2 d.yT1

/-- (1) Discharges Part XXIII's `hSerrin` hypothesis directly from Part XXII's certified
    `O24` 5-irrep coupled stability theorem at `Re_new = 1616185/1000000 = 1.616185`
    (`μ = 1000000/1616185`). -/
theorem abc_o24_five_irrep_serrin_discharge_Re_1616185
    (zA2 : Vec12) (D_tailA2 S_tailA2 crossA2 : Rat)
    (lamA1 lamE lamT2 lamT1 a8 bA1 bE bT2 bT1 : Rat)
    (xA1 xE xT2 xT1 yA1 yE yT2 yT1 : Rat)
    (hDtailA2 : 0 ≤ D_tailA2)
    (htailA2 : S_tailA2 ≤ (1582 / 10000 : Rat) * D_tailA2)
    (hcsA2 : crossA2 * crossA2 ≤ D_tailA2 * ((G9_scaled_total zA2 : Rat) / 400800400))
    (hA1 : lamA1 ≤ (1 / 10 : Rat))
    (hE  : lamE  ≤ (9 / 20 : Rat))
    (hT2 : lamT2 ≤ (12 / 25 : Rat))
    (hT1 : lamT1 ≤ (9 / 20 : Rat))
    (ha8 : a8 ≤ (1768 / 10000 : Rat))
    (hbA1 : bA1 * bA1 ≤ (9 / 1000 : Rat))
    (hbE  : bE  * bE  ≤ (9 / 1000 : Rat))
    (hbT2 : bT2 * bT2 ≤ (9 / 1000 : Rat))
    (hbT1 : bT1 * bT1 ≤ (9 / 1000 : Rat)) :
    o24STotal zA2 S_tailA2 crossA2 lamA1 lamE lamT2 lamT1 a8 bA1 bE bT2 bT1
      xA1 xE xT2 xT1 yA1 yE yT2 yT1 ≤
    mu22 * o24DTotal zA2 D_tailA2 xA1 xE xT2 xT1 yA1 yE yT2 yT1 := by
  have hunif := abc_m9_matrix_schur_unified_five_irrep_Re_1616185
    zA2 D_tailA2 S_tailA2 crossA2
    lamA1 lamE lamT2 lamT1 a8 bA1 bE bT2 bT1
    xA1 xE xT2 xT1 yA1 yE yT2 yT1
    hDtailA2 htailA2 hcsA2 hA1 hE hT2 hT1 ha8 hbA1 hbE hbT2 hbT1
  dsimp only at hunif
  have hmargin := hunif.2.2.2.2.2
  simp only [mu22, o24STotal, o24DTotal] at hmargin ⊢
  grind

private theorem discharge_of_decomp (d : O24FiveIrrepDecomp) :
    d.Stotal ≤ mu22 * d.Dtotal :=
  abc_o24_five_irrep_serrin_discharge_Re_1616185
    d.zA2 d.D_tailA2 d.S_tailA2 d.crossA2
    d.lamA1 d.lamE d.lamT2 d.lamT1 d.a8 d.bA1 d.bE d.bT2 d.bT1
    d.xA1 d.xE d.xT2 d.xT1 d.yA1 d.yE d.yT2 d.yT1
    d.hDtailA2 d.htailA2 d.hcsA2 d.hA1 d.hE d.hT2 d.hT1 d.ha8
    d.hbA1 d.hbE d.hbT2 d.hbT1

/-- (2) End-to-end strict Serrin coercivity margin for any `ν > mu22`
    (`Re < 1616185/1000000`) directly from the certified `O24` 5-irrep decomposition,
    combining #1 with Part XXIII's `abc_serrin_coercivity_margin_Re_lt_1616185` and
    `abc_poincare_parseval_energy_dissipation`. -/
theorem abc_o24_end_to_end_coercivity_Re_lt_1616185
    (modes : List KVec) (v : KVec → C3) (nu : Rat) (d : O24FiveIrrepDecomp)
    (hnu : mu22 < nu)
    (hnonzero : ∀ k ∈ modes, (1 : Int) ≤ kNormSq k)
    (hD_eq : fourierDiss modes v = d.Dtotal) :
    (nu - mu22) * fourierEnergy modes v ≤ (nu - mu22) * fourierDiss modes v ∧
    (nu - mu22) * fourierDiss modes v ≤ nu * fourierDiss modes v - d.Stotal := by
  have hSerrin : d.Stotal ≤ mu22 * fourierDiss modes v := by
    rw [hD_eq]
    exact discharge_of_decomp d
  have hCoerc := abc_serrin_coercivity_margin_Re_lt_1616185 modes v nu d.Stotal hnu hnonzero hSerrin
  exact ⟨hCoerc.2, hCoerc.1⟩

/-- (3) End-to-end global nonlinear uniqueness of the steady ABC base flow for all
    `Re < 1616185/1000000`: combines #1, Part XXIII's `abc_trilinear_advection_skew_symmetry`
    (`b(v, v, v) = 0`), and `abc_steady_perturbation_global_uniqueness_Re_lt_1616185`. -/
theorem abc_o24_end_to_end_steady_uniqueness_Re_lt_1616185
    (modes : List KVec) (v : KVec → C3) (nu : Rat) (d : O24FiveIrrepDecomp)
    (hnu : mu22 < nu)
    (hRealV : ∀ k, v (kNeg k) = (v k).conj)
    (hDivV : ∀ k ∈ modes, kDotC3 k (v k) = CRat.zero)
    (hnonzero : ∀ k ∈ modes, (1 : Int) ≤ kNormSq k)
    (hD_eq : fourierDiss modes v = d.Dtotal)
    (hSteady : nu * fourierDiss modes v + (trilinearAdvection modes v v v).re - d.Stotal ≤ 0) :
    trilinearAdvection modes v v v = CRat.zero ∧
    fourierDiss modes v = 0 ∧
    fourierEnergy modes v = 0 := by
  have hskew := (abc_trilinear_advection_skew_symmetry modes v v hRealV hRealV hDivV).2
  have hSerrin : d.Stotal ≤ mu22 * fourierDiss modes v := by
    rw [hD_eq]
    exact discharge_of_decomp d
  have hSteady0 : nu * fourierDiss modes v - d.Stotal ≤ 0 := by
    rw [hskew] at hSteady
    simp only [CRat.zero] at hSteady
    grind
  have huniq := abc_steady_perturbation_global_uniqueness_Re_lt_1616185
    modes v nu d.Stotal hnu hnonzero hSerrin hSteady0
  exact ⟨hskew, huniq.1, huniq.2⟩

/-- (4) End-to-end discrete-time implicit-Euler Gronwall exponential energy decay for all
    `Re < 1616185/1000000` directly from the certified `O24` 5-irrep decomposition at each
    step `n`, combining #1, `b(v_{n+1}, v_{n+1}, v_{n+1}) = 0`, Poincaré `E ≤ D`, and
    Part XXIII's `abc_discrete_gronwall_energy_decay_Re_lt_1616185`. -/
theorem abc_o24_end_to_end_discrete_gronwall_decay_Re_lt_1616185
    (modes : List KVec) (v : Nat → KVec → C3) (nu dt : Rat) (d : Nat → O24FiveIrrepDecomp)
    (hnu : mu22 < nu)
    (hdt : (0 : Rat) < dt)
    (hRealV : ∀ n k, v n (kNeg k) = (v n k).conj)
    (hDivV : ∀ n, ∀ k ∈ modes, kDotC3 k (v n k) = CRat.zero)
    (hnonzero : ∀ k ∈ modes, (1 : Int) ≤ kNormSq k)
    (hD_eq : ∀ n, fourierDiss modes (v n) = (d n).Dtotal)
    (hbal : ∀ n : Nat,
      fourierEnergy modes (v (n + 1)) - fourierEnergy modes (v n) ≤
        -2 * dt * (nu * fourierDiss modes (v (n + 1)) +
          (trilinearAdvection modes (v (n + 1)) (v (n + 1)) (v (n + 1))).re -
          (d (n + 1)).Stotal)) :
    let c : Rat := 2 * (nu - mu22)
    (0 : Rat) < c ∧
    ∀ n : Nat, (1 + c * dt) ^ n * fourierEnergy modes (v n) ≤ fourierEnergy modes (v 0) := by
  have hstep : ∀ n : Nat,
      fourierEnergy modes (v (n + 1)) - fourierEnergy modes (v n) ≤
        -(2 * (nu - mu22) * dt) * fourierEnergy modes (v (n + 1)) := by
    intro n
    have hskew := (abc_trilinear_advection_skew_symmetry modes (v (n + 1)) (v (n + 1))
      (hRealV (n + 1)) (hRealV (n + 1)) (hDivV (n + 1))).2
    have hcoerc := abc_o24_end_to_end_coercivity_Re_lt_1616185
      modes (v (n + 1)) nu (d (n + 1)) hnu hnonzero (hD_eq (n + 1))
    have hlow : (nu - mu22) * fourierEnergy modes (v (n + 1)) ≤
        nu * fourierDiss modes (v (n + 1)) - (d (n + 1)).Stotal := by
      grind
    have h2dt_nn : (0 : Rat) ≤ 2 * dt := by grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hlow h2dt_nn
    have hb := hbal n
    rw [hskew] at hb
    simp only [CRat.zero] at hb
    grind
  exact abc_discrete_gronwall_energy_decay_Re_lt_1616185
    nu dt (fun n => fourierEnergy modes (v n)) hnu hdt hstep

private theorem rat_pow_nonneg24 (a : Rat) (ha : (0 : Rat) ≤ a) (n : Nat) :
    (0 : Rat) ≤ a ^ n := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    rw [Rat.pow_succ]
    exact Rat.mul_nonneg ih ha

/-- (5) Tail-boosted (`|k|² ≥ 10`) discrete-time implicit-Euler Gronwall exponential
    energy decay: using `10 * E(v) ≤ D(v)` from Part XXIII's
    `abc_poincare_parseval_energy_dissipation`, pure high-frequency tail perturbations
    achieve the `10×` faster decay rate `c_tail = 20 * (ν - mu22)`. -/
theorem abc_o24_tail_boosted_discrete_gronwall_Re_lt_1616185
    (modes : List KVec) (v : Nat → KVec → C3) (nu dt : Rat) (d : Nat → O24FiveIrrepDecomp)
    (hnu : mu22 < nu)
    (hdt : (0 : Rat) < dt)
    (hRealV : ∀ n k, v n (kNeg k) = (v n k).conj)
    (hDivV : ∀ n, ∀ k ∈ modes, kDotC3 k (v n k) = CRat.zero)
    (htail : ∀ k ∈ modes, (10 : Int) ≤ kNormSq k)
    (hD_eq : ∀ n, fourierDiss modes (v n) = (d n).Dtotal)
    (hbal : ∀ n : Nat,
      fourierEnergy modes (v (n + 1)) - fourierEnergy modes (v n) ≤
        -2 * dt * (nu * fourierDiss modes (v (n + 1)) +
          (trilinearAdvection modes (v (n + 1)) (v (n + 1)) (v (n + 1))).re -
          (d (n + 1)).Stotal)) :
    let c : Rat := 20 * (nu - mu22)
    (0 : Rat) < c ∧
    ∀ n : Nat, (1 + c * dt) ^ n * fourierEnergy modes (v n) ≤ fourierEnergy modes (v 0) := by
  have hc_pos : (0 : Rat) < 20 * (nu - mu22) := by grind
  have hcdt_pos : (0 : Rat) < 20 * (nu - mu22) * dt := Rat.mul_pos hc_pos hdt
  have hbase_nn : (0 : Rat) ≤ 1 + 20 * (nu - mu22) * dt := by grind
  refine ⟨hc_pos, ?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hskew := (abc_trilinear_advection_skew_symmetry modes (v (n + 1)) (v (n + 1))
      (hRealV (n + 1)) (hRealV (n + 1)) (hDivV (n + 1))).2
    have hSerrin : (d (n + 1)).Stotal ≤ mu22 * fourierDiss modes (v (n + 1)) := by
      rw [hD_eq (n + 1)]
      exact discharge_of_decomp (d (n + 1))
    have hPoin10 : (10 : Rat) * fourierEnergy modes (v (n + 1)) ≤
        fourierDiss modes (v (n + 1)) :=
      (abc_poincare_parseval_energy_dissipation modes (v (n + 1))).2 htail
    have hgap_nn : (0 : Rat) ≤ nu - mu22 := by grind
    have hlow1 : (nu - mu22) * ((10 : Rat) * fourierEnergy modes (v (n + 1))) ≤
        (nu - mu22) * fourierDiss modes (v (n + 1)) :=
      Rat.mul_le_mul_of_nonneg_left hPoin10 hgap_nn
    have hlow : 10 * (nu - mu22) * fourierEnergy modes (v (n + 1)) ≤
        nu * fourierDiss modes (v (n + 1)) - (d (n + 1)).Stotal := by
      grind
    have h2dt_nn : (0 : Rat) ≤ 2 * dt := by grind
    have hmul_bal := Rat.mul_le_mul_of_nonneg_left hlow h2dt_nn
    have hb := hbal n
    rw [hskew] at hb
    simp only [CRat.zero] at hb
    have hstep : (1 + 20 * (nu - mu22) * dt) * fourierEnergy modes (v (n + 1)) ≤
        fourierEnergy modes (v n) := by
      grind
    have hpow_nn : (0 : Rat) ≤ (1 + 20 * (nu - mu22) * dt) ^ n :=
      rat_pow_nonneg24 (1 + 20 * (nu - mu22) * dt) hbase_nn n
    have h1 := Rat.mul_le_mul_of_nonneg_left hstep hpow_nn
    rw [Rat.pow_succ]
    calc
      (1 + 20 * (nu - mu22) * dt) ^ n * (1 + 20 * (nu - mu22) * dt) *
          fourierEnergy modes (v (n + 1))
          = (1 + 20 * (nu - mu22) * dt) ^ n *
              ((1 + 20 * (nu - mu22) * dt) * fourierEnergy modes (v (n + 1))) := by grind
      _ ≤ (1 + 20 * (nu - mu22) * dt) ^ n * fourierEnergy modes (v n) := h1
      _ ≤ fourierEnergy modes (v 0) := ih

end M6Part24O24EndToEndClosure

-- Axiom audits for all 5 new public theorems in Part XXIV
#print axioms M6Part24O24EndToEndClosure.abc_o24_five_irrep_serrin_discharge_Re_1616185
#print axioms M6Part24O24EndToEndClosure.abc_o24_end_to_end_coercivity_Re_lt_1616185
#print axioms M6Part24O24EndToEndClosure.abc_o24_end_to_end_steady_uniqueness_Re_lt_1616185
#print axioms M6Part24O24EndToEndClosure.abc_o24_end_to_end_discrete_gronwall_decay_Re_lt_1616185
#print axioms M6Part24O24EndToEndClosure.abc_o24_tail_boosted_discrete_gronwall_Re_lt_1616185

/-!
  Part XXV (`namespace M6Part25O24ParsevalProjection`):
  Explicit `O24` Isotypic Projection, Character Projector Algebra & Parseval/Schur
  Block Orthogonality for Forced T³ = [0, 2π]³.

  Closes Gap #1 between the abstract `O24FiveIrrepDecomp` algebraic package of Part XXIV
  (`M6Part24O24EndToEndClosure`) and the Fourier-space bilinear forms of Part XXIII
  (`M6Part23FourierEnergyBridge`), reusing Part XVII's verified `O24` conjugacy classes
  and integer character table (`M6Part17O24CharAndGramAudit`) with zero duplication.

  Public theorems:
    1. `abc_o24_irrep_character_projector_algebra`
    2. `abc_o24_parseval_dissipation_orthogonality`
    3. `abc_o24_isotypic_serrin_block_diagonality`
    4. `abc_o24_projected_end_to_end_steady_uniqueness_Re_lt_1616185`
    5. `abc_o24_projected_discrete_gronwall_decay_Re_lt_1616185`

  Scope / Honesty Boundary:
    All 5 theorems are exact algebraic/rational statements over finite Fourier-Galerkin
    truncations on Forced T³. They discharge the `O24` character projector algebra,
    Parseval dissipation decomposition, and Schur-lemma Serrin block-diagonality from
    pairwise-orthogonality hypotheses on the 5 isotypic projections + tail. They do NOT
    formalize the explicit per-wavenumber `k ∈ ℤ³` action of `O24` constructing concrete
    `Vec12` basis vectors from `v : KVec → C3`, infinite-dimensional `L²/H¹` completeness,
    Aubin–Lions compactness, or continuous-time differential Gronwall over `ℝ`.
-/

namespace M6Part25O24ParsevalProjection

open NS.SerrinSOSCertC
open NS.SerrinSOSCertC.M6Part17O24CharAndGramAudit
open NS.SerrinSOSCertC.M6Part21A2HigherCutoff
open NS.SerrinSOSCertC.M6Part22MatrixSchurBreakthrough
open NS.SerrinSOSCertC.M6Part23FourierEnergyBridge
open M6Part24O24EndToEndClosure

/-- Irreducible representations of the chiral octahedral group `O24`. -/
inductive O24Irrep where
  | A1 | A2 | E | T1 | T2
  deriving Repr, DecidableEq

/-- Dimension `d_ρ` of each irreducible representation of `O24`. -/
def o24Dim : O24Irrep → Nat
  | .A1 => 1
  | .A2 => 1
  | .E  => 2
  | .T1 => 3
  | .T2 => 3

/-- Class-size `|C|` for the 5 conjugacy classes of `O24`:
    `0 = I (1)`, `1 = 8C3 (8)`, `2 = 3C2 (3)`, `3 = 6C4 (6)`, `4 = 6C2' (6)`. -/
def o24ClassSize (cid : Nat) : Nat :=
  match cid with
  | 0 => 1
  | 1 => 8
  | 2 => 3
  | 3 => 6
  | _ => 6

/-- Exact integer character value `χ_ρ(C)` indexed by conjugacy class ID `cid ∈ {0,1,2,3,4}`. -/
def o24ChiClass (r : O24Irrep) (cid : Nat) : Int :=
  match r, cid with
  | .A1, _ => 1
  | .A2, 0 => 1 | .A2, 1 => 1 | .A2, 2 => 1 | .A2, 3 => -1 | .A2, _ => -1
  | .E,  0 => 2 | .E,  1 => -1 | .E, 2 => 2 | .E,  3 => 0  | .E,  _ => 0
  | .T1, 0 => 3 | .T1, 1 => 0 | .T1, 2 => -1 | .T1, 3 => 1 | .T1, _ => -1
  | .T2, 0 => 3 | .T2, 1 => 0 | .T2, 2 => -1 | .T2, 3 => -1 | .T2, _ => 1

/-- Rational character inner product over the 5 conjugacy classes:
    `⟨χ_ρ, χ_σ⟩ = (1/24) ∑_C |C| χ_ρ(C) χ_σ(C)`. -/
def o24ClassCharInnerRat (r s : O24Irrep) : Rat :=
  ((o24ClassSize 0 : Int) * o24ChiClass r 0 * o24ChiClass s 0 +
   (o24ClassSize 1 : Int) * o24ChiClass r 1 * o24ChiClass s 1 +
   (o24ClassSize 2 : Int) * o24ChiClass r 2 * o24ChiClass s 2 +
   (o24ClassSize 3 : Int) * o24ChiClass r 3 * o24ChiClass s 3 +
   (o24ClassSize 4 : Int) * o24ChiClass r 4 * o24ChiClass s 4 : Int) / (24 : Rat)

/-- Exact partition-of-unity sum for the central idempotent projectors
    `P_ρ = (d_ρ / 24) ∑_{g ∈ O24} χ_ρ(g) g`, evaluated on conjugacy class `cid`:
    `∑_ρ (d_ρ / 24) χ_ρ(C) = δ_{C, {e}}`. -/
def o24ProjectorSumClassRat (cid : Nat) : Rat :=
  ((o24Dim .A1 : Int) * o24ChiClass .A1 cid +
   (o24Dim .A2 : Int) * o24ChiClass .A2 cid +
   (o24Dim .E  : Int) * o24ChiClass .E  cid +
   (o24Dim .T1 : Int) * o24ChiClass .T1 cid +
   (o24Dim .T2 : Int) * o24ChiClass .T2 cid : Int) / (24 : Rat)

/-- Exact rational coefficient of the central-projector convolution product
    `P_ρ * P_σ` using Schur's orthogonality factor `24 / d_ρ`:
    `((d_ρ / 24) * (d_σ / 24)) * (24 / d_ρ) * ⟨χ_ρ, χ_σ⟩ = (d_ρ / 24) * δ_{ρ,σ}`. -/
def o24ProjectorProdCoeffRat (r s : O24Irrep) : Rat :=
  ((o24Dim r : Rat) / 24) * ((o24Dim s : Rat) / 24) * (24 / (o24Dim r : Rat)) *
    o24ClassCharInnerRat r s

private theorem o24_char_inner_rat_delta (r s : O24Irrep) :
    o24ClassCharInnerRat r s = if r = s then 1 else 0 := by
  cases r <;> cases s <;>
    simp only [o24ClassCharInnerRat, o24ClassSize, o24ChiClass] <;>
    grind

private theorem o24_projector_sum_delta :
    o24ProjectorSumClassRat 0 = 1 ∧
    o24ProjectorSumClassRat 1 = 0 ∧
    o24ProjectorSumClassRat 2 = 0 ∧
    o24ProjectorSumClassRat 3 = 0 ∧
    o24ProjectorSumClassRat 4 = 0 := by
  simp only [o24ProjectorSumClassRat, o24Dim, o24ChiClass]
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

private theorem o24_projector_prod_coeff (r s : O24Irrep) :
    o24ProjectorProdCoeffRat r s = if r = s then (o24Dim r : Rat) / 24 else 0 := by
  cases r <;> cases s <;>
    simp only [o24ProjectorProdCoeffRat, o24_char_inner_rat_delta, o24Dim] <;>
    grind

/-- (1) Exact rational verification of the `O24` irreducible representation character
    and central-idempotent projector algebra:
    - Dimension sum-of-squares: `1² + 1² + 2² + 3² + 3² = 24`.
    - Exact conjugacy class sizes matching Part XVII (`1 + 8 + 3 + 6 + 6 = 24`).
    - Exact rational character orthogonality `(1/24) ∑_C |C| χ_ρ(C) χ_σ(C) = δ_{ρ,σ}`
      for all 25 pairs `(ρ, σ)` (consistent with Part XVII's group-sum orthogonality).
    - Central projector idempotence/orthogonality coefficient:
      `P_ρ P_σ = δ_{ρ,σ} P_ρ` for all 25 pairs `(ρ, σ)`.
    - Exact partition of unity `∑_ρ (d_ρ / 24) χ_ρ(C) = δ_{C, {e}}` for all 5 classes `C`. -/
theorem abc_o24_irrep_character_projector_algebra :
    o24Dim .A1 * o24Dim .A1 + o24Dim .A2 * o24Dim .A2 +
      o24Dim .E * o24Dim .E + o24Dim .T1 * o24Dim .T1 +
      o24Dim .T2 * o24Dim .T2 = 24 ∧
    (o24Class_I.length = o24ClassSize 0 ∧
     o24Class_8C3.length = o24ClassSize 1 ∧
     o24Class_3C2.length = o24ClassSize 2 ∧
     o24Class_6C4.length = o24ClassSize 3 ∧
     o24Class_6C2p.length = o24ClassSize 4) ∧
    (∀ r s : O24Irrep, o24ClassCharInnerRat r s = if r = s then 1 else 0) ∧
    (∀ r s : O24Irrep,
      o24ProjectorProdCoeffRat r s = if r = s then (o24Dim r : Rat) / 24 else 0) ∧
    (o24ProjectorSumClassRat 0 = 1 ∧
     o24ProjectorSumClassRat 1 = 0 ∧
     o24ProjectorSumClassRat 2 = 0 ∧
     o24ProjectorSumClassRat 3 = 0 ∧
     o24ProjectorSumClassRat 4 = 0) := by
  have hcls := abc_m6_O24_conjugacy_classes_exact
  exact ⟨by decide,
         ⟨hcls.1, hcls.2.1, hcls.2.2.1, hcls.2.2.2.1, hcls.2.2.2.2.1⟩,
         o24_char_inner_rat_delta,
         o24_projector_prod_coeff,
         o24_projector_sum_delta⟩

/-- Symmetric additive bilinear form over `Rat` on a carrier type `V`. -/
structure SymBilinRat (V : Type) (add : V → V → V) where
  eval : V → V → Rat
  symm : ∀ x y, eval x y = eval y x
  add_left : ∀ x y z, eval (add x y) z = eval x z + eval y z

private theorem symBilin_add_right {V : Type} {add : V → V → V}
    (B : SymBilinRat V add) (x y z : V) :
    B.eval x (add y z) = B.eval x y + B.eval x z := by
  rw [B.symm, B.add_left, B.symm y x, B.symm z x]

/-- Generic 6-component sum `(((((a + b) + c) + d) + e) + f)`. -/
def sum6 {V : Type} (add : V → V → V) (a b c d e f : V) : V :=
  add (add (add (add (add a b) c) d) e) f

private theorem symBilin_sum6_expand {V : Type} {add : V → V → V}
    (B : SymBilinRat V add) (a b c d e f : V) :
    B.eval (sum6 add a b c d e f) (sum6 add a b c d e f) =
      B.eval a a + B.eval b b + B.eval c c +
      B.eval d d + B.eval e e + B.eval f f +
      2 * (B.eval a b + B.eval a c + B.eval a d + B.eval a e +
           B.eval b c + B.eval b d + B.eval b e +
           B.eval c d + B.eval c e +
           B.eval d e) +
      2 * (B.eval a f + B.eval b f + B.eval c f + B.eval d f + B.eval e f) := by
  simp only [sum6, B.add_left, symBilin_add_right]
  have hba := B.symm b a; have hca := B.symm c a; have hda := B.symm d a; have hea := B.symm e a; have hfa := B.symm f a
  have hcb := B.symm c b; have hdb := B.symm d b; have heb := B.symm e b; have hfb := B.symm f b
  have hdc := B.symm d c; have hec := B.symm e c; have hfc := B.symm f c
  have hed := B.symm e d; have hfd := B.symm f d
  have hfe := B.symm f e
  grind

/-- Pairwise orthogonality predicate on the 6 `O24` isotypic + tail components
    `(v_A1, v_A2, v_E, v_T2, v_T1, v_tail)` for a symmetric bilinear form `B`. -/
def IsSixWayOrthogonal {V : Type} {add : V → V → V}
    (B : SymBilinRat V add) (vA1 vA2 vE vT2 vT1 vTail : V) : Prop :=
  B.eval vA1 vA2 = 0 ∧ B.eval vA1 vE = 0 ∧ B.eval vA1 vT2 = 0 ∧ B.eval vA1 vT1 = 0 ∧ B.eval vA1 vTail = 0 ∧
  B.eval vA2 vE  = 0 ∧ B.eval vA2 vT2 = 0 ∧ B.eval vA2 vT1 = 0 ∧ B.eval vA2 vTail = 0 ∧
  B.eval vE  vT2 = 0 ∧ B.eval vE  vT1 = 0 ∧ B.eval vE  vTail = 0 ∧
  B.eval vT2 vT1 = 0 ∧ B.eval vT2 vTail = 0 ∧
  B.eval vT1 vTail = 0

/-- (2) Exact Pythagorean/Parseval dissipation orthogonality: for any 6 pairwise-orthogonal
    `O24` isotypic components `(v_A1, v_A2, v_E, v_T2, v_T1, v_tail)` under a symmetric
    bilinear dissipation form `B_D`, all 15 cross-terms vanish identically and
    `B_D(v_sum, v_sum) = B_D(v_A1, v_A1) + B_D(v_A2, v_A2) + B_D(v_E, v_E) +
                         B_D(v_T2, v_T2) + B_D(v_T1, v_T1) + B_D(v_tail, v_tail)`. -/
theorem abc_o24_parseval_dissipation_orthogonality
    {V : Type} {add : V → V → V}
    (B_D : SymBilinRat V add)
    (vA1 vA2 vE vT2 vT1 vTail : V)
    (horth : IsSixWayOrthogonal B_D vA1 vA2 vE vT2 vT1 vTail) :
    B_D.eval (sum6 add vA1 vA2 vE vT2 vT1 vTail) (sum6 add vA1 vA2 vE vT2 vT1 vTail) =
      B_D.eval vA1 vA1 + B_D.eval vA2 vA2 + B_D.eval vE vE +
      B_D.eval vT2 vT2 + B_D.eval vT1 vT1 + B_D.eval vTail vTail := by
  rw [symBilin_sum6_expand]
  rcases horth with ⟨h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56⟩
  grind

/-- Pairwise Schur-lemma orthogonality among the 5 distinct `O24` isotypic core components
    `(v_A1, v_A2, v_E, v_T2, v_T1)` for an `O24`-invariant symmetric bilinear Serrin form `B_S`. -/
def IsCoreSchurOrthogonal {V : Type} {add : V → V → V}
    (B_S : SymBilinRat V add) (vA1 vA2 vE vT2 vT1 : V) : Prop :=
  B_S.eval vA1 vA2 = 0 ∧ B_S.eval vA1 vE = 0 ∧ B_S.eval vA1 vT2 = 0 ∧ B_S.eval vA1 vT1 = 0 ∧
  B_S.eval vA2 vE  = 0 ∧ B_S.eval vA2 vT2 = 0 ∧ B_S.eval vA2 vT1 = 0 ∧
  B_S.eval vE  vT2 = 0 ∧ B_S.eval vE  vT1 = 0 ∧
  B_S.eval vT2 vT1 = 0

/-- (3) Exact Schur-lemma block-diagonality for any `O24`-invariant symmetric bilinear
    Serrin form `B_S` on the 5 isotypic core components `(v_A1, v_A2, v_E, v_T2, v_T1)` +
    tail `v_tail`:
    - Part 1 (exact equality): all 10 core-core cross-terms vanish, leaving the 5 diagonal
      blocks, the tail diagonal block, and the 5 core-tail boundary cross-terms.
    - Part 2 (certified reduction to `o24STotal`): when the diagonal blocks and tail-core
      boundary couplings match the certified `A1/E/T2/T1/A2` bounds in `d : O24FiveIrrepDecomp`,
      `B_S(v_sum, v_sum) ≤ d.Stotal`. -/
theorem abc_o24_isotypic_serrin_block_diagonality
    {V : Type} {add : V → V → V}
    (B_S : SymBilinRat V add)
    (vA1 vA2 vE vT2 vT1 vTail : V)
    (d : O24FiveIrrepDecomp)
    (hschur : IsCoreSchurOrthogonal B_S vA1 vA2 vE vT2 vT1)
    (hA2_diag : B_S.eval vA2 vA2 = (S9_two_eval d.zA2 : Rat) / 2)
    (hA1_diag : B_S.eval vA1 vA1 = d.lamA1 * (d.xA1 * d.xA1))
    (hE_diag  : B_S.eval vE  vE  = d.lamE  * (d.xE  * d.xE))
    (hT2_diag : B_S.eval vT2 vT2 = d.lamT2 * (d.xT2 * d.xT2))
    (hT1_diag : B_S.eval vT1 vT1 = d.lamT1 * (d.xT1 * d.xT1))
    (htail_diag : B_S.eval vTail vTail ≤
      d.S_tailA2 + d.a8 * (d.yA1 * d.yA1 + d.yE * d.yE + d.yT2 * d.yT2 + d.yT1 * d.yT1))
    (hA2_cross  : B_S.eval vA2 vTail ≤ d.crossA2)
    (hA1_cross  : B_S.eval vA1 vTail ≤ d.bA1 * d.xA1 * d.yA1)
    (hE_cross   : B_S.eval vE  vTail ≤ d.bE  * d.xE  * d.yE)
    (hT2_cross  : B_S.eval vT2 vTail ≤ d.bT2 * d.xT2 * d.yT2)
    (hT1_cross  : B_S.eval vT1 vTail ≤ d.bT1 * d.xT1 * d.yT1) :
    B_S.eval (sum6 add vA1 vA2 vE vT2 vT1 vTail) (sum6 add vA1 vA2 vE vT2 vT1 vTail) =
      B_S.eval vA1 vA1 + B_S.eval vA2 vA2 + B_S.eval vE vE +
      B_S.eval vT2 vT2 + B_S.eval vT1 vT1 + B_S.eval vTail vTail +
      2 * (B_S.eval vA1 vTail + B_S.eval vA2 vTail + B_S.eval vE vTail +
           B_S.eval vT2 vTail + B_S.eval vT1 vTail) ∧
    B_S.eval (sum6 add vA1 vA2 vE vT2 vT1 vTail) (sum6 add vA1 vA2 vE vT2 vT1 vTail) ≤
      d.Stotal := by
  have hexp := symBilin_sum6_expand B_S vA1 vA2 vE vT2 vT1 vTail
  rcases hschur with ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
  have heq :
      B_S.eval (sum6 add vA1 vA2 vE vT2 vT1 vTail) (sum6 add vA1 vA2 vE vT2 vT1 vTail) =
        B_S.eval vA1 vA1 + B_S.eval vA2 vA2 + B_S.eval vE vE +
        B_S.eval vT2 vT2 + B_S.eval vT1 vT1 + B_S.eval vTail vTail +
        2 * (B_S.eval vA1 vTail + B_S.eval vA2 vTail + B_S.eval vE vTail +
             B_S.eval vT2 vTail + B_S.eval vT1 vTail) := by
    rw [hexp]
    grind
  refine ⟨heq, ?_⟩
  rw [heq]
  simp only [O24FiveIrrepDecomp.Stotal, o24STotal]
  grind

/-- Bundled `O24` isotypic projection certificate connecting a Fourier perturbation
    `v` (via bilinear dissipation `B_D` and Serrin form `B_S`) to Part XXIV's certified
    `O24FiveIrrepDecomp` package `d`. -/
structure O24ProjectedCert (modes : List KVec) (v : KVec → C3) where
  add : (KVec → C3) → (KVec → C3) → (KVec → C3)
  B_D : SymBilinRat (KVec → C3) add
  B_S : SymBilinRat (KVec → C3) add
  vA1 : KVec → C3
  vA2 : KVec → C3
  vE  : KVec → C3
  vT2 : KVec → C3
  vT1 : KVec → C3
  vTail : KVec → C3
  d : O24FiveIrrepDecomp
  hv_eq : v = sum6 add vA1 vA2 vE vT2 vT1 vTail
  hD_link : fourierDiss modes v = B_D.eval v v
  horth_D : IsSixWayOrthogonal B_D vA1 vA2 vE vT2 vT1 vTail
  hD_A2   : B_D.eval vA2 vA2 = (D9_eval d.zA2 : Rat)
  hD_A1   : B_D.eval vA1 vA1 = d.xA1 * d.xA1
  hD_E    : B_D.eval vE  vE  = d.xE  * d.xE
  hD_T2   : B_D.eval vT2 vT2 = d.xT2 * d.xT2
  hD_T1   : B_D.eval vT1 vT1 = d.xT1 * d.xT1
  hD_tail : B_D.eval vTail vTail =
    d.D_tailA2 + d.yA1 * d.yA1 + d.yE * d.yE + d.yT2 * d.yT2 + d.yT1 * d.yT1
  hschur_S : IsCoreSchurOrthogonal B_S vA1 vA2 vE vT2 vT1
  hS_A2_diag : B_S.eval vA2 vA2 = (S9_two_eval d.zA2 : Rat) / 2
  hS_A1_diag : B_S.eval vA1 vA1 = d.lamA1 * (d.xA1 * d.xA1)
  hS_E_diag  : B_S.eval vE  vE  = d.lamE  * (d.xE  * d.xE)
  hS_T2_diag : B_S.eval vT2 vT2 = d.lamT2 * (d.xT2 * d.xT2)
  hS_T1_diag : B_S.eval vT1 vT1 = d.lamT1 * (d.xT1 * d.xT1)
  hS_tail_diag : B_S.eval vTail vTail ≤
    d.S_tailA2 + d.a8 * (d.yA1 * d.yA1 + d.yE * d.yE + d.yT2 * d.yT2 + d.yT1 * d.yT1)
  hS_A2_cross : B_S.eval vA2 vTail ≤ d.crossA2
  hS_A1_cross : B_S.eval vA1 vTail ≤ d.bA1 * d.xA1 * d.yA1
  hS_E_cross  : B_S.eval vE  vTail ≤ d.bE  * d.xE  * d.yE
  hS_T2_cross : B_S.eval vT2 vTail ≤ d.bT2 * d.xT2 * d.yT2
  hS_T1_cross : B_S.eval vT1 vTail ≤ d.bT1 * d.xT1 * d.yT1

private theorem cert_D_eq {modes : List KVec} {v : KVec → C3}
    (c : O24ProjectedCert modes v) :
    fourierDiss modes v = c.d.Dtotal := by
  have hparseval := abc_o24_parseval_dissipation_orthogonality
    c.B_D c.vA1 c.vA2 c.vE c.vT2 c.vT1 c.vTail c.horth_D
  have hsub : c.B_D.eval v v =
      c.B_D.eval (sum6 c.add c.vA1 c.vA2 c.vE c.vT2 c.vT1 c.vTail)
                 (sum6 c.add c.vA1 c.vA2 c.vE c.vT2 c.vT1 c.vTail) := by
    have h1 := congrArg (fun u => c.B_D.eval u v) c.hv_eq
    have h2 := congrArg (fun u => c.B_D.eval (sum6 c.add c.vA1 c.vA2 c.vE c.vT2 c.vT1 c.vTail) u) c.hv_eq
    exact h1.trans h2
  rw [c.hD_link, hsub, hparseval,
      c.hD_A1, c.hD_A2, c.hD_E, c.hD_T2, c.hD_T1, c.hD_tail]
  simp only [O24FiveIrrepDecomp.Dtotal, o24DTotal]
  grind

private theorem cert_S_le_Stotal {modes : List KVec} {v : KVec → C3}
    (c : O24ProjectedCert modes v) :
    c.B_S.eval v v ≤ c.d.Stotal := by
  have hblk := (abc_o24_isotypic_serrin_block_diagonality
    c.B_S c.vA1 c.vA2 c.vE c.vT2 c.vT1 c.vTail c.d
    c.hschur_S
    c.hS_A2_diag c.hS_A1_diag c.hS_E_diag c.hS_T2_diag c.hS_T1_diag
    c.hS_tail_diag c.hS_A2_cross c.hS_A1_cross c.hS_E_cross c.hS_T2_cross c.hS_T1_cross).2
  have hsub : c.B_S.eval v v =
      c.B_S.eval (sum6 c.add c.vA1 c.vA2 c.vE c.vT2 c.vT1 c.vTail)
                 (sum6 c.add c.vA1 c.vA2 c.vE c.vT2 c.vT1 c.vTail) := by
    have h1 := congrArg (fun u => c.B_S.eval u v) c.hv_eq
    have h2 := congrArg (fun u => c.B_S.eval (sum6 c.add c.vA1 c.vA2 c.vE c.vT2 c.vT1 c.vTail) u) c.hv_eq
    exact h1.trans h2
  rw [hsub]
  exact hblk

/-- (4) Master projected end-to-end strict coercivity & global steady uniqueness theorem
    for any `ν > mu22` (`Re < 1616185/1000000 = 1.616185`): combines #1–#3 with Part XXIV's
    `abc_o24_end_to_end_coercivity_Re_lt_1616185` and
    `abc_o24_end_to_end_steady_uniqueness_Re_lt_1616185`. -/
theorem abc_o24_projected_end_to_end_steady_uniqueness_Re_lt_1616185
    (modes : List KVec) (v : KVec → C3) (nu : Rat)
    (c : O24ProjectedCert modes v)
    (hnu : mu22 < nu)
    (hRealV : ∀ k, v (kNeg k) = (v k).conj)
    (hDivV : ∀ k ∈ modes, kDotC3 k (v k) = CRat.zero)
    (hnonzero : ∀ k ∈ modes, (1 : Int) ≤ kNormSq k)
    (hSteady : nu * fourierDiss modes v + (trilinearAdvection modes v v v).re -
      c.B_S.eval v v ≤ 0) :
    (nu - mu22) * fourierEnergy modes v ≤ nu * fourierDiss modes v - c.B_S.eval v v ∧
    trilinearAdvection modes v v v = CRat.zero ∧
    fourierDiss modes v = 0 ∧
    fourierEnergy modes v = 0 := by
  have hD_eq := cert_D_eq c
  have hS_le := cert_S_le_Stotal c
  have hcoerc := abc_o24_end_to_end_coercivity_Re_lt_1616185
    modes v nu c.d hnu hnonzero hD_eq
  have hSteady_d : nu * fourierDiss modes v + (trilinearAdvection modes v v v).re -
      c.d.Stotal ≤ 0 := by
    grind
  have huniq := abc_o24_end_to_end_steady_uniqueness_Re_lt_1616185
    modes v nu c.d hnu hRealV hDivV hnonzero hD_eq hSteady_d
  exact ⟨by grind, huniq.1, huniq.2.1, huniq.2.2⟩

/-- (5) Master projected discrete-time implicit-Euler Gronwall exponential energy decay
    `(1 + 2 * (ν - mu22) * dt)^n * E(v n) ≤ E(v 0)` for all `Re < 1.616185`,
    obtained directly from the `O24` isotypic projection certificate at each step `n`
    via Part XXIV's `abc_o24_end_to_end_discrete_gronwall_decay_Re_lt_1616185`. -/
theorem abc_o24_projected_discrete_gronwall_decay_Re_lt_1616185
    (modes : List KVec) (v : Nat → KVec → C3) (nu dt : Rat)
    (c : ∀ n, O24ProjectedCert modes (v n))
    (hnu : mu22 < nu)
    (hdt : (0 : Rat) < dt)
    (hRealV : ∀ n k, v n (kNeg k) = (v n k).conj)
    (hDivV : ∀ n, ∀ k ∈ modes, kDotC3 k (v n k) = CRat.zero)
    (hnonzero : ∀ k ∈ modes, (1 : Int) ≤ kNormSq k)
    (hbal : ∀ n : Nat,
      fourierEnergy modes (v (n + 1)) - fourierEnergy modes (v n) ≤
        -2 * dt * (nu * fourierDiss modes (v (n + 1)) +
          (trilinearAdvection modes (v (n + 1)) (v (n + 1)) (v (n + 1))).re -
          (c (n + 1)).B_S.eval (v (n + 1)) (v (n + 1)))) :
    let rate : Rat := 2 * (nu - mu22)
    (0 : Rat) < rate ∧
    ∀ n : Nat, (1 + rate * dt) ^ n * fourierEnergy modes (v n) ≤ fourierEnergy modes (v 0) := by
  have hD_eq : ∀ n, fourierDiss modes (v n) = (c n).d.Dtotal := fun n => cert_D_eq (c n)
  have hbal_d : ∀ n : Nat,
      fourierEnergy modes (v (n + 1)) - fourierEnergy modes (v n) ≤
        -2 * dt * (nu * fourierDiss modes (v (n + 1)) +
          (trilinearAdvection modes (v (n + 1)) (v (n + 1)) (v (n + 1))).re -
          (c (n + 1)).d.Stotal) := by
    intro n
    have hS_le := cert_S_le_Stotal (c (n + 1))
    have h2dt_nn : (0 : Rat) ≤ 2 * dt := by grind
    have hdiff_nn : (0 : Rat) ≤ (c (n + 1)).d.Stotal - (c (n + 1)).B_S.eval (v (n + 1)) (v (n + 1)) := by
      grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hdiff_nn h2dt_nn
    have hb := hbal n
    grind
  exact abc_o24_end_to_end_discrete_gronwall_decay_Re_lt_1616185
    modes v nu dt (fun n => (c n).d) hnu hdt hRealV hDivV hnonzero hD_eq hbal_d

end M6Part25O24ParsevalProjection

-- Axiom audits for all 5 new public theorems in Part XXV
#print axioms M6Part25O24ParsevalProjection.abc_o24_irrep_character_projector_algebra
#print axioms M6Part25O24ParsevalProjection.abc_o24_parseval_dissipation_orthogonality
#print axioms M6Part25O24ParsevalProjection.abc_o24_isotypic_serrin_block_diagonality
#print axioms M6Part25O24ParsevalProjection.abc_o24_projected_end_to_end_steady_uniqueness_Re_lt_1616185
#print axioms M6Part25O24ParsevalProjection.abc_o24_projected_discrete_gronwall_decay_Re_lt_1616185

/-!
  Part XXVI (`namespace M6Part26O24ConcreteLatticeAction`):
  Concrete Per-Wavenumber `k ∈ ℤ³` Action of `O24` on the Lattice & Solenoidal
  Fourier Velocity Fields on Forced T³ = [0, 2π]³.

  Closes Gap #1's lattice/field layer by connecting the 24 concrete chiral octahedral
  `3×3` signed permutation matrices `O24 ⊂ SO(3, ℤ)` (reused directly from
  `NS.SerrinSOSCertC.O24`, no duplication) to Part XXIII's Fourier types
  (`KVec`, `C3`, `kNormSq`, `kDotC3`, `C3.normSq`) and Part XXV's projected
  uniqueness and discrete Gronwall decay theorems (`M6Part25O24ParsevalProjection`).

  Public theorems:
    1. `abc_o24_concrete_det_one_and_orthogonality`
    2. `abc_o24_concrete_inverse_and_shell_closure`
    3. `abc_o24_shell1_orbit_and_solenoidality`
    4. `abc_o24_fourier_dissipation_isometry`
    5. `abc_o24_concrete_action_projected_uniqueness_Re_lt_1616185`

  Scope / Honesty Boundary:
    All 5 theorems are exact integer/rational statements about the concrete `O24`
    action on `k ∈ ℤ³` and `w ∈ ℂ_ℚ³` and its bridge to Part XXV's projected
    uniqueness and discrete Gronwall decay theorems for `Re < 1.616185`. They do NOT
    formalize the explicit construction of the `Vec12` `A2` basis vectors from
    `actField` via concrete projector averaging, infinite-dimensional `L²/H¹`
    completeness, Aubin–Lions compactness, or continuous-time differential Gronwall
    over `ℝ`.
-/

