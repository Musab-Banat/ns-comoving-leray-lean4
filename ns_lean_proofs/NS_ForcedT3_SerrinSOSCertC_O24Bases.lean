import NS_ForcedT3_SerrinSOSCertC_Core

namespace M6Part26O24ConcreteLatticeAction

open NS.SerrinSOSCertC
open NS.SerrinSOSCertC.M6Part23FourierEnergyBridge
open M6Part24O24EndToEndClosure
open M6Part25O24ParsevalProjection

/-- Exact squared Hermitian norm alias matching the `c3NormSq` convention. -/
abbrev c3NormSq (w : C3) : Rat := w.normSq

/-- The 24 concrete chiral octahedral `3×3` signed permutation matrices `O24 ⊂ SO(3, ℤ)`,
    indexed by `g : Fin 24` directly from `NS.SerrinSOSCertC.O24`. -/
def o24Mat (g : Fin 24) : Mat3 :=
  O24.getD g.val idMat3

/-- Exact inverse index map `inv24 : Fin 24 → Fin 24` matching matrix transpose `Rᵀ`. -/
def inv24 (g : Fin 24) : Fin 24 :=
  match g.val with
  | 0  => ⟨0, by decide⟩
  | 1  => ⟨1, by decide⟩
  | 2  => ⟨2, by decide⟩
  | 3  => ⟨3, by decide⟩
  | 4  => ⟨4, by decide⟩
  | 5  => ⟨5, by decide⟩
  | 6  => ⟨7, by decide⟩
  | 7  => ⟨6, by decide⟩
  | 8  => ⟨8, by decide⟩
  | 9  => ⟨10, by decide⟩
  | 10 => ⟨9, by decide⟩
  | 11 => ⟨11, by decide⟩
  | 12 => ⟨18, by decide⟩
  | 13 => ⟨16, by decide⟩
  | 14 => ⟨17, by decide⟩
  | 15 => ⟨19, by decide⟩
  | 16 => ⟨13, by decide⟩
  | 17 => ⟨14, by decide⟩
  | 18 => ⟨12, by decide⟩
  | 19 => ⟨15, by decide⟩
  | 20 => ⟨20, by decide⟩
  | 21 => ⟨23, by decide⟩
  | 22 => ⟨22, by decide⟩
  | _  => ⟨21, by decide⟩

/-- Concrete left action of `O24` on integer wavevectors `k ∈ ℤ³`. -/
def actK (g : Fin 24) (k : KVec) : KVec :=
  matMulVec (o24Mat g) k

/-- Componentwise action of an integer `3×3` matrix `R : Mat3` on `w : C3`. -/
def matMulC3 (R : Mat3) (w : C3) : C3 :=
  ⟨⟨(R.1.1 : Rat) * w.x.re + (R.1.2.1 : Rat) * w.y.re + (R.1.2.2 : Rat) * w.z.re,
    (R.1.1 : Rat) * w.x.im + (R.1.2.1 : Rat) * w.y.im + (R.1.2.2 : Rat) * w.z.im⟩,
   ⟨(R.2.1.1 : Rat) * w.x.re + (R.2.1.2.1 : Rat) * w.y.re + (R.2.1.2.2 : Rat) * w.z.re,
    (R.2.1.1 : Rat) * w.x.im + (R.2.1.2.1 : Rat) * w.y.im + (R.2.1.2.2 : Rat) * w.z.im⟩,
   ⟨(R.2.2.1 : Rat) * w.x.re + (R.2.2.2.1 : Rat) * w.y.re + (R.2.2.2.2 : Rat) * w.z.re,
    (R.2.2.1 : Rat) * w.x.im + (R.2.2.2.1 : Rat) * w.y.im + (R.2.2.2.2 : Rat) * w.z.im⟩⟩

/-- Concrete left action of `O24` on complex-rational Fourier amplitudes `w ∈ ℂ_ℚ³`. -/
def actC3 (g : Fin 24) (w : C3) : C3 :=
  matMulC3 (o24Mat g) w

/-- Induced left action of `O24` on Fourier velocity fields `(g · v)(k) = R_g v(R_g⁻¹ k)`. -/
def actField (g : Fin 24) (v : KVec → C3) : KVec → C3 :=
  fun k => actC3 g (v (actK (inv24 g) k))

/-- All 24 indices `Fin 24` as an explicit list for finite orbit/stabilizer counting. -/
def allFin24 : List (Fin 24) :=
  (List.finRange 24)

/-- The 6 shell-1 integer wavevectors `{±e₁, ±e₂, ±e₃} ⊂ ℤ³`. -/
def shell1Vecs : List KVec :=
  [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]

/-- Standard basis wavevector `e₁ = (1, 0, 0)`. -/
def e1Vec : KVec := (1, 0, 0)

-- -----------------------------------------------------------------------------
-- Internal finite-check lemmas (kernel-decided)
-- -----------------------------------------------------------------------------

private theorem o24Mat_det_one (g : Fin 24) : det3 (o24Mat g) = 1 := by
  decide +revert

private theorem o24Mat_orth_left (g : Fin 24) :
    matMul (matTranspose (o24Mat g)) (o24Mat g) = idMat3 := by
  decide +revert

private theorem o24Mat_orth_right (g : Fin 24) :
    matMul (o24Mat g) (matTranspose (o24Mat g)) = idMat3 := by
  decide +revert

private theorem o24Mat_inv_eq_transpose (g : Fin 24) :
    o24Mat (inv24 g) = matTranspose (o24Mat g) := by
  decide +revert

private theorem inv24_invol (g : Fin 24) : inv24 (inv24 g) = g := by
  decide +revert

-- -----------------------------------------------------------------------------
-- Generic algebraic lemmas for any orthogonal integer matrix R : Mat3
-- -----------------------------------------------------------------------------

private theorem orth_entries (R : Mat3) (horth : matMul (matTranspose R) R = idMat3) :
    R.1.1 * R.1.1 + R.2.1.1 * R.2.1.1 + R.2.2.1 * R.2.2.1 = 1 ∧
    R.1.2.1 * R.1.2.1 + R.2.1.2.1 * R.2.1.2.1 + R.2.2.2.1 * R.2.2.2.1 = 1 ∧
    R.1.2.2 * R.1.2.2 + R.2.1.2.2 * R.2.1.2.2 + R.2.2.2.2 * R.2.2.2.2 = 1 ∧
    R.1.1 * R.1.2.1 + R.2.1.1 * R.2.1.2.1 + R.2.2.1 * R.2.2.2.1 = 0 ∧
    R.1.1 * R.1.2.2 + R.2.1.1 * R.2.1.2.2 + R.2.2.1 * R.2.2.2.2 = 0 ∧
    R.1.2.1 * R.1.2.2 + R.2.1.2.1 * R.2.1.2.2 + R.2.2.2.1 * R.2.2.2.2 = 0 := by
  simp only [matMul, matTranspose, idMat3, dot3, Prod.mk.injEq] at horth
  exact ⟨horth.1.1, horth.2.1.2.1, horth.2.2.2.2,
         horth.1.2.1, horth.1.2.2, horth.2.1.2.2⟩

private theorem matMulVec_normSq_of_orth (R : Mat3) (k : KVec)
    (horth : matMul (matTranspose R) R = idMat3) :
    kNormSq (matMulVec R k) = kNormSq k := by
  obtain ⟨h00, h11, h22, h01, h02, h12⟩ := orth_entries R horth
  simp only [kNormSq, matMulVec, dot3]
  have hcomb :
      (R.1.1 * k.1 + R.1.2.1 * k.2.1 + R.1.2.2 * k.2.2) *
        (R.1.1 * k.1 + R.1.2.1 * k.2.1 + R.1.2.2 * k.2.2) +
      (R.2.1.1 * k.1 + R.2.1.2.1 * k.2.1 + R.2.1.2.2 * k.2.2) *
        (R.2.1.1 * k.1 + R.2.1.2.1 * k.2.1 + R.2.1.2.2 * k.2.2) +
      (R.2.2.1 * k.1 + R.2.2.2.1 * k.2.1 + R.2.2.2.2 * k.2.2) *
        (R.2.2.1 * k.1 + R.2.2.2.1 * k.2.1 + R.2.2.2.2 * k.2.2) =
      (R.1.1 * R.1.1 + R.2.1.1 * R.2.1.1 + R.2.2.1 * R.2.2.1) * (k.1 * k.1) +
      (R.1.2.1 * R.1.2.1 + R.2.1.2.1 * R.2.1.2.1 + R.2.2.2.1 * R.2.2.2.1) * (k.2.1 * k.2.1) +
      (R.1.2.2 * R.1.2.2 + R.2.1.2.2 * R.2.1.2.2 + R.2.2.2.2 * R.2.2.2.2) * (k.2.2 * k.2.2) +
      2 * (R.1.1 * R.1.2.1 + R.2.1.1 * R.2.1.2.1 + R.2.2.1 * R.2.2.2.1) * (k.1 * k.2.1) +
      2 * (R.1.1 * R.1.2.2 + R.2.1.1 * R.2.1.2.2 + R.2.2.1 * R.2.2.2.2) * (k.1 * k.2.2) +
      2 * (R.1.2.1 * R.1.2.2 + R.2.1.2.1 * R.2.1.2.2 + R.2.2.2.1 * R.2.2.2.2) * (k.2.1 * k.2.2) := by
    grind
  rw [hcomb, h00, h11, h22, h01, h02, h12]
  grind

private theorem matMulVec_transpose_cancel (R : Mat3) (k : KVec)
    (horth : matMul (matTranspose R) R = idMat3) :
    matMulVec (matTranspose R) (matMulVec R k) = k := by
  obtain ⟨h00, h11, h22, h01, h02, h12⟩ := orth_entries R horth
  rcases k with ⟨k1, k2, k3⟩
  simp only [matMulVec, matTranspose, dot3, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · have h :
        R.1.1 * (R.1.1 * k1 + R.1.2.1 * k2 + R.1.2.2 * k3) +
        R.2.1.1 * (R.2.1.1 * k1 + R.2.1.2.1 * k2 + R.2.1.2.2 * k3) +
        R.2.2.1 * (R.2.2.1 * k1 + R.2.2.2.1 * k2 + R.2.2.2.2 * k3) =
        (R.1.1 * R.1.1 + R.2.1.1 * R.2.1.1 + R.2.2.1 * R.2.2.1) * k1 +
        (R.1.1 * R.1.2.1 + R.2.1.1 * R.2.1.2.1 + R.2.2.1 * R.2.2.2.1) * k2 +
        (R.1.1 * R.1.2.2 + R.2.1.1 * R.2.1.2.2 + R.2.2.1 * R.2.2.2.2) * k3 := by grind
    rw [h, h00, h01, h02]; grind
  · have h :
        R.1.2.1 * (R.1.1 * k1 + R.1.2.1 * k2 + R.1.2.2 * k3) +
        R.2.1.2.1 * (R.2.1.1 * k1 + R.2.1.2.1 * k2 + R.2.1.2.2 * k3) +
        R.2.2.2.1 * (R.2.2.1 * k1 + R.2.2.2.1 * k2 + R.2.2.2.2 * k3) =
        (R.1.1 * R.1.2.1 + R.2.1.1 * R.2.1.2.1 + R.2.2.1 * R.2.2.2.1) * k1 +
        (R.1.2.1 * R.1.2.1 + R.2.1.2.1 * R.2.1.2.1 + R.2.2.2.1 * R.2.2.2.1) * k2 +
        (R.1.2.1 * R.1.2.2 + R.2.1.2.1 * R.2.1.2.2 + R.2.2.2.1 * R.2.2.2.2) * k3 := by grind
    rw [h, h01, h11, h12]; grind
  · have h :
        R.1.2.2 * (R.1.1 * k1 + R.1.2.1 * k2 + R.1.2.2 * k3) +
        R.2.1.2.2 * (R.2.1.1 * k1 + R.2.1.2.1 * k2 + R.2.1.2.2 * k3) +
        R.2.2.2.2 * (R.2.2.1 * k1 + R.2.2.2.1 * k2 + R.2.2.2.2 * k3) =
        (R.1.1 * R.1.2.2 + R.2.1.1 * R.2.1.2.2 + R.2.2.1 * R.2.2.2.2) * k1 +
        (R.1.2.1 * R.1.2.2 + R.2.1.2.1 * R.2.1.2.2 + R.2.2.2.1 * R.2.2.2.2) * k2 +
        (R.1.2.2 * R.1.2.2 + R.2.1.2.2 * R.2.1.2.2 + R.2.2.2.2 * R.2.2.2.2) * k3 := by grind
    rw [h, h02, h12, h22]; grind

private theorem orth_entries_rat (R : Mat3) (horth : matMul (matTranspose R) R = idMat3) :
    (R.1.1 : Rat) * R.1.1 + (R.2.1.1 : Rat) * R.2.1.1 + (R.2.2.1 : Rat) * R.2.2.1 = 1 ∧
    (R.1.2.1 : Rat) * R.1.2.1 + (R.2.1.2.1 : Rat) * R.2.1.2.1 + (R.2.2.2.1 : Rat) * R.2.2.2.1 = 1 ∧
    (R.1.2.2 : Rat) * R.1.2.2 + (R.2.1.2.2 : Rat) * R.2.1.2.2 + (R.2.2.2.2 : Rat) * R.2.2.2.2 = 1 ∧
    (R.1.1 : Rat) * R.1.2.1 + (R.2.1.1 : Rat) * R.2.1.2.1 + (R.2.2.1 : Rat) * R.2.2.2.1 = 0 ∧
    (R.1.1 : Rat) * R.1.2.2 + (R.2.1.1 : Rat) * R.2.1.2.2 + (R.2.2.1 : Rat) * R.2.2.2.2 = 0 ∧
    (R.1.2.1 : Rat) * R.1.2.2 + (R.2.1.2.1 : Rat) * R.2.1.2.2 + (R.2.2.2.1 : Rat) * R.2.2.2.2 = 0 := by
  obtain ⟨h00, h11, h22, h01, h02, h12⟩ := orth_entries R horth
  exact ⟨by exact_mod_cast h00, by exact_mod_cast h11, by exact_mod_cast h22,
         by exact_mod_cast h01, by exact_mod_cast h02, by exact_mod_cast h12⟩

private theorem kDotC3_orth_invariant (R : Mat3) (k : KVec) (w : C3)
    (horth : matMul (matTranspose R) R = idMat3) :
    kDotC3 (matMulVec R k) (matMulC3 R w) = kDotC3 k w := by
  obtain ⟨h00, h11, h22, h01, h02, h12⟩ := orth_entries_rat R horth
  simp only [kDotC3, matMulVec, matMulC3, dot3, CRat.add, CRat.mul, CRat.mk.injEq,
    Rat.zero_mul, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
  push_cast
  constructor
  · have hcomb :
        ((R.1.1 : Rat) * k.1 + R.1.2.1 * k.2.1 + R.1.2.2 * k.2.2) *
          (R.1.1 * w.x.re + R.1.2.1 * w.y.re + R.1.2.2 * w.z.re) +
        (R.2.1.1 * k.1 + R.2.1.2.1 * k.2.1 + R.2.1.2.2 * k.2.2) *
          (R.2.1.1 * w.x.re + R.2.1.2.1 * w.y.re + R.2.1.2.2 * w.z.re) +
        (R.2.2.1 * k.1 + R.2.2.2.1 * k.2.1 + R.2.2.2.2 * k.2.2) *
          (R.2.2.1 * w.x.re + R.2.2.2.1 * w.y.re + R.2.2.2.2 * w.z.re) =
        ((R.1.1 : Rat) * R.1.1 + R.2.1.1 * R.2.1.1 + R.2.2.1 * R.2.2.1) * (k.1 * w.x.re) +
        ((R.1.2.1 : Rat) * R.1.2.1 + R.2.1.2.1 * R.2.1.2.1 + R.2.2.2.1 * R.2.2.2.1) * (k.2.1 * w.y.re) +
        ((R.1.2.2 : Rat) * R.1.2.2 + R.2.1.2.2 * R.2.1.2.2 + R.2.2.2.2 * R.2.2.2.2) * (k.2.2 * w.z.re) +
        ((R.1.1 : Rat) * R.1.2.1 + R.2.1.1 * R.2.1.2.1 + R.2.2.1 * R.2.2.2.1) *
          (k.1 * w.y.re + k.2.1 * w.x.re) +
        ((R.1.1 : Rat) * R.1.2.2 + R.2.1.1 * R.2.1.2.2 + R.2.2.1 * R.2.2.2.2) *
          (k.1 * w.z.re + k.2.2 * w.x.re) +
        ((R.1.2.1 : Rat) * R.1.2.2 + R.2.1.2.1 * R.2.1.2.2 + R.2.2.2.1 * R.2.2.2.2) *
          (k.2.1 * w.z.re + k.2.2 * w.y.re) := by grind
    rw [hcomb, h00, h11, h22, h01, h02, h12]; grind
  · have hcomb :
        ((R.1.1 : Rat) * k.1 + R.1.2.1 * k.2.1 + R.1.2.2 * k.2.2) *
          (R.1.1 * w.x.im + R.1.2.1 * w.y.im + R.1.2.2 * w.z.im) +
        (R.2.1.1 * k.1 + R.2.1.2.1 * k.2.1 + R.2.1.2.2 * k.2.2) *
          (R.2.1.1 * w.x.im + R.2.1.2.1 * w.y.im + R.2.1.2.2 * w.z.im) +
        (R.2.2.1 * k.1 + R.2.2.2.1 * k.2.1 + R.2.2.2.2 * k.2.2) *
          (R.2.2.1 * w.x.im + R.2.2.2.1 * w.y.im + R.2.2.2.2 * w.z.im) =
        ((R.1.1 : Rat) * R.1.1 + R.2.1.1 * R.2.1.1 + R.2.2.1 * R.2.2.1) * (k.1 * w.x.im) +
        ((R.1.2.1 : Rat) * R.1.2.1 + R.2.1.2.1 * R.2.1.2.1 + R.2.2.2.1 * R.2.2.2.1) * (k.2.1 * w.y.im) +
        ((R.1.2.2 : Rat) * R.1.2.2 + R.2.1.2.2 * R.2.1.2.2 + R.2.2.2.2 * R.2.2.2.2) * (k.2.2 * w.z.im) +
        ((R.1.1 : Rat) * R.1.2.1 + R.2.1.1 * R.2.1.2.1 + R.2.2.1 * R.2.2.2.1) *
          (k.1 * w.y.im + k.2.1 * w.x.im) +
        ((R.1.1 : Rat) * R.1.2.2 + R.2.1.1 * R.2.1.2.2 + R.2.2.1 * R.2.2.2.2) *
          (k.1 * w.z.im + k.2.2 * w.x.im) +
        ((R.1.2.1 : Rat) * R.1.2.2 + R.2.1.2.1 * R.2.1.2.2 + R.2.2.2.1 * R.2.2.2.2) *
          (k.2.1 * w.z.im + k.2.2 * w.y.im) := by grind
    rw [hcomb, h00, h11, h22, h01, h02, h12]; grind

private theorem rat_quad_orth_invariant (R : Mat3) (a b c : Rat)
    (horth : matMul (matTranspose R) R = idMat3) :
    ((R.1.1 : Rat) * a + R.1.2.1 * b + R.1.2.2 * c) *
      ((R.1.1 : Rat) * a + R.1.2.1 * b + R.1.2.2 * c) +
    ((R.2.1.1 : Rat) * a + R.2.1.2.1 * b + R.2.1.2.2 * c) *
      ((R.2.1.1 : Rat) * a + R.2.1.2.1 * b + R.2.1.2.2 * c) +
    ((R.2.2.1 : Rat) * a + R.2.2.2.1 * b + R.2.2.2.2 * c) *
      ((R.2.2.1 : Rat) * a + R.2.2.2.1 * b + R.2.2.2.2 * c) =
    a * a + b * b + c * c := by
  obtain ⟨h00, h11, h22, h01, h02, h12⟩ := orth_entries_rat R horth
  have hcomb :
      ((R.1.1 : Rat) * a + R.1.2.1 * b + R.1.2.2 * c) *
        ((R.1.1 : Rat) * a + R.1.2.1 * b + R.1.2.2 * c) +
      ((R.2.1.1 : Rat) * a + R.2.1.2.1 * b + R.2.1.2.2 * c) *
        ((R.2.1.1 : Rat) * a + R.2.1.2.1 * b + R.2.1.2.2 * c) +
      ((R.2.2.1 : Rat) * a + R.2.2.2.1 * b + R.2.2.2.2 * c) *
        ((R.2.2.1 : Rat) * a + R.2.2.2.1 * b + R.2.2.2.2 * c) =
      ((R.1.1 : Rat) * R.1.1 + R.2.1.1 * R.2.1.1 + R.2.2.1 * R.2.2.1) * (a * a) +
      ((R.1.2.1 : Rat) * R.1.2.1 + R.2.1.2.1 * R.2.1.2.1 + R.2.2.2.1 * R.2.2.2.1) * (b * b) +
      ((R.1.2.2 : Rat) * R.1.2.2 + R.2.1.2.2 * R.2.1.2.2 + R.2.2.2.2 * R.2.2.2.2) * (c * c) +
      2 * ((R.1.1 : Rat) * R.1.2.1 + R.2.1.1 * R.2.1.2.1 + R.2.2.1 * R.2.2.2.1) * (a * b) +
      2 * ((R.1.1 : Rat) * R.1.2.2 + R.2.1.1 * R.2.1.2.2 + R.2.2.1 * R.2.2.2.2) * (a * c) +
      2 * ((R.1.2.1 : Rat) * R.1.2.2 + R.2.1.2.1 * R.2.1.2.2 + R.2.2.2.1 * R.2.2.2.2) * (b * c) := by
    grind
  rw [hcomb, h00, h11, h22, h01, h02, h12]; grind

-- -----------------------------------------------------------------------------
-- Public Theorems (Part XXVI)
-- -----------------------------------------------------------------------------

/-- (1) Exact determinant `+1`, integer orthogonality `Rᵀ R = I₃`, and exact
    wavenumber shell norm preservation `|R_g k|² = |k|²` for all 24 elements of `O24`. -/
theorem abc_o24_concrete_det_one_and_orthogonality (g : Fin 24) :
    det3 (o24Mat g) = 1 ∧
    matMul (matTranspose (o24Mat g)) (o24Mat g) = idMat3 ∧
    (∀ k : KVec, kNormSq (actK g k) = kNormSq k) := by
  have horth := o24Mat_orth_left g
  exact ⟨o24Mat_det_one g, horth, fun k => matMulVec_normSq_of_orth (o24Mat g) k horth⟩

/-- (2) Exact inverse law `actK (inv24 g) (actK g k) = k` and
    `actK g (actK (inv24 g) k) = k` (matching transpose `Rᵀ`), plus exact
    `O24`-closure of every Fourier ball `|k|² ≤ K²`. -/
theorem abc_o24_concrete_inverse_and_shell_closure :
    (∀ g : Fin 24, o24Mat (inv24 g) = matTranspose (o24Mat g)) ∧
    (∀ (g : Fin 24) (k : KVec),
      actK (inv24 g) (actK g k) = k ∧ actK g (actK (inv24 g) k) = k) ∧
    (∀ (g : Fin 24) (k : KVec) (K2 : Int),
      kNormSq k ≤ K2 → kNormSq (actK g k) ≤ K2) := by
  refine ⟨o24Mat_inv_eq_transpose, ?_, ?_⟩
  · intro g k
    constructor
    · simp only [actK, o24Mat_inv_eq_transpose g]
      exact matMulVec_transpose_cancel (o24Mat g) k (o24Mat_orth_left g)
    · have hinv : actK g (actK (inv24 g) k) = actK (inv24 (inv24 g)) (actK (inv24 g) k) := by
        rw [inv24_invol g]
      rw [hinv]
      simp only [actK, o24Mat_inv_eq_transpose (inv24 g)]
      exact matMulVec_transpose_cancel (o24Mat (inv24 g)) k (o24Mat_orth_left (inv24 g))
  · intro g k K2 hle
    simp only [actK]
    rw [matMulVec_normSq_of_orth (o24Mat g) k (o24Mat_orth_left g)]
    exact hle

/-- (3) Shell-1 orbit-stabilizer theorem (`|orbit(e₁)| = 6`, `|stab(e₁)| = 4`,
    `6 × 4 = 24`) and exact preservation of solenoidality (divergence-free condition)
    `k · w = 0 → (R_g k) · (R_g w) = 0` for all `g : Fin 24`, `k : KVec`, `w : C3`. -/
theorem abc_o24_shell1_orbit_and_solenoidality :
    (∀ (g : Fin 24) (k : KVec), kNormSq k = 1 → kNormSq (actK g k) = 1) ∧
    (∀ k ∈ shell1Vecs, ∃ g : Fin 24, actK g e1Vec = k) ∧
    (allFin24.filter (fun g => actK g e1Vec == e1Vec)).length = 4 ∧
    shell1Vecs.length * (allFin24.filter (fun g => actK g e1Vec == e1Vec)).length = 24 ∧
    (∀ (g : Fin 24) (k : KVec) (w : C3),
      kDotC3 k w = CRat.zero → kDotC3 (actK g k) (actC3 g w) = CRat.zero) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g k hk
    simp only [actK]
    rw [matMulVec_normSq_of_orth (o24Mat g) k (o24Mat_orth_left g)]
    exact hk
  · decide
  · decide
  · decide
  · intro g k w hdiv
    simp only [actK, actC3]
    rw [kDotC3_orth_invariant (o24Mat g) k w (o24Mat_orth_left g)]
    exact hdiv

/-- (4) Exact mode-by-mode amplitude isometry `|R_g w|² = |w|²` and Fourier
    dissipation isometry `|R_g k|² |R_g w|² = |k|² |w|²` for all `g : Fin 24`,
    `k : KVec`, `w : C3`. -/
theorem abc_o24_fourier_dissipation_isometry (g : Fin 24) (k : KVec) (w : C3) :
    c3NormSq (actC3 g w) = c3NormSq w ∧
    (kNormSq (actK g k) : Rat) * c3NormSq (actC3 g w) =
      (kNormSq k : Rat) * c3NormSq w := by
  have horth := o24Mat_orth_left g
  have hre := rat_quad_orth_invariant (o24Mat g) w.x.re w.y.re w.z.re horth
  have him := rat_quad_orth_invariant (o24Mat g) w.x.im w.y.im w.z.im horth
  have hamp : c3NormSq (actC3 g w) = c3NormSq w := by
    simp only [c3NormSq, C3.normSq, CRat.normSq, actC3, matMulC3]
    grind
  have hnorm : kNormSq (actK g k) = kNormSq k :=
    matMulVec_normSq_of_orth (o24Mat g) k horth
  exact ⟨hamp, by rw [hnorm, hamp]⟩

/-- (5) Bridge theorem combining the concrete `O24` lattice/field isometry (#1 & #4)
    with Part XXV's projected global steady uniqueness and discrete-time implicit-Euler
    Gronwall exponential energy decay for all `ν > mu22` (`Re < 1.616185`). -/
theorem abc_o24_concrete_action_projected_uniqueness_Re_lt_1616185
    (g : Fin 24) (k : KVec) (w : C3)
    (modes : List KVec) (v : KVec → C3) (nu : Rat)
    (c : O24ProjectedCert modes v)
    (hnu : mu22 < nu)
    (hRealV : ∀ q, v (kNeg q) = (v q).conj)
    (hDivV : ∀ q ∈ modes, kDotC3 q (v q) = CRat.zero)
    (hnonzero : ∀ q ∈ modes, (1 : Int) ≤ kNormSq q)
    (hSteady : nu * fourierDiss modes v + (trilinearAdvection modes v v v).re -
      c.B_S.eval v v ≤ 0)
    (vseq : Nat → KVec → C3) (dt : Rat)
    (cseq : ∀ n, O24ProjectedCert modes (vseq n))
    (hdt : (0 : Rat) < dt)
    (hRealSeq : ∀ n q, vseq n (kNeg q) = (vseq n q).conj)
    (hDivSeq : ∀ n, ∀ q ∈ modes, kDotC3 q (vseq n q) = CRat.zero)
    (hbal : ∀ n : Nat,
      fourierEnergy modes (vseq (n + 1)) - fourierEnergy modes (vseq n) ≤
        -2 * dt * (nu * fourierDiss modes (vseq (n + 1)) +
          (trilinearAdvection modes (vseq (n + 1)) (vseq (n + 1)) (vseq (n + 1))).re -
          (cseq (n + 1)).B_S.eval (vseq (n + 1)) (vseq (n + 1)))) :
    let rate : Rat := 2 * (nu - mu22)
    det3 (o24Mat g) = 1 ∧
    (kNormSq (actK g k) : Rat) * c3NormSq (actC3 g w) = (kNormSq k : Rat) * c3NormSq w ∧
    ((nu - mu22) * fourierEnergy modes v ≤ nu * fourierDiss modes v - c.B_S.eval v v ∧
     trilinearAdvection modes v v v = CRat.zero ∧
     fourierDiss modes v = 0 ∧
     fourierEnergy modes v = 0) ∧
    ((0 : Rat) < rate ∧
     ∀ n : Nat, (1 + rate * dt) ^ n * fourierEnergy modes (vseq n) ≤
       fourierEnergy modes (vseq 0)) := by
  have hdet := (abc_o24_concrete_det_one_and_orthogonality g).1
  have hiso := (abc_o24_fourier_dissipation_isometry g k w).2
  have huniq := abc_o24_projected_end_to_end_steady_uniqueness_Re_lt_1616185
    modes v nu c hnu hRealV hDivV hnonzero hSteady
  have hgron := abc_o24_projected_discrete_gronwall_decay_Re_lt_1616185
    modes vseq nu dt cseq hnu hdt hRealSeq hDivSeq hnonzero hbal
  exact ⟨hdet, hiso, huniq, hgron⟩

end M6Part26O24ConcreteLatticeAction

-- Axiom audits for all 5 new public theorems in Part XXVI
#print axioms M6Part26O24ConcreteLatticeAction.abc_o24_concrete_det_one_and_orthogonality
#print axioms M6Part26O24ConcreteLatticeAction.abc_o24_concrete_inverse_and_shell_closure
#print axioms M6Part26O24ConcreteLatticeAction.abc_o24_shell1_orbit_and_solenoidality
#print axioms M6Part26O24ConcreteLatticeAction.abc_o24_fourier_dissipation_isometry
#print axioms M6Part26O24ConcreteLatticeAction.abc_o24_concrete_action_projected_uniqueness_Re_lt_1616185

/-!
  Part XXVII (`namespace M6Part27O24ConcreteProjectorAverage`):
  Concrete `O24` Isotypic Projector Operators `P_ρ : (KVec → C3) → (KVec → C3)`
  with Exact Operator Idempotence, Pairwise Orthogonality, Partition of Unity,
  and Solenoidality Preservation on Forced T³ = [0, 2π]³.

  Closes Gap #1's concrete operator layer by reusing Part XVII's conjugacy class
  classifier (`o24ClassId`), Part XXIII's Fourier types (`KVec`, `C3`, `CRat`, `kDotC3`),
  Part XXV's irrep dimensions & characters (`O24Irrep`, `o24Dim`, `o24ChiClass`),
  and Part XXVI's concrete `O24` lattice/field action (`o24Mat`, `inv24`, `actK`,
  `actC3`, `actField`, `allFin24`) with zero duplication.

  Public theorems:
    1. `abc_o24_mul24_homomorphism_and_class_counts`
    2. `abc_o24_projField_preserves_solenoidality`
    3. `abc_o24_projField_partition_of_unity`
    4. `abc_o24_projField_idempotence_and_orthogonality`
    5. `abc_o24_concrete_projector_end_to_end_bridge`

  Scope / Honesty Boundary:
    All 5 theorems are exact integer/rational statements about the concrete `O24`
    group-averaging isotypic projector operators `projField ρ` on Fourier velocity
    fields `v : KVec → C3` and their bridge to Part XXVI's projected uniqueness and
    discrete Gronwall decay theorems for `Re < 1.616185`. They do NOT formalize the
    concrete Parseval inner-product sum `∑_k ⟨projField ρ v k, projField σ v k⟩ = 0`
    over an `O24`-invariant finite mode list `modes`, explicit extraction of `Vec12`
    `A2` coordinates from `projField 1 v`, infinite-dimensional `L²/H¹` completeness,
    Aubin–Lions compactness, or continuous-time differential Gronwall over `ℝ`.
-/

namespace M6Part27O24ConcreteProjectorAverage

open NS.SerrinSOSCertC
open NS.SerrinSOSCertC.M6Part17O24CharAndGramAudit
open NS.SerrinSOSCertC.M6Part23FourierEnergyBridge
open M6Part25O24ParsevalProjection
open M6Part26O24ConcreteLatticeAction

/-- Zero vector in `ℂ_ℚ³`. -/
def c3Zero : C3 := ⟨CRat.zero, CRat.zero, CRat.zero⟩

/-- Componentwise addition in `ℂ_ℚ³`. -/
def c3Add (u w : C3) : C3 :=
  ⟨CRat.add u.x w.x, CRat.add u.y w.y, CRat.add u.z w.z⟩

/-- Rational scalar multiplication in `ℂ_ℚ³`. -/
def c3Scale (a : Rat) (w : C3) : C3 :=
  ⟨⟨a * w.x.re, a * w.x.im⟩,
   ⟨a * w.y.re, a * w.y.im⟩,
   ⟨a * w.z.re, a * w.z.im⟩⟩

/-- Finite sum over all 24 elements of `O24` in `ℂ_ℚ³`. -/
def sumFin24 (f : Fin 24 → C3) : C3 :=
  allFin24.foldr (fun g acc => c3Add (f g) acc) c3Zero

/-- Finite sum over all 24 elements of `O24` in `Rat`. -/
def sumFin24Rat (f : Fin 24 → Rat) : Rat :=
  allFin24.foldr (fun g acc => f g + acc) 0

/-- Exact mapping from `Fin 5` to Part XXV's `O24Irrep` (`A1, A2, E, T1, T2`). -/
def irrepOfFin (ρ : Fin 5) : O24Irrep :=
  match ρ.val with
  | 0 => .A1
  | 1 => .A2
  | 2 => .E
  | 3 => .T1
  | _ => .T2

/-- Dimension `d_ρ` indexed by `Fin 5`, reusing Part XXV's `o24Dim`. -/
def o24DimFin (ρ : Fin 5) : Nat :=
  o24Dim (irrepOfFin ρ)

/-- Exact rational character value `χ_ρ(C)` indexed by `Fin 5`, reusing Part XXV's `o24ChiClass`. -/
def o24Char (ρ c : Fin 5) : Rat :=
  (o24ChiClass (irrepOfFin ρ) c.val : Rat)

/-- Exact conjugacy class index `classOf24 : Fin 24 → Fin 5`, reusing Part XVII's `o24ClassId`. -/
def classOf24 (g : Fin 24) : Fin 5 :=
  match o24ClassId (o24Mat g) with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨3, by decide⟩
  | _ => ⟨4, by decide⟩

/-- Exact group multiplication table `mul24 : Fin 24 → Fin 24 → Fin 24` matching `o24Mat` product. -/
def mul24 (g h : Fin 24) : Fin 24 :=
  match g.val with
  |  0 => match h.val with | 0 => ⟨3, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨1, by decide⟩ | 3 => ⟨0, by decide⟩ | 4 => ⟨7, by decide⟩ | 5 => ⟨6, by decide⟩ | 6 => ⟨5, by decide⟩ | 7 => ⟨4, by decide⟩ | 8 => ⟨11, by decide⟩ | 9 => ⟨10, by decide⟩ | 10 => ⟨9, by decide⟩ | 11 => ⟨8, by decide⟩ | 12 => ⟨15, by decide⟩ | 13 => ⟨14, by decide⟩ | 14 => ⟨13, by decide⟩ | 15 => ⟨12, by decide⟩ | 16 => ⟨19, by decide⟩ | 17 => ⟨18, by decide⟩ | 18 => ⟨17, by decide⟩ | 19 => ⟨16, by decide⟩ | 20 => ⟨23, by decide⟩ | 21 => ⟨22, by decide⟩ | 22 => ⟨21, by decide⟩ | 23 => ⟨20, by decide⟩ | _ => ⟨0, by decide⟩
  |  1 => match h.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 4 => ⟨6, by decide⟩ | 5 => ⟨7, by decide⟩ | 6 => ⟨4, by decide⟩ | 7 => ⟨5, by decide⟩ | 8 => ⟨10, by decide⟩ | 9 => ⟨11, by decide⟩ | 10 => ⟨8, by decide⟩ | 11 => ⟨9, by decide⟩ | 12 => ⟨14, by decide⟩ | 13 => ⟨15, by decide⟩ | 14 => ⟨12, by decide⟩ | 15 => ⟨13, by decide⟩ | 16 => ⟨18, by decide⟩ | 17 => ⟨19, by decide⟩ | 18 => ⟨16, by decide⟩ | 19 => ⟨17, by decide⟩ | 20 => ⟨22, by decide⟩ | 21 => ⟨23, by decide⟩ | 22 => ⟨20, by decide⟩ | 23 => ⟨21, by decide⟩ | _ => ⟨0, by decide⟩
  |  2 => match h.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨3, by decide⟩ | 3 => ⟨2, by decide⟩ | 4 => ⟨5, by decide⟩ | 5 => ⟨4, by decide⟩ | 6 => ⟨7, by decide⟩ | 7 => ⟨6, by decide⟩ | 8 => ⟨9, by decide⟩ | 9 => ⟨8, by decide⟩ | 10 => ⟨11, by decide⟩ | 11 => ⟨10, by decide⟩ | 12 => ⟨13, by decide⟩ | 13 => ⟨12, by decide⟩ | 14 => ⟨15, by decide⟩ | 15 => ⟨14, by decide⟩ | 16 => ⟨17, by decide⟩ | 17 => ⟨16, by decide⟩ | 18 => ⟨19, by decide⟩ | 19 => ⟨18, by decide⟩ | 20 => ⟨21, by decide⟩ | 21 => ⟨20, by decide⟩ | 22 => ⟨23, by decide⟩ | 23 => ⟨22, by decide⟩ | _ => ⟨0, by decide⟩
  |  3 => match h.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | 3 => ⟨3, by decide⟩ | 4 => ⟨4, by decide⟩ | 5 => ⟨5, by decide⟩ | 6 => ⟨6, by decide⟩ | 7 => ⟨7, by decide⟩ | 8 => ⟨8, by decide⟩ | 9 => ⟨9, by decide⟩ | 10 => ⟨10, by decide⟩ | 11 => ⟨11, by decide⟩ | 12 => ⟨12, by decide⟩ | 13 => ⟨13, by decide⟩ | 14 => ⟨14, by decide⟩ | 15 => ⟨15, by decide⟩ | 16 => ⟨16, by decide⟩ | 17 => ⟨17, by decide⟩ | 18 => ⟨18, by decide⟩ | 19 => ⟨19, by decide⟩ | 20 => ⟨20, by decide⟩ | 21 => ⟨21, by decide⟩ | 22 => ⟨22, by decide⟩ | 23 => ⟨23, by decide⟩ | _ => ⟨0, by decide⟩
  |  4 => match h.val with | 0 => ⟨6, by decide⟩ | 1 => ⟨7, by decide⟩ | 2 => ⟨5, by decide⟩ | 3 => ⟨4, by decide⟩ | 4 => ⟨3, by decide⟩ | 5 => ⟨2, by decide⟩ | 6 => ⟨0, by decide⟩ | 7 => ⟨1, by decide⟩ | 8 => ⟨15, by decide⟩ | 9 => ⟨14, by decide⟩ | 10 => ⟨12, by decide⟩ | 11 => ⟨13, by decide⟩ | 12 => ⟨10, by decide⟩ | 13 => ⟨11, by decide⟩ | 14 => ⟨9, by decide⟩ | 15 => ⟨8, by decide⟩ | 16 => ⟨22, by decide⟩ | 17 => ⟨23, by decide⟩ | 18 => ⟨21, by decide⟩ | 19 => ⟨20, by decide⟩ | 20 => ⟨19, by decide⟩ | 21 => ⟨18, by decide⟩ | 22 => ⟨16, by decide⟩ | 23 => ⟨17, by decide⟩ | _ => ⟨0, by decide⟩
  |  5 => match h.val with | 0 => ⟨7, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨4, by decide⟩ | 3 => ⟨5, by decide⟩ | 4 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩ | 6 => ⟨1, by decide⟩ | 7 => ⟨0, by decide⟩ | 8 => ⟨14, by decide⟩ | 9 => ⟨15, by decide⟩ | 10 => ⟨13, by decide⟩ | 11 => ⟨12, by decide⟩ | 12 => ⟨11, by decide⟩ | 13 => ⟨10, by decide⟩ | 14 => ⟨8, by decide⟩ | 15 => ⟨9, by decide⟩ | 16 => ⟨23, by decide⟩ | 17 => ⟨22, by decide⟩ | 18 => ⟨20, by decide⟩ | 19 => ⟨21, by decide⟩ | 20 => ⟨18, by decide⟩ | 21 => ⟨19, by decide⟩ | 22 => ⟨17, by decide⟩ | 23 => ⟨16, by decide⟩ | _ => ⟨0, by decide⟩
  |  6 => match h.val with | 0 => ⟨4, by decide⟩ | 1 => ⟨5, by decide⟩ | 2 => ⟨7, by decide⟩ | 3 => ⟨6, by decide⟩ | 4 => ⟨1, by decide⟩ | 5 => ⟨0, by decide⟩ | 6 => ⟨2, by decide⟩ | 7 => ⟨3, by decide⟩ | 8 => ⟨13, by decide⟩ | 9 => ⟨12, by decide⟩ | 10 => ⟨14, by decide⟩ | 11 => ⟨15, by decide⟩ | 12 => ⟨8, by decide⟩ | 13 => ⟨9, by decide⟩ | 14 => ⟨11, by decide⟩ | 15 => ⟨10, by decide⟩ | 16 => ⟨20, by decide⟩ | 17 => ⟨21, by decide⟩ | 18 => ⟨23, by decide⟩ | 19 => ⟨22, by decide⟩ | 20 => ⟨17, by decide⟩ | 21 => ⟨16, by decide⟩ | 22 => ⟨18, by decide⟩ | 23 => ⟨19, by decide⟩ | _ => ⟨0, by decide⟩
  |  7 => match h.val with | 0 => ⟨5, by decide⟩ | 1 => ⟨4, by decide⟩ | 2 => ⟨6, by decide⟩ | 3 => ⟨7, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨3, by decide⟩ | 7 => ⟨2, by decide⟩ | 8 => ⟨12, by decide⟩ | 9 => ⟨13, by decide⟩ | 10 => ⟨15, by decide⟩ | 11 => ⟨14, by decide⟩ | 12 => ⟨9, by decide⟩ | 13 => ⟨8, by decide⟩ | 14 => ⟨10, by decide⟩ | 15 => ⟨11, by decide⟩ | 16 => ⟨21, by decide⟩ | 17 => ⟨20, by decide⟩ | 18 => ⟨22, by decide⟩ | 19 => ⟨23, by decide⟩ | 20 => ⟨16, by decide⟩ | 21 => ⟨17, by decide⟩ | 22 => ⟨19, by decide⟩ | 23 => ⟨18, by decide⟩ | _ => ⟨0, by decide⟩
  |  8 => match h.val with | 0 => ⟨11, by decide⟩ | 1 => ⟨9, by decide⟩ | 2 => ⟨10, by decide⟩ | 3 => ⟨8, by decide⟩ | 4 => ⟨19, by decide⟩ | 5 => ⟨17, by decide⟩ | 6 => ⟨18, by decide⟩ | 7 => ⟨16, by decide⟩ | 8 => ⟨3, by decide⟩ | 9 => ⟨1, by decide⟩ | 10 => ⟨2, by decide⟩ | 11 => ⟨0, by decide⟩ | 12 => ⟨23, by decide⟩ | 13 => ⟨21, by decide⟩ | 14 => ⟨22, by decide⟩ | 15 => ⟨20, by decide⟩ | 16 => ⟨7, by decide⟩ | 17 => ⟨5, by decide⟩ | 18 => ⟨6, by decide⟩ | 19 => ⟨4, by decide⟩ | 20 => ⟨15, by decide⟩ | 21 => ⟨13, by decide⟩ | 22 => ⟨14, by decide⟩ | 23 => ⟨12, by decide⟩ | _ => ⟨0, by decide⟩
  |  9 => match h.val with | 0 => ⟨10, by decide⟩ | 1 => ⟨8, by decide⟩ | 2 => ⟨11, by decide⟩ | 3 => ⟨9, by decide⟩ | 4 => ⟨18, by decide⟩ | 5 => ⟨16, by decide⟩ | 6 => ⟨19, by decide⟩ | 7 => ⟨17, by decide⟩ | 8 => ⟨2, by decide⟩ | 9 => ⟨0, by decide⟩ | 10 => ⟨3, by decide⟩ | 11 => ⟨1, by decide⟩ | 12 => ⟨22, by decide⟩ | 13 => ⟨20, by decide⟩ | 14 => ⟨23, by decide⟩ | 15 => ⟨21, by decide⟩ | 16 => ⟨6, by decide⟩ | 17 => ⟨4, by decide⟩ | 18 => ⟨7, by decide⟩ | 19 => ⟨5, by decide⟩ | 20 => ⟨14, by decide⟩ | 21 => ⟨12, by decide⟩ | 22 => ⟨15, by decide⟩ | 23 => ⟨13, by decide⟩ | _ => ⟨0, by decide⟩
  | 10 => match h.val with | 0 => ⟨9, by decide⟩ | 1 => ⟨11, by decide⟩ | 2 => ⟨8, by decide⟩ | 3 => ⟨10, by decide⟩ | 4 => ⟨17, by decide⟩ | 5 => ⟨19, by decide⟩ | 6 => ⟨16, by decide⟩ | 7 => ⟨18, by decide⟩ | 8 => ⟨1, by decide⟩ | 9 => ⟨3, by decide⟩ | 10 => ⟨0, by decide⟩ | 11 => ⟨2, by decide⟩ | 12 => ⟨21, by decide⟩ | 13 => ⟨23, by decide⟩ | 14 => ⟨20, by decide⟩ | 15 => ⟨22, by decide⟩ | 16 => ⟨5, by decide⟩ | 17 => ⟨7, by decide⟩ | 18 => ⟨4, by decide⟩ | 19 => ⟨6, by decide⟩ | 20 => ⟨13, by decide⟩ | 21 => ⟨15, by decide⟩ | 22 => ⟨12, by decide⟩ | 23 => ⟨14, by decide⟩ | _ => ⟨0, by decide⟩
  | 11 => match h.val with | 0 => ⟨8, by decide⟩ | 1 => ⟨10, by decide⟩ | 2 => ⟨9, by decide⟩ | 3 => ⟨11, by decide⟩ | 4 => ⟨16, by decide⟩ | 5 => ⟨18, by decide⟩ | 6 => ⟨17, by decide⟩ | 7 => ⟨19, by decide⟩ | 8 => ⟨0, by decide⟩ | 9 => ⟨2, by decide⟩ | 10 => ⟨1, by decide⟩ | 11 => ⟨3, by decide⟩ | 12 => ⟨20, by decide⟩ | 13 => ⟨22, by decide⟩ | 14 => ⟨21, by decide⟩ | 15 => ⟨23, by decide⟩ | 16 => ⟨4, by decide⟩ | 17 => ⟨6, by decide⟩ | 18 => ⟨5, by decide⟩ | 19 => ⟨7, by decide⟩ | 20 => ⟨12, by decide⟩ | 21 => ⟨14, by decide⟩ | 22 => ⟨13, by decide⟩ | 23 => ⟨15, by decide⟩ | _ => ⟨0, by decide⟩
  | 12 => match h.val with | 0 => ⟨14, by decide⟩ | 1 => ⟨13, by decide⟩ | 2 => ⟨15, by decide⟩ | 3 => ⟨12, by decide⟩ | 4 => ⟨23, by decide⟩ | 5 => ⟨20, by decide⟩ | 6 => ⟨22, by decide⟩ | 7 => ⟨21, by decide⟩ | 8 => ⟨7, by decide⟩ | 9 => ⟨4, by decide⟩ | 10 => ⟨6, by decide⟩ | 11 => ⟨5, by decide⟩ | 12 => ⟨18, by decide⟩ | 13 => ⟨17, by decide⟩ | 14 => ⟨19, by decide⟩ | 15 => ⟨16, by decide⟩ | 16 => ⟨2, by decide⟩ | 17 => ⟨1, by decide⟩ | 18 => ⟨3, by decide⟩ | 19 => ⟨0, by decide⟩ | 20 => ⟨11, by decide⟩ | 21 => ⟨8, by decide⟩ | 22 => ⟨10, by decide⟩ | 23 => ⟨9, by decide⟩ | _ => ⟨0, by decide⟩
  | 13 => match h.val with | 0 => ⟨15, by decide⟩ | 1 => ⟨12, by decide⟩ | 2 => ⟨14, by decide⟩ | 3 => ⟨13, by decide⟩ | 4 => ⟨22, by decide⟩ | 5 => ⟨21, by decide⟩ | 6 => ⟨23, by decide⟩ | 7 => ⟨20, by decide⟩ | 8 => ⟨6, by decide⟩ | 9 => ⟨5, by decide⟩ | 10 => ⟨7, by decide⟩ | 11 => ⟨4, by decide⟩ | 12 => ⟨19, by decide⟩ | 13 => ⟨16, by decide⟩ | 14 => ⟨18, by decide⟩ | 15 => ⟨17, by decide⟩ | 16 => ⟨3, by decide⟩ | 17 => ⟨0, by decide⟩ | 18 => ⟨2, by decide⟩ | 19 => ⟨1, by decide⟩ | 20 => ⟨10, by decide⟩ | 21 => ⟨9, by decide⟩ | 22 => ⟨11, by decide⟩ | 23 => ⟨8, by decide⟩ | _ => ⟨0, by decide⟩
  | 14 => match h.val with | 0 => ⟨12, by decide⟩ | 1 => ⟨15, by decide⟩ | 2 => ⟨13, by decide⟩ | 3 => ⟨14, by decide⟩ | 4 => ⟨21, by decide⟩ | 5 => ⟨22, by decide⟩ | 6 => ⟨20, by decide⟩ | 7 => ⟨23, by decide⟩ | 8 => ⟨5, by decide⟩ | 9 => ⟨6, by decide⟩ | 10 => ⟨4, by decide⟩ | 11 => ⟨7, by decide⟩ | 12 => ⟨16, by decide⟩ | 13 => ⟨19, by decide⟩ | 14 => ⟨17, by decide⟩ | 15 => ⟨18, by decide⟩ | 16 => ⟨0, by decide⟩ | 17 => ⟨3, by decide⟩ | 18 => ⟨1, by decide⟩ | 19 => ⟨2, by decide⟩ | 20 => ⟨9, by decide⟩ | 21 => ⟨10, by decide⟩ | 22 => ⟨8, by decide⟩ | 23 => ⟨11, by decide⟩ | _ => ⟨0, by decide⟩
  | 15 => match h.val with | 0 => ⟨13, by decide⟩ | 1 => ⟨14, by decide⟩ | 2 => ⟨12, by decide⟩ | 3 => ⟨15, by decide⟩ | 4 => ⟨20, by decide⟩ | 5 => ⟨23, by decide⟩ | 6 => ⟨21, by decide⟩ | 7 => ⟨22, by decide⟩ | 8 => ⟨4, by decide⟩ | 9 => ⟨7, by decide⟩ | 10 => ⟨5, by decide⟩ | 11 => ⟨6, by decide⟩ | 12 => ⟨17, by decide⟩ | 13 => ⟨18, by decide⟩ | 14 => ⟨16, by decide⟩ | 15 => ⟨19, by decide⟩ | 16 => ⟨1, by decide⟩ | 17 => ⟨2, by decide⟩ | 18 => ⟨0, by decide⟩ | 19 => ⟨3, by decide⟩ | 20 => ⟨8, by decide⟩ | 21 => ⟨11, by decide⟩ | 22 => ⟨9, by decide⟩ | 23 => ⟨10, by decide⟩ | _ => ⟨0, by decide⟩
  | 16 => match h.val with | 0 => ⟨17, by decide⟩ | 1 => ⟨19, by decide⟩ | 2 => ⟨18, by decide⟩ | 3 => ⟨16, by decide⟩ | 4 => ⟨11, by decide⟩ | 5 => ⟨9, by decide⟩ | 6 => ⟨8, by decide⟩ | 7 => ⟨10, by decide⟩ | 8 => ⟨23, by decide⟩ | 9 => ⟨21, by decide⟩ | 10 => ⟨20, by decide⟩ | 11 => ⟨22, by decide⟩ | 12 => ⟨1, by decide⟩ | 13 => ⟨3, by decide⟩ | 14 => ⟨2, by decide⟩ | 15 => ⟨0, by decide⟩ | 16 => ⟨13, by decide⟩ | 17 => ⟨15, by decide⟩ | 18 => ⟨14, by decide⟩ | 19 => ⟨12, by decide⟩ | 20 => ⟨7, by decide⟩ | 21 => ⟨5, by decide⟩ | 22 => ⟨4, by decide⟩ | 23 => ⟨6, by decide⟩ | _ => ⟨0, by decide⟩
  | 17 => match h.val with | 0 => ⟨16, by decide⟩ | 1 => ⟨18, by decide⟩ | 2 => ⟨19, by decide⟩ | 3 => ⟨17, by decide⟩ | 4 => ⟨10, by decide⟩ | 5 => ⟨8, by decide⟩ | 6 => ⟨9, by decide⟩ | 7 => ⟨11, by decide⟩ | 8 => ⟨22, by decide⟩ | 9 => ⟨20, by decide⟩ | 10 => ⟨21, by decide⟩ | 11 => ⟨23, by decide⟩ | 12 => ⟨0, by decide⟩ | 13 => ⟨2, by decide⟩ | 14 => ⟨3, by decide⟩ | 15 => ⟨1, by decide⟩ | 16 => ⟨12, by decide⟩ | 17 => ⟨14, by decide⟩ | 18 => ⟨15, by decide⟩ | 19 => ⟨13, by decide⟩ | 20 => ⟨6, by decide⟩ | 21 => ⟨4, by decide⟩ | 22 => ⟨5, by decide⟩ | 23 => ⟨7, by decide⟩ | _ => ⟨0, by decide⟩
  | 18 => match h.val with | 0 => ⟨19, by decide⟩ | 1 => ⟨17, by decide⟩ | 2 => ⟨16, by decide⟩ | 3 => ⟨18, by decide⟩ | 4 => ⟨9, by decide⟩ | 5 => ⟨11, by decide⟩ | 6 => ⟨10, by decide⟩ | 7 => ⟨8, by decide⟩ | 8 => ⟨21, by decide⟩ | 9 => ⟨23, by decide⟩ | 10 => ⟨22, by decide⟩ | 11 => ⟨20, by decide⟩ | 12 => ⟨3, by decide⟩ | 13 => ⟨1, by decide⟩ | 14 => ⟨0, by decide⟩ | 15 => ⟨2, by decide⟩ | 16 => ⟨15, by decide⟩ | 17 => ⟨13, by decide⟩ | 18 => ⟨12, by decide⟩ | 19 => ⟨14, by decide⟩ | 20 => ⟨5, by decide⟩ | 21 => ⟨7, by decide⟩ | 22 => ⟨6, by decide⟩ | 23 => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩
  | 19 => match h.val with | 0 => ⟨18, by decide⟩ | 1 => ⟨16, by decide⟩ | 2 => ⟨17, by decide⟩ | 3 => ⟨19, by decide⟩ | 4 => ⟨8, by decide⟩ | 5 => ⟨10, by decide⟩ | 6 => ⟨11, by decide⟩ | 7 => ⟨9, by decide⟩ | 8 => ⟨20, by decide⟩ | 9 => ⟨22, by decide⟩ | 10 => ⟨23, by decide⟩ | 11 => ⟨21, by decide⟩ | 12 => ⟨2, by decide⟩ | 13 => ⟨0, by decide⟩ | 14 => ⟨1, by decide⟩ | 15 => ⟨3, by decide⟩ | 16 => ⟨14, by decide⟩ | 17 => ⟨12, by decide⟩ | 18 => ⟨13, by decide⟩ | 19 => ⟨15, by decide⟩ | 20 => ⟨4, by decide⟩ | 21 => ⟨6, by decide⟩ | 22 => ⟨7, by decide⟩ | 23 => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩
  | 20 => match h.val with | 0 => ⟨21, by decide⟩ | 1 => ⟨22, by decide⟩ | 2 => ⟨23, by decide⟩ | 3 => ⟨20, by decide⟩ | 4 => ⟨15, by decide⟩ | 5 => ⟨12, by decide⟩ | 6 => ⟨13, by decide⟩ | 7 => ⟨14, by decide⟩ | 8 => ⟨19, by decide⟩ | 9 => ⟨16, by decide⟩ | 10 => ⟨17, by decide⟩ | 11 => ⟨18, by decide⟩ | 12 => ⟨5, by decide⟩ | 13 => ⟨6, by decide⟩ | 14 => ⟨7, by decide⟩ | 15 => ⟨4, by decide⟩ | 16 => ⟨9, by decide⟩ | 17 => ⟨10, by decide⟩ | 18 => ⟨11, by decide⟩ | 19 => ⟨8, by decide⟩ | 20 => ⟨3, by decide⟩ | 21 => ⟨0, by decide⟩ | 22 => ⟨1, by decide⟩ | 23 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
  | 21 => match h.val with | 0 => ⟨20, by decide⟩ | 1 => ⟨23, by decide⟩ | 2 => ⟨22, by decide⟩ | 3 => ⟨21, by decide⟩ | 4 => ⟨14, by decide⟩ | 5 => ⟨13, by decide⟩ | 6 => ⟨12, by decide⟩ | 7 => ⟨15, by decide⟩ | 8 => ⟨18, by decide⟩ | 9 => ⟨17, by decide⟩ | 10 => ⟨16, by decide⟩ | 11 => ⟨19, by decide⟩ | 12 => ⟨4, by decide⟩ | 13 => ⟨7, by decide⟩ | 14 => ⟨6, by decide⟩ | 15 => ⟨5, by decide⟩ | 16 => ⟨8, by decide⟩ | 17 => ⟨11, by decide⟩ | 18 => ⟨10, by decide⟩ | 19 => ⟨9, by decide⟩ | 20 => ⟨2, by decide⟩ | 21 => ⟨1, by decide⟩ | 22 => ⟨0, by decide⟩ | 23 => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
  | 22 => match h.val with | 0 => ⟨23, by decide⟩ | 1 => ⟨20, by decide⟩ | 2 => ⟨21, by decide⟩ | 3 => ⟨22, by decide⟩ | 4 => ⟨13, by decide⟩ | 5 => ⟨14, by decide⟩ | 6 => ⟨15, by decide⟩ | 7 => ⟨12, by decide⟩ | 8 => ⟨17, by decide⟩ | 9 => ⟨18, by decide⟩ | 10 => ⟨19, by decide⟩ | 11 => ⟨16, by decide⟩ | 12 => ⟨7, by decide⟩ | 13 => ⟨4, by decide⟩ | 14 => ⟨5, by decide⟩ | 15 => ⟨6, by decide⟩ | 16 => ⟨11, by decide⟩ | 17 => ⟨8, by decide⟩ | 18 => ⟨9, by decide⟩ | 19 => ⟨10, by decide⟩ | 20 => ⟨1, by decide⟩ | 21 => ⟨2, by decide⟩ | 22 => ⟨3, by decide⟩ | 23 => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
  | 23 => match h.val with | 0 => ⟨22, by decide⟩ | 1 => ⟨21, by decide⟩ | 2 => ⟨20, by decide⟩ | 3 => ⟨23, by decide⟩ | 4 => ⟨12, by decide⟩ | 5 => ⟨15, by decide⟩ | 6 => ⟨14, by decide⟩ | 7 => ⟨13, by decide⟩ | 8 => ⟨16, by decide⟩ | 9 => ⟨19, by decide⟩ | 10 => ⟨18, by decide⟩ | 11 => ⟨17, by decide⟩ | 12 => ⟨6, by decide⟩ | 13 => ⟨5, by decide⟩ | 14 => ⟨4, by decide⟩ | 15 => ⟨7, by decide⟩ | 16 => ⟨10, by decide⟩ | 17 => ⟨9, by decide⟩ | 18 => ⟨8, by decide⟩ | 19 => ⟨11, by decide⟩ | 20 => ⟨0, by decide⟩ | 21 => ⟨3, by decide⟩ | 22 => ⟨2, by decide⟩ | 23 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
  | _ => ⟨0, by decide⟩

/-- Concrete `O24` isotypic central-idempotent projector operator on Fourier velocity fields:
    `(P_ρ v)(k) = (d_ρ / 24) ∑_{g ∈ O24} χ_ρ(classOf24 g) (g · v)(k)`. -/
def projField (ρ : Fin 5) (v : KVec → C3) (k : KVec) : C3 :=
  c3Scale ((o24DimFin ρ : Rat) / 24)
    (sumFin24 (fun g => c3Scale (o24Char ρ (classOf24 g)) (actField g v k)))

-- -----------------------------------------------------------------------------
-- Internal algebraic & finite-check helpers
-- -----------------------------------------------------------------------------

private theorem mem_allFin24 (g : Fin 24) : g ∈ allFin24 := by
  simp [allFin24]

private theorem o24Mat_mul24 (g h : Fin 24) :
    o24Mat (mul24 g h) = matMul (o24Mat g) (o24Mat h) := by
  have hall : (allFin24.all fun a => allFin24.all fun b =>
      o24Mat (mul24 a b) == matMul (o24Mat a) (o24Mat b)) = true := by decide
  rw [List.all_eq_true] at hall
  have hg := hall g (mem_allFin24 g)
  rw [List.all_eq_true] at hg
  exact eq_of_beq (hg h (mem_allFin24 h))

private theorem inv24_mul24_left (g : Fin 24) : mul24 (inv24 g) g = ⟨3, by decide⟩ := by
  have hall : (allFin24.all fun a => mul24 (inv24 a) a == ⟨3, by decide⟩) = true := by decide
  rw [List.all_eq_true] at hall
  exact eq_of_beq (hall g (mem_allFin24 g))

private theorem mul24_assoc (a b c : Fin 24) :
    mul24 (mul24 a b) c = mul24 a (mul24 b c) := by
  have hall : (allFin24.all fun x => allFin24.all fun y => allFin24.all fun z =>
      mul24 (mul24 x y) z == mul24 x (mul24 y z)) = true := by decide
  rw [List.all_eq_true] at hall
  have hx := hall a (mem_allFin24 a)
  rw [List.all_eq_true] at hx
  have hy := hx b (mem_allFin24 b)
  rw [List.all_eq_true] at hy
  exact eq_of_beq (hy c (mem_allFin24 c))

private theorem inv24_mul24_antihom (g h : Fin 24) :
    inv24 (mul24 g h) = mul24 (inv24 h) (inv24 g) := by
  have hall : (allFin24.all fun a => allFin24.all fun b =>
      inv24 (mul24 a b) == mul24 (inv24 b) (inv24 a)) = true := by decide
  rw [List.all_eq_true] at hall
  have hg := hall g (mem_allFin24 g)
  rw [List.all_eq_true] at hg
  exact eq_of_beq (hg h (mem_allFin24 h))

private theorem c3Add_zero (u : C3) : c3Add u c3Zero = u := by
  cases u with | mk x y z =>
  cases x; cases y; cases z
  simp only [c3Add, c3Zero, CRat.add, CRat.zero, C3.mk.injEq, CRat.mk.injEq]
  exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem c3Zero_add (u : C3) : c3Add c3Zero u = u := by
  cases u with | mk x y z =>
  cases x; cases y; cases z
  simp only [c3Add, c3Zero, CRat.add, CRat.zero, C3.mk.injEq, CRat.mk.injEq]
  exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem c3Add_comm (u w : C3) : c3Add u w = c3Add w u := by
  cases u with | mk ux uy uz =>
  cases w with | mk wx wy wz =>
  cases ux; cases uy; cases uz; cases wx; cases wy; cases wz
  simp only [c3Add, CRat.add, C3.mk.injEq, CRat.mk.injEq]
  exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem c3Add_assoc (u v w : C3) :
    c3Add (c3Add u v) w = c3Add u (c3Add v w) := by
  cases u with | mk ux uy uz =>
  cases v with | mk vx vy vz =>
  cases w with | mk wx wy wz =>
  cases ux; cases uy; cases uz; cases vx; cases vy; cases vz; cases wx; cases wy; cases wz
  simp only [c3Add, CRat.add, C3.mk.injEq, CRat.mk.injEq]
  exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem c3Add_left_comm (u v w : C3) :
    c3Add u (c3Add v w) = c3Add v (c3Add u w) := by
  rw [← c3Add_assoc, c3Add_comm u v, c3Add_assoc]

private theorem c3Scale_zero (w : C3) : c3Scale 0 w = c3Zero := by
  cases w with | mk x y z =>
  cases x; cases y; cases z
  simp only [c3Scale, c3Zero, CRat.zero, C3.mk.injEq, CRat.mk.injEq]
  exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem c3Scale_one (w : C3) : c3Scale 1 w = w := by
  cases w with | mk x y z =>
  cases x; cases y; cases z
  simp only [c3Scale, C3.mk.injEq, CRat.mk.injEq]
  exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem c3Scale_c3Zero (a : Rat) : c3Scale a c3Zero = c3Zero := by
  simp only [c3Scale, c3Zero, CRat.zero, C3.mk.injEq, CRat.mk.injEq]
  exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem c3Scale_add (a : Rat) (u w : C3) :
    c3Scale a (c3Add u w) = c3Add (c3Scale a u) (c3Scale a w) := by
  cases u with | mk ux uy uz =>
  cases w with | mk wx wy wz =>
  cases ux; cases uy; cases uz; cases wx; cases wy; cases wz
  simp only [c3Scale, c3Add, CRat.add, C3.mk.injEq, CRat.mk.injEq]
  exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem c3Scale_add_left (a b : Rat) (w : C3) :
    c3Scale (a + b) w = c3Add (c3Scale a w) (c3Scale b w) := by
  cases w with | mk x y z =>
  cases x; cases y; cases z
  simp only [c3Scale, c3Add, CRat.add, C3.mk.injEq, CRat.mk.injEq]
  exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem c3Scale_mul (a b : Rat) (w : C3) :
    c3Scale a (c3Scale b w) = c3Scale (a * b) w := by
  cases w with | mk x y z =>
  cases x; cases y; cases z
  simp only [c3Scale, C3.mk.injEq, CRat.mk.injEq]
  exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem matMulVec_mul (A B : Mat3) (k : KVec) :
    matMulVec A (matMulVec B k) = matMulVec (matMul A B) k := by
  rcases A with ⟨⟨a00, a01, a02⟩, ⟨a10, a11, a12⟩, ⟨a20, a21, a22⟩⟩
  rcases B with ⟨⟨b00, b01, b02⟩, ⟨b10, b11, b12⟩, ⟨b20, b21, b22⟩⟩
  rcases k with ⟨k0, k1, k2⟩
  simp only [matMulVec, matMul, matTranspose, dot3, Prod.mk.injEq]
  exact ⟨by grind, by grind, by grind⟩

private theorem matMulC3_mul (A B : Mat3) (w : C3) :
    matMulC3 A (matMulC3 B w) = matMulC3 (matMul A B) w := by
  rcases A with ⟨⟨a00, a01, a02⟩, ⟨a10, a11, a12⟩, ⟨a20, a21, a22⟩⟩
  rcases B with ⟨⟨b00, b01, b02⟩, ⟨b10, b11, b12⟩, ⟨b20, b21, b22⟩⟩
  cases w with | mk x y z =>
  cases x; cases y; cases z
  simp only [matMulC3, matMul, matTranspose, dot3, C3.mk.injEq, CRat.mk.injEq]
  push_cast
  exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem matMulC3_add (R : Mat3) (u w : C3) :
    matMulC3 R (c3Add u w) = c3Add (matMulC3 R u) (matMulC3 R w) := by
  cases u with | mk ux uy uz =>
  cases w with | mk wx wy wz =>
  cases ux; cases uy; cases uz; cases wx; cases wy; cases wz
  simp only [matMulC3, c3Add, CRat.add, C3.mk.injEq, CRat.mk.injEq]
  exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem matMulC3_zero (R : Mat3) : matMulC3 R c3Zero = c3Zero := by
  simp only [matMulC3, c3Zero, CRat.zero, C3.mk.injEq, CRat.mk.injEq]
  exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem matMulC3_scale (R : Mat3) (a : Rat) (w : C3) :
    matMulC3 R (c3Scale a w) = c3Scale a (matMulC3 R w) := by
  cases w with | mk x y z =>
  cases x; cases y; cases z
  simp only [matMulC3, c3Scale, C3.mk.injEq, CRat.mk.injEq]
  exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem actField_mul24 (g h : Fin 24) (v : KVec → C3) (k : KVec) :
    actField g (actField h v) k = actField (mul24 g h) v k := by
  simp only [actField, actC3, actK]
  rw [matMulC3_mul, ← o24Mat_mul24 g h]
  congr 1
  congr 1
  rw [matMulVec_mul, ← o24Mat_mul24 (inv24 h) (inv24 g), ← inv24_mul24_antihom g h]

private theorem actField_id (v : KVec → C3) (k : KVec) :
    actField ⟨3, by decide⟩ v k = v k := by
  have hmat : o24Mat ⟨3, by decide⟩ = idMat3 := by decide
  have hinv : inv24 ⟨3, by decide⟩ = ⟨3, by decide⟩ := by decide
  have hk : matMulVec idMat3 k = k := by
    rcases k with ⟨k0, k1, k2⟩
    simp only [matMulVec, idMat3, dot3, Prod.mk.injEq]
    exact ⟨by grind, by grind, by grind⟩
  have hv : ∀ w : C3, matMulC3 idMat3 w = w := by
    intro w
    cases w with | mk x y z =>
    cases x; cases y; cases z
    simp only [matMulC3, idMat3, C3.mk.injEq, CRat.mk.injEq]
    push_cast
    exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩
  simp only [actField, actC3, actK, hinv, hmat, hk]
  exact hv (v k)

private theorem kDotC3_zero (k : KVec) : kDotC3 k c3Zero = CRat.zero := by
  simp only [kDotC3, c3Zero, CRat.add, CRat.mul, CRat.zero, CRat.mk.injEq]
  exact ⟨by grind, by grind⟩

private theorem kDotC3_add (k : KVec) (u w : C3) :
    kDotC3 k (c3Add u w) = CRat.add (kDotC3 k u) (kDotC3 k w) := by
  cases u with | mk ux uy uz =>
  cases w with | mk wx wy wz =>
  cases ux; cases uy; cases uz; cases wx; cases wy; cases wz
  simp only [kDotC3, c3Add, CRat.add, CRat.mul, CRat.mk.injEq]
  exact ⟨by grind, by grind⟩

private theorem kDotC3_scale (k : KVec) (a : Rat) (w : C3) :
    kDotC3 k (c3Scale a w) = ⟨a * (kDotC3 k w).re, a * (kDotC3 k w).im⟩ := by
  cases w with | mk x y z =>
  cases x; cases y; cases z
  simp only [kDotC3, c3Scale, CRat.add, CRat.mul, CRat.mk.injEq]
  exact ⟨by grind, by grind⟩

private theorem kDotC3_actField_zero (g : Fin 24) (v : KVec → C3) (k : KVec)
    (hdiv : ∀ q, kDotC3 q (v q) = CRat.zero) :
    kDotC3 k (actField g v k) = CRat.zero := by
  have hsol := (abc_o24_shell1_orbit_and_solenoidality).2.2.2.2
    g (actK (inv24 g) k) (v (actK (inv24 g) k)) (hdiv (actK (inv24 g) k))
  have hcancel := (abc_o24_concrete_inverse_and_shell_closure).2.1 g k
  rw [hcancel.2] at hsol
  exact hsol

-- Finite sum helpers for `foldr c3Add c3Zero`
private theorem foldr_c3Add_zero {α : Type} (xs : List α) :
    xs.foldr (fun _ acc => c3Add c3Zero acc) c3Zero = c3Zero := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp only [List.foldr_cons]; rw [ih, c3Zero_add]

private theorem foldr_c3Add_add {α : Type} (xs : List α) (f g : α → C3) :
    xs.foldr (fun x acc => c3Add (c3Add (f x) (g x)) acc) c3Zero =
    c3Add (xs.foldr (fun x acc => c3Add (f x) acc) c3Zero)
          (xs.foldr (fun x acc => c3Add (g x) acc) c3Zero) := by
  induction xs with
  | nil => simp [c3Add_zero]
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [ih]
    rw [c3Add_assoc, c3Add_assoc]
    congr 1
    exact c3Add_left_comm (g x) _ _

private theorem foldr_c3Add_scale {α : Type} (xs : List α) (a : Rat) (f : α → C3) :
    c3Scale a (xs.foldr (fun x acc => c3Add (f x) acc) c3Zero) =
    xs.foldr (fun x acc => c3Add (c3Scale a (f x)) acc) c3Zero := by
  induction xs with
  | nil => simp [c3Scale_c3Zero]
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [c3Scale_add, ih]

private theorem foldr_c3Add_scale_pull_right {α : Type} (xs : List α) (f : α → Rat) (w : C3) :
    xs.foldr (fun x acc => c3Add (c3Scale (f x) w) acc) c3Zero =
    c3Scale (xs.foldr (fun x acc => f x + acc) 0) w := by
  induction xs with
  | nil => simp [c3Scale_zero]
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [ih, c3Scale_add_left]

private theorem foldr_c3Add_matMul {α : Type} (xs : List α) (R : Mat3) (f : α → C3) :
    matMulC3 R (xs.foldr (fun x acc => c3Add (f x) acc) c3Zero) =
    xs.foldr (fun x acc => c3Add (matMulC3 R (f x)) acc) c3Zero := by
  induction xs with
  | nil => simp [matMulC3_zero]
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [matMulC3_add, ih]

private theorem foldr_c3Add_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → C3) :
    xs.foldr (fun x acc => c3Add (ys.foldr (fun y bcc => c3Add (f x y) bcc) c3Zero) acc) c3Zero =
    ys.foldr (fun y bcc => c3Add (xs.foldr (fun x acc => c3Add (f x y) acc) c3Zero) bcc) c3Zero := by
  induction xs with
  | nil =>
    simp only [List.foldr_nil]
    symm
    exact foldr_c3Add_zero ys
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [ih]
    symm
    exact foldr_c3Add_add ys (fun y => f x y)
      (fun y => xs.foldr (fun x' acc => c3Add (f x' y) acc) c3Zero)

private theorem foldr_c3Add_perm {xs ys : List (Fin 24)} (h : xs.Perm ys) (f : Fin 24 → C3) :
    xs.foldr (fun x acc => c3Add (f x) acc) c3Zero =
    ys.foldr (fun x acc => c3Add (f x) acc) c3Zero := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons, ih]
  | swap x y l => simp only [List.foldr_cons]; exact c3Add_left_comm (f y) (f x) _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem foldr_c3Add_map {α β : Type} (xs : List α) (φ : α → β) (f : β → C3) :
    xs.foldr (fun x acc => c3Add (f (φ x)) acc) c3Zero =
    (xs.map φ).foldr (fun y acc => c3Add (f y) acc) c3Zero := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons, List.map_cons, ih]

private theorem allFin24_map_mul24_perm (g : Fin 24) :
    (allFin24.map (mul24 g)).Perm allFin24 := by
  rw [List.perm_iff_count]
  intro a
  revert g a
  decide

private theorem sumFin24_reindex_left (g : Fin 24) (f : Fin 24 → C3) :
    sumFin24 (fun h => f (mul24 g h)) = sumFin24 f := by
  simp only [sumFin24]
  rw [foldr_c3Add_map allFin24 (mul24 g) f]
  exact foldr_c3Add_perm (allFin24_map_mul24_perm g) f

private theorem sumFin24_eq_single_id (f : Fin 24 → C3)
    (hzero : ∀ g : Fin 24, g ≠ ⟨3, by decide⟩ → f g = c3Zero) :
    sumFin24 f = f ⟨3, by decide⟩ := by
  have hmem : (⟨3, by decide⟩ : Fin 24) ∈ allFin24 := by decide
  have hfold : ∀ (xs : List (Fin 24)),
      xs.Nodup →
      (∀ x ∈ xs, x ≠ ⟨3, by decide⟩ → f x = c3Zero) →
      xs.foldr (fun x acc => c3Add (f x) acc) c3Zero =
        if (⟨3, by decide⟩ : Fin 24) ∈ xs then f ⟨3, by decide⟩ else c3Zero := by
    intro xs hnd hz
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.foldr_cons]
      rw [ih hnd.2 (fun y hy => hz y (by simp [hy]))]
      by_cases hx : x = ⟨3, by decide⟩
      · subst hx
        have hnot : (⟨3, by decide⟩ : Fin 24) ∉ xs := hnd.1
        rw [ite_eq_right hnot, c3Add_zero, ite_eq_left (List.mem_cons_self ..)]
      · have hfx : f x = c3Zero := hz x (by simp) hx
        rw [hfx, c3Zero_add]
        have hmem_iff : ((⟨3, by decide⟩ : Fin 24) ∈ x :: xs) ↔ ((⟨3, by decide⟩ : Fin 24) ∈ xs) :=
          ⟨fun h => (List.mem_cons.mp h).resolve_left (Ne.symm hx), List.mem_cons_of_mem x⟩
        simp only [hmem_iff]
  have hnd : allFin24.Nodup := by decide
  simp only [sumFin24]
  rw [hfold allFin24 hnd (fun x _ hx => hzero x hx), ite_eq_left hmem]

-- Exact character orthogonality & convolution identities (kernel-decided)
private theorem char_partition_sum_eq (g : Fin 24) :
    ((o24DimFin ⟨0, by decide⟩ : Rat) / 24) * o24Char ⟨0, by decide⟩ (classOf24 g) +
    ((o24DimFin ⟨1, by decide⟩ : Rat) / 24) * o24Char ⟨1, by decide⟩ (classOf24 g) +
    ((o24DimFin ⟨2, by decide⟩ : Rat) / 24) * o24Char ⟨2, by decide⟩ (classOf24 g) +
    ((o24DimFin ⟨3, by decide⟩ : Rat) / 24) * o24Char ⟨3, by decide⟩ (classOf24 g) +
    ((o24DimFin ⟨4, by decide⟩ : Rat) / 24) * o24Char ⟨4, by decide⟩ (classOf24 g) =
      if g = ⟨3, by decide⟩ then 1 else 0 := by
  have hint :
      (o24DimFin 0 : Int) * o24ChiClass (irrepOfFin 0) (classOf24 g).val +
      (o24DimFin 1 : Int) * o24ChiClass (irrepOfFin 1) (classOf24 g).val +
      (o24DimFin 2 : Int) * o24ChiClass (irrepOfFin 2) (classOf24 g).val +
      (o24DimFin 3 : Int) * o24ChiClass (irrepOfFin 3) (classOf24 g).val +
      (o24DimFin 4 : Int) * o24ChiClass (irrepOfFin 4) (classOf24 g).val =
        if g = ⟨3, by decide⟩ then 24 else 0 := by
    revert g; decide
  simp only [o24Char]
  by_cases hg : g = ⟨3, by decide⟩
  · rw [ite_eq_left hg] at hint ⊢
    have hq : (((o24DimFin 0 : Int) * o24ChiClass (irrepOfFin 0) (classOf24 g).val +
        (o24DimFin 1 : Int) * o24ChiClass (irrepOfFin 1) (classOf24 g).val +
        (o24DimFin 2 : Int) * o24ChiClass (irrepOfFin 2) (classOf24 g).val +
        (o24DimFin 3 : Int) * o24ChiClass (irrepOfFin 3) (classOf24 g).val +
        (o24DimFin 4 : Int) * o24ChiClass (irrepOfFin 4) (classOf24 g).val : Int) : Rat) = 24 := by
      exact_mod_cast hint
    push_cast at hq
    grind
  · rw [ite_eq_right hg] at hint ⊢
    have hq : (((o24DimFin 0 : Int) * o24ChiClass (irrepOfFin 0) (classOf24 g).val +
        (o24DimFin 1 : Int) * o24ChiClass (irrepOfFin 1) (classOf24 g).val +
        (o24DimFin 2 : Int) * o24ChiClass (irrepOfFin 2) (classOf24 g).val +
        (o24DimFin 3 : Int) * o24ChiClass (irrepOfFin 3) (classOf24 g).val +
        (o24DimFin 4 : Int) * o24ChiClass (irrepOfFin 4) (classOf24 g).val : Int) : Rat) = 0 := by
      exact_mod_cast hint
    push_cast at hq
    grind

private theorem char_conv_int (ρ σ : Fin 5) (m : Fin 24) :
    allFin24.foldr (fun g acc =>
      o24ChiClass (irrepOfFin ρ) (classOf24 g).val *
      o24ChiClass (irrepOfFin σ) (classOf24 (mul24 (inv24 g) m)).val + acc) 0 =
    if ρ = σ then (24 / (o24DimFin ρ : Int)) * o24ChiClass (irrepOfFin ρ) (classOf24 m).val
    else 0 := by
  revert ρ σ m; decide

private theorem foldr_int_cast_rat {α : Type} (xs : List α) (f : α → Int) :
    ((xs.foldr (fun x acc => f x + acc) 0 : Int) : Rat) =
    xs.foldr (fun x acc => (f x : Rat) + acc) 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons]; push_cast; rw [ih]

private theorem char_conv_rat (ρ σ : Fin 5) (m : Fin 24) :
    ((o24DimFin ρ : Rat) / 24) * ((o24DimFin σ : Rat) / 24) *
      sumFin24Rat (fun g => o24Char ρ (classOf24 g) * o24Char σ (classOf24 (mul24 (inv24 g) m))) =
    if ρ = σ then ((o24DimFin ρ : Rat) / 24) * o24Char ρ (classOf24 m) else 0 := by
  have hint := char_conv_int ρ σ m
  have hcast :
      sumFin24Rat (fun g => o24Char ρ (classOf24 g) * o24Char σ (classOf24 (mul24 (inv24 g) m))) =
      ((allFin24.foldr (fun g acc =>
        o24ChiClass (irrepOfFin ρ) (classOf24 g).val *
        o24ChiClass (irrepOfFin σ) (classOf24 (mul24 (inv24 g) m)).val + acc) 0 : Int) : Rat) := by
    rw [foldr_int_cast_rat]
    simp only [sumFin24Rat, o24Char]
    congr 1; funext g acc
    push_cast; rfl
  rw [hcast, hint]
  by_cases hρσ : ρ = σ
  · subst hρσ
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hdim : o24DimFin ρ = 1 ∨ o24DimFin ρ = 2 ∨ o24DimFin ρ = 3 := by
      have h : (List.finRange 5).all (fun r => o24DimFin r == 1 || o24DimFin r == 2 || o24DimFin r == 3) = true := by
        decide
      rw [List.all_eq_true] at h
      have hr := h ρ (by simp [List.mem_finRange])
      simp only [Bool.or_eq_true, beq_iff_eq] at hr
      grind
    rcases hdim with h1 | h2 | h3
    · rw [h1]; simp only [o24Char]; grind
    · rw [h2]; simp only [o24Char]; grind
    · rw [h3]; simp only [o24Char]; grind
  · rw [ite_eq_right hρσ, ite_eq_right hρσ]
    simp

-- -----------------------------------------------------------------------------
-- Public Theorems (Part XXVII)
-- -----------------------------------------------------------------------------

/-- (1) Exact `O24` group multiplication homomorphism (`o24Mat (mul24 g h) = matMul (o24Mat g) (o24Mat h)`),
    induced left group action on Fourier velocity fields (`actField g (actField h v) k = actField (mul24 g h) v k`),
    and exact conjugacy class counts `(1, 8, 3, 6, 6)` matching Parts XVII and XXV. -/
theorem abc_o24_mul24_homomorphism_and_class_counts :
    (∀ g h : Fin 24, o24Mat (mul24 g h) = matMul (o24Mat g) (o24Mat h)) ∧
    (∀ (g h : Fin 24) (v : KVec → C3) (k : KVec),
      actField g (actField h v) k = actField (mul24 g h) v k) ∧
    ((allFin24.filter (fun g => classOf24 g == ⟨0, by decide⟩)).length = 1 ∧
     (allFin24.filter (fun g => classOf24 g == ⟨1, by decide⟩)).length = 8 ∧
     (allFin24.filter (fun g => classOf24 g == ⟨2, by decide⟩)).length = 3 ∧
     (allFin24.filter (fun g => classOf24 g == ⟨3, by decide⟩)).length = 6 ∧
     (allFin24.filter (fun g => classOf24 g == ⟨4, by decide⟩)).length = 6) := by
  exact ⟨o24Mat_mul24, actField_mul24, by decide, by decide, by decide, by decide, by decide⟩

/-- (2) Exact preservation of solenoidality (divergence-free condition) under all 5
    concrete `O24` isotypic projectors `projField ρ`. -/
theorem abc_o24_projField_preserves_solenoidality
    (v : KVec → C3) (hdiv : ∀ k : KVec, kDotC3 k (v k) = CRat.zero) :
    ∀ (ρ : Fin 5) (k : KVec), kDotC3 k (projField ρ v k) = CRat.zero := by
  intro ρ k
  simp only [projField]
  rw [kDotC3_scale]
  have hsum :
      kDotC3 k (sumFin24 (fun g => c3Scale (o24Char ρ (classOf24 g)) (actField g v k))) = CRat.zero := by
    have hfold : ∀ (xs : List (Fin 24)),
        kDotC3 k (xs.foldr (fun g acc => c3Add (c3Scale (o24Char ρ (classOf24 g)) (actField g v k)) acc) c3Zero) =
          CRat.zero := by
      intro xs
      induction xs with
      | nil => exact kDotC3_zero k
      | cons g gs ih =>
        simp only [List.foldr_cons]
        rw [kDotC3_add, kDotC3_scale, kDotC3_actField_zero g v k hdiv, ih]
        simp only [CRat.add, CRat.zero, CRat.mk.injEq]
        exact ⟨by grind, by grind⟩
    exact hfold allFin24
  rw [hsum]
  simp only [CRat.zero, CRat.mk.injEq]
  exact ⟨by grind, by grind⟩

/-- (3) Exact pointwise partition of unity for ANY Fourier velocity field `v : KVec → C3`
    and wavevector `k : KVec`: `P_0 v + P_1 v + P_2 v + P_3 v + P_4 v = v`. -/
theorem abc_o24_projField_partition_of_unity (v : KVec → C3) (k : KVec) :
    c3Add (c3Add (c3Add (c3Add (projField ⟨0, by decide⟩ v k)
                               (projField ⟨1, by decide⟩ v k))
                        (projField ⟨2, by decide⟩ v k))
                 (projField ⟨3, by decide⟩ v k))
          (projField ⟨4, by decide⟩ v k) = v k := by
  have hpull : ∀ (ρ : Fin 5),
      projField ρ v k =
      sumFin24 (fun g => c3Scale (((o24DimFin ρ : Rat) / 24) * o24Char ρ (classOf24 g)) (actField g v k)) := by
    intro ρ
    simp only [projField, sumFin24]
    rw [foldr_c3Add_scale]
    congr 1; funext g acc
    rw [c3Scale_mul]
  rw [hpull ⟨0, by decide⟩, hpull ⟨1, by decide⟩, hpull ⟨2, by decide⟩,
      hpull ⟨3, by decide⟩, hpull ⟨4, by decide⟩]
  simp only [sumFin24]
  rw [← foldr_c3Add_add, ← foldr_c3Add_add, ← foldr_c3Add_add, ← foldr_c3Add_add]
  have hmerge :
      allFin24.foldr (fun g acc =>
        c3Add (c3Add (c3Add (c3Add (c3Add
          (c3Scale (((o24DimFin ⟨0, by decide⟩ : Rat) / 24) * o24Char ⟨0, by decide⟩ (classOf24 g)) (actField g v k))
          (c3Scale (((o24DimFin ⟨1, by decide⟩ : Rat) / 24) * o24Char ⟨1, by decide⟩ (classOf24 g)) (actField g v k)))
          (c3Scale (((o24DimFin ⟨2, by decide⟩ : Rat) / 24) * o24Char ⟨2, by decide⟩ (classOf24 g)) (actField g v k)))
          (c3Scale (((o24DimFin ⟨3, by decide⟩ : Rat) / 24) * o24Char ⟨3, by decide⟩ (classOf24 g)) (actField g v k)))
          (c3Scale (((o24DimFin ⟨4, by decide⟩ : Rat) / 24) * o24Char ⟨4, by decide⟩ (classOf24 g)) (actField g v k))) acc) c3Zero =
      sumFin24 (fun g => c3Scale (if g = ⟨3, by decide⟩ then 1 else 0) (actField g v k)) := by
    simp only [sumFin24]
    congr 1; funext g acc
    rw [← c3Scale_add_left, ← c3Scale_add_left, ← c3Scale_add_left, ← c3Scale_add_left,
        char_partition_sum_eq g]
  rw [hmerge]
  rw [sumFin24_eq_single_id _ (fun g hg => by rw [ite_eq_right hg, c3Scale_zero])]
  rw [ite_eq_left rfl, c3Scale_one, actField_id]

/-- (4) Exact operator idempotence and pairwise orthogonality on ANY Fourier velocity field
    `v : KVec → C3` and wavevector `k : KVec`:
    `projField ρ (projField σ v) k = if ρ = σ then projField ρ v k else c3Zero`. -/
theorem abc_o24_projField_idempotence_and_orthogonality
    (ρ σ : Fin 5) (v : KVec → C3) (k : KVec) :
    projField ρ (projField σ v) k =
      if ρ = σ then projField ρ v k else c3Zero := by
  have hact_proj : ∀ g : Fin 24,
      actField g (projField σ v) k =
      c3Scale ((o24DimFin σ : Rat) / 24)
        (sumFin24 (fun h => c3Scale (o24Char σ (classOf24 h)) (actField (mul24 g h) v k))) := by
    intro g
    simp only [actField, actC3, projField, sumFin24]
    rw [matMulC3_scale, foldr_c3Add_matMul]
    congr 1; congr 1; funext h acc
    rw [matMulC3_scale]
    congr 1; congr 1
    simp only [actK]
    rw [matMulC3_mul, ← o24Mat_mul24 g h]
    congr 1; congr 1
    rw [matMulVec_mul, ← o24Mat_mul24 (inv24 h) (inv24 g), ← inv24_mul24_antihom g h]
  have hlhs :
      projField ρ (projField σ v) k =
      c3Scale (((o24DimFin ρ : Rat) / 24) * ((o24DimFin σ : Rat) / 24))
        (sumFin24 (fun g => sumFin24 (fun h =>
          c3Scale (o24Char ρ (classOf24 g) * o24Char σ (classOf24 h)) (actField (mul24 g h) v k)))) := by
    simp only [projField]
    have hsub :
        sumFin24 (fun g => c3Scale (o24Char ρ (classOf24 g)) (actField g (projField σ v) k)) =
        c3Scale ((o24DimFin σ : Rat) / 24)
          (sumFin24 (fun g => sumFin24 (fun h =>
            c3Scale (o24Char ρ (classOf24 g) * o24Char σ (classOf24 h)) (actField (mul24 g h) v k)))) := by
      simp only [sumFin24]
      rw [foldr_c3Add_scale]
      congr 1; funext g acc
      rw [hact_proj g, c3Scale_mul]
      have hcomm : o24Char ρ (classOf24 g) * ((o24DimFin σ : Rat) / 24) =
                   ((o24DimFin σ : Rat) / 24) * o24Char ρ (classOf24 g) := by grind
      rw [hcomm, ← c3Scale_mul]
      congr 1; congr 1
      simp only [sumFin24]
      rw [foldr_c3Add_scale]
      congr 1; funext h bcc
      rw [c3Scale_mul]
    rw [hsub, c3Scale_mul]
  rw [hlhs]
  have hreindex :
      sumFin24 (fun g => sumFin24 (fun h =>
        c3Scale (o24Char ρ (classOf24 g) * o24Char σ (classOf24 h)) (actField (mul24 g h) v k))) =
      sumFin24 (fun g => sumFin24 (fun m =>
        c3Scale (o24Char ρ (classOf24 g) * o24Char σ (classOf24 (mul24 (inv24 g) m))) (actField m v k))) := by
    congr 1; funext g
    have h := sumFin24_reindex_left g (fun m =>
      c3Scale (o24Char ρ (classOf24 g) * o24Char σ (classOf24 (mul24 (inv24 g) m))) (actField m v k))
    rw [← h]
    congr 1; funext h'
    rw [← mul24_assoc, inv24_mul24_left]
    have hid : mul24 ⟨3, by decide⟩ h' = h' := by decide +revert
    rw [hid]
  rw [hreindex]
  simp only [sumFin24]
  rw [foldr_c3Add_swap]
  rw [foldr_c3Add_scale]
  by_cases hρσ : ρ = σ
  · subst hρσ
    rw [ite_eq_left rfl]
    simp only [projField, sumFin24]
    rw [foldr_c3Add_scale]
    congr 1; funext m acc
    rw [foldr_c3Add_scale_pull_right, c3Scale_mul, c3Scale_mul]
    have hconv := char_conv_rat ρ ρ m
    rw [ite_eq_left rfl] at hconv
    simp only [sumFin24Rat] at hconv
    rw [hconv]
  · rw [ite_eq_right hρσ]
    have hzero :
        allFin24.foldr (fun m acc =>
          c3Add (c3Scale (((o24DimFin ρ : Rat) / 24) * ((o24DimFin σ : Rat) / 24))
            (allFin24.foldr (fun g bcc =>
              c3Add (c3Scale (o24Char ρ (classOf24 g) * o24Char σ (classOf24 (mul24 (inv24 g) m)))
                (actField m v k)) bcc) c3Zero)) acc) c3Zero =
        allFin24.foldr (fun _ acc => c3Add c3Zero acc) c3Zero := by
      congr 1; funext m acc
      rw [foldr_c3Add_scale_pull_right, c3Scale_mul]
      have hconv := char_conv_rat ρ σ m
      rw [ite_eq_right hρσ] at hconv
      simp only [sumFin24Rat] at hconv
      rw [hconv, c3Scale_zero]
    rw [hzero, foldr_c3Add_zero]

/-- (5) End-to-end bridge combining the concrete `O24` projector algebra (#2–#4)
    with Part XXVI's `abc_o24_concrete_action_projected_uniqueness_Re_lt_1616185`
    for any `ν > mu22` (`Re < 1.616185`). -/
theorem abc_o24_concrete_projector_end_to_end_bridge
    (g : Fin 24) (k : KVec) (w : C3)
    (ρ σ : Fin 5)
    (modes : List KVec) (v : KVec → C3) (nu : Rat)
    (c : O24ProjectedCert modes v)
    (hnu : mu22 < nu)
    (hRealV : ∀ q, v (kNeg q) = (v q).conj)
    (hDivAll : ∀ q, kDotC3 q (v q) = CRat.zero)
    (hnonzero : ∀ q ∈ modes, (1 : Int) ≤ kNormSq q)
    (hSteady : nu * fourierDiss modes v + (trilinearAdvection modes v v v).re -
      c.B_S.eval v v ≤ 0)
    (vseq : Nat → KVec → C3) (dt : Rat)
    (cseq : ∀ n, O24ProjectedCert modes (vseq n))
    (hdt : (0 : Rat) < dt)
    (hRealSeq : ∀ n q, vseq n (kNeg q) = (vseq n q).conj)
    (hDivSeq : ∀ n, ∀ q ∈ modes, kDotC3 q (vseq n q) = CRat.zero)
    (hbal : ∀ n : Nat,
      fourierEnergy modes (vseq (n + 1)) - fourierEnergy modes (vseq n) ≤
        -2 * dt * (nu * fourierDiss modes (vseq (n + 1)) +
          (trilinearAdvection modes (vseq (n + 1)) (vseq (n + 1)) (vseq (n + 1))).re -
          (cseq (n + 1)).B_S.eval (vseq (n + 1)) (vseq (n + 1)))) :
    let rate : Rat := 2 * (nu - mu22)
    (kDotC3 k (projField ρ v k) = CRat.zero) ∧
    (c3Add (c3Add (c3Add (c3Add (projField ⟨0, by decide⟩ v k)
                                (projField ⟨1, by decide⟩ v k))
                         (projField ⟨2, by decide⟩ v k))
                  (projField ⟨3, by decide⟩ v k))
           (projField ⟨4, by decide⟩ v k) = v k) ∧
    (projField ρ (projField σ v) k = if ρ = σ then projField ρ v k else c3Zero) ∧
    det3 (o24Mat g) = 1 ∧
    (kNormSq (actK g k) : Rat) * c3NormSq (actC3 g w) = (kNormSq k : Rat) * c3NormSq w ∧
    ((nu - mu22) * fourierEnergy modes v ≤ nu * fourierDiss modes v - c.B_S.eval v v ∧
     trilinearAdvection modes v v v = CRat.zero ∧
     fourierDiss modes v = 0 ∧
     fourierEnergy modes v = 0) ∧
    ((0 : Rat) < rate ∧
     ∀ n : Nat, (1 + rate * dt) ^ n * fourierEnergy modes (vseq n) ≤
       fourierEnergy modes (vseq 0)) := by
  have hsol := abc_o24_projField_preserves_solenoidality v hDivAll ρ k
  have hpou := abc_o24_projField_partition_of_unity v k
  have hido := abc_o24_projField_idempotence_and_orthogonality ρ σ v k
  have h26 := abc_o24_concrete_action_projected_uniqueness_Re_lt_1616185
    g k w modes v nu c hnu hRealV (fun q _ => hDivAll q) hnonzero hSteady
    vseq dt cseq hdt hRealSeq hDivSeq hbal
  exact ⟨hsol, hpou, hido, h26.1, h26.2.1, h26.2.2.1, h26.2.2.2⟩

end M6Part27O24ConcreteProjectorAverage

-- Axiom audits for all 5 new public theorems in Part XXVII
#print axioms M6Part27O24ConcreteProjectorAverage.abc_o24_mul24_homomorphism_and_class_counts
#print axioms M6Part27O24ConcreteProjectorAverage.abc_o24_projField_preserves_solenoidality
#print axioms M6Part27O24ConcreteProjectorAverage.abc_o24_projField_partition_of_unity
#print axioms M6Part27O24ConcreteProjectorAverage.abc_o24_projField_idempotence_and_orthogonality
#print axioms M6Part27O24ConcreteProjectorAverage.abc_o24_concrete_projector_end_to_end_bridge

/-
  Part XXVIII (`namespace M6Part28O24ConcreteParsevalAndA2`):
  Concrete Finite-Mode `O24` Parseval Inner-Product Orthogonality,
  Energy & Dissipation Decomposition, and End-to-End Bridge.

  Closes Gap #1 on any `O24`-invariant finite mode list `modes : List KVec`:
  1. Concrete real inner product `c3RealInner` on `C3` (with `c3RealInner a a = c3NormSq a`),
     finite-mode inner product `modeInner`, wavenumber-weighted dissipation inner product
     `modeDissInner`, `modeEnergy`, and `modeDiss`.
  2. `abc_o24_actC3_and_modeInner_isometry`: exact isometry of `actC3` and `actField`
     for both `modeInner` and `modeDissInner`.
  3. `abc_o24_projField_self_adjoint_and_orthogonal`: exact self-adjointness and
     pairwise orthogonality of all 5 concrete `O24` isotypic projectors `projField ρ`
     with respect to both `modeInner` and `modeDissInner`.
  4. `abc_o24_concrete_parseval_energy_and_dissipation`: exact Parseval decomposition
     of `modeEnergy` and `modeDiss` into the 5 `O24` isotypic channels `0..4`.
  5. `abc_o24_concrete_parseval_uniqueness_Re_lt_1616185`: end-to-end bridge combining
     #2–#4 with Part XXVII's `abc_o24_concrete_projector_end_to_end_bridge` for any
     `ν > mu22` (`Re < 1.616185`).

  Honest Scope Note:
  - What remains open beyond this part: explicit `Vec12` `A2` coordinate extraction
    from `projField 1 u`, infinite-dimensional `L²/H¹` completeness, Aubin–Lions
    compactness, and continuous-time differential Gronwall over `ℝ`.
-/

namespace M6Part28O24ConcreteParsevalAndA2

open NS.SerrinSOSCertC
open NS.SerrinSOSCertC.M6Part23FourierEnergyBridge
open M6Part25O24ParsevalProjection
open M6Part26O24ConcreteLatticeAction
open M6Part27O24ConcreteProjectorAverage

/-- Concrete real inner product on `C3 = ℂ_ℚ³`:
    `Re⟨a, b⟩ = ∑_{i ∈ {x,y,z}} (a_i.re · b_i.re + a_i.im · b_i.im)`. -/
def c3RealInner (a b : C3) : Rat :=
  a.x.re * b.x.re + a.x.im * b.x.im +
  a.y.re * b.y.re + a.y.im * b.y.im +
  a.z.re * b.z.re + a.z.im * b.z.im

/-- Finite-mode real `L²` inner product over a mode list `modes : List KVec`. -/
def modeInner (modes : List KVec) (u v : KVec → C3) : Rat :=
  modes.foldr (fun k acc => c3RealInner (u k) (v k) + acc) 0

/-- Finite-mode wavenumber-weighted (`|k|²`) dissipation (`H¹`) inner product. -/
def modeDissInner (modes : List KVec) (u v : KVec → C3) : Rat :=
  modes.foldr (fun k acc => (kNormSq k : Rat) * c3RealInner (u k) (v k) + acc) 0

/-- Finite-mode energy `E(u) = ⟨u, u⟩`. -/
def modeEnergy (modes : List KVec) (u : KVec → C3) : Rat :=
  modeInner modes u u

/-- Finite-mode dissipation `D(u) = ⟨u, u⟩_{|k|²}`. -/
def modeDiss (modes : List KVec) (u : KVec → C3) : Rat :=
  modeDissInner modes u u

-- -----------------------------------------------------------------------------
-- Internal weighted inner product & algebraic helpers
-- -----------------------------------------------------------------------------

private def modeWeightedInner (w : KVec → Rat) (modes : List KVec) (u v : KVec → C3) : Rat :=
  modes.foldr (fun k acc => w k * c3RealInner (u k) (v k) + acc) 0

private theorem modeInner_eq_weighted (modes : List KVec) (u v : KVec → C3) :
    modeInner modes u v = modeWeightedInner (fun _ => 1) modes u v := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeInner, modeWeightedInner, List.foldr_cons] at ih ⊢
    rw [ih]
    grind

private theorem modeDissInner_eq_weighted (modes : List KVec) (u v : KVec → C3) :
    modeDissInner modes u v = modeWeightedInner (fun k => (kNormSq k : Rat)) modes u v := rfl

private theorem c3RealInner_self (a : C3) : c3RealInner a a = c3NormSq a := by
  simp only [c3RealInner, c3NormSq, C3.normSq, CRat.normSq]
  grind

private theorem c3RealInner_zero_left (b : C3) : c3RealInner c3Zero b = 0 := by
  simp only [c3RealInner, c3Zero, CRat.zero]
  grind

private theorem c3RealInner_zero_right (a : C3) : c3RealInner a c3Zero = 0 := by
  simp only [c3RealInner, c3Zero, CRat.zero]
  grind

private theorem c3RealInner_add_left (a1 a2 b : C3) :
    c3RealInner (c3Add a1 a2) b = c3RealInner a1 b + c3RealInner a2 b := by
  simp only [c3RealInner, c3Add, CRat.add]
  grind

private theorem c3RealInner_add_right (a b1 b2 : C3) :
    c3RealInner a (c3Add b1 b2) = c3RealInner a b1 + c3RealInner a b2 := by
  simp only [c3RealInner, c3Add, CRat.add]
  grind

private theorem c3RealInner_scale_left (s : Rat) (a b : C3) :
    c3RealInner (c3Scale s a) b = s * c3RealInner a b := by
  simp only [c3RealInner, c3Scale]
  grind

private theorem c3RealInner_scale_right (s : Rat) (a b : C3) :
    c3RealInner a (c3Scale s b) = s * c3RealInner a b := by
  simp only [c3RealInner, c3Scale]
  grind

private theorem c3RealInner_sumFin24_left (f : Fin 24 → C3) (b : C3) :
    c3RealInner (sumFin24 f) b = sumFin24Rat (fun g => c3RealInner (f g) b) := by
  have hfold : ∀ (xs : List (Fin 24)),
      c3RealInner (xs.foldr (fun g acc => c3Add (f g) acc) c3Zero) b =
      xs.foldr (fun g acc => c3RealInner (f g) b + acc) 0 := by
    intro xs
    induction xs with
    | nil => exact c3RealInner_zero_left b
    | cons g gs ih =>
      simp only [List.foldr_cons]
      rw [c3RealInner_add_left, ih]
  exact hfold allFin24

private theorem c3RealInner_sumFin24_right (a : C3) (f : Fin 24 → C3) :
    c3RealInner a (sumFin24 f) = sumFin24Rat (fun g => c3RealInner a (f g)) := by
  have hfold : ∀ (xs : List (Fin 24)),
      c3RealInner a (xs.foldr (fun g acc => c3Add (f g) acc) c3Zero) =
      xs.foldr (fun g acc => c3RealInner a (f g) + acc) 0 := by
    intro xs
    induction xs with
    | nil => exact c3RealInner_zero_right a
    | cons g gs ih =>
      simp only [List.foldr_cons]
      rw [c3RealInner_add_right, ih]
  exact hfold allFin24

-- Orthogonal matrix entries over Rat (via public Part XXVI theorem)
private theorem orth_entries_rat_g (g : Fin 24) :
    let R := o24Mat g
    (R.1.1 : Rat) * R.1.1 + (R.2.1.1 : Rat) * R.2.1.1 + (R.2.2.1 : Rat) * R.2.2.1 = 1 ∧
    (R.1.2.1 : Rat) * R.1.2.1 + (R.2.1.2.1 : Rat) * R.2.1.2.1 + (R.2.2.2.1 : Rat) * R.2.2.2.1 = 1 ∧
    (R.1.2.2 : Rat) * R.1.2.2 + (R.2.1.2.2 : Rat) * R.2.1.2.2 + (R.2.2.2.2 : Rat) * R.2.2.2.2 = 1 ∧
    (R.1.1 : Rat) * R.1.2.1 + (R.2.1.1 : Rat) * R.2.1.2.1 + (R.2.2.1 : Rat) * R.2.2.2.1 = 0 ∧
    (R.1.1 : Rat) * R.1.2.2 + (R.2.1.1 : Rat) * R.2.1.2.2 + (R.2.2.1 : Rat) * R.2.2.2.2 = 0 ∧
    (R.1.2.1 : Rat) * R.1.2.2 + (R.2.1.2.1 : Rat) * R.2.1.2.2 + (R.2.2.2.1 : Rat) * R.2.2.2.2 = 0 := by
  have horth := (abc_o24_concrete_det_one_and_orthogonality g).2.1
  simp only [matMul, matTranspose, idMat3, dot3, Prod.mk.injEq] at horth
  exact ⟨by exact_mod_cast horth.1.1, by exact_mod_cast horth.2.1.2.1,
         by exact_mod_cast horth.2.2.2.2, by exact_mod_cast horth.1.2.1,
         by exact_mod_cast horth.1.2.2, by exact_mod_cast horth.2.1.2.2⟩

private theorem rat_bilin_orth_invariant (g : Fin 24) (a1 a2 a3 b1 b2 b3 : Rat) :
    let R := o24Mat g
    ((R.1.1 : Rat) * a1 + R.1.2.1 * a2 + R.1.2.2 * a3) *
      ((R.1.1 : Rat) * b1 + R.1.2.1 * b2 + R.1.2.2 * b3) +
    ((R.2.1.1 : Rat) * a1 + R.2.1.2.1 * a2 + R.2.1.2.2 * a3) *
      ((R.2.1.1 : Rat) * b1 + R.2.1.2.1 * b2 + R.2.1.2.2 * b3) +
    ((R.2.2.1 : Rat) * a1 + R.2.2.2.1 * a2 + R.2.2.2.2 * a3) *
      ((R.2.2.1 : Rat) * b1 + R.2.2.2.1 * b2 + R.2.2.2.2 * b3) =
    a1 * b1 + a2 * b2 + a3 * b3 := by
  obtain ⟨h00, h11, h22, h01, h02, h12⟩ := orth_entries_rat_g g
  dsimp only
  have hcomb :
      ((o24Mat g).1.1 * a1 + (o24Mat g).1.2.1 * a2 + (o24Mat g).1.2.2 * a3 : Rat) *
        ((o24Mat g).1.1 * b1 + (o24Mat g).1.2.1 * b2 + (o24Mat g).1.2.2 * b3) +
      ((o24Mat g).2.1.1 * a1 + (o24Mat g).2.1.2.1 * a2 + (o24Mat g).2.1.2.2 * a3) *
        ((o24Mat g).2.1.1 * b1 + (o24Mat g).2.1.2.1 * b2 + (o24Mat g).2.1.2.2 * b3) +
      ((o24Mat g).2.2.1 * a1 + (o24Mat g).2.2.2.1 * a2 + (o24Mat g).2.2.2.2 * a3) *
        ((o24Mat g).2.2.1 * b1 + (o24Mat g).2.2.2.1 * b2 + (o24Mat g).2.2.2.2 * b3) =
      ((o24Mat g).1.1 * (o24Mat g).1.1 + (o24Mat g).2.1.1 * (o24Mat g).2.1.1 + (o24Mat g).2.2.1 * (o24Mat g).2.2.1 : Rat) * (a1 * b1) +
      ((o24Mat g).1.2.1 * (o24Mat g).1.2.1 + (o24Mat g).2.1.2.1 * (o24Mat g).2.1.2.1 + (o24Mat g).2.2.2.1 * (o24Mat g).2.2.2.1) * (a2 * b2) +
      ((o24Mat g).1.2.2 * (o24Mat g).1.2.2 + (o24Mat g).2.1.2.2 * (o24Mat g).2.1.2.2 + (o24Mat g).2.2.2.2 * (o24Mat g).2.2.2.2) * (a3 * b3) +
      ((o24Mat g).1.1 * (o24Mat g).1.2.1 + (o24Mat g).2.1.1 * (o24Mat g).2.1.2.1 + (o24Mat g).2.2.1 * (o24Mat g).2.2.2.1) *
        (a1 * b2 + a2 * b1) +
      ((o24Mat g).1.1 * (o24Mat g).1.2.2 + (o24Mat g).2.1.1 * (o24Mat g).2.1.2.2 + (o24Mat g).2.2.1 * (o24Mat g).2.2.2.2) *
        (a1 * b3 + a3 * b1) +
      ((o24Mat g).1.2.1 * (o24Mat g).1.2.2 + (o24Mat g).2.1.2.1 * (o24Mat g).2.1.2.2 + (o24Mat g).2.2.2.1 * (o24Mat g).2.2.2.2) *
        (a2 * b3 + a3 * b2) := by
    grind
  rw [hcomb, h00, h11, h22, h01, h02, h12]
  grind

private theorem actC3_realInner_isometry (g : Fin 24) (a b : C3) :
    c3RealInner (actC3 g a) (actC3 g b) = c3RealInner a b := by
  have hre := rat_bilin_orth_invariant g a.x.re a.y.re a.z.re b.x.re b.y.re b.z.re
  have him := rat_bilin_orth_invariant g a.x.im a.y.im a.z.im b.x.im b.y.im b.z.im
  simp only [c3RealInner, actC3, matMulC3]
  grind

-- List foldr helpers for Rat
private theorem foldr_rat_perm {α : Type} {xs ys : List α} (h : xs.Perm ys) (f : α → Rat) :
    xs.foldr (fun x acc => f x + acc) 0 = ys.foldr (fun x acc => f x + acc) 0 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons, ih]
  | swap x y l => simp only [List.foldr_cons]; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem foldr_rat_map {α β : Type} (xs : List α) (φ : α → β) (f : β → Rat) :
    xs.foldr (fun x acc => f (φ x) + acc) 0 =
    (xs.map φ).foldr (fun y acc => f y + acc) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons, List.map_cons, ih]

private theorem foldr_rat_add {α : Type} (xs : List α) (f g : α → Rat) :
    xs.foldr (fun x acc => (f x + g x) + acc) 0 =
    xs.foldr (fun x acc => f x + acc) 0 + xs.foldr (fun x acc => g x + acc) 0 := by
  induction xs with
  | nil => simp only [List.foldr_nil]; grind
  | cons x xs ih => simp only [List.foldr_cons]; rw [ih]; grind

private theorem foldr_rat_mul_left {α : Type} (xs : List α) (s : Rat) (f : α → Rat) :
    xs.foldr (fun x acc => s * f x + acc) 0 = s * xs.foldr (fun x acc => f x + acc) 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons]; rw [ih]; grind

private theorem foldr_rat_zero {α : Type} (xs : List α) :
    xs.foldr (fun _ acc => (0 : Rat) + acc) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp only [List.foldr_cons]; rw [ih]; grind

private theorem foldr_rat_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Rat) :
    xs.foldr (fun x acc => ys.foldr (fun y bcc => f x y + bcc) 0 + acc) 0 =
    ys.foldr (fun y bcc => xs.foldr (fun x acc => f x y + acc) 0 + bcc) 0 := by
  induction xs with
  | nil =>
    simp only [List.foldr_nil]
    exact (foldr_rat_zero ys).symm
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [ih]
    exact (foldr_rat_add ys (fun y => f x y)
      (fun y => xs.foldr (fun x' acc => f x' y + acc) 0)).symm

-- Finite kernel checks for inv24 / classOf24 / id element
private theorem classOf24_inv24 (g : Fin 24) : classOf24 (inv24 g) = classOf24 g := by
  decide +revert

private theorem inv24_mul24_left_28 (g : Fin 24) :
    mul24 (inv24 g) g = ⟨3, by decide⟩ := by
  decide +revert

private theorem allFin24_map_inv24_perm : (allFin24.map inv24).Perm allFin24 := by
  rw [List.perm_iff_count]
  intro a
  decide +revert

private theorem sumFin24Rat_reindex_inv24 (f : Fin 24 → Rat) :
    sumFin24Rat (fun g => f (inv24 g)) = sumFin24Rat f := by
  simp only [sumFin24Rat]
  rw [foldr_rat_map allFin24 inv24 f]
  exact foldr_rat_perm allFin24_map_inv24_perm f

private theorem actField_id_28 (v : KVec → C3) (k : KVec) :
    actField ⟨3, by decide⟩ v k = v k := by
  have hmat : o24Mat ⟨3, by decide⟩ = idMat3 := by decide
  have hinv : inv24 ⟨3, by decide⟩ = ⟨3, by decide⟩ := by decide
  have hk : matMulVec idMat3 k = k := by
    rcases k with ⟨k0, k1, k2⟩
    simp only [matMulVec, idMat3, dot3, Prod.mk.injEq]
    exact ⟨by grind, by grind, by grind⟩
  have hv : ∀ w : C3, matMulC3 idMat3 w = w := by
    intro w
    cases w with | mk x y z =>
    cases x; cases y; cases z
    simp only [matMulC3, idMat3, C3.mk.injEq, CRat.mk.injEq]
    push_cast
    exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩
  simp only [actField, actC3, actK, hinv, hmat, hk]
  exact hv (v k)

-- Weighted inner product properties
private theorem modeWeightedInner_isometry (w : KVec → Rat)
    (hw : ∀ (g : Fin 24) (k : KVec), w (actK g k) = w k)
    (modes : List KVec) (hInv : ∀ g : Fin 24, List.Perm (modes.map (actK g)) modes)
    (g : Fin 24) (u v : KVec → C3) :
    modeWeightedInner w modes (actField g u) (actField g v) =
    modeWeightedInner w modes u v := by
  simp only [modeWeightedInner]
  have hterm :
      modes.foldr (fun k acc => w k * c3RealInner (actField g u k) (actField g v k) + acc) 0 =
      modes.foldr (fun k acc =>
        w (actK (inv24 g) k) * c3RealInner (u (actK (inv24 g) k)) (v (actK (inv24 g) k)) + acc) 0 := by
    congr 1; funext k acc
    simp only [actField]
    rw [actC3_realInner_isometry g, hw (inv24 g) k]
  rw [hterm, foldr_rat_map modes (actK (inv24 g)) (fun q => w q * c3RealInner (u q) (v q))]
  exact foldr_rat_perm (hInv (inv24 g)) (fun q => w q * c3RealInner (u q) (v q))

private theorem modeWeightedInner_actField_adjoint (w : KVec → Rat)
    (hw : ∀ (g : Fin 24) (k : KVec), w (actK g k) = w k)
    (modes : List KVec) (hInv : ∀ g : Fin 24, List.Perm (modes.map (actK g)) modes)
    (g : Fin 24) (u v : KVec → C3) :
    modeWeightedInner w modes (actField g u) v =
    modeWeightedInner w modes u (actField (inv24 g) v) := by
  have hiso := modeWeightedInner_isometry w hw modes hInv (inv24 g) (actField g u) v
  rw [← hiso]
  congr 1; funext k
  rw [abc_o24_mul24_homomorphism_and_class_counts.2.1 (inv24 g) g u k,
      inv24_mul24_left_28 g, actField_id_28]

private theorem modeWeightedInner_zero_right (w : KVec → Rat)
    (modes : List KVec) (u : KVec → C3) :
    modeWeightedInner w modes u (fun _ => c3Zero) = 0 := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeWeightedInner, List.foldr_cons] at ih ⊢
    rw [c3RealInner_zero_right, ih]
    grind

private theorem modeWeightedInner_add_left (w : KVec → Rat)
    (modes : List KVec) (u1 u2 v : KVec → C3) :
    modeWeightedInner w modes (fun k => c3Add (u1 k) (u2 k)) v =
    modeWeightedInner w modes u1 v + modeWeightedInner w modes u2 v := by
  simp only [modeWeightedInner]
  have h :
      modes.foldr (fun k acc => w k * c3RealInner (c3Add (u1 k) (u2 k)) (v k) + acc) 0 =
      modes.foldr (fun k acc =>
        (w k * c3RealInner (u1 k) (v k) + w k * c3RealInner (u2 k) (v k)) + acc) 0 := by
    congr 1; funext k acc
    rw [c3RealInner_add_left]
    grind
  rw [h]
  exact foldr_rat_add modes _ _

private theorem modeWeightedInner_add_right (w : KVec → Rat)
    (modes : List KVec) (u v1 v2 : KVec → C3) :
    modeWeightedInner w modes u (fun k => c3Add (v1 k) (v2 k)) =
    modeWeightedInner w modes u v1 + modeWeightedInner w modes u v2 := by
  simp only [modeWeightedInner]
  have h :
      modes.foldr (fun k acc => w k * c3RealInner (u k) (c3Add (v1 k) (v2 k)) + acc) 0 =
      modes.foldr (fun k acc =>
        (w k * c3RealInner (u k) (v1 k) + w k * c3RealInner (u k) (v2 k)) + acc) 0 := by
    congr 1; funext k acc
    rw [c3RealInner_add_right]
    grind
  rw [h]
  exact foldr_rat_add modes _ _

private theorem modeWeightedInner_scale_left (w : KVec → Rat)
    (modes : List KVec) (s : Rat) (u v : KVec → C3) :
    modeWeightedInner w modes (fun k => c3Scale s (u k)) v =
    s * modeWeightedInner w modes u v := by
  simp only [modeWeightedInner]
  have h :
      modes.foldr (fun k acc => w k * c3RealInner (c3Scale s (u k)) (v k) + acc) 0 =
      modes.foldr (fun k acc => s * (w k * c3RealInner (u k) (v k)) + acc) 0 := by
    congr 1; funext k acc
    rw [c3RealInner_scale_left]
    grind
  rw [h]
  exact foldr_rat_mul_left modes s _

private theorem modeWeightedInner_scale_right (w : KVec → Rat)
    (modes : List KVec) (s : Rat) (u v : KVec → C3) :
    modeWeightedInner w modes u (fun k => c3Scale s (v k)) =
    s * modeWeightedInner w modes u v := by
  simp only [modeWeightedInner]
  have h :
      modes.foldr (fun k acc => w k * c3RealInner (u k) (c3Scale s (v k)) + acc) 0 =
      modes.foldr (fun k acc => s * (w k * c3RealInner (u k) (v k)) + acc) 0 := by
    congr 1; funext k acc
    rw [c3RealInner_scale_right]
    grind
  rw [h]
  exact foldr_rat_mul_left modes s _

private theorem modeWeightedInner_sumFin24_left (w : KVec → Rat)
    (modes : List KVec) (f : Fin 24 → KVec → C3) (v : KVec → C3) :
    modeWeightedInner w modes (fun k => sumFin24 (fun g => f g k)) v =
    sumFin24Rat (fun g => modeWeightedInner w modes (f g) v) := by
  simp only [modeWeightedInner, sumFin24Rat]
  have h :
      modes.foldr (fun k acc => w k * c3RealInner (sumFin24 (fun g => f g k)) (v k) + acc) 0 =
      modes.foldr (fun k acc =>
        allFin24.foldr (fun g bcc => w k * c3RealInner (f g k) (v k) + bcc) 0 + acc) 0 := by
    congr 1; funext k acc
    rw [c3RealInner_sumFin24_left]
    simp only [sumFin24Rat]
    rw [← foldr_rat_mul_left allFin24 (w k)]
  rw [h]
  exact foldr_rat_swap modes allFin24 (fun k g => w k * c3RealInner (f g k) (v k))

private theorem modeWeightedInner_sumFin24_right (w : KVec → Rat)
    (modes : List KVec) (u : KVec → C3) (f : Fin 24 → KVec → C3) :
    modeWeightedInner w modes u (fun k => sumFin24 (fun g => f g k)) =
    sumFin24Rat (fun g => modeWeightedInner w modes u (f g)) := by
  simp only [modeWeightedInner, sumFin24Rat]
  have h :
      modes.foldr (fun k acc => w k * c3RealInner (u k) (sumFin24 (fun g => f g k)) + acc) 0 =
      modes.foldr (fun k acc =>
        allFin24.foldr (fun g bcc => w k * c3RealInner (u k) (f g k) + bcc) 0 + acc) 0 := by
    congr 1; funext k acc
    rw [c3RealInner_sumFin24_right]
    simp only [sumFin24Rat]
    rw [← foldr_rat_mul_left allFin24 (w k)]
  rw [h]
  exact foldr_rat_swap modes allFin24 (fun k g => w k * c3RealInner (u k) (f g k))

private theorem modeWeightedInner_projField_self_adjoint (w : KVec → Rat)
    (hw : ∀ (g : Fin 24) (k : KVec), w (actK g k) = w k)
    (modes : List KVec) (hInv : ∀ g : Fin 24, List.Perm (modes.map (actK g)) modes)
    (ρ : Fin 5) (u v : KVec → C3) :
    modeWeightedInner w modes (projField ρ u) v =
    modeWeightedInner w modes u (projField ρ v) := by
  have hpu : projField ρ u = fun k =>
      c3Scale ((o24DimFin ρ : Rat) / 24)
        (sumFin24 (fun g => c3Scale (o24Char ρ (classOf24 g)) (actField g u k))) := by
    funext k; rfl
  have hpv : projField ρ v = fun k =>
      c3Scale ((o24DimFin ρ : Rat) / 24)
        (sumFin24 (fun g => c3Scale (o24Char ρ (classOf24 g)) (actField g v k))) := by
    funext k; rfl
  rw [hpu, hpv]
  rw [modeWeightedInner_scale_left, modeWeightedInner_sumFin24_left,
      modeWeightedInner_scale_right, modeWeightedInner_sumFin24_right]
  congr 1
  have h1 :
      sumFin24Rat (fun g =>
        modeWeightedInner w modes (fun k => c3Scale (o24Char ρ (classOf24 g)) (actField g u k)) v) =
      sumFin24Rat (fun g =>
        o24Char ρ (classOf24 (inv24 g)) * modeWeightedInner w modes u (actField (inv24 g) v)) := by
    simp only [sumFin24Rat]
    congr 1; funext g acc
    rw [modeWeightedInner_scale_left,
        modeWeightedInner_actField_adjoint w hw modes hInv g u v,
        classOf24_inv24 g]
  have h2 :
      sumFin24Rat (fun g =>
        modeWeightedInner w modes u (fun k => c3Scale (o24Char ρ (classOf24 g)) (actField g v k))) =
      sumFin24Rat (fun g =>
        o24Char ρ (classOf24 g) * modeWeightedInner w modes u (actField g v)) := by
    simp only [sumFin24Rat]
    congr 1; funext g acc
    rw [modeWeightedInner_scale_right]
  rw [h1, h2]
  exact sumFin24Rat_reindex_inv24 (fun h =>
    o24Char ρ (classOf24 h) * modeWeightedInner w modes u (actField h v))

private theorem modeWeightedInner_projField_orthogonal (w : KVec → Rat)
    (hw : ∀ (g : Fin 24) (k : KVec), w (actK g k) = w k)
    (modes : List KVec) (hInv : ∀ g : Fin 24, List.Perm (modes.map (actK g)) modes)
    (ρ σ : Fin 5) (hneq : ρ ≠ σ) (u v : KVec → C3) :
    modeWeightedInner w modes (projField ρ u) (projField σ v) = 0 := by
  rw [modeWeightedInner_projField_self_adjoint w hw modes hInv ρ u (projField σ v)]
  have hzero : projField ρ (projField σ v) = fun _ => c3Zero := by
    funext k
    have h := abc_o24_projField_idempotence_and_orthogonality ρ σ v k
    rw [ite_eq_right hneq] at h
    exact h
  rw [hzero]
  exact modeWeightedInner_zero_right w modes u

private theorem modeWeightedInner_parseval (w : KVec → Rat)
    (hw : ∀ (g : Fin 24) (k : KVec), w (actK g k) = w k)
    (modes : List KVec) (hInv : ∀ g : Fin 24, List.Perm (modes.map (actK g)) modes)
    (u : KVec → C3) :
    modeWeightedInner w modes u u =
    modeWeightedInner w modes (projField ⟨0, by decide⟩ u) (projField ⟨0, by decide⟩ u) +
    modeWeightedInner w modes (projField ⟨1, by decide⟩ u) (projField ⟨1, by decide⟩ u) +
    modeWeightedInner w modes (projField ⟨2, by decide⟩ u) (projField ⟨2, by decide⟩ u) +
    modeWeightedInner w modes (projField ⟨3, by decide⟩ u) (projField ⟨3, by decide⟩ u) +
    modeWeightedInner w modes (projField ⟨4, by decide⟩ u) (projField ⟨4, by decide⟩ u) := by
  let p0 : KVec → C3 := projField ⟨0, by decide⟩ u
  let p1 : KVec → C3 := projField ⟨1, by decide⟩ u
  let p2 : KVec → C3 := projField ⟨2, by decide⟩ u
  let p3 : KVec → C3 := projField ⟨3, by decide⟩ u
  let p4 : KVec → C3 := projField ⟨4, by decide⟩ u
  have hpou : u = fun k => c3Add (c3Add (c3Add (c3Add (p0 k) (p1 k)) (p2 k)) (p3 k)) (p4 k) := by
    funext k
    exact (abc_o24_projField_partition_of_unity u k).symm
  have horth : ∀ (ρ σ : Fin 5), ρ ≠ σ →
      modeWeightedInner w modes (projField ρ u) (projField σ u) = 0 :=
    fun ρ σ hneq => modeWeightedInner_projField_orthogonal w hw modes hInv ρ σ hneq u u
  have hdiag : ∀ (f : KVec → C3),
      modeWeightedInner w modes f (fun k => c3Add (c3Add (c3Add (c3Add (p0 k) (p1 k)) (p2 k)) (p3 k)) (p4 k)) =
      modeWeightedInner w modes f p0 + modeWeightedInner w modes f p1 +
      modeWeightedInner w modes f p2 + modeWeightedInner w modes f p3 +
      modeWeightedInner w modes f p4 := by
    intro f
    rw [modeWeightedInner_add_right, modeWeightedInner_add_right,
        modeWeightedInner_add_right, modeWeightedInner_add_right]
  have hsum_eq :
      modeWeightedInner w modes
        (fun k => c3Add (c3Add (c3Add (c3Add (p0 k) (p1 k)) (p2 k)) (p3 k)) (p4 k))
        (fun k => c3Add (c3Add (c3Add (c3Add (p0 k) (p1 k)) (p2 k)) (p3 k)) (p4 k)) =
      modeWeightedInner w modes p0 p0 + modeWeightedInner w modes p1 p1 +
      modeWeightedInner w modes p2 p2 + modeWeightedInner w modes p3 p3 +
      modeWeightedInner w modes p4 p4 := by
    rw [modeWeightedInner_add_left, modeWeightedInner_add_left,
        modeWeightedInner_add_left, modeWeightedInner_add_left,
        hdiag p0, hdiag p1, hdiag p2, hdiag p3, hdiag p4]
    have h01 : modeWeightedInner w modes p0 p1 = 0 := horth ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    have h02 : modeWeightedInner w modes p0 p2 = 0 := horth ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
    have h03 : modeWeightedInner w modes p0 p3 = 0 := horth ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
    have h04 : modeWeightedInner w modes p0 p4 = 0 := horth ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
    have h10 : modeWeightedInner w modes p1 p0 = 0 := horth ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
    have h12 : modeWeightedInner w modes p1 p2 = 0 := horth ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
    have h13 : modeWeightedInner w modes p1 p3 = 0 := horth ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
    have h14 : modeWeightedInner w modes p1 p4 = 0 := horth ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)
    have h20 : modeWeightedInner w modes p2 p0 = 0 := horth ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)
    have h21 : modeWeightedInner w modes p2 p1 = 0 := horth ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)
    have h23 : modeWeightedInner w modes p2 p3 = 0 := horth ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
    have h24 : modeWeightedInner w modes p2 p4 = 0 := horth ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)
    have h30 : modeWeightedInner w modes p3 p0 = 0 := horth ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)
    have h31 : modeWeightedInner w modes p3 p1 = 0 := horth ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)
    have h32 : modeWeightedInner w modes p3 p2 = 0 := horth ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)
    have h34 : modeWeightedInner w modes p3 p4 = 0 := horth ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)
    have h40 : modeWeightedInner w modes p4 p0 = 0 := horth ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide)
    have h41 : modeWeightedInner w modes p4 p1 = 0 := horth ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide)
    have h42 : modeWeightedInner w modes p4 p2 = 0 := horth ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide)
    have h43 : modeWeightedInner w modes p4 p3 = 0 := horth ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide)
    rw [h01, h02, h03, h04, h10, h12, h13, h14, h20, h21, h23, h24,
        h30, h31, h32, h34, h40, h41, h42, h43]
    grind
  calc modeWeightedInner w modes u u
      = modeWeightedInner w modes
          (fun k => c3Add (c3Add (c3Add (c3Add (p0 k) (p1 k)) (p2 k)) (p3 k)) (p4 k))
          (fun k => c3Add (c3Add (c3Add (c3Add (p0 k) (p1 k)) (p2 k)) (p3 k)) (p4 k)) := by
            rw [← hpou]
    _ = modeWeightedInner w modes p0 p0 + modeWeightedInner w modes p1 p1 +
        modeWeightedInner w modes p2 p2 + modeWeightedInner w modes p3 p3 +
        modeWeightedInner w modes p4 p4 := hsum_eq

-- -----------------------------------------------------------------------------
-- Public Theorems (Part XXVIII)
-- -----------------------------------------------------------------------------

/-- (1) Verification that the concrete real inner product on `C3` recovers `c3NormSq`:
    `c3RealInner a a = c3NormSq a`. -/
theorem abc_o24_c3RealInner_self (a : C3) : c3RealInner a a = c3NormSq a :=
  c3RealInner_self a

/-- (2) Exact `O24` isometry of the concrete real inner product `c3RealInner` on `C3`,
    and exact isometry of `actField` for both `modeInner` and `modeDissInner` over
    any `O24`-invariant finite mode list `modes : List KVec`. -/
theorem abc_o24_actC3_and_modeInner_isometry
    (modes : List KVec) (hInv : ∀ g : Fin 24, List.Perm (modes.map (actK g)) modes) :
    (∀ (g : Fin 24) (a b : C3),
      c3RealInner (actC3 g a) (actC3 g b) = c3RealInner a b) ∧
    (∀ a : C3, c3RealInner a a = c3NormSq a) ∧
    (∀ (g : Fin 24) (u v : KVec → C3),
      modeInner modes (actField g u) (actField g v) = modeInner modes u v) ∧
    (∀ (g : Fin 24) (u v : KVec → C3),
      modeDissInner modes (actField g u) (actField g v) = modeDissInner modes u v) := by
  refine ⟨actC3_realInner_isometry, c3RealInner_self, ?_, ?_⟩
  · intro g u v
    rw [modeInner_eq_weighted, modeInner_eq_weighted]
    exact modeWeightedInner_isometry (fun _ => 1) (fun _ _ => rfl) modes hInv g u v
  · intro g u v
    exact modeWeightedInner_isometry (fun k => (kNormSq k : Rat))
      (fun g k => by exact_mod_cast (abc_o24_concrete_det_one_and_orthogonality g).2.2 k)
      modes hInv g u v

/-- (3) Exact self-adjointness and pairwise orthogonality of all 5 concrete `O24`
    isotypic projectors `projField ρ` with respect to both `modeInner` and `modeDissInner`
    over any `O24`-invariant finite mode list `modes : List KVec`. -/
theorem abc_o24_projField_self_adjoint_and_orthogonal
    (modes : List KVec) (hInv : ∀ g : Fin 24, List.Perm (modes.map (actK g)) modes)
    (u v : KVec → C3) :
    (∀ ρ : Fin 5,
      modeInner modes (projField ρ u) v = modeInner modes u (projField ρ v) ∧
      modeDissInner modes (projField ρ u) v = modeDissInner modes u (projField ρ v)) ∧
    (∀ (ρ σ : Fin 5), ρ ≠ σ →
      modeInner modes (projField ρ u) (projField σ v) = 0 ∧
      modeDissInner modes (projField ρ u) (projField σ v) = 0) := by
  have hwk : ∀ (g : Fin 24) (k : KVec), (kNormSq (actK g k) : Rat) = (kNormSq k : Rat) :=
    fun g k => by exact_mod_cast (abc_o24_concrete_det_one_and_orthogonality g).2.2 k
  refine ⟨?_, ?_⟩
  · intro ρ
    constructor
    · rw [modeInner_eq_weighted, modeInner_eq_weighted]
      exact modeWeightedInner_projField_self_adjoint (fun _ => 1) (fun _ _ => rfl) modes hInv ρ u v
    · exact modeWeightedInner_projField_self_adjoint (fun k => (kNormSq k : Rat)) hwk modes hInv ρ u v
  · intro ρ σ hneq
    constructor
    · rw [modeInner_eq_weighted]
      exact modeWeightedInner_projField_orthogonal (fun _ => 1) (fun _ _ => rfl) modes hInv ρ σ hneq u v
    · exact modeWeightedInner_projField_orthogonal (fun k => (kNormSq k : Rat)) hwk modes hInv ρ σ hneq u v

/-- (4) Exact concrete finite-mode Parseval energy and dissipation decompositions
    across all 5 `O24` isotypic channels `0..4` (`A1, A2, E, T1, T2`) over any
    `O24`-invariant finite mode list `modes : List KVec`. -/
theorem abc_o24_concrete_parseval_energy_and_dissipation
    (modes : List KVec) (hInv : ∀ g : Fin 24, List.Perm (modes.map (actK g)) modes)
    (u : KVec → C3) :
    modeEnergy modes u =
      modeEnergy modes (projField ⟨0, by decide⟩ u) +
      modeEnergy modes (projField ⟨1, by decide⟩ u) +
      modeEnergy modes (projField ⟨2, by decide⟩ u) +
      modeEnergy modes (projField ⟨3, by decide⟩ u) +
      modeEnergy modes (projField ⟨4, by decide⟩ u) ∧
    modeDiss modes u =
      modeDiss modes (projField ⟨0, by decide⟩ u) +
      modeDiss modes (projField ⟨1, by decide⟩ u) +
      modeDiss modes (projField ⟨2, by decide⟩ u) +
      modeDiss modes (projField ⟨3, by decide⟩ u) +
      modeDiss modes (projField ⟨4, by decide⟩ u) := by
  have hwk : ∀ (g : Fin 24) (k : KVec), (kNormSq (actK g k) : Rat) = (kNormSq k : Rat) :=
    fun g k => by exact_mod_cast (abc_o24_concrete_det_one_and_orthogonality g).2.2 k
  constructor
  · simp only [modeEnergy, modeInner_eq_weighted]
    exact modeWeightedInner_parseval (fun _ => 1) (fun _ _ => rfl) modes hInv u
  · exact modeWeightedInner_parseval (fun k => (kNormSq k : Rat)) hwk modes hInv u

/-- (5) End-to-end bridge connecting concrete finite-mode `O24` Parseval isometry,
    self-adjointness, orthogonality, and energy/dissipation decompositions (#1–#4)
    with Part XXVII's `abc_o24_concrete_projector_end_to_end_bridge` for any
    `ν > mu22` (`Re < 1.616185`). -/
theorem abc_o24_concrete_parseval_uniqueness_Re_lt_1616185
    (g : Fin 24) (k : KVec) (w : C3)
    (ρ σ : Fin 5)
    (modes : List KVec) (hInv : ∀ g' : Fin 24, List.Perm (modes.map (actK g')) modes)
    (v : KVec → C3) (nu : Rat)
    (c : O24ProjectedCert modes v)
    (hnu : mu22 < nu)
    (hRealV : ∀ q, v (kNeg q) = (v q).conj)
    (hDivAll : ∀ q, kDotC3 q (v q) = CRat.zero)
    (hnonzero : ∀ q ∈ modes, (1 : Int) ≤ kNormSq q)
    (hSteady : nu * fourierDiss modes v + (trilinearAdvection modes v v v).re -
      c.B_S.eval v v ≤ 0)
    (vseq : Nat → KVec → C3) (dt : Rat)
    (cseq : ∀ n, O24ProjectedCert modes (vseq n))
    (hdt : (0 : Rat) < dt)
    (hRealSeq : ∀ n q, vseq n (kNeg q) = (vseq n q).conj)
    (hDivSeq : ∀ n, ∀ q ∈ modes, kDotC3 q (vseq n q) = CRat.zero)
    (hbal : ∀ n : Nat,
      fourierEnergy modes (vseq (n + 1)) - fourierEnergy modes (vseq n) ≤
        -2 * dt * (nu * fourierDiss modes (vseq (n + 1)) +
          (trilinearAdvection modes (vseq (n + 1)) (vseq (n + 1)) (vseq (n + 1))).re -
          (cseq (n + 1)).B_S.eval (vseq (n + 1)) (vseq (n + 1)))) :
    let rate : Rat := 2 * (nu - mu22)
    (modeInner modes (actField g v) (actField g v) = modeInner modes v v ∧
     modeDissInner modes (actField g v) (actField g v) = modeDissInner modes v v) ∧
    (modeEnergy modes v =
      modeEnergy modes (projField ⟨0, by decide⟩ v) +
      modeEnergy modes (projField ⟨1, by decide⟩ v) +
      modeEnergy modes (projField ⟨2, by decide⟩ v) +
      modeEnergy modes (projField ⟨3, by decide⟩ v) +
      modeEnergy modes (projField ⟨4, by decide⟩ v) ∧
     modeDiss modes v =
      modeDiss modes (projField ⟨0, by decide⟩ v) +
      modeDiss modes (projField ⟨1, by decide⟩ v) +
      modeDiss modes (projField ⟨2, by decide⟩ v) +
      modeDiss modes (projField ⟨3, by decide⟩ v) +
      modeDiss modes (projField ⟨4, by decide⟩ v)) ∧
    (ρ ≠ σ →
      modeInner modes (projField ρ v) (projField σ v) = 0 ∧
      modeDissInner modes (projField ρ v) (projField σ v) = 0) ∧
    (kDotC3 k (projField ρ v k) = CRat.zero) ∧
    (projField ρ (projField σ v) k = if ρ = σ then projField ρ v k else c3Zero) ∧
    ((nu - mu22) * fourierEnergy modes v ≤ nu * fourierDiss modes v - c.B_S.eval v v ∧
     trilinearAdvection modes v v v = CRat.zero ∧
     fourierDiss modes v = 0 ∧
     fourierEnergy modes v = 0) ∧
    ((0 : Rat) < rate ∧
     ∀ n : Nat, (1 + rate * dt) ^ n * fourierEnergy modes (vseq n) ≤
       fourierEnergy modes (vseq 0)) := by
  have hiso := abc_o24_actC3_and_modeInner_isometry modes hInv
  have hso := abc_o24_projField_self_adjoint_and_orthogonal modes hInv v v
  have hpar := abc_o24_concrete_parseval_energy_and_dissipation modes hInv v
  have h27 := abc_o24_concrete_projector_end_to_end_bridge
    g k w ρ σ modes v nu c hnu hRealV hDivAll hnonzero hSteady
    vseq dt cseq hdt hRealSeq hDivSeq hbal
  exact ⟨⟨hiso.2.2.1 g v v, hiso.2.2.2 g v v⟩,
         hpar,
         fun hneq => hso.2 ρ σ hneq,
         h27.1,
         h27.2.2.1,
         h27.2.2.2.2.2.1,
         h27.2.2.2.2.2.2⟩

end M6Part28O24ConcreteParsevalAndA2

-- Axiom audits for all 5 public theorems in Part XXVIII
#print axioms M6Part28O24ConcreteParsevalAndA2.abc_o24_c3RealInner_self
#print axioms M6Part28O24ConcreteParsevalAndA2.abc_o24_actC3_and_modeInner_isometry
#print axioms M6Part28O24ConcreteParsevalAndA2.abc_o24_projField_self_adjoint_and_orthogonal
#print axioms M6Part28O24ConcreteParsevalAndA2.abc_o24_concrete_parseval_energy_and_dissipation
#print axioms M6Part28O24ConcreteParsevalAndA2.abc_o24_concrete_parseval_uniqueness_Re_lt_1616185

/-!
  Part XXIX (`namespace M6Part29O24ConcreteShells123`):
  Concrete `O24`-Invariant Fourier Shells `1 ≤ |k|² ≤ 3` (26 modes),
  Exact Per-Shell Dissipation & Concrete Poincaré Inequality, and
  End-to-End Unconditional Parseval Uniqueness Bridge for `Re < 1.616185`.

  Discharges the abstract `hInv : ∀ g : Fin 24, List.Perm (modes.map (actK g)) modes`
  hypothesis of Part XXVIII on the concrete finite mode list
  `shell123Modes = shell1Modes ++ shell2Modes ++ shell3Modes` (6 + 12 + 8 = 26 modes)
  by reusing Parts XXVI (`KVec`, `C3`, `kNormSq`, `actK`, `actField`, `allFin24`),
  XXVII (`projField`), and XXVIII (`modeInner`, `modeDissInner`, `modeEnergy`,
  `modeDiss`, `abc_o24_concrete_parseval_energy_and_dissipation`,
  `abc_o24_concrete_parseval_uniqueness_Re_lt_1616185`) with zero duplication.

  Public theorems:
    1. `abc_o24_shell123_exact_counts_and_nodup`
    2. `abc_o24_shell123_o24_invariant`
    3. `abc_o24_shell123_concrete_parseval_and_poincare`
    4. `abc_o24_shell123_end_to_end_parseval_uniqueness_Re_lt_1616185`

  Scope / Honesty Boundary:
    All 4 public theorems (plus the 4 explicit mode-list definitions) are exact
    integer/rational statements over the concrete 26-mode finite Fourier set
    `1 ≤ |k|² ≤ 3` on Forced T³ = [0, 2π]³. They discharge `hInv` and `hnonzero`
    completely on shells 1–3, prove exact per-shell dissipation identities and the
    concrete Poincaré bound `E ≤ D ≤ 3E`, and instantiate Part XXVIII's uniqueness
    and discrete Gronwall decay bridge for `ν > mu22` (`Re < 1.616185`). They do NOT
    formalize arbitrary higher cutoffs `|k|² > 3` (though the exact same `perm_of_nodup`
    method applies to any finite shell), explicit `Vec12` `A2` coordinate extraction
    from `projField 1 u`, infinite-dimensional `L²/H¹` completeness, Aubin–Lions
    compactness, or continuous-time differential Gronwall over `ℝ`.
-/

namespace M6Part29O24ConcreteShells123

open NS.SerrinSOSCertC
open NS.SerrinSOSCertC.M6Part23FourierEnergyBridge
open M6Part25O24ParsevalProjection
open M6Part26O24ConcreteLatticeAction
open M6Part27O24ConcreteProjectorAverage
open M6Part28O24ConcreteParsevalAndA2

/-- Shell 1: the 6 integer wavevectors `k ∈ ℤ³` with `|k|² = 1`. -/
def shell1Modes : List KVec :=
  [(1, 0, 0), (-1, 0, 0),
   (0, 1, 0), (0, -1, 0),
   (0, 0, 1), (0, 0, -1)]

/-- Shell 2: the 12 integer wavevectors `k ∈ ℤ³` with `|k|² = 2`. -/
def shell2Modes : List KVec :=
  [(1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0),
   (1, 0, 1), (1, 0, -1), (-1, 0, 1), (-1, 0, -1),
   (0, 1, 1), (0, 1, -1), (0, -1, 1), (0, -1, -1)]

/-- Shell 3: the 8 integer wavevectors `k ∈ ℤ³` with `|k|² = 3`. -/
def shell3Modes : List KVec :=
  [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
   (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1)]

/-- Combined shells 1–3: all 26 integer wavevectors `k ∈ ℤ³` with `1 ≤ |k|² ≤ 3`. -/
def shell123Modes : List KVec :=
  shell1Modes ++ shell2Modes ++ shell3Modes

-- -----------------------------------------------------------------------------
-- Internal helpers (kernel-decided finite checks + elementary list/rat lemmas)
-- -----------------------------------------------------------------------------

private theorem perm_of_nodup_length_subset {α : Type} [DecidableEq α]
    (l₁ l₂ : List α) (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hlen : l₁.length = l₂.length) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    List.Perm l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons _ _ => cases hlen
  | cons a as ih =>
    have ha_mem : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hperm_l₂ : l₂.Perm (a :: l₂.erase a) := List.perm_cons_erase ha_mem
    have hnd_a_as : a ∉ as ∧ as.Nodup := List.nodup_cons.mp hnd₁
    have hnd_erase : (l₂.erase a).Nodup :=
      (List.nodup_cons.mp (hperm_l₂.nodup_iff.mp hnd₂)).2
    have hlen_erase : as.length = (l₂.erase a).length := by
      have h1 : l₂.length = (a :: l₂.erase a).length := hperm_l₂.length_eq
      simp only [List.length_cons] at hlen h1
      exact Nat.succ.inj (hlen.trans h1)
    have hsub_erase : ∀ x ∈ as, x ∈ l₂.erase a := by
      intro x hx
      have hx_in_l₂ : x ∈ l₂ := hsub x (List.mem_cons_of_mem a hx)
      have hne : x ≠ a := fun heq => hnd_a_as.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr hx_in_l₂
    have hih : List.Perm as (l₂.erase a) :=
      ih (l₂.erase a) hnd_a_as.2 hnd_erase hlen_erase hsub_erase
    exact (List.Perm.cons a hih).trans hperm_l₂.symm

private theorem actK_injective (g : Fin 24) : Function.Injective (actK g) := by
  intro k₁ k₂ h
  have hinv := abc_o24_concrete_inverse_and_shell_closure.2.1 g
  calc k₁ = actK (inv24 g) (actK g k₁) := ((hinv k₁).1).symm
    _ = actK (inv24 g) (actK g k₂) := by rw [h]
    _ = k₂ := (hinv k₂).1

private theorem shell_map_perm_of_closed (modes : List KVec) (hnd : modes.Nodup)
    (hclosed : ∀ g : Fin 24, ∀ k ∈ modes, actK g k ∈ modes) :
    ∀ g : Fin 24, List.Perm (modes.map (actK g)) modes := by
  intro g
  apply perm_of_nodup_length_subset
  · exact List.Pairwise.map (actK g) (fun _ _ hne heq => hne (actK_injective g heq)) hnd
  · exact hnd
  · exact List.length_map (actK g)
  · intro x hx
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    exact hclosed g k hk

private theorem shell1Modes_nodup : shell1Modes.Nodup := by decide
private theorem shell2Modes_nodup : shell2Modes.Nodup := by decide
private theorem shell3Modes_nodup : shell3Modes.Nodup := by decide

private theorem shell1Modes_closed (g : Fin 24) (k : KVec) (hk : k ∈ shell1Modes) :
    actK g k ∈ shell1Modes := by
  revert g k hk
  decide

private theorem shell2Modes_closed (g : Fin 24) (k : KVec) (hk : k ∈ shell2Modes) :
    actK g k ∈ shell2Modes := by
  revert g k hk
  decide

private theorem shell3Modes_closed (g : Fin 24) (k : KVec) (hk : k ∈ shell3Modes) :
    actK g k ∈ shell3Modes := by
  revert g k hk
  decide

private theorem c3RealInner_self_nonneg (a : C3) : (0 : Rat) ≤ c3RealInner a a := by
  rw [abc_o24_c3RealInner_self]
  simp only [c3NormSq, C3.normSq, CRat.normSq]
  have hsq : ∀ q : Rat, 0 ≤ q * q := fun q => by
    by_cases h : 0 ≤ q
    · exact Rat.mul_nonneg h h
    · have hn : 0 ≤ -q := by grind
      have hm : 0 ≤ (-q) * (-q) := Rat.mul_nonneg hn hn
      grind
  have h1 := hsq a.x.re; have h2 := hsq a.x.im
  have h3 := hsq a.y.re; have h4 := hsq a.y.im
  have h5 := hsq a.z.re; have h6 := hsq a.z.im
  grind

private theorem modeDiss_eq_const_mul_energy (modes : List KVec) (c : Int)
    (hc : ∀ k ∈ modes, kNormSq k = c) (u : KVec → C3) :
    modeDiss modes u = (c : Rat) * modeEnergy modes u := by
  induction modes with
  | nil => simp [modeDiss, modeDissInner, modeEnergy, modeInner]
  | cons k ks ih =>
    have hk : kNormSq k = c := hc k (List.mem_cons_self ..)
    have hks : ∀ q ∈ ks, kNormSq q = c := fun q hq => hc q (List.mem_cons_of_mem k hq)
    simp only [modeDiss, modeDissInner, modeEnergy, modeInner, List.foldr_cons] at ih ⊢
    rw [hk, ih hks]
    grind

private theorem modeDiss_ge_const_mul_energy (modes : List KVec) (c : Rat)
    (hc : ∀ k ∈ modes, c ≤ (kNormSq k : Rat)) (u : KVec → C3) :
    c * modeEnergy modes u ≤ modeDiss modes u := by
  induction modes with
  | nil => simp [modeDiss, modeDissInner, modeEnergy, modeInner]
  | cons k ks ih =>
    have hk : c ≤ (kNormSq k : Rat) := hc k (List.mem_cons_self ..)
    have hks : ∀ q ∈ ks, c ≤ (kNormSq q : Rat) := fun q hq => hc q (List.mem_cons_of_mem k hq)
    have hih := ih hks
    have hnn := c3RealInner_self_nonneg (u k)
    have hterm : c * c3RealInner (u k) (u k) ≤ (kNormSq k : Rat) * c3RealInner (u k) (u k) := by
      have hdiff : 0 ≤ ((kNormSq k : Rat) - c) * c3RealInner (u k) (u k) :=
        Rat.mul_nonneg (by grind) hnn
      grind
    simp only [modeDiss, modeDissInner, modeEnergy, modeInner, List.foldr_cons] at hih ⊢
    grind

private theorem modeDiss_le_const_mul_energy (modes : List KVec) (c : Rat)
    (hc : ∀ k ∈ modes, (kNormSq k : Rat) ≤ c) (u : KVec → C3) :
    modeDiss modes u ≤ c * modeEnergy modes u := by
  induction modes with
  | nil => simp [modeDiss, modeDissInner, modeEnergy, modeInner]
  | cons k ks ih =>
    have hk : (kNormSq k : Rat) ≤ c := hc k (List.mem_cons_self ..)
    have hks : ∀ q ∈ ks, (kNormSq q : Rat) ≤ c := fun q hq => hc q (List.mem_cons_of_mem k hq)
    have hih := ih hks
    have hnn := c3RealInner_self_nonneg (u k)
    have hterm : (kNormSq k : Rat) * c3RealInner (u k) (u k) ≤ c * c3RealInner (u k) (u k) := by
      have hdiff : 0 ≤ (c - (kNormSq k : Rat)) * c3RealInner (u k) (u k) :=
        Rat.mul_nonneg (by grind) hnn
      grind
    simp only [modeDiss, modeDissInner, modeEnergy, modeInner, List.foldr_cons] at hih ⊢
    grind

-- -----------------------------------------------------------------------------
-- Public Theorems (Part XXIX)
-- -----------------------------------------------------------------------------

/-- (1) Exact cardinalities (`6, 12, 8, 26`), duplicate-freeness (`Nodup`), and exact
    squared-norm bounds for the concrete Fourier shells `|k|² = 1, 2, 3` and their union. -/
theorem abc_o24_shell123_exact_counts_and_nodup :
    shell1Modes.length = 6 ∧
    shell2Modes.length = 12 ∧
    shell3Modes.length = 8 ∧
    shell123Modes.length = 26 ∧
    shell123Modes.Nodup ∧
    (∀ k ∈ shell1Modes, kNormSq k = 1) ∧
    (∀ k ∈ shell2Modes, kNormSq k = 2) ∧
    (∀ k ∈ shell3Modes, kNormSq k = 3) ∧
    (∀ k ∈ shell123Modes, 1 ≤ kNormSq k ∧ kNormSq k ≤ 3) := by
  decide

/-- (2) Concrete `O24` permutation invariance for all 24 group elements `g : Fin 24`
    on `shell1Modes`, `shell2Modes`, `shell3Modes`, and `shell123Modes`.
    This completely discharges the abstract `hInv` hypothesis of Part XXVIII. -/
theorem abc_o24_shell123_o24_invariant :
    (∀ g : Fin 24, List.Perm (shell1Modes.map (actK g)) shell1Modes) ∧
    (∀ g : Fin 24, List.Perm (shell2Modes.map (actK g)) shell2Modes) ∧
    (∀ g : Fin 24, List.Perm (shell3Modes.map (actK g)) shell3Modes) ∧
    (∀ g : Fin 24, List.Perm (shell123Modes.map (actK g)) shell123Modes) := by
  have h1 := shell_map_perm_of_closed shell1Modes shell1Modes_nodup shell1Modes_closed
  have h2 := shell_map_perm_of_closed shell2Modes shell2Modes_nodup shell2Modes_closed
  have h3 := shell_map_perm_of_closed shell3Modes shell3Modes_nodup shell3Modes_closed
  refine ⟨h1, h2, h3, ?_⟩
  intro g
  simp only [shell123Modes, List.map_append]
  exact ((h1 g).append (h2 g)).append (h3 g)

/-- (3) Unconditional concrete Parseval energy & dissipation decompositions on
    `shell123Modes` (no abstract `hInv` assumption), exact per-shell dissipation
    identities (`D = 1E, 2E, 3E`), and the concrete Poincaré inequality
    `E ≤ D ≤ 3E` on `shell123Modes` for any Fourier field `u : KVec → C3`. -/
theorem abc_o24_shell123_concrete_parseval_and_poincare (u : KVec → C3) :
    modeEnergy shell123Modes u =
      modeEnergy shell123Modes (projField ⟨0, by decide⟩ u) +
      modeEnergy shell123Modes (projField ⟨1, by decide⟩ u) +
      modeEnergy shell123Modes (projField ⟨2, by decide⟩ u) +
      modeEnergy shell123Modes (projField ⟨3, by decide⟩ u) +
      modeEnergy shell123Modes (projField ⟨4, by decide⟩ u) ∧
    modeDiss shell123Modes u =
      modeDiss shell123Modes (projField ⟨0, by decide⟩ u) +
      modeDiss shell123Modes (projField ⟨1, by decide⟩ u) +
      modeDiss shell123Modes (projField ⟨2, by decide⟩ u) +
      modeDiss shell123Modes (projField ⟨3, by decide⟩ u) +
      modeDiss shell123Modes (projField ⟨4, by decide⟩ u) ∧
    modeDiss shell1Modes u = 1 * modeEnergy shell1Modes u ∧
    modeDiss shell2Modes u = 2 * modeEnergy shell2Modes u ∧
    modeDiss shell3Modes u = 3 * modeEnergy shell3Modes u ∧
    modeEnergy shell123Modes u ≤ modeDiss shell123Modes u ∧
    modeDiss shell123Modes u ≤ 3 * modeEnergy shell123Modes u := by
  have hinv := abc_o24_shell123_o24_invariant.2.2.2
  have hpar := abc_o24_concrete_parseval_energy_and_dissipation shell123Modes hinv u
  have hcounts := abc_o24_shell123_exact_counts_and_nodup
  have hd1 : modeDiss shell1Modes u = 1 * modeEnergy shell1Modes u := by
    exact_mod_cast modeDiss_eq_const_mul_energy shell1Modes 1 hcounts.2.2.2.2.2.1 u
  have hd2 : modeDiss shell2Modes u = 2 * modeEnergy shell2Modes u := by
    exact_mod_cast modeDiss_eq_const_mul_energy shell2Modes 2 hcounts.2.2.2.2.2.2.1 u
  have hd3 : modeDiss shell3Modes u = 3 * modeEnergy shell3Modes u := by
    exact_mod_cast modeDiss_eq_const_mul_energy shell3Modes 3 hcounts.2.2.2.2.2.2.2.1 u
  have hlo : modeEnergy shell123Modes u ≤ modeDiss shell123Modes u := by
    have h := modeDiss_ge_const_mul_energy shell123Modes 1
      (fun k hk => by exact_mod_cast (hcounts.2.2.2.2.2.2.2.2 k hk).1) u
    grind
  have hhi : modeDiss shell123Modes u ≤ 3 * modeEnergy shell123Modes u :=
    modeDiss_le_const_mul_energy shell123Modes 3
      (fun k hk => by exact_mod_cast (hcounts.2.2.2.2.2.2.2.2 k hk).2) u
  exact ⟨hpar.1, hpar.2, hd1, hd2, hd3, hlo, hhi⟩

/-- (4) End-to-end unconditional bridge instantiating Part XXVIII's
    `abc_o24_concrete_parseval_uniqueness_Re_lt_1616185` directly on `shell123Modes`
    (with both `hInv` and `hnonzero` discharged concretely), together with the
    concrete Poincaré bound `E ≤ D ≤ 3E` for any `ν > mu22` (`Re < 1.616185`). -/
theorem abc_o24_shell123_end_to_end_parseval_uniqueness_Re_lt_1616185
    (g : Fin 24) (k : KVec) (w : C3)
    (ρ σ : Fin 5)
    (v : KVec → C3) (nu : Rat)
    (c : O24ProjectedCert shell123Modes v)
    (hnu : mu22 < nu)
    (hRealV : ∀ q, v (kNeg q) = (v q).conj)
    (hDivAll : ∀ q, kDotC3 q (v q) = CRat.zero)
    (hSteady : nu * fourierDiss shell123Modes v +
      (trilinearAdvection shell123Modes v v v).re -
      c.B_S.eval v v ≤ 0)
    (vseq : Nat → KVec → C3) (dt : Rat)
    (cseq : ∀ n, O24ProjectedCert shell123Modes (vseq n))
    (hdt : (0 : Rat) < dt)
    (hRealSeq : ∀ n q, vseq n (kNeg q) = (vseq n q).conj)
    (hDivSeq : ∀ n, ∀ q ∈ shell123Modes, kDotC3 q (vseq n q) = CRat.zero)
    (hbal : ∀ n : Nat,
      fourierEnergy shell123Modes (vseq (n + 1)) - fourierEnergy shell123Modes (vseq n) ≤
        -2 * dt * (nu * fourierDiss shell123Modes (vseq (n + 1)) +
          (trilinearAdvection shell123Modes (vseq (n + 1)) (vseq (n + 1)) (vseq (n + 1))).re -
          (cseq (n + 1)).B_S.eval (vseq (n + 1)) (vseq (n + 1)))) :
    let rate : Rat := 2 * (nu - mu22)
    (modeEnergy shell123Modes v ≤ modeDiss shell123Modes v ∧
     modeDiss shell123Modes v ≤ 3 * modeEnergy shell123Modes v) ∧
    (modeInner shell123Modes (actField g v) (actField g v) = modeInner shell123Modes v v ∧
     modeDissInner shell123Modes (actField g v) (actField g v) =
       modeDissInner shell123Modes v v) ∧
    (modeEnergy shell123Modes v =
      modeEnergy shell123Modes (projField ⟨0, by decide⟩ v) +
      modeEnergy shell123Modes (projField ⟨1, by decide⟩ v) +
      modeEnergy shell123Modes (projField ⟨2, by decide⟩ v) +
      modeEnergy shell123Modes (projField ⟨3, by decide⟩ v) +
      modeEnergy shell123Modes (projField ⟨4, by decide⟩ v) ∧
     modeDiss shell123Modes v =
      modeDiss shell123Modes (projField ⟨0, by decide⟩ v) +
      modeDiss shell123Modes (projField ⟨1, by decide⟩ v) +
      modeDiss shell123Modes (projField ⟨2, by decide⟩ v) +
      modeDiss shell123Modes (projField ⟨3, by decide⟩ v) +
      modeDiss shell123Modes (projField ⟨4, by decide⟩ v)) ∧
    (ρ ≠ σ →
      modeInner shell123Modes (projField ρ v) (projField σ v) = 0 ∧
      modeDissInner shell123Modes (projField ρ v) (projField σ v) = 0) ∧
    (kDotC3 k (projField ρ v k) = CRat.zero) ∧
    (projField ρ (projField σ v) k = if ρ = σ then projField ρ v k else c3Zero) ∧
    ((nu - mu22) * fourierEnergy shell123Modes v ≤
       nu * fourierDiss shell123Modes v - c.B_S.eval v v ∧
     trilinearAdvection shell123Modes v v v = CRat.zero ∧
     fourierDiss shell123Modes v = 0 ∧
     fourierEnergy shell123Modes v = 0) ∧
    ((0 : Rat) < rate ∧
     ∀ n : Nat, (1 + rate * dt) ^ n * fourierEnergy shell123Modes (vseq n) ≤
       fourierEnergy shell123Modes (vseq 0)) := by
  have hinv := abc_o24_shell123_o24_invariant.2.2.2
  have hnz : ∀ q ∈ shell123Modes, (1 : Int) ≤ kNormSq q :=
    fun q hq => (abc_o24_shell123_exact_counts_and_nodup.2.2.2.2.2.2.2.2 q hq).1
  have hp := abc_o24_shell123_concrete_parseval_and_poincare v
  have h28 := abc_o24_concrete_parseval_uniqueness_Re_lt_1616185
    g k w ρ σ shell123Modes hinv v nu c hnu hRealV hDivAll hnz hSteady
    vseq dt cseq hdt hRealSeq hDivSeq hbal
  exact ⟨⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩,
         h28.1, h28.2.1, h28.2.2.1, h28.2.2.2.1, h28.2.2.2.2.1,
         h28.2.2.2.2.2.1, h28.2.2.2.2.2.2⟩

end M6Part29O24ConcreteShells123

-- Axiom audits for all 4 public theorems in Part XXIX
#print axioms M6Part29O24ConcreteShells123.abc_o24_shell123_exact_counts_and_nodup
#print axioms M6Part29O24ConcreteShells123.abc_o24_shell123_o24_invariant
#print axioms M6Part29O24ConcreteShells123.abc_o24_shell123_concrete_parseval_and_poincare
#print axioms M6Part29O24ConcreteShells123.abc_o24_shell123_end_to_end_parseval_uniqueness_Re_lt_1616185

-- =============================================================================
-- Part XXX (`namespace M6Part30O24ConcreteA2BasisExtraction`):
--   Concrete `A2` isotypic sector structure on `shell123Modes`:
--     1. Complete vanishing of the `A2` projection on `shell1Modes` (`|k|² = 1`)
--        (in fact, every stabilizer-grouped matrix partial sum `M_{A2}(k, k')`
--        vanishes identically on `shell1Modes`).
--     2. Solenoidal vanishing on `shell3Modes` (`|k|² = 3`) (every partial sum
--        `M_{A2}(k, k') = ± k (k')ᵀ` annihilates transverse vectors), yielding
--        the exact `A2` identity `D_{A2} = 2 · E_{A2}` and the sharpened
--        Poincaré inequality `2 · E_{A2} ≤ D_{A2}` on `shell123Modes` (doubling
--        the concrete Poincaré constant on `A2` from `1` to `2`).
--     3. Explicit nonzero real divergence-free `O24`-equivariant `A2` basis
--        field `a2Basis` supported on `shell2Modes` (`|k|² = 2`), with exact
--        `E = 12 > 0`, `D = 24`, fixed-point property `P_{A2}(a2Basis) = a2Basis`,
--        and exact coordinate extraction `⟨P_{A2} u, a2Basis⟩ = ⟨u, a2Basis⟩`.
--     4. End-to-end bridge combining Part XXIX's `shell123Modes` Parseval &
--        uniqueness theorem (`Re < 1.616185`) with the `A2` vanishing, enhanced
--        Poincaré bound, and coordinate extraction results.
-- =============================================================================

namespace M6Part30O24ConcreteA2BasisExtraction

open NS.SerrinSOSCertC
open NS.SerrinSOSCertC.M6Part23FourierEnergyBridge
open M6Part25O24ParsevalProjection
open M6Part26O24ConcreteLatticeAction
open M6Part27O24ConcreteProjectorAverage
open M6Part28O24ConcreteParsevalAndA2
open M6Part29O24ConcreteShells123

/-- Integer-valued `A2` character `χ_{A2}(g) ∈ {-1, 1}` on `Fin 24`. -/
def chiA2Int (g : Fin 24) : Int :=
  match (classOf24 g).val with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | _ => -1

/-- Zero `3×3` integer matrix. -/
def zeroMat3 : Mat3 :=
  ((0, 0, 0), (0, 0, 0), (0, 0, 0))

/-- Componentwise addition of `3×3` integer matrices. -/
def matAdd (A B : Mat3) : Mat3 :=
  ((A.1.1 + B.1.1, A.1.2.1 + B.1.2.1, A.1.2.2 + B.1.2.2),
   (A.2.1.1 + B.2.1.1, A.2.1.2.1 + B.2.1.2.1, A.2.1.2.2 + B.2.1.2.2),
   (A.2.2.1 + B.2.2.1, A.2.2.2.1 + B.2.2.2.1, A.2.2.2.2 + B.2.2.2.2))

/-- Integer scalar multiplication of a `3×3` integer matrix. -/
def matScaleInt (c : Int) (A : Mat3) : Mat3 :=
  ((c * A.1.1, c * A.1.2.1, c * A.1.2.2),
   (c * A.2.1.1, c * A.2.1.2.1, c * A.2.1.2.2),
   (c * A.2.2.1, c * A.2.2.2.1, c * A.2.2.2.2))

/-- Partial `A2` projector matrix `∑_{g ∈ O24, g⁻¹ k = k'} χ_{A2}(g) R_g`. -/
def partialMatA2 (k k' : KVec) : Mat3 :=
  allFin24.foldr
    (fun g acc =>
      if actK (inv24 g) k == k' then
        matAdd (matScaleInt (chiA2Int g) (o24Mat g)) acc
      else acc)
    zeroMat3

/-- Integer outer product `k (k')ᵀ` as a `3×3` integer matrix. -/
def outerK (k k' : KVec) : Mat3 :=
  ((k.1 * k'.1, k.1 * k'.2.1, k.1 * k'.2.2),
   (k.2.1 * k'.1, k.2.1 * k'.2.1, k.2.1 * k'.2.2),
   (k.2.2 * k'.1, k.2.2 * k'.2.1, k.2.2 * k'.2.2))

/-- Integer-valued basis amplitude for `a2Basis` on `shell2Modes` (`|k|² = 2`). -/
def a2BasisInt (k : KVec) : KVec :=
  match k with
  | (1, 1, 0)   => (0, 0, 1)
  | (1, -1, 0)  => (0, 0, -1)
  | (-1, 1, 0)  => (0, 0, -1)
  | (-1, -1, 0) => (0, 0, 1)
  | (1, 0, 1)   => (0, 1, 0)
  | (1, 0, -1)  => (0, -1, 0)
  | (-1, 0, 1)  => (0, -1, 0)
  | (-1, 0, -1) => (0, 1, 0)
  | (0, 1, 1)   => (1, 0, 0)
  | (0, 1, -1)  => (-1, 0, 0)
  | (0, -1, 1)  => (-1, 0, 0)
  | (0, -1, -1) => (1, 0, 0)
  | _           => (0, 0, 0)

/-- Embed an integer triple `KVec` as a purely real Fourier amplitude `C3`. -/
def kVecToC3 (v : KVec) : C3 :=
  ⟨⟨(v.1 : Rat), 0⟩, ⟨(v.2.1 : Rat), 0⟩, ⟨(v.2.2 : Rat), 0⟩⟩

/-- Explicit real, divergence-free, `O24`-equivariant `A2` basis field supported
    on `shell2Modes` (`|k|² = 2`), generated by the seed `(1, 1, 0) ↦ (0, 0, 1)`. -/
def a2Basis (k : KVec) : C3 :=
  kVecToC3 (a2BasisInt k)

-- -----------------------------------------------------------------------------
-- Internal helpers (algebraic + kernel-decided finite checks)
-- -----------------------------------------------------------------------------

private theorem o24Char_a2_eq_int (g : Fin 24) :
    o24Char ⟨1, by decide⟩ (classOf24 g) = (chiA2Int g : Rat) := by
  revert g
  decide

private theorem c3Add_zero_left (a : C3) : c3Add c3Zero a = a := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Add, c3Zero, CRat.add, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem c3Add_comm (a b : C3) : c3Add a b = c3Add b a := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases ax; cases ay; cases az; cases bx; cases by_; cases bz
      simp only [c3Add, CRat.add]
      congr 1 <;> congr 1 <;> grind

private theorem c3Add_assoc (a b c : C3) :
    c3Add (c3Add a b) c = c3Add a (c3Add b c) := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases c with | mk cx cy cz =>
        cases ax; cases ay; cases az; cases bx; cases by_; cases bz; cases cx; cases cy; cases cz
        simp only [c3Add, CRat.add]
        congr 1 <;> congr 1 <;> grind

private theorem c3Scale_zero_vec (r : Rat) : c3Scale r c3Zero = c3Zero := by
  simp [c3Scale, c3Zero, CRat.zero]

private theorem matMulC3_zero (w : C3) : matMulC3 zeroMat3 w = c3Zero := by
  cases w with | mk x y z =>
    cases x; cases y; cases z
    simp only [matMulC3, zeroMat3, c3Zero, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem matMulC3_add (A B : Mat3) (w : C3) :
    matMulC3 (matAdd A B) w = c3Add (matMulC3 A w) (matMulC3 B w) := by
  cases A with | mk ar1 rest1 =>
    cases rest1 with | mk ar2 ar3 =>
      cases B with | mk br1 rest2 =>
        cases rest2 with | mk br2 br3 =>
          cases w with | mk x y z =>
            cases x; cases y; cases z
            simp only [matMulC3, matAdd, c3Add, CRat.add]
            congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem matMulC3_scaleInt (c : Int) (A : Mat3) (w : C3) :
    matMulC3 (matScaleInt c A) w = c3Scale (c : Rat) (matMulC3 A w) := by
  cases A with | mk r1 rest =>
    cases rest with | mk r2 r3 =>
      cases w with | mk x y z =>
        cases x; cases y; cases z
        simp only [matMulC3, matScaleInt, c3Scale]
        congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem matMulC3_outerK_zero (k k' : KVec) (w : C3)
    (hdiv : kDotC3 k' w = CRat.zero) :
    matMulC3 (outerK k k') w = c3Zero := by
  cases k with | mk k1 kr =>
    cases kr with | mk k2 k3 =>
      cases k' with | mk p1 pr =>
        cases pr with | mk p2 p3 =>
          cases w with | mk x y z =>
            cases x with | mk xr xi =>
              cases y with | mk yr yi =>
                cases z with | mk zr zi =>
                  have hre : (kDotC3 (p1, p2, p3) ⟨⟨xr, xi⟩, ⟨yr, yi⟩, ⟨zr, zi⟩⟩).re = 0 := by
                    rw [hdiv]; rfl
                  have him : (kDotC3 (p1, p2, p3) ⟨⟨xr, xi⟩, ⟨yr, yi⟩, ⟨zr, zi⟩⟩).im = 0 := by
                    rw [hdiv]; rfl
                  simp only [kDotC3, CRat.add, CRat.mul] at hre him
                  simp only [matMulC3, outerK, c3Zero, CRat.zero]
                  congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem foldr_c3Add_filter_split (gs : List (Fin 24)) (u : KVec → C3)
    (k k' : KVec) :
    gs.foldr (fun g acc => c3Add (c3Scale (chiA2Int g : Rat) (actField g u k)) acc) c3Zero =
    c3Add
      (matMulC3
        (gs.foldr
          (fun g acc =>
            if actK (inv24 g) k == k' then
              matAdd (matScaleInt (chiA2Int g) (o24Mat g)) acc
            else acc)
          zeroMat3)
        (u k'))
      (gs.foldr
        (fun g acc =>
          if actK (inv24 g) k == k' then acc
          else c3Add (c3Scale (chiA2Int g : Rat) (actField g u k)) acc)
        c3Zero) := by
  induction gs with
  | nil =>
    simp [matMulC3_zero, c3Add_zero_left]
  | cons g rest ih =>
    simp only [List.foldr_cons]
    by_cases h : (actK (inv24 g) k == k') = true
    · have hk : actK (inv24 g) k = k' := eq_of_beq h
      simp only [h, ite_true]
      rw [ih, matMulC3_add, matMulC3_scaleInt]
      simp only [actField, actC3, hk]
      rw [c3Add_assoc]
    · have hf : (actK (inv24 g) k == k') = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ite_false]
      rw [ih]
      calc c3Add (c3Scale (chiA2Int g : Rat) (actField g u k)) (c3Add _ _)
        = c3Add _ (c3Add (c3Scale (chiA2Int g : Rat) (actField g u k)) _) := by
            rw [← c3Add_assoc, c3Add_comm (c3Scale (chiA2Int g : Rat) (actField g u k)),
                c3Add_assoc]

private theorem foldr_partialMat_filter_ne (gs : List (Fin 24)) (k k' q : KVec)
    (hne : q ≠ k') :
    (gs.filter (fun g => !(actK (inv24 g) k == k'))).foldr
      (fun g macc =>
        if actK (inv24 g) k == q then
          matAdd (matScaleInt (chiA2Int g) (o24Mat g)) macc
        else macc)
      zeroMat3 =
    gs.foldr
      (fun g macc =>
        if actK (inv24 g) k == q then
          matAdd (matScaleInt (chiA2Int g) (o24Mat g)) macc
        else macc)
      zeroMat3 := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.filter_cons, List.foldr_cons]
    by_cases h1 : (actK (inv24 g) k == k') = true
    · have h2 : (actK (inv24 g) k == q) = false := by
        have hk' : actK (inv24 g) k = k' := eq_of_beq h1
        rw [hk']
        exact beq_false_of_ne (Ne.symm hne)
      rw [h1, h2]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ih]
    · have hf1 : (actK (inv24 g) k == k') = false := Bool.eq_false_iff.mpr h1
      rw [hf1]
      simp only [Bool.not_false, ite_true, List.foldr_cons, ih]

private theorem foldr_c3Add_group_by_modes (modes : List KVec) (hnd : modes.Nodup)
    (gs : List (Fin 24)) (u : KVec → C3) (k : KVec)
    (hmem : ∀ g ∈ gs, actK (inv24 g) k ∈ modes) :
    gs.foldr (fun g acc => c3Add (c3Scale (chiA2Int g : Rat) (actField g u k)) acc) c3Zero =
    modes.foldr
      (fun k' acc =>
        c3Add
          (matMulC3
            (gs.foldr
              (fun g macc =>
                if actK (inv24 g) k == k' then
                  matAdd (matScaleInt (chiA2Int g) (o24Mat g)) macc
                else macc)
              zeroMat3)
            (u k'))
          acc)
      c3Zero := by
  induction modes generalizing gs with
  | nil =>
    cases gs with
    | nil => rfl
    | cons g _ =>
      exact absurd (hmem g (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons k' ks ih =>
    have ⟨hk'_not_in, hnd_ks⟩ := List.nodup_cons.mp hnd
    simp only [List.foldr_cons]
    rw [foldr_c3Add_filter_split gs u k k']
    congr 1
    let gs' := gs.filter (fun g => !(actK (inv24 g) k == k'))
    have hfilt :
        gs.foldr
          (fun g acc =>
            if actK (inv24 g) k == k' then acc
            else c3Add (c3Scale (chiA2Int g : Rat) (actField g u k)) acc)
          c3Zero =
        gs'.foldr
          (fun g acc => c3Add (c3Scale (chiA2Int g : Rat) (actField g u k)) acc)
          c3Zero := by
      dsimp only [gs']
      clear ih hmem hk'_not_in hnd_ks
      induction gs with
      | nil => rfl
      | cons g rest ihr =>
        simp only [List.foldr_cons, List.filter_cons]
        by_cases h : (actK (inv24 g) k == k') = true
        · rw [h]; simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, ihr]
        · have hf : (actK (inv24 g) k == k') = false := Bool.eq_false_iff.mpr h
          rw [hf]; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
                              List.foldr_cons, ihr]
    rw [hfilt]
    have hmem' : ∀ g ∈ gs', actK (inv24 g) k ∈ ks := by
      intro g hg
      have ⟨hgin, hne_b⟩ := List.mem_filter.mp hg
      have hin := hmem g hgin
      rcases List.mem_cons.mp hin with heq | hks
      · simp [heq] at hne_b
      · exact hks
    rw [ih hnd_ks gs' hmem']
    have hfold_eq :
        ∀ (qs : List KVec), (∀ q ∈ qs, q ≠ k') →
        qs.foldr
          (fun q acc =>
            c3Add
              (matMulC3
                (gs'.foldr
                  (fun g macc =>
                    if actK (inv24 g) k == q then
                      matAdd (matScaleInt (chiA2Int g) (o24Mat g)) macc
                    else macc)
                  zeroMat3)
                (u q))
              acc)
          c3Zero =
        qs.foldr
          (fun q acc =>
            c3Add
              (matMulC3
                (gs.foldr
                  (fun g macc =>
                    if actK (inv24 g) k == q then
                      matAdd (matScaleInt (chiA2Int g) (o24Mat g)) macc
                    else macc)
                  zeroMat3)
                (u q))
              acc)
          c3Zero := by
      intro qs hqs
      induction qs with
      | nil => rfl
      | cons q rest ihr =>
        simp only [List.foldr_cons]
        have hqne : q ≠ k' := hqs q (List.mem_cons_self ..)
        rw [foldr_partialMat_filter_ne gs k k' q hqne]
        rw [ihr (fun r hr => hqs r (List.mem_cons_of_mem q hr))]
    exact hfold_eq ks (fun q hq heq => hk'_not_in (heq ▸ hq))

private theorem projField_a2_eq_grouped (modes : List KVec) (hnd : modes.Nodup)
    (u : KVec → C3) (k : KVec)
    (hmem : ∀ g : Fin 24, actK (inv24 g) k ∈ modes) :
    projField ⟨1, by decide⟩ u k =
      c3Scale ((o24DimFin ⟨1, by decide⟩ : Rat) / 24)
        (modes.foldr (fun k' acc => c3Add (matMulC3 (partialMatA2 k k') (u k')) acc) c3Zero) := by
  simp only [projField, sumFin24]
  congr 1
  have hchar :
      allFin24.foldr
        (fun g acc => c3Add (c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (actField g u k)) acc)
        c3Zero =
      allFin24.foldr
        (fun g acc => c3Add (c3Scale (chiA2Int g : Rat) (actField g u k)) acc)
        c3Zero := by
    congr 1
    funext g acc
    rw [o24Char_a2_eq_int g]
  rw [hchar]
  exact foldr_c3Add_group_by_modes modes hnd allFin24 u k (fun g _ => hmem g)

private theorem shell1_nodup : shell1Modes.Nodup := by decide
private theorem shell3_nodup : shell3Modes.Nodup := by decide

private theorem shell1_inv_closed (k : KVec) (hk : k ∈ shell1Modes) (g : Fin 24) :
    actK (inv24 g) k ∈ shell1Modes := by
  revert k hk g
  decide

private theorem shell3_inv_closed (k : KVec) (hk : k ∈ shell3Modes) (g : Fin 24) :
    actK (inv24 g) k ∈ shell3Modes := by
  revert k hk g
  decide

private theorem shell1_partialMatA2_zero (k k' : KVec)
    (hk : k ∈ shell1Modes) (hk' : k' ∈ shell1Modes) :
    partialMatA2 k k' = zeroMat3 := by
  have hall : (shell1Modes.all fun a => shell1Modes.all fun b =>
      partialMatA2 a b == zeroMat3) = true := by decide
  rw [List.all_eq_true] at hall
  have h := hall k hk
  rw [List.all_eq_true] at h
  exact eq_of_beq (h k' hk')

private theorem shell3_partialMatA2_rank1 (k k' : KVec)
    (hk : k ∈ shell3Modes) (hk' : k' ∈ shell3Modes) :
    partialMatA2 k k' = outerK k k' ∨ partialMatA2 k k' = matScaleInt (-1) (outerK k k') := by
  have hall : (shell3Modes.all fun a => shell3Modes.all fun b =>
      (partialMatA2 a b == outerK a b) ||
      (partialMatA2 a b == matScaleInt (-1) (outerK a b))) = true := by decide
  rw [List.all_eq_true] at hall
  have h := hall k hk
  rw [List.all_eq_true] at h
  have hb := h k' hk'
  rcases Bool.or_eq_true_iff.mp hb with h1 | h2
  · exact Or.inl (eq_of_beq h1)
  · exact Or.inr (eq_of_beq h2)

private theorem shell3_a2_solenoidal_vanishes (u : KVec → C3)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    ∀ k ∈ shell3Modes, projField ⟨1, by decide⟩ u k = c3Zero := by
  intro k hk
  rw [projField_a2_eq_grouped shell3Modes shell3_nodup u k (shell3_inv_closed k hk)]
  have hzero :
      ∀ (qs : List KVec), (∀ k' ∈ qs, k' ∈ shell3Modes) →
      qs.foldr (fun k' acc => c3Add (matMulC3 (partialMatA2 k k') (u k')) acc) c3Zero = c3Zero := by
    intro qs hqs
    induction qs with
    | nil => rfl
    | cons k' rest ih =>
      simp only [List.foldr_cons]
      have hk' : k' ∈ shell3Modes := hqs k' (List.mem_cons_self ..)
      have hterm : matMulC3 (partialMatA2 k k') (u k') = c3Zero := by
        rcases shell3_partialMatA2_rank1 k k' hk hk' with heq | heq
        · rw [heq]; exact matMulC3_outerK_zero k k' (u k') (hDiv k')
        · rw [heq, matMulC3_scaleInt, matMulC3_outerK_zero k k' (u k') (hDiv k'),
              c3Scale_zero_vec]
      rw [hterm, c3Add_zero_left, ih (fun q hq => hqs q (List.mem_cons_of_mem k' hq))]
  rw [hzero shell3Modes (fun _ h => h), c3Scale_zero_vec]

private theorem modeEnergy_zero_of_eq_zero (modes : List KVec) (u : KVec → C3)
    (h : ∀ k ∈ modes, u k = c3Zero) :
    modeEnergy modes u = 0 := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeEnergy, modeInner, List.foldr_cons] at ih ⊢
    rw [h k (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem k hq))]
    simp only [c3RealInner, c3Zero, CRat.zero]
    grind

private theorem modeEnergy_append (l₁ l₂ : List KVec) (u : KVec → C3) :
    modeEnergy (l₁ ++ l₂) u = modeEnergy l₁ u + modeEnergy l₂ u := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, modeEnergy, modeInner, List.foldr_nil]
    grind
  | cons k ks ih =>
    simp only [List.cons_append, modeEnergy, modeInner, List.foldr_cons] at ih ⊢
    rw [ih]
    grind

private theorem modeDiss_append (l₁ l₂ : List KVec) (u : KVec → C3) :
    modeDiss (l₁ ++ l₂) u = modeDiss l₁ u + modeDiss l₂ u := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, modeDiss, modeDissInner, List.foldr_nil]
    grind
  | cons k ks ih =>
    simp only [List.cons_append, modeDiss, modeDissInner, List.foldr_cons] at ih ⊢
    rw [ih]
    grind

private theorem kVecToC3_div_zero (k v : KVec) (h : k.1 * v.1 + k.2.1 * v.2.1 + k.2.2 * v.2.2 = 0) :
    kDotC3 k (kVecToC3 v) = CRat.zero := by
  simp only [kDotC3, kVecToC3, CRat.add, CRat.mul, CRat.zero]
  have hr : (k.1 : Rat) * (v.1 : Rat) + (k.2.1 : Rat) * (v.2.1 : Rat) + (k.2.2 : Rat) * (v.2.2 : Rat) = 0 := by
    exact_mod_cast h
  congr 1 <;> grind

private theorem kVecToC3_conj (v : KVec) : (kVecToC3 v).conj = kVecToC3 v := by
  simp [kVecToC3, C3.conj, CRat.conj]

private theorem actC3_kVecToC3 (g : Fin 24) (v : KVec) :
    actC3 g (kVecToC3 v) = kVecToC3 (actK g v) := by
  simp only [actC3, actK, matMulC3, matMulVec, dot3, kVecToC3]
  congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem c3Scale_int_kVecToC3 (c : Int) (v : KVec) :
    c3Scale (c : Rat) (kVecToC3 v) = kVecToC3 (c * v.1, c * v.2.1, c * v.2.2) := by
  simp only [c3Scale, kVecToC3]
  congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem a2BasisInt_div_shell2 (k : KVec) (hk : k ∈ shell2Modes) :
    k.1 * (a2BasisInt k).1 + k.2.1 * (a2BasisInt k).2.1 + k.2.2 * (a2BasisInt k).2.2 = 0 := by
  revert k hk; decide

private theorem a2BasisInt_real_shell2 (k : KVec) (hk : k ∈ shell2Modes) :
    a2BasisInt (kNeg k) = a2BasisInt k := by
  revert k hk; decide

private theorem a2BasisInt_equiv_shell2 (g : Fin 24) (k : KVec) (hk : k ∈ shell2Modes) :
    actK g (a2BasisInt (actK (inv24 g) k)) =
      (chiA2Int g * (a2BasisInt k).1,
       chiA2Int g * (a2BasisInt k).2.1,
       chiA2Int g * (a2BasisInt k).2.2) := by
  revert g k hk; decide

private theorem a2BasisInt_eq_zero_of_not_shell2 (k : KVec) (hk : k ∉ shell2Modes) :
    a2BasisInt k = (0, 0, 0) := by
  unfold a2BasisInt
  cases k with | mk x rest =>
    cases rest with | mk y z =>
      by_cases h1 : (x = 1 ∧ y = 1 ∧ z = 0)
      · exact absurd (by rcases h1 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h2 : (x = 1 ∧ y = -1 ∧ z = 0)
      · exact absurd (by rcases h2 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h3 : (x = -1 ∧ y = 1 ∧ z = 0)
      · exact absurd (by rcases h3 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h4 : (x = -1 ∧ y = -1 ∧ z = 0)
      · exact absurd (by rcases h4 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h5 : (x = 1 ∧ y = 0 ∧ z = 1)
      · exact absurd (by rcases h5 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h6 : (x = 1 ∧ y = 0 ∧ z = -1)
      · exact absurd (by rcases h6 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h7 : (x = -1 ∧ y = 0 ∧ z = 1)
      · exact absurd (by rcases h7 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h8 : (x = -1 ∧ y = 0 ∧ z = -1)
      · exact absurd (by rcases h8 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h9 : (x = 0 ∧ y = 1 ∧ z = 1)
      · exact absurd (by rcases h9 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h10 : (x = 0 ∧ y = 1 ∧ z = -1)
      · exact absurd (by rcases h10 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h11 : (x = 0 ∧ y = -1 ∧ z = 1)
      · exact absurd (by rcases h11 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h12 : (x = 0 ∧ y = -1 ∧ z = -1)
      · exact absurd (by rcases h12 with ⟨rfl, rfl, rfl⟩; decide) hk
      split <;> simp_all

private theorem a2Basis_eq_zero_of_not_shell2 (k : KVec) (hk : k ∉ shell2Modes) :
    a2Basis k = c3Zero := by
  simp [a2Basis, a2BasisInt_eq_zero_of_not_shell2 k hk, kVecToC3, c3Zero, CRat.zero]

private theorem shell2_neg_closed (k : KVec) (hk : k ∈ shell2Modes) :
    kNeg k ∈ shell2Modes := by
  revert k hk; decide

private theorem shell2_actK_inv_closed (g : Fin 24) (k : KVec) (hk : k ∈ shell2Modes) :
    actK (inv24 g) k ∈ shell2Modes := by
  revert g k hk; decide

private theorem inv24_involutive (g : Fin 24) : inv24 (inv24 g) = g := by
  revert g; decide

private theorem c3RealInner_kVecToC3 (v : KVec) :
    c3RealInner (kVecToC3 v) (kVecToC3 v) = ((v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2 : Int) : Rat) := by
  simp only [c3RealInner, kVecToC3]
  push_cast
  grind

private theorem modeEnergy_a2Basis_int (modes : List KVec) :
    modeEnergy modes a2Basis =
      ((modes.foldr (fun k acc =>
        let v := a2BasisInt k
        (v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2) + acc) 0 : Int) : Rat) := by
  induction modes with
  | nil => simp [modeEnergy, modeInner]
  | cons k ks ih =>
    simp only [modeEnergy, modeInner, List.foldr_cons] at ih ⊢
    rw [ih, a2Basis, c3RealInner_kVecToC3]
    push_cast
    rfl

private theorem modeDiss_a2Basis_int (modes : List KVec) :
    modeDiss modes a2Basis =
      ((modes.foldr (fun k acc =>
        let v := a2BasisInt k
        kNormSq k * (v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2) + acc) 0 : Int) : Rat) := by
  induction modes with
  | nil => simp [modeDiss, modeDissInner]
  | cons k ks ih =>
    simp only [modeDiss, modeDissInner, List.foldr_cons] at ih ⊢
    rw [ih, a2Basis, c3RealInner_kVecToC3]
    push_cast
    rfl

private theorem a2Basis_energy_val : modeEnergy shell123Modes a2Basis = 12 := by
  rw [modeEnergy_a2Basis_int]
  have h : (shell123Modes.foldr (fun k acc =>
    let v := a2BasisInt k
    (v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2) + acc) 0 : Int) = 12 := by decide
  rw [h]
  rfl

private theorem a2Basis_diss_val : modeDiss shell123Modes a2Basis = 24 := by
  rw [modeDiss_a2Basis_int]
  have h : (shell123Modes.foldr (fun k acc =>
    let v := a2BasisInt k
    kNormSq k * (v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2) + acc) 0 : Int) = 24 := by decide
  rw [h]
  rfl

private theorem foldr_c3Add_const_len (xs : List (Fin 24)) (c : C3) :
    xs.foldr (fun _ acc => c3Add c acc) c3Zero = c3Scale (xs.length : Rat) c := by
  induction xs with
  | nil =>
    cases c with | mk x y z =>
      cases x; cases y; cases z
      simp only [List.foldr_nil, List.length_nil, c3Zero, c3Scale, CRat.zero]
      congr 1 <;> congr 1 <;> grind
  | cons _ rest ih =>
    simp only [List.foldr_cons, List.length_cons, ih]
    cases c with | mk x y z =>
      cases x; cases y; cases z
      simp only [c3Add, c3Scale, CRat.add]
      congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem sumFin24_const (c : C3) :
    allFin24.foldr (fun _ acc => c3Add c acc) c3Zero = c3Scale 24 c := by
  rw [foldr_c3Add_const_len]
  have hlen : allFin24.length = 24 := by simp [allFin24]
  rw [hlen]
  rfl

private theorem c3Scale_char_sq_a2 (g : Fin 24) (v : C3) :
    c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g))
      (c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) v) = v := by
  have hsq : chiA2Int g * chiA2Int g = 1 := by revert g; decide
  have hsqr : o24Char ⟨1, by decide⟩ (classOf24 g) * o24Char ⟨1, by decide⟩ (classOf24 g) = 1 := by
    rw [o24Char_a2_eq_int g]
    exact_mod_cast hsq
  cases v with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Scale]
    congr 1 <;> congr 1 <;> (rw [← Rat.mul_assoc, hsqr, Rat.one_mul])

-- -----------------------------------------------------------------------------
-- Public Theorems (Part XXX)
-- -----------------------------------------------------------------------------

/-- (1) For every Fourier field `u : KVec → C3` (in particular, every
    divergence-free field), the `A2` isotypic projection (`ρ = 1`) vanishes
    identically on `shell1Modes` (`|k|² = 1`). -/
theorem abc_o24_shell1_a2_solenoidal_vanishes (u : KVec → C3)
    (_hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    ∀ k ∈ shell1Modes, projField ⟨1, by decide⟩ u k = c3Zero := by
  intro k hk
  rw [projField_a2_eq_grouped shell1Modes shell1_nodup u k (shell1_inv_closed k hk)]
  have hzero :
      ∀ (qs : List KVec), (∀ k' ∈ qs, k' ∈ shell1Modes) →
      qs.foldr (fun k' acc => c3Add (matMulC3 (partialMatA2 k k') (u k')) acc) c3Zero = c3Zero := by
    intro qs hqs
    induction qs with
    | nil => rfl
    | cons k' rest ih =>
      simp only [List.foldr_cons]
      have hk' : k' ∈ shell1Modes := hqs k' (List.mem_cons_self ..)
      rw [shell1_partialMatA2_zero k k' hk hk', matMulC3_zero, c3Add_zero_left,
          ih (fun q hq => hqs q (List.mem_cons_of_mem k' hq))]
  rw [hzero shell1Modes (fun _ h => h), c3Scale_zero_vec]

/-- (2) Enhanced concrete Poincaré bound on the `A2` sector of `shell123Modes`:
    for any divergence-free Fourier field `u : KVec → C3`, the `A2` projection
    vanishes identically on BOTH `shell1Modes` (`|k|² = 1`) and `shell3Modes`
    (`|k|² = 3`), yielding the exact identity `D_{A2} = 2 · E_{A2}` and in
    particular the sharpened Poincaré inequality `2 · E_{A2} ≤ D_{A2}`. -/
theorem abc_o24_shell123_a2_enhanced_poincare (u : KVec → C3)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    modeEnergy shell1Modes (projField ⟨1, by decide⟩ u) = 0 ∧
    modeEnergy shell3Modes (projField ⟨1, by decide⟩ u) = 0 ∧
    modeDiss shell123Modes (projField ⟨1, by decide⟩ u) =
      2 * modeEnergy shell123Modes (projField ⟨1, by decide⟩ u) ∧
    2 * modeEnergy shell123Modes (projField ⟨1, by decide⟩ u) ≤
      modeDiss shell123Modes (projField ⟨1, by decide⟩ u) := by
  let p := projField ⟨1, by decide⟩ u
  have h1z : modeEnergy shell1Modes p = 0 :=
    modeEnergy_zero_of_eq_zero shell1Modes p (abc_o24_shell1_a2_solenoidal_vanishes u hDiv)
  have h3z : modeEnergy shell3Modes p = 0 :=
    modeEnergy_zero_of_eq_zero shell3Modes p (shell3_a2_solenoidal_vanishes u hDiv)
  have hp29 := abc_o24_shell123_concrete_parseval_and_poincare p
  have hd1 : modeDiss shell1Modes p = 0 := by rw [hp29.2.2.1, h1z]; grind
  have hd3 : modeDiss shell3Modes p = 0 := by rw [hp29.2.2.2.2.1, h3z]; grind
  have hd2 : modeDiss shell2Modes p = 2 * modeEnergy shell2Modes p := hp29.2.2.2.1
  have hE123 : modeEnergy shell123Modes p = modeEnergy shell2Modes p := by
    simp only [shell123Modes, modeEnergy_append, h1z, h3z]
    grind
  have hD123 : modeDiss shell123Modes p = modeDiss shell2Modes p := by
    simp only [shell123Modes, modeDiss_append, hd1, hd3]
    grind
  have heq : modeDiss shell123Modes p = 2 * modeEnergy shell123Modes p := by
    rw [hD123, hE123, hd2]
  have hle : 2 * modeEnergy shell123Modes p ≤ modeDiss shell123Modes p := by
    rw [heq]
    exact Rat.le_refl
  exact ⟨h1z, h3z, heq, hle⟩

/-- (3) Explicit nonzero real divergence-free `O24`-equivariant `A2` basis field
    `a2Basis` supported on `shell2Modes` (`|k|² = 2`), with exact energy `12 > 0`,
    dissipation `24`, fixed-point property `P_{A2}(a2Basis) = a2Basis`, and exact
    coordinate-extraction identity `⟨P_{A2} u, a2Basis⟩ = ⟨u, a2Basis⟩`. -/
theorem abc_o24_shell23_a2_explicit_basis_and_coordinates (u : KVec → C3) :
    (∀ k, kDotC3 k (a2Basis k) = CRat.zero) ∧
    (∀ k, a2Basis (kNeg k) = (a2Basis k).conj) ∧
    (∀ g : Fin 24, ∀ k,
      actField g a2Basis k =
        c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (a2Basis k)) ∧
    (∀ k, projField ⟨1, by decide⟩ a2Basis k = a2Basis k) ∧
    modeEnergy shell123Modes a2Basis = 12 ∧
    (0 : Rat) < modeEnergy shell123Modes a2Basis ∧
    modeDiss shell123Modes a2Basis = 24 ∧
    modeInner shell123Modes (projField ⟨1, by decide⟩ u) a2Basis =
      modeInner shell123Modes u a2Basis := by
  have hdiv : ∀ k, kDotC3 k (a2Basis k) = CRat.zero := by
    intro k
    by_cases hk : k ∈ shell2Modes
    · exact kVecToC3_div_zero k (a2BasisInt k) (a2BasisInt_div_shell2 k hk)
    · rw [a2Basis_eq_zero_of_not_shell2 k hk]
      simp only [kDotC3, c3Zero, CRat.zero, CRat.add, CRat.mul]
      congr 1 <;> grind
  have hreal : ∀ k, a2Basis (kNeg k) = (a2Basis k).conj := by
    intro k
    by_cases hk : k ∈ shell2Modes
    · rw [a2Basis, a2Basis, a2BasisInt_real_shell2 k hk, kVecToC3_conj]
    · have hnk : kNeg k ∉ shell2Modes := by
        intro h
        have hback := shell2_neg_closed (kNeg k) h
        have hnn : kNeg (kNeg k) = k := by cases k with | mk a b => cases b; simp [kNeg]
        exact hk (hnn ▸ hback)
      rw [a2Basis_eq_zero_of_not_shell2 k hk, a2Basis_eq_zero_of_not_shell2 (kNeg k) hnk]
      simp only [c3Zero, C3.conj, CRat.zero, CRat.conj]
      congr 1 <;> congr 1 <;> grind
  have hequiv : ∀ g : Fin 24, ∀ k,
      actField g a2Basis k =
        c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (a2Basis k) := by
    intro g k
    by_cases hk : k ∈ shell2Modes
    · simp only [actField, a2Basis, o24Char_a2_eq_int g]
      rw [actC3_kVecToC3, c3Scale_int_kVecToC3, a2BasisInt_equiv_shell2 g k hk]
    · have hgk : actK (inv24 g) k ∉ shell2Modes := by
        intro h
        have hinv := (abc_o24_concrete_inverse_and_shell_closure.2.1 g k).2
        have hback := shell2_actK_inv_closed (inv24 g) (actK (inv24 g) k) h
        rw [inv24_involutive g, hinv] at hback
        exact hk hback
      simp only [actField, actC3]
      rw [a2Basis_eq_zero_of_not_shell2 k hk, a2Basis_eq_zero_of_not_shell2 (actK (inv24 g) k) hgk]
      simp only [matMulC3, c3Zero, CRat.zero, c3Scale]
      congr 1 <;> congr 1 <;> grind
  have hfixed : ∀ k, projField ⟨1, by decide⟩ a2Basis k = a2Basis k := by
    intro k
    simp only [projField, sumFin24]
    have hterm :
        allFin24.foldr
          (fun g acc =>
            c3Add (c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (actField g a2Basis k)) acc)
          c3Zero =
        allFin24.foldr (fun _ acc => c3Add (a2Basis k) acc) c3Zero := by
      congr 1; funext g acc
      rw [hequiv g k, c3Scale_char_sq_a2 g (a2Basis k)]
    rw [hterm, sumFin24_const (a2Basis k)]
    have hdim : ((o24DimFin ⟨1, by decide⟩ : Rat) / 24) * 24 = 1 := by
      change ((1 : Rat) / 24) * 24 = 1
      grind
    cases h : a2Basis k with | mk x y z =>
      cases x; cases y; cases z
      simp only [c3Scale]
      congr 1 <;> congr 1 <;> (rw [← Rat.mul_assoc, hdim, Rat.one_mul])
  have hE : modeEnergy shell123Modes a2Basis = 12 := a2Basis_energy_val
  have hEpos : (0 : Rat) < modeEnergy shell123Modes a2Basis := by
    rw [hE]; decide
  have hD : modeDiss shell123Modes a2Basis = 24 := a2Basis_diss_val
  have hcoord :
      modeInner shell123Modes (projField ⟨1, by decide⟩ u) a2Basis =
        modeInner shell123Modes u a2Basis := by
    have hinv := abc_o24_shell123_o24_invariant.2.2.2
    have hsa := (abc_o24_projField_self_adjoint_and_orthogonal shell123Modes hinv u a2Basis).1
      ⟨1, by decide⟩
    rw [hsa.1]
    have hfeq : projField ⟨1, by decide⟩ a2Basis = a2Basis := funext hfixed
    rw [hfeq]
  exact ⟨hdiv, hreal, hequiv, hfixed, hE, hEpos, hD, hcoord⟩

/-- (4) End-to-end enhanced bridge combining Part XXIX's `shell123Modes`
    concrete Parseval & uniqueness theorem (`Re < 1.616185`) with the concrete
    `A2` vanishing on `shell1Modes` and `shell3Modes`, the sharpened Poincaré
    bound `2 · E_{A2} ≤ D_{A2}` (and exact equality `D_{A2} = 2 · E_{A2}`),
    and explicit `A2` basis coordinate extraction. -/
theorem abc_o24_shell123_a2_end_to_end_enhanced_bridge_Re_lt_1616185
    (g : Fin 24) (k : KVec) (w : C3)
    (ρ σ : Fin 5)
    (v : KVec → C3) (nu : Rat)
    (c : O24ProjectedCert shell123Modes v)
    (hnu : mu22 < nu)
    (hRealV : ∀ q, v (kNeg q) = (v q).conj)
    (hDivAll : ∀ q, kDotC3 q (v q) = CRat.zero)
    (hSteady : nu * fourierDiss shell123Modes v +
      (trilinearAdvection shell123Modes v v v).re -
      c.B_S.eval v v ≤ 0)
    (vseq : Nat → KVec → C3) (dt : Rat)
    (cseq : ∀ n, O24ProjectedCert shell123Modes (vseq n))
    (hdt : (0 : Rat) < dt)
    (hRealSeq : ∀ n q, vseq n (kNeg q) = (vseq n q).conj)
    (hDivSeq : ∀ n, ∀ q ∈ shell123Modes, kDotC3 q (vseq n q) = CRat.zero)
    (hbal : ∀ n : Nat,
      fourierEnergy shell123Modes (vseq (n + 1)) - fourierEnergy shell123Modes (vseq n) ≤
        -2 * dt * (nu * fourierDiss shell123Modes (vseq (n + 1)) +
          (trilinearAdvection shell123Modes (vseq (n + 1)) (vseq (n + 1)) (vseq (n + 1))).re -
          (cseq (n + 1)).B_S.eval (vseq (n + 1)) (vseq (n + 1)))) :
    let rate : Rat := 2 * (nu - mu22)
    (∀ q ∈ shell1Modes, projField ⟨1, by decide⟩ v q = c3Zero) ∧
    (modeEnergy shell1Modes (projField ⟨1, by decide⟩ v) = 0 ∧
     modeEnergy shell3Modes (projField ⟨1, by decide⟩ v) = 0 ∧
     modeDiss shell123Modes (projField ⟨1, by decide⟩ v) =
       2 * modeEnergy shell123Modes (projField ⟨1, by decide⟩ v) ∧
     2 * modeEnergy shell123Modes (projField ⟨1, by decide⟩ v) ≤
       modeDiss shell123Modes (projField ⟨1, by decide⟩ v)) ∧
    (modeEnergy shell123Modes a2Basis = 12 ∧
     (0 : Rat) < modeEnergy shell123Modes a2Basis ∧
     modeDiss shell123Modes a2Basis = 24 ∧
     modeInner shell123Modes (projField ⟨1, by decide⟩ v) a2Basis =
       modeInner shell123Modes v a2Basis) ∧
    ((nu - mu22) * fourierEnergy shell123Modes v ≤
       nu * fourierDiss shell123Modes v - c.B_S.eval v v ∧
     trilinearAdvection shell123Modes v v v = CRat.zero ∧
     fourierDiss shell123Modes v = 0 ∧
     fourierEnergy shell123Modes v = 0) ∧
    ((0 : Rat) < rate ∧
     ∀ n : Nat, (1 + rate * dt) ^ n * fourierEnergy shell123Modes (vseq n) ≤
       fourierEnergy shell123Modes (vseq 0)) := by
  have h1 := abc_o24_shell1_a2_solenoidal_vanishes v hDivAll
  have h2 := abc_o24_shell123_a2_enhanced_poincare v hDivAll
  have h3 := abc_o24_shell23_a2_explicit_basis_and_coordinates v
  have h29 := abc_o24_shell123_end_to_end_parseval_uniqueness_Re_lt_1616185
    g k w ρ σ v nu c hnu hRealV hDivAll hSteady
    vseq dt cseq hdt hRealSeq hDivSeq hbal
  exact ⟨h1, h2, ⟨h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2⟩,
         h29.2.2.2.2.2.2.1, h29.2.2.2.2.2.2.2⟩

end M6Part30O24ConcreteA2BasisExtraction

-- Axiom audits for all 4 public theorems in Part XXX
#print axioms M6Part30O24ConcreteA2BasisExtraction.abc_o24_shell1_a2_solenoidal_vanishes
#print axioms M6Part30O24ConcreteA2BasisExtraction.abc_o24_shell123_a2_enhanced_poincare
#print axioms M6Part30O24ConcreteA2BasisExtraction.abc_o24_shell23_a2_explicit_basis_and_coordinates
#print axioms M6Part30O24ConcreteA2BasisExtraction.abc_o24_shell123_a2_end_to_end_enhanced_bridge_Re_lt_1616185

-- =============================================================================
-- Part XXXI (`namespace M6Part31O24ConcreteA2Shell2Completeness`):
--   Complete 2D real solenoidal `A2` basis, orthogonality, exact coordinate
--   expansion, and exact Parseval decomposition on `shell123Modes`:
--     1. Construct the second independent real solenoidal `O24`-equivariant
--        `A2` basis field `a2BasisOdd : KVec → C3` supported on `shell2Modes`
--        (`|k|² = 2`), generated by the odd imaginary seed
--        `(1, 1, 0) ↦ (i, -i, 0)`, with exact energy `24`, dissipation `48`,
--        fixed-point property `P_{A2}(a2BasisOdd) = a2BasisOdd`, and exact
--        `L²`/`H¹` orthogonality to Part XXX's `a2Basis`.
--     2. Exact 2D completeness theorem: for every real solenoidal Fourier field
--        `u : KVec → C3` and every `k ∈ shell123Modes`,
--          `P_{A2}(u)(k) = a2Coord1 u · a2Basis k + a2Coord2 u · a2BasisOdd k`,
--        where `a2Coord1 u = ⟨u, a2Basis⟩ / 12` and
--              `a2Coord2 u = ⟨u, a2BasisOdd⟩ / 24`.
--     3. Exact 2D Parseval identities for energy and dissipation on
--        `shell123Modes`:
--          `E(P_{A2} u) = 12 · c₁² + 24 · c₂²`,
--          `D(P_{A2} u) = 24 · c₁² + 48 · c₂²`.
--     4. End-to-end bridge combining (1)–(3) with Part XXX's
--        `abc_o24_shell123_a2_end_to_end_enhanced_bridge_Re_lt_1616185`
--        for any `ν > mu22` (`Re < 1.616185`).
-- =============================================================================

namespace M6Part31O24ConcreteA2Shell2Completeness

open NS.SerrinSOSCertC
open NS.SerrinSOSCertC.M6Part23FourierEnergyBridge
open M6Part25O24ParsevalProjection
open M6Part26O24ConcreteLatticeAction
open M6Part27O24ConcreteProjectorAverage
open M6Part28O24ConcreteParsevalAndA2
open M6Part29O24ConcreteShells123
open M6Part30O24ConcreteA2BasisExtraction

/-- Integer-valued imaginary-part amplitude for `a2BasisOdd` on `shell2Modes`
    (`|k|² = 2`), generated by `(1, 1, 0) ↦ (1, -1, 0)` with character `χ_{A2}`. -/
def a2BasisOddInt (k : KVec) : KVec :=
  match k with
  | (1, 1, 0)   => (1, -1, 0)
  | (1, -1, 0)  => (1, 1, 0)
  | (-1, 1, 0)  => (-1, -1, 0)
  | (-1, -1, 0) => (-1, 1, 0)
  | (1, 0, 1)   => (-1, 0, 1)
  | (1, 0, -1)  => (-1, 0, -1)
  | (-1, 0, 1)  => (1, 0, 1)
  | (-1, 0, -1) => (1, 0, -1)
  | (0, 1, 1)   => (0, 1, -1)
  | (0, 1, -1)  => (0, 1, 1)
  | (0, -1, 1)  => (0, -1, -1)
  | (0, -1, -1) => (0, -1, 1)
  | _           => (0, 0, 0)

/-- Embed an integer triple `KVec` as a purely imaginary Fourier amplitude `C3`. -/
def kVecToImagC3 (v : KVec) : C3 :=
  ⟨⟨0, (v.1 : Rat)⟩, ⟨0, (v.2.1 : Rat)⟩, ⟨0, (v.2.2 : Rat)⟩⟩

/-- Second independent real, divergence-free, `O24`-equivariant `A2` basis field
    supported on `shell2Modes` (`|k|² = 2`), generated by the odd imaginary seed
    `(1, 1, 0) ↦ (i, -i, 0)`. -/
def a2BasisOdd (k : KVec) : C3 :=
  kVecToImagC3 (a2BasisOddInt k)

/-- Explicit first `A2` coordinate functional `c₁(u) = ⟨u, a2Basis⟩ / 12`. -/
def a2Coord1 (u : KVec → C3) : Rat :=
  modeInner shell123Modes u a2Basis / 12

/-- Explicit second `A2` coordinate functional `c₂(u) = ⟨u, a2BasisOdd⟩ / 24`. -/
def a2Coord2 (u : KVec → C3) : Rat :=
  modeInner shell123Modes u a2BasisOdd / 24

-- -----------------------------------------------------------------------------
-- Internal helpers (algebraic + kernel-decided finite checks)
-- -----------------------------------------------------------------------------

private theorem o24Char_a2_eq_chiA2Int (g : Fin 24) :
    o24Char ⟨1, by decide⟩ (classOf24 g) = (chiA2Int g : Rat) := by
  revert g
  decide

private theorem c3Add_zero_left' (a : C3) : c3Add c3Zero a = a := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Add, c3Zero, CRat.add, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem c3Add_comm' (a b : C3) : c3Add a b = c3Add b a := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases ax; cases ay; cases az; cases bx; cases by_; cases bz
      simp only [c3Add, CRat.add]
      congr 1 <;> congr 1 <;> grind

private theorem c3Add_assoc' (a b c : C3) :
    c3Add (c3Add a b) c = c3Add a (c3Add b c) := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases c with | mk cx cy cz =>
        cases ax; cases ay; cases az; cases bx; cases by_; cases bz; cases cx; cases cy; cases cz
        simp only [c3Add, CRat.add]
        congr 1 <;> congr 1 <;> grind

private theorem c3Scale_zero_vec' (r : Rat) : c3Scale r c3Zero = c3Zero := by
  simp [c3Scale, c3Zero, CRat.zero]

private theorem c3Scale_add_left (r s : Rat) (a : C3) :
    c3Scale (r + s) a = c3Add (c3Scale r a) (c3Scale s a) := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Scale, c3Add, CRat.add]
    congr 1 <;> congr 1 <;> grind

private theorem c3Scale_add_right (r : Rat) (a b : C3) :
    c3Scale r (c3Add a b) = c3Add (c3Scale r a) (c3Scale r b) := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases ax; cases ay; cases az; cases bx; cases by_; cases bz
      simp only [c3Scale, c3Add, CRat.add]
      congr 1 <;> congr 1 <;> grind

private theorem c3Scale_mul (r s : Rat) (a : C3) :
    c3Scale r (c3Scale s a) = c3Scale (r * s) a := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Scale]
    congr 1 <;> congr 1 <;> grind

private theorem matMulC3_add' (A B : Mat3) (w : C3) :
    matMulC3 (matAdd A B) w = c3Add (matMulC3 A w) (matMulC3 B w) := by
  cases A with | mk ar1 rest1 =>
    cases rest1 with | mk ar2 ar3 =>
      cases B with | mk br1 rest2 =>
        cases rest2 with | mk br2 br3 =>
          cases w with | mk x y z =>
            cases x; cases y; cases z
            simp only [matMulC3, matAdd, c3Add, CRat.add]
            congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem matMulC3_scaleInt' (c : Int) (A : Mat3) (w : C3) :
    matMulC3 (matScaleInt c A) w = c3Scale (c : Rat) (matMulC3 A w) := by
  cases A with | mk r1 rest =>
    cases rest with | mk r2 r3 =>
      cases w with | mk x y z =>
        cases x; cases y; cases z
        simp only [matMulC3, matScaleInt, c3Scale]
        congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem matMulC3_zero' (w : C3) : matMulC3 zeroMat3 w = c3Zero := by
  cases w with | mk x y z =>
    cases x; cases y; cases z
    simp only [matMulC3, zeroMat3, c3Zero, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem foldr_c3Add_filter_split' (gs : List (Fin 24)) (u : KVec → C3)
    (k k' : KVec) :
    gs.foldr (fun g acc => c3Add (c3Scale (chiA2Int g : Rat) (actField g u k)) acc) c3Zero =
    c3Add
      (matMulC3
        (gs.foldr
          (fun g acc =>
            if actK (inv24 g) k == k' then
              matAdd (matScaleInt (chiA2Int g) (o24Mat g)) acc
            else acc)
          zeroMat3)
        (u k'))
      (gs.foldr
        (fun g acc =>
          if actK (inv24 g) k == k' then acc
          else c3Add (c3Scale (chiA2Int g : Rat) (actField g u k)) acc)
        c3Zero) := by
  induction gs with
  | nil =>
    simp [matMulC3_zero', c3Add_zero_left']
  | cons g rest ih =>
    simp only [List.foldr_cons]
    by_cases h : (actK (inv24 g) k == k') = true
    · have hk : actK (inv24 g) k = k' := eq_of_beq h
      simp only [h, ite_true]
      rw [ih, matMulC3_add', matMulC3_scaleInt']
      simp only [actField, actC3, hk]
      rw [c3Add_assoc']
    · have hf : (actK (inv24 g) k == k') = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ite_false]
      rw [ih]
      calc c3Add (c3Scale (chiA2Int g : Rat) (actField g u k)) (c3Add _ _)
        = c3Add _ (c3Add (c3Scale (chiA2Int g : Rat) (actField g u k)) _) := by
            rw [← c3Add_assoc', c3Add_comm' (c3Scale (chiA2Int g : Rat) (actField g u k)),
                c3Add_assoc']

private theorem foldr_partialMat_filter_ne' (gs : List (Fin 24)) (k k' q : KVec)
    (hne : q ≠ k') :
    (gs.filter (fun g => !(actK (inv24 g) k == k'))).foldr
      (fun g macc =>
        if actK (inv24 g) k == q then
          matAdd (matScaleInt (chiA2Int g) (o24Mat g)) macc
        else macc)
      zeroMat3 =
    gs.foldr
      (fun g macc =>
        if actK (inv24 g) k == q then
          matAdd (matScaleInt (chiA2Int g) (o24Mat g)) macc
        else macc)
      zeroMat3 := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.filter_cons, List.foldr_cons]
    by_cases h1 : (actK (inv24 g) k == k') = true
    · have h2 : (actK (inv24 g) k == q) = false := by
        have hk' : actK (inv24 g) k = k' := eq_of_beq h1
        rw [hk']
        exact beq_false_of_ne (Ne.symm hne)
      rw [h1, h2]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ih]
    · have hf1 : (actK (inv24 g) k == k') = false := Bool.eq_false_iff.mpr h1
      rw [hf1]
      simp only [Bool.not_false, ite_true, List.foldr_cons, ih]

private theorem foldr_c3Add_group_by_modes' (modes : List KVec) (hnd : modes.Nodup)
    (gs : List (Fin 24)) (u : KVec → C3) (k : KVec)
    (hmem : ∀ g ∈ gs, actK (inv24 g) k ∈ modes) :
    gs.foldr (fun g acc => c3Add (c3Scale (chiA2Int g : Rat) (actField g u k)) acc) c3Zero =
    modes.foldr
      (fun k' acc =>
        c3Add
          (matMulC3
            (gs.foldr
              (fun g macc =>
                if actK (inv24 g) k == k' then
                  matAdd (matScaleInt (chiA2Int g) (o24Mat g)) macc
                else macc)
              zeroMat3)
            (u k'))
          acc)
      c3Zero := by
  induction modes generalizing gs with
  | nil =>
    cases gs with
    | nil => rfl
    | cons g _ =>
      exact absurd (hmem g (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons k' ks ih =>
    have ⟨hk'_not_in, hnd_ks⟩ := List.nodup_cons.mp hnd
    simp only [List.foldr_cons]
    rw [foldr_c3Add_filter_split' gs u k k']
    congr 1
    let gs' := gs.filter (fun g => !(actK (inv24 g) k == k'))
    have hfilt :
        gs.foldr
          (fun g acc =>
            if actK (inv24 g) k == k' then acc
            else c3Add (c3Scale (chiA2Int g : Rat) (actField g u k)) acc)
          c3Zero =
        gs'.foldr
          (fun g acc => c3Add (c3Scale (chiA2Int g : Rat) (actField g u k)) acc)
          c3Zero := by
      dsimp only [gs']
      clear ih hmem hk'_not_in hnd_ks
      induction gs with
      | nil => rfl
      | cons g rest ihr =>
        simp only [List.foldr_cons, List.filter_cons]
        by_cases h : (actK (inv24 g) k == k') = true
        · rw [h]; simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, ihr]
        · have hf : (actK (inv24 g) k == k') = false := Bool.eq_false_iff.mpr h
          rw [hf]; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
                              List.foldr_cons, ihr]
    rw [hfilt]
    have hmem' : ∀ g ∈ gs', actK (inv24 g) k ∈ ks := by
      intro g hg
      have ⟨hgin, hne_b⟩ := List.mem_filter.mp hg
      have hin := hmem g hgin
      rcases List.mem_cons.mp hin with heq | hks
      · simp [heq] at hne_b
      · exact hks
    rw [ih hnd_ks gs' hmem']
    have hfold_eq :
        ∀ (qs : List KVec), (∀ q ∈ qs, q ≠ k') →
        qs.foldr
          (fun q acc =>
            c3Add
              (matMulC3
                (gs'.foldr
                  (fun g macc =>
                    if actK (inv24 g) k == q then
                      matAdd (matScaleInt (chiA2Int g) (o24Mat g)) macc
                    else macc)
                  zeroMat3)
                (u q))
              acc)
          c3Zero =
        qs.foldr
          (fun q acc =>
            c3Add
              (matMulC3
                (gs.foldr
                  (fun g macc =>
                    if actK (inv24 g) k == q then
                      matAdd (matScaleInt (chiA2Int g) (o24Mat g)) macc
                    else macc)
                  zeroMat3)
                (u q))
              acc)
          c3Zero := by
      intro qs hqs
      induction qs with
      | nil => rfl
      | cons q rest ihr =>
        simp only [List.foldr_cons]
        have hqne : q ≠ k' := hqs q (List.mem_cons_self ..)
        rw [foldr_partialMat_filter_ne' gs k k' q hqne]
        rw [ihr (fun r hr => hqs r (List.mem_cons_of_mem q hr))]
    exact hfold_eq ks (fun q hq heq => hk'_not_in (heq ▸ hq))

private theorem projField_a2_eq_grouped' (modes : List KVec) (hnd : modes.Nodup)
    (u : KVec → C3) (k : KVec)
    (hmem : ∀ g : Fin 24, actK (inv24 g) k ∈ modes) :
    projField ⟨1, by decide⟩ u k =
      c3Scale ((o24DimFin ⟨1, by decide⟩ : Rat) / 24)
        (modes.foldr (fun k' acc => c3Add (matMulC3 (partialMatA2 k k') (u k')) acc) c3Zero) := by
  simp only [projField, sumFin24]
  congr 1
  have hchar :
      allFin24.foldr
        (fun g acc => c3Add (c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (actField g u k)) acc)
        c3Zero =
      allFin24.foldr
        (fun g acc => c3Add (c3Scale (chiA2Int g : Rat) (actField g u k)) acc)
        c3Zero := by
    congr 1
    funext g acc
    rw [o24Char_a2_eq_chiA2Int g]
  rw [hchar]
  exact foldr_c3Add_group_by_modes' modes hnd allFin24 u k (fun g _ => hmem g)

private theorem shell2_nodup : shell2Modes.Nodup := by decide

private theorem shell2_inv_closed (k : KVec) (hk : k ∈ shell2Modes) (g : Fin 24) :
    actK (inv24 g) k ∈ shell2Modes := by
  revert k hk g
  decide

private theorem shell2_neg_closed' (k : KVec) (hk : k ∈ shell2Modes) :
    kNeg k ∈ shell2Modes := by
  revert k hk; decide

private theorem inv24_invol' (g : Fin 24) : inv24 (inv24 g) = g := by
  revert g; decide

private theorem kVecToImagC3_div_zero (k v : KVec)
    (h : k.1 * v.1 + k.2.1 * v.2.1 + k.2.2 * v.2.2 = 0) :
    kDotC3 k (kVecToImagC3 v) = CRat.zero := by
  simp only [kDotC3, kVecToImagC3, CRat.add, CRat.mul, CRat.zero]
  have hi : (k.1 : Rat) * (v.1 : Rat) + (k.2.1 : Rat) * (v.2.1 : Rat) +
      (k.2.2 : Rat) * (v.2.2 : Rat) = 0 := by
    exact_mod_cast h
  congr 1 <;> grind

private theorem kVecToImagC3_conj_neg (v : KVec) :
    (kVecToImagC3 v).conj = kVecToImagC3 (-v.1, -v.2.1, -v.2.2) := by
  simp only [kVecToImagC3, C3.conj, CRat.conj]
  congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem actC3_kVecToImagC3 (g : Fin 24) (v : KVec) :
    actC3 g (kVecToImagC3 v) = kVecToImagC3 (actK g v) := by
  simp only [actC3, actK, matMulC3, matMulVec, dot3, kVecToImagC3]
  congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem c3Scale_int_kVecToImagC3 (c : Int) (v : KVec) :
    c3Scale (c : Rat) (kVecToImagC3 v) = kVecToImagC3 (c * v.1, c * v.2.1, c * v.2.2) := by
  simp only [c3Scale, kVecToImagC3]
  congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem a2BasisOddInt_div_shell2 (k : KVec) (hk : k ∈ shell2Modes) :
    k.1 * (a2BasisOddInt k).1 + k.2.1 * (a2BasisOddInt k).2.1 +
      k.2.2 * (a2BasisOddInt k).2.2 = 0 := by
  revert k hk; decide

private theorem a2BasisOddInt_neg_shell2 (k : KVec) (hk : k ∈ shell2Modes) :
    a2BasisOddInt (kNeg k) =
      (-(a2BasisOddInt k).1, -(a2BasisOddInt k).2.1, -(a2BasisOddInt k).2.2) := by
  revert k hk; decide

private theorem a2BasisOddInt_equiv_shell2 (g : Fin 24) (k : KVec) (hk : k ∈ shell2Modes) :
    actK g (a2BasisOddInt (actK (inv24 g) k)) =
      (chiA2Int g * (a2BasisOddInt k).1,
       chiA2Int g * (a2BasisOddInt k).2.1,
       chiA2Int g * (a2BasisOddInt k).2.2) := by
  revert g k hk; decide

private theorem a2BasisOddInt_eq_zero_of_not_shell2 (k : KVec) (hk : k ∉ shell2Modes) :
    a2BasisOddInt k = (0, 0, 0) := by
  unfold a2BasisOddInt
  cases k with | mk x rest =>
    cases rest with | mk y z =>
      by_cases h1 : (x = 1 ∧ y = 1 ∧ z = 0)
      · exact absurd (by rcases h1 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h2 : (x = 1 ∧ y = -1 ∧ z = 0)
      · exact absurd (by rcases h2 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h3 : (x = -1 ∧ y = 1 ∧ z = 0)
      · exact absurd (by rcases h3 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h4 : (x = -1 ∧ y = -1 ∧ z = 0)
      · exact absurd (by rcases h4 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h5 : (x = 1 ∧ y = 0 ∧ z = 1)
      · exact absurd (by rcases h5 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h6 : (x = 1 ∧ y = 0 ∧ z = -1)
      · exact absurd (by rcases h6 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h7 : (x = -1 ∧ y = 0 ∧ z = 1)
      · exact absurd (by rcases h7 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h8 : (x = -1 ∧ y = 0 ∧ z = -1)
      · exact absurd (by rcases h8 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h9 : (x = 0 ∧ y = 1 ∧ z = 1)
      · exact absurd (by rcases h9 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h10 : (x = 0 ∧ y = 1 ∧ z = -1)
      · exact absurd (by rcases h10 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h11 : (x = 0 ∧ y = -1 ∧ z = 1)
      · exact absurd (by rcases h11 with ⟨rfl, rfl, rfl⟩; decide) hk
      by_cases h12 : (x = 0 ∧ y = -1 ∧ z = -1)
      · exact absurd (by rcases h12 with ⟨rfl, rfl, rfl⟩; decide) hk
      split <;> simp_all

private theorem a2BasisOdd_eq_zero_of_not_shell2 (k : KVec) (hk : k ∉ shell2Modes) :
    a2BasisOdd k = c3Zero := by
  simp [a2BasisOdd, a2BasisOddInt_eq_zero_of_not_shell2 k hk, kVecToImagC3, c3Zero, CRat.zero]

private theorem a2Basis_eq_zero_of_not_shell2' (k : KVec) (hk : k ∉ shell2Modes) :
    a2Basis k = c3Zero := by
  have h : a2BasisInt k = (0, 0, 0) := by
    unfold a2BasisInt
    cases k with | mk x rest =>
      cases rest with | mk y z =>
        by_cases h1 : (x = 1 ∧ y = 1 ∧ z = 0)
        · exact absurd (by rcases h1 with ⟨rfl, rfl, rfl⟩; decide) hk
        by_cases h2 : (x = 1 ∧ y = -1 ∧ z = 0)
        · exact absurd (by rcases h2 with ⟨rfl, rfl, rfl⟩; decide) hk
        by_cases h3 : (x = -1 ∧ y = 1 ∧ z = 0)
        · exact absurd (by rcases h3 with ⟨rfl, rfl, rfl⟩; decide) hk
        by_cases h4 : (x = -1 ∧ y = -1 ∧ z = 0)
        · exact absurd (by rcases h4 with ⟨rfl, rfl, rfl⟩; decide) hk
        by_cases h5 : (x = 1 ∧ y = 0 ∧ z = 1)
        · exact absurd (by rcases h5 with ⟨rfl, rfl, rfl⟩; decide) hk
        by_cases h6 : (x = 1 ∧ y = 0 ∧ z = -1)
        · exact absurd (by rcases h6 with ⟨rfl, rfl, rfl⟩; decide) hk
        by_cases h7 : (x = -1 ∧ y = 0 ∧ z = 1)
        · exact absurd (by rcases h7 with ⟨rfl, rfl, rfl⟩; decide) hk
        by_cases h8 : (x = -1 ∧ y = 0 ∧ z = -1)
        · exact absurd (by rcases h8 with ⟨rfl, rfl, rfl⟩; decide) hk
        by_cases h9 : (x = 0 ∧ y = 1 ∧ z = 1)
        · exact absurd (by rcases h9 with ⟨rfl, rfl, rfl⟩; decide) hk
        by_cases h10 : (x = 0 ∧ y = 1 ∧ z = -1)
        · exact absurd (by rcases h10 with ⟨rfl, rfl, rfl⟩; decide) hk
        by_cases h11 : (x = 0 ∧ y = -1 ∧ z = 1)
        · exact absurd (by rcases h11 with ⟨rfl, rfl, rfl⟩; decide) hk
        by_cases h12 : (x = 0 ∧ y = -1 ∧ z = -1)
        · exact absurd (by rcases h12 with ⟨rfl, rfl, rfl⟩; decide) hk
        split <;> simp_all
  simp [a2Basis, h, kVecToC3, c3Zero, CRat.zero]

private theorem c3RealInner_kVecToImagC3_self (v : KVec) :
    c3RealInner (kVecToImagC3 v) (kVecToImagC3 v) =
      ((v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2 : Int) : Rat) := by
  simp only [c3RealInner, kVecToImagC3]
  push_cast
  grind

private theorem c3RealInner_kVecToC3_imag (a b : KVec) :
    c3RealInner (kVecToC3 a) (kVecToImagC3 b) = 0 := by
  simp only [c3RealInner, kVecToC3, kVecToImagC3]
  grind

private theorem modeEnergy_a2BasisOdd_int (modes : List KVec) :
    modeEnergy modes a2BasisOdd =
      ((modes.foldr (fun k acc =>
        let v := a2BasisOddInt k
        (v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2) + acc) 0 : Int) : Rat) := by
  induction modes with
  | nil => simp [modeEnergy, modeInner]
  | cons k ks ih =>
    simp only [modeEnergy, modeInner, List.foldr_cons] at ih ⊢
    rw [ih, a2BasisOdd, c3RealInner_kVecToImagC3_self]
    push_cast
    rfl

private theorem modeDiss_a2BasisOdd_int (modes : List KVec) :
    modeDiss modes a2BasisOdd =
      ((modes.foldr (fun k acc =>
        let v := a2BasisOddInt k
        kNormSq k * (v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2) + acc) 0 : Int) : Rat) := by
  induction modes with
  | nil => simp [modeDiss, modeDissInner]
  | cons k ks ih =>
    simp only [modeDiss, modeDissInner, List.foldr_cons] at ih ⊢
    rw [ih, a2BasisOdd, c3RealInner_kVecToImagC3_self]
    push_cast
    rfl

private theorem a2BasisOdd_energy_val : modeEnergy shell123Modes a2BasisOdd = 24 := by
  rw [modeEnergy_a2BasisOdd_int]
  have h : (shell123Modes.foldr (fun k acc =>
    let v := a2BasisOddInt k
    (v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2) + acc) 0 : Int) = 24 := by decide
  rw [h]
  rfl

private theorem a2BasisOdd_diss_val : modeDiss shell123Modes a2BasisOdd = 48 := by
  rw [modeDiss_a2BasisOdd_int]
  have h : (shell123Modes.foldr (fun k acc =>
    let v := a2BasisOddInt k
    kNormSq k * (v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2) + acc) 0 : Int) = 48 := by decide
  rw [h]
  rfl

private theorem modeInner_a2Basis_a2BasisOdd_zero (modes : List KVec) :
    modeInner modes a2Basis a2BasisOdd = 0 := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeInner, List.foldr_cons] at ih ⊢
    rw [ih, a2Basis, a2BasisOdd, c3RealInner_kVecToC3_imag]
    grind

private theorem modeDissInner_a2Basis_a2BasisOdd_zero (modes : List KVec) :
    modeDissInner modes a2Basis a2BasisOdd = 0 := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeDissInner, List.foldr_cons] at ih ⊢
    rw [ih, a2Basis, a2BasisOdd, c3RealInner_kVecToC3_imag]
    grind

private theorem foldr_c3Add_const_len' (xs : List (Fin 24)) (c : C3) :
    xs.foldr (fun _ acc => c3Add c acc) c3Zero = c3Scale (xs.length : Rat) c := by
  induction xs with
  | nil =>
    cases c with | mk x y z =>
      cases x; cases y; cases z
      simp only [List.foldr_nil, List.length_nil, c3Zero, c3Scale, CRat.zero]
      congr 1 <;> congr 1 <;> grind
  | cons _ rest ih =>
    simp only [List.foldr_cons, List.length_cons, ih]
    cases c with | mk x y z =>
      cases x; cases y; cases z
      simp only [c3Add, c3Scale, CRat.add]
      congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem sumFin24_const' (c : C3) :
    allFin24.foldr (fun _ acc => c3Add c acc) c3Zero = c3Scale 24 c := by
  rw [foldr_c3Add_const_len']
  have hlen : allFin24.length = 24 := by simp [allFin24]
  rw [hlen]
  rfl

private theorem c3Scale_char_sq_a2' (g : Fin 24) (v : C3) :
    c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g))
      (c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) v) = v := by
  have hsq : chiA2Int g * chiA2Int g = 1 := by revert g; decide
  have hsqr : o24Char ⟨1, by decide⟩ (classOf24 g) * o24Char ⟨1, by decide⟩ (classOf24 g) = 1 := by
    rw [o24Char_a2_eq_chiA2Int g]
    exact_mod_cast hsq
  cases v with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Scale]
    congr 1 <;> congr 1 <;> (rw [← Rat.mul_assoc, hsqr, Rat.one_mul])

/-- Exact rank-2 matrix decomposition of `partialMatA2 k k'` on `shell2Modes`:
    `M_{A2}(k, k') = 2 · (e_k e_{k'}ᵀ) + (o_k o_{k'}ᵀ)` for all `144` pairs
    `(k, k') ∈ shell2Modes × shell2Modes`. -/
private theorem shell2_partialMatA2_decomp (k k' : KVec)
    (hk : k ∈ shell2Modes) (hk' : k' ∈ shell2Modes) :
    partialMatA2 k k' =
      matAdd
        (matScaleInt 2 (outerK (a2BasisInt k) (a2BasisInt k')))
        (outerK (a2BasisOddInt k) (a2BasisOddInt k')) := by
  have hall : (shell2Modes.all fun a => shell2Modes.all fun b =>
      partialMatA2 a b ==
        matAdd (matScaleInt 2 (outerK (a2BasisInt a) (a2BasisInt b)))
               (outerK (a2BasisOddInt a) (a2BasisOddInt b))) = true := by decide
  rw [List.all_eq_true] at hall
  have h := hall k hk
  rw [List.all_eq_true] at h
  exact eq_of_beq (h k' hk')

/-- Complex dot product of an integer vector with `w : C3`. -/
private def kDotImC3 (v : KVec) (w : C3) : Rat :=
  (v.1 : Rat) * w.x.im + (v.2.1 : Rat) * w.y.im + (v.2.2 : Rat) * w.z.im

private def kDotReC3 (v : KVec) (w : C3) : Rat :=
  (v.1 : Rat) * w.x.re + (v.2.1 : Rat) * w.y.re + (v.2.2 : Rat) * w.z.re

private theorem matMulC3_outerK_eq_dot (a b : KVec) (w : C3) :
    matMulC3 (outerK a b) w =
      c3Add (c3Scale (kDotReC3 b w) (kVecToC3 a))
            (c3Scale (kDotImC3 b w) (kVecToImagC3 a)) := by
  simp only [matMulC3, outerK, c3Add, c3Scale, kDotReC3, kDotImC3, kVecToC3, kVecToImagC3,
             CRat.add]
  congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem foldr_c3Add_scale_even_odd (modes : List KVec) (c1 c2 : KVec → Rat) (e o : C3) :
    modes.foldr
      (fun k' acc => c3Add (c3Add (c3Scale (c1 k') e) (c3Scale (c2 k') o)) acc)
      c3Zero =
    c3Add
      (c3Scale (modes.foldr (fun k' acc => c1 k' + acc) 0) e)
      (c3Scale (modes.foldr (fun k' acc => c2 k' + acc) 0) o) := by
  induction modes with
  | nil =>
    simp [c3Scale, c3Zero, c3Add, CRat.zero, CRat.add]
    grind
  | cons k' ks ih =>
    simp only [List.foldr_cons, ih]
    rw [c3Scale_add_left (c1 k') _ e, c3Scale_add_left (c2 k') _ o]
    cases h1 : c3Scale (c1 k') e with | mk x1 y1 z1 =>
    cases h2 : c3Scale (c2 k') o with | mk x2 y2 z2 =>
    cases h3 : c3Scale (List.foldr (fun k' acc => c1 k' + acc) 0 ks) e with | mk x3 y3 z3 =>
    cases h4 : c3Scale (List.foldr (fun k' acc => c2 k' + acc) 0 ks) o with | mk x4 y4 z4 =>
    cases x1; cases y1; cases z1; cases x2; cases y2; cases z2
    cases x3; cases y3; cases z3; cases x4; cases y4; cases z4
    simp only [c3Add, CRat.add]
    congr 1 <;> congr 1 <;> grind

private theorem foldr_sum_real_odd_vanishes (modes : List KVec) (hnd : modes.Nodup)
    (hneg : ∀ k ∈ modes, kNeg k ∈ modes)
    (f : KVec → Rat) (hodd : ∀ k ∈ modes, f (kNeg k) = -f k) :
    modes.foldr (fun k acc => f k + acc) 0 = 0 := by
  have hperm : List.Perm (modes.map kNeg) modes := by
    have hinj : Function.Injective kNeg := by
      intro a b h
      cases a with | mk a1 ar =>
        cases ar with | mk a2 a3 =>
          cases b with | mk b1 br =>
            cases br with | mk b2 b3 =>
              simp only [kNeg, Prod.mk.injEq] at h
              simp only [Prod.mk.injEq]
              exact ⟨by grind, by grind, by grind⟩
    have hnd_map : (modes.map kNeg).Nodup :=
      List.Pairwise.map kNeg (fun _ _ hne heq => hne (hinj heq)) hnd
    have hlen : (modes.map kNeg).length = modes.length := List.length_map kNeg
    have hsub : ∀ x ∈ modes.map kNeg, x ∈ modes := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
      exact hneg k hk
    have hperm_aux : ∀ (l₁ l₂ : List KVec), l₁.Nodup → l₂.Nodup →
        l₁.length = l₂.length → (∀ x ∈ l₁, x ∈ l₂) → List.Perm l₁ l₂ := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ _ _ hl _
        cases l₂ with
        | nil => exact List.Perm.nil
        | cons _ _ => cases hl
      | cons a as ih =>
        intro l₂ hnd₁ hnd₂ hl hsub'
        have ha : a ∈ l₂ := hsub' a (List.mem_cons_self ..)
        have hp : l₂.Perm (a :: l₂.erase a) := List.perm_cons_erase ha
        have ⟨ha_not, hnd_as⟩ := List.nodup_cons.mp hnd₁
        have hnd_er : (l₂.erase a).Nodup := (List.nodup_cons.mp (hp.nodup_iff.mp hnd₂)).2
        have hl_er : as.length = (l₂.erase a).length := by
          have h1 := hp.length_eq
          simp only [List.length_cons] at hl h1
          exact Nat.succ.inj (hl.trans h1)
        have hsub_er : ∀ x ∈ as, x ∈ l₂.erase a := by
          intro x hx
          exact (List.mem_erase_of_ne (fun heq => ha_not (by rwa [← heq]))).mpr
            (hsub' x (List.mem_cons_of_mem a hx))
        exact (List.Perm.cons a (ih (l₂.erase a) hnd_as hnd_er hl_er hsub_er)).trans hp.symm
    exact hperm_aux (modes.map kNeg) modes hnd_map hnd hlen hsub
  have hsum_perm :
      ∀ (l₁ l₂ : List KVec), List.Perm l₁ l₂ →
      l₁.foldr (fun k acc => f k + acc) 0 = l₂.foldr (fun k acc => f k + acc) 0 := by
    intro l₁ l₂ hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp only [List.foldr_cons, ih]
    | swap x y _ => simp only [List.foldr_cons]; grind
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hmap_sum :
      ∀ (l : List KVec), (∀ k ∈ l, f (kNeg k) = -f k) →
      (l.map kNeg).foldr (fun k acc => f k + acc) 0 =
        -(l.foldr (fun k acc => f k + acc) 0) := by
    intro l hl
    induction l with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [hl k (List.mem_cons_self ..), ih (fun q hq => hl q (List.mem_cons_of_mem k hq))]
      grind
  have h1 : modes.foldr (fun k acc => f k + acc) 0 =
      (modes.map kNeg).foldr (fun k acc => f k + acc) 0 :=
    (hsum_perm _ _ hperm).symm
  have h2 := hmap_sum modes hodd
  have heq : modes.foldr (fun k acc => f k + acc) 0 =
      -(modes.foldr (fun k acc => f k + acc) 0) := h1.trans h2
  grind

private theorem a2BasisInt_even_shell2 (k : KVec) (hk : k ∈ shell2Modes) :
    a2BasisInt (kNeg k) = a2BasisInt k := by
  revert k hk; decide

private theorem kDotReC3_eq_c3RealInner_a2Basis (k : KVec) (w : C3) :
    kDotReC3 (a2BasisInt k) w = c3RealInner w (a2Basis k) := by
  simp only [kDotReC3, c3RealInner, a2Basis, kVecToC3]
  grind

private theorem kDotImC3_eq_c3RealInner_a2BasisOdd (k : KVec) (w : C3) :
    kDotImC3 (a2BasisOddInt k) w = c3RealInner w (a2BasisOdd k) := by
  simp only [kDotImC3, c3RealInner, a2BasisOdd, kVecToImagC3]
  grind

private theorem modeInner_append' (l₁ l₂ : List KVec) (u v : KVec → C3) :
    modeInner (l₁ ++ l₂) u v = modeInner l₁ u v + modeInner l₂ u v := by
  induction l₁ with
  | nil => simp only [List.nil_append, modeInner, List.foldr_nil]; grind
  | cons k ks ih =>
    simp only [List.cons_append, modeInner, List.foldr_cons] at ih ⊢
    rw [ih]; grind

private theorem modeInner_eq_zero_of_right_zero (modes : List KVec) (u v : KVec → C3)
    (h : ∀ k ∈ modes, v k = c3Zero) :
    modeInner modes u v = 0 := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeInner, List.foldr_cons] at ih ⊢
    rw [h k (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem k hq))]
    simp only [c3RealInner, c3Zero, CRat.zero]
    grind

private theorem modeInner_shell123_eq_shell2_a2Basis (u : KVec → C3) :
    modeInner shell123Modes u a2Basis = modeInner shell2Modes u a2Basis := by
  simp only [shell123Modes, modeInner_append']
  have h1 : modeInner shell1Modes u a2Basis = 0 :=
    modeInner_eq_zero_of_right_zero shell1Modes u a2Basis
      (fun k hk => a2Basis_eq_zero_of_not_shell2' k (by revert k hk; decide))
  have h3 : modeInner shell3Modes u a2Basis = 0 :=
    modeInner_eq_zero_of_right_zero shell3Modes u a2Basis
      (fun k hk => a2Basis_eq_zero_of_not_shell2' k (by revert k hk; decide))
  rw [h1, h3]; grind

private theorem modeInner_shell123_eq_shell2_a2BasisOdd (u : KVec → C3) :
    modeInner shell123Modes u a2BasisOdd = modeInner shell2Modes u a2BasisOdd := by
  simp only [shell123Modes, modeInner_append']
  have h1 : modeInner shell1Modes u a2BasisOdd = 0 :=
    modeInner_eq_zero_of_right_zero shell1Modes u a2BasisOdd
      (fun k hk => a2BasisOdd_eq_zero_of_not_shell2 k (by revert k hk; decide))
  have h3 : modeInner shell3Modes u a2BasisOdd = 0 :=
    modeInner_eq_zero_of_right_zero shell3Modes u a2BasisOdd
      (fun k hk => a2BasisOdd_eq_zero_of_not_shell2 k (by revert k hk; decide))
  rw [h1, h3]; grind

private theorem modeInner_congr_left (modes : List KVec) (u₁ u₂ v : KVec → C3)
    (h : ∀ k ∈ modes, u₁ k = u₂ k) :
    modeInner modes u₁ v = modeInner modes u₂ v := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeInner, List.foldr_cons] at ih ⊢
    rw [h k (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem k hq))]

private theorem modeInner_congr_right (modes : List KVec) (u v₁ v₂ : KVec → C3)
    (h : ∀ k ∈ modes, v₁ k = v₂ k) :
    modeInner modes u v₁ = modeInner modes u v₂ := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeInner, List.foldr_cons] at ih ⊢
    rw [h k (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem k hq))]

private theorem modeDissInner_congr (modes : List KVec) (u₁ u₂ v₁ v₂ : KVec → C3)
    (hu : ∀ k ∈ modes, u₁ k = u₂ k) (hv : ∀ k ∈ modes, v₁ k = v₂ k) :
    modeDissInner modes u₁ v₁ = modeDissInner modes u₂ v₂ := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeDissInner, List.foldr_cons] at ih ⊢
    rw [hu k (List.mem_cons_self ..), hv k (List.mem_cons_self ..),
        ih (fun q hq => hu q (List.mem_cons_of_mem k hq))
           (fun q hq => hv q (List.mem_cons_of_mem k hq))]

private theorem c3RealInner_add_left (a b c : C3) :
    c3RealInner (c3Add a b) c = c3RealInner a c + c3RealInner b c := by
  simp only [c3RealInner, c3Add, CRat.add]; grind

private theorem c3RealInner_add_right (a b c : C3) :
    c3RealInner a (c3Add b c) = c3RealInner a b + c3RealInner a c := by
  simp only [c3RealInner, c3Add, CRat.add]; grind

private theorem c3RealInner_scale_left (r : Rat) (a b : C3) :
    c3RealInner (c3Scale r a) b = r * c3RealInner a b := by
  simp only [c3RealInner, c3Scale]; grind

private theorem c3RealInner_scale_right (r : Rat) (a b : C3) :
    c3RealInner a (c3Scale r b) = r * c3RealInner a b := by
  simp only [c3RealInner, c3Scale]; grind

private theorem c3RealInner_comm (a b : C3) :
    c3RealInner a b = c3RealInner b a := by
  simp only [c3RealInner]; grind

private theorem modeInner_lincomb_self (modes : List KVec) (c1 c2 : Rat) (e o : KVec → C3) :
    modeInner modes (fun k => c3Add (c3Scale c1 (e k)) (c3Scale c2 (o k)))
                    (fun k => c3Add (c3Scale c1 (e k)) (c3Scale c2 (o k))) =
      c1 * c1 * modeEnergy modes e +
      2 * c1 * c2 * modeInner modes e o +
      c2 * c2 * modeEnergy modes o := by
  induction modes with
  | nil => simp [modeEnergy, modeInner]; grind
  | cons k ks ih =>
    simp only [modeEnergy, modeInner, List.foldr_cons] at ih ⊢
    rw [ih, c3RealInner_add_left, c3RealInner_add_right, c3RealInner_add_right,
        c3RealInner_scale_left, c3RealInner_scale_left,
        c3RealInner_scale_left, c3RealInner_scale_left,
        c3RealInner_scale_right, c3RealInner_scale_right,
        c3RealInner_scale_right, c3RealInner_scale_right,
        c3RealInner_comm (o k) (e k)]
    grind

private theorem modeDissInner_lincomb_self (modes : List KVec) (c1 c2 : Rat) (e o : KVec → C3) :
    modeDissInner modes (fun k => c3Add (c3Scale c1 (e k)) (c3Scale c2 (o k)))
                        (fun k => c3Add (c3Scale c1 (e k)) (c3Scale c2 (o k))) =
      c1 * c1 * modeDiss modes e +
      2 * c1 * c2 * modeDissInner modes e o +
      c2 * c2 * modeDiss modes o := by
  induction modes with
  | nil => simp [modeDiss, modeDissInner]; grind
  | cons k ks ih =>
    simp only [modeDiss, modeDissInner, List.foldr_cons] at ih ⊢
    rw [ih, c3RealInner_add_left, c3RealInner_add_right, c3RealInner_add_right,
        c3RealInner_scale_left, c3RealInner_scale_left,
        c3RealInner_scale_left, c3RealInner_scale_left,
        c3RealInner_scale_right, c3RealInner_scale_right,
        c3RealInner_scale_right, c3RealInner_scale_right,
        c3RealInner_comm (o k) (e k)]
    grind

private theorem shell3_partialMatA2_rank1' (k k' : KVec)
    (hk : k ∈ shell3Modes) (hk' : k' ∈ shell3Modes) :
    partialMatA2 k k' = outerK k k' ∨ partialMatA2 k k' = matScaleInt (-1) (outerK k k') := by
  have hall : (shell3Modes.all fun a => shell3Modes.all fun b =>
      (partialMatA2 a b == outerK a b) ||
      (partialMatA2 a b == matScaleInt (-1) (outerK a b))) = true := by decide
  rw [List.all_eq_true] at hall
  have h := hall k hk
  rw [List.all_eq_true] at h
  have hb := h k' hk'
  rcases Bool.or_eq_true_iff.mp hb with h1 | h2
  · exact Or.inl (eq_of_beq h1)
  · exact Or.inr (eq_of_beq h2)

private theorem matMulC3_outerK_zero' (k k' : KVec) (w : C3)
    (hdiv : kDotC3 k' w = CRat.zero) :
    matMulC3 (outerK k k') w = c3Zero := by
  cases k with | mk k1 kr =>
    cases kr with | mk k2 k3 =>
      cases k' with | mk p1 pr =>
        cases pr with | mk p2 p3 =>
          cases w with | mk x y z =>
            cases x with | mk xr xi =>
              cases y with | mk yr yi =>
                cases z with | mk zr zi =>
                  have hre : (kDotC3 (p1, p2, p3) ⟨⟨xr, xi⟩, ⟨yr, yi⟩, ⟨zr, zi⟩⟩).re = 0 := by
                    rw [hdiv]; rfl
                  have him : (kDotC3 (p1, p2, p3) ⟨⟨xr, xi⟩, ⟨yr, yi⟩, ⟨zr, zi⟩⟩).im = 0 := by
                    rw [hdiv]; rfl
                  simp only [kDotC3, CRat.add, CRat.mul] at hre him
                  simp only [matMulC3, outerK, c3Zero, CRat.zero]
                  congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem shell3_a2_solenoidal_vanishes' (u : KVec → C3)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    ∀ k ∈ shell3Modes, projField ⟨1, by decide⟩ u k = c3Zero := by
  have hnd3 : shell3Modes.Nodup := by decide
  have hcl3 : ∀ k ∈ shell3Modes, ∀ g : Fin 24, actK (inv24 g) k ∈ shell3Modes := by
    intro k hk g; revert k hk g; decide
  intro k hk
  rw [projField_a2_eq_grouped' shell3Modes hnd3 u k (hcl3 k hk)]
  have hzero :
      ∀ (qs : List KVec), (∀ k' ∈ qs, k' ∈ shell3Modes) →
      qs.foldr (fun k' acc => c3Add (matMulC3 (partialMatA2 k k') (u k')) acc) c3Zero = c3Zero := by
    intro qs hqs
    induction qs with
    | nil => rfl
    | cons k' rest ih =>
      simp only [List.foldr_cons]
      have hk' : k' ∈ shell3Modes := hqs k' (List.mem_cons_self ..)
      have hterm : matMulC3 (partialMatA2 k k') (u k') = c3Zero := by
        rcases shell3_partialMatA2_rank1' k k' hk hk' with heq | heq
        · rw [heq]; exact matMulC3_outerK_zero' k k' (u k') (hDiv k')
        · rw [heq, matMulC3_scaleInt', matMulC3_outerK_zero' k k' (u k') (hDiv k'),
              c3Scale_zero_vec']
      rw [hterm, c3Add_zero_left', ih (fun q hq => hqs q (List.mem_cons_of_mem k' hq))]
  rw [hzero shell3Modes (fun _ h => h), c3Scale_zero_vec']

private theorem shell2_a2_exact_expansion (u : KVec → C3)
    (hReal : ∀ k, u (kNeg k) = (u k).conj) :
    ∀ k ∈ shell2Modes,
      projField ⟨1, by decide⟩ u k =
        c3Add (c3Scale (a2Coord1 u) (a2Basis k))
              (c3Scale (a2Coord2 u) (a2BasisOdd k)) := by
  intro k hk
  rw [projField_a2_eq_grouped' shell2Modes shell2_nodup u k (shell2_inv_closed k hk)]
  have hterm :
      ∀ (qs : List KVec), (∀ k' ∈ qs, k' ∈ shell2Modes) →
      qs.foldr (fun k' acc => c3Add (matMulC3 (partialMatA2 k k') (u k')) acc) c3Zero =
      c3Add
        (qs.foldr (fun k' acc =>
          c3Add
            (c3Add
              (c3Scale (2 * kDotReC3 (a2BasisInt k') (u k')) (kVecToC3 (a2BasisInt k)))
              (c3Scale (2 * kDotImC3 (a2BasisInt k') (u k')) (kVecToImagC3 (a2BasisInt k))))
            acc) c3Zero)
        (qs.foldr (fun k' acc =>
          c3Add
            (c3Add
              (c3Scale (kDotReC3 (a2BasisOddInt k') (u k')) (kVecToC3 (a2BasisOddInt k)))
              (c3Scale (kDotImC3 (a2BasisOddInt k') (u k')) (kVecToImagC3 (a2BasisOddInt k))))
            acc) c3Zero) := by
    intro qs hqs
    induction qs with
    | nil => simp [c3Add_zero_left']
    | cons k' rest ih =>
      simp only [List.foldr_cons]
      have hk' : k' ∈ shell2Modes := hqs k' (List.mem_cons_self ..)
      rw [ih (fun q hq => hqs q (List.mem_cons_of_mem k' hq))]
      rw [shell2_partialMatA2_decomp k k' hk hk', matMulC3_add', matMulC3_scaleInt',
          matMulC3_outerK_eq_dot, matMulC3_outerK_eq_dot,
          c3Scale_add_right, c3Scale_mul, c3Scale_mul]
      push_cast
      cases hA1 : c3Add (c3Scale (2 * kDotReC3 (a2BasisInt k') (u k')) (kVecToC3 (a2BasisInt k)))
                       (c3Scale (2 * kDotImC3 (a2BasisInt k') (u k')) (kVecToImagC3 (a2BasisInt k)))
      cases hB1 : c3Add (c3Scale (kDotReC3 (a2BasisOddInt k') (u k')) (kVecToC3 (a2BasisOddInt k)))
                       (c3Scale (kDotImC3 (a2BasisOddInt k') (u k')) (kVecToImagC3 (a2BasisOddInt k)))
      cases hA2 : List.foldr _ c3Zero rest
      cases hB2 : List.foldr _ c3Zero rest
      simp only [c3Add, CRat.add]
      congr 1 <;> congr 1 <;> grind
  rw [hterm shell2Modes (fun _ h => h)]
  rw [foldr_c3Add_scale_even_odd shell2Modes
        (fun k' => 2 * kDotReC3 (a2BasisInt k') (u k'))
        (fun k' => 2 * kDotImC3 (a2BasisInt k') (u k'))
        (kVecToC3 (a2BasisInt k)) (kVecToImagC3 (a2BasisInt k))]
  rw [foldr_c3Add_scale_even_odd shell2Modes
        (fun k' => kDotReC3 (a2BasisOddInt k') (u k'))
        (fun k' => kDotImC3 (a2BasisOddInt k') (u k'))
        (kVecToC3 (a2BasisOddInt k)) (kVecToImagC3 (a2BasisOddInt k))]
  have hImEvenZero :
      shell2Modes.foldr (fun k' acc => 2 * kDotImC3 (a2BasisInt k') (u k') + acc) 0 = 0 := by
    apply foldr_sum_real_odd_vanishes shell2Modes shell2_nodup shell2_neg_closed'
    intro k' hk'
    rw [a2BasisInt_even_shell2 k' hk', hReal k']
    simp only [kDotImC3, C3.conj, CRat.conj]
    grind
  have hReOddZero :
      shell2Modes.foldr (fun k' acc => kDotReC3 (a2BasisOddInt k') (u k') + acc) 0 = 0 := by
    apply foldr_sum_real_odd_vanishes shell2Modes shell2_nodup shell2_neg_closed'
    intro k' hk'
    rw [a2BasisOddInt_neg_shell2 k' hk', hReal k']
    simp only [kDotReC3, C3.conj, CRat.conj]
    push_cast
    grind
  have hReEvenSum :
      shell2Modes.foldr (fun k' acc => 2 * kDotReC3 (a2BasisInt k') (u k') + acc) 0 =
        2 * modeInner shell123Modes u a2Basis := by
    rw [modeInner_shell123_eq_shell2_a2Basis]
    have haux : ∀ (qs : List KVec),
        qs.foldr (fun k' acc => 2 * kDotReC3 (a2BasisInt k') (u k') + acc) 0 =
          2 * modeInner qs u a2Basis := by
      intro qs
      induction qs with
      | nil => simp [modeInner]
      | cons q rest ih =>
        simp only [List.foldr_cons, modeInner] at ih ⊢
        rw [ih, kDotReC3_eq_c3RealInner_a2Basis]
        grind
    exact haux shell2Modes
  have hImOddSum :
      shell2Modes.foldr (fun k' acc => kDotImC3 (a2BasisOddInt k') (u k') + acc) 0 =
        modeInner shell123Modes u a2BasisOdd := by
    rw [modeInner_shell123_eq_shell2_a2BasisOdd]
    have haux : ∀ (qs : List KVec),
        qs.foldr (fun k' acc => kDotImC3 (a2BasisOddInt k') (u k') + acc) 0 =
          modeInner qs u a2BasisOdd := by
      intro qs
      induction qs with
      | nil => rfl
      | cons q rest ih =>
        simp only [List.foldr_cons, modeInner] at ih ⊢
        rw [ih, kDotImC3_eq_c3RealInner_a2BasisOdd]
    exact haux shell2Modes
  rw [hImEvenZero, hReOddZero, hReEvenSum, hImOddSum]
  change c3Scale ((1 : Rat) / 24)
      (c3Add (c3Add (c3Scale (2 * modeInner shell123Modes u a2Basis) (a2Basis k))
                    (c3Scale 0 (kVecToImagC3 (a2BasisInt k))))
             (c3Add (c3Scale 0 (kVecToC3 (a2BasisOddInt k)))
                    (c3Scale (modeInner shell123Modes u a2BasisOdd) (a2BasisOdd k)))) =
    c3Add (c3Scale (modeInner shell123Modes u a2Basis / 12) (a2Basis k))
          (c3Scale (modeInner shell123Modes u a2BasisOdd / 24) (a2BasisOdd k))
  simp only [c3Scale, c3Add, CRat.add]
  congr 1 <;> congr 1 <;> grind

-- -----------------------------------------------------------------------------
-- Public Theorems (Part XXXI)
-- -----------------------------------------------------------------------------

/-- (1) Second independent real, divergence-free, `O24`-equivariant `A2` basis
    field `a2BasisOdd` supported on `shell2Modes` (`|k|² = 2`), generated by the
    odd imaginary seed `(1, 1, 0) ↦ (i, -i, 0)`, with exact energy `24`,
    dissipation `48`, fixed-point property `P_{A2}(a2BasisOdd) = a2BasisOdd`,
    and exact `L²` / `H¹` orthogonality to Part XXX's `a2Basis`. -/
theorem abc_o24_a2Basis_odd_and_orthogonality :
    (∀ k, kDotC3 k (a2BasisOdd k) = CRat.zero) ∧
    (∀ k, a2BasisOdd (kNeg k) = (a2BasisOdd k).conj) ∧
    (∀ g : Fin 24, ∀ k,
      actField g a2BasisOdd k =
        c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (a2BasisOdd k)) ∧
    (∀ k, projField ⟨1, by decide⟩ a2BasisOdd k = a2BasisOdd k) ∧
    (modeEnergy shell123Modes a2BasisOdd = 24 ∧
     modeDiss shell123Modes a2BasisOdd = 48) ∧
    (modeInner shell123Modes a2Basis a2BasisOdd = 0 ∧
     modeDissInner shell123Modes a2Basis a2BasisOdd = 0) := by
  have hdiv : ∀ k, kDotC3 k (a2BasisOdd k) = CRat.zero := by
    intro k
    by_cases hk : k ∈ shell2Modes
    · exact kVecToImagC3_div_zero k (a2BasisOddInt k) (a2BasisOddInt_div_shell2 k hk)
    · rw [a2BasisOdd_eq_zero_of_not_shell2 k hk]
      simp only [kDotC3, c3Zero, CRat.zero, CRat.add, CRat.mul]
      congr 1 <;> grind
  have hreal : ∀ k, a2BasisOdd (kNeg k) = (a2BasisOdd k).conj := by
    intro k
    by_cases hk : k ∈ shell2Modes
    · rw [a2BasisOdd, a2BasisOdd, a2BasisOddInt_neg_shell2 k hk, kVecToImagC3_conj_neg]
    · have hnk : kNeg k ∉ shell2Modes := by
        intro h
        have hback := shell2_neg_closed' (kNeg k) h
        have hnn : kNeg (kNeg k) = k := by cases k with | mk a b => cases b; simp [kNeg]
        exact hk (hnn ▸ hback)
      rw [a2BasisOdd_eq_zero_of_not_shell2 k hk, a2BasisOdd_eq_zero_of_not_shell2 (kNeg k) hnk]
      simp only [c3Zero, C3.conj, CRat.zero, CRat.conj]
      congr 1 <;> congr 1 <;> grind
  have hequiv : ∀ g : Fin 24, ∀ k,
      actField g a2BasisOdd k =
        c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (a2BasisOdd k) := by
    intro g k
    by_cases hk : k ∈ shell2Modes
    · simp only [actField, a2BasisOdd, o24Char_a2_eq_chiA2Int g]
      rw [actC3_kVecToImagC3, c3Scale_int_kVecToImagC3, a2BasisOddInt_equiv_shell2 g k hk]
    · have hgk : actK (inv24 g) k ∉ shell2Modes := by
        intro h
        have hinv := (abc_o24_concrete_inverse_and_shell_closure.2.1 g k).2
        have hback := shell2_inv_closed (actK (inv24 g) k) h (inv24 g)
        rw [inv24_invol' g, hinv] at hback
        exact hk hback
      simp only [actField, actC3]
      rw [a2BasisOdd_eq_zero_of_not_shell2 k hk,
          a2BasisOdd_eq_zero_of_not_shell2 (actK (inv24 g) k) hgk]
      simp only [matMulC3, c3Zero, CRat.zero, c3Scale]
      congr 1 <;> congr 1 <;> grind
  have hfixed : ∀ k, projField ⟨1, by decide⟩ a2BasisOdd k = a2BasisOdd k := by
    intro k
    simp only [projField, sumFin24]
    have hterm :
        allFin24.foldr
          (fun g acc =>
            c3Add (c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g))
              (actField g a2BasisOdd k)) acc)
          c3Zero =
        allFin24.foldr (fun _ acc => c3Add (a2BasisOdd k) acc) c3Zero := by
      congr 1; funext g acc
      rw [hequiv g k, c3Scale_char_sq_a2' g (a2BasisOdd k)]
    rw [hterm, sumFin24_const' (a2BasisOdd k)]
    have hdim : ((o24DimFin ⟨1, by decide⟩ : Rat) / 24) * 24 = 1 := by
      change ((1 : Rat) / 24) * 24 = 1
      grind
    cases h : a2BasisOdd k with | mk x y z =>
      cases x; cases y; cases z
      simp only [c3Scale]
      congr 1 <;> congr 1 <;> (rw [← Rat.mul_assoc, hdim, Rat.one_mul])
  exact ⟨hdiv, hreal, hequiv, hfixed,
         ⟨a2BasisOdd_energy_val, a2BasisOdd_diss_val⟩,
         ⟨modeInner_a2Basis_a2BasisOdd_zero shell123Modes,
          modeDissInner_a2Basis_a2BasisOdd_zero shell123Modes⟩⟩

/-- (2) Complete 2D basis expansion of the real solenoidal `A2` isotypic sector
    on `shell123Modes`: for every real (`∀ k, u (kNeg k) = (u k).conj`)
    solenoidal (`∀ k, kDotC3 k (u k) = CRat.zero`) Fourier field `u : KVec → C3`,
    `P_{A2}(u)` equals `a2Coord1 u · a2Basis + a2Coord2 u · a2BasisOdd` pointwise
    on all `26` modes of `shell123Modes`. -/
theorem abc_o24_shell123_a2_real_solenoidal_2d_completeness (u : KVec → C3)
    (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    ∀ k ∈ shell123Modes,
      projField ⟨1, by decide⟩ u k =
        c3Add (c3Scale (a2Coord1 u) (a2Basis k))
              (c3Scale (a2Coord2 u) (a2BasisOdd k)) := by
  intro k hk
  simp only [shell123Modes, List.mem_append] at hk
  rcases hk with (h1 | h2) | h3
  · rw [abc_o24_shell1_a2_solenoidal_vanishes u hDiv k h1]
    have hns : k ∉ shell2Modes := by revert k h1; decide
    rw [a2Basis_eq_zero_of_not_shell2' k hns, a2BasisOdd_eq_zero_of_not_shell2 k hns,
        c3Scale_zero_vec', c3Scale_zero_vec', c3Add_zero_left']
  · exact shell2_a2_exact_expansion u hReal k h2
  · rw [shell3_a2_solenoidal_vanishes' u hDiv k h3]
    have hns : k ∉ shell2Modes := by revert k h3; decide
    rw [a2Basis_eq_zero_of_not_shell2' k hns, a2BasisOdd_eq_zero_of_not_shell2 k hns,
        c3Scale_zero_vec', c3Scale_zero_vec', c3Add_zero_left']

/-- (3) Exact 2D Parseval identities for the energy and dissipation of the `A2`
    isotypic projection on `shell123Modes` for any real solenoidal Fourier field:
    `E(P_{A2} u) = 12 · c₁² + 24 · c₂²` and `D(P_{A2} u) = 24 · c₁² + 48 · c₂²`. -/
theorem abc_o24_shell123_a2_exact_2d_parseval (u : KVec → C3)
    (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    modeEnergy shell123Modes (projField ⟨1, by decide⟩ u) =
      12 * a2Coord1 u * a2Coord1 u + 24 * a2Coord2 u * a2Coord2 u ∧
    modeDiss shell123Modes (projField ⟨1, by decide⟩ u) =
      24 * a2Coord1 u * a2Coord1 u + 48 * a2Coord2 u * a2Coord2 u := by
  have hexp := abc_o24_shell123_a2_real_solenoidal_2d_completeness u hReal hDiv
  have horth := abc_o24_a2Basis_odd_and_orthogonality
  have hE1 : modeEnergy shell123Modes a2Basis = 12 :=
    (abc_o24_shell23_a2_explicit_basis_and_coordinates u).2.2.2.2.1
  have hD1 : modeDiss shell123Modes a2Basis = 24 :=
    (abc_o24_shell23_a2_explicit_basis_and_coordinates u).2.2.2.2.2.2.1
  have hE2 : modeEnergy shell123Modes a2BasisOdd = 24 := horth.2.2.2.2.1.1
  have hD2 : modeDiss shell123Modes a2BasisOdd = 48 := horth.2.2.2.2.1.2
  have hI0 : modeInner shell123Modes a2Basis a2BasisOdd = 0 := horth.2.2.2.2.2.1
  have hDI0 : modeDissInner shell123Modes a2Basis a2BasisOdd = 0 := horth.2.2.2.2.2.2
  let lin : KVec → C3 :=
    fun k => c3Add (c3Scale (a2Coord1 u) (a2Basis k)) (c3Scale (a2Coord2 u) (a2BasisOdd k))
  have hE : modeEnergy shell123Modes (projField ⟨1, by decide⟩ u) =
      12 * a2Coord1 u * a2Coord1 u + 24 * a2Coord2 u * a2Coord2 u := by
    change modeInner shell123Modes (projField ⟨1, by decide⟩ u) (projField ⟨1, by decide⟩ u) = _
    rw [modeInner_congr_left shell123Modes _ lin _ hexp,
        modeInner_congr_right shell123Modes lin _ lin hexp,
        modeInner_lincomb_self shell123Modes (a2Coord1 u) (a2Coord2 u) a2Basis a2BasisOdd,
        hE1, hE2, hI0]
    grind
  have hD : modeDiss shell123Modes (projField ⟨1, by decide⟩ u) =
      24 * a2Coord1 u * a2Coord1 u + 48 * a2Coord2 u * a2Coord2 u := by
    change modeDissInner shell123Modes (projField ⟨1, by decide⟩ u) (projField ⟨1, by decide⟩ u) = _
    rw [modeDissInner_congr shell123Modes _ lin _ lin hexp hexp,
        modeDissInner_lincomb_self shell123Modes (a2Coord1 u) (a2Coord2 u) a2Basis a2BasisOdd,
        hD1, hD2, hDI0]
    grind
  exact ⟨hE, hD⟩

/-- (4) End-to-end bridge combining the complete 2D real solenoidal `A2` basis,
    orthogonality, coordinate expansion, and exact Parseval decomposition on
    `shell123Modes` with Part XXX's
    `abc_o24_shell123_a2_end_to_end_enhanced_bridge_Re_lt_1616185` for any
    `ν > mu22` (`Re < 1.616185`). -/
theorem abc_o24_shell123_a2_2d_completeness_end_to_end_Re_lt_1616185
    (g : Fin 24) (k : KVec) (w : C3)
    (ρ σ : Fin 5)
    (v : KVec → C3) (nu : Rat)
    (c : O24ProjectedCert shell123Modes v)
    (hnu : mu22 < nu)
    (hRealV : ∀ q, v (kNeg q) = (v q).conj)
    (hDivAll : ∀ q, kDotC3 q (v q) = CRat.zero)
    (hSteady : nu * fourierDiss shell123Modes v +
      (trilinearAdvection shell123Modes v v v).re -
      c.B_S.eval v v ≤ 0)
    (vseq : Nat → KVec → C3) (dt : Rat)
    (cseq : ∀ n, O24ProjectedCert shell123Modes (vseq n))
    (hdt : (0 : Rat) < dt)
    (hRealSeq : ∀ n q, vseq n (kNeg q) = (vseq n q).conj)
    (hDivSeq : ∀ n, ∀ q ∈ shell123Modes, kDotC3 q (vseq n q) = CRat.zero)
    (hbal : ∀ n : Nat,
      fourierEnergy shell123Modes (vseq (n + 1)) - fourierEnergy shell123Modes (vseq n) ≤
        -2 * dt * (nu * fourierDiss shell123Modes (vseq (n + 1)) +
          (trilinearAdvection shell123Modes (vseq (n + 1)) (vseq (n + 1)) (vseq (n + 1))).re -
          (cseq (n + 1)).B_S.eval (vseq (n + 1)) (vseq (n + 1)))) :
    let rate : Rat := 2 * (nu - mu22)
    (modeEnergy shell123Modes a2BasisOdd = 24 ∧
     modeDiss shell123Modes a2BasisOdd = 48 ∧
     modeInner shell123Modes a2Basis a2BasisOdd = 0 ∧
     modeDissInner shell123Modes a2Basis a2BasisOdd = 0) ∧
    (∀ q ∈ shell123Modes,
      projField ⟨1, by decide⟩ v q =
        c3Add (c3Scale (a2Coord1 v) (a2Basis q))
              (c3Scale (a2Coord2 v) (a2BasisOdd q))) ∧
    (modeEnergy shell123Modes (projField ⟨1, by decide⟩ v) =
      12 * a2Coord1 v * a2Coord1 v + 24 * a2Coord2 v * a2Coord2 v ∧
     modeDiss shell123Modes (projField ⟨1, by decide⟩ v) =
      24 * a2Coord1 v * a2Coord1 v + 48 * a2Coord2 v * a2Coord2 v) ∧
    ((nu - mu22) * fourierEnergy shell123Modes v ≤
       nu * fourierDiss shell123Modes v - c.B_S.eval v v ∧
     trilinearAdvection shell123Modes v v v = CRat.zero ∧
     fourierDiss shell123Modes v = 0 ∧
     fourierEnergy shell123Modes v = 0) ∧
    ((0 : Rat) < rate ∧
     ∀ n : Nat, (1 + rate * dt) ^ n * fourierEnergy shell123Modes (vseq n) ≤
       fourierEnergy shell123Modes (vseq 0)) := by
  have h1 := abc_o24_a2Basis_odd_and_orthogonality
  have h2 := abc_o24_shell123_a2_real_solenoidal_2d_completeness v hRealV hDivAll
  have h3 := abc_o24_shell123_a2_exact_2d_parseval v hRealV hDivAll
  have h30 := abc_o24_shell123_a2_end_to_end_enhanced_bridge_Re_lt_1616185
    g k w ρ σ v nu c hnu hRealV hDivAll hSteady
    vseq dt cseq hdt hRealSeq hDivSeq hbal
  exact ⟨⟨h1.2.2.2.2.1.1, h1.2.2.2.2.1.2, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2⟩,
         h2, h3, h30.2.2.2.1, h30.2.2.2.2⟩

end M6Part31O24ConcreteA2Shell2Completeness

-- Axiom audits for all 4 public theorems in Part XXXI
#print axioms M6Part31O24ConcreteA2Shell2Completeness.abc_o24_a2Basis_odd_and_orthogonality
#print axioms M6Part31O24ConcreteA2Shell2Completeness.abc_o24_shell123_a2_real_solenoidal_2d_completeness
#print axioms M6Part31O24ConcreteA2Shell2Completeness.abc_o24_shell123_a2_exact_2d_parseval
#print axioms M6Part31O24ConcreteA2Shell2Completeness.abc_o24_shell123_a2_2d_completeness_end_to_end_Re_lt_1616185

-- =============================================================================
-- Part XXXII: Concrete A1 (ρ = 0) Rank-1 Factorization, Vanishing on Shells 1–3,
-- Exact Parseval Decomposition & Combined A1⊕A2 End-to-End Bridge
-- =============================================================================

namespace M6Part32O24ConcreteA1BasisAndCompleteness

open NS.SerrinSOSCertC
open NS.SerrinSOSCertC.M6Part23FourierEnergyBridge
open M6Part25O24ParsevalProjection
open M6Part26O24ConcreteLatticeAction
open M6Part27O24ConcreteProjectorAverage
open M6Part28O24ConcreteParsevalAndA2
open M6Part29O24ConcreteShells123
open M6Part30O24ConcreteA2BasisExtraction
open M6Part31O24ConcreteA2Shell2Completeness

/-- Partial `A1` (`ρ = 0`, `χ_{A1}(g) = 1`) projector matrix
    `∑_{g ∈ O24, g⁻¹ k = k'} R_g`. -/
def partialMatA1 (k k' : KVec) : Mat3 :=
  allFin24.foldr
    (fun g acc =>
      if actK (inv24 g) k == k' then
        matAdd (o24Mat g) acc
      else acc)
    zeroMat3

/-- Concrete `A1` real solenoidal basis representative on `shell123Modes`.
    Because the real solenoidal `A1` isotypic sector has exact dimension `0`
    on each of `shell1Modes`, `shell2Modes`, and `shell3Modes`, the canonical
    basis field is identically zero. -/
def a1Basis (_k : KVec) : C3 := c3Zero

-- -----------------------------------------------------------------------------
-- Internal helpers (algebraic + kernel-decided finite checks)
-- -----------------------------------------------------------------------------

private theorem o24Char_a1_eq_one (g : Fin 24) :
    o24Char ⟨0, by decide⟩ (classOf24 g) = 1 := by
  revert g
  decide

private theorem c3Add_zero_left_a1 (a : C3) : c3Add c3Zero a = a := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Add, c3Zero, CRat.add, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem c3Add_zero_right_a1 (a : C3) : c3Add a c3Zero = a := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Add, c3Zero, CRat.add, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem c3Add_comm_a1 (a b : C3) : c3Add a b = c3Add b a := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases ax; cases ay; cases az; cases bx; cases by_; cases bz
      simp only [c3Add, CRat.add]
      congr 1 <;> congr 1 <;> grind

private theorem c3Add_assoc_a1 (a b c : C3) :
    c3Add (c3Add a b) c = c3Add a (c3Add b c) := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases c with | mk cx cy cz =>
        cases ax; cases ay; cases az; cases bx; cases by_; cases bz; cases cx; cases cy; cases cz
        simp only [c3Add, CRat.add]
        congr 1 <;> congr 1 <;> grind

private theorem c3Scale_one_a1 (a : C3) : c3Scale 1 a = a := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Scale]
    congr 1 <;> congr 1 <;> grind

private theorem c3Scale_zero_vec_a1 (r : Rat) : c3Scale r c3Zero = c3Zero := by
  simp [c3Scale, c3Zero, CRat.zero]

private theorem matMulC3_add_a1 (A B : Mat3) (w : C3) :
    matMulC3 (matAdd A B) w = c3Add (matMulC3 A w) (matMulC3 B w) := by
  cases A with | mk ar1 rest1 =>
    cases rest1 with | mk ar2 ar3 =>
      cases B with | mk br1 rest2 =>
        cases rest2 with | mk br2 br3 =>
          cases w with | mk x y z =>
            cases x; cases y; cases z
            simp only [matMulC3, matAdd, c3Add, CRat.add]
            congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem matMulC3_scaleInt_a1 (c : Int) (A : Mat3) (w : C3) :
    matMulC3 (matScaleInt c A) w = c3Scale (c : Rat) (matMulC3 A w) := by
  cases A with | mk r1 rest =>
    cases rest with | mk r2 r3 =>
      cases w with | mk x y z =>
        cases x; cases y; cases z
        simp only [matMulC3, matScaleInt, c3Scale]
        congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem matMulC3_zero_a1 (w : C3) : matMulC3 zeroMat3 w = c3Zero := by
  cases w with | mk x y z =>
    cases x; cases y; cases z
    simp only [matMulC3, zeroMat3, c3Zero, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem matMulC3_outerK_zero_a1 (k k' : KVec) (w : C3)
    (hdiv : kDotC3 k' w = CRat.zero) :
    matMulC3 (outerK k k') w = c3Zero := by
  cases k with | mk k1 kr =>
    cases kr with | mk k2 k3 =>
      cases k' with | mk p1 pr =>
        cases pr with | mk p2 p3 =>
          cases w with | mk x y z =>
            cases x with | mk xr xi =>
              cases y with | mk yr yi =>
                cases z with | mk zr zi =>
                  have hre : (kDotC3 (p1, p2, p3) ⟨⟨xr, xi⟩, ⟨yr, yi⟩, ⟨zr, zi⟩⟩).re = 0 := by
                    rw [hdiv]; rfl
                  have him : (kDotC3 (p1, p2, p3) ⟨⟨xr, xi⟩, ⟨yr, yi⟩, ⟨zr, zi⟩⟩).im = 0 := by
                    rw [hdiv]; rfl
                  simp only [kDotC3, CRat.add, CRat.mul] at hre him
                  simp only [matMulC3, outerK, c3Zero, CRat.zero]
                  congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem foldr_c3Add_filter_split_a1 (gs : List (Fin 24)) (u : KVec → C3)
    (k k' : KVec) :
    gs.foldr (fun g acc => c3Add (actField g u k) acc) c3Zero =
    c3Add
      (matMulC3
        (gs.foldr
          (fun g acc =>
            if actK (inv24 g) k == k' then
              matAdd (o24Mat g) acc
            else acc)
          zeroMat3)
        (u k'))
      (gs.foldr
        (fun g acc =>
          if actK (inv24 g) k == k' then acc
          else c3Add (actField g u k) acc)
        c3Zero) := by
  induction gs with
  | nil =>
    simp [matMulC3_zero_a1, c3Add_zero_left_a1]
  | cons g rest ih =>
    simp only [List.foldr_cons]
    by_cases h : (actK (inv24 g) k == k') = true
    · have hk : actK (inv24 g) k = k' := eq_of_beq h
      simp only [h, ite_true]
      rw [ih, matMulC3_add_a1]
      simp only [actField, actC3, hk]
      rw [c3Add_assoc_a1]
    · have hf : (actK (inv24 g) k == k') = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ite_false]
      rw [ih]
      calc c3Add (actField g u k) (c3Add _ _)
        = c3Add _ (c3Add (actField g u k) _) := by
            rw [← c3Add_assoc_a1, c3Add_comm_a1 (actField g u k), c3Add_assoc_a1]

private theorem foldr_partialMat_filter_ne_a1 (gs : List (Fin 24)) (k k' q : KVec)
    (hne : q ≠ k') :
    (gs.filter (fun g => !(actK (inv24 g) k == k'))).foldr
      (fun g macc =>
        if actK (inv24 g) k == q then
          matAdd (o24Mat g) macc
        else macc)
      zeroMat3 =
    gs.foldr
      (fun g macc =>
        if actK (inv24 g) k == q then
          matAdd (o24Mat g) macc
        else macc)
      zeroMat3 := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.filter_cons, List.foldr_cons]
    by_cases h1 : (actK (inv24 g) k == k') = true
    · have h2 : (actK (inv24 g) k == q) = false := by
        have hk' : actK (inv24 g) k = k' := eq_of_beq h1
        rw [hk']
        exact beq_false_of_ne (Ne.symm hne)
      rw [h1, h2]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ih]
    · have hf1 : (actK (inv24 g) k == k') = false := Bool.eq_false_iff.mpr h1
      rw [hf1]
      simp only [Bool.not_false, ite_true, List.foldr_cons, ih]

private theorem foldr_c3Add_group_by_modes_a1 (modes : List KVec) (hnd : modes.Nodup)
    (gs : List (Fin 24)) (u : KVec → C3) (k : KVec)
    (hmem : ∀ g ∈ gs, actK (inv24 g) k ∈ modes) :
    gs.foldr (fun g acc => c3Add (actField g u k) acc) c3Zero =
    modes.foldr
      (fun k' acc =>
        c3Add
          (matMulC3
            (gs.foldr
              (fun g macc =>
                if actK (inv24 g) k == k' then
                  matAdd (o24Mat g) macc
                else macc)
              zeroMat3)
            (u k'))
          acc)
      c3Zero := by
  induction modes generalizing gs with
  | nil =>
    cases gs with
    | nil => rfl
    | cons g _ =>
      exact absurd (hmem g (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons k' ks ih =>
    have ⟨hk'_not_in, hnd_ks⟩ := List.nodup_cons.mp hnd
    simp only [List.foldr_cons]
    rw [foldr_c3Add_filter_split_a1 gs u k k']
    congr 1
    let gs' := gs.filter (fun g => !(actK (inv24 g) k == k'))
    have hfilt :
        gs.foldr
          (fun g acc =>
            if actK (inv24 g) k == k' then acc
            else c3Add (actField g u k) acc)
          c3Zero =
        gs'.foldr
          (fun g acc => c3Add (actField g u k) acc)
          c3Zero := by
      dsimp only [gs']
      clear ih hmem hk'_not_in hnd_ks
      induction gs with
      | nil => rfl
      | cons g rest ihr =>
        simp only [List.foldr_cons, List.filter_cons]
        by_cases h : (actK (inv24 g) k == k') = true
        · rw [h]; simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, ihr]
        · have hf : (actK (inv24 g) k == k') = false := Bool.eq_false_iff.mpr h
          rw [hf]; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
                              List.foldr_cons, ihr]
    rw [hfilt]
    have hmem' : ∀ g ∈ gs', actK (inv24 g) k ∈ ks := by
      intro g hg
      have ⟨hgin, hne_b⟩ := List.mem_filter.mp hg
      have hin := hmem g hgin
      rcases List.mem_cons.mp hin with heq | hks
      · simp [heq] at hne_b
      · exact hks
    rw [ih hnd_ks gs' hmem']
    have hfold_eq :
        ∀ (qs : List KVec), (∀ q ∈ qs, q ≠ k') →
        qs.foldr
          (fun q acc =>
            c3Add
              (matMulC3
                (gs'.foldr
                  (fun g macc =>
                    if actK (inv24 g) k == q then
                      matAdd (o24Mat g) macc
                    else macc)
                  zeroMat3)
                (u q))
              acc)
          c3Zero =
        qs.foldr
          (fun q acc =>
            c3Add
              (matMulC3
                (gs.foldr
                  (fun g macc =>
                    if actK (inv24 g) k == q then
                      matAdd (o24Mat g) macc
                    else macc)
                  zeroMat3)
                (u q))
              acc)
          c3Zero := by
      intro qs hqs
      induction qs with
      | nil => rfl
      | cons q rest ihr =>
        simp only [List.foldr_cons]
        have hqne : q ≠ k' := hqs q (List.mem_cons_self ..)
        rw [foldr_partialMat_filter_ne_a1 gs k k' q hqne]
        rw [ihr (fun r hr => hqs r (List.mem_cons_of_mem q hr))]
    exact hfold_eq ks (fun q hq heq => hk'_not_in (heq ▸ hq))

private theorem projField_a1_eq_grouped (modes : List KVec) (hnd : modes.Nodup)
    (u : KVec → C3) (k : KVec)
    (hmem : ∀ g : Fin 24, actK (inv24 g) k ∈ modes) :
    projField ⟨0, by decide⟩ u k =
      c3Scale ((o24DimFin ⟨0, by decide⟩ : Rat) / 24)
        (modes.foldr (fun k' acc => c3Add (matMulC3 (partialMatA1 k k') (u k')) acc) c3Zero) := by
  simp only [projField, sumFin24]
  congr 1
  have hchar :
      allFin24.foldr
        (fun g acc => c3Add (c3Scale (o24Char ⟨0, by decide⟩ (classOf24 g)) (actField g u k)) acc)
        c3Zero =
      allFin24.foldr
        (fun g acc => c3Add (actField g u k) acc)
        c3Zero := by
    congr 1
    funext g acc
    rw [o24Char_a1_eq_one g, c3Scale_one_a1]
  rw [hchar]
  exact foldr_c3Add_group_by_modes_a1 modes hnd allFin24 u k (fun g _ => hmem g)

/-- Exact rank-1 gradient factorization of `partialMatA1` on `shell1Modes`
    (`|k|² = 1`): `M_{A1}(k, k') = 4 · (k k'ᵀ)` for all `36` pairs. -/
private theorem shell1_partialMatA1_decomp (k k' : KVec)
    (hk : k ∈ shell1Modes) (hk' : k' ∈ shell1Modes) :
    partialMatA1 k k' = matScaleInt 4 (outerK k k') := by
  have hall : (shell1Modes.all fun a => shell1Modes.all fun b =>
      partialMatA1 a b == matScaleInt 4 (outerK a b)) = true := by decide
  rw [List.all_eq_true] at hall
  have h := hall k hk
  rw [List.all_eq_true] at h
  exact eq_of_beq (h k' hk')

/-- Exact rank-1 gradient factorization of `partialMatA1` on `shell2Modes`
    (`|k|² = 2`): `M_{A1}(k, k') = k k'ᵀ` for all `144` pairs. -/
private theorem shell2_partialMatA1_decomp (k k' : KVec)
    (hk : k ∈ shell2Modes) (hk' : k' ∈ shell2Modes) :
    partialMatA1 k k' = outerK k k' := by
  have hall : (shell2Modes.all fun a => shell2Modes.all fun b =>
      partialMatA1 a b == outerK a b) = true := by decide
  rw [List.all_eq_true] at hall
  have h := hall k hk
  rw [List.all_eq_true] at h
  exact eq_of_beq (h k' hk')

/-- Exact rank-1 gradient factorization of `partialMatA1` on `shell3Modes`
    (`|k|² = 3`): `M_{A1}(k, k') = k k'ᵀ` for all `64` pairs. -/
private theorem shell3_partialMatA1_decomp (k k' : KVec)
    (hk : k ∈ shell3Modes) (hk' : k' ∈ shell3Modes) :
    partialMatA1 k k' = outerK k k' := by
  have hall : (shell3Modes.all fun a => shell3Modes.all fun b =>
      partialMatA1 a b == outerK a b) = true := by decide
  rw [List.all_eq_true] at hall
  have h := hall k hk
  rw [List.all_eq_true] at h
  exact eq_of_beq (h k' hk')

private theorem shell1_a1_solenoidal_vanishes (u : KVec → C3)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    ∀ k ∈ shell1Modes, projField ⟨0, by decide⟩ u k = c3Zero := by
  have hnd1 : shell1Modes.Nodup := by decide
  have hcl1 : ∀ k ∈ shell1Modes, ∀ g : Fin 24, actK (inv24 g) k ∈ shell1Modes := by
    intro k hk g; revert k hk g; decide
  intro k hk
  rw [projField_a1_eq_grouped shell1Modes hnd1 u k (hcl1 k hk)]
  have hzero :
      ∀ (qs : List KVec), (∀ k' ∈ qs, k' ∈ shell1Modes) →
      qs.foldr (fun k' acc => c3Add (matMulC3 (partialMatA1 k k') (u k')) acc) c3Zero = c3Zero := by
    intro qs hqs
    induction qs with
    | nil => rfl
    | cons k' rest ih =>
      simp only [List.foldr_cons]
      have hk' : k' ∈ shell1Modes := hqs k' (List.mem_cons_self ..)
      rw [shell1_partialMatA1_decomp k k' hk hk', matMulC3_scaleInt_a1,
          matMulC3_outerK_zero_a1 k k' (u k') (hDiv k'), c3Scale_zero_vec_a1,
          c3Add_zero_left_a1, ih (fun q hq => hqs q (List.mem_cons_of_mem k' hq))]
  rw [hzero shell1Modes (fun _ h => h), c3Scale_zero_vec_a1]

private theorem shell2_a1_solenoidal_vanishes (u : KVec → C3)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    ∀ k ∈ shell2Modes, projField ⟨0, by decide⟩ u k = c3Zero := by
  have hnd2 : shell2Modes.Nodup := by decide
  have hcl2 : ∀ k ∈ shell2Modes, ∀ g : Fin 24, actK (inv24 g) k ∈ shell2Modes := by
    intro k hk g; revert k hk g; decide
  intro k hk
  rw [projField_a1_eq_grouped shell2Modes hnd2 u k (hcl2 k hk)]
  have hzero :
      ∀ (qs : List KVec), (∀ k' ∈ qs, k' ∈ shell2Modes) →
      qs.foldr (fun k' acc => c3Add (matMulC3 (partialMatA1 k k') (u k')) acc) c3Zero = c3Zero := by
    intro qs hqs
    induction qs with
    | nil => rfl
    | cons k' rest ih =>
      simp only [List.foldr_cons]
      have hk' : k' ∈ shell2Modes := hqs k' (List.mem_cons_self ..)
      rw [shell2_partialMatA1_decomp k k' hk hk',
          matMulC3_outerK_zero_a1 k k' (u k') (hDiv k'),
          c3Add_zero_left_a1, ih (fun q hq => hqs q (List.mem_cons_of_mem k' hq))]
  rw [hzero shell2Modes (fun _ h => h), c3Scale_zero_vec_a1]

private theorem shell3_a1_solenoidal_vanishes (u : KVec → C3)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    ∀ k ∈ shell3Modes, projField ⟨0, by decide⟩ u k = c3Zero := by
  have hnd3 : shell3Modes.Nodup := by decide
  have hcl3 : ∀ k ∈ shell3Modes, ∀ g : Fin 24, actK (inv24 g) k ∈ shell3Modes := by
    intro k hk g; revert k hk g; decide
  intro k hk
  rw [projField_a1_eq_grouped shell3Modes hnd3 u k (hcl3 k hk)]
  have hzero :
      ∀ (qs : List KVec), (∀ k' ∈ qs, k' ∈ shell3Modes) →
      qs.foldr (fun k' acc => c3Add (matMulC3 (partialMatA1 k k') (u k')) acc) c3Zero = c3Zero := by
    intro qs hqs
    induction qs with
    | nil => rfl
    | cons k' rest ih =>
      simp only [List.foldr_cons]
      have hk' : k' ∈ shell3Modes := hqs k' (List.mem_cons_self ..)
      rw [shell3_partialMatA1_decomp k k' hk hk',
          matMulC3_outerK_zero_a1 k k' (u k') (hDiv k'),
          c3Add_zero_left_a1, ih (fun q hq => hqs q (List.mem_cons_of_mem k' hq))]
  rw [hzero shell3Modes (fun _ h => h), c3Scale_zero_vec_a1]

private theorem modeInner_eq_zero_of_left_zero (modes : List KVec) (u v : KVec → C3)
    (h : ∀ k ∈ modes, u k = c3Zero) :
    modeInner modes u v = 0 := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeInner, List.foldr_cons] at ih ⊢
    rw [h k (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem k hq))]
    simp only [c3RealInner, c3Zero, CRat.zero]
    grind

private theorem modeDissInner_eq_zero_of_left_zero (modes : List KVec) (u v : KVec → C3)
    (h : ∀ k ∈ modes, u k = c3Zero) :
    modeDissInner modes u v = 0 := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeDissInner, List.foldr_cons] at ih ⊢
    rw [h k (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem k hq))]
    simp only [c3RealInner, c3Zero, CRat.zero]
    grind

private theorem modeEnergy_congr_a1 (modes : List KVec) (u v : KVec → C3)
    (h : ∀ k ∈ modes, u k = v k) :
    modeEnergy modes u = modeEnergy modes v := by
  change modeInner modes u u = modeInner modes v v
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeInner, List.foldr_cons] at ih ⊢
    rw [h k (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem k hq))]

private theorem modeDiss_congr_a1 (modes : List KVec) (u v : KVec → C3)
    (h : ∀ k ∈ modes, u k = v k) :
    modeDiss modes u = modeDiss modes v := by
  change modeDissInner modes u u = modeDissInner modes v v
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeDissInner, List.foldr_cons] at ih ⊢
    rw [h k (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem k hq))]

private theorem foldr_c3Add_zero_a1 (xs : List (Fin 24)) :
    xs.foldr (fun _ acc => c3Add c3Zero acc) c3Zero = c3Zero := by
  induction xs with
  | nil => rfl
  | cons _ rest ih =>
    simp only [List.foldr_cons]
    rw [c3Add_zero_left_a1, ih]

-- -----------------------------------------------------------------------------
-- Public Theorems (Part XXXII)
-- -----------------------------------------------------------------------------

/-- (1) Exact rank-1 gradient factorizations of `partialMatA1` on `shell1Modes`,
    `shell2Modes`, and `shell3Modes` (showing the full `A1` sector on each shell
    is purely longitudinal, hence `dim(A1_sol) = 0`), together with the canonical
    zero `A1` basis field `a1Basis` satisfying solenoidality, reality, exact
    `A1`-invariance, fixed-point property, exact energy/dissipation `0`, and
    exact `L²`/`H¹` orthogonality to both `a2Basis` and `a2BasisOdd`. -/
theorem abc_o24_a1_shell123_exact_basis_and_orthogonality :
    (∀ k ∈ shell1Modes, ∀ k' ∈ shell1Modes, partialMatA1 k k' = matScaleInt 4 (outerK k k')) ∧
    (∀ k ∈ shell2Modes, ∀ k' ∈ shell2Modes, partialMatA1 k k' = outerK k k') ∧
    (∀ k ∈ shell3Modes, ∀ k' ∈ shell3Modes, partialMatA1 k k' = outerK k k') ∧
    (∀ k, kDotC3 k (a1Basis k) = CRat.zero) ∧
    (∀ k, a1Basis (kNeg k) = (a1Basis k).conj) ∧
    (∀ g : Fin 24, ∀ k, actField g a1Basis k = a1Basis k) ∧
    (∀ k, projField ⟨0, by decide⟩ a1Basis k = a1Basis k) ∧
    (modeEnergy shell123Modes a1Basis = 0 ∧
     modeDiss shell123Modes a1Basis = 0) ∧
    (modeInner shell123Modes a1Basis a2Basis = 0 ∧
     modeDissInner shell123Modes a1Basis a2Basis = 0 ∧
     modeInner shell123Modes a1Basis a2BasisOdd = 0 ∧
     modeDissInner shell123Modes a1Basis a2BasisOdd = 0) := by
  have hdiv : ∀ k, kDotC3 k (a1Basis k) = CRat.zero := by
    intro k
    simp only [a1Basis, kDotC3, c3Zero, CRat.zero, CRat.add, CRat.mul]
    congr 1 <;> grind
  have hreal : ∀ k, a1Basis (kNeg k) = (a1Basis k).conj := by
    intro k
    simp only [a1Basis, c3Zero, C3.conj, CRat.zero, CRat.conj]
    congr 1 <;> congr 1 <;> grind
  have hinv : ∀ g : Fin 24, ∀ k, actField g a1Basis k = a1Basis k := by
    intro g k
    simp only [actField, actC3, a1Basis, matMulC3, c3Zero, CRat.zero]
    congr 1 <;> congr 1 <;> grind
  have hfix : ∀ k, projField ⟨0, by decide⟩ a1Basis k = a1Basis k := by
    intro k
    simp only [projField, sumFin24]
    have hterm :
        allFin24.foldr
          (fun g acc =>
            c3Add (c3Scale (o24Char ⟨0, by decide⟩ (classOf24 g))
              (actField g a1Basis k)) acc)
          c3Zero =
        allFin24.foldr (fun _ acc => c3Add c3Zero acc) c3Zero := by
      congr 1; funext g acc
      rw [hinv g k, a1Basis, c3Scale_zero_vec_a1]
    rw [hterm, foldr_c3Add_zero_a1, c3Scale_zero_vec_a1, a1Basis]
  exact ⟨fun k hk k' hk' => shell1_partialMatA1_decomp k k' hk hk',
         fun k hk k' hk' => shell2_partialMatA1_decomp k k' hk hk',
         fun k hk k' hk' => shell3_partialMatA1_decomp k k' hk hk',
         hdiv, hreal, hinv, hfix,
         ⟨modeInner_eq_zero_of_left_zero shell123Modes a1Basis a1Basis (fun _ _ => rfl),
          modeDissInner_eq_zero_of_left_zero shell123Modes a1Basis a1Basis (fun _ _ => rfl)⟩,
         ⟨modeInner_eq_zero_of_left_zero shell123Modes a1Basis a2Basis (fun _ _ => rfl),
          modeDissInner_eq_zero_of_left_zero shell123Modes a1Basis a2Basis (fun _ _ => rfl),
          modeInner_eq_zero_of_left_zero shell123Modes a1Basis a2BasisOdd (fun _ _ => rfl),
          modeDissInner_eq_zero_of_left_zero shell123Modes a1Basis a2BasisOdd (fun _ _ => rfl)⟩⟩

/-- (2) Complete `A1` (`ρ = 0`) real solenoidal decomposition on `shell123Modes`:
    for every real solenoidal Fourier field `u : KVec → C3` and every mode
    `k ∈ shell123Modes`, the `A1` projection `P_{A1}(u)` vanishes identically
    (matching the empty linear combination of concrete `A1` basis fields). -/
theorem abc_o24_shell123_a1_real_solenoidal_completeness (u : KVec → C3)
    (_hReal : ∀ k, u (kNeg k) = (u k).conj)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    ∀ k ∈ shell123Modes,
      projField ⟨0, by decide⟩ u k = a1Basis k := by
  intro k hk
  simp only [shell123Modes, List.mem_append] at hk
  rcases hk with (h1 | h2) | h3
  · exact shell1_a1_solenoidal_vanishes u hDiv k h1
  · exact shell2_a1_solenoidal_vanishes u hDiv k h2
  · exact shell3_a1_solenoidal_vanishes u hDiv k h3

/-- (3) Exact Parseval identities for the `A1` isotypic projection on
    `shell123Modes` for any real solenoidal Fourier field:
    `E(P_{A1} u) = 0`, `D(P_{A1} u) = 0`, and the sharpened Poincaré inequality
    `C · E(P_{A1} u) ≤ D(P_{A1} u)` holds for every rational `C`. -/
theorem abc_o24_shell123_a1_exact_parseval (u : KVec → C3)
    (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    modeEnergy shell123Modes (projField ⟨0, by decide⟩ u) = 0 ∧
    modeDiss shell123Modes (projField ⟨0, by decide⟩ u) = 0 ∧
    (∀ C : Rat,
      C * modeEnergy shell123Modes (projField ⟨0, by decide⟩ u) ≤
        modeDiss shell123Modes (projField ⟨0, by decide⟩ u)) := by
  have hzero := abc_o24_shell123_a1_real_solenoidal_completeness u hReal hDiv
  have hE : modeEnergy shell123Modes (projField ⟨0, by decide⟩ u) = 0 := by
    rw [modeEnergy_congr_a1 shell123Modes _ a1Basis hzero]
    exact modeInner_eq_zero_of_left_zero shell123Modes a1Basis a1Basis (fun _ _ => rfl)
  have hD : modeDiss shell123Modes (projField ⟨0, by decide⟩ u) = 0 := by
    rw [modeDiss_congr_a1 shell123Modes _ a1Basis hzero]
    exact modeDissInner_eq_zero_of_left_zero shell123Modes a1Basis a1Basis (fun _ _ => rfl)
  refine ⟨hE, hD, ?_⟩
  intro C
  rw [hE, hD]
  grind

/-- (4) Combined `A1 ⊕ A2` end-to-end bridge on `shell123Modes` pairing the
    complete `A1` (`ρ = 0`, 0-dimensional) and `A2` (`ρ = 1`, 2-dimensional)
    real solenoidal decompositions with Part XXXI's
    `abc_o24_shell123_a2_2d_completeness_end_to_end_Re_lt_1616185` for any
    `ν > mu22` (`Re < 1.616185`). -/
theorem abc_o24_shell123_a1_a2_combined_end_to_end_Re_lt_1616185
    (g : Fin 24) (k : KVec) (w : C3)
    (ρ σ : Fin 5)
    (v : KVec → C3) (nu : Rat)
    (c : O24ProjectedCert shell123Modes v)
    (hnu : mu22 < nu)
    (hRealV : ∀ q, v (kNeg q) = (v q).conj)
    (hDivAll : ∀ q, kDotC3 q (v q) = CRat.zero)
    (hSteady : nu * fourierDiss shell123Modes v +
      (trilinearAdvection shell123Modes v v v).re -
      c.B_S.eval v v ≤ 0)
    (vseq : Nat → KVec → C3) (dt : Rat)
    (cseq : ∀ n, O24ProjectedCert shell123Modes (vseq n))
    (hdt : (0 : Rat) < dt)
    (hRealSeq : ∀ n q, vseq n (kNeg q) = (vseq n q).conj)
    (hDivSeq : ∀ n, ∀ q ∈ shell123Modes, kDotC3 q (vseq n q) = CRat.zero)
    (hbal : ∀ n : Nat,
      fourierEnergy shell123Modes (vseq (n + 1)) - fourierEnergy shell123Modes (vseq n) ≤
        -2 * dt * (nu * fourierDiss shell123Modes (vseq (n + 1)) +
          (trilinearAdvection shell123Modes (vseq (n + 1)) (vseq (n + 1)) (vseq (n + 1))).re -
          (cseq (n + 1)).B_S.eval (vseq (n + 1)) (vseq (n + 1)))) :
    let rate : Rat := 2 * (nu - mu22)
    (∀ q ∈ shell123Modes,
      c3Add (projField ⟨0, by decide⟩ v q) (projField ⟨1, by decide⟩ v q) =
        c3Add (c3Scale (a2Coord1 v) (a2Basis q))
              (c3Scale (a2Coord2 v) (a2BasisOdd q))) ∧
    (modeEnergy shell123Modes
        (fun q => c3Add (projField ⟨0, by decide⟩ v q) (projField ⟨1, by decide⟩ v q)) =
      12 * a2Coord1 v * a2Coord1 v + 24 * a2Coord2 v * a2Coord2 v ∧
     modeDiss shell123Modes
        (fun q => c3Add (projField ⟨0, by decide⟩ v q) (projField ⟨1, by decide⟩ v q)) =
      24 * a2Coord1 v * a2Coord1 v + 48 * a2Coord2 v * a2Coord2 v) ∧
    (modeEnergy shell123Modes (projField ⟨0, by decide⟩ v) = 0 ∧
     modeDiss shell123Modes (projField ⟨0, by decide⟩ v) = 0) ∧
    ((nu - mu22) * fourierEnergy shell123Modes v ≤
       nu * fourierDiss shell123Modes v - c.B_S.eval v v ∧
     trilinearAdvection shell123Modes v v v = CRat.zero ∧
     fourierDiss shell123Modes v = 0 ∧
     fourierEnergy shell123Modes v = 0) ∧
    ((0 : Rat) < rate ∧
     ∀ n : Nat, (1 + rate * dt) ^ n * fourierEnergy shell123Modes (vseq n) ≤
       fourierEnergy shell123Modes (vseq 0)) := by
  have ha1 := abc_o24_shell123_a1_real_solenoidal_completeness v hRealV hDivAll
  have hp1 := abc_o24_shell123_a1_exact_parseval v hRealV hDivAll
  have h31 := abc_o24_shell123_a2_2d_completeness_end_to_end_Re_lt_1616185
    g k w ρ σ v nu c hnu hRealV hDivAll hSteady
    vseq dt cseq hdt hRealSeq hDivSeq hbal
  have hsum_eq : ∀ q ∈ shell123Modes,
      c3Add (projField ⟨0, by decide⟩ v q) (projField ⟨1, by decide⟩ v q) =
        c3Add (c3Scale (a2Coord1 v) (a2Basis q))
              (c3Scale (a2Coord2 v) (a2BasisOdd q)) := by
    intro q hq
    rw [ha1 q hq, a1Basis, c3Add_zero_left_a1, h31.2.1 q hq]
  have hsum_p2 : ∀ q ∈ shell123Modes,
      c3Add (projField ⟨0, by decide⟩ v q) (projField ⟨1, by decide⟩ v q) =
        projField ⟨1, by decide⟩ v q := by
    intro q hq
    rw [ha1 q hq, a1Basis, c3Add_zero_left_a1]
  have hE_sum :
      modeEnergy shell123Modes
        (fun q => c3Add (projField ⟨0, by decide⟩ v q) (projField ⟨1, by decide⟩ v q)) =
      12 * a2Coord1 v * a2Coord1 v + 24 * a2Coord2 v * a2Coord2 v := by
    rw [modeEnergy_congr_a1 shell123Modes _ (projField ⟨1, by decide⟩ v) hsum_p2]
    exact h31.2.2.1.1
  have hD_sum :
      modeDiss shell123Modes
        (fun q => c3Add (projField ⟨0, by decide⟩ v q) (projField ⟨1, by decide⟩ v q)) =
      24 * a2Coord1 v * a2Coord1 v + 48 * a2Coord2 v * a2Coord2 v := by
    rw [modeDiss_congr_a1 shell123Modes _ (projField ⟨1, by decide⟩ v) hsum_p2]
    exact h31.2.2.1.2
  exact ⟨hsum_eq, ⟨hE_sum, hD_sum⟩, ⟨hp1.1, hp1.2.1⟩, h31.2.2.2.1, h31.2.2.2.2⟩

end M6Part32O24ConcreteA1BasisAndCompleteness

-- Axiom audits for all 4 public theorems in Part XXXII
#print axioms M6Part32O24ConcreteA1BasisAndCompleteness.abc_o24_a1_shell123_exact_basis_and_orthogonality
#print axioms M6Part32O24ConcreteA1BasisAndCompleteness.abc_o24_shell123_a1_real_solenoidal_completeness
#print axioms M6Part32O24ConcreteA1BasisAndCompleteness.abc_o24_shell123_a1_exact_parseval
#print axioms M6Part32O24ConcreteA1BasisAndCompleteness.abc_o24_shell123_a1_a2_combined_end_to_end_Re_lt_1616185

-- =============================================================================
-- Part XXXIII: Concrete E (ρ = 2) Isotypic Sector Completeness on Shells 1–3,
-- Exact 8D Real Solenoidal Basis, Exact Parseval & Combined A1⊕A2⊕E Bridge
-- =============================================================================

namespace M6Part33O24ConcreteEIrrepShell123

open NS.SerrinSOSCertC
open NS.SerrinSOSCertC.M6Part23FourierEnergyBridge
open M6Part25O24ParsevalProjection
open M6Part26O24ConcreteLatticeAction
open M6Part27O24ConcreteProjectorAverage
open M6Part28O24ConcreteParsevalAndA2
open M6Part29O24ConcreteShells123
open M6Part30O24ConcreteA2BasisExtraction
open M6Part31O24ConcreteA2Shell2Completeness
open M6Part32O24ConcreteA1BasisAndCompleteness

/-- Integer character value `χ_E(g) ∈ {-1, 0, 2}` for irrep `E` (`ρ = 2`). -/
def chiEInt (g : Fin 24) : Int :=
  match (classOf24 g).val with
  | 0 => 2
  | 1 => -1
  | 2 => 2
  | _ => 0

/-- Partial `E` (`ρ = 2`, `χ_E = (2, -1, 2, 0, 0)`) projector matrix
    `∑_{g ∈ O24, g⁻¹ k = k'} χ_E(g) R_g`. -/
def partialMatE (k k' : KVec) : Mat3 :=
  allFin24.foldr
    (fun g acc =>
      if actK (inv24 g) k == k' then
        matAdd (matScaleInt (chiEInt g) (o24Mat g)) acc
      else acc)
    zeroMat3

-- -----------------------------------------------------------------------------
-- Explicit integer-coordinate real solenoidal E basis fields on shells 2 & 3
-- (dim(E_sol) = 0 on shell 1, 4 on shell 2, 4 on shell 3; total = 8)
-- -----------------------------------------------------------------------------

/-- Shell-2 even `E` basis field `e2a` (`|e2a|² = 24`, `D = 48`). -/
def e2aInt (k : KVec) : KVec :=
  if k ∈ shell2Modes then
    let (x, y, z) := k
    if z == 0 then (0, 0, 2 * x * y)
    else if y == 0 then (0, -x * z, 0)
    else (-y * z, 0, 0)
  else (0, 0, 0)

/-- Shell-2 even `E` basis field `e2b` (`|e2b|² = 8`, `D = 16`). -/
def e2bInt (k : KVec) : KVec :=
  if k ∈ shell2Modes then
    let (x, y, z) := k
    if z == 0 then (0, 0, 0)
    else if y == 0 then (0, -x * z, 0)
    else (y * z, 0, 0)
  else (0, 0, 0)

/-- Shell-2 odd `E` basis field `o2a` (`|o2a|² = 48`, `D = 96`). -/
def o2aInt (k : KVec) : KVec :=
  if k ∈ shell2Modes then
    let (x, y, z) := k
    if z == 0 then (2 * x, -2 * y, 0)
    else if y == 0 then (x, 0, -z)
    else (0, -y, z)
  else (0, 0, 0)

/-- Shell-2 odd `E` basis field `o2b` (`|o2b|² = 16`, `D = 32`). -/
def o2bInt (k : KVec) : KVec :=
  if k ∈ shell2Modes then
    let (x, y, z) := k
    if z == 0 then (0, 0, 0)
    else if y == 0 then (x, 0, -z)
    else (0, y, -z)
  else (0, 0, 0)

/-- Shell-3 even `E` basis field `e3a` (`|e3a|² = 48`, `D = 144`). -/
def e3aInt (k : KVec) : KVec :=
  if k ∈ shell3Modes then
    let (x, y, z) := k
    (2 * y * z, -x * z, -x * y)
  else (0, 0, 0)

/-- Shell-3 even `E` basis field `e3b` (`|e3b|² = 16`, `D = 48`). -/
def e3bInt (k : KVec) : KVec :=
  if k ∈ shell3Modes then
    let (x, y, z) := k
    (0, -x * z, x * y)
  else (0, 0, 0)

/-- Shell-3 odd `E` basis field `o3a` (`|o3a|² = 48`, `D = 144`). -/
def o3aInt (k : KVec) : KVec :=
  if k ∈ shell3Modes then
    let (x, y, z) := k
    (2 * x, -y, -z)
  else (0, 0, 0)

/-- Shell-3 odd `E` basis field `o3b` (`|o3b|² = 16`, `D = 48`). -/
def o3bInt (k : KVec) : KVec :=
  if k ∈ shell3Modes then
    let (_, y, z) := k
    (0, -y, z)
  else (0, 0, 0)

def eBasisE2a (k : KVec) : C3 := kVecToC3 (e2aInt k)
def eBasisE2b (k : KVec) : C3 := kVecToC3 (e2bInt k)
def eBasisO2a (k : KVec) : C3 := kVecToImagC3 (o2aInt k)
def eBasisO2b (k : KVec) : C3 := kVecToImagC3 (o2bInt k)
def eBasisE3a (k : KVec) : C3 := kVecToC3 (e3aInt k)
def eBasisE3b (k : KVec) : C3 := kVecToC3 (e3bInt k)
def eBasisO3a (k : KVec) : C3 := kVecToImagC3 (o3aInt k)
def eBasisO3b (k : KVec) : C3 := kVecToImagC3 (o3bInt k)

/-- Exact scalar coefficient for the `shell1Modes` longitudinal factorization of `partialMatE`. -/
def shell1LongCoeffE (k k' : KVec) : Int :=
  if k.1 * k'.1 + k.2.1 * k'.2.1 + k.2.2 * k'.2.2 == 0 then -2 else 4

/-- Exact scalar coefficient for the `shell2Modes` longitudinal residual of `4 · partialMatE`. -/
def shell2LongCoeffE (k k' : KVec) : Int :=
  if (k.1 == 0 && k'.1 == 0) || (k.2.1 == 0 && k'.2.1 == 0) || (k.2.2 == 0 && k'.2.2 == 0)
  then 4 else -2

/-- Exact `E`-basis coordinates of `u` on `shell123Modes`: `⟨u, b_i⟩ / E_i`. -/
def eCoordE2a (u : KVec → C3) : Rat := modeInner shell123Modes u eBasisE2a / 24
def eCoordE2b (u : KVec → C3) : Rat := modeInner shell123Modes u eBasisE2b / 8
def eCoordO2a (u : KVec → C3) : Rat := modeInner shell123Modes u eBasisO2a / 48
def eCoordO2b (u : KVec → C3) : Rat := modeInner shell123Modes u eBasisO2b / 16
def eCoordE3a (u : KVec → C3) : Rat := modeInner shell123Modes u eBasisE3a / 48
def eCoordE3b (u : KVec → C3) : Rat := modeInner shell123Modes u eBasisE3b / 16
def eCoordO3a (u : KVec → C3) : Rat := modeInner shell123Modes u eBasisO3a / 48
def eCoordO3b (u : KVec → C3) : Rat := modeInner shell123Modes u eBasisO3b / 16

/-- Explicit 8-term linear combination of the concrete `E` basis fields. -/
def eLinComb (u : KVec → C3) (k : KVec) : C3 :=
  c3Add
    (c3Add
      (c3Add (c3Scale (eCoordE2a u) (eBasisE2a k)) (c3Scale (eCoordE2b u) (eBasisE2b k)))
      (c3Add (c3Scale (eCoordO2a u) (eBasisO2a k)) (c3Scale (eCoordO2b u) (eBasisO2b k))))
    (c3Add
      (c3Add (c3Scale (eCoordE3a u) (eBasisE3a k)) (c3Scale (eCoordE3b u) (eBasisE3b k)))
      (c3Add (c3Scale (eCoordO3a u) (eBasisO3a k)) (c3Scale (eCoordO3b u) (eBasisO3b k))))

-- -----------------------------------------------------------------------------
-- Internal algebraic helpers
-- -----------------------------------------------------------------------------

private theorem o24Char_e_eq_chiEInt (g : Fin 24) :
    o24Char ⟨2, by decide⟩ (classOf24 g) = (chiEInt g : Rat) := by
  revert g; decide

private theorem c3Add_zero_left_e (a : C3) : c3Add c3Zero a = a := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Add, c3Zero, CRat.add, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem c3Add_zero_right_e (a : C3) : c3Add a c3Zero = a := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Add, c3Zero, CRat.add, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem c3Add_comm_e (a b : C3) : c3Add a b = c3Add b a := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases ax; cases ay; cases az; cases bx; cases by_; cases bz
      simp only [c3Add, CRat.add]
      congr 1 <;> congr 1 <;> grind

private theorem c3Add_assoc_e (a b c : C3) :
    c3Add (c3Add a b) c = c3Add a (c3Add b c) := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases c with | mk cx cy cz =>
        cases ax; cases ay; cases az; cases bx; cases by_; cases bz; cases cx; cases cy; cases cz
        simp only [c3Add, CRat.add]
        congr 1 <;> congr 1 <;> grind

private theorem c3Scale_zero_left_e (a : C3) : c3Scale 0 a = c3Zero := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Scale, c3Zero, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem c3Scale_zero_vec_e (r : Rat) : c3Scale r c3Zero = c3Zero := by
  simp [c3Scale, c3Zero, CRat.zero]

private theorem c3Scale_add_left_e (r s : Rat) (a : C3) :
    c3Scale (r + s) a = c3Add (c3Scale r a) (c3Scale s a) := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Scale, c3Add, CRat.add]
    congr 1 <;> congr 1 <;> grind

private theorem c3Scale_add_right_e (r : Rat) (a b : C3) :
    c3Scale r (c3Add a b) = c3Add (c3Scale r a) (c3Scale r b) := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases ax; cases ay; cases az; cases bx; cases by_; cases bz
      simp only [c3Scale, c3Add, CRat.add]
      congr 1 <;> congr 1 <;> grind

private theorem c3Scale_mul_e (r s : Rat) (a : C3) :
    c3Scale r (c3Scale s a) = c3Scale (r * s) a := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Scale]
    congr 1 <;> congr 1 <;> grind

private theorem matMulC3_add_e (A B : Mat3) (w : C3) :
    matMulC3 (matAdd A B) w = c3Add (matMulC3 A w) (matMulC3 B w) := by
  cases A with | mk ar1 rest1 =>
    cases rest1 with | mk ar2 ar3 =>
      cases B with | mk br1 rest2 =>
        cases rest2 with | mk br2 br3 =>
          cases w with | mk x y z =>
            cases x; cases y; cases z
            simp only [matMulC3, matAdd, c3Add, CRat.add]
            congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem matMulC3_scaleInt_e (c : Int) (A : Mat3) (w : C3) :
    matMulC3 (matScaleInt c A) w = c3Scale (c : Rat) (matMulC3 A w) := by
  cases A with | mk r1 rest =>
    cases rest with | mk r2 r3 =>
      cases w with | mk x y z =>
        cases x; cases y; cases z
        simp only [matMulC3, matScaleInt, c3Scale]
        congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem matMulC3_zero_e (w : C3) : matMulC3 zeroMat3 w = c3Zero := by
  cases w with | mk x y z =>
    cases x; cases y; cases z
    simp only [matMulC3, zeroMat3, c3Zero, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem matMulC3_outerK_zero_e (k k' : KVec) (w : C3)
    (hdiv : kDotC3 k' w = CRat.zero) :
    matMulC3 (outerK k k') w = c3Zero := by
  cases k with | mk k1 kr =>
    cases kr with | mk k2 k3 =>
      cases k' with | mk p1 pr =>
        cases pr with | mk p2 p3 =>
          cases w with | mk x y z =>
            cases x with | mk xr xi =>
              cases y with | mk yr yi =>
                cases z with | mk zr zi =>
                  have hre : (kDotC3 (p1, p2, p3) ⟨⟨xr, xi⟩, ⟨yr, yi⟩, ⟨zr, zi⟩⟩).re = 0 := by
                    rw [hdiv]; rfl
                  have him : (kDotC3 (p1, p2, p3) ⟨⟨xr, xi⟩, ⟨yr, yi⟩, ⟨zr, zi⟩⟩).im = 0 := by
                    rw [hdiv]; rfl
                  simp only [kDotC3, CRat.add, CRat.mul] at hre him
                  simp only [matMulC3, outerK, c3Zero, CRat.zero]
                  congr 1 <;> congr 1 <;> push_cast <;> grind

private def kDotReE (v : KVec) (w : C3) : Rat :=
  (v.1 : Rat) * w.x.re + (v.2.1 : Rat) * w.y.re + (v.2.2 : Rat) * w.z.re

private def kDotImE (v : KVec) (w : C3) : Rat :=
  (v.1 : Rat) * w.x.im + (v.2.1 : Rat) * w.y.im + (v.2.2 : Rat) * w.z.im

private theorem matMulC3_outerK_eq_dot_e (a b : KVec) (w : C3) :
    matMulC3 (outerK a b) w =
      c3Add (c3Scale (kDotReE b w) (kVecToC3 a))
            (c3Scale (kDotImE b w) (kVecToImagC3 a)) := by
  simp only [matMulC3, outerK, c3Add, c3Scale, kDotReE, kDotImE, kVecToC3, kVecToImagC3,
             CRat.add]
  congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem c3RealInner_kVecToC3_eq (w : C3) (v : KVec) :
    c3RealInner w (kVecToC3 v) = kDotReE v w := by
  simp only [c3RealInner, kVecToC3, kDotReE]
  grind

private theorem c3RealInner_kVecToImagC3_eq (w : C3) (v : KVec) :
    c3RealInner w (kVecToImagC3 v) = kDotImE v w := by
  simp only [c3RealInner, kVecToImagC3, kDotImE]
  grind

private theorem c3RealInner_kVecToC3_imag_e (a b : KVec) :
    c3RealInner (kVecToC3 a) (kVecToImagC3 b) = 0 := by
  simp only [c3RealInner, kVecToC3, kVecToImagC3]
  grind

private theorem c3RealInner_kVecToImagC3_real_e (a b : KVec) :
    c3RealInner (kVecToImagC3 a) (kVecToC3 b) = 0 := by
  simp only [c3RealInner, kVecToC3, kVecToImagC3]
  grind

private theorem c3RealInner_kVecToC3_kVecToC3 (a b : KVec) :
    c3RealInner (kVecToC3 a) (kVecToC3 b) =
      ((a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2 : Int) : Rat) := by
  simp only [c3RealInner, kVecToC3]
  push_cast
  grind

private theorem c3RealInner_kVecToImagC3_kVecToImagC3 (a b : KVec) :
    c3RealInner (kVecToImagC3 a) (kVecToImagC3 b) =
      ((a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2 : Int) : Rat) := by
  simp only [c3RealInner, kVecToImagC3]
  push_cast
  grind

private theorem kDotC3_kVecToC3_zero (k v : KVec)
    (h : k.1 * v.1 + k.2.1 * v.2.1 + k.2.2 * v.2.2 = 0) :
    kDotC3 k (kVecToC3 v) = CRat.zero := by
  have hr : ((k.1 : Rat) * v.1 + (k.2.1 : Rat) * v.2.1 + (k.2.2 : Rat) * v.2.2) = 0 := by
    exact_mod_cast h
  simp only [kDotC3, kVecToC3, CRat.add, CRat.mul, CRat.zero]
  congr 1 <;> grind

private theorem kDotC3_kVecToImagC3_zero (k v : KVec)
    (h : k.1 * v.1 + k.2.1 * v.2.1 + k.2.2 * v.2.2 = 0) :
    kDotC3 k (kVecToImagC3 v) = CRat.zero := by
  have hr : ((k.1 : Rat) * v.1 + (k.2.1 : Rat) * v.2.1 + (k.2.2 : Rat) * v.2.2) = 0 := by
    exact_mod_cast h
  simp only [kDotC3, kVecToImagC3, CRat.add, CRat.mul, CRat.zero]
  congr 1 <;> grind

private theorem kVecToC3_neg (v : KVec) :
    (kVecToC3 v).conj = kVecToC3 v := by
  simp only [kVecToC3, C3.conj, CRat.conj]
  congr 1 <;> congr 1 <;> grind

private theorem kVecToC3_sign (v : KVec) :
    kVecToC3 (v.1, v.2.1, v.2.2) = kVecToC3 v := rfl

private theorem kVecToImagC3_neg (v : KVec) :
    kVecToImagC3 (-v.1, -v.2.1, -v.2.2) = (kVecToImagC3 v).conj := by
  simp only [kVecToImagC3, C3.conj, CRat.conj]
  congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem kVecToC3_zero_eq : kVecToC3 (0, 0, 0) = c3Zero := by
  simp [kVecToC3, c3Zero, CRat.zero]

private theorem kVecToImagC3_zero_eq : kVecToImagC3 (0, 0, 0) = c3Zero := by
  simp [kVecToImagC3, c3Zero, CRat.zero]

private theorem c3Add_zero_mid (a b : C3) : c3Add (c3Add a c3Zero) b = c3Add a b := by
  rw [c3Add_zero_right_e]

private theorem foldr_c3Add_filter_split_e (gs : List (Fin 24)) (u : KVec → C3)
    (k k' : KVec) :
    gs.foldr (fun g acc => c3Add (c3Scale (chiEInt g : Rat) (actField g u k)) acc) c3Zero =
    c3Add
      (matMulC3
        (gs.foldr
          (fun g acc =>
            if actK (inv24 g) k == k' then
              matAdd (matScaleInt (chiEInt g) (o24Mat g)) acc
            else acc)
          zeroMat3)
        (u k'))
      (gs.foldr
        (fun g acc =>
          if actK (inv24 g) k == k' then acc
          else c3Add (c3Scale (chiEInt g : Rat) (actField g u k)) acc)
        c3Zero) := by
  induction gs with
  | nil =>
    simp [matMulC3_zero_e, c3Add_zero_left_e]
  | cons g rest ih =>
    simp only [List.foldr_cons]
    by_cases h : (actK (inv24 g) k == k') = true
    · have hk : actK (inv24 g) k = k' := eq_of_beq h
      simp only [h, ite_true]
      rw [ih, matMulC3_add_e, matMulC3_scaleInt_e]
      simp only [actField, actC3, hk]
      rw [c3Add_assoc_e]
    · have hf : (actK (inv24 g) k == k') = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ite_false]
      rw [ih]
      calc c3Add (c3Scale (chiEInt g : Rat) (actField g u k)) (c3Add _ _)
        = c3Add _ (c3Add (c3Scale (chiEInt g : Rat) (actField g u k)) _) := by
            rw [← c3Add_assoc_e, c3Add_comm_e (c3Scale _ _), c3Add_assoc_e]

private theorem foldr_partialMatE_filter_ne (gs : List (Fin 24)) (k k' q : KVec)
    (hne : q ≠ k') :
    (gs.filter (fun g => !(actK (inv24 g) k == k'))).foldr
      (fun g macc =>
        if actK (inv24 g) k == q then
          matAdd (matScaleInt (chiEInt g) (o24Mat g)) macc
        else macc)
      zeroMat3 =
    gs.foldr
      (fun g macc =>
        if actK (inv24 g) k == q then
          matAdd (matScaleInt (chiEInt g) (o24Mat g)) macc
        else macc)
      zeroMat3 := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.filter_cons, List.foldr_cons]
    by_cases h1 : (actK (inv24 g) k == k') = true
    · have h2 : (actK (inv24 g) k == q) = false := by
        have hk' : actK (inv24 g) k = k' := eq_of_beq h1
        rw [hk']
        exact beq_false_of_ne (Ne.symm hne)
      rw [h1, h2]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ih]
    · have hf1 : (actK (inv24 g) k == k') = false := Bool.eq_false_iff.mpr h1
      rw [hf1]
      simp only [Bool.not_false, ite_true, List.foldr_cons, ih]

private theorem foldr_c3Add_group_by_modes_e (modes : List KVec) (hnd : modes.Nodup)
    (gs : List (Fin 24)) (u : KVec → C3) (k : KVec)
    (hmem : ∀ g ∈ gs, actK (inv24 g) k ∈ modes) :
    gs.foldr (fun g acc => c3Add (c3Scale (chiEInt g : Rat) (actField g u k)) acc) c3Zero =
    modes.foldr
      (fun k' acc =>
        c3Add
          (matMulC3
            (gs.foldr
              (fun g macc =>
                if actK (inv24 g) k == k' then
                  matAdd (matScaleInt (chiEInt g) (o24Mat g)) macc
                else macc)
              zeroMat3)
            (u k'))
          acc)
      c3Zero := by
  induction modes generalizing gs with
  | nil =>
    cases gs with
    | nil => rfl
    | cons g _ =>
      exact absurd (hmem g (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons k' ks ih =>
    have ⟨hk'_not_in, hnd_ks⟩ := List.nodup_cons.mp hnd
    simp only [List.foldr_cons]
    rw [foldr_c3Add_filter_split_e gs u k k']
    congr 1
    let gs' := gs.filter (fun g => !(actK (inv24 g) k == k'))
    have hfilt :
        gs.foldr
          (fun g acc =>
            if actK (inv24 g) k == k' then acc
            else c3Add (c3Scale (chiEInt g : Rat) (actField g u k)) acc)
          c3Zero =
        gs'.foldr
          (fun g acc => c3Add (c3Scale (chiEInt g : Rat) (actField g u k)) acc)
          c3Zero := by
      dsimp only [gs']
      clear ih hmem hk'_not_in hnd_ks
      induction gs with
      | nil => rfl
      | cons g rest ihr =>
        simp only [List.foldr_cons, List.filter_cons]
        by_cases h : (actK (inv24 g) k == k') = true
        · rw [h]; simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, ihr]
        · have hf : (actK (inv24 g) k == k') = false := Bool.eq_false_iff.mpr h
          rw [hf]; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
                              List.foldr_cons, ihr]
    rw [hfilt]
    have hmem' : ∀ g ∈ gs', actK (inv24 g) k ∈ ks := by
      intro g hg
      have ⟨hgin, hne_b⟩ := List.mem_filter.mp hg
      have hin := hmem g hgin
      rcases List.mem_cons.mp hin with heq | hks
      · simp [heq] at hne_b
      · exact hks
    rw [ih hnd_ks gs' hmem']
    have hfold_eq :
        ∀ (qs : List KVec), (∀ q ∈ qs, q ≠ k') →
        qs.foldr
          (fun q acc =>
            c3Add
              (matMulC3
                (gs'.foldr
                  (fun g macc =>
                    if actK (inv24 g) k == q then
                      matAdd (matScaleInt (chiEInt g) (o24Mat g)) macc
                    else macc)
                  zeroMat3)
                (u q))
              acc)
          c3Zero =
        qs.foldr
          (fun q acc =>
            c3Add
              (matMulC3
                (gs.foldr
                  (fun g macc =>
                    if actK (inv24 g) k == q then
                      matAdd (matScaleInt (chiEInt g) (o24Mat g)) macc
                    else macc)
                  zeroMat3)
                (u q))
              acc)
          c3Zero := by
      intro qs hqs
      induction qs with
      | nil => rfl
      | cons q rest ihr =>
        simp only [List.foldr_cons]
        have hqne : q ≠ k' := hqs q (List.mem_cons_self ..)
        rw [foldr_partialMatE_filter_ne gs k k' q hqne]
        rw [ihr (fun r hr => hqs r (List.mem_cons_of_mem q hr))]
    exact hfold_eq ks (fun q hq heq => hk'_not_in (heq ▸ hq))

private theorem projField_e_eq_grouped (modes : List KVec) (hnd : modes.Nodup)
    (u : KVec → C3) (k : KVec)
    (hmem : ∀ g : Fin 24, actK (inv24 g) k ∈ modes) :
    projField ⟨2, by decide⟩ u k =
      c3Scale ((1 : Rat) / 12)
        (modes.foldr (fun k' acc => c3Add (matMulC3 (partialMatE k k') (u k')) acc) c3Zero) := by
  simp only [projField, sumFin24]
  have hd : ((o24DimFin ⟨2, by decide⟩ : Rat) / 24) = (1 : Rat) / 12 := by
    change ((2 : Rat) / 24) = (1 : Rat) / 12
    grind
  rw [hd]
  congr 1
  have hchar :
      allFin24.foldr
        (fun g acc => c3Add (c3Scale (o24Char ⟨2, by decide⟩ (classOf24 g)) (actField g u k)) acc)
        c3Zero =
      allFin24.foldr
        (fun g acc => c3Add (c3Scale (chiEInt g : Rat) (actField g u k)) acc)
        c3Zero := by
    congr 1
    funext g acc
    rw [o24Char_e_eq_chiEInt g]
  rw [hchar]
  exact foldr_c3Add_group_by_modes_e modes hnd allFin24 u k (fun g _ => hmem g)

private theorem c3Scale_foldr_c3Add (r : Rat) (modes : List KVec) (f : KVec → C3) :
    c3Scale r (modes.foldr (fun k' acc => c3Add (f k') acc) c3Zero) =
      modes.foldr (fun k' acc => c3Add (c3Scale r (f k')) acc) c3Zero := by
  induction modes with
  | nil => exact c3Scale_zero_vec_e r
  | cons k' ks ih =>
    simp only [List.foldr_cons]
    rw [c3Scale_add_right_e, ih]

private theorem projField_e_eq_grouped_4 (modes : List KVec) (hnd : modes.Nodup)
    (u : KVec → C3) (k : KVec)
    (hmem : ∀ g : Fin 24, actK (inv24 g) k ∈ modes) :
    projField ⟨2, by decide⟩ u k =
      c3Scale ((1 : Rat) / 48)
        (modes.foldr
          (fun k' acc => c3Add (matMulC3 (matScaleInt 4 (partialMatE k k')) (u k')) acc)
          c3Zero) := by
  rw [projField_e_eq_grouped modes hnd u k hmem]
  rw [c3Scale_foldr_c3Add ((1 : Rat) / 48)]
  rw [c3Scale_foldr_c3Add ((1 : Rat) / 12)]
  congr 1
  funext k' acc
  rw [matMulC3_scaleInt_e, c3Scale_mul_e]
  have hq : ((1 : Rat) / 48) * (4 : Int) = (1 : Rat) / 12 := by push_cast; grind
  rw [hq]

-- -----------------------------------------------------------------------------
-- Exact kernel-decided partialMatE decompositions on shells 1, 2, 3
-- -----------------------------------------------------------------------------

private theorem shell1_partialMatE_decomp (k k' : KVec)
    (hk : k ∈ shell1Modes) (hk' : k' ∈ shell1Modes) :
    partialMatE k k' = matScaleInt (shell1LongCoeffE k k') (outerK k k') := by
  have hall : (shell1Modes.all fun a => shell1Modes.all fun b =>
      partialMatE a b == matScaleInt (shell1LongCoeffE a b) (outerK a b)) = true := by decide
  rw [List.all_eq_true] at hall
  have h := hall k hk
  rw [List.all_eq_true] at h
  exact eq_of_beq (h k' hk')

private theorem shell2_partialMatE_decomp (k k' : KVec)
    (hk : k ∈ shell2Modes) (hk' : k' ∈ shell2Modes) :
    matScaleInt 4 (partialMatE k k') =
      matAdd
        (matAdd
          (matAdd (matScaleInt 2 (outerK (e2aInt k) (e2aInt k')))
                  (matScaleInt 6 (outerK (e2bInt k) (e2bInt k'))))
          (matAdd (outerK (o2aInt k) (o2aInt k'))
                  (matScaleInt 3 (outerK (o2bInt k) (o2bInt k')))))
        (matScaleInt (shell2LongCoeffE k k') (outerK k k')) := by
  have hall : (shell2Modes.all fun a => shell2Modes.all fun b =>
      matScaleInt 4 (partialMatE a b) ==
        matAdd
          (matAdd
            (matAdd (matScaleInt 2 (outerK (e2aInt a) (e2aInt b)))
                    (matScaleInt 6 (outerK (e2bInt a) (e2bInt b))))
            (matAdd (outerK (o2aInt a) (o2aInt b))
                    (matScaleInt 3 (outerK (o2bInt a) (o2bInt b)))))
          (matScaleInt (shell2LongCoeffE a b) (outerK a b))) = true := by decide
  rw [List.all_eq_true] at hall
  have h := hall k hk
  rw [List.all_eq_true] at h
  exact eq_of_beq (h k' hk')

private theorem shell3_partialMatE_decomp (k k' : KVec)
    (hk : k ∈ shell3Modes) (hk' : k' ∈ shell3Modes) :
    matScaleInt 4 (partialMatE k k') =
      matAdd
        (matAdd (outerK (e3aInt k) (e3aInt k'))
                (matScaleInt 3 (outerK (e3bInt k) (e3bInt k'))))
        (matAdd (outerK (o3aInt k) (o3aInt k'))
                (matScaleInt 3 (outerK (o3bInt k) (o3bInt k')))) := by
  have hall : (shell3Modes.all fun a => shell3Modes.all fun b =>
      matScaleInt 4 (partialMatE a b) ==
        matAdd
          (matAdd (outerK (e3aInt a) (e3aInt b))
                  (matScaleInt 3 (outerK (e3bInt a) (e3bInt b))))
          (matAdd (outerK (o3aInt a) (o3aInt b))
                  (matScaleInt 3 (outerK (o3bInt a) (o3bInt b))))) = true := by decide
  rw [List.all_eq_true] at hall
  have h := hall k hk
  rw [List.all_eq_true] at h
  exact eq_of_beq (h k' hk')

-- -----------------------------------------------------------------------------
-- Parity, solenoidality, closure, and orthogonality helpers
-- -----------------------------------------------------------------------------

private theorem kDot_int_zero_of_all (modes : List KVec) (f : KVec → KVec)
    (h : (modes.all fun k =>
      k.1 * (f k).1 + k.2.1 * (f k).2.1 + k.2.2 * (f k).2.2 == 0) = true) :
    ∀ k ∈ modes, k.1 * (f k).1 + k.2.1 * (f k).2.1 + k.2.2 * (f k).2.2 = 0 := by
  intro k hk
  rw [List.all_eq_true] at h
  exact eq_of_beq (h k hk)

private theorem e2a_div_s2 : ∀ k ∈ shell2Modes,
    k.1 * (e2aInt k).1 + k.2.1 * (e2aInt k).2.1 + k.2.2 * (e2aInt k).2.2 = 0 :=
  kDot_int_zero_of_all shell2Modes e2aInt (by decide)
private theorem e2b_div_s2 : ∀ k ∈ shell2Modes,
    k.1 * (e2bInt k).1 + k.2.1 * (e2bInt k).2.1 + k.2.2 * (e2bInt k).2.2 = 0 :=
  kDot_int_zero_of_all shell2Modes e2bInt (by decide)
private theorem o2a_div_s2 : ∀ k ∈ shell2Modes,
    k.1 * (o2aInt k).1 + k.2.1 * (o2aInt k).2.1 + k.2.2 * (o2aInt k).2.2 = 0 :=
  kDot_int_zero_of_all shell2Modes o2aInt (by decide)
private theorem o2b_div_s2 : ∀ k ∈ shell2Modes,
    k.1 * (o2bInt k).1 + k.2.1 * (o2bInt k).2.1 + k.2.2 * (o2bInt k).2.2 = 0 :=
  kDot_int_zero_of_all shell2Modes o2bInt (by decide)
private theorem e3a_div_s3 : ∀ k ∈ shell3Modes,
    k.1 * (e3aInt k).1 + k.2.1 * (e3aInt k).2.1 + k.2.2 * (e3aInt k).2.2 = 0 :=
  kDot_int_zero_of_all shell3Modes e3aInt (by decide)
private theorem e3b_div_s3 : ∀ k ∈ shell3Modes,
    k.1 * (e3bInt k).1 + k.2.1 * (e3bInt k).2.1 + k.2.2 * (e3bInt k).2.2 = 0 :=
  kDot_int_zero_of_all shell3Modes e3bInt (by decide)
private theorem o3a_div_s3 : ∀ k ∈ shell3Modes,
    k.1 * (o3aInt k).1 + k.2.1 * (o3aInt k).2.1 + k.2.2 * (o3aInt k).2.2 = 0 :=
  kDot_int_zero_of_all shell3Modes o3aInt (by decide)
private theorem o3b_div_s3 : ∀ k ∈ shell3Modes,
    k.1 * (o3bInt k).1 + k.2.1 * (o3bInt k).2.1 + k.2.2 * (o3bInt k).2.2 = 0 :=
  kDot_int_zero_of_all shell3Modes o3bInt (by decide)

private theorem e2a_even : ∀ k, e2aInt (kNeg k) = e2aInt k := by
  intro k
  by_cases h : k ∈ shell2Modes
  · revert k h; decide
  · have hneg : kNeg k ∉ shell2Modes := by
      intro hn; apply h
      have hcl : ∀ q ∈ shell2Modes, kNeg q ∈ shell2Modes := by decide
      have heq : kNeg (kNeg k) = k := by
        cases k with | mk x r => cases r with | mk y z => simp [kNeg]
      rw [← heq]; exact hcl _ hn
    simp [e2aInt, h, hneg]

private theorem e2b_even : ∀ k, e2bInt (kNeg k) = e2bInt k := by
  intro k
  by_cases h : k ∈ shell2Modes
  · revert k h; decide
  · have hneg : kNeg k ∉ shell2Modes := by
      intro hn; apply h
      have hcl : ∀ q ∈ shell2Modes, kNeg q ∈ shell2Modes := by decide
      have heq : kNeg (kNeg k) = k := by
        cases k with | mk x r => cases r with | mk y z => simp [kNeg]
      rw [← heq]; exact hcl _ hn
    simp [e2bInt, h, hneg]

private theorem o2a_odd : ∀ k, o2aInt (kNeg k) = (-(o2aInt k).1, -(o2aInt k).2.1, -(o2aInt k).2.2) := by
  intro k
  by_cases h : k ∈ shell2Modes
  · revert k h; decide
  · have hneg : kNeg k ∉ shell2Modes := by
      intro hn; apply h
      have hcl : ∀ q ∈ shell2Modes, kNeg q ∈ shell2Modes := by decide
      have heq : kNeg (kNeg k) = k := by
        cases k with | mk x r => cases r with | mk y z => simp [kNeg]
      rw [← heq]; exact hcl _ hn
    simp [o2aInt, h, hneg]

private theorem o2b_odd : ∀ k, o2bInt (kNeg k) = (-(o2bInt k).1, -(o2bInt k).2.1, -(o2bInt k).2.2) := by
  intro k
  by_cases h : k ∈ shell2Modes
  · revert k h; decide
  · have hneg : kNeg k ∉ shell2Modes := by
      intro hn; apply h
      have hcl : ∀ q ∈ shell2Modes, kNeg q ∈ shell2Modes := by decide
      have heq : kNeg (kNeg k) = k := by
        cases k with | mk x r => cases r with | mk y z => simp [kNeg]
      rw [← heq]; exact hcl _ hn
    simp [o2bInt, h, hneg]

private theorem e3a_even : ∀ k, e3aInt (kNeg k) = e3aInt k := by
  intro k
  by_cases h : k ∈ shell3Modes
  · revert k h; decide
  · have hneg : kNeg k ∉ shell3Modes := by
      intro hn; apply h
      have hcl : ∀ q ∈ shell3Modes, kNeg q ∈ shell3Modes := by decide
      have heq : kNeg (kNeg k) = k := by
        cases k with | mk x r => cases r with | mk y z => simp [kNeg]
      rw [← heq]; exact hcl _ hn
    simp [e3aInt, h, hneg]

private theorem e3b_even : ∀ k, e3bInt (kNeg k) = e3bInt k := by
  intro k
  by_cases h : k ∈ shell3Modes
  · revert k h; decide
  · have hneg : kNeg k ∉ shell3Modes := by
      intro hn; apply h
      have hcl : ∀ q ∈ shell3Modes, kNeg q ∈ shell3Modes := by decide
      have heq : kNeg (kNeg k) = k := by
        cases k with | mk x r => cases r with | mk y z => simp [kNeg]
      rw [← heq]; exact hcl _ hn
    simp [e3bInt, h, hneg]

private theorem o3a_odd : ∀ k, o3aInt (kNeg k) = (-(o3aInt k).1, -(o3aInt k).2.1, -(o3aInt k).2.2) := by
  intro k
  by_cases h : k ∈ shell3Modes
  · revert k h; decide
  · have hneg : kNeg k ∉ shell3Modes := by
      intro hn; apply h
      have hcl : ∀ q ∈ shell3Modes, kNeg q ∈ shell3Modes := by decide
      have heq : kNeg (kNeg k) = k := by
        cases k with | mk x r => cases r with | mk y z => simp [kNeg]
      rw [← heq]; exact hcl _ hn
    simp [o3aInt, h, hneg]

private theorem o3b_odd : ∀ k, o3bInt (kNeg k) = (-(o3bInt k).1, -(o3bInt k).2.1, -(o3bInt k).2.2) := by
  intro k
  by_cases h : k ∈ shell3Modes
  · revert k h; decide
  · have hneg : kNeg k ∉ shell3Modes := by
      intro hn; apply h
      have hcl : ∀ q ∈ shell3Modes, kNeg q ∈ shell3Modes := by decide
      have heq : kNeg (kNeg k) = k := by
        cases k with | mk x r => cases r with | mk y z => simp [kNeg]
      rw [← heq]; exact hcl _ hn
    simp [o3bInt, h, hneg]

private theorem modeInner_append_e (l₁ l₂ : List KVec) (u v : KVec → C3) :
    modeInner (l₁ ++ l₂) u v = modeInner l₁ u v + modeInner l₂ u v := by
  induction l₁ with
  | nil => simp [modeInner]; grind
  | cons k ks ih =>
    simp only [modeInner, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih]; grind

private theorem modeDissInner_append_e (l₁ l₂ : List KVec) (u v : KVec → C3) :
    modeDissInner (l₁ ++ l₂) u v = modeDissInner l₁ u v + modeDissInner l₂ u v := by
  induction l₁ with
  | nil => simp [modeDissInner]; grind
  | cons k ks ih =>
    simp only [modeDissInner, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih]; grind

private theorem modeInner_eq_zero_left_e (modes : List KVec) (u v : KVec → C3)
    (h : ∀ k ∈ modes, u k = c3Zero) : modeInner modes u v = 0 := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeInner, List.foldr_cons] at ih ⊢
    rw [h k (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem k hq))]
    simp [c3RealInner, c3Zero, CRat.zero]; grind

private theorem modeInner_eq_zero_right_e (modes : List KVec) (u v : KVec → C3)
    (h : ∀ k ∈ modes, v k = c3Zero) : modeInner modes u v = 0 := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeInner, List.foldr_cons] at ih ⊢
    rw [h k (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem k hq))]
    simp [c3RealInner, c3Zero, CRat.zero]; grind

private theorem modeDissInner_eq_zero_left_e (modes : List KVec) (u v : KVec → C3)
    (h : ∀ k ∈ modes, u k = c3Zero) : modeDissInner modes u v = 0 := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeDissInner, List.foldr_cons] at ih ⊢
    rw [h k (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem k hq))]
    simp [c3RealInner, c3Zero, CRat.zero]; grind

private theorem modeDissInner_eq_zero_right_e (modes : List KVec) (u v : KVec → C3)
    (h : ∀ k ∈ modes, v k = c3Zero) : modeDissInner modes u v = 0 := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeDissInner, List.foldr_cons] at ih ⊢
    rw [h k (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem k hq))]
    simp [c3RealInner, c3Zero, CRat.zero]; grind

private theorem shell2_disj_s1 : ∀ k ∈ shell1Modes, k ∉ shell2Modes := by decide
private theorem shell3_disj_s1 : ∀ k ∈ shell1Modes, k ∉ shell3Modes := by decide
private theorem shell3_disj_s2 : ∀ k ∈ shell2Modes, k ∉ shell3Modes := by decide
private theorem shell2_disj_s3 : ∀ k ∈ shell3Modes, k ∉ shell2Modes := by decide

private theorem modeInner_int_even_even (modes : List KVec) (f g : KVec → KVec) :
    modeInner modes (fun k => kVecToC3 (f k)) (fun k => kVecToC3 (g k)) =
      ((modes.foldr (fun k acc =>
        (f k).1 * (g k).1 + (f k).2.1 * (g k).2.1 + (f k).2.2 * (g k).2.2 + acc) 0 : Int) : Rat) := by
  induction modes with
  | nil => simp [modeInner]
  | cons k ks ih =>
    simp only [modeInner, List.foldr_cons] at ih ⊢
    rw [ih, c3RealInner_kVecToC3_kVecToC3]
    push_cast; rfl

private theorem modeInner_int_odd_odd (modes : List KVec) (f g : KVec → KVec) :
    modeInner modes (fun k => kVecToImagC3 (f k)) (fun k => kVecToImagC3 (g k)) =
      ((modes.foldr (fun k acc =>
        (f k).1 * (g k).1 + (f k).2.1 * (g k).2.1 + (f k).2.2 * (g k).2.2 + acc) 0 : Int) : Rat) := by
  induction modes with
  | nil => simp [modeInner]
  | cons k ks ih =>
    simp only [modeInner, List.foldr_cons] at ih ⊢
    rw [ih, c3RealInner_kVecToImagC3_kVecToImagC3]
    push_cast; rfl

private theorem modeDissInner_int_even_even (modes : List KVec) (f g : KVec → KVec) :
    modeDissInner modes (fun k => kVecToC3 (f k)) (fun k => kVecToC3 (g k)) =
      ((modes.foldr (fun k acc =>
        kNormSq k * ((f k).1 * (g k).1 + (f k).2.1 * (g k).2.1 + (f k).2.2 * (g k).2.2) + acc) 0 : Int) : Rat) := by
  induction modes with
  | nil => simp [modeDissInner]
  | cons k ks ih =>
    simp only [modeDissInner, List.foldr_cons] at ih ⊢
    rw [ih, c3RealInner_kVecToC3_kVecToC3]
    push_cast; rfl

private theorem modeDissInner_int_odd_odd (modes : List KVec) (f g : KVec → KVec) :
    modeDissInner modes (fun k => kVecToImagC3 (f k)) (fun k => kVecToImagC3 (g k)) =
      ((modes.foldr (fun k acc =>
        kNormSq k * ((f k).1 * (g k).1 + (f k).2.1 * (g k).2.1 + (f k).2.2 * (g k).2.2) + acc) 0 : Int) : Rat) := by
  induction modes with
  | nil => simp [modeDissInner]
  | cons k ks ih =>
    simp only [modeDissInner, List.foldr_cons] at ih ⊢
    rw [ih, c3RealInner_kVecToImagC3_kVecToImagC3]
    push_cast; rfl

private theorem modeInner_even_odd_zero (modes : List KVec) (f g : KVec → KVec) :
    modeInner modes (fun k => kVecToC3 (f k)) (fun k => kVecToImagC3 (g k)) = 0 := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeInner, List.foldr_cons] at ih ⊢
    rw [ih, c3RealInner_kVecToC3_imag_e]; grind

private theorem modeDissInner_even_odd_zero (modes : List KVec) (f g : KVec → KVec) :
    modeDissInner modes (fun k => kVecToC3 (f k)) (fun k => kVecToImagC3 (g k)) = 0 := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeDissInner, List.foldr_cons] at ih ⊢
    rw [ih, c3RealInner_kVecToC3_imag_e]; grind

private theorem modeInner_odd_even_zero (modes : List KVec) (f g : KVec → KVec) :
    modeInner modes (fun k => kVecToImagC3 (f k)) (fun k => kVecToC3 (g k)) = 0 := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeInner, List.foldr_cons] at ih ⊢
    rw [ih, c3RealInner_kVecToImagC3_real_e]; grind

private theorem modeDissInner_odd_even_zero (modes : List KVec) (f g : KVec → KVec) :
    modeDissInner modes (fun k => kVecToImagC3 (f k)) (fun k => kVecToC3 (g k)) = 0 := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeDissInner, List.foldr_cons] at ih ⊢
    rw [ih, c3RealInner_kVecToImagC3_real_e]; grind

private theorem modeDissInner_const_kNormSq (modes : List KVec) (c : Int)
    (h : ∀ k ∈ modes, kNormSq k = c) (u v : KVec → C3) :
    modeDissInner modes u v = (c : Rat) * modeInner modes u v := by
  induction modes with
  | nil => simp [modeDissInner, modeInner]
  | cons k ks ih =>
    simp only [modeDissInner, modeInner, List.foldr_cons] at ih ⊢
    rw [h k (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem k hq))]
    grind

private theorem shell2_kNormSq_eq : ∀ k ∈ shell2Modes, kNormSq k = 2 := by decide
private theorem shell3_kNormSq_eq : ∀ k ∈ shell3Modes, kNormSq k = 3 := by decide

-- Exact sums of kDotReE / kDotImE
private theorem foldr_kDotReE_eq_modeInner (modes : List KVec) (u : KVec → C3) (f : KVec → KVec) :
    modes.foldr (fun k' acc => kDotReE (f k') (u k') + acc) 0 =
      modeInner modes u (fun k' => kVecToC3 (f k')) := by
  induction modes with
  | nil => rfl
  | cons k' ks ih =>
    simp only [modeInner, List.foldr_cons] at ih ⊢
    rw [ih, c3RealInner_kVecToC3_eq]

private theorem foldr_kDotImE_eq_modeInner (modes : List KVec) (u : KVec → C3) (f : KVec → KVec) :
    modes.foldr (fun k' acc => kDotImE (f k') (u k') + acc) 0 =
      modeInner modes u (fun k' => kVecToImagC3 (f k')) := by
  induction modes with
  | nil => rfl
  | cons k' ks ih =>
    simp only [modeInner, List.foldr_cons] at ih ⊢
    rw [ih, c3RealInner_kVecToImagC3_eq]

private theorem foldr_sum_real_odd_vanishes_e (modes : List KVec) (hnd : modes.Nodup)
    (hneg : ∀ k ∈ modes, kNeg k ∈ modes)
    (f : KVec → Rat) (hodd : ∀ k ∈ modes, f (kNeg k) = -f k) :
    modes.foldr (fun k acc => f k + acc) 0 = 0 := by
  have hperm : List.Perm (modes.map kNeg) modes := by
    have hinj : Function.Injective kNeg := by
      intro a b h
      cases a with | mk a1 ar =>
        cases ar with | mk a2 a3 =>
          cases b with | mk b1 br =>
            cases br with | mk b2 b3 =>
              simp only [kNeg, Prod.mk.injEq] at h
              simp only [Prod.mk.injEq]
              exact ⟨by grind, by grind, by grind⟩
    have hnd_map : (modes.map kNeg).Nodup :=
      List.Pairwise.map kNeg (fun _ _ hne heq => hne (hinj heq)) hnd
    have hlen : (modes.map kNeg).length = modes.length := List.length_map kNeg
    have hsub : ∀ x ∈ modes.map kNeg, x ∈ modes := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
      exact hneg k hk
    have hperm_aux : ∀ (l₁ l₂ : List KVec), l₁.Nodup → l₂.Nodup →
        l₁.length = l₂.length → (∀ x ∈ l₁, x ∈ l₂) → List.Perm l₁ l₂ := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ _ _ hl _
        cases l₂ with
        | nil => exact List.Perm.nil
        | cons _ _ => cases hl
      | cons a as ih =>
        intro l₂ hnd₁ hnd₂ hl hsub'
        have ha : a ∈ l₂ := hsub' a (List.mem_cons_self ..)
        have hp : l₂.Perm (a :: l₂.erase a) := List.perm_cons_erase ha
        have ⟨ha_not, hnd_as⟩ := List.nodup_cons.mp hnd₁
        have hnd_er : (l₂.erase a).Nodup := (List.nodup_cons.mp (hp.nodup_iff.mp hnd₂)).2
        have hl_er : as.length = (l₂.erase a).length := by
          have h1 := hp.length_eq
          simp only [List.length_cons] at hl h1
          exact Nat.succ.inj (hl.trans h1)
        have hsub_er : ∀ x ∈ as, x ∈ l₂.erase a := by
          intro x hx
          exact (List.mem_erase_of_ne (fun heq => ha_not (by rwa [← heq]))).mpr
            (hsub' x (List.mem_cons_of_mem a hx))
        exact (List.Perm.cons a (ih (l₂.erase a) hnd_as hnd_er hl_er hsub_er)).trans hp.symm
    exact hperm_aux (modes.map kNeg) modes hnd_map hnd hlen hsub
  have hsum_perm :
      ∀ (l₁ l₂ : List KVec), List.Perm l₁ l₂ →
      l₁.foldr (fun k acc => f k + acc) 0 = l₂.foldr (fun k acc => f k + acc) 0 := by
    intro l₁ l₂ hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp only [List.foldr_cons, ih]
    | swap x y _ => simp only [List.foldr_cons]; grind
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hmap_sum :
      (modes.map kNeg).foldr (fun k acc => f k + acc) 0 =
      modes.foldr (fun k acc => -f k + acc) 0 := by
    have haux : ∀ (qs : List KVec), (∀ q ∈ qs, q ∈ modes) →
        (qs.map kNeg).foldr (fun k acc => f k + acc) 0 =
        qs.foldr (fun k acc => -f k + acc) 0 := by
      intro qs hqs
      induction qs with
      | nil => rfl
      | cons q rest ih =>
        simp only [List.map_cons, List.foldr_cons]
        rw [hodd q (hqs q (List.mem_cons_self ..)),
            ih (fun r hr => hqs r (List.mem_cons_of_mem q hr))]
    exact haux modes (fun _ h => h)
  have hneg_sum :
      ∀ (qs : List KVec), qs.foldr (fun k acc => -f k + acc) 0 =
        -(qs.foldr (fun k acc => f k + acc) 0) := by
    intro qs
    induction qs with
    | nil => simp
    | cons q rest ih => simp only [List.foldr_cons, ih]; grind
  have hS : modes.foldr (fun k acc => f k + acc) 0 =
            -(modes.foldr (fun k acc => f k + acc) 0) := by
    calc modes.foldr (fun k acc => f k + acc) 0
      = (modes.map kNeg).foldr (fun k acc => f k + acc) 0 := (hsum_perm _ _ hperm).symm
      _ = modes.foldr (fun k acc => -f k + acc) 0 := hmap_sum
      _ = -(modes.foldr (fun k acc => f k + acc) 0) := hneg_sum modes
  grind

private theorem kDotImE_even_odd_sum_zero (modes : List KVec) (hnd : modes.Nodup)
    (hneg : ∀ k ∈ modes, kNeg k ∈ modes)
    (u : KVec → C3) (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (f : KVec → KVec) (heven : ∀ k, f (kNeg k) = f k) :
    modes.foldr (fun k' acc => kDotImE (f k') (u k') + acc) 0 = 0 := by
  apply foldr_sum_real_odd_vanishes_e modes hnd hneg
  intro k _
  have hu := hReal k
  have hf := heven k
  simp only [kDotImE, hf, hu, C3.conj, CRat.conj]
  grind

private theorem kDotReE_odd_odd_sum_zero (modes : List KVec) (hnd : modes.Nodup)
    (hneg : ∀ k ∈ modes, kNeg k ∈ modes)
    (u : KVec → C3) (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (f : KVec → KVec) (hodd : ∀ k, f (kNeg k) = (-(f k).1, -(f k).2.1, -(f k).2.2)) :
    modes.foldr (fun k' acc => kDotReE (f k') (u k') + acc) 0 = 0 := by
  apply foldr_sum_real_odd_vanishes_e modes hnd hneg
  intro k _
  have hu := hReal k
  have hf := hodd k
  simp only [kDotReE, hf, hu, C3.conj, CRat.conj]
  push_cast
  grind

private theorem foldr_c3Add_scale_single (modes : List KVec) (c : KVec → Rat) (e : C3) :
    modes.foldr (fun k' acc => c3Add (c3Scale (c k') e) acc) c3Zero =
      c3Scale (modes.foldr (fun k' acc => c k' + acc) 0) e := by
  induction modes with
  | nil => exact (c3Scale_zero_left_e e).symm
  | cons k' ks ih =>
    simp only [List.foldr_cons, ih]
    exact (c3Scale_add_left_e (c k') _ e).symm

private theorem foldr_c3Add_split2 (modes : List KVec) (f g : KVec → C3) :
    modes.foldr (fun k' acc => c3Add (c3Add (f k') (g k')) acc) c3Zero =
      c3Add (modes.foldr (fun k' acc => c3Add (f k') acc) c3Zero)
            (modes.foldr (fun k' acc => c3Add (g k') acc) c3Zero) := by
  induction modes with
  | nil => exact (c3Add_zero_left_e c3Zero).symm
  | cons k' ks ih =>
    simp only [List.foldr_cons, ih]
    calc c3Add (c3Add (f k') (g k')) (c3Add _ _)
      = c3Add (f k') (c3Add (g k') (c3Add _ _)) := c3Add_assoc_e _ _ _
      _ = c3Add (f k') (c3Add _ (c3Add (g k') _)) := by
            congr 1; rw [← c3Add_assoc_e, c3Add_comm_e (g k'), c3Add_assoc_e]
      _ = c3Add (c3Add (f k') _) (c3Add (g k') _) := (c3Add_assoc_e _ _ _).symm

private theorem foldr_c3Add_outerK_even_sum (modes : List KVec) (hnd : modes.Nodup)
    (hneg : ∀ k ∈ modes, kNeg k ∈ modes)
    (u : KVec → C3) (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (f : KVec → KVec) (heven : ∀ k, f (kNeg k) = f k) (a : KVec) :
    modes.foldr (fun k' acc => c3Add (matMulC3 (outerK a (f k')) (u k')) acc) c3Zero =
      c3Scale (modeInner modes u (fun k' => kVecToC3 (f k'))) (kVecToC3 a) := by
  have hterm :
      modes.foldr (fun k' acc => c3Add (matMulC3 (outerK a (f k')) (u k')) acc) c3Zero =
      modes.foldr (fun k' acc =>
        c3Add (c3Add (c3Scale (kDotReE (f k') (u k')) (kVecToC3 a))
                     (c3Scale (kDotImE (f k') (u k')) (kVecToImagC3 a))) acc) c3Zero := by
    congr 1; funext k' acc; rw [matMulC3_outerK_eq_dot_e]
  rw [hterm, foldr_c3Add_split2, foldr_c3Add_scale_single, foldr_c3Add_scale_single]
  rw [kDotImE_even_odd_sum_zero modes hnd hneg u hReal f heven, c3Scale_zero_left_e,
      c3Add_zero_right_e, foldr_kDotReE_eq_modeInner]

private theorem foldr_c3Add_outerK_odd_sum (modes : List KVec) (hnd : modes.Nodup)
    (hneg : ∀ k ∈ modes, kNeg k ∈ modes)
    (u : KVec → C3) (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (f : KVec → KVec) (hodd : ∀ k, f (kNeg k) = (-(f k).1, -(f k).2.1, -(f k).2.2)) (a : KVec) :
    modes.foldr (fun k' acc => c3Add (matMulC3 (outerK a (f k')) (u k')) acc) c3Zero =
      c3Scale (modeInner modes u (fun k' => kVecToImagC3 (f k'))) (kVecToImagC3 a) := by
  have hterm :
      modes.foldr (fun k' acc => c3Add (matMulC3 (outerK a (f k')) (u k')) acc) c3Zero =
      modes.foldr (fun k' acc =>
        c3Add (c3Add (c3Scale (kDotReE (f k') (u k')) (kVecToC3 a))
                     (c3Scale (kDotImE (f k') (u k')) (kVecToImagC3 a))) acc) c3Zero := by
    congr 1; funext k' acc; rw [matMulC3_outerK_eq_dot_e]
  rw [hterm, foldr_c3Add_split2, foldr_c3Add_scale_single, foldr_c3Add_scale_single]
  rw [kDotReE_odd_odd_sum_zero modes hnd hneg u hReal f hodd, c3Scale_zero_left_e,
      c3Add_zero_left_e, foldr_kDotImE_eq_modeInner]

private theorem foldr_c3Add_scale_mat (modes : List KVec) (c : Int) (M : KVec → Mat3) (u : KVec → C3) :
    modes.foldr (fun k' acc => c3Add (matMulC3 (matScaleInt c (M k')) (u k')) acc) c3Zero =
      c3Scale (c : Rat) (modes.foldr (fun k' acc => c3Add (matMulC3 (M k') (u k')) acc) c3Zero) := by
  rw [c3Scale_foldr_c3Add]
  congr 1; funext k' acc
  rw [matMulC3_scaleInt_e]

private theorem foldr_c3Add_zero_of_all_zero (modes : List KVec) (f : KVec → C3)
    (h : ∀ k' ∈ modes, f k' = c3Zero) :
    modes.foldr (fun k' acc => c3Add (f k') acc) c3Zero = c3Zero := by
  induction modes with
  | nil => rfl
  | cons k' ks ih =>
    simp only [List.foldr_cons]
    rw [h k' (List.mem_cons_self ..), c3Add_zero_left_e,
        ih (fun q hq => h q (List.mem_cons_of_mem k' hq))]

-- Core per-shell completeness theorems
private theorem shell1_e_solenoidal_vanishes (u : KVec → C3)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    ∀ k ∈ shell1Modes, projField ⟨2, by decide⟩ u k = c3Zero := by
  have hnd1 : shell1Modes.Nodup := by decide
  have hcl1 : ∀ k ∈ shell1Modes, ∀ g : Fin 24, actK (inv24 g) k ∈ shell1Modes := by
    intro k hk g; revert k hk g; decide
  intro k hk
  rw [projField_e_eq_grouped shell1Modes hnd1 u k (hcl1 k hk)]
  have hzero :
      shell1Modes.foldr (fun k' acc => c3Add (matMulC3 (partialMatE k k') (u k')) acc) c3Zero =
        c3Zero := by
    apply foldr_c3Add_zero_of_all_zero
    intro k' hk'
    rw [shell1_partialMatE_decomp k k' hk hk', matMulC3_scaleInt_e,
        matMulC3_outerK_zero_e k k' (u k') (hDiv k'), c3Scale_zero_vec_e]
  rw [hzero, c3Scale_zero_vec_e]

private theorem shell2_e_completeness (u : KVec → C3)
    (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    ∀ k ∈ shell2Modes,
      projField ⟨2, by decide⟩ u k =
        c3Add
          (c3Add (c3Scale (modeInner shell2Modes u eBasisE2a / 24) (eBasisE2a k))
                 (c3Scale (modeInner shell2Modes u eBasisE2b / 8) (eBasisE2b k)))
          (c3Add (c3Scale (modeInner shell2Modes u eBasisO2a / 48) (eBasisO2a k))
                 (c3Scale (modeInner shell2Modes u eBasisO2b / 16) (eBasisO2b k))) := by
  have hnd2 : shell2Modes.Nodup := by decide
  have hneg2 : ∀ k ∈ shell2Modes, kNeg k ∈ shell2Modes := by decide
  have hcl2 : ∀ k ∈ shell2Modes, ∀ g : Fin 24, actK (inv24 g) k ∈ shell2Modes := by
    intro k hk g; revert k hk g; decide
  intro k hk
  rw [projField_e_eq_grouped_4 shell2Modes hnd2 u k (hcl2 k hk)]
  have hstep :
      shell2Modes.foldr
        (fun k' acc => c3Add (matMulC3 (matScaleInt 4 (partialMatE k k')) (u k')) acc)
        c3Zero =
      shell2Modes.foldr
        (fun k' acc => c3Add
          (c3Add
            (c3Add
              (c3Add (matMulC3 (matScaleInt 2 (outerK (e2aInt k) (e2aInt k'))) (u k'))
                     (matMulC3 (matScaleInt 6 (outerK (e2bInt k) (e2bInt k'))) (u k')))
              (c3Add (matMulC3 (outerK (o2aInt k) (o2aInt k')) (u k'))
                     (matMulC3 (matScaleInt 3 (outerK (o2bInt k) (o2bInt k'))) (u k'))))
            (matMulC3 (matScaleInt (shell2LongCoeffE k k') (outerK k k')) (u k')))
          acc)
        c3Zero := by
    have haux : ∀ (qs : List KVec), (∀ q ∈ qs, q ∈ shell2Modes) →
        qs.foldr
          (fun k' acc => c3Add (matMulC3 (matScaleInt 4 (partialMatE k k')) (u k')) acc)
          c3Zero =
        qs.foldr
          (fun k' acc => c3Add
            (c3Add
              (c3Add
                (c3Add (matMulC3 (matScaleInt 2 (outerK (e2aInt k) (e2aInt k'))) (u k'))
                       (matMulC3 (matScaleInt 6 (outerK (e2bInt k) (e2bInt k'))) (u k')))
                (c3Add (matMulC3 (outerK (o2aInt k) (o2aInt k')) (u k'))
                       (matMulC3 (matScaleInt 3 (outerK (o2bInt k) (o2bInt k'))) (u k'))))
              (matMulC3 (matScaleInt (shell2LongCoeffE k k') (outerK k k')) (u k')))
            acc)
          c3Zero := by
      intro qs hqs
      induction qs with
      | nil => rfl
      | cons k' rest ih =>
        simp only [List.foldr_cons]
        rw [shell2_partialMatE_decomp k k' hk (hqs k' (List.mem_cons_self ..))]
        simp only [matMulC3_add_e]
        rw [ih (fun q hq => hqs q (List.mem_cons_of_mem k' hq))]
    exact haux shell2Modes (fun _ h => h)
  rw [hstep, foldr_c3Add_split2]
  have hlong :
      shell2Modes.foldr
        (fun k' acc => c3Add (matMulC3 (matScaleInt (shell2LongCoeffE k k') (outerK k k')) (u k')) acc)
        c3Zero = c3Zero := by
    apply foldr_c3Add_zero_of_all_zero
    intro k' _
    rw [matMulC3_scaleInt_e, matMulC3_outerK_zero_e k k' (u k') (hDiv k'), c3Scale_zero_vec_e]
  rw [hlong, c3Add_zero_right_e, foldr_c3Add_split2, foldr_c3Add_split2, foldr_c3Add_split2]
  rw [foldr_c3Add_scale_mat shell2Modes 2, foldr_c3Add_scale_mat shell2Modes 6,
      foldr_c3Add_scale_mat shell2Modes 3]
  rw [foldr_c3Add_outerK_even_sum shell2Modes hnd2 hneg2 u hReal e2aInt e2a_even (e2aInt k),
      foldr_c3Add_outerK_even_sum shell2Modes hnd2 hneg2 u hReal e2bInt e2b_even (e2bInt k),
      foldr_c3Add_outerK_odd_sum shell2Modes hnd2 hneg2 u hReal o2aInt o2a_odd (o2aInt k),
      foldr_c3Add_outerK_odd_sum shell2Modes hnd2 hneg2 u hReal o2bInt o2b_odd (o2bInt k)]
  simp only [c3Scale_add_right_e, c3Scale_mul_e, eBasisE2a, eBasisE2b, eBasisO2a, eBasisO2b]
  have h1 : (1 : Rat) / 48 * ((2 : Int) * modeInner shell2Modes u (fun k' => kVecToC3 (e2aInt k'))) =
      modeInner shell2Modes u (fun k' => kVecToC3 (e2aInt k')) / 24 := by push_cast; grind
  have h2 : (1 : Rat) / 48 * ((6 : Int) * modeInner shell2Modes u (fun k' => kVecToC3 (e2bInt k'))) =
      modeInner shell2Modes u (fun k' => kVecToC3 (e2bInt k')) / 8 := by push_cast; grind
  have h3 : (1 : Rat) / 48 * modeInner shell2Modes u (fun k' => kVecToImagC3 (o2aInt k')) =
      modeInner shell2Modes u (fun k' => kVecToImagC3 (o2aInt k')) / 48 := by grind
  have h4 : (1 : Rat) / 48 * ((3 : Int) * modeInner shell2Modes u (fun k' => kVecToImagC3 (o2bInt k'))) =
      modeInner shell2Modes u (fun k' => kVecToImagC3 (o2bInt k')) / 16 := by push_cast; grind
  rw [h1, h2, h3, h4]; rfl

private theorem shell3_e_completeness (u : KVec → C3)
    (hReal : ∀ k, u (kNeg k) = (u k).conj) :
    ∀ k ∈ shell3Modes,
      projField ⟨2, by decide⟩ u k =
        c3Add
          (c3Add (c3Scale (modeInner shell3Modes u eBasisE3a / 48) (eBasisE3a k))
                 (c3Scale (modeInner shell3Modes u eBasisE3b / 16) (eBasisE3b k)))
          (c3Add (c3Scale (modeInner shell3Modes u eBasisO3a / 48) (eBasisO3a k))
                 (c3Scale (modeInner shell3Modes u eBasisO3b / 16) (eBasisO3b k))) := by
  have hnd3 : shell3Modes.Nodup := by decide
  have hneg3 : ∀ k ∈ shell3Modes, kNeg k ∈ shell3Modes := by decide
  have hcl3 : ∀ k ∈ shell3Modes, ∀ g : Fin 24, actK (inv24 g) k ∈ shell3Modes := by
    intro k hk g; revert k hk g; decide
  intro k hk
  rw [projField_e_eq_grouped_4 shell3Modes hnd3 u k (hcl3 k hk)]
  have hstep :
      shell3Modes.foldr
        (fun k' acc => c3Add (matMulC3 (matScaleInt 4 (partialMatE k k')) (u k')) acc)
        c3Zero =
      shell3Modes.foldr
        (fun k' acc => c3Add
          (c3Add
            (c3Add (matMulC3 (outerK (e3aInt k) (e3aInt k')) (u k'))
                   (matMulC3 (matScaleInt 3 (outerK (e3bInt k) (e3bInt k'))) (u k')))
            (c3Add (matMulC3 (outerK (o3aInt k) (o3aInt k')) (u k'))
                   (matMulC3 (matScaleInt 3 (outerK (o3bInt k) (o3bInt k'))) (u k'))))
          acc)
        c3Zero := by
    have haux : ∀ (qs : List KVec), (∀ q ∈ qs, q ∈ shell3Modes) →
        qs.foldr
          (fun k' acc => c3Add (matMulC3 (matScaleInt 4 (partialMatE k k')) (u k')) acc)
          c3Zero =
        qs.foldr
          (fun k' acc => c3Add
            (c3Add
              (c3Add (matMulC3 (outerK (e3aInt k) (e3aInt k')) (u k'))
                     (matMulC3 (matScaleInt 3 (outerK (e3bInt k) (e3bInt k'))) (u k')))
              (c3Add (matMulC3 (outerK (o3aInt k) (o3aInt k')) (u k'))
                     (matMulC3 (matScaleInt 3 (outerK (o3bInt k) (o3bInt k'))) (u k'))))
            acc)
          c3Zero := by
      intro qs hqs
      induction qs with
      | nil => rfl
      | cons k' rest ih =>
        simp only [List.foldr_cons]
        rw [shell3_partialMatE_decomp k k' hk (hqs k' (List.mem_cons_self ..))]
        simp only [matMulC3_add_e]
        rw [ih (fun q hq => hqs q (List.mem_cons_of_mem k' hq))]
    exact haux shell3Modes (fun _ h => h)
  rw [hstep, foldr_c3Add_split2, foldr_c3Add_split2, foldr_c3Add_split2]
  rw [foldr_c3Add_scale_mat shell3Modes 3, foldr_c3Add_scale_mat shell3Modes 3]
  rw [foldr_c3Add_outerK_even_sum shell3Modes hnd3 hneg3 u hReal e3aInt e3a_even (e3aInt k),
      foldr_c3Add_outerK_even_sum shell3Modes hnd3 hneg3 u hReal e3bInt e3b_even (e3bInt k),
      foldr_c3Add_outerK_odd_sum shell3Modes hnd3 hneg3 u hReal o3aInt o3a_odd (o3aInt k),
      foldr_c3Add_outerK_odd_sum shell3Modes hnd3 hneg3 u hReal o3bInt o3b_odd (o3bInt k)]
  simp only [c3Scale_add_right_e, c3Scale_mul_e, eBasisE3a, eBasisE3b, eBasisO3a, eBasisO3b]
  have h1 : (1 : Rat) / 48 * modeInner shell3Modes u (fun k' => kVecToC3 (e3aInt k')) =
      modeInner shell3Modes u (fun k' => kVecToC3 (e3aInt k')) / 48 := by grind
  have h2 : (1 : Rat) / 48 * ((3 : Int) * modeInner shell3Modes u (fun k' => kVecToC3 (e3bInt k'))) =
      modeInner shell3Modes u (fun k' => kVecToC3 (e3bInt k')) / 16 := by push_cast; grind
  have h3 : (1 : Rat) / 48 * modeInner shell3Modes u (fun k' => kVecToImagC3 (o3aInt k')) =
      modeInner shell3Modes u (fun k' => kVecToImagC3 (o3aInt k')) / 48 := by grind
  have h4 : (1 : Rat) / 48 * ((3 : Int) * modeInner shell3Modes u (fun k' => kVecToImagC3 (o3bInt k'))) =
      modeInner shell3Modes u (fun k' => kVecToImagC3 (o3bInt k')) / 16 := by push_cast; grind
  rw [h1, h2, h3, h4]; rfl

-- Support & inner-product lifting from shell2 / shell3 to shell123
private theorem s2_basis_zero_outside (b : KVec → C3)
    (h : ∀ k, k ∉ shell2Modes → b k = c3Zero) (u : KVec → C3) :
    modeInner shell123Modes u b = modeInner shell2Modes u b := by
  simp only [shell123Modes, modeInner_append_e]
  rw [modeInner_eq_zero_right_e shell1Modes u b (fun k hk => h k (shell2_disj_s1 k hk)),
      modeInner_eq_zero_right_e shell3Modes u b (fun k hk => h k (shell2_disj_s3 k hk))]
  grind

private theorem s3_basis_zero_outside (b : KVec → C3)
    (h : ∀ k, k ∉ shell3Modes → b k = c3Zero) (u : KVec → C3) :
    modeInner shell123Modes u b = modeInner shell3Modes u b := by
  simp only [shell123Modes, modeInner_append_e]
  rw [modeInner_eq_zero_right_e shell1Modes u b (fun k hk => h k (shell3_disj_s1 k hk)),
      modeInner_eq_zero_right_e shell2Modes u b (fun k hk => h k (shell3_disj_s2 k hk))]
  grind

private theorem eBasisE2a_zero_out (k : KVec) (hk : k ∉ shell2Modes) : eBasisE2a k = c3Zero := by
  simp [eBasisE2a, e2aInt, hk, kVecToC3_zero_eq]
private theorem eBasisE2b_zero_out (k : KVec) (hk : k ∉ shell2Modes) : eBasisE2b k = c3Zero := by
  simp [eBasisE2b, e2bInt, hk, kVecToC3_zero_eq]
private theorem eBasisO2a_zero_out (k : KVec) (hk : k ∉ shell2Modes) : eBasisO2a k = c3Zero := by
  simp [eBasisO2a, o2aInt, hk, kVecToImagC3_zero_eq]
private theorem eBasisO2b_zero_out (k : KVec) (hk : k ∉ shell2Modes) : eBasisO2b k = c3Zero := by
  simp [eBasisO2b, o2bInt, hk, kVecToImagC3_zero_eq]
private theorem eBasisE3a_zero_out (k : KVec) (hk : k ∉ shell3Modes) : eBasisE3a k = c3Zero := by
  simp [eBasisE3a, e3aInt, hk, kVecToC3_zero_eq]
private theorem eBasisE3b_zero_out (k : KVec) (hk : k ∉ shell3Modes) : eBasisE3b k = c3Zero := by
  simp [eBasisE3b, e3bInt, hk, kVecToC3_zero_eq]
private theorem eBasisO3a_zero_out (k : KVec) (hk : k ∉ shell3Modes) : eBasisO3a k = c3Zero := by
  simp [eBasisO3a, o3aInt, hk, kVecToImagC3_zero_eq]
private theorem eBasisO3b_zero_out (k : KVec) (hk : k ∉ shell3Modes) : eBasisO3b k = c3Zero := by
  simp [eBasisO3b, o3bInt, hk, kVecToImagC3_zero_eq]

private theorem s2_s3_inner_zero (u v : KVec → C3)
    (hu : ∀ k, k ∉ shell2Modes → u k = c3Zero)
    (hv : ∀ k, k ∉ shell3Modes → v k = c3Zero) :
    modeInner shell123Modes u v = 0 := by
  simp only [shell123Modes, modeInner_append_e]
  rw [modeInner_eq_zero_left_e shell1Modes u v (fun k hk => hu k (shell2_disj_s1 k hk)),
      modeInner_eq_zero_right_e shell2Modes u v (fun k hk => hv k (shell3_disj_s2 k hk)),
      modeInner_eq_zero_left_e shell3Modes u v (fun k hk => hu k (shell2_disj_s3 k hk))]
  grind

private theorem s2_s3_diss_zero (u v : KVec → C3)
    (hu : ∀ k, k ∉ shell2Modes → u k = c3Zero)
    (hv : ∀ k, k ∉ shell3Modes → v k = c3Zero) :
    modeDissInner shell123Modes u v = 0 := by
  simp only [shell123Modes, modeDissInner_append_e]
  rw [modeDissInner_eq_zero_left_e shell1Modes u v (fun k hk => hu k (shell2_disj_s1 k hk)),
      modeDissInner_eq_zero_right_e shell2Modes u v (fun k hk => hv k (shell3_disj_s2 k hk)),
      modeDissInner_eq_zero_left_e shell3Modes u v (fun k hk => hu k (shell2_disj_s3 k hk))]
  grind

-- Exact energies & intra-shell orthogonality (computed over integers by decide)
private theorem s2_e2a_E : modeEnergy shell2Modes eBasisE2a = 24 := by
  change modeInner _ _ _ = _
  unfold eBasisE2a
  rw [modeInner_int_even_even]
  have h : (shell2Modes.foldr (fun k acc =>
    (e2aInt k).1 * (e2aInt k).1 + (e2aInt k).2.1 * (e2aInt k).2.1 +
      (e2aInt k).2.2 * (e2aInt k).2.2 + acc) 0 : Int) = 24 := by decide
  rw [h]; rfl

private theorem s2_e2b_E : modeEnergy shell2Modes eBasisE2b = 8 := by
  change modeInner _ _ _ = _
  unfold eBasisE2b
  rw [modeInner_int_even_even]
  have h : (shell2Modes.foldr (fun k acc =>
    (e2bInt k).1 * (e2bInt k).1 + (e2bInt k).2.1 * (e2bInt k).2.1 +
      (e2bInt k).2.2 * (e2bInt k).2.2 + acc) 0 : Int) = 8 := by decide
  rw [h]; rfl

private theorem s2_o2a_E : modeEnergy shell2Modes eBasisO2a = 48 := by
  change modeInner _ _ _ = _
  unfold eBasisO2a
  rw [modeInner_int_odd_odd]
  have h : (shell2Modes.foldr (fun k acc =>
    (o2aInt k).1 * (o2aInt k).1 + (o2aInt k).2.1 * (o2aInt k).2.1 +
      (o2aInt k).2.2 * (o2aInt k).2.2 + acc) 0 : Int) = 48 := by decide
  rw [h]; rfl

private theorem s2_o2b_E : modeEnergy shell2Modes eBasisO2b = 16 := by
  change modeInner _ _ _ = _
  unfold eBasisO2b
  rw [modeInner_int_odd_odd]
  have h : (shell2Modes.foldr (fun k acc =>
    (o2bInt k).1 * (o2bInt k).1 + (o2bInt k).2.1 * (o2bInt k).2.1 +
      (o2bInt k).2.2 * (o2bInt k).2.2 + acc) 0 : Int) = 16 := by decide
  rw [h]; rfl

private theorem s3_e3a_E : modeEnergy shell3Modes eBasisE3a = 48 := by
  change modeInner _ _ _ = _
  unfold eBasisE3a
  rw [modeInner_int_even_even]
  have h : (shell3Modes.foldr (fun k acc =>
    (e3aInt k).1 * (e3aInt k).1 + (e3aInt k).2.1 * (e3aInt k).2.1 +
      (e3aInt k).2.2 * (e3aInt k).2.2 + acc) 0 : Int) = 48 := by decide
  rw [h]; rfl

private theorem s3_e3b_E : modeEnergy shell3Modes eBasisE3b = 16 := by
  change modeInner _ _ _ = _
  unfold eBasisE3b
  rw [modeInner_int_even_even]
  have h : (shell3Modes.foldr (fun k acc =>
    (e3bInt k).1 * (e3bInt k).1 + (e3bInt k).2.1 * (e3bInt k).2.1 +
      (e3bInt k).2.2 * (e3bInt k).2.2 + acc) 0 : Int) = 16 := by decide
  rw [h]; rfl

private theorem s3_o3a_E : modeEnergy shell3Modes eBasisO3a = 48 := by
  change modeInner _ _ _ = _
  unfold eBasisO3a
  rw [modeInner_int_odd_odd]
  have h : (shell3Modes.foldr (fun k acc =>
    (o3aInt k).1 * (o3aInt k).1 + (o3aInt k).2.1 * (o3aInt k).2.1 +
      (o3aInt k).2.2 * (o3aInt k).2.2 + acc) 0 : Int) = 48 := by decide
  rw [h]; rfl

private theorem s3_o3b_E : modeEnergy shell3Modes eBasisO3b = 16 := by
  change modeInner _ _ _ = _
  unfold eBasisO3b
  rw [modeInner_int_odd_odd]
  have h : (shell3Modes.foldr (fun k acc =>
    (o3bInt k).1 * (o3bInt k).1 + (o3bInt k).2.1 * (o3bInt k).2.1 +
      (o3bInt k).2.2 * (o3bInt k).2.2 + acc) 0 : Int) = 16 := by decide
  rw [h]; rfl

private theorem s2_e2a_e2b_orth : modeInner shell2Modes eBasisE2a eBasisE2b = 0 := by
  unfold eBasisE2a eBasisE2b
  rw [modeInner_int_even_even]
  have h : (shell2Modes.foldr (fun k acc =>
    (e2aInt k).1 * (e2bInt k).1 + (e2aInt k).2.1 * (e2bInt k).2.1 +
      (e2aInt k).2.2 * (e2bInt k).2.2 + acc) 0 : Int) = 0 := by decide
  rw [h]; rfl

private theorem s2_o2a_o2b_orth : modeInner shell2Modes eBasisO2a eBasisO2b = 0 := by
  unfold eBasisO2a eBasisO2b
  rw [modeInner_int_odd_odd]
  have h : (shell2Modes.foldr (fun k acc =>
    (o2aInt k).1 * (o2bInt k).1 + (o2aInt k).2.1 * (o2bInt k).2.1 +
      (o2aInt k).2.2 * (o2bInt k).2.2 + acc) 0 : Int) = 0 := by decide
  rw [h]; rfl

private theorem s3_e3a_e3b_orth : modeInner shell3Modes eBasisE3a eBasisE3b = 0 := by
  unfold eBasisE3a eBasisE3b
  rw [modeInner_int_even_even]
  have h : (shell3Modes.foldr (fun k acc =>
    (e3aInt k).1 * (e3bInt k).1 + (e3aInt k).2.1 * (e3bInt k).2.1 +
      (e3aInt k).2.2 * (e3bInt k).2.2 + acc) 0 : Int) = 0 := by decide
  rw [h]; rfl

private theorem s3_o3a_o3b_orth : modeInner shell3Modes eBasisO3a eBasisO3b = 0 := by
  unfold eBasisO3a eBasisO3b
  rw [modeInner_int_odd_odd]
  have h : (shell3Modes.foldr (fun k acc =>
    (o3aInt k).1 * (o3bInt k).1 + (o3aInt k).2.1 * (o3bInt k).2.1 +
      (o3aInt k).2.2 * (o3bInt k).2.2 + acc) 0 : Int) = 0 := by decide
  rw [h]; rfl

private theorem modeEnergy_congr_e (modes : List KVec) (u v : KVec → C3)
    (h : ∀ k ∈ modes, u k = v k) : modeEnergy modes u = modeEnergy modes v := by
  change modeInner modes u u = modeInner modes v v
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeInner, List.foldr_cons] at ih ⊢
    rw [h k (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem k hq))]

private theorem modeDiss_congr_e (modes : List KVec) (u v : KVec → C3)
    (h : ∀ k ∈ modes, u k = v k) : modeDiss modes u = modeDiss modes v := by
  change modeDissInner modes u u = modeDissInner modes v v
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeDissInner, List.foldr_cons] at ih ⊢
    rw [h k (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem k hq))]

private theorem c3RealInner_lincomb4 (a1 a2 a3 a4 : Rat) (b1 b2 b3 b4 : C3) :
    c3RealInner
      (c3Add (c3Add (c3Scale a1 b1) (c3Scale a2 b2))
             (c3Add (c3Scale a3 b3) (c3Scale a4 b4)))
      (c3Add (c3Add (c3Scale a1 b1) (c3Scale a2 b2))
             (c3Add (c3Scale a3 b3) (c3Scale a4 b4))) =
    a1 * a1 * c3RealInner b1 b1 +
    a2 * a2 * c3RealInner b2 b2 +
    a3 * a3 * c3RealInner b3 b3 +
    a4 * a4 * c3RealInner b4 b4 +
    2 * a1 * a2 * c3RealInner b1 b2 +
    2 * a1 * a3 * c3RealInner b1 b3 +
    2 * a1 * a4 * c3RealInner b1 b4 +
    2 * a2 * a3 * c3RealInner b2 b3 +
    2 * a2 * a4 * c3RealInner b2 b4 +
    2 * a3 * a4 * c3RealInner b3 b4 := by
  cases b1 with | mk x1 y1 z1 =>
  cases b2 with | mk x2 y2 z2 =>
  cases b3 with | mk x3 y3 z3 =>
  cases b4 with | mk x4 y4 z4 =>
  cases x1; cases y1; cases z1; cases x2; cases y2; cases z2
  cases x3; cases y3; cases z3; cases x4; cases y4; cases z4
  simp only [c3RealInner, c3Add, c3Scale, CRat.add]
  grind

private theorem modeEnergy_lincomb4 (modes : List KVec)
    (a1 a2 a3 a4 : Rat) (b1 b2 b3 b4 : KVec → C3) :
    modeEnergy modes
      (fun k => c3Add (c3Add (c3Scale a1 (b1 k)) (c3Scale a2 (b2 k)))
                      (c3Add (c3Scale a3 (b3 k)) (c3Scale a4 (b4 k)))) =
    a1 * a1 * modeEnergy modes b1 +
    a2 * a2 * modeEnergy modes b2 +
    a3 * a3 * modeEnergy modes b3 +
    a4 * a4 * modeEnergy modes b4 +
    2 * a1 * a2 * modeInner modes b1 b2 +
    2 * a1 * a3 * modeInner modes b1 b3 +
    2 * a1 * a4 * modeInner modes b1 b4 +
    2 * a2 * a3 * modeInner modes b2 b3 +
    2 * a2 * a4 * modeInner modes b2 b4 +
    2 * a3 * a4 * modeInner modes b3 b4 := by
  change modeInner modes _ _ = _
  induction modes with
  | nil => simp [modeInner, modeEnergy]; grind
  | cons k ks ih =>
    simp only [modeEnergy, modeInner, List.foldr_cons] at ih ⊢
    rw [ih, c3RealInner_lincomb4]
    grind

private theorem modeInner_symm_e (modes : List KVec) (u v : KVec → C3) :
    modeInner modes u v = modeInner modes v u := by
  induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [modeInner, List.foldr_cons] at ih ⊢
    rw [ih]; simp only [c3RealInner]; grind

-- Fixed-point helper for basis fields
private theorem projField_e_fix_of_shell (S : List KVec) (b : KVec → C3)
    (hS : ∀ k ∈ S, ∀ g : Fin 24, actK (inv24 g) k ∈ S)
    (hOut : ∀ k, k ∉ S → b k = c3Zero)
    (hOn : ∀ k ∈ S, projField ⟨2, by decide⟩ b k = b k) :
    ∀ k, projField ⟨2, by decide⟩ b k = b k := by
  intro k
  by_cases hk : k ∈ S
  · exact hOn k hk
  · rw [hOut k hk]
    simp only [projField, sumFin24]
    have hzero :
        allFin24.foldr
          (fun g acc =>
            c3Add (c3Scale (o24Char ⟨2, by decide⟩ (classOf24 g)) (actField g b k)) acc)
          c3Zero = c3Zero := by
      have haux : ∀ (gs : List (Fin 24)),
          gs.foldr
            (fun g acc =>
              c3Add (c3Scale (o24Char ⟨2, by decide⟩ (classOf24 g)) (actField g b k)) acc)
            c3Zero = c3Zero := by
        intro gs
        induction gs with
        | nil => rfl
        | cons g rest ih =>
          simp only [List.foldr_cons, ih]
          have hgk : actK (inv24 g) k ∉ S := by
            intro hin; apply hk
            have := hS (actK (inv24 g) k) hin (inv24 g)
            have hinv : actK (inv24 (inv24 g)) (actK (inv24 g) k) = k := by
              have hfin : ∀ (x : Fin 24), actK (inv24 (inv24 x)) (actK (inv24 x) k) = k := by
                intro x
                have h2 : inv24 (inv24 x) = x := by revert x; decide
                rw [h2]
                simp only [actK]
                rw [matMulVec_mul]
                have h3 : matMul (o24Mat x) (o24Mat (inv24 x)) = idMat3 := by revert x; decide
                rw [h3]
                cases k with | mk k1 kr => cases kr with | mk k2 k3 =>
                  simp [matMulVec, idMat3, dot3]
              exact hfin g
            rwa [hinv] at this
          have hbv : actField g b k = c3Zero := by
            simp only [actField, actC3, hOut _ hgk, matMulC3, c3Zero, CRat.zero]
            congr 1 <;> congr 1 <;> grind
          rw [hbv, c3Scale_zero_vec_e, c3Add_zero_left_e]
      exact haux allFin24
    rw [hzero, c3Scale_zero_vec_e]

private theorem shell2_basis_real (b : KVec → C3)
    (h : ∀ k, b (kNeg k) = (b k).conj) : ∀ k, b (kNeg k) = (b k).conj := h

private theorem e2a_real (k : KVec) : eBasisE2a (kNeg k) = (eBasisE2a k).conj := by
  simp only [eBasisE2a, e2a_even k, kVecToC3_neg]
private theorem e2b_real (k : KVec) : eBasisE2b (kNeg k) = (eBasisE2b k).conj := by
  simp only [eBasisE2b, e2b_even k, kVecToC3_neg]
private theorem o2a_real (k : KVec) : eBasisO2a (kNeg k) = (eBasisO2a k).conj := by
  simp only [eBasisO2a, o2a_odd k, kVecToImagC3_neg]
private theorem o2b_real (k : KVec) : eBasisO2b (kNeg k) = (eBasisO2b k).conj := by
  simp only [eBasisO2b, o2b_odd k, kVecToImagC3_neg]
private theorem e3a_real (k : KVec) : eBasisE3a (kNeg k) = (eBasisE3a k).conj := by
  simp only [eBasisE3a, e3a_even k, kVecToC3_neg]
private theorem e3b_real (k : KVec) : eBasisE3b (kNeg k) = (eBasisE3b k).conj := by
  simp only [eBasisE3b, e3b_even k, kVecToC3_neg]
private theorem o3a_real (k : KVec) : eBasisO3a (kNeg k) = (eBasisO3a k).conj := by
  simp only [eBasisO3a, o3a_odd k, kVecToImagC3_neg]
private theorem o3b_real (k : KVec) : eBasisO3b (kNeg k) = (eBasisO3b k).conj := by
  simp only [eBasisO3b, o3b_odd k, kVecToImagC3_neg]

private theorem e2a_div (k : KVec) : kDotC3 k (eBasisE2a k) = CRat.zero := by
  by_cases hk : k ∈ shell2Modes
  · exact kDotC3_kVecToC3_zero k (e2aInt k) (e2a_div_s2 k hk)
  · rw [eBasisE2a_zero_out k hk]; simp [kDotC3, c3Zero, CRat.zero, CRat.add, CRat.mul]; grind
private theorem e2b_div (k : KVec) : kDotC3 k (eBasisE2b k) = CRat.zero := by
  by_cases hk : k ∈ shell2Modes
  · exact kDotC3_kVecToC3_zero k (e2bInt k) (e2b_div_s2 k hk)
  · rw [eBasisE2b_zero_out k hk]; simp [kDotC3, c3Zero, CRat.zero, CRat.add, CRat.mul]; grind
private theorem o2a_div (k : KVec) : kDotC3 k (eBasisO2a k) = CRat.zero := by
  by_cases hk : k ∈ shell2Modes
  · exact kDotC3_kVecToImagC3_zero k (o2aInt k) (o2a_div_s2 k hk)
  · rw [eBasisO2a_zero_out k hk]; simp [kDotC3, c3Zero, CRat.zero, CRat.add, CRat.mul]; grind
private theorem o2b_div (k : KVec) : kDotC3 k (eBasisO2b k) = CRat.zero := by
  by_cases hk : k ∈ shell2Modes
  · exact kDotC3_kVecToImagC3_zero k (o2bInt k) (o2b_div_s2 k hk)
  · rw [eBasisO2b_zero_out k hk]; simp [kDotC3, c3Zero, CRat.zero, CRat.add, CRat.mul]; grind
private theorem e3a_div (k : KVec) : kDotC3 k (eBasisE3a k) = CRat.zero := by
  by_cases hk : k ∈ shell3Modes
  · exact kDotC3_kVecToC3_zero k (e3aInt k) (e3a_div_s3 k hk)
  · rw [eBasisE3a_zero_out k hk]; simp [kDotC3, c3Zero, CRat.zero, CRat.add, CRat.mul]; grind
private theorem e3b_div (k : KVec) : kDotC3 k (eBasisE3b k) = CRat.zero := by
  by_cases hk : k ∈ shell3Modes
  · exact kDotC3_kVecToC3_zero k (e3bInt k) (e3b_div_s3 k hk)
  · rw [eBasisE3b_zero_out k hk]; simp [kDotC3, c3Zero, CRat.zero, CRat.add, CRat.mul]; grind
private theorem o3a_div (k : KVec) : kDotC3 k (eBasisO3a k) = CRat.zero := by
  by_cases hk : k ∈ shell3Modes
  · exact kDotC3_kVecToImagC3_zero k (o3aInt k) (o3a_div_s3 k hk)
  · rw [eBasisO3a_zero_out k hk]; simp [kDotC3, c3Zero, CRat.zero, CRat.add, CRat.mul]; grind
private theorem o3b_div (k : KVec) : kDotC3 k (eBasisO3b k) = CRat.zero := by
  by_cases hk : k ∈ shell3Modes
  · exact kDotC3_kVecToImagC3_zero k (o3bInt k) (o3b_div_s3 k hk)
  · rw [eBasisO3b_zero_out k hk]; simp [kDotC3, c3Zero, CRat.zero, CRat.add, CRat.mul]; grind

private theorem rat_sq_nonneg_e (x : Rat) : (0 : Rat) ≤ x * x := by
  by_cases h : (0 : Rat) ≤ x
  · exact Rat.mul_nonneg h h
  · have hneg : (0 : Rat) ≤ -x := by grind
    have hm : (0 : Rat) ≤ (-x) * (-x) := Rat.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    rwa [← heq]

private theorem c3Scale_one_e (a : C3) : c3Scale 1 a = a := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Scale]; congr 1 <;> congr 1 <;> grind

-- -----------------------------------------------------------------------------
-- Public Theorems (Part XXXIII)
-- -----------------------------------------------------------------------------

/-- (1) Exact `O24` `E` (`ρ = 2`) matrix factorizations on shells 1–3
    (`dim(E_sol) = 0` on `shell1Modes`, `4` on `shell2Modes`, `4` on `shell3Modes`;
    total real solenoidal dimension = `8`), together with the 8 explicit pairwise
    orthogonal real solenoidal `E` basis fields, their exact `projField 2`
    fixed-point properties, and their exact `modeEnergy` and `modeDiss` values. -/
theorem abc_o24_e_shell123_exact_basis_and_orthogonality :
    (∀ k ∈ shell1Modes, ∀ k' ∈ shell1Modes,
      partialMatE k k' = matScaleInt (shell1LongCoeffE k k') (outerK k k')) ∧
    (∀ k ∈ shell2Modes, ∀ k' ∈ shell2Modes,
      matScaleInt 4 (partialMatE k k') =
        matAdd
          (matAdd
            (matAdd (matScaleInt 2 (outerK (e2aInt k) (e2aInt k')))
                    (matScaleInt 6 (outerK (e2bInt k) (e2bInt k'))))
            (matAdd (outerK (o2aInt k) (o2aInt k'))
                    (matScaleInt 3 (outerK (o2bInt k) (o2bInt k')))))
          (matScaleInt (shell2LongCoeffE k k') (outerK k k'))) ∧
    (∀ k ∈ shell3Modes, ∀ k' ∈ shell3Modes,
      matScaleInt 4 (partialMatE k k') =
        matAdd
          (matAdd (outerK (e3aInt k) (e3aInt k'))
                  (matScaleInt 3 (outerK (e3bInt k) (e3bInt k'))))
          (matAdd (outerK (o3aInt k) (o3aInt k'))
                  (matScaleInt 3 (outerK (o3bInt k) (o3bInt k'))))) ∧
    ((∀ k, kDotC3 k (eBasisE2a k) = CRat.zero) ∧
     (∀ k, kDotC3 k (eBasisE2b k) = CRat.zero) ∧
     (∀ k, kDotC3 k (eBasisO2a k) = CRat.zero) ∧
     (∀ k, kDotC3 k (eBasisO2b k) = CRat.zero) ∧
     (∀ k, kDotC3 k (eBasisE3a k) = CRat.zero) ∧
     (∀ k, kDotC3 k (eBasisE3b k) = CRat.zero) ∧
     (∀ k, kDotC3 k (eBasisO3a k) = CRat.zero) ∧
     (∀ k, kDotC3 k (eBasisO3b k) = CRat.zero)) ∧
    ((∀ k, eBasisE2a (kNeg k) = (eBasisE2a k).conj) ∧
     (∀ k, eBasisE2b (kNeg k) = (eBasisE2b k).conj) ∧
     (∀ k, eBasisO2a (kNeg k) = (eBasisO2a k).conj) ∧
     (∀ k, eBasisO2b (kNeg k) = (eBasisO2b k).conj) ∧
     (∀ k, eBasisE3a (kNeg k) = (eBasisE3a k).conj) ∧
     (∀ k, eBasisE3b (kNeg k) = (eBasisE3b k).conj) ∧
     (∀ k, eBasisO3a (kNeg k) = (eBasisO3a k).conj) ∧
     (∀ k, eBasisO3b (kNeg k) = (eBasisO3b k).conj)) ∧
    ((∀ k, projField ⟨2, by decide⟩ eBasisE2a k = eBasisE2a k) ∧
     (∀ k, projField ⟨2, by decide⟩ eBasisE2b k = eBasisE2b k) ∧
     (∀ k, projField ⟨2, by decide⟩ eBasisO2a k = eBasisO2a k) ∧
     (∀ k, projField ⟨2, by decide⟩ eBasisO2b k = eBasisO2b k) ∧
     (∀ k, projField ⟨2, by decide⟩ eBasisE3a k = eBasisE3a k) ∧
     (∀ k, projField ⟨2, by decide⟩ eBasisE3b k = eBasisE3b k) ∧
     (∀ k, projField ⟨2, by decide⟩ eBasisO3a k = eBasisO3a k) ∧
     (∀ k, projField ⟨2, by decide⟩ eBasisO3b k = eBasisO3b k)) ∧
    (modeEnergy shell123Modes eBasisE2a = 24 ∧ modeDiss shell123Modes eBasisE2a = 48 ∧
     modeEnergy shell123Modes eBasisE2b = 8  ∧ modeDiss shell123Modes eBasisE2b = 16 ∧
     modeEnergy shell123Modes eBasisO2a = 48 ∧ modeDiss shell123Modes eBasisO2a = 96 ∧
     modeEnergy shell123Modes eBasisO2b = 16 ∧ modeDiss shell123Modes eBasisO2b = 32 ∧
     modeEnergy shell123Modes eBasisE3a = 48 ∧ modeDiss shell123Modes eBasisE3a = 144 ∧
     modeEnergy shell123Modes eBasisE3b = 16 ∧ modeDiss shell123Modes eBasisE3b = 48 ∧
     modeEnergy shell123Modes eBasisO3a = 48 ∧ modeDiss shell123Modes eBasisO3a = 144 ∧
     modeEnergy shell123Modes eBasisO3b = 16 ∧ modeDiss shell123Modes eBasisO3b = 48) ∧
    (modeInner shell123Modes eBasisE2a eBasisE2b = 0 ∧
     modeInner shell123Modes eBasisE2a eBasisO2a = 0 ∧
     modeInner shell123Modes eBasisE2a eBasisO2b = 0 ∧
     modeInner shell123Modes eBasisE2b eBasisO2a = 0 ∧
     modeInner shell123Modes eBasisE2b eBasisO2b = 0 ∧
     modeInner shell123Modes eBasisO2a eBasisO2b = 0 ∧
     modeInner shell123Modes eBasisE3a eBasisE3b = 0 ∧
     modeInner shell123Modes eBasisE3a eBasisO3a = 0 ∧
     modeInner shell123Modes eBasisE3a eBasisO3b = 0 ∧
     modeInner shell123Modes eBasisE3b eBasisO3a = 0 ∧
     modeInner shell123Modes eBasisE3b eBasisO3b = 0 ∧
     modeInner shell123Modes eBasisO3a eBasisO3b = 0 ∧
     modeDissInner shell123Modes eBasisE2a eBasisE2b = 0 ∧
     modeDissInner shell123Modes eBasisO2a eBasisO2b = 0 ∧
     modeDissInner shell123Modes eBasisE3a eBasisE3b = 0 ∧
     modeDissInner shell123Modes eBasisO3a eBasisO3b = 0 ∧
     modeInner shell123Modes eBasisE2a eBasisE3a = 0 ∧
     modeDissInner shell123Modes eBasisE2a eBasisE3a = 0) := by
  have hcl2 : ∀ k ∈ shell2Modes, ∀ g : Fin 24, actK (inv24 g) k ∈ shell2Modes := by
    intro k hk g; revert k hk g; decide
  have hcl3 : ∀ k ∈ shell3Modes, ∀ g : Fin 24, actK (inv24 g) k ∈ shell3Modes := by
    intro k hk g; revert k hk g; decide
  have hE2a_s2 : modeInner shell2Modes eBasisE2a eBasisE2a = 24 := s2_e2a_E
  have hE2b_s2 : modeInner shell2Modes eBasisE2b eBasisE2b = 8 := s2_e2b_E
  have hO2a_s2 : modeInner shell2Modes eBasisO2a eBasisO2a = 48 := s2_o2a_E
  have hO2b_s2 : modeInner shell2Modes eBasisO2b eBasisO2b = 16 := s2_o2b_E
  have hE3a_s3 : modeInner shell3Modes eBasisE3a eBasisE3a = 48 := s3_e3a_E
  have hE3b_s3 : modeInner shell3Modes eBasisE3b eBasisE3b = 16 := s3_e3b_E
  have hO3a_s3 : modeInner shell3Modes eBasisO3a eBasisO3a = 48 := s3_o3a_E
  have hO3b_s3 : modeInner shell3Modes eBasisO3b eBasisO3b = 16 := s3_o3b_E
  have h2_ba : modeInner shell2Modes eBasisE2b eBasisE2a = 0 :=
    (modeInner_symm_e shell2Modes eBasisE2b eBasisE2a).trans s2_e2a_e2b_orth
  have h2_oba : modeInner shell2Modes eBasisO2b eBasisO2a = 0 :=
    (modeInner_symm_e shell2Modes eBasisO2b eBasisO2a).trans s2_o2a_o2b_orth
  have h3_ba : modeInner shell3Modes eBasisE3b eBasisE3a = 0 :=
    (modeInner_symm_e shell3Modes eBasisE3b eBasisE3a).trans s3_e3a_e3b_orth
  have h3_oba : modeInner shell3Modes eBasisO3b eBasisO3a = 0 :=
    (modeInner_symm_e shell3Modes eBasisO3b eBasisO3a).trans s3_o3a_o3b_orth
  have hf_e2a := projField_e_fix_of_shell shell2Modes eBasisE2a hcl2 eBasisE2a_zero_out (by
    intro k hk; rw [shell2_e_completeness eBasisE2a e2a_real e2a_div k hk]
    rw [hE2a_s2, s2_e2a_e2b_orth,
        show modeInner shell2Modes eBasisE2a eBasisO2a = 0 from modeInner_even_odd_zero shell2Modes e2aInt o2aInt,
        show modeInner shell2Modes eBasisE2a eBasisO2b = 0 from modeInner_even_odd_zero shell2Modes e2aInt o2bInt]
    simp only [show (24 : Rat) / 24 = 1 by grind, show (0 : Rat) / 8 = 0 by grind, show (0 : Rat) / 48 = 0 by grind, show (0 : Rat) / 16 = 0 by grind, c3Scale_one_e, c3Scale_zero_left_e, c3Add_zero_right_e])
  have hf_e2b := projField_e_fix_of_shell shell2Modes eBasisE2b hcl2 eBasisE2b_zero_out (by
    intro k hk; rw [shell2_e_completeness eBasisE2b e2b_real e2b_div k hk]
    rw [h2_ba, hE2b_s2,
        show modeInner shell2Modes eBasisE2b eBasisO2a = 0 from modeInner_even_odd_zero shell2Modes e2bInt o2aInt,
        show modeInner shell2Modes eBasisE2b eBasisO2b = 0 from modeInner_even_odd_zero shell2Modes e2bInt o2bInt]
    simp only [show (0 : Rat) / 24 = 0 by grind, show (8 : Rat) / 8 = 1 by grind, show (0 : Rat) / 48 = 0 by grind, show (0 : Rat) / 16 = 0 by grind, c3Scale_one_e, c3Scale_zero_left_e, c3Add_zero_left_e, c3Add_zero_right_e])
  have hf_o2a := projField_e_fix_of_shell shell2Modes eBasisO2a hcl2 eBasisO2a_zero_out (by
    intro k hk; rw [shell2_e_completeness eBasisO2a o2a_real o2a_div k hk]
    rw [show modeInner shell2Modes eBasisO2a eBasisE2a = 0 from modeInner_odd_even_zero shell2Modes o2aInt e2aInt,
        show modeInner shell2Modes eBasisO2a eBasisE2b = 0 from modeInner_odd_even_zero shell2Modes o2aInt e2bInt,
        hO2a_s2, s2_o2a_o2b_orth]
    simp only [show (0 : Rat) / 24 = 0 by grind, show (0 : Rat) / 8 = 0 by grind, show (48 : Rat) / 48 = 1 by grind, show (0 : Rat) / 16 = 0 by grind, c3Scale_one_e, c3Scale_zero_left_e, c3Add_zero_left_e, c3Add_zero_right_e])
  have hf_o2b := projField_e_fix_of_shell shell2Modes eBasisO2b hcl2 eBasisO2b_zero_out (by
    intro k hk; rw [shell2_e_completeness eBasisO2b o2b_real o2b_div k hk]
    rw [show modeInner shell2Modes eBasisO2b eBasisE2a = 0 from modeInner_odd_even_zero shell2Modes o2bInt e2aInt,
        show modeInner shell2Modes eBasisO2b eBasisE2b = 0 from modeInner_odd_even_zero shell2Modes o2bInt e2bInt,
        h2_oba, hO2b_s2]
    simp only [show (0 : Rat) / 24 = 0 by grind, show (0 : Rat) / 8 = 0 by grind, show (0 : Rat) / 48 = 0 by grind, show (16 : Rat) / 16 = 1 by grind, c3Scale_one_e, c3Scale_zero_left_e, c3Add_zero_left_e])
  have hf_e3a := projField_e_fix_of_shell shell3Modes eBasisE3a hcl3 eBasisE3a_zero_out (by
    intro k hk; rw [shell3_e_completeness eBasisE3a e3a_real k hk]
    rw [hE3a_s3, s3_e3a_e3b_orth,
        show modeInner shell3Modes eBasisE3a eBasisO3a = 0 from modeInner_even_odd_zero shell3Modes e3aInt o3aInt,
        show modeInner shell3Modes eBasisE3a eBasisO3b = 0 from modeInner_even_odd_zero shell3Modes e3aInt o3bInt]
    simp only [show (48 : Rat) / 48 = 1 by grind, show (0 : Rat) / 16 = 0 by grind, show (0 : Rat) / 48 = 0 by grind, c3Scale_one_e, c3Scale_zero_left_e, c3Add_zero_right_e])
  have hf_e3b := projField_e_fix_of_shell shell3Modes eBasisE3b hcl3 eBasisE3b_zero_out (by
    intro k hk; rw [shell3_e_completeness eBasisE3b e3b_real k hk]
    rw [h3_ba, hE3b_s3,
        show modeInner shell3Modes eBasisE3b eBasisO3a = 0 from modeInner_even_odd_zero shell3Modes e3bInt o3aInt,
        show modeInner shell3Modes eBasisE3b eBasisO3b = 0 from modeInner_even_odd_zero shell3Modes e3bInt o3bInt]
    simp only [show (0 : Rat) / 48 = 0 by grind, show (16 : Rat) / 16 = 1 by grind, show (0 : Rat) / 16 = 0 by grind, c3Scale_one_e, c3Scale_zero_left_e, c3Add_zero_left_e, c3Add_zero_right_e])
  have hf_o3a := projField_e_fix_of_shell shell3Modes eBasisO3a hcl3 eBasisO3a_zero_out (by
    intro k hk; rw [shell3_e_completeness eBasisO3a o3a_real k hk]
    rw [show modeInner shell3Modes eBasisO3a eBasisE3a = 0 from modeInner_odd_even_zero shell3Modes o3aInt e3aInt,
        show modeInner shell3Modes eBasisO3a eBasisE3b = 0 from modeInner_odd_even_zero shell3Modes o3aInt e3bInt,
        hO3a_s3, s3_o3a_o3b_orth]
    simp only [show (0 : Rat) / 48 = 0 by grind, show (0 : Rat) / 16 = 0 by grind, show (48 : Rat) / 48 = 1 by grind, c3Scale_one_e, c3Scale_zero_left_e, c3Add_zero_left_e, c3Add_zero_right_e])
  have hf_o3b := projField_e_fix_of_shell shell3Modes eBasisO3b hcl3 eBasisO3b_zero_out (by
    intro k hk; rw [shell3_e_completeness eBasisO3b o3b_real k hk]
    rw [show modeInner shell3Modes eBasisO3b eBasisE3a = 0 from modeInner_odd_even_zero shell3Modes o3bInt e3aInt,
        show modeInner shell3Modes eBasisO3b eBasisE3b = 0 from modeInner_odd_even_zero shell3Modes o3bInt e3bInt,
        h3_oba, hO3b_s3]
    simp only [show (0 : Rat) / 48 = 0 by grind, show (0 : Rat) / 16 = 0 by grind, show (16 : Rat) / 16 = 1 by grind, c3Scale_one_e, c3Scale_zero_left_e, c3Add_zero_left_e])
  have hD_s2 : ∀ (b : KVec → C3), (∀ k, k ∉ shell2Modes → b k = c3Zero) →
      modeDiss shell123Modes b = 2 * modeEnergy shell2Modes b := by
    intro b hbout
    change modeDissInner shell123Modes b b = 2 * modeInner shell2Modes b b
    simp only [shell123Modes, modeDissInner_append_e]
    rw [modeDissInner_eq_zero_left_e shell1Modes b b (fun k hk => hbout k (shell2_disj_s1 k hk)),
        modeDissInner_eq_zero_left_e shell3Modes b b (fun k hk => hbout k (shell2_disj_s3 k hk)),
        modeDissInner_const_kNormSq shell2Modes 2 shell2_kNormSq_eq]
    grind
  have hD_s3 : ∀ (b : KVec → C3), (∀ k, k ∉ shell3Modes → b k = c3Zero) →
      modeDiss shell123Modes b = 3 * modeEnergy shell3Modes b := by
    intro b hbout
    change modeDissInner shell123Modes b b = 3 * modeInner shell3Modes b b
    simp only [shell123Modes, modeDissInner_append_e]
    rw [modeDissInner_eq_zero_left_e shell1Modes b b (fun k hk => hbout k (shell3_disj_s1 k hk)),
        modeDissInner_eq_zero_left_e shell2Modes b b (fun k hk => hbout k (shell3_disj_s2 k hk)),
        modeDissInner_const_kNormSq shell3Modes 3 shell3_kNormSq_eq]
    grind
  have hDI_s2 : ∀ (b c : KVec → C3), (∀ k, k ∉ shell2Modes → b k = c3Zero) →
      modeDissInner shell123Modes b c = 2 * modeInner shell2Modes b c := by
    intro b c hbout
    simp only [shell123Modes, modeDissInner_append_e]
    rw [modeDissInner_eq_zero_left_e shell1Modes b c (fun k hk => hbout k (shell2_disj_s1 k hk)),
        modeDissInner_eq_zero_left_e shell3Modes b c (fun k hk => hbout k (shell2_disj_s3 k hk)),
        modeDissInner_const_kNormSq shell2Modes 2 shell2_kNormSq_eq]
    grind
  have hDI_s3 : ∀ (b c : KVec → C3), (∀ k, k ∉ shell3Modes → b k = c3Zero) →
      modeDissInner shell123Modes b c = 3 * modeInner shell3Modes b c := by
    intro b c hbout
    simp only [shell123Modes, modeDissInner_append_e]
    rw [modeDissInner_eq_zero_left_e shell1Modes b c (fun k hk => hbout k (shell3_disj_s1 k hk)),
        modeDissInner_eq_zero_left_e shell2Modes b c (fun k hk => hbout k (shell3_disj_s2 k hk)),
        modeDissInner_const_kNormSq shell3Modes 3 shell3_kNormSq_eq]
    grind
  refine ⟨fun k hk k' hk' => shell1_partialMatE_decomp k k' hk hk',
          fun k hk k' hk' => shell2_partialMatE_decomp k k' hk hk',
          fun k hk k' hk' => shell3_partialMatE_decomp k k' hk hk',
          ⟨e2a_div, e2b_div, o2a_div, o2b_div, e3a_div, e3b_div, o3a_div, o3b_div⟩,
          ⟨e2a_real, e2b_real, o2a_real, o2b_real, e3a_real, e3b_real, o3a_real, o3b_real⟩,
          ⟨hf_e2a, hf_e2b, hf_o2a, hf_o2b, hf_e3a, hf_e3b, hf_o3a, hf_o3b⟩,
          ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change modeInner shell123Modes _ _ = 24; rw [s2_basis_zero_outside eBasisE2a eBasisE2a_zero_out, hE2a_s2]
    · rw [hD_s2 eBasisE2a eBasisE2a_zero_out, s2_e2a_E]; grind
    · change modeInner shell123Modes _ _ = 8; rw [s2_basis_zero_outside eBasisE2b eBasisE2b_zero_out, hE2b_s2]
    · rw [hD_s2 eBasisE2b eBasisE2b_zero_out, s2_e2b_E]; grind
    · change modeInner shell123Modes _ _ = 48; rw [s2_basis_zero_outside eBasisO2a eBasisO2a_zero_out, hO2a_s2]
    · rw [hD_s2 eBasisO2a eBasisO2a_zero_out, s2_o2a_E]; grind
    · change modeInner shell123Modes _ _ = 16; rw [s2_basis_zero_outside eBasisO2b eBasisO2b_zero_out, hO2b_s2]
    · rw [hD_s2 eBasisO2b eBasisO2b_zero_out, s2_o2b_E]; grind
    · change modeInner shell123Modes _ _ = 48; rw [s3_basis_zero_outside eBasisE3a eBasisE3a_zero_out, hE3a_s3]
    · rw [hD_s3 eBasisE3a eBasisE3a_zero_out, s3_e3a_E]; grind
    · change modeInner shell123Modes _ _ = 16; rw [s3_basis_zero_outside eBasisE3b eBasisE3b_zero_out, hE3b_s3]
    · rw [hD_s3 eBasisE3b eBasisE3b_zero_out, s3_e3b_E]; grind
    · change modeInner shell123Modes _ _ = 48; rw [s3_basis_zero_outside eBasisO3a eBasisO3a_zero_out, hO3a_s3]
    · rw [hD_s3 eBasisO3a eBasisO3a_zero_out, s3_o3a_E]; grind
    · change modeInner shell123Modes _ _ = 16; rw [s3_basis_zero_outside eBasisO3b eBasisO3b_zero_out, hO3b_s3]
    · rw [hD_s3 eBasisO3b eBasisO3b_zero_out, s3_o3b_E]; grind
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [s2_basis_zero_outside eBasisE2b eBasisE2b_zero_out, s2_e2a_e2b_orth]
    · rw [s2_basis_zero_outside eBasisO2a eBasisO2a_zero_out]; exact modeInner_even_odd_zero shell2Modes e2aInt o2aInt
    · rw [s2_basis_zero_outside eBasisO2b eBasisO2b_zero_out]; exact modeInner_even_odd_zero shell2Modes e2aInt o2bInt
    · rw [s2_basis_zero_outside eBasisO2a eBasisO2a_zero_out]; exact modeInner_even_odd_zero shell2Modes e2bInt o2aInt
    · rw [s2_basis_zero_outside eBasisO2b eBasisO2b_zero_out]; exact modeInner_even_odd_zero shell2Modes e2bInt o2bInt
    · rw [s2_basis_zero_outside eBasisO2b eBasisO2b_zero_out, s2_o2a_o2b_orth]
    · rw [s3_basis_zero_outside eBasisE3b eBasisE3b_zero_out, s3_e3a_e3b_orth]
    · rw [s3_basis_zero_outside eBasisO3a eBasisO3a_zero_out]; exact modeInner_even_odd_zero shell3Modes e3aInt o3aInt
    · rw [s3_basis_zero_outside eBasisO3b eBasisO3b_zero_out]; exact modeInner_even_odd_zero shell3Modes e3aInt o3bInt
    · rw [s3_basis_zero_outside eBasisO3a eBasisO3a_zero_out]; exact modeInner_even_odd_zero shell3Modes e3bInt o3aInt
    · rw [s3_basis_zero_outside eBasisO3b eBasisO3b_zero_out]; exact modeInner_even_odd_zero shell3Modes e3bInt o3bInt
    · rw [s3_basis_zero_outside eBasisO3b eBasisO3b_zero_out, s3_o3a_o3b_orth]
    · rw [hDI_s2 _ _ eBasisE2a_zero_out, s2_e2a_e2b_orth]; grind
    · rw [hDI_s2 _ _ eBasisO2a_zero_out, s2_o2a_o2b_orth]; grind
    · rw [hDI_s3 _ _ eBasisE3a_zero_out, s3_e3a_e3b_orth]; grind
    · rw [hDI_s3 _ _ eBasisO3a_zero_out, s3_o3a_o3b_orth]; grind
    · exact s2_s3_inner_zero _ _ eBasisE2a_zero_out eBasisE3a_zero_out
    · exact s2_s3_diss_zero _ _ eBasisE2a_zero_out eBasisE3a_zero_out

/-- (2) Complete 8-dimensional `E` (`ρ = 2`) real solenoidal decomposition on
    `shell123Modes`: for every real solenoidal Fourier field `u : KVec → C3` and
    every `k ∈ shell123Modes`, `projField 2 u k = eLinComb u k`. -/
theorem abc_o24_shell123_e_real_solenoidal_completeness (u : KVec → C3)
    (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    ∀ k ∈ shell123Modes,
      projField ⟨2, by decide⟩ u k = eLinComb u k := by
  intro k hk
  simp only [shell123Modes, List.mem_append] at hk
  rcases hk with (h1 | h2) | h3
  · rw [shell1_e_solenoidal_vanishes u hDiv k h1]
    simp only [eLinComb,
      eBasisE2a_zero_out k (shell2_disj_s1 k h1), eBasisE2b_zero_out k (shell2_disj_s1 k h1),
      eBasisO2a_zero_out k (shell2_disj_s1 k h1), eBasisO2b_zero_out k (shell2_disj_s1 k h1),
      eBasisE3a_zero_out k (shell3_disj_s1 k h1), eBasisE3b_zero_out k (shell3_disj_s1 k h1),
      eBasisO3a_zero_out k (shell3_disj_s1 k h1), eBasisO3b_zero_out k (shell3_disj_s1 k h1),
      c3Scale_zero_vec_e, c3Add_zero_left_e]
  · rw [shell2_e_completeness u hReal hDiv k h2]
    simp only [eLinComb,
      eBasisE3a_zero_out k (shell3_disj_s2 k h2), eBasisE3b_zero_out k (shell3_disj_s2 k h2),
      eBasisO3a_zero_out k (shell3_disj_s2 k h2), eBasisO3b_zero_out k (shell3_disj_s2 k h2),
      c3Scale_zero_vec_e, c3Add_zero_right_e,
      eCoordE2a, eCoordE2b, eCoordO2a, eCoordO2b,
      s2_basis_zero_outside _ eBasisE2a_zero_out u,
      s2_basis_zero_outside _ eBasisE2b_zero_out u,
      s2_basis_zero_outside _ eBasisO2a_zero_out u,
      s2_basis_zero_outside _ eBasisO2b_zero_out u]
  · rw [shell3_e_completeness u hReal k h3]
    simp only [eLinComb,
      eBasisE2a_zero_out k (shell2_disj_s3 k h3), eBasisE2b_zero_out k (shell2_disj_s3 k h3),
      eBasisO2a_zero_out k (shell2_disj_s3 k h3), eBasisO2b_zero_out k (shell2_disj_s3 k h3),
      c3Scale_zero_vec_e, c3Add_zero_left_e,
      eCoordE3a, eCoordE3b, eCoordO3a, eCoordO3b,
      s3_basis_zero_outside _ eBasisE3a_zero_out u,
      s3_basis_zero_outside _ eBasisE3b_zero_out u,
      s3_basis_zero_outside _ eBasisO3a_zero_out u,
      s3_basis_zero_outside _ eBasisO3b_zero_out u]

/-- (3) Exact coordinate Parseval identities for `projField 2 u` on `shell123Modes`
    and exact per-shell Poincaré bounds (`0` on shell 1, `D = 2E` on shell 2,
    `D = 3E` on shell 3, and `2E ≤ D ≤ 3E` on `shell123Modes`). -/
theorem abc_o24_shell123_e_exact_parseval (u : KVec → C3)
    (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    let c1 := eCoordE2a u; let c2 := eCoordE2b u
    let c3 := eCoordO2a u; let c4 := eCoordO2b u
    let c5 := eCoordE3a u; let c6 := eCoordE3b u
    let c7 := eCoordO3a u; let c8 := eCoordO3b u
    (modeEnergy shell123Modes (projField ⟨2, by decide⟩ u) =
      24 * c1 * c1 + 8 * c2 * c2 + 48 * c3 * c3 + 16 * c4 * c4 +
      48 * c5 * c5 + 16 * c6 * c6 + 48 * c7 * c7 + 16 * c8 * c8) ∧
    (modeDiss shell123Modes (projField ⟨2, by decide⟩ u) =
      48 * c1 * c1 + 16 * c2 * c2 + 96 * c3 * c3 + 32 * c4 * c4 +
      144 * c5 * c5 + 48 * c6 * c6 + 144 * c7 * c7 + 48 * c8 * c8) ∧
    (modeEnergy shell1Modes (projField ⟨2, by decide⟩ u) = 0 ∧
     modeDiss shell1Modes (projField ⟨2, by decide⟩ u) = 0) ∧
    (modeDiss shell2Modes (projField ⟨2, by decide⟩ u) =
       2 * modeEnergy shell2Modes (projField ⟨2, by decide⟩ u)) ∧
    (modeDiss shell3Modes (projField ⟨2, by decide⟩ u) =
       3 * modeEnergy shell3Modes (projField ⟨2, by decide⟩ u)) ∧
    (2 * modeEnergy shell123Modes (projField ⟨2, by decide⟩ u) ≤
       modeDiss shell123Modes (projField ⟨2, by decide⟩ u) ∧
     modeDiss shell123Modes (projField ⟨2, by decide⟩ u) ≤
       3 * modeEnergy shell123Modes (projField ⟨2, by decide⟩ u)) := by
  have hs1_eq := shell1_e_solenoidal_vanishes u hDiv
  have hs2_eq := shell2_e_completeness u hReal hDiv
  have hs3_eq := shell3_e_completeness u hReal
  have hE1 : modeEnergy shell1Modes (projField ⟨2, by decide⟩ u) = 0 := by
    change modeInner shell1Modes _ _ = 0
    exact modeInner_eq_zero_left_e shell1Modes _ _ hs1_eq
  have hD1 : modeDiss shell1Modes (projField ⟨2, by decide⟩ u) = 0 := by
    change modeDissInner shell1Modes _ _ = 0
    exact modeDissInner_eq_zero_left_e shell1Modes _ _ hs1_eq
  have hE2 : modeEnergy shell2Modes (projField ⟨2, by decide⟩ u) =
      24 * eCoordE2a u * eCoordE2a u + 8 * eCoordE2b u * eCoordE2b u +
      48 * eCoordO2a u * eCoordO2a u + 16 * eCoordO2b u * eCoordO2b u := by
    rw [modeEnergy_congr_e shell2Modes _ _ hs2_eq, modeEnergy_lincomb4]
    rw [s2_e2a_E, s2_e2b_E, s2_o2a_E, s2_o2b_E,
        s2_e2a_e2b_orth, s2_o2a_o2b_orth,
        show modeInner shell2Modes eBasisE2a eBasisO2a = 0 from modeInner_even_odd_zero shell2Modes e2aInt o2aInt,
        show modeInner shell2Modes eBasisE2a eBasisO2b = 0 from modeInner_even_odd_zero shell2Modes e2aInt o2bInt,
        show modeInner shell2Modes eBasisE2b eBasisO2a = 0 from modeInner_even_odd_zero shell2Modes e2bInt o2aInt,
        show modeInner shell2Modes eBasisE2b eBasisO2b = 0 from modeInner_even_odd_zero shell2Modes e2bInt o2bInt]
    simp only [eCoordE2a, eCoordE2b, eCoordO2a, eCoordO2b,
      s2_basis_zero_outside _ eBasisE2a_zero_out u,
      s2_basis_zero_outside _ eBasisE2b_zero_out u,
      s2_basis_zero_outside _ eBasisO2a_zero_out u,
      s2_basis_zero_outside _ eBasisO2b_zero_out u]
    grind
  have hE3 : modeEnergy shell3Modes (projField ⟨2, by decide⟩ u) =
      48 * eCoordE3a u * eCoordE3a u + 16 * eCoordE3b u * eCoordE3b u +
      48 * eCoordO3a u * eCoordO3a u + 16 * eCoordO3b u * eCoordO3b u := by
    rw [modeEnergy_congr_e shell3Modes _ _ hs3_eq, modeEnergy_lincomb4]
    rw [s3_e3a_E, s3_e3b_E, s3_o3a_E, s3_o3b_E,
        s3_e3a_e3b_orth, s3_o3a_o3b_orth,
        show modeInner shell3Modes eBasisE3a eBasisO3a = 0 from modeInner_even_odd_zero shell3Modes e3aInt o3aInt,
        show modeInner shell3Modes eBasisE3a eBasisO3b = 0 from modeInner_even_odd_zero shell3Modes e3aInt o3bInt,
        show modeInner shell3Modes eBasisE3b eBasisO3a = 0 from modeInner_even_odd_zero shell3Modes e3bInt o3aInt,
        show modeInner shell3Modes eBasisE3b eBasisO3b = 0 from modeInner_even_odd_zero shell3Modes e3bInt o3bInt]
    simp only [eCoordE3a, eCoordE3b, eCoordO3a, eCoordO3b,
      s3_basis_zero_outside _ eBasisE3a_zero_out u,
      s3_basis_zero_outside _ eBasisE3b_zero_out u,
      s3_basis_zero_outside _ eBasisO3a_zero_out u,
      s3_basis_zero_outside _ eBasisO3b_zero_out u]
    grind
  have hD2 : modeDiss shell2Modes (projField ⟨2, by decide⟩ u) =
      2 * modeEnergy shell2Modes (projField ⟨2, by decide⟩ u) := by
    change modeDissInner shell2Modes _ _ = 2 * modeInner shell2Modes _ _
    exact modeDissInner_const_kNormSq shell2Modes 2 shell2_kNormSq_eq _ _
  have hD3 : modeDiss shell3Modes (projField ⟨2, by decide⟩ u) =
      3 * modeEnergy shell3Modes (projField ⟨2, by decide⟩ u) := by
    change modeDissInner shell3Modes _ _ = 3 * modeInner shell3Modes _ _
    exact modeDissInner_const_kNormSq shell3Modes 3 shell3_kNormSq_eq _ _
  have hE123 : modeEnergy shell123Modes (projField ⟨2, by decide⟩ u) =
      modeEnergy shell1Modes (projField ⟨2, by decide⟩ u) +
      modeEnergy shell2Modes (projField ⟨2, by decide⟩ u) +
      modeEnergy shell3Modes (projField ⟨2, by decide⟩ u) := by
    change modeInner (shell1Modes ++ shell2Modes ++ shell3Modes) _ _ = _
    simp only [modeInner_append_e]; rfl
  have hD123 : modeDiss shell123Modes (projField ⟨2, by decide⟩ u) =
      modeDiss shell1Modes (projField ⟨2, by decide⟩ u) +
      modeDiss shell2Modes (projField ⟨2, by decide⟩ u) +
      modeDiss shell3Modes (projField ⟨2, by decide⟩ u) := by
    change modeDissInner (shell1Modes ++ shell2Modes ++ shell3Modes) _ _ = _
    simp only [modeDissInner_append_e]; rfl
  have hE2_nonneg : (0 : Rat) ≤ modeEnergy shell2Modes (projField ⟨2, by decide⟩ u) := by
    rw [hE2]
    have s1 := rat_sq_nonneg_e (eCoordE2a u)
    have s2 := rat_sq_nonneg_e (eCoordE2b u)
    have s3 := rat_sq_nonneg_e (eCoordO2a u)
    have s4 := rat_sq_nonneg_e (eCoordO2b u)
    grind
  have hE3_nonneg : (0 : Rat) ≤ modeEnergy shell3Modes (projField ⟨2, by decide⟩ u) := by
    rw [hE3]
    have s5 := rat_sq_nonneg_e (eCoordE3a u)
    have s6 := rat_sq_nonneg_e (eCoordE3b u)
    have s7 := rat_sq_nonneg_e (eCoordO3a u)
    have s8 := rat_sq_nonneg_e (eCoordO3b u)
    grind
  refine ⟨?_, ?_, ⟨hE1, hD1⟩, hD2, hD3, ?_, ?_⟩
  · rw [hE123, hE1, hE2, hE3]; grind
  · rw [hD123, hD1, hD2, hD3, hE2, hE3]; grind
  · rw [hE123, hD123, hE1, hD1, hD2, hD3]; grind
  · rw [hE123, hD123, hE1, hD1, hD2, hD3]; grind

/-- (4) Combined `A1 ⊕ A2 ⊕ E` end-to-end bridge on `shell123Modes` pairing the
    complete `A1` (`0D`), `A2` (`2D`), and `E` (`8D`) real solenoidal
    decompositions with Part XXXII's uniqueness and discrete Gronwall decay
    theorems for `ν > mu22` (`Re < 1.616185`). -/
theorem abc_o24_shell123_a1_a2_e_combined_end_to_end_Re_lt_1616185
    (g : Fin 24) (k : KVec) (w : C3)
    (ρ σ : Fin 5)
    (v : KVec → C3) (nu : Rat)
    (c : O24ProjectedCert shell123Modes v)
    (hnu : mu22 < nu)
    (hRealV : ∀ q, v (kNeg q) = (v q).conj)
    (hDivAll : ∀ q, kDotC3 q (v q) = CRat.zero)
    (hSteady : nu * fourierDiss shell123Modes v +
      (trilinearAdvection shell123Modes v v v).re -
      c.B_S.eval v v ≤ 0)
    (vseq : Nat → KVec → C3) (dt : Rat)
    (cseq : ∀ n, O24ProjectedCert shell123Modes (vseq n))
    (hdt : (0 : Rat) < dt)
    (hRealSeq : ∀ n q, vseq n (kNeg q) = (vseq n q).conj)
    (hDivSeq : ∀ n, ∀ q ∈ shell123Modes, kDotC3 q (vseq n q) = CRat.zero)
    (hbal : ∀ n : Nat,
      fourierEnergy shell123Modes (vseq (n + 1)) - fourierEnergy shell123Modes (vseq n) ≤
        -2 * dt * (nu * fourierDiss shell123Modes (vseq (n + 1)) +
          (trilinearAdvection shell123Modes (vseq (n + 1)) (vseq (n + 1)) (vseq (n + 1))).re -
          (cseq (n + 1)).B_S.eval (vseq (n + 1)) (vseq (n + 1)))) :
    let rate : Rat := 2 * (nu - mu22)
    (∀ q ∈ shell123Modes,
      c3Add (c3Add (projField ⟨0, by decide⟩ v q) (projField ⟨1, by decide⟩ v q))
            (projField ⟨2, by decide⟩ v q) =
      c3Add (c3Add (c3Scale (a2Coord1 v) (a2Basis q))
                   (c3Scale (a2Coord2 v) (a2BasisOdd q)))
            (eLinComb v q)) ∧
    (modeEnergy shell123Modes (projField ⟨2, by decide⟩ v) =
      24 * eCoordE2a v * eCoordE2a v + 8 * eCoordE2b v * eCoordE2b v +
      48 * eCoordO2a v * eCoordO2a v + 16 * eCoordO2b v * eCoordO2b v +
      48 * eCoordE3a v * eCoordE3a v + 16 * eCoordE3b v * eCoordE3b v +
      48 * eCoordO3a v * eCoordO3a v + 16 * eCoordO3b v * eCoordO3b v ∧
     modeDiss shell123Modes (projField ⟨2, by decide⟩ v) =
      48 * eCoordE2a v * eCoordE2a v + 16 * eCoordE2b v * eCoordE2b v +
      96 * eCoordO2a v * eCoordO2a v + 32 * eCoordO2b v * eCoordO2b v +
      144 * eCoordE3a v * eCoordE3a v + 48 * eCoordE3b v * eCoordE3b v +
      144 * eCoordO3a v * eCoordO3a v + 48 * eCoordO3b v * eCoordO3b v) ∧
    (modeEnergy shell123Modes (projField ⟨0, by decide⟩ v) = 0 ∧
     modeDiss shell123Modes (projField ⟨0, by decide⟩ v) = 0) ∧
    ((nu - mu22) * fourierEnergy shell123Modes v ≤
       nu * fourierDiss shell123Modes v - c.B_S.eval v v ∧
     trilinearAdvection shell123Modes v v v = CRat.zero ∧
     fourierDiss shell123Modes v = 0 ∧
     fourierEnergy shell123Modes v = 0) ∧
    ((0 : Rat) < rate ∧
     ∀ n : Nat, (1 + rate * dt) ^ n * fourierEnergy shell123Modes (vseq n) ≤
       fourierEnergy shell123Modes (vseq 0)) := by
  have he := abc_o24_shell123_e_real_solenoidal_completeness v hRealV hDivAll
  have hpe := abc_o24_shell123_e_exact_parseval v hRealV hDivAll
  have h32 := abc_o24_shell123_a1_a2_combined_end_to_end_Re_lt_1616185
    g k w ρ σ v nu c hnu hRealV hDivAll hSteady
    vseq dt cseq hdt hRealSeq hDivSeq hbal
  have hsum_eq : ∀ q ∈ shell123Modes,
      c3Add (c3Add (projField ⟨0, by decide⟩ v q) (projField ⟨1, by decide⟩ v q))
            (projField ⟨2, by decide⟩ v q) =
      c3Add (c3Add (c3Scale (a2Coord1 v) (a2Basis q))
                   (c3Scale (a2Coord2 v) (a2BasisOdd q)))
            (eLinComb v q) := by
    intro q hq
    rw [h32.1 q hq, he q hq]
  exact ⟨hsum_eq, ⟨hpe.1, hpe.2.1⟩, h32.2.2.1, h32.2.2.2.1, h32.2.2.2.2⟩

end M6Part33O24ConcreteEIrrepShell123

-- Axiom audits for all 4 public theorems in Part XXXIII
#print axioms M6Part33O24ConcreteEIrrepShell123.abc_o24_e_shell123_exact_basis_and_orthogonality
#print axioms M6Part33O24ConcreteEIrrepShell123.abc_o24_shell123_e_real_solenoidal_completeness
#print axioms M6Part33O24ConcreteEIrrepShell123.abc_o24_shell123_e_exact_parseval
#print axioms M6Part33O24ConcreteEIrrepShell123.abc_o24_shell123_a1_a2_e_combined_end_to_end_Re_lt_1616185

-- =============================================================================
-- Part XXXIV: Concrete O24 T1 (ρ = 3) Irrep Basis, Orthogonality, Completeness,
-- and Exact Coordinate Parseval on shell123Modes (24D = 6 + 12 + 6)
-- =============================================================================

namespace M6Part34O24ConcreteT1IrrepShell123

open NS.SerrinSOSCertC
open NS.SerrinSOSCertC.M6Part23FourierEnergyBridge
open M6Part25O24ParsevalProjection
open M6Part26O24ConcreteLatticeAction
open M6Part27O24ConcreteProjectorAverage
open M6Part28O24ConcreteParsevalAndA2
open M6Part29O24ConcreteShells123
open M6Part30O24ConcreteA2BasisExtraction
open M6Part31O24ConcreteA2Shell2Completeness
open M6Part32O24ConcreteA1BasisAndCompleteness
open M6Part33O24ConcreteEIrrepShell123

/-- Integer character value `χ_{T1}(g) ∈ {-1, 0, 1, 3}` for irrep `T1` (`ρ = 3`). -/
def chiT1Int (g : Fin 24) : Int :=
  match (classOf24 g).val with
  | 0 => 3
  | 1 => 0
  | 2 => -1
  | 3 => 1
  | _ => -1

/-- Partial `T1` (`ρ = 3`, `χ_{T1} = (3, 0, -1, 1, -1)`) projector matrix
    `∑_{g ∈ O24, g⁻¹ k = k'} χ_{T1}(g) R_g`. -/
def partialMatT1 (k k' : KVec) : Mat3 :=
  allFin24.foldr
    (fun g acc =>
      if actK (inv24 g) k == k' then
        matAdd (matScaleInt (chiT1Int g) (o24Mat g)) acc
      else acc)
    zeroMat3

-- -----------------------------------------------------------------------------
-- Compact Fin 3 integer vector & basis-family definitions (24 basis vectors)
-- Shell 1: 6D (3 even + 3 odd)
-- Shell 2: 12D (6 even + 6 odd)
-- Shell 3: 6D (3 even + 3 odd)
-- -----------------------------------------------------------------------------

/-- Coordinate projection `k_j` for `j : Fin 3`. -/
def kComp (j : Fin 3) (k : KVec) : Int :=
  match j.val with
  | 0 => k.1
  | 1 => k.2.1
  | _ => k.2.2

/-- Standard basis vector `e_j ∈ ℤ³` for `j : Fin 3`. -/
def eVec (j : Fin 3) : KVec :=
  match j.val with
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | _ => (0, 0, 1)

/-- Cross product `k × e_j ∈ ℤ³` for `j : Fin 3`. -/
def crossKEj (k : KVec) (j : Fin 3) : KVec :=
  match j.val with
  | 0 => (0, k.2.2, -k.2.1)
  | 1 => (-k.2.2, 0, k.1)
  | _ => (k.2.1, -k.1, 0)

/-- Integer dot product `a · b`. -/
def kDotInt (a b : KVec) : Int :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- Shell-1 even `T1` basis family `t1E1Int j` (`|·|² = 4`, `D = 4`). -/
def t1E1Int (j : Fin 3) (k : KVec) : KVec :=
  if k ∈ shell1Modes && kComp j k == 0 then eVec j else (0, 0, 0)

/-- Shell-1 odd `T1` basis family `t1O1Int j` (`|·|² = 4`, `D = 4`). -/
def t1O1Int (j : Fin 3) (k : KVec) : KVec :=
  if k ∈ shell1Modes then crossKEj k j else (0, 0, 0)

/-- Shell-2 even `T1` basis family `t1E2aInt j` (`|·|² = 4`, `D = 8`). -/
def t1E2aInt (j : Fin 3) (k : KVec) : KVec :=
  if k ∈ shell2Modes && kComp j k == 0 then eVec j else (0, 0, 0)

/-- Shell-2 even `T1` basis family `t1E2bInt j` (`|·|² = 16`, `D = 32`). -/
def t1E2bInt (j : Fin 3) (k : KVec) : KVec :=
  if k ∈ shell2Modes && kComp j k != 0 then
    let c := kComp j k
    let e := eVec j
    (c * k.1 - 2 * e.1, c * k.2.1 - 2 * e.2.1, c * k.2.2 - 2 * e.2.2)
  else (0, 0, 0)

/-- Shell-2 odd `T1` basis family `t1O2aInt j` (`|·|² = 8`, `D = 16`). -/
def t1O2aInt (j : Fin 3) (k : KVec) : KVec :=
  if k ∈ shell2Modes && kComp j k != 0 then crossKEj k j else (0, 0, 0)

/-- Shell-2 odd `T1` basis family `t1O2bInt j` (`|·|² = 8`, `D = 16`). -/
def t1O2bInt (j : Fin 3) (k : KVec) : KVec :=
  if k ∈ shell2Modes && kComp j k == 0 then crossKEj k j else (0, 0, 0)

/-- Shell-3 even `T1` basis family `t1E3Int j` (`|·|² = 48`, `D = 144`). -/
def t1E3Int (j : Fin 3) (k : KVec) : KVec :=
  if k ∈ shell3Modes then
    let c := kComp j k
    let e := eVec j
    (c * k.1 - 3 * e.1, c * k.2.1 - 3 * e.2.1, c * k.2.2 - 3 * e.2.2)
  else (0, 0, 0)

/-- Shell-3 odd `T1` basis family `t1O3Int j` (`|·|² = 16`, `D = 48`). -/
def t1O3Int (j : Fin 3) (k : KVec) : KVec :=
  if k ∈ shell3Modes then crossKEj k j else (0, 0, 0)

/-- Complex-valued real-solenoidal lifts of the 8 `Fin 3`-indexed `T1` families. -/
def t1BasisE1  (j : Fin 3) (k : KVec) : C3 := kVecToC3 (t1E1Int j k)
def t1BasisO1  (j : Fin 3) (k : KVec) : C3 := kVecToImagC3 (t1O1Int j k)
def t1BasisE2a (j : Fin 3) (k : KVec) : C3 := kVecToC3 (t1E2aInt j k)
def t1BasisE2b (j : Fin 3) (k : KVec) : C3 := kVecToC3 (t1E2bInt j k)
def t1BasisO2a (j : Fin 3) (k : KVec) : C3 := kVecToImagC3 (t1O2aInt j k)
def t1BasisO2b (j : Fin 3) (k : KVec) : C3 := kVecToImagC3 (t1O2bInt j k)
def t1BasisE3  (j : Fin 3) (k : KVec) : C3 := kVecToC3 (t1E3Int j k)
def t1BasisO3  (j : Fin 3) (k : KVec) : C3 := kVecToImagC3 (t1O3Int j k)

/-- Sum of 3 `C3` vectors over `Fin 3`. -/
def sumFin3C3 (f : Fin 3 → C3) : C3 :=
  c3Add (f ⟨0, by decide⟩) (c3Add (f ⟨1, by decide⟩) (f ⟨2, by decide⟩))

/-- Sum of 3 `Mat3` matrices over `Fin 3`. -/
def sumFin3Mat (f : Fin 3 → Mat3) : Mat3 :=
  matAdd (f ⟨0, by decide⟩) (matAdd (f ⟨1, by decide⟩) (f ⟨2, by decide⟩))

/-- Sum of 3 rationals over `Fin 3`. -/
def sumFin3Rat (f : Fin 3 → Rat) : Rat :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩

/-- Exact `T1`-basis coordinates of `u` on `shell123Modes`: `⟨u, b⟩ / E_b`. -/
def t1CoordE1  (j : Fin 3) (u : KVec → C3) : Rat := modeInner shell123Modes u (t1BasisE1 j) / 4
def t1CoordO1  (j : Fin 3) (u : KVec → C3) : Rat := modeInner shell123Modes u (t1BasisO1 j) / 4
def t1CoordE2a (j : Fin 3) (u : KVec → C3) : Rat := modeInner shell123Modes u (t1BasisE2a j) / 4
def t1CoordE2b (j : Fin 3) (u : KVec → C3) : Rat := modeInner shell123Modes u (t1BasisE2b j) / 16
def t1CoordO2a (j : Fin 3) (u : KVec → C3) : Rat := modeInner shell123Modes u (t1BasisO2a j) / 8
def t1CoordO2b (j : Fin 3) (u : KVec → C3) : Rat := modeInner shell123Modes u (t1BasisO2b j) / 8
def t1CoordE3  (j : Fin 3) (u : KVec → C3) : Rat := modeInner shell123Modes u (t1BasisE3 j) / 48
def t1CoordO3  (j : Fin 3) (u : KVec → C3) : Rat := modeInner shell123Modes u (t1BasisO3 j) / 16

/-- Shell-wise and combined `T1` linear combinations of `u`. -/
def t1LinComb1 (u : KVec → C3) (k : KVec) : C3 :=
  c3Add
    (sumFin3C3 (fun j => c3Scale (t1CoordE1 j u) (t1BasisE1 j k)))
    (sumFin3C3 (fun j => c3Scale (t1CoordO1 j u) (t1BasisO1 j k)))

def t1LinComb2 (u : KVec → C3) (k : KVec) : C3 :=
  c3Add
    (c3Add
      (sumFin3C3 (fun j => c3Scale (t1CoordE2a j u) (t1BasisE2a j k)))
      (sumFin3C3 (fun j => c3Scale (t1CoordE2b j u) (t1BasisE2b j k))))
    (c3Add
      (sumFin3C3 (fun j => c3Scale (t1CoordO2a j u) (t1BasisO2a j k)))
      (sumFin3C3 (fun j => c3Scale (t1CoordO2b j u) (t1BasisO2b j k))))

def t1LinComb3 (u : KVec → C3) (k : KVec) : C3 :=
  c3Add
    (sumFin3C3 (fun j => c3Scale (t1CoordE3 j u) (t1BasisE3 j k)))
    (sumFin3C3 (fun j => c3Scale (t1CoordO3 j u) (t1BasisO3 j k)))

def t1LinComb (u : KVec → C3) (k : KVec) : C3 :=
  c3Add (c3Add (t1LinComb1 u k) (t1LinComb2 u k)) (t1LinComb3 u k)

-- -----------------------------------------------------------------------------
-- Internal algebraic helpers
-- -----------------------------------------------------------------------------

private theorem o24Char_t1_eq_chiT1Int (g : Fin 24) :
    o24Char ⟨3, by decide⟩ (classOf24 g) = (chiT1Int g : Rat) := by
  revert g; decide

private theorem c3Add_zero_left_t1 (a : C3) : c3Add c3Zero a = a := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Add, c3Zero, CRat.add, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem c3Add_zero_right_t1 (a : C3) : c3Add a c3Zero = a := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Add, c3Zero, CRat.add, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem c3Add_comm_t1 (a b : C3) : c3Add a b = c3Add b a := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases ax; cases ay; cases az; cases bx; cases by_; cases bz
      simp only [c3Add, CRat.add]
      congr 1 <;> congr 1 <;> grind

private theorem c3Add_assoc_t1 (a b c : C3) :
    c3Add (c3Add a b) c = c3Add a (c3Add b c) := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases c with | mk cx cy cz =>
        cases ax; cases ay; cases az; cases bx; cases by_; cases bz; cases cx; cases cy; cases cz
        simp only [c3Add, CRat.add]
        congr 1 <;> congr 1 <;> grind

private theorem c3Scale_zero_left_t1 (a : C3) : c3Scale 0 a = c3Zero := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Scale, c3Zero, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem c3Scale_zero_vec_t1 (r : Rat) : c3Scale r c3Zero = c3Zero := by
  simp [c3Scale, c3Zero, CRat.zero]

private theorem c3Scale_one_t1 (a : C3) : c3Scale 1 a = a := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Scale]
    congr 1 <;> congr 1 <;> grind

private theorem c3Scale_add_left_t1 (r s : Rat) (a : C3) :
    c3Scale (r + s) a = c3Add (c3Scale r a) (c3Scale s a) := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Scale, c3Add, CRat.add]
    congr 1 <;> congr 1 <;> grind

private theorem c3Scale_add_right_t1 (r : Rat) (a b : C3) :
    c3Scale r (c3Add a b) = c3Add (c3Scale r a) (c3Scale r b) := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases ax; cases ay; cases az; cases bx; cases by_; cases bz
      simp only [c3Scale, c3Add, CRat.add]
      congr 1 <;> congr 1 <;> grind

private theorem c3Scale_mul_t1 (r s : Rat) (a : C3) :
    c3Scale r (c3Scale s a) = c3Scale (r * s) a := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Scale]
    congr 1 <;> congr 1 <;> grind

private theorem matMulC3_add_t1 (A B : Mat3) (w : C3) :
    matMulC3 (matAdd A B) w = c3Add (matMulC3 A w) (matMulC3 B w) := by
  cases w with | mk wx wy wz =>
    cases wx; cases wy; cases wz
    simp only [matMulC3, matAdd, c3Add, CRat.add]
    congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem matMulC3_scaleInt_t1 (c : Int) (A : Mat3) (w : C3) :
    matMulC3 (matScaleInt c A) w = c3Scale (c : Rat) (matMulC3 A w) := by
  cases w with | mk wx wy wz =>
    cases wx; cases wy; cases wz
    simp only [matMulC3, matScaleInt, c3Scale]
    congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem matMulC3_zero_t1 (w : C3) : matMulC3 zeroMat3 w = c3Zero := by
  cases w with | mk wx wy wz =>
    cases wx; cases wy; cases wz
    simp only [matMulC3, zeroMat3, c3Zero, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem matMulC3_outerK_zero_t1 (k k' : KVec) (w : C3)
    (h : kDotC3 k' w = CRat.zero) :
    matMulC3 (outerK k k') w = c3Zero := by
  cases w with | mk wx wy wz =>
    cases wx with | mk wxr wxi =>
    cases wy with | mk wyr wyi =>
    cases wz with | mk wzr wzi =>
    simp only [kDotC3, CRat.add, CRat.mul, CRat.zero, CRat.mk.injEq] at h
    rcases h with ⟨hre, him⟩
    simp only [matMulC3, outerK, c3Zero, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem matMulC3_outerK_eq_dot_t1 (a b : KVec) (w : C3) :
    matMulC3 (outerK a b) w =
      c3Add (c3Scale ((b.1 : Rat) * w.x.re + (b.2.1 : Rat) * w.y.re + (b.2.2 : Rat) * w.z.re)
                     (kVecToC3 a))
            (c3Scale ((b.1 : Rat) * w.x.im + (b.2.1 : Rat) * w.y.im + (b.2.2 : Rat) * w.z.im)
                     (kVecToImagC3 a)) := by
  cases w with | mk wx wy wz =>
    cases wx; cases wy; cases wz
    simp only [matMulC3, outerK, c3Add, c3Scale, kVecToC3, kVecToImagC3, CRat.add]
    congr 1 <;> congr 1 <;> grind

private theorem c3RealInner_kVecToC3_eq_t1 (w : C3) (v : KVec) :
    c3RealInner w (kVecToC3 v) =
      (v.1 : Rat) * w.x.re + (v.2.1 : Rat) * w.y.re + (v.2.2 : Rat) * w.z.re := by
  cases w with | mk wx wy wz =>
    cases wx; cases wy; cases wz
    simp only [c3RealInner, kVecToC3]
    grind

private theorem c3RealInner_kVecToImagC3_eq_t1 (w : C3) (v : KVec) :
    c3RealInner w (kVecToImagC3 v) =
      (v.1 : Rat) * w.x.im + (v.2.1 : Rat) * w.y.im + (v.2.2 : Rat) * w.z.im := by
  cases w with | mk wx wy wz =>
    cases wx; cases wy; cases wz
    simp only [c3RealInner, kVecToImagC3]
    grind

private theorem c3RealInner_kVecToC3_imag_t1 (a b : KVec) :
    c3RealInner (kVecToC3 a) (kVecToImagC3 b) = 0 := by
  simp only [c3RealInner, kVecToC3, kVecToImagC3]; grind

private theorem c3RealInner_kVecToImagC3_real_t1 (a b : KVec) :
    c3RealInner (kVecToImagC3 a) (kVecToC3 b) = 0 := by
  simp only [c3RealInner, kVecToC3, kVecToImagC3]; grind

private theorem c3RealInner_kVecToC3_kVecToC3_t1 (a b : KVec) :
    c3RealInner (kVecToC3 a) (kVecToC3 b) = (kDotInt a b : Rat) := by
  simp only [c3RealInner, kVecToC3, kDotInt]; push_cast; grind

private theorem c3RealInner_kVecToImagC3_kVecToImagC3_t1 (a b : KVec) :
    c3RealInner (kVecToImagC3 a) (kVecToImagC3 b) = (kDotInt a b : Rat) := by
  simp only [c3RealInner, kVecToImagC3, kDotInt]; push_cast; grind

private theorem kVecToC3_zero_t1 : kVecToC3 (0, 0, 0) = c3Zero := by
  simp [kVecToC3, c3Zero, CRat.zero]

private theorem kVecToImagC3_zero_t1 : kVecToImagC3 (0, 0, 0) = c3Zero := by
  simp [kVecToImagC3, c3Zero, CRat.zero]

private theorem kDotC3_kVecToC3_zero_t1 (k v : KVec)
    (h : kDotInt k v = 0) : kDotC3 k (kVecToC3 v) = CRat.zero := by
  simp only [kDotInt] at h
  simp only [kDotC3, kVecToC3, CRat.add, CRat.mul, CRat.zero, CRat.mk.injEq]
  refine ⟨?_, by grind⟩
  have hr : ((k.1 * v.1 + k.2.1 * v.2.1 + k.2.2 * v.2.2 : Int) : Rat) = 0 := by rw [h]; rfl
  push_cast at hr; grind

private theorem kDotC3_kVecToImagC3_zero_t1 (k v : KVec)
    (h : kDotInt k v = 0) : kDotC3 k (kVecToImagC3 v) = CRat.zero := by
  simp only [kDotInt] at h
  simp only [kDotC3, kVecToImagC3, CRat.add, CRat.mul, CRat.zero, CRat.mk.injEq]
  refine ⟨by grind, ?_⟩
  have hr : ((k.1 * v.1 + k.2.1 * v.2.1 + k.2.2 * v.2.2 : Int) : Rat) = 0 := by rw [h]; rfl
  push_cast at hr; grind

private theorem kVecToC3_neg_t1 (v : KVec) :
    (kVecToC3 v).conj = kVecToC3 v := by
  simp [kVecToC3, C3.conj, CRat.conj]

private theorem kVecToImagC3_neg_t1 (v : KVec) :
    kVecToImagC3 (-v.1, -v.2.1, -v.2.2) = (kVecToImagC3 v).conj := by
  simp [kVecToImagC3, C3.conj, CRat.conj]

private theorem c3Scale_foldr_c3Add_t1 (r : Rat) (modes : List KVec) (f : KVec → C3) :
    c3Scale r (modes.foldr (fun k' acc => c3Add (f k') acc) c3Zero) =
      modes.foldr (fun k' acc => c3Add (c3Scale r (f k')) acc) c3Zero := by
  induction modes with
  | nil => exact c3Scale_zero_vec_t1 r
  | cons q rest ih =>
    simp only [List.foldr_cons, c3Scale_add_right_t1, ih]

private theorem foldr_c3Add_filter_split_t1 (gs : List (Fin 24)) (u : KVec → C3)
    (k k' : KVec) :
    gs.foldr (fun g acc => c3Add (c3Scale (chiT1Int g : Rat) (actField g u k)) acc) c3Zero =
      c3Add
        (matMulC3
          (gs.foldr
            (fun g macc =>
              if actK (inv24 g) k == k' then
                matAdd (matScaleInt (chiT1Int g) (o24Mat g)) macc
              else macc)
            zeroMat3)
          (u k'))
        ((gs.filter (fun g => !(actK (inv24 g) k == k'))).foldr
          (fun g acc => c3Add (c3Scale (chiT1Int g : Rat) (actField g u k)) acc)
          c3Zero) := by
  induction gs with
  | nil =>
    simp only [List.foldr_nil, List.filter_nil, matMulC3_zero_t1, c3Add_zero_left_t1]
  | cons g rest ih =>
    simp only [List.foldr_cons, List.filter_cons]
    by_cases h : (actK (inv24 g) k == k') = true
    · have hk : actK (inv24 g) k = k' := eq_of_beq h
      rw [h]
      simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
      rw [ih, matMulC3_add_t1, matMulC3_scaleInt_t1, c3Add_assoc_t1]
      congr 1
      simp only [actField, actC3, hk]
    · have hf : (actK (inv24 g) k == k') = false := Bool.eq_false_iff.mpr h
      rw [hf]
      simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false, List.foldr_cons]
      rw [ih, ← c3Add_assoc_t1,
          c3Add_comm_t1 (c3Scale (chiT1Int g : Rat) (actField g u k)) _,
          c3Add_assoc_t1]

private theorem foldr_partialMatT1_filter_ne (gs : List (Fin 24)) (k k' q : KVec)
    (hne : q ≠ k') :
    (gs.filter (fun g => !(actK (inv24 g) k == k'))).foldr
      (fun g macc =>
        if actK (inv24 g) k == q then
          matAdd (matScaleInt (chiT1Int g) (o24Mat g)) macc
        else macc)
      zeroMat3 =
    gs.foldr
      (fun g macc =>
        if actK (inv24 g) k == q then
          matAdd (matScaleInt (chiT1Int g) (o24Mat g)) macc
        else macc)
      zeroMat3 := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.filter_cons, List.foldr_cons]
    by_cases h1 : (actK (inv24 g) k == k') = true
    · have hk1 : actK (inv24 g) k = k' := eq_of_beq h1
      have h2 : (actK (inv24 g) k == q) = false := by
        rw [hk1]; exact beq_false_of_ne (Ne.symm hne)
      rw [h1, h2]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ih]
    · have hf1 : (actK (inv24 g) k == k') = false := Bool.eq_false_iff.mpr h1
      rw [hf1]
      simp only [Bool.not_false, ite_true, List.foldr_cons, ih]

private theorem foldr_c3Add_group_by_modes_t1 (modes : List KVec) (hnd : modes.Nodup)
    (gs : List (Fin 24)) (u : KVec → C3) (k : KVec)
    (hmem : ∀ g ∈ gs, actK (inv24 g) k ∈ modes) :
    gs.foldr (fun g acc => c3Add (c3Scale (chiT1Int g : Rat) (actField g u k)) acc) c3Zero =
      modes.foldr
        (fun k' acc =>
          c3Add
            (matMulC3
              (gs.foldr
                (fun g macc =>
                  if actK (inv24 g) k == k' then
                    matAdd (matScaleInt (chiT1Int g) (o24Mat g)) macc
                  else macc)
                zeroMat3)
              (u k'))
            acc)
        c3Zero := by
  induction modes generalizing gs with
  | nil =>
    have hnil : gs = [] := by
      cases gs with
      | nil => rfl
      | cons g _ => exact absurd (hmem g (List.mem_cons_self ..)) (List.not_mem_nil)
    rw [hnil]; rfl
  | cons k' ks ih =>
    have ⟨hk'_not_in, hnd_ks⟩ := List.nodup_cons.mp hnd
    simp only [List.foldr_cons]
    rw [foldr_c3Add_filter_split_t1 gs u k k']
    congr 1
    let gs' := gs.filter (fun g => !(actK (inv24 g) k == k'))
    have hmem' : ∀ g ∈ gs', actK (inv24 g) k ∈ ks := by
      intro g hg
      have ⟨hgin, hne_b⟩ := List.mem_filter.mp hg
      have hin := hmem g hgin
      rcases List.mem_cons.mp hin with heq | hks
      · simp [heq] at hne_b
      · exact hks
    rw [ih hnd_ks gs' hmem']
    have hfold_eq :
        ∀ (qs : List KVec), (∀ q ∈ qs, q ≠ k') →
        qs.foldr
          (fun q acc =>
            c3Add
              (matMulC3
                (gs'.foldr
                  (fun g macc =>
                    if actK (inv24 g) k == q then
                      matAdd (matScaleInt (chiT1Int g) (o24Mat g)) macc
                    else macc)
                  zeroMat3)
                (u q))
              acc)
          c3Zero =
        qs.foldr
          (fun q acc =>
            c3Add
              (matMulC3
                (gs.foldr
                  (fun g macc =>
                    if actK (inv24 g) k == q then
                      matAdd (matScaleInt (chiT1Int g) (o24Mat g)) macc
                    else macc)
                  zeroMat3)
                (u q))
              acc)
          c3Zero := by
      intro qs hqs
      induction qs with
      | nil => rfl
      | cons q rest ihr =>
        simp only [List.foldr_cons]
        have hqne : q ≠ k' := hqs q (List.mem_cons_self ..)
        rw [foldr_partialMatT1_filter_ne gs k k' q hqne]
        rw [ihr (fun r hr => hqs r (List.mem_cons_of_mem q hr))]
    exact hfold_eq ks (fun q hq heq => hk'_not_in (heq ▸ hq))

private theorem projField_t1_eq_grouped (modes : List KVec) (hnd : modes.Nodup)
    (u : KVec → C3) (k : KVec)
    (hmem : ∀ g : Fin 24, actK (inv24 g) k ∈ modes) :
    projField ⟨3, by decide⟩ u k =
      c3Scale ((1 : Rat) / 8)
        (modes.foldr (fun k' acc => c3Add (matMulC3 (partialMatT1 k k') (u k')) acc) c3Zero) := by
  simp only [projField, sumFin24]
  have hd : ((o24DimFin ⟨3, by decide⟩ : Rat) / 24) = (1 : Rat) / 8 := by
    change ((3 : Rat) / 24) = (1 : Rat) / 8
    grind
  rw [hd]
  congr 1
  have hchar :
      allFin24.foldr
        (fun g acc => c3Add (c3Scale (o24Char ⟨3, by decide⟩ (classOf24 g)) (actField g u k)) acc)
        c3Zero =
      allFin24.foldr
        (fun g acc => c3Add (c3Scale (chiT1Int g : Rat) (actField g u k)) acc)
        c3Zero := by
    congr 1
    funext g acc
    rw [o24Char_t1_eq_chiT1Int g]
  rw [hchar]
  exact foldr_c3Add_group_by_modes_t1 modes hnd allFin24 u k (fun g _ => hmem g)

private theorem projField_t1_eq_grouped_scaled (modes : List KVec) (hnd : modes.Nodup)
    (s : Int) (hs : (s : Rat) ≠ 0) (u : KVec → C3) (k : KVec)
    (hmem : ∀ g : Fin 24, actK (inv24 g) k ∈ modes) :
    projField ⟨3, by decide⟩ u k =
      c3Scale ((1 : Rat) / (8 * (s : Rat)))
        (modes.foldr (fun k' acc => c3Add (matMulC3 (matScaleInt s (partialMatT1 k k')) (u k')) acc) c3Zero) := by
  rw [projField_t1_eq_grouped modes hnd u k hmem]
  have hsc :
      modes.foldr (fun k' acc => c3Add (matMulC3 (matScaleInt s (partialMatT1 k k')) (u k')) acc) c3Zero =
      c3Scale (s : Rat)
        (modes.foldr (fun k' acc => c3Add (matMulC3 (partialMatT1 k k') (u k')) acc) c3Zero) := by
    rw [c3Scale_foldr_c3Add_t1]
    congr 1; funext k' acc
    rw [matMulC3_scaleInt_t1]
  rw [hsc, c3Scale_mul_t1]
  congr 1
  have h8 : (8 : Rat) ≠ 0 := by decide
  have h8s : (8 : Rat) * (s : Rat) ≠ 0 := by
    intro h0; apply hs
    have := congrArg (fun x => (8 : Rat)⁻¹ * x) h0
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ h8, Rat.one_mul, Rat.mul_zero] at this
    exact this
  have hcancel : ∀ a b : Rat, (8 * (s : Rat)) * a = (8 * (s : Rat)) * b → a = b := by
    intro a b hab
    have := congrArg (fun x => (8 * (s : Rat))⁻¹ * x) hab
    rw [← Rat.mul_assoc (8 * (s : Rat))⁻¹ (8 * (s : Rat)) a, ← Rat.mul_assoc (8 * (s : Rat))⁻¹ (8 * (s : Rat)) b, Rat.inv_mul_cancel _ h8s, Rat.one_mul, Rat.one_mul] at this
    exact this
  apply hcancel
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
  calc (8 * (s : Rat)) * 8⁻¹
      = (s : Rat) * (8 * 8⁻¹) := by rw [Rat.mul_comm 8 (s : Rat), Rat.mul_assoc]
    _ = (s : Rat) := by rw [Rat.mul_inv_cancel _ h8, Rat.mul_one]
    _ = ((8 * (s : Rat)) * (8 * (s : Rat))⁻¹) * (s : Rat) := by rw [Rat.mul_inv_cancel _ h8s, Rat.one_mul]
    _ = (8 * (s : Rat)) * ((8 * (s : Rat))⁻¹ * (s : Rat)) := by rw [Rat.mul_assoc]

-- -----------------------------------------------------------------------------
-- Exact kernel-decided partialMatT1 decompositions on shells 1, 2, 3
-- -----------------------------------------------------------------------------

private theorem shell1_partialMatT1_decomp (k k' : KVec)
    (hk : k ∈ shell1Modes) (hk' : k' ∈ shell1Modes) :
    partialMatT1 k k' =
      matAdd
        (matAdd
          (sumFin3Mat (fun j => matScaleInt 2 (outerK (t1E1Int j k) (t1E1Int j k'))))
          (sumFin3Mat (fun j => matScaleInt 2 (outerK (t1O1Int j k) (t1O1Int j k')))))
        (matScaleInt (4 * kDotInt k k') (outerK k k')) := by
  have hall : shell1Modes.all (fun a => shell1Modes.all (fun b =>
      partialMatT1 a b ==
        matAdd
          (matAdd
            (sumFin3Mat (fun j => matScaleInt 2 (outerK (t1E1Int j a) (t1E1Int j b))))
            (sumFin3Mat (fun j => matScaleInt 2 (outerK (t1O1Int j a) (t1O1Int j b)))))
          (matScaleInt (4 * kDotInt a b) (outerK a b)))) = true := by
    decide
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp hall k hk) k' hk')

private theorem shell2_partialMatT1_decomp (k k' : KVec)
    (hk : k ∈ shell2Modes) (hk' : k' ∈ shell2Modes) :
    matScaleInt 2 (partialMatT1 k k') =
      matAdd
        (matAdd
          (matAdd
            (sumFin3Mat (fun j => matScaleInt 4 (outerK (t1E2aInt j k) (t1E2aInt j k'))))
            (sumFin3Mat (fun j => matScaleInt 1 (outerK (t1E2bInt j k) (t1E2bInt j k')))))
          (matAdd
            (sumFin3Mat (fun j => matScaleInt 2 (outerK (t1O2aInt j k) (t1O2aInt j k'))))
            (sumFin3Mat (fun j => matScaleInt 2 (outerK (t1O2bInt j k) (t1O2bInt j k'))))))
        (matScaleInt (kDotInt k k') (outerK k k')) := by
  have hall : shell2Modes.all (fun a => shell2Modes.all (fun b =>
      matScaleInt 2 (partialMatT1 a b) ==
        matAdd
          (matAdd
            (matAdd
              (sumFin3Mat (fun j => matScaleInt 4 (outerK (t1E2aInt j a) (t1E2aInt j b))))
              (sumFin3Mat (fun j => matScaleInt 1 (outerK (t1E2bInt j a) (t1E2bInt j b)))))
            (matAdd
              (sumFin3Mat (fun j => matScaleInt 2 (outerK (t1O2aInt j a) (t1O2aInt j b))))
              (sumFin3Mat (fun j => matScaleInt 2 (outerK (t1O2bInt j a) (t1O2bInt j b))))))
          (matScaleInt (kDotInt a b) (outerK a b)))) = true := by
    decide
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp hall k hk) k' hk')

private theorem shell3_partialMatT1_decomp (k k' : KVec)
    (hk : k ∈ shell3Modes) (hk' : k' ∈ shell3Modes) :
    matScaleInt 6 (partialMatT1 k k') =
      matAdd
        (matAdd
          (sumFin3Mat (fun j => matScaleInt 1 (outerK (t1E3Int j k) (t1E3Int j k'))))
          (sumFin3Mat (fun j => matScaleInt 3 (outerK (t1O3Int j k) (t1O3Int j k')))))
        (matScaleInt (2 * kDotInt k k') (outerK k k')) := by
  have hall : shell3Modes.all (fun a => shell3Modes.all (fun b =>
      matScaleInt 6 (partialMatT1 a b) ==
        matAdd
          (matAdd
            (sumFin3Mat (fun j => matScaleInt 1 (outerK (t1E3Int j a) (t1E3Int j b))))
            (sumFin3Mat (fun j => matScaleInt 3 (outerK (t1O3Int j a) (t1O3Int j b)))))
          (matScaleInt (2 * kDotInt a b) (outerK a b)))) = true := by
    decide
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp hall k hk) k' hk')

-- -----------------------------------------------------------------------------
-- Parity, divergence-free, shell-support, and vanishing odd-sum lemmas
-- -----------------------------------------------------------------------------

private theorem shell1_kNeg_iff (k : KVec) : kNeg k ∈ shell1Modes ↔ k ∈ shell1Modes := by
  constructor
  · intro h; have : kNeg (kNeg k) ∈ shell1Modes := by
      generalize kNeg k = q at h ⊢; revert q h; decide
    simpa [kNeg] using this
  · intro h; revert k h; decide

private theorem shell2_kNeg_iff (k : KVec) : kNeg k ∈ shell2Modes ↔ k ∈ shell2Modes := by
  constructor
  · intro h; have : kNeg (kNeg k) ∈ shell2Modes := by
      generalize kNeg k = q at h ⊢; revert q h; decide
    simpa [kNeg] using this
  · intro h; revert k h; decide

private theorem shell3_kNeg_iff (k : KVec) : kNeg k ∈ shell3Modes ↔ k ∈ shell3Modes := by
  constructor
  · intro h; have : kNeg (kNeg k) ∈ shell3Modes := by
      generalize kNeg k = q at h ⊢; revert q h; decide
    simpa [kNeg] using this
  · intro h; revert k h; decide

private theorem t1E1_even (j : Fin 3) (k : KVec) : t1E1Int j (kNeg k) = t1E1Int j k := by
  have hm := shell1_kNeg_iff k
  simp only [t1E1Int]
  have hcomp : kComp j (kNeg k) == 0 ↔ kComp j k == 0 := by
    simp only [kComp, kNeg]
    cases j with | mk v hv => match v, hv with | 0, _ | 1, _ | 2, _ => simp
  by_cases h : k ∈ shell1Modes
  · simp [h, hm.mpr h, hcomp]
  · simp [h, mt hm.mp h]

private theorem t1O1_odd (j : Fin 3) (k : KVec) :
    t1O1Int j (kNeg k) = (-(t1O1Int j k).1, -(t1O1Int j k).2.1, -(t1O1Int j k).2.2) := by
  have hm := shell1_kNeg_iff k
  by_cases h : k ∈ shell1Modes
  · have h' : kNeg k ∈ shell1Modes := hm.mpr h
    simp only [t1O1Int, h, h', ite_true]
    simp only [kNeg, crossKEj]
    cases j with | mk v hv => match v, hv with | 0, _ | 1, _ | 2, _ => simp
  · have h' : kNeg k ∉ shell1Modes := mt hm.mp h
    simp [t1O1Int, h, h']

private theorem t1E2a_even (j : Fin 3) (k : KVec) : t1E2aInt j (kNeg k) = t1E2aInt j k := by
  have hm := shell2_kNeg_iff k
  simp only [t1E2aInt]
  have hcomp : kComp j (kNeg k) == 0 ↔ kComp j k == 0 := by
    simp only [kComp, kNeg]
    cases j with | mk v hv => match v, hv with | 0, _ | 1, _ | 2, _ => simp
  by_cases h : k ∈ shell2Modes
  · simp [h, hm.mpr h, hcomp]
  · simp [h, mt hm.mp h]

private theorem t1E2b_even (j : Fin 3) (k : KVec) : t1E2bInt j (kNeg k) = t1E2bInt j k := by
  have hm := shell2_kNeg_iff k
  have hcomp : kComp j (kNeg k) != 0 ↔ kComp j k != 0 := by
    simp only [kComp, kNeg]
    cases j with | mk v hv => match v, hv with | 0, _ | 1, _ | 2, _ => simp
  by_cases h : k ∈ shell2Modes ∧ kComp j k ≠ 0
  · have h1 : kNeg k ∈ shell2Modes := hm.mpr h.1
    have h2 : kComp j (kNeg k) ≠ 0 := by
      intro heq; apply h.2
      have : (kComp j (kNeg k) != 0) = false := by simp [heq]
      have : (kComp j k != 0) = false := by simpa [this] using hcomp
      simpa using this
    have ht1 : (decide (k ∈ shell2Modes) && kComp j k != 0) = true := by simp [h.1, h.2]
    have ht2 : (decide (kNeg k ∈ shell2Modes) && kComp j (kNeg k) != 0) = true := by simp [h1, h2]
    simp only [t1E2bInt, ht1, ht2, ite_true]
    simp only [kNeg, kComp, eVec]
    cases j with | mk v hv => match v, hv with | 0, _ | 1, _ | 2, _ => simp [Int.neg_mul_neg]
  · have hn : ¬(kNeg k ∈ shell2Modes ∧ kComp j (kNeg k) ≠ 0) := by
      intro ⟨h1, h2⟩; apply h; refine ⟨hm.mp h1, ?_⟩
      intro heq; apply h2
      have : (kComp j k != 0) = false := by simp [heq]
      have : (kComp j (kNeg k) != 0) = false := by simpa [this] using hcomp
      simpa using this
    have hbf1 : (decide (k ∈ shell2Modes) && kComp j k != 0) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases hm1 : k ∈ shell2Modes
      · right; rw [bne_eq_false_iff_eq]; by_cases hc : kComp j k = 0
        · exact hc
        · exact absurd ⟨hm1, hc⟩ h
      · left; exact decide_eq_false hm1
    have hbf2 : (decide (kNeg k ∈ shell2Modes) && kComp j (kNeg k) != 0) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases hm1 : kNeg k ∈ shell2Modes
      · right; rw [bne_eq_false_iff_eq]; by_cases hc : kComp j (kNeg k) = 0
        · exact hc
        · exact absurd ⟨hm1, hc⟩ hn
      · left; exact decide_eq_false hm1
    simp only [t1E2bInt, hbf1, hbf2, Bool.false_eq_true, ite_false]

private theorem t1O2a_odd (j : Fin 3) (k : KVec) :
    t1O2aInt j (kNeg k) = (-(t1O2aInt j k).1, -(t1O2aInt j k).2.1, -(t1O2aInt j k).2.2) := by
  have hm := shell2_kNeg_iff k
  have hcomp : kComp j (kNeg k) != 0 ↔ kComp j k != 0 := by
    simp only [kComp, kNeg]
    cases j with | mk v hv => match v, hv with | 0, _ | 1, _ | 2, _ => simp
  by_cases h : k ∈ shell2Modes ∧ kComp j k ≠ 0
  · have h1 : kNeg k ∈ shell2Modes := hm.mpr h.1
    have h2 : kComp j (kNeg k) ≠ 0 := by
      intro heq; apply h.2
      have : (kComp j (kNeg k) != 0) = false := by simp [heq]
      have : (kComp j k != 0) = false := by simpa [this] using hcomp
      simpa using this
    have ht1 : (decide (k ∈ shell2Modes) && kComp j k != 0) = true := by simp [h.1, h.2]
    have ht2 : (decide (kNeg k ∈ shell2Modes) && kComp j (kNeg k) != 0) = true := by simp [h1, h2]
    simp only [t1O2aInt, ht1, ht2, ite_true]
    simp only [kNeg, crossKEj]
    cases j with | mk v hv => match v, hv with | 0, _ | 1, _ | 2, _ => simp
  · have hn : ¬(kNeg k ∈ shell2Modes ∧ kComp j (kNeg k) ≠ 0) := by
      intro ⟨h1, h2⟩; apply h; refine ⟨hm.mp h1, ?_⟩
      intro heq; apply h2
      have : (kComp j k != 0) = false := by simp [heq]
      have : (kComp j (kNeg k) != 0) = false := by simpa [this] using hcomp
      simpa using this
    have hf1 : (decide (k ∈ shell2Modes) && kComp j k != 0) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases hm1 : k ∈ shell2Modes
      · right; rw [bne_eq_false_iff_eq]; by_cases hc : kComp j k = 0
        · exact hc
        · exact absurd ⟨hm1, hc⟩ h
      · left; exact decide_eq_false hm1
    have hf2 : (decide (kNeg k ∈ shell2Modes) && kComp j (kNeg k) != 0) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases hm1 : kNeg k ∈ shell2Modes
      · right; rw [bne_eq_false_iff_eq]; by_cases hc : kComp j (kNeg k) = 0
        · exact hc
        · exact absurd ⟨hm1, hc⟩ hn
      · left; exact decide_eq_false hm1
    simp [t1O2aInt, hf1, hf2]

private theorem t1O2b_odd (j : Fin 3) (k : KVec) :
    t1O2bInt j (kNeg k) = (-(t1O2bInt j k).1, -(t1O2bInt j k).2.1, -(t1O2bInt j k).2.2) := by
  have hm := shell2_kNeg_iff k
  have hcomp : kComp j (kNeg k) == 0 ↔ kComp j k == 0 := by
    simp only [kComp, kNeg]
    cases j with | mk v hv => match v, hv with | 0, _ | 1, _ | 2, _ => simp
  by_cases h : k ∈ shell2Modes ∧ kComp j k = 0
  · have h1 : kNeg k ∈ shell2Modes := hm.mpr h.1
    have h2 : kComp j (kNeg k) = 0 := by
      have : (kComp j k == 0) = true := by simp [h.2]
      have : (kComp j (kNeg k) == 0) = true := by simpa [this] using hcomp
      exact eq_of_beq this
    have ht1 : (decide (k ∈ shell2Modes) && kComp j k == 0) = true := by simp [h.1, h.2]
    have ht2 : (decide (kNeg k ∈ shell2Modes) && kComp j (kNeg k) == 0) = true := by simp [h1, h2]
    simp only [t1O2bInt, ht1, ht2, ite_true]
    simp only [kNeg, crossKEj]
    cases j with | mk v hv => match v, hv with | 0, _ | 1, _ | 2, _ => simp
  · have hn : ¬(kNeg k ∈ shell2Modes ∧ kComp j (kNeg k) = 0) := by
      intro ⟨h1, h2⟩; apply h; refine ⟨hm.mp h1, ?_⟩
      have : (kComp j (kNeg k) == 0) = true := by simp [h2]
      have : (kComp j k == 0) = true := by simpa [this] using hcomp
      exact eq_of_beq this
    have hf1 : (decide (k ∈ shell2Modes) && kComp j k == 0) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases hm1 : k ∈ shell2Modes
      · right; rw [beq_eq_false_iff_ne]; intro hc; exact h ⟨hm1, hc⟩
      · left; exact decide_eq_false hm1
    have hf2 : (decide (kNeg k ∈ shell2Modes) && kComp j (kNeg k) == 0) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases hm1 : kNeg k ∈ shell2Modes
      · right; rw [beq_eq_false_iff_ne]; intro hc; exact hn ⟨hm1, hc⟩
      · left; exact decide_eq_false hm1
    simp [t1O2bInt, hf1, hf2]

private theorem t1E3_even (j : Fin 3) (k : KVec) : t1E3Int j (kNeg k) = t1E3Int j k := by
  have hm := shell3_kNeg_iff k
  by_cases h : k ∈ shell3Modes
  · have h' : kNeg k ∈ shell3Modes := hm.mpr h
    simp only [t1E3Int, h, h', ite_true]
    simp only [kNeg, kComp, eVec]
    cases j with | mk v hv => match v, hv with | 0, _ | 1, _ | 2, _ => simp [Int.neg_mul_neg]
  · have h' : kNeg k ∉ shell3Modes := mt hm.mp h
    simp [t1E3Int, h, h']

private theorem t1O3_odd (j : Fin 3) (k : KVec) :
    t1O3Int j (kNeg k) = (-(t1O3Int j k).1, -(t1O3Int j k).2.1, -(t1O3Int j k).2.2) := by
  have hm := shell3_kNeg_iff k
  by_cases h : k ∈ shell3Modes
  · have h' : kNeg k ∈ shell3Modes := hm.mpr h
    simp only [t1O3Int, h, h', ite_true]
    simp only [kNeg, crossKEj]
    cases j with | mk v hv => match v, hv with | 0, _ | 1, _ | 2, _ => simp
  · have h' : kNeg k ∉ shell3Modes := mt hm.mp h
    simp [t1O3Int, h, h']

-- Divergence-free checks (for all k ∈ ℤ³!)
private theorem t1E1_div (j : Fin 3) (k : KVec) : kDotC3 k (t1BasisE1 j k) = CRat.zero := by
  apply kDotC3_kVecToC3_zero_t1
  by_cases h : k ∈ shell1Modes
  · revert j k h; decide
  · simp [t1E1Int, h, kDotInt]

private theorem t1O1_div (j : Fin 3) (k : KVec) : kDotC3 k (t1BasisO1 j k) = CRat.zero := by
  apply kDotC3_kVecToImagC3_zero_t1
  by_cases h : k ∈ shell1Modes
  · revert j k h; decide
  · simp [t1O1Int, h, kDotInt]

private theorem t1E2a_div (j : Fin 3) (k : KVec) : kDotC3 k (t1BasisE2a j k) = CRat.zero := by
  apply kDotC3_kVecToC3_zero_t1
  by_cases h : k ∈ shell2Modes
  · revert j k h; decide
  · simp [t1E2aInt, h, kDotInt]

private theorem t1E2b_div (j : Fin 3) (k : KVec) : kDotC3 k (t1BasisE2b j k) = CRat.zero := by
  apply kDotC3_kVecToC3_zero_t1
  by_cases h : k ∈ shell2Modes
  · revert j k h; decide
  · simp [t1E2bInt, h, kDotInt]

private theorem t1O2a_div (j : Fin 3) (k : KVec) : kDotC3 k (t1BasisO2a j k) = CRat.zero := by
  apply kDotC3_kVecToImagC3_zero_t1
  by_cases h : k ∈ shell2Modes
  · revert j k h; decide
  · simp [t1O2aInt, h, kDotInt]

private theorem t1O2b_div (j : Fin 3) (k : KVec) : kDotC3 k (t1BasisO2b j k) = CRat.zero := by
  apply kDotC3_kVecToImagC3_zero_t1
  by_cases h : k ∈ shell2Modes
  · revert j k h; decide
  · simp [t1O2bInt, h, kDotInt]

private theorem t1E3_div (j : Fin 3) (k : KVec) : kDotC3 k (t1BasisE3 j k) = CRat.zero := by
  apply kDotC3_kVecToC3_zero_t1
  by_cases h : k ∈ shell3Modes
  · revert j k h; decide
  · simp [t1E3Int, h, kDotInt]

private theorem t1O3_div (j : Fin 3) (k : KVec) : kDotC3 k (t1BasisO3 j k) = CRat.zero := by
  apply kDotC3_kVecToImagC3_zero_t1
  by_cases h : k ∈ shell3Modes
  · revert j k h; decide
  · simp [t1O3Int, h, kDotInt]

-- Reality checks
private theorem t1E1_real (j : Fin 3) (k : KVec) : t1BasisE1 j (kNeg k) = (t1BasisE1 j k).conj := by
  simp only [t1BasisE1, t1E1_even, kVecToC3_neg_t1]
private theorem t1O1_real (j : Fin 3) (k : KVec) : t1BasisO1 j (kNeg k) = (t1BasisO1 j k).conj := by
  simp only [t1BasisO1, t1O1_odd, kVecToImagC3_neg_t1]
private theorem t1E2a_real (j : Fin 3) (k : KVec) : t1BasisE2a j (kNeg k) = (t1BasisE2a j k).conj := by
  simp only [t1BasisE2a, t1E2a_even, kVecToC3_neg_t1]
private theorem t1E2b_real (j : Fin 3) (k : KVec) : t1BasisE2b j (kNeg k) = (t1BasisE2b j k).conj := by
  simp only [t1BasisE2b, t1E2b_even, kVecToC3_neg_t1]
private theorem t1O2a_real (j : Fin 3) (k : KVec) : t1BasisO2a j (kNeg k) = (t1BasisO2a j k).conj := by
  simp only [t1BasisO2a, t1O2a_odd, kVecToImagC3_neg_t1]
private theorem t1O2b_real (j : Fin 3) (k : KVec) : t1BasisO2b j (kNeg k) = (t1BasisO2b j k).conj := by
  simp only [t1BasisO2b, t1O2b_odd, kVecToImagC3_neg_t1]
private theorem t1E3_real (j : Fin 3) (k : KVec) : t1BasisE3 j (kNeg k) = (t1BasisE3 j k).conj := by
  simp only [t1BasisE3, t1E3_even, kVecToC3_neg_t1]
private theorem t1O3_real (j : Fin 3) (k : KVec) : t1BasisO3 j (kNeg k) = (t1BasisO3 j k).conj := by
  simp only [t1BasisO3, t1O3_odd, kVecToImagC3_neg_t1]

-- Vanishing outside own shell
private theorem t1E1_zero_out (j : Fin 3) (k : KVec) (h : k ∉ shell1Modes) : t1BasisE1 j k = c3Zero := by
  simp [t1BasisE1, t1E1Int, h, kVecToC3_zero_t1]
private theorem t1O1_zero_out (j : Fin 3) (k : KVec) (h : k ∉ shell1Modes) : t1BasisO1 j k = c3Zero := by
  simp [t1BasisO1, t1O1Int, h, kVecToImagC3_zero_t1]
private theorem t1E2a_zero_out (j : Fin 3) (k : KVec) (h : k ∉ shell2Modes) : t1BasisE2a j k = c3Zero := by
  simp [t1BasisE2a, t1E2aInt, h, kVecToC3_zero_t1]
private theorem t1E2b_zero_out (j : Fin 3) (k : KVec) (h : k ∉ shell2Modes) : t1BasisE2b j k = c3Zero := by
  simp [t1BasisE2b, t1E2bInt, h, kVecToC3_zero_t1]
private theorem t1O2a_zero_out (j : Fin 3) (k : KVec) (h : k ∉ shell2Modes) : t1BasisO2a j k = c3Zero := by
  simp [t1BasisO2a, t1O2aInt, h, kVecToImagC3_zero_t1]
private theorem t1O2b_zero_out (j : Fin 3) (k : KVec) (h : k ∉ shell2Modes) : t1BasisO2b j k = c3Zero := by
  simp [t1BasisO2b, t1O2bInt, h, kVecToImagC3_zero_t1]
private theorem t1E3_zero_out (j : Fin 3) (k : KVec) (h : k ∉ shell3Modes) : t1BasisE3 j k = c3Zero := by
  simp [t1BasisE3, t1E3Int, h, kVecToC3_zero_t1]
private theorem t1O3_zero_out (j : Fin 3) (k : KVec) (h : k ∉ shell3Modes) : t1BasisO3 j k = c3Zero := by
  simp [t1BasisO3, t1O3Int, h, kVecToImagC3_zero_t1]

-- Real odd-sum vanishing lemma (for any shell closed under kNeg)
private theorem foldr_erase_sum_t1 (l : List KVec) (f : KVec → Rat) (x : KVec) (hx : x ∈ l) :
    l.foldr (fun q acc => f q + acc) 0 = f x + (l.erase x).foldr (fun q acc => f q + acc) 0 := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.foldr_cons, List.erase_cons]
    by_cases hax : a == x
    · have : a = x := eq_of_beq hax
      rw [this]; simp
    · simp only [hax]
      have hx' : x ∈ as := by
        rcases List.mem_cons.mp hx with heq | hmem
        · exact absurd (beq_iff_eq.mpr heq.symm) hax
        · exact hmem
      rw [ih hx']; grind

private theorem perm_of_nodup_subset_len_t1 {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length = l₂.length →
      List.Perm l₁ l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ _ hlen
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro l₂ hnd1 hnd2 hsub hlen
    have ha_in : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hperm_l2 : List.Perm l₂ (a :: l₂.erase a) := List.perm_cons_erase ha_in
    have hnd_as : as.Nodup := (List.nodup_cons.mp hnd1).2
    have ha_notin_as : a ∉ as := (List.nodup_cons.mp hnd1).1
    have hnd_er : (l₂.erase a).Nodup := hnd2.erase a
    have hsub_er : ∀ x ∈ as, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => ha_notin_as (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hlen_er : as.length = (l₂.erase a).length := by
      have := hperm_l2.length_eq
      simp only [List.length_cons] at hlen this
      omega
    exact (List.Perm.cons a (ih (l₂.erase a) hnd_as hnd_er hsub_er hlen_er)).trans hperm_l2.symm

private theorem foldr_sum_odd_eq_zero_t1 (modes : List KVec) (f : KVec → Rat)
    (hodd : ∀ k, f (kNeg k) = -f k)
    (hneg_closed : ∀ k ∈ modes, kNeg k ∈ modes)
    (hnd : modes.Nodup) :
    modes.foldr (fun k acc => f k + acc) 0 = 0 := by
  have hinj : ∀ a b : KVec, kNeg a = kNeg b → a = b := by
    intro a b hab
    simp only [kNeg, Prod.mk.injEq] at hab
    exact Prod.ext (by grind) (Prod.ext (by grind) (by grind))
  have hperm : List.Perm (modes.map kNeg) modes := by
    have hnd_map : (modes.map kNeg).Nodup :=
      List.Pairwise.map kNeg (fun a b hne heq => hne (hinj a b heq)) hnd
    have hsub : ∀ x ∈ modes.map kNeg, x ∈ modes := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact hneg_closed y hy
    have hlen : (modes.map kNeg).length = modes.length := by simp
    exact perm_of_nodup_subset_len_t1 (modes.map kNeg) modes hnd_map hnd hsub hlen
  have hfold_perm : ∀ {l₁ l₂ : List KVec}, List.Perm l₁ l₂ →
      l₁.foldr (fun k acc => f k + acc) 0 = l₂.foldr (fun k acc => f k + acc) 0 := by
    intro l₁ l₂ hp
    induction hp with
    | nil => rfl
    | cons x _ ih =>
      simp only [List.foldr_cons, ih]
    | swap x y l =>
      simp only [List.foldr_cons]
      rw [← Rat.add_assoc, Rat.add_comm (f y) (f x), Rat.add_assoc]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hsum_eq : modes.foldr (fun k acc => f k + acc) 0 =
      (modes.map kNeg).foldr (fun k acc => f k + acc) 0 :=
    (hfold_perm hperm).symm
  have hsum_neg : ∀ (l : List KVec), (l.map kNeg).foldr (fun k acc => f k + acc) 0 =
      -(l.foldr (fun k acc => f k + acc) 0) := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.foldr_cons, hodd a, ih, Rat.neg_add]
  have hEq : modes.foldr (fun k acc => f k + acc) 0 =
      -(modes.foldr (fun k acc => f k + acc) 0) := hsum_eq.trans (hsum_neg modes)
  grind

private theorem outerK_sum_even_t1 (modes : List KVec) (hnd : modes.Nodup)
    (hneg : ∀ k ∈ modes, kNeg k ∈ modes)
    (f : KVec → KVec) (heven : ∀ k, f (kNeg k) = f k)
    (u : KVec → C3) (hReal : ∀ k, u (kNeg k) = (u k).conj) (k : KVec) :
    modes.foldr (fun k' acc => c3Add (matMulC3 (outerK (f k) (f k')) (u k')) acc) c3Zero =
      c3Scale (modeInner modes u (fun q => kVecToC3 (f q))) (kVecToC3 (f k)) := by
  have hsplit :
      modes.foldr (fun k' acc => c3Add (matMulC3 (outerK (f k) (f k')) (u k')) acc) c3Zero =
      c3Add
        (c3Scale (modes.foldr (fun k' acc => c3RealInner (u k') (kVecToC3 (f k')) + acc) 0)
                 (kVecToC3 (f k)))
        (c3Scale (modes.foldr (fun k' acc => c3RealInner (u k') (kVecToImagC3 (f k')) + acc) 0)
                 (kVecToImagC3 (f k))) := by
    clear hnd hneg
    induction modes with
    | nil =>
      simp only [List.foldr_nil, c3Scale_zero_left_t1, c3Add_zero_left_t1]
    | cons q rest ih =>
      simp only [List.foldr_cons]
      rw [ih, matMulC3_outerK_eq_dot_t1, ← c3RealInner_kVecToC3_eq_t1, ← c3RealInner_kVecToImagC3_eq_t1,
          c3Scale_add_left_t1, c3Scale_add_left_t1]
      -- rearrange (a + b) + (c + d) = (a + c) + (b + d)
      rw [c3Add_assoc_t1, ← c3Add_assoc_t1 (c3Scale (c3RealInner (u q) (kVecToImagC3 (f q))) _),
          c3Add_comm_t1 (c3Scale (c3RealInner (u q) (kVecToImagC3 (f q))) _),
          c3Add_assoc_t1, ← c3Add_assoc_t1]
  rw [hsplit]
  have him_zero : modes.foldr (fun k' acc => c3RealInner (u k') (kVecToImagC3 (f k')) + acc) 0 = 0 := by
    apply foldr_sum_odd_eq_zero_t1 modes _ _ hneg hnd
    intro q
    simp only [hReal q, heven q, c3RealInner, C3.conj, CRat.conj, kVecToImagC3]
    grind
  rw [him_zero, c3Scale_zero_left_t1, c3Add_zero_right_t1]
  rfl

private theorem outerK_sum_odd_t1 (modes : List KVec) (hnd : modes.Nodup)
    (hneg : ∀ k ∈ modes, kNeg k ∈ modes)
    (f : KVec → KVec)
    (hodd : ∀ k, f (kNeg k) = (-(f k).1, -(f k).2.1, -(f k).2.2))
    (u : KVec → C3) (hReal : ∀ k, u (kNeg k) = (u k).conj) (k : KVec) :
    modes.foldr (fun k' acc => c3Add (matMulC3 (outerK (f k) (f k')) (u k')) acc) c3Zero =
      c3Scale (modeInner modes u (fun q => kVecToImagC3 (f q))) (kVecToImagC3 (f k)) := by
  have hsplit :
      modes.foldr (fun k' acc => c3Add (matMulC3 (outerK (f k) (f k')) (u k')) acc) c3Zero =
      c3Add
        (c3Scale (modes.foldr (fun k' acc => c3RealInner (u k') (kVecToC3 (f k')) + acc) 0)
                 (kVecToC3 (f k)))
        (c3Scale (modes.foldr (fun k' acc => c3RealInner (u k') (kVecToImagC3 (f k')) + acc) 0)
                 (kVecToImagC3 (f k))) := by
    clear hnd hneg
    induction modes with
    | nil =>
      simp only [List.foldr_nil, c3Scale_zero_left_t1, c3Add_zero_left_t1]
    | cons q rest ih =>
      simp only [List.foldr_cons]
      rw [ih, matMulC3_outerK_eq_dot_t1, ← c3RealInner_kVecToC3_eq_t1, ← c3RealInner_kVecToImagC3_eq_t1,
          c3Scale_add_left_t1, c3Scale_add_left_t1]
      rw [c3Add_assoc_t1, ← c3Add_assoc_t1 (c3Scale (c3RealInner (u q) (kVecToImagC3 (f q))) _),
          c3Add_comm_t1 (c3Scale (c3RealInner (u q) (kVecToImagC3 (f q))) _),
          c3Add_assoc_t1, ← c3Add_assoc_t1]
  rw [hsplit]
  have hre_zero : modes.foldr (fun k' acc => c3RealInner (u k') (kVecToC3 (f k')) + acc) 0 = 0 := by
    apply foldr_sum_odd_eq_zero_t1 modes _ _ hneg hnd
    intro q
    simp only [hReal q, hodd q, c3RealInner, C3.conj, CRat.conj, kVecToC3]
    push_cast; grind
  rw [hre_zero, c3Scale_zero_left_t1, c3Add_zero_left_t1]
  rfl

private theorem foldr_c3Add_split2_t1 (modes : List KVec) (f g : KVec → C3) :
    modes.foldr (fun q acc => c3Add (c3Add (f q) (g q)) acc) c3Zero =
      c3Add (modes.foldr (fun q acc => c3Add (f q) acc) c3Zero)
            (modes.foldr (fun q acc => c3Add (g q) acc) c3Zero) := by
  induction modes with
  | nil => simp [c3Add_zero_left_t1]
  | cons q rest ih =>
    simp only [List.foldr_cons, ih]
    rw [c3Add_assoc_t1, ← c3Add_assoc_t1 (g q), c3Add_comm_t1 (g q),
        c3Add_assoc_t1, ← c3Add_assoc_t1]

private theorem foldr_c3Add_sumFin3_t1 (modes : List KVec) (f : Fin 3 → KVec → C3) :
    modes.foldr (fun q acc => c3Add (sumFin3C3 (fun j => f j q)) acc) c3Zero =
      sumFin3C3 (fun j => modes.foldr (fun q acc => c3Add (f j q) acc) c3Zero) := by
  simp only [sumFin3C3, foldr_c3Add_split2_t1]

private theorem foldr_c3Add_scale_mat_t1 (modes : List KVec) (c : Int) (M : KVec → Mat3)
    (u : KVec → C3) :
    modes.foldr (fun q acc => c3Add (matMulC3 (matScaleInt c (M q)) (u q)) acc) c3Zero =
      c3Scale (c : Rat) (modes.foldr (fun q acc => c3Add (matMulC3 (M q) (u q)) acc) c3Zero) := by
  rw [c3Scale_foldr_c3Add_t1]
  congr 1; funext q acc
  rw [matMulC3_scaleInt_t1]

private theorem foldr_congr_mem_t1 {α β : Type} (l : List α) (f g : α → β → β) (init : β)
    (h : ∀ x ∈ l, ∀ acc, f x acc = g x acc) :
    l.foldr f init = l.foldr g init := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldr_cons]
    rw [ih (fun x hx acc => h x (List.mem_cons_of_mem a hx) acc)]
    exact h a (List.mem_cons_self ..) _

private theorem foldr_c3Add_zero_of_all_zero_t1 {α : Type} (modes : List α) (f : α → C3)
    (h : ∀ q ∈ modes, f q = c3Zero) :
    modes.foldr (fun q acc => c3Add (f q) acc) c3Zero = c3Zero := by
  induction modes with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.foldr_cons, h q (List.mem_cons_self ..), c3Add_zero_left_t1]
    exact ih (fun r hr => h r (List.mem_cons_of_mem q hr))

private theorem c3Scale_sumFin3_t1 (r : Rat) (f : Fin 3 → C3) :
    c3Scale r (sumFin3C3 f) = sumFin3C3 (fun j => c3Scale r (f j)) := by
  simp only [sumFin3C3, c3Scale_add_right_t1]

private theorem matMulC3_sumFin3Mat_t1 (f : Fin 3 → Mat3) (w : C3) :
    matMulC3 (sumFin3Mat f) w = sumFin3C3 (fun j => matMulC3 (f j) w) := by
  simp only [sumFin3Mat, sumFin3C3, matMulC3_add_t1]

-- Shell closure & nodup helpers
private theorem shell1_nodup_t1 : shell1Modes.Nodup := by decide
private theorem shell2_nodup_t1 : shell2Modes.Nodup := by decide
private theorem shell3_nodup_t1 : shell3Modes.Nodup := by decide
private theorem shell1_neg_t1 : ∀ k ∈ shell1Modes, kNeg k ∈ shell1Modes := by decide
private theorem shell2_neg_t1 : ∀ k ∈ shell2Modes, kNeg k ∈ shell2Modes := by decide
private theorem shell3_neg_t1 : ∀ k ∈ shell3Modes, kNeg k ∈ shell3Modes := by decide
private theorem shell1_o24_t1 : ∀ k ∈ shell1Modes, ∀ g : Fin 24, actK (inv24 g) k ∈ shell1Modes := by decide
private theorem shell2_o24_t1 : ∀ k ∈ shell2Modes, ∀ g : Fin 24, actK (inv24 g) k ∈ shell2Modes := by decide
private theorem shell3_o24_t1 : ∀ k ∈ shell3Modes, ∀ g : Fin 24, actK (inv24 g) k ∈ shell3Modes := by decide
private theorem shell1_kNormSq_t1 : ∀ k ∈ shell1Modes, kNormSq k = 1 := by decide
private theorem shell2_kNormSq_t1 : ∀ k ∈ shell2Modes, kNormSq k = 2 := by decide
private theorem shell3_kNormSq_t1 : ∀ k ∈ shell3Modes, kNormSq k = 3 := by decide
private theorem shell1_disj_s2 : ∀ k ∈ shell2Modes, k ∉ shell1Modes := by decide
private theorem shell1_disj_s3 : ∀ k ∈ shell3Modes, k ∉ shell1Modes := by decide
private theorem shell2_disj_s1 : ∀ k ∈ shell1Modes, k ∉ shell2Modes := by decide
private theorem shell2_disj_s3 : ∀ k ∈ shell3Modes, k ∉ shell2Modes := by decide
private theorem shell3_disj_s1 : ∀ k ∈ shell1Modes, k ∉ shell3Modes := by decide
private theorem shell3_disj_s2 : ∀ k ∈ shell2Modes, k ∉ shell3Modes := by decide

-- Mode inner product / dissipation helpers
private theorem modeInner_append_t1 (l₁ l₂ : List KVec) (u v : KVec → C3) :
    modeInner (l₁ ++ l₂) u v = modeInner l₁ u v + modeInner l₂ u v := by
  induction l₁ with
  | nil => simp only [List.nil_append, modeInner, List.foldr_nil, Rat.zero_add]
  | cons q rest ih => simp only [List.cons_append, modeInner, List.foldr_cons] at ih ⊢; grind

private theorem modeDissInner_append_t1 (l₁ l₂ : List KVec) (u v : KVec → C3) :
    modeDissInner (l₁ ++ l₂) u v = modeDissInner l₁ u v + modeDissInner l₂ u v := by
  induction l₁ with
  | nil => simp only [List.nil_append, modeDissInner, List.foldr_nil, Rat.zero_add]
  | cons q rest ih => simp only [List.cons_append, modeDissInner, List.foldr_cons] at ih ⊢; grind

private theorem modeInner_eq_zero_right_t1 (modes : List KVec) (u v : KVec → C3)
    (h : ∀ k ∈ modes, v k = c3Zero) : modeInner modes u v = 0 := by
  induction modes with
  | nil => rfl
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, h q (List.mem_cons_self ..), c3RealInner, c3Zero, CRat.zero,
               Rat.mul_zero, Rat.add_zero, Rat.zero_add]
    exact ih (fun r hr => h r (List.mem_cons_of_mem q hr))

private theorem modeInner_eq_zero_left_t1 (modes : List KVec) (u v : KVec → C3)
    (h : ∀ k ∈ modes, u k = c3Zero) : modeInner modes u v = 0 := by
  induction modes with
  | nil => rfl
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, h q (List.mem_cons_self ..), c3RealInner, c3Zero, CRat.zero,
               Rat.zero_mul, Rat.add_zero, Rat.zero_add]
    exact ih (fun r hr => h r (List.mem_cons_of_mem q hr))

private theorem modeDissInner_eq_zero_left_t1 (modes : List KVec) (u v : KVec → C3)
    (h : ∀ k ∈ modes, u k = c3Zero) : modeDissInner modes u v = 0 := by
  induction modes with
  | nil => rfl
  | cons q rest ih =>
    simp only [modeDissInner, List.foldr_cons, h q (List.mem_cons_self ..), c3RealInner, c3Zero, CRat.zero,
               Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.zero_add]
    exact ih (fun r hr => h r (List.mem_cons_of_mem q hr))

private theorem modeDissInner_eq_zero_right_t1 (modes : List KVec) (u v : KVec → C3)
    (h : ∀ k ∈ modes, v k = c3Zero) : modeDissInner modes u v = 0 := by
  induction modes with
  | nil => rfl
  | cons q rest ih =>
    simp only [modeDissInner, List.foldr_cons, h q (List.mem_cons_self ..), c3RealInner, c3Zero, CRat.zero,
               Rat.mul_zero, Rat.add_zero, Rat.zero_add]
    exact ih (fun r hr => h r (List.mem_cons_of_mem q hr))

private theorem modeInner_restrict_s1 (b : KVec → C3)
    (h2 : ∀ k ∈ shell2Modes, b k = c3Zero) (h3 : ∀ k ∈ shell3Modes, b k = c3Zero)
    (u : KVec → C3) : modeInner shell123Modes u b = modeInner shell1Modes u b := by
  change modeInner (shell1Modes ++ shell2Modes ++ shell3Modes) u b = _
  rw [modeInner_append_t1, modeInner_append_t1,
      modeInner_eq_zero_right_t1 shell2Modes u b h2,
      modeInner_eq_zero_right_t1 shell3Modes u b h3]; grind

private theorem modeInner_restrict_s2 (b : KVec → C3)
    (h1 : ∀ k ∈ shell1Modes, b k = c3Zero) (h3 : ∀ k ∈ shell3Modes, b k = c3Zero)
    (u : KVec → C3) : modeInner shell123Modes u b = modeInner shell2Modes u b := by
  change modeInner (shell1Modes ++ shell2Modes ++ shell3Modes) u b = _
  rw [modeInner_append_t1, modeInner_append_t1,
      modeInner_eq_zero_right_t1 shell1Modes u b h1,
      modeInner_eq_zero_right_t1 shell3Modes u b h3]; grind

private theorem modeInner_restrict_s3 (b : KVec → C3)
    (h1 : ∀ k ∈ shell1Modes, b k = c3Zero) (h2 : ∀ k ∈ shell2Modes, b k = c3Zero)
    (u : KVec → C3) : modeInner shell123Modes u b = modeInner shell3Modes u b := by
  change modeInner (shell1Modes ++ shell2Modes ++ shell3Modes) u b = _
  rw [modeInner_append_t1, modeInner_append_t1,
      modeInner_eq_zero_right_t1 shell1Modes u b h1,
      modeInner_eq_zero_right_t1 shell2Modes u b h2]; grind

-- -----------------------------------------------------------------------------
-- Shell-wise T1 completeness (for any real solenoidal field u)
-- -----------------------------------------------------------------------------

private theorem shell1_t1_completeness (u : KVec → C3)
    (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero)
    (k : KVec) (hk : k ∈ shell1Modes) :
    projField ⟨3, by decide⟩ u k = t1LinComb1 u k := by
  rw [projField_t1_eq_grouped shell1Modes shell1_nodup_t1 u k (shell1_o24_t1 k hk)]
  have hcongr :
      shell1Modes.foldr (fun k' acc => c3Add (matMulC3 (partialMatT1 k k') (u k')) acc) c3Zero =
      shell1Modes.foldr
        (fun k' acc =>
          c3Add
            (c3Add
              (sumFin3C3 (fun j => c3Scale (2 : Rat) (matMulC3 (outerK (t1E1Int j k) (t1E1Int j k')) (u k'))))
              (sumFin3C3 (fun j => c3Scale (2 : Rat) (matMulC3 (outerK (t1O1Int j k) (t1O1Int j k')) (u k')))))
            acc)
        c3Zero := by
    apply foldr_congr_mem_t1
    intro k' hk' acc
    rw [shell1_partialMatT1_decomp k k' hk hk', matMulC3_add_t1, matMulC3_add_t1,
        matMulC3_scaleInt_t1, matMulC3_outerK_zero_t1 k k' (u k') (hDiv k'),
        c3Scale_zero_vec_t1, c3Add_zero_right_t1,
        matMulC3_sumFin3Mat_t1, matMulC3_sumFin3Mat_t1]
    congr 1; congr 1
    · congr 1; funext j; rw [matMulC3_scaleInt_t1]; rfl
    · congr 1; funext j; rw [matMulC3_scaleInt_t1]; rfl
  rw [hcongr, foldr_c3Add_split2_t1, foldr_c3Add_sumFin3_t1, foldr_c3Add_sumFin3_t1]
  have hE1 : ∀ j : Fin 3,
      shell1Modes.foldr (fun k' acc => c3Add (c3Scale (2 : Rat) (matMulC3 (outerK (t1E1Int j k) (t1E1Int j k')) (u k'))) acc) c3Zero =
      c3Scale (2 * modeInner shell123Modes u (t1BasisE1 j)) (t1BasisE1 j k) := by
    intro j
    rw [← c3Scale_foldr_c3Add_t1, outerK_sum_even_t1 shell1Modes shell1_nodup_t1 shell1_neg_t1 _ (t1E1_even j) u hReal k,
        c3Scale_mul_t1]
    congr 1
    rw [modeInner_restrict_s1 (t1BasisE1 j) (fun q hq => t1E1_zero_out j q (shell1_disj_s2 q hq))
                                            (fun q hq => t1E1_zero_out j q (shell1_disj_s3 q hq))]
    rfl
  have hO1 : ∀ j : Fin 3,
      shell1Modes.foldr (fun k' acc => c3Add (c3Scale (2 : Rat) (matMulC3 (outerK (t1O1Int j k) (t1O1Int j k')) (u k'))) acc) c3Zero =
      c3Scale (2 * modeInner shell123Modes u (t1BasisO1 j)) (t1BasisO1 j k) := by
    intro j
    rw [← c3Scale_foldr_c3Add_t1, outerK_sum_odd_t1 shell1Modes shell1_nodup_t1 shell1_neg_t1 _ (t1O1_odd j) u hReal k,
        c3Scale_mul_t1]
    congr 1
    rw [modeInner_restrict_s1 (t1BasisO1 j) (fun q hq => t1O1_zero_out j q (shell1_disj_s2 q hq))
                                            (fun q hq => t1O1_zero_out j q (shell1_disj_s3 q hq))]
    rfl
  simp only [hE1, hO1, c3Scale_add_right_t1, c3Scale_sumFin3_t1, c3Scale_mul_t1,
             t1LinComb1, t1CoordE1, t1CoordO1]
  congr 1 <;> congr 1 <;> funext j <;> congr 1 <;> grind

private theorem shell2_t1_completeness (u : KVec → C3)
    (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero)
    (k : KVec) (hk : k ∈ shell2Modes) :
    projField ⟨3, by decide⟩ u k = t1LinComb2 u k := by
  rw [projField_t1_eq_grouped_scaled shell2Modes shell2_nodup_t1 2 (by decide) u k (shell2_o24_t1 k hk)]
  have hcongr :
      shell2Modes.foldr (fun k' acc => c3Add (matMulC3 (matScaleInt 2 (partialMatT1 k k')) (u k')) acc) c3Zero =
      shell2Modes.foldr
        (fun k' acc =>
          c3Add
            (c3Add
              (c3Add
                (sumFin3C3 (fun j => c3Scale (4 : Rat) (matMulC3 (outerK (t1E2aInt j k) (t1E2aInt j k')) (u k'))))
                (sumFin3C3 (fun j => c3Scale (1 : Rat) (matMulC3 (outerK (t1E2bInt j k) (t1E2bInt j k')) (u k')))))
              (c3Add
                (sumFin3C3 (fun j => c3Scale (2 : Rat) (matMulC3 (outerK (t1O2aInt j k) (t1O2aInt j k')) (u k'))))
                (sumFin3C3 (fun j => c3Scale (2 : Rat) (matMulC3 (outerK (t1O2bInt j k) (t1O2bInt j k')) (u k'))))))
            acc)
        c3Zero := by
    apply foldr_congr_mem_t1
    intro k' hk' acc
    rw [shell2_partialMatT1_decomp k k' hk hk', matMulC3_add_t1, matMulC3_add_t1,
        matMulC3_add_t1, matMulC3_add_t1,
        matMulC3_scaleInt_t1, matMulC3_outerK_zero_t1 k k' (u k') (hDiv k'),
        c3Scale_zero_vec_t1, c3Add_zero_right_t1,
        matMulC3_sumFin3Mat_t1, matMulC3_sumFin3Mat_t1,
        matMulC3_sumFin3Mat_t1, matMulC3_sumFin3Mat_t1]
    congr 1; congr 1
    · congr 1
      · congr 1; funext j; rw [matMulC3_scaleInt_t1]; rfl
      · congr 1; funext j; rw [matMulC3_scaleInt_t1]; rfl
    · congr 1
      · congr 1; funext j; rw [matMulC3_scaleInt_t1]; rfl
      · congr 1; funext j; rw [matMulC3_scaleInt_t1]; rfl
  rw [hcongr, foldr_c3Add_split2_t1, foldr_c3Add_split2_t1, foldr_c3Add_split2_t1,
      foldr_c3Add_sumFin3_t1, foldr_c3Add_sumFin3_t1, foldr_c3Add_sumFin3_t1, foldr_c3Add_sumFin3_t1]
  have hE2a : ∀ j : Fin 3,
      shell2Modes.foldr (fun k' acc => c3Add (c3Scale (4 : Rat) (matMulC3 (outerK (t1E2aInt j k) (t1E2aInt j k')) (u k'))) acc) c3Zero =
      c3Scale (4 * modeInner shell123Modes u (t1BasisE2a j)) (t1BasisE2a j k) := by
    intro j
    rw [← c3Scale_foldr_c3Add_t1, outerK_sum_even_t1 shell2Modes shell2_nodup_t1 shell2_neg_t1 _ (t1E2a_even j) u hReal k,
        c3Scale_mul_t1]
    congr 1
    rw [modeInner_restrict_s2 (t1BasisE2a j) (fun q hq => t1E2a_zero_out j q (shell2_disj_s1 q hq))
                                             (fun q hq => t1E2a_zero_out j q (shell2_disj_s3 q hq))]
    rfl
  have hE2b : ∀ j : Fin 3,
      shell2Modes.foldr (fun k' acc => c3Add (c3Scale (1 : Rat) (matMulC3 (outerK (t1E2bInt j k) (t1E2bInt j k')) (u k'))) acc) c3Zero =
      c3Scale (1 * modeInner shell123Modes u (t1BasisE2b j)) (t1BasisE2b j k) := by
    intro j
    rw [← c3Scale_foldr_c3Add_t1, outerK_sum_even_t1 shell2Modes shell2_nodup_t1 shell2_neg_t1 _ (t1E2b_even j) u hReal k,
        c3Scale_mul_t1]
    congr 1
    rw [modeInner_restrict_s2 (t1BasisE2b j) (fun q hq => t1E2b_zero_out j q (shell2_disj_s1 q hq))
                                             (fun q hq => t1E2b_zero_out j q (shell2_disj_s3 q hq))]
    rfl
  have hO2a : ∀ j : Fin 3,
      shell2Modes.foldr (fun k' acc => c3Add (c3Scale (2 : Rat) (matMulC3 (outerK (t1O2aInt j k) (t1O2aInt j k')) (u k'))) acc) c3Zero =
      c3Scale (2 * modeInner shell123Modes u (t1BasisO2a j)) (t1BasisO2a j k) := by
    intro j
    rw [← c3Scale_foldr_c3Add_t1, outerK_sum_odd_t1 shell2Modes shell2_nodup_t1 shell2_neg_t1 _ (t1O2a_odd j) u hReal k,
        c3Scale_mul_t1]
    congr 1
    rw [modeInner_restrict_s2 (t1BasisO2a j) (fun q hq => t1O2a_zero_out j q (shell2_disj_s1 q hq))
                                             (fun q hq => t1O2a_zero_out j q (shell2_disj_s3 q hq))]
    rfl
  have hO2b : ∀ j : Fin 3,
      shell2Modes.foldr (fun k' acc => c3Add (c3Scale (2 : Rat) (matMulC3 (outerK (t1O2bInt j k) (t1O2bInt j k')) (u k'))) acc) c3Zero =
      c3Scale (2 * modeInner shell123Modes u (t1BasisO2b j)) (t1BasisO2b j k) := by
    intro j
    rw [← c3Scale_foldr_c3Add_t1, outerK_sum_odd_t1 shell2Modes shell2_nodup_t1 shell2_neg_t1 _ (t1O2b_odd j) u hReal k,
        c3Scale_mul_t1]
    congr 1
    rw [modeInner_restrict_s2 (t1BasisO2b j) (fun q hq => t1O2b_zero_out j q (shell2_disj_s1 q hq))
                                             (fun q hq => t1O2b_zero_out j q (shell2_disj_s3 q hq))]
    rfl
  simp only [hE2a, hE2b, hO2a, hO2b, c3Scale_add_right_t1, c3Scale_sumFin3_t1, c3Scale_mul_t1,
             t1LinComb2, t1CoordE2a, t1CoordE2b, t1CoordO2a, t1CoordO2b]
  congr 1 <;> congr 1 <;> congr 1 <;> funext j <;> congr 1 <;> grind

private theorem shell3_t1_completeness (u : KVec → C3)
    (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero)
    (k : KVec) (hk : k ∈ shell3Modes) :
    projField ⟨3, by decide⟩ u k = t1LinComb3 u k := by
  rw [projField_t1_eq_grouped_scaled shell3Modes shell3_nodup_t1 6 (by decide) u k (shell3_o24_t1 k hk)]
  have hcongr :
      shell3Modes.foldr (fun k' acc => c3Add (matMulC3 (matScaleInt 6 (partialMatT1 k k')) (u k')) acc) c3Zero =
      shell3Modes.foldr
        (fun k' acc =>
          c3Add
            (c3Add
              (sumFin3C3 (fun j => c3Scale (1 : Rat) (matMulC3 (outerK (t1E3Int j k) (t1E3Int j k')) (u k'))))
              (sumFin3C3 (fun j => c3Scale (3 : Rat) (matMulC3 (outerK (t1O3Int j k) (t1O3Int j k')) (u k')))))
            acc)
        c3Zero := by
    apply foldr_congr_mem_t1
    intro k' hk' acc
    rw [shell3_partialMatT1_decomp k k' hk hk', matMulC3_add_t1, matMulC3_add_t1,
        matMulC3_scaleInt_t1, matMulC3_outerK_zero_t1 k k' (u k') (hDiv k'),
        c3Scale_zero_vec_t1, c3Add_zero_right_t1,
        matMulC3_sumFin3Mat_t1, matMulC3_sumFin3Mat_t1]
    congr 1; congr 1
    · congr 1; funext j; rw [matMulC3_scaleInt_t1]; rfl
    · congr 1; funext j; rw [matMulC3_scaleInt_t1]; rfl
  rw [hcongr, foldr_c3Add_split2_t1, foldr_c3Add_sumFin3_t1, foldr_c3Add_sumFin3_t1]
  have hE3 : ∀ j : Fin 3,
      shell3Modes.foldr (fun k' acc => c3Add (c3Scale (1 : Rat) (matMulC3 (outerK (t1E3Int j k) (t1E3Int j k')) (u k'))) acc) c3Zero =
      c3Scale (1 * modeInner shell123Modes u (t1BasisE3 j)) (t1BasisE3 j k) := by
    intro j
    rw [← c3Scale_foldr_c3Add_t1, outerK_sum_even_t1 shell3Modes shell3_nodup_t1 shell3_neg_t1 _ (t1E3_even j) u hReal k,
        c3Scale_mul_t1]
    congr 1
    rw [modeInner_restrict_s3 (t1BasisE3 j) (fun q hq => t1E3_zero_out j q (shell3_disj_s1 q hq))
                                            (fun q hq => t1E3_zero_out j q (shell3_disj_s2 q hq))]
    rfl
  have hO3 : ∀ j : Fin 3,
      shell3Modes.foldr (fun k' acc => c3Add (c3Scale (3 : Rat) (matMulC3 (outerK (t1O3Int j k) (t1O3Int j k')) (u k'))) acc) c3Zero =
      c3Scale (3 * modeInner shell123Modes u (t1BasisO3 j)) (t1BasisO3 j k) := by
    intro j
    rw [← c3Scale_foldr_c3Add_t1, outerK_sum_odd_t1 shell3Modes shell3_nodup_t1 shell3_neg_t1 _ (t1O3_odd j) u hReal k,
        c3Scale_mul_t1]
    congr 1
    rw [modeInner_restrict_s3 (t1BasisO3 j) (fun q hq => t1O3_zero_out j q (shell3_disj_s1 q hq))
                                            (fun q hq => t1O3_zero_out j q (shell3_disj_s2 q hq))]
    rfl
  simp only [hE3, hO3, c3Scale_add_right_t1, c3Scale_sumFin3_t1, c3Scale_mul_t1,
             t1LinComb3, t1CoordE3, t1CoordO3]
  congr 1 <;> congr 1 <;> funext j <;> congr 1 <;> grind

-- -----------------------------------------------------------------------------
-- Exact integer-level Gram norms and pairwise orthogonality
-- -----------------------------------------------------------------------------

private theorem modeInner_int_ee (modes : List KVec) (f g : KVec → KVec) :
    modeInner modes (fun q => kVecToC3 (f q)) (fun q => kVecToC3 (g q)) =
      ((modes.foldr (fun q acc => kDotInt (f q) (g q) + acc) 0 : Int) : Rat) := by
  induction modes with
  | nil => simp [modeInner]
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, c3RealInner_kVecToC3_kVecToC3_t1] at ih ⊢
    rw [ih]; push_cast; rfl

private theorem modeInner_int_oo (modes : List KVec) (f g : KVec → KVec) :
    modeInner modes (fun q => kVecToImagC3 (f q)) (fun q => kVecToImagC3 (g q)) =
      ((modes.foldr (fun q acc => kDotInt (f q) (g q) + acc) 0 : Int) : Rat) := by
  induction modes with
  | nil => simp [modeInner]
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, c3RealInner_kVecToImagC3_kVecToImagC3_t1] at ih ⊢
    rw [ih]; push_cast; rfl

private theorem modeInner_int_eo (modes : List KVec) (f g : KVec → KVec) :
    modeInner modes (fun q => kVecToC3 (f q)) (fun q => kVecToImagC3 (g q)) = 0 := by
  induction modes with
  | nil => rfl
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, c3RealInner_kVecToC3_imag_t1] at ih ⊢; rw [ih]; grind

private theorem modeInner_int_oe (modes : List KVec) (f g : KVec → KVec) :
    modeInner modes (fun q => kVecToImagC3 (f q)) (fun q => kVecToC3 (g q)) = 0 := by
  induction modes with
  | nil => rfl
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, c3RealInner_kVecToImagC3_real_t1] at ih ⊢; rw [ih]; grind

private theorem modeDissInner_const_kNormSq_t1 (modes : List KVec) (c : Int)
    (hc : ∀ k ∈ modes, kNormSq k = c) (u v : KVec → C3) :
    modeDissInner modes u v = (c : Rat) * modeInner modes u v := by
  induction modes with
  | nil => simp [modeDissInner, modeInner]
  | cons q rest ih =>
    simp only [modeDissInner, modeInner, List.foldr_cons, hc q (List.mem_cons_self ..)] at ih ⊢
    rw [ih (fun r hr => hc r (List.mem_cons_of_mem q hr))]; grind

-- Norms and intra-shell orthogonality (all decided in kernel in milliseconds!)
private theorem s1_e1_gram (i j : Fin 3) :
    modeInner shell1Modes (t1BasisE1 i) (t1BasisE1 j) = if i = j then 4 else 0 := by
  change modeInner shell1Modes (fun q => kVecToC3 (t1E1Int i q)) (fun q => kVecToC3 (t1E1Int j q)) = _
  rw [modeInner_int_ee]
  have h : shell1Modes.foldr (fun q acc => kDotInt (t1E1Int i q) (t1E1Int j q) + acc) 0 =
           if i = j then 4 else 0 := by revert i j; decide
  rw [h]; by_cases hij : i = j <;> simp [hij]

private theorem s1_o1_gram (i j : Fin 3) :
    modeInner shell1Modes (t1BasisO1 i) (t1BasisO1 j) = if i = j then 4 else 0 := by
  change modeInner shell1Modes (fun q => kVecToImagC3 (t1O1Int i q)) (fun q => kVecToImagC3 (t1O1Int j q)) = _
  rw [modeInner_int_oo]
  have h : shell1Modes.foldr (fun q acc => kDotInt (t1O1Int i q) (t1O1Int j q) + acc) 0 =
           if i = j then 4 else 0 := by revert i j; decide
  rw [h]; by_cases hij : i = j <;> simp [hij]

private theorem s2_e2a_gram (i j : Fin 3) :
    modeInner shell2Modes (t1BasisE2a i) (t1BasisE2a j) = if i = j then 4 else 0 := by
  change modeInner shell2Modes (fun q => kVecToC3 (t1E2aInt i q)) (fun q => kVecToC3 (t1E2aInt j q)) = _
  rw [modeInner_int_ee]
  have h : shell2Modes.foldr (fun q acc => kDotInt (t1E2aInt i q) (t1E2aInt j q) + acc) 0 =
           if i = j then 4 else 0 := by revert i j; decide
  rw [h]; by_cases hij : i = j <;> simp [hij]

private theorem s2_e2b_gram (i j : Fin 3) :
    modeInner shell2Modes (t1BasisE2b i) (t1BasisE2b j) = if i = j then 16 else 0 := by
  change modeInner shell2Modes (fun q => kVecToC3 (t1E2bInt i q)) (fun q => kVecToC3 (t1E2bInt j q)) = _
  rw [modeInner_int_ee]
  have h : shell2Modes.foldr (fun q acc => kDotInt (t1E2bInt i q) (t1E2bInt j q) + acc) 0 =
           if i = j then 16 else 0 := by revert i j; decide
  rw [h]; by_cases hij : i = j <;> simp [hij]

private theorem s2_e2a_e2b_gram (i j : Fin 3) :
    modeInner shell2Modes (t1BasisE2a i) (t1BasisE2b j) = 0 := by
  change modeInner shell2Modes (fun q => kVecToC3 (t1E2aInt i q)) (fun q => kVecToC3 (t1E2bInt j q)) = _
  rw [modeInner_int_ee]
  have h : shell2Modes.foldr (fun q acc => kDotInt (t1E2aInt i q) (t1E2bInt j q) + acc) 0 = 0 := by
    revert i j; decide
  rw [h]; simp

private theorem s2_o2a_gram (i j : Fin 3) :
    modeInner shell2Modes (t1BasisO2a i) (t1BasisO2a j) = if i = j then 8 else 0 := by
  change modeInner shell2Modes (fun q => kVecToImagC3 (t1O2aInt i q)) (fun q => kVecToImagC3 (t1O2aInt j q)) = _
  rw [modeInner_int_oo]
  have h : shell2Modes.foldr (fun q acc => kDotInt (t1O2aInt i q) (t1O2aInt j q) + acc) 0 =
           if i = j then 8 else 0 := by revert i j; decide
  rw [h]; by_cases hij : i = j <;> simp [hij]

private theorem s2_o2b_gram (i j : Fin 3) :
    modeInner shell2Modes (t1BasisO2b i) (t1BasisO2b j) = if i = j then 8 else 0 := by
  change modeInner shell2Modes (fun q => kVecToImagC3 (t1O2bInt i q)) (fun q => kVecToImagC3 (t1O2bInt j q)) = _
  rw [modeInner_int_oo]
  have h : shell2Modes.foldr (fun q acc => kDotInt (t1O2bInt i q) (t1O2bInt j q) + acc) 0 =
           if i = j then 8 else 0 := by revert i j; decide
  rw [h]; by_cases hij : i = j <;> simp [hij]

private theorem s2_o2a_o2b_gram (i j : Fin 3) :
    modeInner shell2Modes (t1BasisO2a i) (t1BasisO2b j) = 0 := by
  change modeInner shell2Modes (fun q => kVecToImagC3 (t1O2aInt i q)) (fun q => kVecToImagC3 (t1O2bInt j q)) = _
  rw [modeInner_int_oo]
  have h : shell2Modes.foldr (fun q acc => kDotInt (t1O2aInt i q) (t1O2bInt j q) + acc) 0 = 0 := by
    revert i j; decide
  rw [h]; simp

private theorem s3_e3_gram (i j : Fin 3) :
    modeInner shell3Modes (t1BasisE3 i) (t1BasisE3 j) = if i = j then 48 else 0 := by
  change modeInner shell3Modes (fun q => kVecToC3 (t1E3Int i q)) (fun q => kVecToC3 (t1E3Int j q)) = _
  rw [modeInner_int_ee]
  have h : shell3Modes.foldr (fun q acc => kDotInt (t1E3Int i q) (t1E3Int j q) + acc) 0 =
           if i = j then 48 else 0 := by revert i j; decide
  rw [h]; by_cases hij : i = j <;> simp [hij]

private theorem s3_o3_gram (i j : Fin 3) :
    modeInner shell3Modes (t1BasisO3 i) (t1BasisO3 j) = if i = j then 16 else 0 := by
  change modeInner shell3Modes (fun q => kVecToImagC3 (t1O3Int i q)) (fun q => kVecToImagC3 (t1O3Int j q)) = _
  rw [modeInner_int_oo]
  have h : shell3Modes.foldr (fun q acc => kDotInt (t1O3Int i q) (t1O3Int j q) + acc) 0 =
           if i = j then 16 else 0 := by revert i j; decide
  rw [h]; by_cases hij : i = j <;> simp [hij]

-- Parseval helper lemmas for linear combinations of Fin 3 families
private theorem c3RealInner_add_left_t1 (a b c : C3) :
    c3RealInner (c3Add a b) c = c3RealInner a c + c3RealInner b c := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases c with | mk cx cy cz =>
        cases ax; cases ay; cases az; cases bx; cases by_; cases bz; cases cx; cases cy; cases cz
        simp only [c3RealInner, c3Add, CRat.add]; grind

private theorem c3RealInner_add_right_t1 (a b c : C3) :
    c3RealInner a (c3Add b c) = c3RealInner a b + c3RealInner a c := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases c with | mk cx cy cz =>
        cases ax; cases ay; cases az; cases bx; cases by_; cases bz; cases cx; cases cy; cases cz
        simp only [c3RealInner, c3Add, CRat.add]; grind

private theorem c3RealInner_scale_left_t1 (r : Rat) (a b : C3) :
    c3RealInner (c3Scale r a) b = r * c3RealInner a b := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases ax; cases ay; cases az; cases bx; cases by_; cases bz
      simp only [c3RealInner, c3Scale]; grind

private theorem c3RealInner_scale_right_t1 (r : Rat) (a b : C3) :
    c3RealInner a (c3Scale r b) = r * c3RealInner a b := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases ax; cases ay; cases az; cases bx; cases by_; cases bz
      simp only [c3RealInner, c3Scale]; grind

private theorem modeInner_add_left_t1 (modes : List KVec) (u v w : KVec → C3) :
    modeInner modes (fun k => c3Add (u k) (v k)) w =
      modeInner modes u w + modeInner modes v w := by
  induction modes with
  | nil => simp only [modeInner, List.foldr_nil, Rat.add_zero]
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, c3RealInner_add_left_t1] at ih ⊢; rw [ih]; grind

private theorem modeInner_add_right_t1 (modes : List KVec) (u v w : KVec → C3) :
    modeInner modes u (fun k => c3Add (v k) (w k)) =
      modeInner modes u v + modeInner modes u w := by
  induction modes with
  | nil => simp only [modeInner, List.foldr_nil, Rat.add_zero]
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, c3RealInner_add_right_t1] at ih ⊢; rw [ih]; grind

private theorem modeInner_scale_left_t1 (modes : List KVec) (r : Rat) (u v : KVec → C3) :
    modeInner modes (fun k => c3Scale r (u k)) v = r * modeInner modes u v := by
  induction modes with
  | nil => simp [modeInner]
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, c3RealInner_scale_left_t1] at ih ⊢; rw [ih]; grind

private theorem modeInner_scale_right_t1 (modes : List KVec) (r : Rat) (u v : KVec → C3) :
    modeInner modes u (fun k => c3Scale r (v k)) = r * modeInner modes u v := by
  induction modes with
  | nil => simp [modeInner]
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, c3RealInner_scale_right_t1] at ih ⊢; rw [ih]; grind

private theorem modeInner_symm_t1 (modes : List KVec) (u v : KVec → C3) :
    modeInner modes u v = modeInner modes v u := by
  induction modes with
  | nil => rfl
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons] at ih ⊢
    rw [ih]; simp only [c3RealInner]; grind

private theorem modeEnergy_congr_t1 (modes : List KVec) (u v : KVec → C3)
    (h : ∀ k ∈ modes, u k = v k) : modeEnergy modes u = modeEnergy modes v := by
  induction modes with
  | nil => rfl
  | cons q rest ih =>
    simp only [modeEnergy, modeInner, List.foldr_cons, h q (List.mem_cons_self ..)] at ih ⊢
    rw [ih (fun r hr => h r (List.mem_cons_of_mem q hr))]

private theorem modeEnergy_sumFin3_orth (modes : List KVec) (c : Fin 3 → Rat)
    (b : Fin 3 → KVec → C3) (w : Rat)
    (hgram : ∀ i j : Fin 3, modeInner modes (b i) (b j) = if i = j then w else 0) :
    modeEnergy modes (fun k => sumFin3C3 (fun j => c3Scale (c j) (b j k))) =
      w * sumFin3Rat (fun j => c j * c j) := by
  simp only [modeEnergy, sumFin3C3, sumFin3Rat,
             modeInner_add_left_t1, modeInner_add_right_t1,
             modeInner_scale_left_t1, modeInner_scale_right_t1, hgram]
  simp [Fin.ext_iff]
  grind

private theorem modeInner_sumFin3_zero (modes : List KVec) (c d : Fin 3 → Rat)
    (b1 b2 : Fin 3 → KVec → C3)
    (hzero : ∀ i j : Fin 3, modeInner modes (b1 i) (b2 j) = 0) :
    modeInner modes (fun k => sumFin3C3 (fun j => c3Scale (c j) (b1 j k)))
                    (fun k => sumFin3C3 (fun j => c3Scale (d j) (b2 j k))) = 0 := by
  simp only [sumFin3C3, modeInner_add_left_t1, modeInner_add_right_t1,
             modeInner_scale_left_t1, modeInner_scale_right_t1, hzero]
  grind

private theorem modeEnergy_add_orth_t1 (modes : List KVec) (u v : KVec → C3)
    (horth : modeInner modes u v = 0) :
    modeEnergy modes (fun k => c3Add (u k) (v k)) = modeEnergy modes u + modeEnergy modes v := by
  simp only [modeEnergy, modeInner_add_left_t1, modeInner_add_right_t1]
  have hvu : modeInner modes v u = 0 := by rw [modeInner_symm_t1]; exact horth
  rw [horth, hvu]; grind

private theorem rat_sq_nonneg_t1 (x : Rat) : (0 : Rat) ≤ x * x := by
  by_cases h : (0 : Rat) ≤ x
  · exact Rat.mul_nonneg h h
  · have hnx : (0 : Rat) ≤ -x := by grind
    have hsq := Rat.mul_nonneg hnx hnx
    grind

private theorem sumFin3Rat_sq_nonneg (c : Fin 3 → Rat) :
    (0 : Rat) ≤ sumFin3Rat (fun j => c j * c j) := by
  simp only [sumFin3Rat]
  have h0 := rat_sq_nonneg_t1 (c ⟨0, by decide⟩)
  have h1 := rat_sq_nonneg_t1 (c ⟨1, by decide⟩)
  have h2 := rat_sq_nonneg_t1 (c ⟨2, by decide⟩)
  grind

private theorem actC3_zero_t1 (g : Fin 24) : actC3 g c3Zero = c3Zero := by
  simp only [actC3, matMulC3, c3Zero, CRat.zero]
  congr 1 <;> congr 1 <;> grind

private theorem actK_inv24_self_t1 (g : Fin 24) (k : KVec) :
    actK g (actK (inv24 g) k) = k := by
  rcases k with ⟨kx, ky, kz⟩
  have hmat : ∀ h : Fin 24,
      (o24Mat h).1.1 * (o24Mat (inv24 h)).1.1 + (o24Mat h).1.2.1 * (o24Mat (inv24 h)).2.1.1 + (o24Mat h).1.2.2 * (o24Mat (inv24 h)).2.2.1 = 1 ∧
      (o24Mat h).1.1 * (o24Mat (inv24 h)).1.2.1 + (o24Mat h).1.2.1 * (o24Mat (inv24 h)).2.1.2.1 + (o24Mat h).1.2.2 * (o24Mat (inv24 h)).2.2.2.1 = 0 ∧
      (o24Mat h).1.1 * (o24Mat (inv24 h)).1.2.2 + (o24Mat h).1.2.1 * (o24Mat (inv24 h)).2.1.2.2 + (o24Mat h).1.2.2 * (o24Mat (inv24 h)).2.2.2.2 = 0 ∧
      (o24Mat h).2.1.1 * (o24Mat (inv24 h)).1.1 + (o24Mat h).2.1.2.1 * (o24Mat (inv24 h)).2.1.1 + (o24Mat h).2.1.2.2 * (o24Mat (inv24 h)).2.2.1 = 0 ∧
      (o24Mat h).2.1.1 * (o24Mat (inv24 h)).1.2.1 + (o24Mat h).2.1.2.1 * (o24Mat (inv24 h)).2.1.2.1 + (o24Mat h).2.1.2.2 * (o24Mat (inv24 h)).2.2.2.1 = 1 ∧
      (o24Mat h).2.1.1 * (o24Mat (inv24 h)).1.2.2 + (o24Mat h).2.1.2.1 * (o24Mat (inv24 h)).2.1.2.2 + (o24Mat h).2.1.2.2 * (o24Mat (inv24 h)).2.2.2.2 = 0 ∧
      (o24Mat h).2.2.1 * (o24Mat (inv24 h)).1.1 + (o24Mat h).2.2.2.1 * (o24Mat (inv24 h)).2.1.1 + (o24Mat h).2.2.2.2 * (o24Mat (inv24 h)).2.2.1 = 0 ∧
      (o24Mat h).2.2.1 * (o24Mat (inv24 h)).1.2.1 + (o24Mat h).2.2.2.1 * (o24Mat (inv24 h)).2.1.2.1 + (o24Mat h).2.2.2.2 * (o24Mat (inv24 h)).2.2.2.1 = 0 ∧
      (o24Mat h).2.2.1 * (o24Mat (inv24 h)).1.2.2 + (o24Mat h).2.2.2.1 * (o24Mat (inv24 h)).2.1.2.2 + (o24Mat h).2.2.2.2 * (o24Mat (inv24 h)).2.2.2.2 = 1 := by
    decide
  rcases hmat g with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  clear hmat
  have lin' : ∀ r0 r1 r2 a0 a1 a2 b0 b1 b2 c0 c1 c2 : Int,
      r0 * (a0 * kx + a1 * ky + a2 * kz) + r1 * (b0 * kx + b1 * ky + b2 * kz) + r2 * (c0 * kx + c1 * ky + c2 * kz) =
      (r0 * a0 + r1 * b0 + r2 * c0) * kx + (r0 * a1 + r1 * b1 + r2 * c1) * ky + (r0 * a2 + r1 * b2 + r2 * c2) * kz := by
    intro r0 r1 r2 a0 a1 a2 b0 b1 b2 c0 c1 c2; grind
  simp only [actK, matMulVec, dot3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only; rw [lin', h00, h01, h02]; simp
  · dsimp only; rw [lin', h10, h11, h12]; simp
  · dsimp only; rw [lin', h20, h21, h22]; simp

private theorem actK_id_3_t1 (k : KVec) : actK (inv24 ⟨3, by decide⟩) k = k := by
  rcases k with ⟨kx, ky, kz⟩
  have h : o24Mat (inv24 ⟨3, by decide⟩) = ((1, 0, 0), (0, 1, 0), (0, 0, 1)) := by decide
  simp only [actK, matMulVec, dot3, h]
  simp

-- T1 eigenfield property: derived directly from completeness + orthogonality!
private theorem projField_t1_fix_of_shell (S : List KVec) (b : KVec → C3)
    (hS : ∀ k, (∀ g : Fin 24, actK (inv24 g) k ∈ S) ↔ k ∈ S)
    (hzero : ∀ k, k ∉ S → b k = c3Zero)
    (hfix_on : ∀ k ∈ S, projField ⟨3, by decide⟩ b k = b k) :
    ∀ k, projField ⟨3, by decide⟩ b k = b k := by
  have hinv_inv : ∀ x : Fin 24, inv24 (inv24 x) = x := by decide
  intro k
  by_cases hk : k ∈ S
  · exact hfix_on k hk
  · rw [hzero k hk]
    simp only [projField, sumFin24]
    have hact_zero : ∀ g : Fin 24, actField g b k = c3Zero := by
      intro g
      have hn : actK (inv24 g) k ∉ S := by
        intro hin
        have hback : actK g (actK (inv24 g) k) ∈ S := by
          have hmem_inv : ∀ h : Fin 24, actK (inv24 h) (actK (inv24 g) k) ∈ S :=
            (hS (actK (inv24 g) k)).mpr hin
          have := hmem_inv (inv24 g)
          rw [hinv_inv g] at this; exact this
        rw [actK_inv24_self_t1 g k] at hback; exact hk hback
      simp only [actField, hzero _ hn, actC3_zero_t1]
    have hfold :
        allFin24.foldr
          (fun g acc => c3Add (c3Scale (o24Char ⟨3, by decide⟩ (classOf24 g)) (actField g b k)) acc)
          c3Zero = c3Zero := by
      apply foldr_c3Add_zero_of_all_zero_t1
      intro g _
      rw [hact_zero g, c3Scale_zero_vec_t1]
    rw [hfold, c3Scale_zero_vec_t1]

private theorem t1_div_self_4 : (4 : Rat) / 4 = 1 := by grind
private theorem t1_div_self_8 : (8 : Rat) / 8 = 1 := by grind
private theorem t1_div_self_16 : (16 : Rat) / 16 = 1 := by grind
private theorem t1_div_self_48 : (48 : Rat) / 48 = 1 := by grind
private theorem t1_zero_div_4 : (0 : Rat) / 4 = 0 := by grind
private theorem t1_zero_div_8 : (0 : Rat) / 8 = 0 := by grind
private theorem t1_zero_div_16 : (0 : Rat) / 16 = 0 := by grind
private theorem t1_zero_div_48 : (0 : Rat) / 48 = 0 := by grind

private theorem mi_e1_o1 (i j : Fin 3) : modeInner shell1Modes (t1BasisE1 i) (t1BasisO1 j) = 0 :=
  modeInner_int_eo shell1Modes (t1E1Int i) (t1O1Int j)
private theorem mi_o1_e1 (i j : Fin 3) : modeInner shell1Modes (t1BasisO1 i) (t1BasisE1 j) = 0 :=
  modeInner_int_oe shell1Modes (t1O1Int i) (t1E1Int j)
private theorem mi_e2a_o2a (i j : Fin 3) : modeInner shell2Modes (t1BasisE2a i) (t1BasisO2a j) = 0 :=
  modeInner_int_eo shell2Modes (t1E2aInt i) (t1O2aInt j)
private theorem mi_e2a_o2b (i j : Fin 3) : modeInner shell2Modes (t1BasisE2a i) (t1BasisO2b j) = 0 :=
  modeInner_int_eo shell2Modes (t1E2aInt i) (t1O2bInt j)
private theorem mi_e2b_o2a (i j : Fin 3) : modeInner shell2Modes (t1BasisE2b i) (t1BasisO2a j) = 0 :=
  modeInner_int_eo shell2Modes (t1E2bInt i) (t1O2aInt j)
private theorem mi_e2b_o2b (i j : Fin 3) : modeInner shell2Modes (t1BasisE2b i) (t1BasisO2b j) = 0 :=
  modeInner_int_eo shell2Modes (t1E2bInt i) (t1O2bInt j)
private theorem mi_o2a_e2a (i j : Fin 3) : modeInner shell2Modes (t1BasisO2a i) (t1BasisE2a j) = 0 :=
  modeInner_int_oe shell2Modes (t1O2aInt i) (t1E2aInt j)
private theorem mi_o2a_e2b (i j : Fin 3) : modeInner shell2Modes (t1BasisO2a i) (t1BasisE2b j) = 0 :=
  modeInner_int_oe shell2Modes (t1O2aInt i) (t1E2bInt j)
private theorem mi_o2b_e2a (i j : Fin 3) : modeInner shell2Modes (t1BasisO2b i) (t1BasisE2a j) = 0 :=
  modeInner_int_oe shell2Modes (t1O2bInt i) (t1E2aInt j)
private theorem mi_o2b_e2b (i j : Fin 3) : modeInner shell2Modes (t1BasisO2b i) (t1BasisE2b j) = 0 :=
  modeInner_int_oe shell2Modes (t1O2bInt i) (t1E2bInt j)
private theorem mi_e3_o3 (i j : Fin 3) : modeInner shell3Modes (t1BasisE3 i) (t1BasisO3 j) = 0 :=
  modeInner_int_eo shell3Modes (t1E3Int i) (t1O3Int j)
private theorem mi_o3_e3 (i j : Fin 3) : modeInner shell3Modes (t1BasisO3 i) (t1BasisE3 j) = 0 :=
  modeInner_int_oe shell3Modes (t1O3Int i) (t1E3Int j)

-- -----------------------------------------------------------------------------
-- 4 Public Theorems for Part XXXIV
-- -----------------------------------------------------------------------------

/-- (1) Exact 24D real solenoidal `T1` (`ρ = 3`) basis on `shell123Modes`
    (6D on `shell1Modes`, 12D on `shell2Modes`, 6D on `shell3Modes`), given as
    8 `Fin 3`-indexed integer-coordinate families: reality, divergence-free,
    exact `T1` invariance (`projField 3 b = b`), exact energy/dissipation norms,
    and full pairwise orthogonality across all 24 basis vectors. -/
theorem abc_o24_t1_shell123_exact_basis_and_orthogonality :
    -- Reality
    (∀ j : Fin 3, ∀ k, t1BasisE1 j (kNeg k) = (t1BasisE1 j k).conj ∧
                       t1BasisO1 j (kNeg k) = (t1BasisO1 j k).conj ∧
                       t1BasisE2a j (kNeg k) = (t1BasisE2a j k).conj ∧
                       t1BasisE2b j (kNeg k) = (t1BasisE2b j k).conj ∧
                       t1BasisO2a j (kNeg k) = (t1BasisO2a j k).conj ∧
                       t1BasisO2b j (kNeg k) = (t1BasisO2b j k).conj ∧
                       t1BasisE3 j (kNeg k) = (t1BasisE3 j k).conj ∧
                       t1BasisO3 j (kNeg k) = (t1BasisO3 j k).conj) ∧
    -- Divergence-free
    (∀ j : Fin 3, ∀ k, kDotC3 k (t1BasisE1 j k) = CRat.zero ∧
                       kDotC3 k (t1BasisO1 j k) = CRat.zero ∧
                       kDotC3 k (t1BasisE2a j k) = CRat.zero ∧
                       kDotC3 k (t1BasisE2b j k) = CRat.zero ∧
                       kDotC3 k (t1BasisO2a j k) = CRat.zero ∧
                       kDotC3 k (t1BasisO2b j k) = CRat.zero ∧
                       kDotC3 k (t1BasisE3 j k) = CRat.zero ∧
                       kDotC3 k (t1BasisO3 j k) = CRat.zero) ∧
    -- Exact T1 invariance (projField 3 b = b everywhere)
    (∀ j : Fin 3, ∀ k, projField ⟨3, by decide⟩ (t1BasisE1 j) k = t1BasisE1 j k ∧
                       projField ⟨3, by decide⟩ (t1BasisO1 j) k = t1BasisO1 j k ∧
                       projField ⟨3, by decide⟩ (t1BasisE2a j) k = t1BasisE2a j k ∧
                       projField ⟨3, by decide⟩ (t1BasisE2b j) k = t1BasisE2b j k ∧
                       projField ⟨3, by decide⟩ (t1BasisO2a j) k = t1BasisO2a j k ∧
                       projField ⟨3, by decide⟩ (t1BasisO2b j) k = t1BasisO2b j k ∧
                       projField ⟨3, by decide⟩ (t1BasisE3 j) k = t1BasisE3 j k ∧
                       projField ⟨3, by decide⟩ (t1BasisO3 j) k = t1BasisO3 j k) ∧
    -- Exact Gram matrices (norms & intra-shell orthogonality)
    (∀ i j : Fin 3,
      modeInner shell1Modes (t1BasisE1 i) (t1BasisE1 j) = (if i = j then 4 else 0) ∧
      modeInner shell1Modes (t1BasisO1 i) (t1BasisO1 j) = (if i = j then 4 else 0) ∧
      modeInner shell1Modes (t1BasisE1 i) (t1BasisO1 j) = 0 ∧
      modeInner shell2Modes (t1BasisE2a i) (t1BasisE2a j) = (if i = j then 4 else 0) ∧
      modeInner shell2Modes (t1BasisE2b i) (t1BasisE2b j) = (if i = j then 16 else 0) ∧
      modeInner shell2Modes (t1BasisE2a i) (t1BasisE2b j) = 0 ∧
      modeInner shell2Modes (t1BasisO2a i) (t1BasisO2a j) = (if i = j then 8 else 0) ∧
      modeInner shell2Modes (t1BasisO2b i) (t1BasisO2b j) = (if i = j then 8 else 0) ∧
      modeInner shell2Modes (t1BasisO2a i) (t1BasisO2b j) = 0 ∧
      modeInner shell2Modes (t1BasisE2a i) (t1BasisO2a j) = 0 ∧
      modeInner shell2Modes (t1BasisE2a i) (t1BasisO2b j) = 0 ∧
      modeInner shell2Modes (t1BasisE2b i) (t1BasisO2a j) = 0 ∧
      modeInner shell2Modes (t1BasisE2b i) (t1BasisO2b j) = 0 ∧
      modeInner shell3Modes (t1BasisE3 i) (t1BasisE3 j) = (if i = j then 48 else 0) ∧
      modeInner shell3Modes (t1BasisO3 i) (t1BasisO3 j) = (if i = j then 16 else 0) ∧
      modeInner shell3Modes (t1BasisE3 i) (t1BasisO3 j) = 0) := by
  have hs1_closed : ∀ k, (∀ g : Fin 24, actK (inv24 g) k ∈ shell1Modes) ↔ k ∈ shell1Modes := by
    intro k
    refine ⟨fun h => ?_, fun hk g => shell1_o24_t1 k hk g⟩
    have := h ⟨3, by decide⟩
    rw [actK_id_3_t1 k] at this; exact this
  have hs2_closed : ∀ k, (∀ g : Fin 24, actK (inv24 g) k ∈ shell2Modes) ↔ k ∈ shell2Modes := by
    intro k
    refine ⟨fun h => ?_, fun hk g => shell2_o24_t1 k hk g⟩
    have := h ⟨3, by decide⟩
    rw [actK_id_3_t1 k] at this; exact this
  have hs3_closed : ∀ k, (∀ g : Fin 24, actK (inv24 g) k ∈ shell3Modes) ↔ k ∈ shell3Modes := by
    intro k
    refine ⟨fun h => ?_, fun hk g => shell3_o24_t1 k hk g⟩
    have := h ⟨3, by decide⟩
    rw [actK_id_3_t1 k] at this; exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j k
    exact ⟨t1E1_real j k, t1O1_real j k, t1E2a_real j k, t1E2b_real j k,
           t1O2a_real j k, t1O2b_real j k, t1E3_real j k, t1O3_real j k⟩
  · intro j k
    exact ⟨t1E1_div j k, t1O1_div j k, t1E2a_div j k, t1E2b_div j k,
           t1O2a_div j k, t1O2b_div j k, t1E3_div j k, t1O3_div j k⟩
  · intro j k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply projField_t1_fix_of_shell shell1Modes _ hs1_closed (t1E1_zero_out j) _ k
      intro q hq; rw [shell1_t1_completeness _ (t1E1_real j) (t1E1_div j) q hq]
      simp only [t1LinComb1, t1CoordE1, t1CoordO1, sumFin3C3]
      simp only [modeInner_restrict_s1 _ (fun r hr => t1E1_zero_out _ r (shell1_disj_s2 r hr))
                                         (fun r hr => t1E1_zero_out _ r (shell1_disj_s3 r hr)),
                 modeInner_restrict_s1 _ (fun r hr => t1O1_zero_out _ r (shell1_disj_s2 r hr))
                                         (fun r hr => t1O1_zero_out _ r (shell1_disj_s3 r hr)),
                 s1_e1_gram]
      simp only [mi_e1_o1]
      match j with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        simp [t1_div_self_4, t1_zero_div_4, c3Scale_zero_left_t1, c3Scale_one_t1, c3Add_zero_left_t1, c3Add_zero_right_t1]
    · apply projField_t1_fix_of_shell shell1Modes _ hs1_closed (t1O1_zero_out j) _ k
      intro q hq; rw [shell1_t1_completeness _ (t1O1_real j) (t1O1_div j) q hq]
      simp only [t1LinComb1, t1CoordE1, t1CoordO1, sumFin3C3]
      simp only [modeInner_restrict_s1 _ (fun r hr => t1E1_zero_out _ r (shell1_disj_s2 r hr))
                                         (fun r hr => t1E1_zero_out _ r (shell1_disj_s3 r hr)),
                 modeInner_restrict_s1 _ (fun r hr => t1O1_zero_out _ r (shell1_disj_s2 r hr))
                                         (fun r hr => t1O1_zero_out _ r (shell1_disj_s3 r hr)),
                 s1_o1_gram]
      simp only [mi_o1_e1]
      match j with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        simp [t1_div_self_4, t1_zero_div_4, c3Scale_zero_left_t1, c3Scale_one_t1, c3Add_zero_left_t1, c3Add_zero_right_t1]
    · apply projField_t1_fix_of_shell shell2Modes _ hs2_closed (t1E2a_zero_out j) _ k
      intro q hq; rw [shell2_t1_completeness _ (t1E2a_real j) (t1E2a_div j) q hq]
      simp only [t1LinComb2, t1CoordE2a, t1CoordE2b, t1CoordO2a, t1CoordO2b, sumFin3C3]
      simp only [modeInner_restrict_s2 _ (fun r hr => t1E2a_zero_out _ r (shell2_disj_s1 r hr))
                                         (fun r hr => t1E2a_zero_out _ r (shell2_disj_s3 r hr)),
                 modeInner_restrict_s2 _ (fun r hr => t1E2b_zero_out _ r (shell2_disj_s1 r hr))
                                         (fun r hr => t1E2b_zero_out _ r (shell2_disj_s3 r hr)),
                 modeInner_restrict_s2 _ (fun r hr => t1O2a_zero_out _ r (shell2_disj_s1 r hr))
                                         (fun r hr => t1O2a_zero_out _ r (shell2_disj_s3 r hr)),
                 modeInner_restrict_s2 _ (fun r hr => t1O2b_zero_out _ r (shell2_disj_s1 r hr))
                                         (fun r hr => t1O2b_zero_out _ r (shell2_disj_s3 r hr)),
                 s2_e2a_gram, s2_e2a_e2b_gram]
      simp only [mi_e2a_o2a, mi_e2a_o2b]
      match j with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        simp [t1_div_self_4, t1_zero_div_4, t1_zero_div_8, t1_zero_div_16, c3Scale_zero_left_t1, c3Scale_one_t1, c3Add_zero_left_t1, c3Add_zero_right_t1]
    · apply projField_t1_fix_of_shell shell2Modes _ hs2_closed (t1E2b_zero_out j) _ k
      intro q hq; rw [shell2_t1_completeness _ (t1E2b_real j) (t1E2b_div j) q hq]
      simp only [t1LinComb2, t1CoordE2a, t1CoordE2b, t1CoordO2a, t1CoordO2b, sumFin3C3]
      simp only [modeInner_restrict_s2 _ (fun r hr => t1E2a_zero_out _ r (shell2_disj_s1 r hr))
                                         (fun r hr => t1E2a_zero_out _ r (shell2_disj_s3 r hr)),
                 modeInner_restrict_s2 _ (fun r hr => t1E2b_zero_out _ r (shell2_disj_s1 r hr))
                                         (fun r hr => t1E2b_zero_out _ r (shell2_disj_s3 r hr)),
                 modeInner_restrict_s2 _ (fun r hr => t1O2a_zero_out _ r (shell2_disj_s1 r hr))
                                         (fun r hr => t1O2a_zero_out _ r (shell2_disj_s3 r hr)),
                 modeInner_restrict_s2 _ (fun r hr => t1O2b_zero_out _ r (shell2_disj_s1 r hr))
                                         (fun r hr => t1O2b_zero_out _ r (shell2_disj_s3 r hr)),
                 s2_e2b_gram]
      have hba : ∀ i : Fin 3, modeInner shell2Modes (t1BasisE2b j) (t1BasisE2a i) = 0 := by
        intro i; rw [modeInner_symm_t1]; exact s2_e2a_e2b_gram i j
      simp only [hba, mi_e2b_o2a, mi_e2b_o2b]
      match j with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        simp [t1_div_self_16, t1_zero_div_4, t1_zero_div_8, t1_zero_div_16, c3Scale_zero_left_t1, c3Scale_one_t1, c3Add_zero_left_t1, c3Add_zero_right_t1]
    · apply projField_t1_fix_of_shell shell2Modes _ hs2_closed (t1O2a_zero_out j) _ k
      intro q hq; rw [shell2_t1_completeness _ (t1O2a_real j) (t1O2a_div j) q hq]
      simp only [t1LinComb2, t1CoordE2a, t1CoordE2b, t1CoordO2a, t1CoordO2b, sumFin3C3]
      simp only [modeInner_restrict_s2 _ (fun r hr => t1E2a_zero_out _ r (shell2_disj_s1 r hr))
                                         (fun r hr => t1E2a_zero_out _ r (shell2_disj_s3 r hr)),
                 modeInner_restrict_s2 _ (fun r hr => t1E2b_zero_out _ r (shell2_disj_s1 r hr))
                                         (fun r hr => t1E2b_zero_out _ r (shell2_disj_s3 r hr)),
                 modeInner_restrict_s2 _ (fun r hr => t1O2a_zero_out _ r (shell2_disj_s1 r hr))
                                         (fun r hr => t1O2a_zero_out _ r (shell2_disj_s3 r hr)),
                 modeInner_restrict_s2 _ (fun r hr => t1O2b_zero_out _ r (shell2_disj_s1 r hr))
                                         (fun r hr => t1O2b_zero_out _ r (shell2_disj_s3 r hr)),
                 s2_o2a_gram, s2_o2a_o2b_gram]
      simp only [mi_o2a_e2a, mi_o2a_e2b]
      match j with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        simp [t1_div_self_8, t1_zero_div_4, t1_zero_div_8, t1_zero_div_16, c3Scale_zero_left_t1, c3Scale_one_t1, c3Add_zero_left_t1, c3Add_zero_right_t1]
    · apply projField_t1_fix_of_shell shell2Modes _ hs2_closed (t1O2b_zero_out j) _ k
      intro q hq; rw [shell2_t1_completeness _ (t1O2b_real j) (t1O2b_div j) q hq]
      simp only [t1LinComb2, t1CoordE2a, t1CoordE2b, t1CoordO2a, t1CoordO2b, sumFin3C3]
      simp only [modeInner_restrict_s2 _ (fun r hr => t1E2a_zero_out _ r (shell2_disj_s1 r hr))
                                         (fun r hr => t1E2a_zero_out _ r (shell2_disj_s3 r hr)),
                 modeInner_restrict_s2 _ (fun r hr => t1E2b_zero_out _ r (shell2_disj_s1 r hr))
                                         (fun r hr => t1E2b_zero_out _ r (shell2_disj_s3 r hr)),
                 modeInner_restrict_s2 _ (fun r hr => t1O2a_zero_out _ r (shell2_disj_s1 r hr))
                                         (fun r hr => t1O2a_zero_out _ r (shell2_disj_s3 r hr)),
                 modeInner_restrict_s2 _ (fun r hr => t1O2b_zero_out _ r (shell2_disj_s1 r hr))
                                         (fun r hr => t1O2b_zero_out _ r (shell2_disj_s3 r hr)),
                 s2_o2b_gram]
      have hba : ∀ i : Fin 3, modeInner shell2Modes (t1BasisO2b j) (t1BasisO2a i) = 0 := by
        intro i; rw [modeInner_symm_t1]; exact s2_o2a_o2b_gram i j
      simp only [hba, mi_o2b_e2a, mi_o2b_e2b]
      match j with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        simp [t1_div_self_8, t1_zero_div_4, t1_zero_div_8, t1_zero_div_16, c3Scale_zero_left_t1, c3Scale_one_t1, c3Add_zero_left_t1, c3Add_zero_right_t1]
    · apply projField_t1_fix_of_shell shell3Modes _ hs3_closed (t1E3_zero_out j) _ k
      intro q hq; rw [shell3_t1_completeness _ (t1E3_real j) (t1E3_div j) q hq]
      simp only [t1LinComb3, t1CoordE3, t1CoordO3, sumFin3C3]
      simp only [modeInner_restrict_s3 _ (fun r hr => t1E3_zero_out _ r (shell3_disj_s1 r hr))
                                         (fun r hr => t1E3_zero_out _ r (shell3_disj_s2 r hr)),
                 modeInner_restrict_s3 _ (fun r hr => t1O3_zero_out _ r (shell3_disj_s1 r hr))
                                         (fun r hr => t1O3_zero_out _ r (shell3_disj_s2 r hr)),
                 s3_e3_gram]
      simp only [mi_e3_o3]
      match j with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        simp [t1_div_self_48, t1_zero_div_16, t1_zero_div_48, c3Scale_zero_left_t1, c3Scale_one_t1, c3Add_zero_left_t1, c3Add_zero_right_t1]
    · apply projField_t1_fix_of_shell shell3Modes _ hs3_closed (t1O3_zero_out j) _ k
      intro q hq; rw [shell3_t1_completeness _ (t1O3_real j) (t1O3_div j) q hq]
      simp only [t1LinComb3, t1CoordE3, t1CoordO3, sumFin3C3]
      simp only [modeInner_restrict_s3 _ (fun r hr => t1E3_zero_out _ r (shell3_disj_s1 r hr))
                                         (fun r hr => t1E3_zero_out _ r (shell3_disj_s2 r hr)),
                 modeInner_restrict_s3 _ (fun r hr => t1O3_zero_out _ r (shell3_disj_s1 r hr))
                                         (fun r hr => t1O3_zero_out _ r (shell3_disj_s2 r hr)),
                 s3_o3_gram]
      simp only [mi_o3_e3]
      match j with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        simp [t1_div_self_16, t1_zero_div_16, t1_zero_div_48, c3Scale_zero_left_t1, c3Scale_one_t1, c3Add_zero_left_t1, c3Add_zero_right_t1]
  · intro i j
    exact ⟨s1_e1_gram i j, s1_o1_gram i j, mi_e1_o1 i j,
           s2_e2a_gram i j, s2_e2b_gram i j, s2_e2a_e2b_gram i j,
           s2_o2a_gram i j, s2_o2b_gram i j, s2_o2a_o2b_gram i j,
           mi_e2a_o2a i j, mi_e2a_o2b i j,
           mi_e2b_o2a i j, mi_e2b_o2b i j,
           s3_e3_gram i j, s3_o3_gram i j, mi_e3_o3 i j⟩

/-- (2) Complete real solenoidal `T1` (`ρ = 3`) decomposition on `shell123Modes`:
    for every real divergence-free Fourier field `u`, `projField 3 u` equals the
    explicit 24-term linear combination `t1LinComb u` on all 26 modes of
    `shell123Modes`. -/
theorem abc_o24_shell123_t1_real_solenoidal_completeness (u : KVec → C3)
    (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    ∀ k ∈ shell123Modes, projField ⟨3, by decide⟩ u k = t1LinComb u k := by
  intro k hk
  simp only [shell123Modes, List.mem_append] at hk
  rcases hk with (h1 | h2) | h3
  · rw [shell1_t1_completeness u hReal hDiv k h1]
    simp only [t1LinComb, t1LinComb2, t1LinComb3, sumFin3C3,
               t1E2a_zero_out _ k (shell2_disj_s1 k h1),
               t1E2b_zero_out _ k (shell2_disj_s1 k h1),
               t1O2a_zero_out _ k (shell2_disj_s1 k h1),
               t1O2b_zero_out _ k (shell2_disj_s1 k h1),
               t1E3_zero_out _ k (shell3_disj_s1 k h1),
               t1O3_zero_out _ k (shell3_disj_s1 k h1),
               c3Scale_zero_vec_t1, c3Add_zero_right_t1]
  · rw [shell2_t1_completeness u hReal hDiv k h2]
    simp only [t1LinComb, t1LinComb1, t1LinComb3, sumFin3C3,
               t1E1_zero_out _ k (shell1_disj_s2 k h2),
               t1O1_zero_out _ k (shell1_disj_s2 k h2),
               t1E3_zero_out _ k (shell3_disj_s2 k h2),
               t1O3_zero_out _ k (shell3_disj_s2 k h2),
               c3Scale_zero_vec_t1, c3Add_zero_left_t1, c3Add_zero_right_t1]
  · rw [shell3_t1_completeness u hReal hDiv k h3]
    simp only [t1LinComb, t1LinComb1, t1LinComb2, sumFin3C3,
               t1E1_zero_out _ k (shell1_disj_s3 k h3),
               t1O1_zero_out _ k (shell1_disj_s3 k h3),
               t1E2a_zero_out _ k (shell2_disj_s3 k h3),
               t1E2b_zero_out _ k (shell2_disj_s3 k h3),
               t1O2a_zero_out _ k (shell2_disj_s3 k h3),
               t1O2b_zero_out _ k (shell2_disj_s3 k h3),
               c3Scale_zero_vec_t1, c3Add_zero_left_t1, c3Add_zero_right_t1]

/-- (3) Exact coordinate Parseval formulas for `modeEnergy` and `modeDiss` of
    `projField 3 u` (`T1`, 24D) on `shell1Modes`, `shell2Modes`, `shell3Modes`,
    and `shell123Modes`, together with the sharp spectral bounds
    `E(P_{T1} u) ≤ D(P_{T1} u) ≤ 3 E(P_{T1} u)`. -/
theorem abc_o24_shell123_t1_exact_parseval (u : KVec → C3)
    (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    let e1 := 4 * sumFin3Rat (fun j => t1CoordE1 j u * t1CoordE1 j u) +
              4 * sumFin3Rat (fun j => t1CoordO1 j u * t1CoordO1 j u)
    let e2 := 4 * sumFin3Rat (fun j => t1CoordE2a j u * t1CoordE2a j u) +
              16 * sumFin3Rat (fun j => t1CoordE2b j u * t1CoordE2b j u) +
              8 * sumFin3Rat (fun j => t1CoordO2a j u * t1CoordO2a j u) +
              8 * sumFin3Rat (fun j => t1CoordO2b j u * t1CoordO2b j u)
    let e3 := 48 * sumFin3Rat (fun j => t1CoordE3 j u * t1CoordE3 j u) +
              16 * sumFin3Rat (fun j => t1CoordO3 j u * t1CoordO3 j u)
    modeEnergy shell1Modes (projField ⟨3, by decide⟩ u) = e1 ∧
    modeEnergy shell2Modes (projField ⟨3, by decide⟩ u) = e2 ∧
    modeEnergy shell3Modes (projField ⟨3, by decide⟩ u) = e3 ∧
    modeEnergy shell123Modes (projField ⟨3, by decide⟩ u) = e1 + e2 + e3 ∧
    modeDiss shell123Modes (projField ⟨3, by decide⟩ u) = e1 + 2 * e2 + 3 * e3 ∧
    modeEnergy shell123Modes (projField ⟨3, by decide⟩ u) ≤
      modeDiss shell123Modes (projField ⟨3, by decide⟩ u) ∧
    modeDiss shell123Modes (projField ⟨3, by decide⟩ u) ≤
      3 * modeEnergy shell123Modes (projField ⟨3, by decide⟩ u) := by
  have hE1 : modeEnergy shell1Modes (projField ⟨3, by decide⟩ u) =
      4 * sumFin3Rat (fun j => t1CoordE1 j u * t1CoordE1 j u) +
      4 * sumFin3Rat (fun j => t1CoordO1 j u * t1CoordO1 j u) := by
    rw [modeEnergy_congr_t1 shell1Modes _ (t1LinComb1 u) (shell1_t1_completeness u hReal hDiv)]
    have h_eo : modeInner shell1Modes
        (fun k => sumFin3C3 (fun j => c3Scale (t1CoordE1 j u) (t1BasisE1 j k)))
        (fun k => sumFin3C3 (fun j => c3Scale (t1CoordO1 j u) (t1BasisO1 j k))) = 0 :=
      modeInner_sumFin3_zero _ _ _ _ _ mi_e1_o1
    rw [show t1LinComb1 u = fun k =>
          c3Add (sumFin3C3 (fun j => c3Scale (t1CoordE1 j u) (t1BasisE1 j k)))
                (sumFin3C3 (fun j => c3Scale (t1CoordO1 j u) (t1BasisO1 j k))) from rfl,
        modeEnergy_add_orth_t1 shell1Modes _ _ h_eo,
        modeEnergy_sumFin3_orth shell1Modes _ _ 4 s1_e1_gram,
        modeEnergy_sumFin3_orth shell1Modes _ _ 4 s1_o1_gram]
  have hE2 : modeEnergy shell2Modes (projField ⟨3, by decide⟩ u) =
      4 * sumFin3Rat (fun j => t1CoordE2a j u * t1CoordE2a j u) +
      16 * sumFin3Rat (fun j => t1CoordE2b j u * t1CoordE2b j u) +
      8 * sumFin3Rat (fun j => t1CoordO2a j u * t1CoordO2a j u) +
      8 * sumFin3Rat (fun j => t1CoordO2b j u * t1CoordO2b j u) := by
    rw [modeEnergy_congr_t1 shell2Modes _ (t1LinComb2 u) (shell2_t1_completeness u hReal hDiv)]
    have h_eo : modeInner shell2Modes
        (fun k => c3Add (sumFin3C3 (fun j => c3Scale (t1CoordE2a j u) (t1BasisE2a j k)))
                        (sumFin3C3 (fun j => c3Scale (t1CoordE2b j u) (t1BasisE2b j k))))
        (fun k => c3Add (sumFin3C3 (fun j => c3Scale (t1CoordO2a j u) (t1BasisO2a j k)))
                        (sumFin3C3 (fun j => c3Scale (t1CoordO2b j u) (t1BasisO2b j k)))) = 0 := by
      simp only [modeInner_add_left_t1, modeInner_add_right_t1,
                 modeInner_sumFin3_zero _ _ _ _ _ mi_e2a_o2a,
                 modeInner_sumFin3_zero _ _ _ _ _ mi_e2a_o2b,
                 modeInner_sumFin3_zero _ _ _ _ _ mi_e2b_o2a,
                 modeInner_sumFin3_zero _ _ _ _ _ mi_e2b_o2b]
      simp only [Rat.add_zero]
    rw [show t1LinComb2 u = fun k =>
          c3Add (c3Add (sumFin3C3 (fun j => c3Scale (t1CoordE2a j u) (t1BasisE2a j k)))
                       (sumFin3C3 (fun j => c3Scale (t1CoordE2b j u) (t1BasisE2b j k))))
                (c3Add (sumFin3C3 (fun j => c3Scale (t1CoordO2a j u) (t1BasisO2a j k)))
                       (sumFin3C3 (fun j => c3Scale (t1CoordO2b j u) (t1BasisO2b j k)))) from rfl,
        modeEnergy_add_orth_t1 shell2Modes _ _ h_eo,
        modeEnergy_add_orth_t1 shell2Modes _ _ (modeInner_sumFin3_zero _ _ _ _ _ s2_e2a_e2b_gram),
        modeEnergy_add_orth_t1 shell2Modes _ _ (modeInner_sumFin3_zero _ _ _ _ _ s2_o2a_o2b_gram),
        modeEnergy_sumFin3_orth shell2Modes _ _ 4 s2_e2a_gram,
        modeEnergy_sumFin3_orth shell2Modes _ _ 16 s2_e2b_gram,
        modeEnergy_sumFin3_orth shell2Modes _ _ 8 s2_o2a_gram,
        modeEnergy_sumFin3_orth shell2Modes _ _ 8 s2_o2b_gram]
    grind
  have hE3 : modeEnergy shell3Modes (projField ⟨3, by decide⟩ u) =
      48 * sumFin3Rat (fun j => t1CoordE3 j u * t1CoordE3 j u) +
      16 * sumFin3Rat (fun j => t1CoordO3 j u * t1CoordO3 j u) := by
    rw [modeEnergy_congr_t1 shell3Modes _ (t1LinComb3 u) (shell3_t1_completeness u hReal hDiv)]
    have h_eo : modeInner shell3Modes
        (fun k => sumFin3C3 (fun j => c3Scale (t1CoordE3 j u) (t1BasisE3 j k)))
        (fun k => sumFin3C3 (fun j => c3Scale (t1CoordO3 j u) (t1BasisO3 j k))) = 0 :=
      modeInner_sumFin3_zero _ _ _ _ _ mi_e3_o3
    rw [show t1LinComb3 u = fun k =>
          c3Add (sumFin3C3 (fun j => c3Scale (t1CoordE3 j u) (t1BasisE3 j k)))
                (sumFin3C3 (fun j => c3Scale (t1CoordO3 j u) (t1BasisO3 j k))) from rfl,
        modeEnergy_add_orth_t1 shell3Modes _ _ h_eo,
        modeEnergy_sumFin3_orth shell3Modes _ _ 48 s3_e3_gram,
        modeEnergy_sumFin3_orth shell3Modes _ _ 16 s3_o3_gram]
  have hD1 : modeDiss shell1Modes (projField ⟨3, by decide⟩ u) =
      1 * modeEnergy shell1Modes (projField ⟨3, by decide⟩ u) := by
    change modeDissInner shell1Modes _ _ = 1 * modeInner shell1Modes _ _
    exact modeDissInner_const_kNormSq_t1 shell1Modes 1 shell1_kNormSq_t1 _ _
  have hD2 : modeDiss shell2Modes (projField ⟨3, by decide⟩ u) =
      2 * modeEnergy shell2Modes (projField ⟨3, by decide⟩ u) := by
    change modeDissInner shell2Modes _ _ = 2 * modeInner shell2Modes _ _
    exact modeDissInner_const_kNormSq_t1 shell2Modes 2 shell2_kNormSq_t1 _ _
  have hD3 : modeDiss shell3Modes (projField ⟨3, by decide⟩ u) =
      3 * modeEnergy shell3Modes (projField ⟨3, by decide⟩ u) := by
    change modeDissInner shell3Modes _ _ = 3 * modeInner shell3Modes _ _
    exact modeDissInner_const_kNormSq_t1 shell3Modes 3 shell3_kNormSq_t1 _ _
  have hE123 : modeEnergy shell123Modes (projField ⟨3, by decide⟩ u) =
      modeEnergy shell1Modes (projField ⟨3, by decide⟩ u) +
      modeEnergy shell2Modes (projField ⟨3, by decide⟩ u) +
      modeEnergy shell3Modes (projField ⟨3, by decide⟩ u) := by
    change modeInner (shell1Modes ++ shell2Modes ++ shell3Modes) _ _ = _
    simp only [modeInner_append_t1]; rfl
  have hD123 : modeDiss shell123Modes (projField ⟨3, by decide⟩ u) =
      modeDiss shell1Modes (projField ⟨3, by decide⟩ u) +
      modeDiss shell2Modes (projField ⟨3, by decide⟩ u) +
      modeDiss shell3Modes (projField ⟨3, by decide⟩ u) := by
    change modeDissInner (shell1Modes ++ shell2Modes ++ shell3Modes) _ _ = _
    simp only [modeDissInner_append_t1]; rfl
  have he1_nn : (0 : Rat) ≤ modeEnergy shell1Modes (projField ⟨3, by decide⟩ u) := by
    rw [hE1]
    have a := sumFin3Rat_sq_nonneg (fun j => t1CoordE1 j u)
    have b := sumFin3Rat_sq_nonneg (fun j => t1CoordO1 j u)
    grind
  have he2_nn : (0 : Rat) ≤ modeEnergy shell2Modes (projField ⟨3, by decide⟩ u) := by
    rw [hE2]
    have a := sumFin3Rat_sq_nonneg (fun j => t1CoordE2a j u)
    have b := sumFin3Rat_sq_nonneg (fun j => t1CoordE2b j u)
    have c := sumFin3Rat_sq_nonneg (fun j => t1CoordO2a j u)
    have d := sumFin3Rat_sq_nonneg (fun j => t1CoordO2b j u)
    grind
  have he3_nn : (0 : Rat) ≤ modeEnergy shell3Modes (projField ⟨3, by decide⟩ u) := by
    rw [hE3]
    have a := sumFin3Rat_sq_nonneg (fun j => t1CoordE3 j u)
    have b := sumFin3Rat_sq_nonneg (fun j => t1CoordO3 j u)
    grind
  refine ⟨hE1, hE2, hE3, ?_, ?_, ?_, ?_⟩
  · rw [hE123, hE1, hE2, hE3]
  · rw [hD123, hD1, hD2, hD3, hE1, hE2, hE3]; grind
  · rw [hE123, hD123, hD1, hD2, hD3]; grind
  · rw [hE123, hD123, hD1, hD2, hD3]; grind

/-- (4) Combined `A1 ⊕ A2 ⊕ E ⊕ T1` (`0 + 2 + 8 + 24 = 34D` of `52D`) end-to-end
    bridge on `shell123Modes`, pairing Part XXXIV's complete `T1` decomposition
    with Part XXXIII (`A1 ⊕ A2 ⊕ E`) and the `ν > mu22` (`Re < 1.616185`)
    uniqueness and discrete Gronwall decay theorems. -/
theorem abc_o24_shell123_a1_a2_e_t1_combined_end_to_end_Re_lt_1616185
    (g : Fin 24) (k : KVec) (w : C3)
    (ρ σ : Fin 5)
    (v : KVec → C3) (nu : Rat)
    (c : O24ProjectedCert shell123Modes v)
    (hnu : mu22 < nu)
    (hRealV : ∀ q, v (kNeg q) = (v q).conj)
    (hDivAll : ∀ q, kDotC3 q (v q) = CRat.zero)
    (hSteady : nu * fourierDiss shell123Modes v +
      (trilinearAdvection shell123Modes v v v).re -
      c.B_S.eval v v ≤ 0)
    (vseq : Nat → KVec → C3) (dt : Rat)
    (cseq : ∀ n, O24ProjectedCert shell123Modes (vseq n))
    (hdt : (0 : Rat) < dt)
    (hRealSeq : ∀ n q, vseq n (kNeg q) = (vseq n q).conj)
    (hDivSeq : ∀ n, ∀ q ∈ shell123Modes, kDotC3 q (vseq n q) = CRat.zero)
    (hbal : ∀ n : Nat,
      fourierEnergy shell123Modes (vseq (n + 1)) - fourierEnergy shell123Modes (vseq n) ≤
        -2 * dt * (nu * fourierDiss shell123Modes (vseq (n + 1)) +
          (trilinearAdvection shell123Modes (vseq (n + 1)) (vseq (n + 1)) (vseq (n + 1))).re -
          (cseq (n + 1)).B_S.eval (vseq (n + 1)) (vseq (n + 1)))) :
    let rate : Rat := 2 * (nu - mu22)
    (∀ q ∈ shell123Modes,
      c3Add (c3Add (c3Add (projField ⟨0, by decide⟩ v q) (projField ⟨1, by decide⟩ v q))
                   (projField ⟨2, by decide⟩ v q))
            (projField ⟨3, by decide⟩ v q) =
      c3Add (c3Add (c3Add (c3Scale (a2Coord1 v) (a2Basis q))
                          (c3Scale (a2Coord2 v) (a2BasisOdd q)))
                   (eLinComb v q))
            (t1LinComb v q)) ∧
    (modeEnergy shell123Modes (projField ⟨3, by decide⟩ v) =
       (4 * sumFin3Rat (fun j => t1CoordE1 j v * t1CoordE1 j v) +
        4 * sumFin3Rat (fun j => t1CoordO1 j v * t1CoordO1 j v)) +
       (4 * sumFin3Rat (fun j => t1CoordE2a j v * t1CoordE2a j v) +
        16 * sumFin3Rat (fun j => t1CoordE2b j v * t1CoordE2b j v) +
        8 * sumFin3Rat (fun j => t1CoordO2a j v * t1CoordO2a j v) +
        8 * sumFin3Rat (fun j => t1CoordO2b j v * t1CoordO2b j v)) +
       (48 * sumFin3Rat (fun j => t1CoordE3 j v * t1CoordE3 j v) +
        16 * sumFin3Rat (fun j => t1CoordO3 j v * t1CoordO3 j v)) ∧
     modeDiss shell123Modes (projField ⟨3, by decide⟩ v) =
       (4 * sumFin3Rat (fun j => t1CoordE1 j v * t1CoordE1 j v) +
        4 * sumFin3Rat (fun j => t1CoordO1 j v * t1CoordO1 j v)) +
       2 * (4 * sumFin3Rat (fun j => t1CoordE2a j v * t1CoordE2a j v) +
            16 * sumFin3Rat (fun j => t1CoordE2b j v * t1CoordE2b j v) +
            8 * sumFin3Rat (fun j => t1CoordO2a j v * t1CoordO2a j v) +
            8 * sumFin3Rat (fun j => t1CoordO2b j v * t1CoordO2b j v)) +
       3 * (48 * sumFin3Rat (fun j => t1CoordE3 j v * t1CoordE3 j v) +
            16 * sumFin3Rat (fun j => t1CoordO3 j v * t1CoordO3 j v))) ∧
    ((nu - mu22) * fourierEnergy shell123Modes v ≤
       nu * fourierDiss shell123Modes v - c.B_S.eval v v ∧
     trilinearAdvection shell123Modes v v v = CRat.zero ∧
     fourierDiss shell123Modes v = 0 ∧
     fourierEnergy shell123Modes v = 0) ∧
    ((0 : Rat) < rate ∧
     ∀ n : Nat, (1 + rate * dt) ^ n * fourierEnergy shell123Modes (vseq n) ≤
       fourierEnergy shell123Modes (vseq 0)) := by
  have ht1 := abc_o24_shell123_t1_real_solenoidal_completeness v hRealV hDivAll
  have hpt1 := abc_o24_shell123_t1_exact_parseval v hRealV hDivAll
  have h33 := abc_o24_shell123_a1_a2_e_combined_end_to_end_Re_lt_1616185
    g k w ρ σ v nu c hnu hRealV hDivAll hSteady
    vseq dt cseq hdt hRealSeq hDivSeq hbal
  have hsum_eq : ∀ q ∈ shell123Modes,
      c3Add (c3Add (c3Add (projField ⟨0, by decide⟩ v q) (projField ⟨1, by decide⟩ v q))
                   (projField ⟨2, by decide⟩ v q))
            (projField ⟨3, by decide⟩ v q) =
      c3Add (c3Add (c3Add (c3Scale (a2Coord1 v) (a2Basis q))
                          (c3Scale (a2Coord2 v) (a2BasisOdd q)))
                   (eLinComb v q))
            (t1LinComb v q) := by
    intro q hq
    rw [h33.1 q hq, ht1 q hq]
  exact ⟨hsum_eq, ⟨hpt1.2.2.2.1, hpt1.2.2.2.2.1⟩, h33.2.2.2.1, h33.2.2.2.2⟩

end M6Part34O24ConcreteT1IrrepShell123

-- Axiom audits for all 4 public theorems in Part XXXIV
#print axioms M6Part34O24ConcreteT1IrrepShell123.abc_o24_t1_shell123_exact_basis_and_orthogonality
#print axioms M6Part34O24ConcreteT1IrrepShell123.abc_o24_shell123_t1_real_solenoidal_completeness
#print axioms M6Part34O24ConcreteT1IrrepShell123.abc_o24_shell123_t1_exact_parseval
#print axioms M6Part34O24ConcreteT1IrrepShell123.abc_o24_shell123_a1_a2_e_t1_combined_end_to_end_Re_lt_1616185

-- =============================================================================
-- Part XXXV: Concrete O24 T2 (ρ = 4) Irrep Basis, Orthogonality, Completeness,
-- Exact Coordinate Parseval on shell123Modes (18D = 6 + 6 + 6), and
-- Full 52D/52D Real Solenoidal Reconstruction + Parseval Milestone
-- =============================================================================

namespace M6Part35O24ConcreteT2IrrepShell123

open NS.SerrinSOSCertC
open NS.SerrinSOSCertC.M6Part23FourierEnergyBridge
open M6Part25O24ParsevalProjection
open M6Part26O24ConcreteLatticeAction
open M6Part27O24ConcreteProjectorAverage
open M6Part28O24ConcreteParsevalAndA2
open M6Part29O24ConcreteShells123
open M6Part30O24ConcreteA2BasisExtraction
open M6Part31O24ConcreteA2Shell2Completeness
open M6Part32O24ConcreteA1BasisAndCompleteness
open M6Part33O24ConcreteEIrrepShell123
open M6Part34O24ConcreteT1IrrepShell123

/-- Integer character value `χ_{T2}(g) ∈ {-1, 0, 1, 3}` for irrep `T2` (`ρ = 4`). -/
def chiT2Int (g : Fin 24) : Int :=
  match (classOf24 g).val with
  | 0 => 3
  | 1 => 0
  | 2 => -1
  | 3 => -1
  | _ => 1

/-- Partial `T2` (`ρ = 4`, `χ_{T2} = (3, 0, -1, -1, 1)`) projector matrix
    `∑_{g ∈ O24, g⁻¹ k = k'} χ_{T2}(g) R_g`. -/
def partialMatT2 (k k' : KVec) : Mat3 :=
  allFin24.foldr
    (fun g acc =>
      if actK (inv24 g) k == k' then
        matAdd (matScaleInt (chiT2Int g) (o24Mat g)) acc
      else acc)
    zeroMat3

-- -----------------------------------------------------------------------------
-- Compact Fin 3 integer vector & basis-family definitions (18 basis vectors)
-- Shell 1: 6D (3 even + 3 odd)
-- Shell 2: 6D (3 even + 3 odd)
-- Shell 3: 6D (3 even + 3 odd)
-- -----------------------------------------------------------------------------

/-- Quadratic inner product `(yz, zx, xy) · (y'z', z'x', x'y')` used in the
    longitudinal residual on shells 2 and 3. -/
def t2QuadDot (a b : KVec) : Int :=
  a.2.1 * a.2.2 * b.2.1 * b.2.2 +
  a.2.2 * a.1 * b.2.2 * b.1 +
  a.1 * a.2.1 * b.1 * b.2.1

/-- Exact longitudinal integer coefficient on shell 2. -/
def t2Long2 (a b : KVec) : Int :=
  let q := t2QuadDot a b
  2 * q + (2 * q * q - 1) * kDotInt a b

/-- Shell-1 even `T2` basis family `t2E1Int j` (`|·|² = 4`, `D = 4`). -/
def t2E1Int (j : Fin 3) (k : KVec) : KVec :=
  if k ∈ shell1Modes then
    match j.val with
    | 0 => (k.2.1 * k.2.1 - k.2.2 * k.2.2, 0, 0)
    | 1 => (0, k.2.2 * k.2.2 - k.1 * k.1, 0)
    | _ => (0, 0, k.1 * k.1 - k.2.1 * k.2.1)
  else (0, 0, 0)

/-- Shell-1 odd `T2` basis family `t2O1Int j` (`|·|² = 4`, `D = 4`). -/
def t2O1Int (j : Fin 3) (k : KVec) : KVec :=
  if k ∈ shell1Modes then
    match j.val with
    | 0 => (0, k.2.2, k.2.1)
    | 1 => (k.2.2, 0, k.1)
    | _ => (k.2.1, k.1, 0)
  else (0, 0, 0)

/-- Shell-2 even `T2` basis family `t2E2Int j` (`|·|² = 16`, `D = 32`). -/
def t2E2Int (j : Fin 3) (k : KVec) : KVec :=
  if k ∈ shell2Modes then
    match j.val with
    | 0 => (k.2.1 * k.2.1 - k.2.2 * k.2.2, -(k.1 * k.2.1), k.1 * k.2.2)
    | 1 => (k.1 * k.2.1, k.2.2 * k.2.2 - k.1 * k.1, -(k.2.1 * k.2.2))
    | _ => (-(k.1 * k.2.2), k.2.1 * k.2.2, k.1 * k.1 - k.2.1 * k.2.1)
  else (0, 0, 0)

/-- Shell-2 odd `T2` basis family `t2O2Int j` (`|·|² = 8`, `D = 16`). -/
def t2O2Int (j : Fin 3) (k : KVec) : KVec :=
  if k ∈ shell2Modes then
    match j.val with
    | 0 => (0, k.1 * k.1 * k.2.2, k.1 * k.1 * k.2.1)
    | 1 => (k.2.1 * k.2.1 * k.2.2, 0, k.2.1 * k.2.1 * k.1)
    | _ => (k.2.2 * k.2.2 * k.2.1, k.2.2 * k.2.2 * k.1, 0)
  else (0, 0, 0)

/-- Shell-3 even `T2` basis family `t2E3Int j` (`|·|² = 16`, `D = 48`). -/
def t2E3Int (j : Fin 3) (k : KVec) : KVec :=
  if k ∈ shell3Modes then
    match j.val with
    | 0 => (0, k.1 * k.2.1, -(k.1 * k.2.2))
    | 1 => (-(k.2.1 * k.1), 0, k.2.1 * k.2.2)
    | _ => (k.2.2 * k.1, -(k.2.2 * k.2.1), 0)
  else (0, 0, 0)

/-- Shell-3 odd `T2` basis family `t2O3Int j` (`|·|² = 48`, `D = 144`). -/
def t2O3Int (j : Fin 3) (k : KVec) : KVec :=
  if k ∈ shell3Modes then
    match j.val with
    | 0 => (2 * k.1 * k.2.1 * k.2.2, -k.2.2, -k.2.1)
    | 1 => (-k.2.2, 2 * k.1 * k.2.1 * k.2.2, -k.1)
    | _ => (-k.2.1, -k.1, 2 * k.1 * k.2.1 * k.2.2)
  else (0, 0, 0)

/-- Complex-valued real-solenoidal lifts of the 6 `Fin 3`-indexed `T2` families. -/
def t2BasisE1 (j : Fin 3) (k : KVec) : C3 := kVecToC3 (t2E1Int j k)
def t2BasisO1 (j : Fin 3) (k : KVec) : C3 := kVecToImagC3 (t2O1Int j k)
def t2BasisE2 (j : Fin 3) (k : KVec) : C3 := kVecToC3 (t2E2Int j k)
def t2BasisO2 (j : Fin 3) (k : KVec) : C3 := kVecToImagC3 (t2O2Int j k)
def t2BasisE3 (j : Fin 3) (k : KVec) : C3 := kVecToC3 (t2E3Int j k)
def t2BasisO3 (j : Fin 3) (k : KVec) : C3 := kVecToImagC3 (t2O3Int j k)

/-- Exact `T2`-basis coordinates of `u` on `shell123Modes`: `⟨u, b⟩ / E_b`. -/
def t2CoordE1 (j : Fin 3) (u : KVec → C3) : Rat := modeInner shell123Modes u (t2BasisE1 j) / 4
def t2CoordO1 (j : Fin 3) (u : KVec → C3) : Rat := modeInner shell123Modes u (t2BasisO1 j) / 4
def t2CoordE2 (j : Fin 3) (u : KVec → C3) : Rat := modeInner shell123Modes u (t2BasisE2 j) / 16
def t2CoordO2 (j : Fin 3) (u : KVec → C3) : Rat := modeInner shell123Modes u (t2BasisO2 j) / 8
def t2CoordE3 (j : Fin 3) (u : KVec → C3) : Rat := modeInner shell123Modes u (t2BasisE3 j) / 16
def t2CoordO3 (j : Fin 3) (u : KVec → C3) : Rat := modeInner shell123Modes u (t2BasisO3 j) / 48

/-- Shell-wise and combined `T2` linear combinations of `u`. -/
def t2LinComb1 (u : KVec → C3) (k : KVec) : C3 :=
  c3Add
    (sumFin3C3 (fun j => c3Scale (t2CoordE1 j u) (t2BasisE1 j k)))
    (sumFin3C3 (fun j => c3Scale (t2CoordO1 j u) (t2BasisO1 j k)))

def t2LinComb2 (u : KVec → C3) (k : KVec) : C3 :=
  c3Add
    (sumFin3C3 (fun j => c3Scale (t2CoordE2 j u) (t2BasisE2 j k)))
    (sumFin3C3 (fun j => c3Scale (t2CoordO2 j u) (t2BasisO2 j k)))

def t2LinComb3 (u : KVec → C3) (k : KVec) : C3 :=
  c3Add
    (sumFin3C3 (fun j => c3Scale (t2CoordE3 j u) (t2BasisE3 j k)))
    (sumFin3C3 (fun j => c3Scale (t2CoordO3 j u) (t2BasisO3 j k)))

def t2LinComb (u : KVec → C3) (k : KVec) : C3 :=
  c3Add (c3Add (t2LinComb1 u k) (t2LinComb2 u k)) (t2LinComb3 u k)

-- -----------------------------------------------------------------------------
-- Internal algebraic helpers
-- -----------------------------------------------------------------------------

private theorem o24Char_t2_eq_chiT2Int (g : Fin 24) :
    o24Char ⟨4, by decide⟩ (classOf24 g) = (chiT2Int g : Rat) := by
  revert g; decide

private theorem c3Add_zero_left_t2 (a : C3) : c3Add c3Zero a = a := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Add, c3Zero, CRat.add, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem c3Add_zero_right_t2 (a : C3) : c3Add a c3Zero = a := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Add, c3Zero, CRat.add, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem c3Add_comm_t2 (a b : C3) : c3Add a b = c3Add b a := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases ax; cases ay; cases az; cases bx; cases by_; cases bz
      simp only [c3Add, CRat.add]
      congr 1 <;> congr 1 <;> grind

private theorem c3Add_assoc_t2 (a b c : C3) :
    c3Add (c3Add a b) c = c3Add a (c3Add b c) := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases c with | mk cx cy cz =>
        cases ax; cases ay; cases az; cases bx; cases by_; cases bz; cases cx; cases cy; cases cz
        simp only [c3Add, CRat.add]
        congr 1 <;> congr 1 <;> grind

private theorem c3Scale_zero_left_t2 (a : C3) : c3Scale 0 a = c3Zero := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Scale, c3Zero, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem c3Scale_zero_vec_t2 (r : Rat) : c3Scale r c3Zero = c3Zero := by
  simp [c3Scale, c3Zero, CRat.zero]

private theorem c3Scale_one_t2 (a : C3) : c3Scale 1 a = a := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Scale]
    congr 1 <;> congr 1 <;> grind

private theorem c3Scale_add_left_t2 (r s : Rat) (a : C3) :
    c3Scale (r + s) a = c3Add (c3Scale r a) (c3Scale s a) := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Scale, c3Add, CRat.add]
    congr 1 <;> congr 1 <;> grind

private theorem c3Scale_add_right_t2 (r : Rat) (a b : C3) :
    c3Scale r (c3Add a b) = c3Add (c3Scale r a) (c3Scale r b) := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases ax; cases ay; cases az; cases bx; cases by_; cases bz
      simp only [c3Scale, c3Add, CRat.add]
      congr 1 <;> congr 1 <;> grind

private theorem c3Scale_mul_t2 (r s : Rat) (a : C3) :
    c3Scale r (c3Scale s a) = c3Scale (r * s) a := by
  cases a with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Scale]
    congr 1 <;> congr 1 <;> grind

private theorem matMulC3_add_t2 (A B : Mat3) (w : C3) :
    matMulC3 (matAdd A B) w = c3Add (matMulC3 A w) (matMulC3 B w) := by
  cases w with | mk wx wy wz =>
    cases wx; cases wy; cases wz
    simp only [matMulC3, matAdd, c3Add, CRat.add]
    congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem matMulC3_scaleInt_t2 (c : Int) (A : Mat3) (w : C3) :
    matMulC3 (matScaleInt c A) w = c3Scale (c : Rat) (matMulC3 A w) := by
  cases w with | mk wx wy wz =>
    cases wx; cases wy; cases wz
    simp only [matMulC3, matScaleInt, c3Scale]
    congr 1 <;> congr 1 <;> push_cast <;> grind

private theorem matMulC3_zero_t2 (w : C3) : matMulC3 zeroMat3 w = c3Zero := by
  cases w with | mk wx wy wz =>
    cases wx; cases wy; cases wz
    simp only [matMulC3, zeroMat3, c3Zero, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem matMulC3_outerK_zero_t2 (k k' : KVec) (w : C3)
    (h : kDotC3 k' w = CRat.zero) :
    matMulC3 (outerK k k') w = c3Zero := by
  cases w with | mk wx wy wz =>
    cases wx with | mk wxr wxi =>
    cases wy with | mk wyr wyi =>
    cases wz with | mk wzr wzi =>
    simp only [kDotC3, CRat.add, CRat.mul, CRat.zero, CRat.mk.injEq] at h
    rcases h with ⟨hre, him⟩
    simp only [matMulC3, outerK, c3Zero, CRat.zero]
    congr 1 <;> congr 1 <;> grind

private theorem matMulC3_outerK_eq_dot_t2 (a b : KVec) (w : C3) :
    matMulC3 (outerK a b) w =
      c3Add (c3Scale ((b.1 : Rat) * w.x.re + (b.2.1 : Rat) * w.y.re + (b.2.2 : Rat) * w.z.re)
                     (kVecToC3 a))
            (c3Scale ((b.1 : Rat) * w.x.im + (b.2.1 : Rat) * w.y.im + (b.2.2 : Rat) * w.z.im)
                     (kVecToImagC3 a)) := by
  cases w with | mk wx wy wz =>
    cases wx; cases wy; cases wz
    simp only [matMulC3, outerK, c3Add, c3Scale, kVecToC3, kVecToImagC3, CRat.add]
    congr 1 <;> congr 1 <;> grind

private theorem c3RealInner_kVecToC3_eq_t2 (w : C3) (v : KVec) :
    c3RealInner w (kVecToC3 v) =
      (v.1 : Rat) * w.x.re + (v.2.1 : Rat) * w.y.re + (v.2.2 : Rat) * w.z.re := by
  cases w with | mk wx wy wz =>
    cases wx; cases wy; cases wz
    simp only [c3RealInner, kVecToC3]
    grind

private theorem c3RealInner_kVecToImagC3_eq_t2 (w : C3) (v : KVec) :
    c3RealInner w (kVecToImagC3 v) =
      (v.1 : Rat) * w.x.im + (v.2.1 : Rat) * w.y.im + (v.2.2 : Rat) * w.z.im := by
  cases w with | mk wx wy wz =>
    cases wx; cases wy; cases wz
    simp only [c3RealInner, kVecToImagC3]
    grind

private theorem c3RealInner_kVecToC3_imag_t2 (a b : KVec) :
    c3RealInner (kVecToC3 a) (kVecToImagC3 b) = 0 := by
  simp only [c3RealInner, kVecToC3, kVecToImagC3]; grind

private theorem c3RealInner_kVecToImagC3_real_t2 (a b : KVec) :
    c3RealInner (kVecToImagC3 a) (kVecToC3 b) = 0 := by
  simp only [c3RealInner, kVecToC3, kVecToImagC3]; grind

private theorem c3RealInner_kVecToC3_kVecToC3_t2 (a b : KVec) :
    c3RealInner (kVecToC3 a) (kVecToC3 b) = (kDotInt a b : Rat) := by
  simp only [c3RealInner, kVecToC3, kDotInt]; push_cast; grind

private theorem c3RealInner_kVecToImagC3_kVecToImagC3_t2 (a b : KVec) :
    c3RealInner (kVecToImagC3 a) (kVecToImagC3 b) = (kDotInt a b : Rat) := by
  simp only [c3RealInner, kVecToImagC3, kDotInt]; push_cast; grind

private theorem kVecToC3_zero_t2 : kVecToC3 (0, 0, 0) = c3Zero := by
  simp [kVecToC3, c3Zero, CRat.zero]

private theorem kVecToImagC3_zero_t2 : kVecToImagC3 (0, 0, 0) = c3Zero := by
  simp [kVecToImagC3, c3Zero, CRat.zero]

private theorem kDotC3_kVecToC3_zero_t2 (k v : KVec)
    (h : kDotInt k v = 0) : kDotC3 k (kVecToC3 v) = CRat.zero := by
  simp only [kDotInt] at h
  simp only [kDotC3, kVecToC3, CRat.add, CRat.mul, CRat.zero, CRat.mk.injEq]
  refine ⟨?_, by grind⟩
  have hr : ((k.1 * v.1 + k.2.1 * v.2.1 + k.2.2 * v.2.2 : Int) : Rat) = 0 := by rw [h]; rfl
  push_cast at hr; grind

private theorem kDotC3_kVecToImagC3_zero_t2 (k v : KVec)
    (h : kDotInt k v = 0) : kDotC3 k (kVecToImagC3 v) = CRat.zero := by
  simp only [kDotInt] at h
  simp only [kDotC3, kVecToImagC3, CRat.add, CRat.mul, CRat.zero, CRat.mk.injEq]
  refine ⟨by grind, ?_⟩
  have hr : ((k.1 * v.1 + k.2.1 * v.2.1 + k.2.2 * v.2.2 : Int) : Rat) = 0 := by rw [h]; rfl
  push_cast at hr; grind

private theorem kVecToC3_neg_t2 (v : KVec) :
    (kVecToC3 v).conj = kVecToC3 v := by
  simp [kVecToC3, C3.conj, CRat.conj]

private theorem kVecToImagC3_neg_t2 (v : KVec) :
    kVecToImagC3 (-v.1, -v.2.1, -v.2.2) = (kVecToImagC3 v).conj := by
  simp [kVecToImagC3, C3.conj, CRat.conj]

private theorem c3Scale_foldr_c3Add_t2 (r : Rat) (modes : List KVec) (f : KVec → C3) :
    c3Scale r (modes.foldr (fun k' acc => c3Add (f k') acc) c3Zero) =
      modes.foldr (fun k' acc => c3Add (c3Scale r (f k')) acc) c3Zero := by
  induction modes with
  | nil => exact c3Scale_zero_vec_t2 r
  | cons q rest ih =>
    simp only [List.foldr_cons, c3Scale_add_right_t2, ih]

private theorem foldr_c3Add_filter_split_t2 (gs : List (Fin 24)) (u : KVec → C3)
    (k k' : KVec) :
    gs.foldr (fun g acc => c3Add (c3Scale (chiT2Int g : Rat) (actField g u k)) acc) c3Zero =
      c3Add
        (matMulC3
          (gs.foldr
            (fun g macc =>
              if actK (inv24 g) k == k' then
                matAdd (matScaleInt (chiT2Int g) (o24Mat g)) macc
              else macc)
            zeroMat3)
          (u k'))
        ((gs.filter (fun g => !(actK (inv24 g) k == k'))).foldr
          (fun g acc => c3Add (c3Scale (chiT2Int g : Rat) (actField g u k)) acc)
          c3Zero) := by
  induction gs with
  | nil =>
    simp only [List.foldr_nil, List.filter_nil, matMulC3_zero_t2, c3Add_zero_left_t2]
  | cons g rest ih =>
    simp only [List.foldr_cons, List.filter_cons]
    by_cases h : (actK (inv24 g) k == k') = true
    · have hk : actK (inv24 g) k = k' := eq_of_beq h
      rw [h]
      simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
      rw [ih, matMulC3_add_t2, matMulC3_scaleInt_t2, c3Add_assoc_t2]
      congr 1
      simp only [actField, actC3, hk]
    · have hf : (actK (inv24 g) k == k') = false := Bool.eq_false_iff.mpr h
      rw [hf]
      simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false, List.foldr_cons]
      rw [ih, ← c3Add_assoc_t2,
          c3Add_comm_t2 (c3Scale (chiT2Int g : Rat) (actField g u k)) _,
          c3Add_assoc_t2]

private theorem foldr_partialMatT2_filter_ne (gs : List (Fin 24)) (k k' q : KVec)
    (hne : q ≠ k') :
    (gs.filter (fun g => !(actK (inv24 g) k == k'))).foldr
      (fun g macc =>
        if actK (inv24 g) k == q then
          matAdd (matScaleInt (chiT2Int g) (o24Mat g)) macc
        else macc)
      zeroMat3 =
    gs.foldr
      (fun g macc =>
        if actK (inv24 g) k == q then
          matAdd (matScaleInt (chiT2Int g) (o24Mat g)) macc
        else macc)
      zeroMat3 := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.filter_cons, List.foldr_cons]
    by_cases h1 : (actK (inv24 g) k == k') = true
    · have hk1 : actK (inv24 g) k = k' := eq_of_beq h1
      have h2 : (actK (inv24 g) k == q) = false := by
        rw [hk1]; exact beq_false_of_ne (Ne.symm hne)
      rw [h1, h2]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ih]
    · have hf1 : (actK (inv24 g) k == k') = false := Bool.eq_false_iff.mpr h1
      rw [hf1]
      simp only [Bool.not_false, ite_true, List.foldr_cons, ih]

private theorem foldr_c3Add_group_by_modes_t2 (modes : List KVec) (hnd : modes.Nodup)
    (gs : List (Fin 24)) (u : KVec → C3) (k : KVec)
    (hmem : ∀ g ∈ gs, actK (inv24 g) k ∈ modes) :
    gs.foldr (fun g acc => c3Add (c3Scale (chiT2Int g : Rat) (actField g u k)) acc) c3Zero =
      modes.foldr
        (fun k' acc =>
          c3Add
            (matMulC3
              (gs.foldr
                (fun g macc =>
                  if actK (inv24 g) k == k' then
                    matAdd (matScaleInt (chiT2Int g) (o24Mat g)) macc
                  else macc)
                zeroMat3)
              (u k'))
            acc)
        c3Zero := by
  induction modes generalizing gs with
  | nil =>
    have hnil : gs = [] := by
      cases gs with
      | nil => rfl
      | cons g _ => exact absurd (hmem g (List.mem_cons_self ..)) (List.not_mem_nil)
    rw [hnil]; rfl
  | cons k' ks ih =>
    have ⟨hk'_not_in, hnd_ks⟩ := List.nodup_cons.mp hnd
    simp only [List.foldr_cons]
    rw [foldr_c3Add_filter_split_t2 gs u k k']
    congr 1
    let gs' := gs.filter (fun g => !(actK (inv24 g) k == k'))
    have hmem' : ∀ g ∈ gs', actK (inv24 g) k ∈ ks := by
      intro g hg
      have ⟨hgin, hne_b⟩ := List.mem_filter.mp hg
      have hin := hmem g hgin
      rcases List.mem_cons.mp hin with heq | hks
      · simp [heq] at hne_b
      · exact hks
    rw [ih hnd_ks gs' hmem']
    have hfold_eq :
        ∀ (qs : List KVec), (∀ q ∈ qs, q ≠ k') →
        qs.foldr
          (fun q acc =>
            c3Add
              (matMulC3
                (gs'.foldr
                  (fun g macc =>
                    if actK (inv24 g) k == q then
                      matAdd (matScaleInt (chiT2Int g) (o24Mat g)) macc
                    else macc)
                  zeroMat3)
                (u q))
              acc)
          c3Zero =
        qs.foldr
          (fun q acc =>
            c3Add
              (matMulC3
                (gs.foldr
                  (fun g macc =>
                    if actK (inv24 g) k == q then
                      matAdd (matScaleInt (chiT2Int g) (o24Mat g)) macc
                    else macc)
                  zeroMat3)
                (u q))
              acc)
          c3Zero := by
      intro qs hqs
      induction qs with
      | nil => rfl
      | cons q rest ihr =>
        simp only [List.foldr_cons]
        have hqne : q ≠ k' := hqs q (List.mem_cons_self ..)
        rw [foldr_partialMatT2_filter_ne gs k k' q hqne]
        rw [ihr (fun r hr => hqs r (List.mem_cons_of_mem q hr))]
    exact hfold_eq ks (fun q hq heq => hk'_not_in (heq ▸ hq))

private theorem projField_t2_eq_grouped (modes : List KVec) (hnd : modes.Nodup)
    (u : KVec → C3) (k : KVec)
    (hmem : ∀ g : Fin 24, actK (inv24 g) k ∈ modes) :
    projField ⟨4, by decide⟩ u k =
      c3Scale ((1 : Rat) / 8)
        (modes.foldr (fun k' acc => c3Add (matMulC3 (partialMatT2 k k') (u k')) acc) c3Zero) := by
  simp only [projField, sumFin24]
  have hd : ((o24DimFin ⟨4, by decide⟩ : Rat) / 24) = (1 : Rat) / 8 := by
    change ((3 : Rat) / 24) = (1 : Rat) / 8
    grind
  rw [hd]
  congr 1
  have hchar :
      allFin24.foldr
        (fun g acc => c3Add (c3Scale (o24Char ⟨4, by decide⟩ (classOf24 g)) (actField g u k)) acc)
        c3Zero =
      allFin24.foldr
        (fun g acc => c3Add (c3Scale (chiT2Int g : Rat) (actField g u k)) acc)
        c3Zero := by
    congr 1
    funext g acc
    rw [o24Char_t2_eq_chiT2Int g]
  rw [hchar]
  exact foldr_c3Add_group_by_modes_t2 modes hnd allFin24 u k (fun g _ => hmem g)

private theorem projField_t2_eq_grouped_scaled (modes : List KVec) (hnd : modes.Nodup)
    (s : Int) (hs : (s : Rat) ≠ 0) (u : KVec → C3) (k : KVec)
    (hmem : ∀ g : Fin 24, actK (inv24 g) k ∈ modes) :
    projField ⟨4, by decide⟩ u k =
      c3Scale ((1 : Rat) / (8 * (s : Rat)))
        (modes.foldr (fun k' acc => c3Add (matMulC3 (matScaleInt s (partialMatT2 k k')) (u k')) acc) c3Zero) := by
  rw [projField_t2_eq_grouped modes hnd u k hmem]
  have hsc :
      modes.foldr (fun k' acc => c3Add (matMulC3 (matScaleInt s (partialMatT2 k k')) (u k')) acc) c3Zero =
      c3Scale (s : Rat)
        (modes.foldr (fun k' acc => c3Add (matMulC3 (partialMatT2 k k') (u k')) acc) c3Zero) := by
    rw [c3Scale_foldr_c3Add_t2]
    congr 1; funext k' acc
    rw [matMulC3_scaleInt_t2]
  rw [hsc, c3Scale_mul_t2]
  congr 1
  have h8 : (8 : Rat) ≠ 0 := by decide
  have h8s : (8 : Rat) * (s : Rat) ≠ 0 := by
    intro h0; apply hs
    have := congrArg (fun x => (8 : Rat)⁻¹ * x) h0
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ h8, Rat.one_mul, Rat.mul_zero] at this
    exact this
  have hcancel : ∀ a b : Rat, (8 * (s : Rat)) * a = (8 * (s : Rat)) * b → a = b := by
    intro a b hab
    have := congrArg (fun x => (8 * (s : Rat))⁻¹ * x) hab
    rw [← Rat.mul_assoc (8 * (s : Rat))⁻¹ (8 * (s : Rat)) a,
        ← Rat.mul_assoc (8 * (s : Rat))⁻¹ (8 * (s : Rat)) b,
        Rat.inv_mul_cancel _ h8s, Rat.one_mul, Rat.one_mul] at this
    exact this
  apply hcancel
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
  calc (8 * (s : Rat)) * 8⁻¹
      = (s : Rat) * (8 * 8⁻¹) := by rw [Rat.mul_comm 8 (s : Rat), Rat.mul_assoc]
    _ = (s : Rat) := by rw [Rat.mul_inv_cancel _ h8, Rat.mul_one]
    _ = ((8 * (s : Rat)) * (8 * (s : Rat))⁻¹) * (s : Rat) := by rw [Rat.mul_inv_cancel _ h8s, Rat.one_mul]
    _ = (8 * (s : Rat)) * ((8 * (s : Rat))⁻¹ * (s : Rat)) := by rw [Rat.mul_assoc]

-- -----------------------------------------------------------------------------
-- Exact kernel-decided partialMatT2 decompositions on shells 1, 2, 3
-- -----------------------------------------------------------------------------

private theorem shell1_partialMatT2_decomp (k k' : KVec)
    (hk : k ∈ shell1Modes) (hk' : k' ∈ shell1Modes) :
    partialMatT2 k k' =
      matAdd
        (sumFin3Mat (fun j => matScaleInt 2 (outerK (t2E1Int j k) (t2E1Int j k'))))
        (sumFin3Mat (fun j => matScaleInt 2 (outerK (t2O1Int j k) (t2O1Int j k')))) := by
  have hall : shell1Modes.all (fun a => shell1Modes.all (fun b =>
      partialMatT2 a b ==
        matAdd
          (sumFin3Mat (fun j => matScaleInt 2 (outerK (t2E1Int j a) (t2E1Int j b))))
          (sumFin3Mat (fun j => matScaleInt 2 (outerK (t2O1Int j a) (t2O1Int j b)))))) = true := by
    decide
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp hall k hk) k' hk')

private theorem shell2_partialMatT2_decomp (k k' : KVec)
    (hk : k ∈ shell2Modes) (hk' : k' ∈ shell2Modes) :
    matScaleInt 2 (partialMatT2 k k') =
      matAdd
        (matAdd
          (sumFin3Mat (fun j => matScaleInt 1 (outerK (t2E2Int j k) (t2E2Int j k'))))
          (sumFin3Mat (fun j => matScaleInt 2 (outerK (t2O2Int j k) (t2O2Int j k')))))
        (matScaleInt (t2Long2 k k') (outerK k k')) := by
  have hall : shell2Modes.all (fun a => shell2Modes.all (fun b =>
      matScaleInt 2 (partialMatT2 a b) ==
        matAdd
          (matAdd
            (sumFin3Mat (fun j => matScaleInt 1 (outerK (t2E2Int j a) (t2E2Int j b))))
            (sumFin3Mat (fun j => matScaleInt 2 (outerK (t2O2Int j a) (t2O2Int j b)))))
          (matScaleInt (t2Long2 a b) (outerK a b)))) = true := by
    decide
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp hall k hk) k' hk')

private theorem shell3_partialMatT2_decomp (k k' : KVec)
    (hk : k ∈ shell3Modes) (hk' : k' ∈ shell3Modes) :
    matScaleInt 6 (partialMatT2 k k') =
      matAdd
        (matAdd
          (sumFin3Mat (fun j => matScaleInt 3 (outerK (t2E3Int j k) (t2E3Int j k'))))
          (sumFin3Mat (fun j => matScaleInt 1 (outerK (t2O3Int j k) (t2O3Int j k')))))
        (matScaleInt (2 * t2QuadDot k k') (outerK k k')) := by
  have hall : shell3Modes.all (fun a => shell3Modes.all (fun b =>
      matScaleInt 6 (partialMatT2 a b) ==
        matAdd
          (matAdd
            (sumFin3Mat (fun j => matScaleInt 3 (outerK (t2E3Int j a) (t2E3Int j b))))
            (sumFin3Mat (fun j => matScaleInt 1 (outerK (t2O3Int j a) (t2O3Int j b)))))
          (matScaleInt (2 * t2QuadDot a b) (outerK a b)))) = true := by
    decide
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp hall k hk) k' hk')

-- -----------------------------------------------------------------------------
-- Parity, divergence-free, shell-support, and vanishing odd-sum lemmas
-- -----------------------------------------------------------------------------

private theorem shell1_kNeg_iff_t2 (k : KVec) : kNeg k ∈ shell1Modes ↔ k ∈ shell1Modes := by
  constructor
  · intro h
    have : kNeg (kNeg k) ∈ shell1Modes := by
      generalize kNeg k = q at h ⊢; revert q h; decide
    simpa [kNeg] using this
  · intro h; revert k h; decide

private theorem shell2_kNeg_iff_t2 (k : KVec) : kNeg k ∈ shell2Modes ↔ k ∈ shell2Modes := by
  constructor
  · intro h
    have : kNeg (kNeg k) ∈ shell2Modes := by
      generalize kNeg k = q at h ⊢; revert q h; decide
    simpa [kNeg] using this
  · intro h; revert k h; decide

private theorem shell3_kNeg_iff_t2 (k : KVec) : kNeg k ∈ shell3Modes ↔ k ∈ shell3Modes := by
  constructor
  · intro h
    have : kNeg (kNeg k) ∈ shell3Modes := by
      generalize kNeg k = q at h ⊢; revert q h; decide
    simpa [kNeg] using this
  · intro h; revert k h; decide

private theorem t2E1_even (j : Fin 3) (k : KVec) : t2E1Int j (kNeg k) = t2E1Int j k := by
  have hm := shell1_kNeg_iff_t2 k
  by_cases h : k ∈ shell1Modes
  · have h' : kNeg k ∈ shell1Modes := hm.mpr h
    simp only [t2E1Int, h, h', ite_true]
    simp only [kNeg]
    cases j with | mk v hv => match v, hv with | 0, _ | 1, _ | 2, _ => simp [Int.neg_mul_neg]
  · have h' : kNeg k ∉ shell1Modes := mt hm.mp h
    simp [t2E1Int, h, h']

private theorem t2O1_odd (j : Fin 3) (k : KVec) :
    t2O1Int j (kNeg k) = (-(t2O1Int j k).1, -(t2O1Int j k).2.1, -(t2O1Int j k).2.2) := by
  have hm := shell1_kNeg_iff_t2 k
  by_cases h : k ∈ shell1Modes
  · have h' : kNeg k ∈ shell1Modes := hm.mpr h
    simp only [t2O1Int, h, h', ite_true]
    simp only [kNeg]
    cases j with | mk v hv => match v, hv with | 0, _ | 1, _ | 2, _ => simp
  · have h' : kNeg k ∉ shell1Modes := mt hm.mp h
    simp [t2O1Int, h, h']

private theorem t2E2_even (j : Fin 3) (k : KVec) : t2E2Int j (kNeg k) = t2E2Int j k := by
  have hm := shell2_kNeg_iff_t2 k
  by_cases h : k ∈ shell2Modes
  · have h' : kNeg k ∈ shell2Modes := hm.mpr h
    simp only [t2E2Int, h, h', ite_true]
    simp only [kNeg]
    cases j with | mk v hv => match v, hv with | 0, _ | 1, _ | 2, _ => simp [Int.neg_mul_neg]
  · have h' : kNeg k ∉ shell2Modes := mt hm.mp h
    simp [t2E2Int, h, h']

private theorem t2O2_odd (j : Fin 3) (k : KVec) :
    t2O2Int j (kNeg k) = (-(t2O2Int j k).1, -(t2O2Int j k).2.1, -(t2O2Int j k).2.2) := by
  have hm := shell2_kNeg_iff_t2 k
  by_cases h : k ∈ shell2Modes
  · have h' : kNeg k ∈ shell2Modes := hm.mpr h
    simp only [t2O2Int, h, h', ite_true]
    simp only [kNeg]
    cases j with
    | mk v hv =>
      match v, hv with
      | 0, _ | 1, _ | 2, _ =>
        exact Prod.ext (by dsimp; grind) (Prod.ext (by dsimp; grind) (by dsimp; grind))
  · have h' : kNeg k ∉ shell2Modes := mt hm.mp h
    simp [t2O2Int, h, h']

private theorem t2E3_even (j : Fin 3) (k : KVec) : t2E3Int j (kNeg k) = t2E3Int j k := by
  have hm := shell3_kNeg_iff_t2 k
  by_cases h : k ∈ shell3Modes
  · have h' : kNeg k ∈ shell3Modes := hm.mpr h
    simp only [t2E3Int, h, h', ite_true]
    simp only [kNeg]
    cases j with | mk v hv => match v, hv with | 0, _ | 1, _ | 2, _ => simp [Int.neg_mul_neg]
  · have h' : kNeg k ∉ shell3Modes := mt hm.mp h
    simp [t2E3Int, h, h']

private theorem t2O3_odd (j : Fin 3) (k : KVec) :
    t2O3Int j (kNeg k) = (-(t2O3Int j k).1, -(t2O3Int j k).2.1, -(t2O3Int j k).2.2) := by
  have hm := shell3_kNeg_iff_t2 k
  by_cases h : k ∈ shell3Modes
  · have h' : kNeg k ∈ shell3Modes := hm.mpr h
    simp only [t2O3Int, h, h', ite_true]
    simp only [kNeg]
    cases j with
    | mk v hv =>
      match v, hv with
      | 0, _ | 1, _ | 2, _ =>
        exact Prod.ext (by dsimp; grind) (Prod.ext (by dsimp; grind) (by dsimp; grind))
  · have h' : kNeg k ∉ shell3Modes := mt hm.mp h
    simp [t2O3Int, h, h']

-- Divergence-free checks (for all k ∈ ℤ³!)
private theorem t2E1_div (j : Fin 3) (k : KVec) : kDotC3 k (t2BasisE1 j k) = CRat.zero := by
  apply kDotC3_kVecToC3_zero_t2
  by_cases h : k ∈ shell1Modes
  · revert j k h; decide
  · simp [t2E1Int, h, kDotInt]

private theorem t2O1_div (j : Fin 3) (k : KVec) : kDotC3 k (t2BasisO1 j k) = CRat.zero := by
  apply kDotC3_kVecToImagC3_zero_t2
  by_cases h : k ∈ shell1Modes
  · revert j k h; decide
  · simp [t2O1Int, h, kDotInt]

private theorem t2E2_div (j : Fin 3) (k : KVec) : kDotC3 k (t2BasisE2 j k) = CRat.zero := by
  apply kDotC3_kVecToC3_zero_t2
  by_cases h : k ∈ shell2Modes
  · revert j k h; decide
  · simp [t2E2Int, h, kDotInt]

private theorem t2O2_div (j : Fin 3) (k : KVec) : kDotC3 k (t2BasisO2 j k) = CRat.zero := by
  apply kDotC3_kVecToImagC3_zero_t2
  by_cases h : k ∈ shell2Modes
  · revert j k h; decide
  · simp [t2O2Int, h, kDotInt]

private theorem t2E3_div (j : Fin 3) (k : KVec) : kDotC3 k (t2BasisE3 j k) = CRat.zero := by
  apply kDotC3_kVecToC3_zero_t2
  by_cases h : k ∈ shell3Modes
  · revert j k h; decide
  · simp [t2E3Int, h, kDotInt]

private theorem t2O3_div (j : Fin 3) (k : KVec) : kDotC3 k (t2BasisO3 j k) = CRat.zero := by
  apply kDotC3_kVecToImagC3_zero_t2
  by_cases h : k ∈ shell3Modes
  · revert j k h; decide
  · simp [t2O3Int, h, kDotInt]

-- Reality checks
private theorem t2E1_real (j : Fin 3) (k : KVec) : t2BasisE1 j (kNeg k) = (t2BasisE1 j k).conj := by
  simp only [t2BasisE1, t2E1_even, kVecToC3_neg_t2]
private theorem t2O1_real (j : Fin 3) (k : KVec) : t2BasisO1 j (kNeg k) = (t2BasisO1 j k).conj := by
  simp only [t2BasisO1, t2O1_odd, kVecToImagC3_neg_t2]
private theorem t2E2_real (j : Fin 3) (k : KVec) : t2BasisE2 j (kNeg k) = (t2BasisE2 j k).conj := by
  simp only [t2BasisE2, t2E2_even, kVecToC3_neg_t2]
private theorem t2O2_real (j : Fin 3) (k : KVec) : t2BasisO2 j (kNeg k) = (t2BasisO2 j k).conj := by
  simp only [t2BasisO2, t2O2_odd, kVecToImagC3_neg_t2]
private theorem t2E3_real (j : Fin 3) (k : KVec) : t2BasisE3 j (kNeg k) = (t2BasisE3 j k).conj := by
  simp only [t2BasisE3, t2E3_even, kVecToC3_neg_t2]
private theorem t2O3_real (j : Fin 3) (k : KVec) : t2BasisO3 j (kNeg k) = (t2BasisO3 j k).conj := by
  simp only [t2BasisO3, t2O3_odd, kVecToImagC3_neg_t2]

-- Vanishing outside own shell
private theorem t2E1_zero_out (j : Fin 3) (k : KVec) (h : k ∉ shell1Modes) : t2BasisE1 j k = c3Zero := by
  simp [t2BasisE1, t2E1Int, h, kVecToC3_zero_t2]
private theorem t2O1_zero_out (j : Fin 3) (k : KVec) (h : k ∉ shell1Modes) : t2BasisO1 j k = c3Zero := by
  simp [t2BasisO1, t2O1Int, h, kVecToImagC3_zero_t2]
private theorem t2E2_zero_out (j : Fin 3) (k : KVec) (h : k ∉ shell2Modes) : t2BasisE2 j k = c3Zero := by
  simp [t2BasisE2, t2E2Int, h, kVecToC3_zero_t2]
private theorem t2O2_zero_out (j : Fin 3) (k : KVec) (h : k ∉ shell2Modes) : t2BasisO2 j k = c3Zero := by
  simp [t2BasisO2, t2O2Int, h, kVecToImagC3_zero_t2]
private theorem t2E3_zero_out (j : Fin 3) (k : KVec) (h : k ∉ shell3Modes) : t2BasisE3 j k = c3Zero := by
  simp [t2BasisE3, t2E3Int, h, kVecToC3_zero_t2]
private theorem t2O3_zero_out (j : Fin 3) (k : KVec) (h : k ∉ shell3Modes) : t2BasisO3 j k = c3Zero := by
  simp [t2BasisO3, t2O3Int, h, kVecToImagC3_zero_t2]

-- Real odd-sum vanishing lemma (for any shell closed under kNeg)
private theorem perm_of_nodup_subset_len_t2 {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length = l₂.length →
      List.Perm l₁ l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ _ hlen
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro l₂ hnd1 hnd2 hsub hlen
    have ha_in : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hperm_l2 : List.Perm l₂ (a :: l₂.erase a) := List.perm_cons_erase ha_in
    have hnd_as : as.Nodup := (List.nodup_cons.mp hnd1).2
    have ha_notin_as : a ∉ as := (List.nodup_cons.mp hnd1).1
    have hnd_er : (l₂.erase a).Nodup := hnd2.erase a
    have hsub_er : ∀ x ∈ as, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => ha_notin_as (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hlen_er : as.length = (l₂.erase a).length := by
      have := hperm_l2.length_eq
      simp only [List.length_cons] at hlen this
      omega
    exact (List.Perm.cons a (ih (l₂.erase a) hnd_as hnd_er hsub_er hlen_er)).trans hperm_l2.symm

private theorem foldr_sum_odd_eq_zero_t2 (modes : List KVec) (f : KVec → Rat)
    (hodd : ∀ k, f (kNeg k) = -f k)
    (hneg_closed : ∀ k ∈ modes, kNeg k ∈ modes)
    (hnd : modes.Nodup) :
    modes.foldr (fun k acc => f k + acc) 0 = 0 := by
  have hinj : ∀ a b : KVec, kNeg a = kNeg b → a = b := by
    intro a b hab
    simp only [kNeg, Prod.mk.injEq] at hab
    exact Prod.ext (by grind) (Prod.ext (by grind) (by grind))
  have hperm : List.Perm (modes.map kNeg) modes := by
    have hnd_map : (modes.map kNeg).Nodup :=
      List.Pairwise.map kNeg (fun a b hne heq => hne (hinj a b heq)) hnd
    have hsub : ∀ x ∈ modes.map kNeg, x ∈ modes := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact hneg_closed y hy
    have hlen : (modes.map kNeg).length = modes.length := by simp
    exact perm_of_nodup_subset_len_t2 (modes.map kNeg) modes hnd_map hnd hsub hlen
  have hfold_perm : ∀ {l₁ l₂ : List KVec}, List.Perm l₁ l₂ →
      l₁.foldr (fun k acc => f k + acc) 0 = l₂.foldr (fun k acc => f k + acc) 0 := by
    intro l₁ l₂ hp
    induction hp with
    | nil => rfl
    | cons x _ ih =>
      simp only [List.foldr_cons, ih]
    | swap x y l =>
      simp only [List.foldr_cons]
      rw [← Rat.add_assoc, Rat.add_comm (f y) (f x), Rat.add_assoc]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hsum_eq : modes.foldr (fun k acc => f k + acc) 0 =
      (modes.map kNeg).foldr (fun k acc => f k + acc) 0 :=
    (hfold_perm hperm).symm
  have hsum_neg : ∀ (l : List KVec), (l.map kNeg).foldr (fun k acc => f k + acc) 0 =
      -(l.foldr (fun k acc => f k + acc) 0) := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.foldr_cons, hodd a, ih, Rat.neg_add]
  have hEq : modes.foldr (fun k acc => f k + acc) 0 =
      -(modes.foldr (fun k acc => f k + acc) 0) := hsum_eq.trans (hsum_neg modes)
  grind

private theorem outerK_sum_even_t2 (modes : List KVec) (hnd : modes.Nodup)
    (hneg : ∀ k ∈ modes, kNeg k ∈ modes)
    (f : KVec → KVec) (heven : ∀ k, f (kNeg k) = f k)
    (u : KVec → C3) (hReal : ∀ k, u (kNeg k) = (u k).conj) (k : KVec) :
    modes.foldr (fun k' acc => c3Add (matMulC3 (outerK (f k) (f k')) (u k')) acc) c3Zero =
      c3Scale (modeInner modes u (fun q => kVecToC3 (f q))) (kVecToC3 (f k)) := by
  have hsplit :
      modes.foldr (fun k' acc => c3Add (matMulC3 (outerK (f k) (f k')) (u k')) acc) c3Zero =
      c3Add
        (c3Scale (modes.foldr (fun k' acc => c3RealInner (u k') (kVecToC3 (f k')) + acc) 0)
                 (kVecToC3 (f k)))
        (c3Scale (modes.foldr (fun k' acc => c3RealInner (u k') (kVecToImagC3 (f k')) + acc) 0)
                 (kVecToImagC3 (f k))) := by
    clear hnd hneg
    induction modes with
    | nil =>
      simp only [List.foldr_nil, c3Scale_zero_left_t2, c3Add_zero_left_t2]
    | cons q rest ih =>
      simp only [List.foldr_cons]
      rw [ih, matMulC3_outerK_eq_dot_t2, ← c3RealInner_kVecToC3_eq_t2, ← c3RealInner_kVecToImagC3_eq_t2,
          c3Scale_add_left_t2, c3Scale_add_left_t2]
      rw [c3Add_assoc_t2, ← c3Add_assoc_t2 (c3Scale (c3RealInner (u q) (kVecToImagC3 (f q))) _),
          c3Add_comm_t2 (c3Scale (c3RealInner (u q) (kVecToImagC3 (f q))) _),
          c3Add_assoc_t2, ← c3Add_assoc_t2]
  rw [hsplit]
  have him_zero : modes.foldr (fun k' acc => c3RealInner (u k') (kVecToImagC3 (f k')) + acc) 0 = 0 := by
    apply foldr_sum_odd_eq_zero_t2 modes _ _ hneg hnd
    intro q
    simp only [hReal q, heven q, c3RealInner, C3.conj, CRat.conj, kVecToImagC3]
    grind
  rw [him_zero, c3Scale_zero_left_t2, c3Add_zero_right_t2]
  rfl

private theorem outerK_sum_odd_t2 (modes : List KVec) (hnd : modes.Nodup)
    (hneg : ∀ k ∈ modes, kNeg k ∈ modes)
    (f : KVec → KVec)
    (hodd : ∀ k, f (kNeg k) = (-(f k).1, -(f k).2.1, -(f k).2.2))
    (u : KVec → C3) (hReal : ∀ k, u (kNeg k) = (u k).conj) (k : KVec) :
    modes.foldr (fun k' acc => c3Add (matMulC3 (outerK (f k) (f k')) (u k')) acc) c3Zero =
      c3Scale (modeInner modes u (fun q => kVecToImagC3 (f q))) (kVecToImagC3 (f k)) := by
  have hsplit :
      modes.foldr (fun k' acc => c3Add (matMulC3 (outerK (f k) (f k')) (u k')) acc) c3Zero =
      c3Add
        (c3Scale (modes.foldr (fun k' acc => c3RealInner (u k') (kVecToC3 (f k')) + acc) 0)
                 (kVecToC3 (f k)))
        (c3Scale (modes.foldr (fun k' acc => c3RealInner (u k') (kVecToImagC3 (f k')) + acc) 0)
                 (kVecToImagC3 (f k))) := by
    clear hnd hneg
    induction modes with
    | nil =>
      simp only [List.foldr_nil, c3Scale_zero_left_t2, c3Add_zero_left_t2]
    | cons q rest ih =>
      simp only [List.foldr_cons]
      rw [ih, matMulC3_outerK_eq_dot_t2, ← c3RealInner_kVecToC3_eq_t2, ← c3RealInner_kVecToImagC3_eq_t2,
          c3Scale_add_left_t2, c3Scale_add_left_t2]
      rw [c3Add_assoc_t2, ← c3Add_assoc_t2 (c3Scale (c3RealInner (u q) (kVecToImagC3 (f q))) _),
          c3Add_comm_t2 (c3Scale (c3RealInner (u q) (kVecToImagC3 (f q))) _),
          c3Add_assoc_t2, ← c3Add_assoc_t2]
  rw [hsplit]
  have hre_zero : modes.foldr (fun k' acc => c3RealInner (u k') (kVecToC3 (f k')) + acc) 0 = 0 := by
    apply foldr_sum_odd_eq_zero_t2 modes _ _ hneg hnd
    intro q
    simp only [hReal q, hodd q, c3RealInner, C3.conj, CRat.conj, kVecToC3]
    push_cast; grind
  rw [hre_zero, c3Scale_zero_left_t2, c3Add_zero_left_t2]
  rfl

private theorem foldr_c3Add_split2_t2 (modes : List KVec) (f g : KVec → C3) :
    modes.foldr (fun q acc => c3Add (c3Add (f q) (g q)) acc) c3Zero =
      c3Add (modes.foldr (fun q acc => c3Add (f q) acc) c3Zero)
            (modes.foldr (fun q acc => c3Add (g q) acc) c3Zero) := by
  induction modes with
  | nil => simp [c3Add_zero_left_t2]
  | cons q rest ih =>
    simp only [List.foldr_cons, ih]
    rw [c3Add_assoc_t2, ← c3Add_assoc_t2 (g q), c3Add_comm_t2 (g q),
        c3Add_assoc_t2, ← c3Add_assoc_t2]

private theorem foldr_c3Add_sumFin3_t2 (modes : List KVec) (f : Fin 3 → KVec → C3) :
    modes.foldr (fun q acc => c3Add (sumFin3C3 (fun j => f j q)) acc) c3Zero =
      sumFin3C3 (fun j => modes.foldr (fun q acc => c3Add (f j q) acc) c3Zero) := by
  simp only [sumFin3C3, foldr_c3Add_split2_t2]

private theorem foldr_congr_mem_t2 {α β : Type} (l : List α) (f g : α → β → β) (init : β)
    (h : ∀ x ∈ l, ∀ acc, f x acc = g x acc) :
    l.foldr f init = l.foldr g init := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldr_cons]
    rw [ih (fun x hx acc => h x (List.mem_cons_of_mem a hx) acc)]
    exact h a (List.mem_cons_self ..) _

private theorem foldr_c3Add_zero_of_all_zero_t2 {α : Type} (modes : List α) (f : α → C3)
    (h : ∀ q ∈ modes, f q = c3Zero) :
    modes.foldr (fun q acc => c3Add (f q) acc) c3Zero = c3Zero := by
  induction modes with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.foldr_cons, h q (List.mem_cons_self ..), c3Add_zero_left_t2]
    exact ih (fun r hr => h r (List.mem_cons_of_mem q hr))

private theorem c3Scale_sumFin3_t2 (r : Rat) (f : Fin 3 → C3) :
    c3Scale r (sumFin3C3 f) = sumFin3C3 (fun j => c3Scale r (f j)) := by
  simp only [sumFin3C3, c3Scale_add_right_t2]

private theorem matMulC3_sumFin3Mat_t2 (f : Fin 3 → Mat3) (w : C3) :
    matMulC3 (sumFin3Mat f) w = sumFin3C3 (fun j => matMulC3 (f j) w) := by
  simp only [sumFin3Mat, sumFin3C3, matMulC3_add_t2]

-- Shell closure & nodup helpers
private theorem shell1_nodup_t2 : shell1Modes.Nodup := by decide
private theorem shell2_nodup_t2 : shell2Modes.Nodup := by decide
private theorem shell3_nodup_t2 : shell3Modes.Nodup := by decide
private theorem shell1_neg_t2 : ∀ k ∈ shell1Modes, kNeg k ∈ shell1Modes := by decide
private theorem shell2_neg_t2 : ∀ k ∈ shell2Modes, kNeg k ∈ shell2Modes := by decide
private theorem shell3_neg_t2 : ∀ k ∈ shell3Modes, kNeg k ∈ shell3Modes := by decide
private theorem shell1_o24_t2 : ∀ k ∈ shell1Modes, ∀ g : Fin 24, actK (inv24 g) k ∈ shell1Modes := by decide
private theorem shell2_o24_t2 : ∀ k ∈ shell2Modes, ∀ g : Fin 24, actK (inv24 g) k ∈ shell2Modes := by decide
private theorem shell3_o24_t2 : ∀ k ∈ shell3Modes, ∀ g : Fin 24, actK (inv24 g) k ∈ shell3Modes := by decide
private theorem shell1_kNormSq_t2 : ∀ k ∈ shell1Modes, kNormSq k = 1 := by decide
private theorem shell2_kNormSq_t2 : ∀ k ∈ shell2Modes, kNormSq k = 2 := by decide
private theorem shell3_kNormSq_t2 : ∀ k ∈ shell3Modes, kNormSq k = 3 := by decide
private theorem shell1_disj_s2_t2 : ∀ k ∈ shell2Modes, k ∉ shell1Modes := by decide
private theorem shell1_disj_s3_t2 : ∀ k ∈ shell3Modes, k ∉ shell1Modes := by decide
private theorem shell2_disj_s1_t2 : ∀ k ∈ shell1Modes, k ∉ shell2Modes := by decide
private theorem shell2_disj_s3_t2 : ∀ k ∈ shell3Modes, k ∉ shell2Modes := by decide
private theorem shell3_disj_s1_t2 : ∀ k ∈ shell1Modes, k ∉ shell3Modes := by decide
private theorem shell3_disj_s2_t2 : ∀ k ∈ shell2Modes, k ∉ shell3Modes := by decide

-- Mode inner product / dissipation helpers
private theorem modeInner_append_t2 (l₁ l₂ : List KVec) (u v : KVec → C3) :
    modeInner (l₁ ++ l₂) u v = modeInner l₁ u v + modeInner l₂ u v := by
  induction l₁ with
  | nil => simp only [List.nil_append, modeInner, List.foldr_nil, Rat.zero_add]
  | cons q rest ih => simp only [List.cons_append, modeInner, List.foldr_cons] at ih ⊢; grind

private theorem modeDissInner_append_t2 (l₁ l₂ : List KVec) (u v : KVec → C3) :
    modeDissInner (l₁ ++ l₂) u v = modeDissInner l₁ u v + modeDissInner l₂ u v := by
  induction l₁ with
  | nil => simp only [List.nil_append, modeDissInner, List.foldr_nil, Rat.zero_add]
  | cons q rest ih => simp only [List.cons_append, modeDissInner, List.foldr_cons] at ih ⊢; grind

private theorem modeInner_eq_zero_right_t2 (modes : List KVec) (u v : KVec → C3)
    (h : ∀ k ∈ modes, v k = c3Zero) : modeInner modes u v = 0 := by
  induction modes with
  | nil => rfl
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, h q (List.mem_cons_self ..), c3RealInner, c3Zero, CRat.zero,
               Rat.mul_zero, Rat.add_zero, Rat.zero_add]
    exact ih (fun r hr => h r (List.mem_cons_of_mem q hr))

private theorem modeInner_restrict_s1_t2 (b : KVec → C3)
    (h2 : ∀ k ∈ shell2Modes, b k = c3Zero) (h3 : ∀ k ∈ shell3Modes, b k = c3Zero)
    (u : KVec → C3) : modeInner shell123Modes u b = modeInner shell1Modes u b := by
  change modeInner (shell1Modes ++ shell2Modes ++ shell3Modes) u b = _
  rw [modeInner_append_t2, modeInner_append_t2,
      modeInner_eq_zero_right_t2 shell2Modes u b h2,
      modeInner_eq_zero_right_t2 shell3Modes u b h3]
  grind

private theorem modeInner_restrict_s2_t2 (b : KVec → C3)
    (h1 : ∀ k ∈ shell1Modes, b k = c3Zero) (h3 : ∀ k ∈ shell3Modes, b k = c3Zero)
    (u : KVec → C3) : modeInner shell123Modes u b = modeInner shell2Modes u b := by
  change modeInner (shell1Modes ++ shell2Modes ++ shell3Modes) u b = _
  rw [modeInner_append_t2, modeInner_append_t2,
      modeInner_eq_zero_right_t2 shell1Modes u b h1,
      modeInner_eq_zero_right_t2 shell3Modes u b h3]
  grind

private theorem modeInner_restrict_s3_t2 (b : KVec → C3)
    (h1 : ∀ k ∈ shell1Modes, b k = c3Zero) (h2 : ∀ k ∈ shell2Modes, b k = c3Zero)
    (u : KVec → C3) : modeInner shell123Modes u b = modeInner shell3Modes u b := by
  change modeInner (shell1Modes ++ shell2Modes ++ shell3Modes) u b = _
  rw [modeInner_append_t2, modeInner_append_t2,
      modeInner_eq_zero_right_t2 shell1Modes u b h1,
      modeInner_eq_zero_right_t2 shell2Modes u b h2]
  grind

-- -----------------------------------------------------------------------------
-- Shell-wise T2 completeness (for any real solenoidal field u)
-- -----------------------------------------------------------------------------

private theorem shell1_t2_completeness (u : KVec → C3)
    (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (k : KVec) (hk : k ∈ shell1Modes) :
    projField ⟨4, by decide⟩ u k = t2LinComb1 u k := by
  rw [projField_t2_eq_grouped shell1Modes shell1_nodup_t2 u k (shell1_o24_t2 k hk)]
  have hcongr :
      shell1Modes.foldr (fun k' acc => c3Add (matMulC3 (partialMatT2 k k') (u k')) acc) c3Zero =
      shell1Modes.foldr
        (fun k' acc =>
          c3Add
            (c3Add
              (sumFin3C3 (fun j => c3Scale (2 : Rat) (matMulC3 (outerK (t2E1Int j k) (t2E1Int j k')) (u k'))))
              (sumFin3C3 (fun j => c3Scale (2 : Rat) (matMulC3 (outerK (t2O1Int j k) (t2O1Int j k')) (u k')))))
            acc)
        c3Zero := by
    apply foldr_congr_mem_t2
    intro k' hk' acc
    rw [shell1_partialMatT2_decomp k k' hk hk', matMulC3_add_t2,
        matMulC3_sumFin3Mat_t2, matMulC3_sumFin3Mat_t2]
    congr 1; congr 1
    · congr 1; funext j; rw [matMulC3_scaleInt_t2]; rfl
    · congr 1; funext j; rw [matMulC3_scaleInt_t2]; rfl
  rw [hcongr, foldr_c3Add_split2_t2, foldr_c3Add_sumFin3_t2, foldr_c3Add_sumFin3_t2]
  have hE1 : ∀ j : Fin 3,
      shell1Modes.foldr (fun k' acc => c3Add (c3Scale (2 : Rat) (matMulC3 (outerK (t2E1Int j k) (t2E1Int j k')) (u k'))) acc) c3Zero =
      c3Scale (2 * modeInner shell123Modes u (t2BasisE1 j)) (t2BasisE1 j k) := by
    intro j
    rw [← c3Scale_foldr_c3Add_t2,
        outerK_sum_even_t2 shell1Modes shell1_nodup_t2 shell1_neg_t2 _ (t2E1_even j) u hReal k,
        c3Scale_mul_t2]
    congr 1
    rw [modeInner_restrict_s1_t2 (t2BasisE1 j) (fun q hq => t2E1_zero_out j q (shell1_disj_s2_t2 q hq))
                                               (fun q hq => t2E1_zero_out j q (shell1_disj_s3_t2 q hq))]
    rfl
  have hO1 : ∀ j : Fin 3,
      shell1Modes.foldr (fun k' acc => c3Add (c3Scale (2 : Rat) (matMulC3 (outerK (t2O1Int j k) (t2O1Int j k')) (u k'))) acc) c3Zero =
      c3Scale (2 * modeInner shell123Modes u (t2BasisO1 j)) (t2BasisO1 j k) := by
    intro j
    rw [← c3Scale_foldr_c3Add_t2,
        outerK_sum_odd_t2 shell1Modes shell1_nodup_t2 shell1_neg_t2 _ (t2O1_odd j) u hReal k,
        c3Scale_mul_t2]
    congr 1
    rw [modeInner_restrict_s1_t2 (t2BasisO1 j) (fun q hq => t2O1_zero_out j q (shell1_disj_s2_t2 q hq))
                                               (fun q hq => t2O1_zero_out j q (shell1_disj_s3_t2 q hq))]
    rfl
  simp only [hE1, hO1, c3Scale_add_right_t2, c3Scale_sumFin3_t2, c3Scale_mul_t2,
             t2LinComb1, t2CoordE1, t2CoordO1]
  congr 1 <;> congr 1 <;> funext j <;> congr 1 <;> grind

private theorem shell2_t2_completeness (u : KVec → C3)
    (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero)
    (k : KVec) (hk : k ∈ shell2Modes) :
    projField ⟨4, by decide⟩ u k = t2LinComb2 u k := by
  rw [projField_t2_eq_grouped_scaled shell2Modes shell2_nodup_t2 2 (by decide) u k (shell2_o24_t2 k hk)]
  have hcongr :
      shell2Modes.foldr (fun k' acc => c3Add (matMulC3 (matScaleInt 2 (partialMatT2 k k')) (u k')) acc) c3Zero =
      shell2Modes.foldr
        (fun k' acc =>
          c3Add
            (c3Add
              (sumFin3C3 (fun j => c3Scale (1 : Rat) (matMulC3 (outerK (t2E2Int j k) (t2E2Int j k')) (u k'))))
              (sumFin3C3 (fun j => c3Scale (2 : Rat) (matMulC3 (outerK (t2O2Int j k) (t2O2Int j k')) (u k')))))
            acc)
        c3Zero := by
    apply foldr_congr_mem_t2
    intro k' hk' acc
    rw [shell2_partialMatT2_decomp k k' hk hk', matMulC3_add_t2, matMulC3_add_t2,
        matMulC3_scaleInt_t2, matMulC3_outerK_zero_t2 k k' (u k') (hDiv k'),
        c3Scale_zero_vec_t2, c3Add_zero_right_t2,
        matMulC3_sumFin3Mat_t2, matMulC3_sumFin3Mat_t2]
    congr 1; congr 1
    · congr 1; funext j; rw [matMulC3_scaleInt_t2]; rfl
    · congr 1; funext j; rw [matMulC3_scaleInt_t2]; rfl
  rw [hcongr, foldr_c3Add_split2_t2, foldr_c3Add_sumFin3_t2, foldr_c3Add_sumFin3_t2]
  have hE2 : ∀ j : Fin 3,
      shell2Modes.foldr (fun k' acc => c3Add (c3Scale (1 : Rat) (matMulC3 (outerK (t2E2Int j k) (t2E2Int j k')) (u k'))) acc) c3Zero =
      c3Scale (1 * modeInner shell123Modes u (t2BasisE2 j)) (t2BasisE2 j k) := by
    intro j
    rw [← c3Scale_foldr_c3Add_t2,
        outerK_sum_even_t2 shell2Modes shell2_nodup_t2 shell2_neg_t2 _ (t2E2_even j) u hReal k,
        c3Scale_mul_t2]
    congr 1
    rw [modeInner_restrict_s2_t2 (t2BasisE2 j) (fun q hq => t2E2_zero_out j q (shell2_disj_s1_t2 q hq))
                                               (fun q hq => t2E2_zero_out j q (shell2_disj_s3_t2 q hq))]
    rfl
  have hO2 : ∀ j : Fin 3,
      shell2Modes.foldr (fun k' acc => c3Add (c3Scale (2 : Rat) (matMulC3 (outerK (t2O2Int j k) (t2O2Int j k')) (u k'))) acc) c3Zero =
      c3Scale (2 * modeInner shell123Modes u (t2BasisO2 j)) (t2BasisO2 j k) := by
    intro j
    rw [← c3Scale_foldr_c3Add_t2,
        outerK_sum_odd_t2 shell2Modes shell2_nodup_t2 shell2_neg_t2 _ (t2O2_odd j) u hReal k,
        c3Scale_mul_t2]
    congr 1
    rw [modeInner_restrict_s2_t2 (t2BasisO2 j) (fun q hq => t2O2_zero_out j q (shell2_disj_s1_t2 q hq))
                                               (fun q hq => t2O2_zero_out j q (shell2_disj_s3_t2 q hq))]
    rfl
  simp only [hE2, hO2, c3Scale_add_right_t2, c3Scale_sumFin3_t2, c3Scale_mul_t2,
             t2LinComb2, t2CoordE2, t2CoordO2]
  congr 1 <;> congr 1 <;> funext j <;> congr 1 <;> grind

private theorem shell3_t2_completeness (u : KVec → C3)
    (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero)
    (k : KVec) (hk : k ∈ shell3Modes) :
    projField ⟨4, by decide⟩ u k = t2LinComb3 u k := by
  rw [projField_t2_eq_grouped_scaled shell3Modes shell3_nodup_t2 6 (by decide) u k (shell3_o24_t2 k hk)]
  have hcongr :
      shell3Modes.foldr (fun k' acc => c3Add (matMulC3 (matScaleInt 6 (partialMatT2 k k')) (u k')) acc) c3Zero =
      shell3Modes.foldr
        (fun k' acc =>
          c3Add
            (c3Add
              (sumFin3C3 (fun j => c3Scale (3 : Rat) (matMulC3 (outerK (t2E3Int j k) (t2E3Int j k')) (u k'))))
              (sumFin3C3 (fun j => c3Scale (1 : Rat) (matMulC3 (outerK (t2O3Int j k) (t2O3Int j k')) (u k')))))
            acc)
        c3Zero := by
    apply foldr_congr_mem_t2
    intro k' hk' acc
    rw [shell3_partialMatT2_decomp k k' hk hk', matMulC3_add_t2, matMulC3_add_t2,
        matMulC3_scaleInt_t2, matMulC3_outerK_zero_t2 k k' (u k') (hDiv k'),
        c3Scale_zero_vec_t2, c3Add_zero_right_t2,
        matMulC3_sumFin3Mat_t2, matMulC3_sumFin3Mat_t2]
    congr 1; congr 1
    · congr 1; funext j; rw [matMulC3_scaleInt_t2]; rfl
    · congr 1; funext j; rw [matMulC3_scaleInt_t2]; rfl
  rw [hcongr, foldr_c3Add_split2_t2, foldr_c3Add_sumFin3_t2, foldr_c3Add_sumFin3_t2]
  have hE3 : ∀ j : Fin 3,
      shell3Modes.foldr (fun k' acc => c3Add (c3Scale (3 : Rat) (matMulC3 (outerK (t2E3Int j k) (t2E3Int j k')) (u k'))) acc) c3Zero =
      c3Scale (3 * modeInner shell123Modes u (t2BasisE3 j)) (t2BasisE3 j k) := by
    intro j
    rw [← c3Scale_foldr_c3Add_t2,
        outerK_sum_even_t2 shell3Modes shell3_nodup_t2 shell3_neg_t2 _ (t2E3_even j) u hReal k,
        c3Scale_mul_t2]
    congr 1
    rw [modeInner_restrict_s3_t2 (t2BasisE3 j) (fun q hq => t2E3_zero_out j q (shell3_disj_s1_t2 q hq))
                                               (fun q hq => t2E3_zero_out j q (shell3_disj_s2_t2 q hq))]
    rfl
  have hO3 : ∀ j : Fin 3,
      shell3Modes.foldr (fun k' acc => c3Add (c3Scale (1 : Rat) (matMulC3 (outerK (t2O3Int j k) (t2O3Int j k')) (u k'))) acc) c3Zero =
      c3Scale (1 * modeInner shell123Modes u (t2BasisO3 j)) (t2BasisO3 j k) := by
    intro j
    rw [← c3Scale_foldr_c3Add_t2,
        outerK_sum_odd_t2 shell3Modes shell3_nodup_t2 shell3_neg_t2 _ (t2O3_odd j) u hReal k,
        c3Scale_mul_t2]
    congr 1
    rw [modeInner_restrict_s3_t2 (t2BasisO3 j) (fun q hq => t2O3_zero_out j q (shell3_disj_s1_t2 q hq))
                                               (fun q hq => t2O3_zero_out j q (shell3_disj_s2_t2 q hq))]
    rfl
  simp only [hE3, hO3, c3Scale_add_right_t2, c3Scale_sumFin3_t2, c3Scale_mul_t2,
             t2LinComb3, t2CoordE3, t2CoordO3]
  congr 1 <;> congr 1 <;> funext j <;> congr 1 <;> grind

-- -----------------------------------------------------------------------------
-- Exact integer-level Gram norms and pairwise orthogonality
-- -----------------------------------------------------------------------------

private theorem modeInner_int_ee_t2 (modes : List KVec) (f g : KVec → KVec) :
    modeInner modes (fun q => kVecToC3 (f q)) (fun q => kVecToC3 (g q)) =
      ((modes.foldr (fun q acc => kDotInt (f q) (g q) + acc) 0 : Int) : Rat) := by
  induction modes with
  | nil => simp [modeInner]
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, c3RealInner_kVecToC3_kVecToC3_t2] at ih ⊢
    rw [ih]; push_cast; rfl

private theorem modeInner_int_oo_t2 (modes : List KVec) (f g : KVec → KVec) :
    modeInner modes (fun q => kVecToImagC3 (f q)) (fun q => kVecToImagC3 (g q)) =
      ((modes.foldr (fun q acc => kDotInt (f q) (g q) + acc) 0 : Int) : Rat) := by
  induction modes with
  | nil => simp [modeInner]
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, c3RealInner_kVecToImagC3_kVecToImagC3_t2] at ih ⊢
    rw [ih]; push_cast; rfl

private theorem modeInner_int_eo_t2 (modes : List KVec) (f g : KVec → KVec) :
    modeInner modes (fun q => kVecToC3 (f q)) (fun q => kVecToImagC3 (g q)) = 0 := by
  induction modes with
  | nil => rfl
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, c3RealInner_kVecToC3_imag_t2] at ih ⊢
    rw [ih]; grind

private theorem modeInner_int_oe_t2 (modes : List KVec) (f g : KVec → KVec) :
    modeInner modes (fun q => kVecToImagC3 (f q)) (fun q => kVecToC3 (g q)) = 0 := by
  induction modes with
  | nil => rfl
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, c3RealInner_kVecToImagC3_real_t2] at ih ⊢
    rw [ih]; grind

private theorem modeDissInner_const_kNormSq_t2 (modes : List KVec) (c : Int)
    (hc : ∀ k ∈ modes, kNormSq k = c) (u v : KVec → C3) :
    modeDissInner modes u v = (c : Rat) * modeInner modes u v := by
  induction modes with
  | nil => simp [modeDissInner, modeInner]
  | cons q rest ih =>
    simp only [modeDissInner, modeInner, List.foldr_cons, hc q (List.mem_cons_self ..)] at ih ⊢
    rw [ih (fun r hr => hc r (List.mem_cons_of_mem q hr))]; grind

-- Norms and intra-shell orthogonality (all decided in kernel!)
private theorem s1_t2e1_gram (i j : Fin 3) :
    modeInner shell1Modes (t2BasisE1 i) (t2BasisE1 j) = if i = j then 4 else 0 := by
  change modeInner shell1Modes (fun q => kVecToC3 (t2E1Int i q)) (fun q => kVecToC3 (t2E1Int j q)) = _
  rw [modeInner_int_ee_t2]
  have h : shell1Modes.foldr (fun q acc => kDotInt (t2E1Int i q) (t2E1Int j q) + acc) 0 =
           if i = j then 4 else 0 := by revert i j; decide
  rw [h]; by_cases hij : i = j <;> simp [hij]

private theorem s1_t2o1_gram (i j : Fin 3) :
    modeInner shell1Modes (t2BasisO1 i) (t2BasisO1 j) = if i = j then 4 else 0 := by
  change modeInner shell1Modes (fun q => kVecToImagC3 (t2O1Int i q)) (fun q => kVecToImagC3 (t2O1Int j q)) = _
  rw [modeInner_int_oo_t2]
  have h : shell1Modes.foldr (fun q acc => kDotInt (t2O1Int i q) (t2O1Int j q) + acc) 0 =
           if i = j then 4 else 0 := by revert i j; decide
  rw [h]; by_cases hij : i = j <;> simp [hij]

private theorem s2_t2e2_gram (i j : Fin 3) :
    modeInner shell2Modes (t2BasisE2 i) (t2BasisE2 j) = if i = j then 16 else 0 := by
  change modeInner shell2Modes (fun q => kVecToC3 (t2E2Int i q)) (fun q => kVecToC3 (t2E2Int j q)) = _
  rw [modeInner_int_ee_t2]
  have h : shell2Modes.foldr (fun q acc => kDotInt (t2E2Int i q) (t2E2Int j q) + acc) 0 =
           if i = j then 16 else 0 := by revert i j; decide
  rw [h]; by_cases hij : i = j <;> simp [hij]

private theorem s2_t2o2_gram (i j : Fin 3) :
    modeInner shell2Modes (t2BasisO2 i) (t2BasisO2 j) = if i = j then 8 else 0 := by
  change modeInner shell2Modes (fun q => kVecToImagC3 (t2O2Int i q)) (fun q => kVecToImagC3 (t2O2Int j q)) = _
  rw [modeInner_int_oo_t2]
  have h : shell2Modes.foldr (fun q acc => kDotInt (t2O2Int i q) (t2O2Int j q) + acc) 0 =
           if i = j then 8 else 0 := by revert i j; decide
  rw [h]; by_cases hij : i = j <;> simp [hij]

private theorem s3_t2e3_gram (i j : Fin 3) :
    modeInner shell3Modes (t2BasisE3 i) (t2BasisE3 j) = if i = j then 16 else 0 := by
  change modeInner shell3Modes (fun q => kVecToC3 (t2E3Int i q)) (fun q => kVecToC3 (t2E3Int j q)) = _
  rw [modeInner_int_ee_t2]
  have h : shell3Modes.foldr (fun q acc => kDotInt (t2E3Int i q) (t2E3Int j q) + acc) 0 =
           if i = j then 16 else 0 := by revert i j; decide
  rw [h]; by_cases hij : i = j <;> simp [hij]

private theorem s3_t2o3_gram (i j : Fin 3) :
    modeInner shell3Modes (t2BasisO3 i) (t2BasisO3 j) = if i = j then 48 else 0 := by
  change modeInner shell3Modes (fun q => kVecToImagC3 (t2O3Int i q)) (fun q => kVecToImagC3 (t2O3Int j q)) = _
  rw [modeInner_int_oo_t2]
  have h : shell3Modes.foldr (fun q acc => kDotInt (t2O3Int i q) (t2O3Int j q) + acc) 0 =
           if i = j then 48 else 0 := by revert i j; decide
  rw [h]; by_cases hij : i = j <;> simp [hij]

private theorem mi_t2_e1_o1 (i j : Fin 3) : modeInner shell1Modes (t2BasisE1 i) (t2BasisO1 j) = 0 :=
  modeInner_int_eo_t2 shell1Modes (t2E1Int i) (t2O1Int j)
private theorem mi_t2_o1_e1 (i j : Fin 3) : modeInner shell1Modes (t2BasisO1 i) (t2BasisE1 j) = 0 :=
  modeInner_int_oe_t2 shell1Modes (t2O1Int i) (t2E1Int j)
private theorem mi_t2_e2_o2 (i j : Fin 3) : modeInner shell2Modes (t2BasisE2 i) (t2BasisO2 j) = 0 :=
  modeInner_int_eo_t2 shell2Modes (t2E2Int i) (t2O2Int j)
private theorem mi_t2_o2_e2 (i j : Fin 3) : modeInner shell2Modes (t2BasisO2 i) (t2BasisE2 j) = 0 :=
  modeInner_int_oe_t2 shell2Modes (t2O2Int i) (t2E2Int j)
private theorem mi_t2_e3_o3 (i j : Fin 3) : modeInner shell3Modes (t2BasisE3 i) (t2BasisO3 j) = 0 :=
  modeInner_int_eo_t2 shell3Modes (t2E3Int i) (t2O3Int j)
private theorem mi_t2_o3_e3 (i j : Fin 3) : modeInner shell3Modes (t2BasisO3 i) (t2BasisE3 j) = 0 :=
  modeInner_int_oe_t2 shell3Modes (t2O3Int i) (t2E3Int j)

-- Parseval helper lemmas
private theorem c3RealInner_add_left_t2 (a b c : C3) :
    c3RealInner (c3Add a b) c = c3RealInner a c + c3RealInner b c := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases c with | mk cx cy cz =>
        cases ax; cases ay; cases az; cases bx; cases by_; cases bz; cases cx; cases cy; cases cz
        simp only [c3RealInner, c3Add, CRat.add]; grind

private theorem c3RealInner_add_right_t2 (a b c : C3) :
    c3RealInner a (c3Add b c) = c3RealInner a b + c3RealInner a c := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases c with | mk cx cy cz =>
        cases ax; cases ay; cases az; cases bx; cases by_; cases bz; cases cx; cases cy; cases cz
        simp only [c3RealInner, c3Add, CRat.add]; grind

private theorem c3RealInner_scale_left_t2 (r : Rat) (a b : C3) :
    c3RealInner (c3Scale r a) b = r * c3RealInner a b := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases ax; cases ay; cases az; cases bx; cases by_; cases bz
      simp only [c3RealInner, c3Scale]; grind

private theorem c3RealInner_scale_right_t2 (r : Rat) (a b : C3) :
    c3RealInner a (c3Scale r b) = r * c3RealInner a b := by
  cases a with | mk ax ay az =>
    cases b with | mk bx by_ bz =>
      cases ax; cases ay; cases az; cases bx; cases by_; cases bz
      simp only [c3RealInner, c3Scale]; grind

private theorem modeInner_add_left_t2 (modes : List KVec) (u v w : KVec → C3) :
    modeInner modes (fun k => c3Add (u k) (v k)) w =
      modeInner modes u w + modeInner modes v w := by
  induction modes with
  | nil => simp only [modeInner, List.foldr_nil, Rat.add_zero]
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, c3RealInner_add_left_t2] at ih ⊢; rw [ih]; grind

private theorem modeInner_add_right_t2 (modes : List KVec) (u v w : KVec → C3) :
    modeInner modes u (fun k => c3Add (v k) (w k)) =
      modeInner modes u v + modeInner modes u w := by
  induction modes with
  | nil => simp only [modeInner, List.foldr_nil, Rat.add_zero]
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, c3RealInner_add_right_t2] at ih ⊢; rw [ih]; grind

private theorem modeInner_scale_left_t2 (modes : List KVec) (r : Rat) (u v : KVec → C3) :
    modeInner modes (fun k => c3Scale r (u k)) v = r * modeInner modes u v := by
  induction modes with
  | nil => simp [modeInner]
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, c3RealInner_scale_left_t2] at ih ⊢; rw [ih]; grind

private theorem modeInner_scale_right_t2 (modes : List KVec) (r : Rat) (u v : KVec → C3) :
    modeInner modes u (fun k => c3Scale r (v k)) = r * modeInner modes u v := by
  induction modes with
  | nil => simp [modeInner]
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons, c3RealInner_scale_right_t2] at ih ⊢; rw [ih]; grind

private theorem modeInner_symm_t2 (modes : List KVec) (u v : KVec → C3) :
    modeInner modes u v = modeInner modes v u := by
  induction modes with
  | nil => rfl
  | cons q rest ih =>
    simp only [modeInner, List.foldr_cons] at ih ⊢
    rw [ih]; simp only [c3RealInner]; grind

private theorem modeEnergy_congr_t2 (modes : List KVec) (u v : KVec → C3)
    (h : ∀ k ∈ modes, u k = v k) : modeEnergy modes u = modeEnergy modes v := by
  induction modes with
  | nil => rfl
  | cons q rest ih =>
    simp only [modeEnergy, modeInner, List.foldr_cons, h q (List.mem_cons_self ..)] at ih ⊢
    rw [ih (fun r hr => h r (List.mem_cons_of_mem q hr))]

private theorem modeEnergy_sumFin3_orth_t2 (modes : List KVec) (c : Fin 3 → Rat)
    (b : Fin 3 → KVec → C3) (w : Rat)
    (hgram : ∀ i j : Fin 3, modeInner modes (b i) (b j) = if i = j then w else 0) :
    modeEnergy modes (fun k => sumFin3C3 (fun j => c3Scale (c j) (b j k))) =
      w * sumFin3Rat (fun j => c j * c j) := by
  simp only [modeEnergy, sumFin3C3, sumFin3Rat,
             modeInner_add_left_t2, modeInner_add_right_t2,
             modeInner_scale_left_t2, modeInner_scale_right_t2, hgram]
  simp [Fin.ext_iff]
  grind

private theorem modeInner_sumFin3_zero_t2 (modes : List KVec) (c d : Fin 3 → Rat)
    (b1 b2 : Fin 3 → KVec → C3)
    (hzero : ∀ i j : Fin 3, modeInner modes (b1 i) (b2 j) = 0) :
    modeInner modes (fun k => sumFin3C3 (fun j => c3Scale (c j) (b1 j k)))
                    (fun k => sumFin3C3 (fun j => c3Scale (d j) (b2 j k))) = 0 := by
  simp only [sumFin3C3, modeInner_add_left_t2, modeInner_add_right_t2,
             modeInner_scale_left_t2, modeInner_scale_right_t2, hzero]
  grind

private theorem modeEnergy_add_orth_t2 (modes : List KVec) (u v : KVec → C3)
    (horth : modeInner modes u v = 0) :
    modeEnergy modes (fun k => c3Add (u k) (v k)) = modeEnergy modes u + modeEnergy modes v := by
  simp only [modeEnergy, modeInner_add_left_t2, modeInner_add_right_t2]
  have hvu : modeInner modes v u = 0 := by rw [modeInner_symm_t2]; exact horth
  rw [horth, hvu]; grind

private theorem rat_sq_nonneg_t2 (x : Rat) : (0 : Rat) ≤ x * x := by
  by_cases h : (0 : Rat) ≤ x
  · exact Rat.mul_nonneg h h
  · have hnx : (0 : Rat) ≤ -x := by grind
    have hsq := Rat.mul_nonneg hnx hnx
    grind

private theorem sumFin3Rat_sq_nonneg_t2 (c : Fin 3 → Rat) :
    (0 : Rat) ≤ sumFin3Rat (fun j => c j * c j) := by
  simp only [sumFin3Rat]
  have h0 := rat_sq_nonneg_t2 (c ⟨0, by decide⟩)
  have h1 := rat_sq_nonneg_t2 (c ⟨1, by decide⟩)
  have h2 := rat_sq_nonneg_t2 (c ⟨2, by decide⟩)
  grind

private theorem actC3_zero_t2 (g : Fin 24) : actC3 g c3Zero = c3Zero := by
  simp only [actC3, matMulC3, c3Zero, CRat.zero]
  congr 1 <;> congr 1 <;> grind

private theorem actK_inv24_self_t2 (g : Fin 24) (k : KVec) :
    actK g (actK (inv24 g) k) = k := by
  rcases k with ⟨kx, ky, kz⟩
  have hmat : ∀ h : Fin 24,
      (o24Mat h).1.1 * (o24Mat (inv24 h)).1.1 + (o24Mat h).1.2.1 * (o24Mat (inv24 h)).2.1.1 + (o24Mat h).1.2.2 * (o24Mat (inv24 h)).2.2.1 = 1 ∧
      (o24Mat h).1.1 * (o24Mat (inv24 h)).1.2.1 + (o24Mat h).1.2.1 * (o24Mat (inv24 h)).2.1.2.1 + (o24Mat h).1.2.2 * (o24Mat (inv24 h)).2.2.2.1 = 0 ∧
      (o24Mat h).1.1 * (o24Mat (inv24 h)).1.2.2 + (o24Mat h).1.2.1 * (o24Mat (inv24 h)).2.1.2.2 + (o24Mat h).1.2.2 * (o24Mat (inv24 h)).2.2.2.2 = 0 ∧
      (o24Mat h).2.1.1 * (o24Mat (inv24 h)).1.1 + (o24Mat h).2.1.2.1 * (o24Mat (inv24 h)).2.1.1 + (o24Mat h).2.1.2.2 * (o24Mat (inv24 h)).2.2.1 = 0 ∧
      (o24Mat h).2.1.1 * (o24Mat (inv24 h)).1.2.1 + (o24Mat h).2.1.2.1 * (o24Mat (inv24 h)).2.1.2.1 + (o24Mat h).2.1.2.2 * (o24Mat (inv24 h)).2.2.2.1 = 1 ∧
      (o24Mat h).2.1.1 * (o24Mat (inv24 h)).1.2.2 + (o24Mat h).2.1.2.1 * (o24Mat (inv24 h)).2.1.2.2 + (o24Mat h).2.1.2.2 * (o24Mat (inv24 h)).2.2.2.2 = 0 ∧
      (o24Mat h).2.2.1 * (o24Mat (inv24 h)).1.1 + (o24Mat h).2.2.2.1 * (o24Mat (inv24 h)).2.1.1 + (o24Mat h).2.2.2.2 * (o24Mat (inv24 h)).2.2.1 = 0 ∧
      (o24Mat h).2.2.1 * (o24Mat (inv24 h)).1.2.1 + (o24Mat h).2.2.2.1 * (o24Mat (inv24 h)).2.1.2.1 + (o24Mat h).2.2.2.2 * (o24Mat (inv24 h)).2.2.2.1 = 0 ∧
      (o24Mat h).2.2.1 * (o24Mat (inv24 h)).1.2.2 + (o24Mat h).2.2.2.1 * (o24Mat (inv24 h)).2.1.2.2 + (o24Mat h).2.2.2.2 * (o24Mat (inv24 h)).2.2.2.2 = 1 := by
    decide
  rcases hmat g with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  clear hmat
  have lin' : ∀ r0 r1 r2 a0 a1 a2 b0 b1 b2 c0 c1 c2 : Int,
      r0 * (a0 * kx + a1 * ky + a2 * kz) + r1 * (b0 * kx + b1 * ky + b2 * kz) + r2 * (c0 * kx + c1 * ky + c2 * kz) =
      (r0 * a0 + r1 * b0 + r2 * c0) * kx + (r0 * a1 + r1 * b1 + r2 * c1) * ky + (r0 * a2 + r1 * b2 + r2 * c2) * kz := by
    intro r0 r1 r2 a0 a1 a2 b0 b1 b2 c0 c1 c2; grind
  simp only [actK, matMulVec, dot3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only; rw [lin', h00, h01, h02]; simp
  · dsimp only; rw [lin', h10, h11, h12]; simp
  · dsimp only; rw [lin', h20, h21, h22]; simp

private theorem actK_id_3_t2 (k : KVec) : actK (inv24 ⟨3, by decide⟩) k = k := by
  rcases k with ⟨kx, ky, kz⟩
  have h : o24Mat (inv24 ⟨3, by decide⟩) = ((1, 0, 0), (0, 1, 0), (0, 0, 1)) := by decide
  simp only [actK, matMulVec, dot3, h]
  simp

private theorem projField_t2_fix_of_shell (S : List KVec) (b : KVec → C3)
    (hS : ∀ k, (∀ g : Fin 24, actK (inv24 g) k ∈ S) ↔ k ∈ S)
    (hzero : ∀ k, k ∉ S → b k = c3Zero)
    (hfix_on : ∀ k ∈ S, projField ⟨4, by decide⟩ b k = b k) :
    ∀ k, projField ⟨4, by decide⟩ b k = b k := by
  have hinv_inv : ∀ x : Fin 24, inv24 (inv24 x) = x := by decide
  intro k
  by_cases hk : k ∈ S
  · exact hfix_on k hk
  · rw [hzero k hk]
    simp only [projField, sumFin24]
    have hact_zero : ∀ g : Fin 24, actField g b k = c3Zero := by
      intro g
      have hn : actK (inv24 g) k ∉ S := by
        intro hin
        have hback : actK g (actK (inv24 g) k) ∈ S := by
          have hmem_inv : ∀ h : Fin 24, actK (inv24 h) (actK (inv24 g) k) ∈ S :=
            (hS (actK (inv24 g) k)).mpr hin
          have := hmem_inv (inv24 g)
          rw [hinv_inv g] at this; exact this
        rw [actK_inv24_self_t2 g k] at hback; exact hk hback
      simp only [actField, hzero _ hn, actC3_zero_t2]
    have hfold :
        allFin24.foldr
          (fun g acc => c3Add (c3Scale (o24Char ⟨4, by decide⟩ (classOf24 g)) (actField g b k)) acc)
          c3Zero = c3Zero := by
      apply foldr_c3Add_zero_of_all_zero_t2
      intro g _
      rw [hact_zero g, c3Scale_zero_vec_t2]
    rw [hfold, c3Scale_zero_vec_t2]

private theorem t2_div_self_4 : (4 : Rat) / 4 = 1 := by grind
private theorem t2_div_self_8 : (8 : Rat) / 8 = 1 := by grind
private theorem t2_div_self_16 : (16 : Rat) / 16 = 1 := by grind
private theorem t2_div_self_48 : (48 : Rat) / 48 = 1 := by grind
private theorem t2_zero_div_4 : (0 : Rat) / 4 = 0 := by grind
private theorem t2_zero_div_8 : (0 : Rat) / 8 = 0 := by grind
private theorem t2_zero_div_16 : (0 : Rat) / 16 = 0 := by grind
private theorem t2_zero_div_48 : (0 : Rat) / 48 = 0 := by grind

-- -----------------------------------------------------------------------------
-- 4 Public Theorems for Part XXXV
-- -----------------------------------------------------------------------------

/-- (1) Exact 18D real solenoidal `T2` (`ρ = 4`) basis on `shell123Modes`
    (6D on `shell1Modes`, 6D on `shell2Modes`, 6D on `shell3Modes`), given as
    6 `Fin 3`-indexed integer-coordinate families: reality, divergence-free,
    exact `T2` invariance (`projField 4 b = b`), exact energy/dissipation norms,
    and full pairwise orthogonality across all 18 basis vectors. -/
theorem abc_o24_t2_shell123_exact_basis_and_orthogonality :
    -- Reality
    (∀ j : Fin 3, ∀ k, t2BasisE1 j (kNeg k) = (t2BasisE1 j k).conj ∧
                       t2BasisO1 j (kNeg k) = (t2BasisO1 j k).conj ∧
                       t2BasisE2 j (kNeg k) = (t2BasisE2 j k).conj ∧
                       t2BasisO2 j (kNeg k) = (t2BasisO2 j k).conj ∧
                       t2BasisE3 j (kNeg k) = (t2BasisE3 j k).conj ∧
                       t2BasisO3 j (kNeg k) = (t2BasisO3 j k).conj) ∧
    -- Divergence-free
    (∀ j : Fin 3, ∀ k, kDotC3 k (t2BasisE1 j k) = CRat.zero ∧
                       kDotC3 k (t2BasisO1 j k) = CRat.zero ∧
                       kDotC3 k (t2BasisE2 j k) = CRat.zero ∧
                       kDotC3 k (t2BasisO2 j k) = CRat.zero ∧
                       kDotC3 k (t2BasisE3 j k) = CRat.zero ∧
                       kDotC3 k (t2BasisO3 j k) = CRat.zero) ∧
    -- Exact T2 invariance (projField 4 b = b everywhere)
    (∀ j : Fin 3, ∀ k, projField ⟨4, by decide⟩ (t2BasisE1 j) k = t2BasisE1 j k ∧
                       projField ⟨4, by decide⟩ (t2BasisO1 j) k = t2BasisO1 j k ∧
                       projField ⟨4, by decide⟩ (t2BasisE2 j) k = t2BasisE2 j k ∧
                       projField ⟨4, by decide⟩ (t2BasisO2 j) k = t2BasisO2 j k ∧
                       projField ⟨4, by decide⟩ (t2BasisE3 j) k = t2BasisE3 j k ∧
                       projField ⟨4, by decide⟩ (t2BasisO3 j) k = t2BasisO3 j k) ∧
    -- Exact Gram matrices (norms & intra-shell orthogonality)
    (∀ i j : Fin 3,
      modeInner shell1Modes (t2BasisE1 i) (t2BasisE1 j) = (if i = j then 4 else 0) ∧
      modeInner shell1Modes (t2BasisO1 i) (t2BasisO1 j) = (if i = j then 4 else 0) ∧
      modeInner shell1Modes (t2BasisE1 i) (t2BasisO1 j) = 0 ∧
      modeInner shell2Modes (t2BasisE2 i) (t2BasisE2 j) = (if i = j then 16 else 0) ∧
      modeInner shell2Modes (t2BasisO2 i) (t2BasisO2 j) = (if i = j then 8 else 0) ∧
      modeInner shell2Modes (t2BasisE2 i) (t2BasisO2 j) = 0 ∧
      modeInner shell3Modes (t2BasisE3 i) (t2BasisE3 j) = (if i = j then 16 else 0) ∧
      modeInner shell3Modes (t2BasisO3 i) (t2BasisO3 j) = (if i = j then 48 else 0) ∧
      modeInner shell3Modes (t2BasisE3 i) (t2BasisO3 j) = 0) ∧
    -- Exact dissipation diagonal norms (D = |k|² E)
    (∀ j : Fin 3,
      modeDiss shell123Modes (t2BasisE1 j) = 4 ∧
      modeDiss shell123Modes (t2BasisO1 j) = 4 ∧
      modeDiss shell123Modes (t2BasisE2 j) = 32 ∧
      modeDiss shell123Modes (t2BasisO2 j) = 16 ∧
      modeDiss shell123Modes (t2BasisE3 j) = 48 ∧
      modeDiss shell123Modes (t2BasisO3 j) = 144) := by
  have hs1_closed : ∀ k, (∀ g : Fin 24, actK (inv24 g) k ∈ shell1Modes) ↔ k ∈ shell1Modes := by
    intro k
    refine ⟨fun h => ?_, fun hk g => shell1_o24_t2 k hk g⟩
    have := h ⟨3, by decide⟩
    rw [actK_id_3_t2 k] at this; exact this
  have hs2_closed : ∀ k, (∀ g : Fin 24, actK (inv24 g) k ∈ shell2Modes) ↔ k ∈ shell2Modes := by
    intro k
    refine ⟨fun h => ?_, fun hk g => shell2_o24_t2 k hk g⟩
    have := h ⟨3, by decide⟩
    rw [actK_id_3_t2 k] at this; exact this
  have hs3_closed : ∀ k, (∀ g : Fin 24, actK (inv24 g) k ∈ shell3Modes) ↔ k ∈ shell3Modes := by
    intro k
    refine ⟨fun h => ?_, fun hk g => shell3_o24_t2 k hk g⟩
    have := h ⟨3, by decide⟩
    rw [actK_id_3_t2 k] at this; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j k
    exact ⟨t2E1_real j k, t2O1_real j k, t2E2_real j k, t2O2_real j k,
           t2E3_real j k, t2O3_real j k⟩
  · intro j k
    exact ⟨t2E1_div j k, t2O1_div j k, t2E2_div j k, t2O2_div j k,
           t2E3_div j k, t2O3_div j k⟩
  · intro j k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply projField_t2_fix_of_shell shell1Modes _ hs1_closed (t2E1_zero_out j) _ k
      intro q hq; rw [shell1_t2_completeness _ (t2E1_real j) q hq]
      simp only [t2LinComb1, t2CoordE1, t2CoordO1, sumFin3C3]
      simp only [modeInner_restrict_s1_t2 _ (fun r hr => t2E1_zero_out _ r (shell1_disj_s2_t2 r hr))
                                            (fun r hr => t2E1_zero_out _ r (shell1_disj_s3_t2 r hr)),
                 modeInner_restrict_s1_t2 _ (fun r hr => t2O1_zero_out _ r (shell1_disj_s2_t2 r hr))
                                            (fun r hr => t2O1_zero_out _ r (shell1_disj_s3_t2 r hr)),
                 s1_t2e1_gram, mi_t2_e1_o1]
      match j with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        simp [t2_div_self_4, t2_zero_div_4, c3Scale_zero_left_t2, c3Scale_one_t2, c3Add_zero_left_t2, c3Add_zero_right_t2]
    · apply projField_t2_fix_of_shell shell1Modes _ hs1_closed (t2O1_zero_out j) _ k
      intro q hq; rw [shell1_t2_completeness _ (t2O1_real j) q hq]
      simp only [t2LinComb1, t2CoordE1, t2CoordO1, sumFin3C3]
      simp only [modeInner_restrict_s1_t2 _ (fun r hr => t2E1_zero_out _ r (shell1_disj_s2_t2 r hr))
                                            (fun r hr => t2E1_zero_out _ r (shell1_disj_s3_t2 r hr)),
                 modeInner_restrict_s1_t2 _ (fun r hr => t2O1_zero_out _ r (shell1_disj_s2_t2 r hr))
                                            (fun r hr => t2O1_zero_out _ r (shell1_disj_s3_t2 r hr)),
                 s1_t2o1_gram, mi_t2_o1_e1]
      match j with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        simp [t2_div_self_4, t2_zero_div_4, c3Scale_zero_left_t2, c3Scale_one_t2, c3Add_zero_left_t2, c3Add_zero_right_t2]
    · apply projField_t2_fix_of_shell shell2Modes _ hs2_closed (t2E2_zero_out j) _ k
      intro q hq; rw [shell2_t2_completeness _ (t2E2_real j) (t2E2_div j) q hq]
      simp only [t2LinComb2, t2CoordE2, t2CoordO2, sumFin3C3]
      simp only [modeInner_restrict_s2_t2 _ (fun r hr => t2E2_zero_out _ r (shell2_disj_s1_t2 r hr))
                                            (fun r hr => t2E2_zero_out _ r (shell2_disj_s3_t2 r hr)),
                 modeInner_restrict_s2_t2 _ (fun r hr => t2O2_zero_out _ r (shell2_disj_s1_t2 r hr))
                                            (fun r hr => t2O2_zero_out _ r (shell2_disj_s3_t2 r hr)),
                 s2_t2e2_gram, mi_t2_e2_o2]
      match j with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        simp [t2_div_self_16, t2_zero_div_16, t2_zero_div_8, c3Scale_zero_left_t2, c3Scale_one_t2, c3Add_zero_left_t2, c3Add_zero_right_t2]
    · apply projField_t2_fix_of_shell shell2Modes _ hs2_closed (t2O2_zero_out j) _ k
      intro q hq; rw [shell2_t2_completeness _ (t2O2_real j) (t2O2_div j) q hq]
      simp only [t2LinComb2, t2CoordE2, t2CoordO2, sumFin3C3]
      simp only [modeInner_restrict_s2_t2 _ (fun r hr => t2E2_zero_out _ r (shell2_disj_s1_t2 r hr))
                                            (fun r hr => t2E2_zero_out _ r (shell2_disj_s3_t2 r hr)),
                 modeInner_restrict_s2_t2 _ (fun r hr => t2O2_zero_out _ r (shell2_disj_s1_t2 r hr))
                                            (fun r hr => t2O2_zero_out _ r (shell2_disj_s3_t2 r hr)),
                 s2_t2o2_gram, mi_t2_o2_e2]
      match j with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        simp [t2_div_self_8, t2_zero_div_16, t2_zero_div_8, c3Scale_zero_left_t2, c3Scale_one_t2, c3Add_zero_left_t2, c3Add_zero_right_t2]
    · apply projField_t2_fix_of_shell shell3Modes _ hs3_closed (t2E3_zero_out j) _ k
      intro q hq; rw [shell3_t2_completeness _ (t2E3_real j) (t2E3_div j) q hq]
      simp only [t2LinComb3, t2CoordE3, t2CoordO3, sumFin3C3]
      simp only [modeInner_restrict_s3_t2 _ (fun r hr => t2E3_zero_out _ r (shell3_disj_s1_t2 r hr))
                                            (fun r hr => t2E3_zero_out _ r (shell3_disj_s2_t2 r hr)),
                 modeInner_restrict_s3_t2 _ (fun r hr => t2O3_zero_out _ r (shell3_disj_s1_t2 r hr))
                                            (fun r hr => t2O3_zero_out _ r (shell3_disj_s2_t2 r hr)),
                 s3_t2e3_gram, mi_t2_e3_o3]
      match j with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        simp [t2_div_self_16, t2_zero_div_16, t2_zero_div_48, c3Scale_zero_left_t2, c3Scale_one_t2, c3Add_zero_left_t2, c3Add_zero_right_t2]
    · apply projField_t2_fix_of_shell shell3Modes _ hs3_closed (t2O3_zero_out j) _ k
      intro q hq; rw [shell3_t2_completeness _ (t2O3_real j) (t2O3_div j) q hq]
      simp only [t2LinComb3, t2CoordE3, t2CoordO3, sumFin3C3]
      simp only [modeInner_restrict_s3_t2 _ (fun r hr => t2E3_zero_out _ r (shell3_disj_s1_t2 r hr))
                                            (fun r hr => t2E3_zero_out _ r (shell3_disj_s2_t2 r hr)),
                 modeInner_restrict_s3_t2 _ (fun r hr => t2O3_zero_out _ r (shell3_disj_s1_t2 r hr))
                                            (fun r hr => t2O3_zero_out _ r (shell3_disj_s2_t2 r hr)),
                 s3_t2o3_gram, mi_t2_o3_e3]
      match j with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ =>
        simp [t2_div_self_48, t2_zero_div_16, t2_zero_div_48, c3Scale_zero_left_t2, c3Scale_one_t2, c3Add_zero_left_t2, c3Add_zero_right_t2]
  · intro i j
    exact ⟨s1_t2e1_gram i j, s1_t2o1_gram i j, mi_t2_e1_o1 i j,
           s2_t2e2_gram i j, s2_t2o2_gram i j, mi_t2_e2_o2 i j,
           s3_t2e3_gram i j, s3_t2o3_gram i j, mi_t2_e3_o3 i j⟩
  · intro j
    have d1_zero : ∀ b : KVec → C3,
        (∀ r ∈ shell2Modes, b r = c3Zero) → (∀ r ∈ shell3Modes, b r = c3Zero) →
        modeDiss shell123Modes b = 1 * modeInner shell1Modes b b := by
      intro b h2 h3
      change modeDissInner (shell1Modes ++ shell2Modes ++ shell3Modes) b b = _
      rw [modeDissInner_append_t2, modeDissInner_append_t2,
          modeDissInner_const_kNormSq_t2 shell1Modes 1 shell1_kNormSq_t2,
          modeDissInner_const_kNormSq_t2 shell2Modes 2 shell2_kNormSq_t2,
          modeDissInner_const_kNormSq_t2 shell3Modes 3 shell3_kNormSq_t2,
          modeInner_eq_zero_right_t2 shell2Modes b b h2,
          modeInner_eq_zero_right_t2 shell3Modes b b h3]
      grind
    have d2_zero : ∀ b : KVec → C3,
        (∀ r ∈ shell1Modes, b r = c3Zero) → (∀ r ∈ shell3Modes, b r = c3Zero) →
        modeDiss shell123Modes b = 2 * modeInner shell2Modes b b := by
      intro b h1 h3
      change modeDissInner (shell1Modes ++ shell2Modes ++ shell3Modes) b b = _
      rw [modeDissInner_append_t2, modeDissInner_append_t2,
          modeDissInner_const_kNormSq_t2 shell1Modes 1 shell1_kNormSq_t2,
          modeDissInner_const_kNormSq_t2 shell2Modes 2 shell2_kNormSq_t2,
          modeDissInner_const_kNormSq_t2 shell3Modes 3 shell3_kNormSq_t2,
          modeInner_eq_zero_right_t2 shell1Modes b b h1,
          modeInner_eq_zero_right_t2 shell3Modes b b h3]
      grind
    have d3_zero : ∀ b : KVec → C3,
        (∀ r ∈ shell1Modes, b r = c3Zero) → (∀ r ∈ shell2Modes, b r = c3Zero) →
        modeDiss shell123Modes b = 3 * modeInner shell3Modes b b := by
      intro b h1 h2
      change modeDissInner (shell1Modes ++ shell2Modes ++ shell3Modes) b b = _
      rw [modeDissInner_append_t2, modeDissInner_append_t2,
          modeDissInner_const_kNormSq_t2 shell1Modes 1 shell1_kNormSq_t2,
          modeDissInner_const_kNormSq_t2 shell2Modes 2 shell2_kNormSq_t2,
          modeDissInner_const_kNormSq_t2 shell3Modes 3 shell3_kNormSq_t2,
          modeInner_eq_zero_right_t2 shell1Modes b b h1,
          modeInner_eq_zero_right_t2 shell2Modes b b h2]
      grind
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [d1_zero _ (fun r hr => t2E1_zero_out j r (shell1_disj_s2_t2 r hr))
                    (fun r hr => t2E1_zero_out j r (shell1_disj_s3_t2 r hr)), s1_t2e1_gram]; simp
    · rw [d1_zero _ (fun r hr => t2O1_zero_out j r (shell1_disj_s2_t2 r hr))
                    (fun r hr => t2O1_zero_out j r (shell1_disj_s3_t2 r hr)), s1_t2o1_gram]; simp
    · rw [d2_zero _ (fun r hr => t2E2_zero_out j r (shell2_disj_s1_t2 r hr))
                    (fun r hr => t2E2_zero_out j r (shell2_disj_s3_t2 r hr)), s2_t2e2_gram]; simp; grind
    · rw [d2_zero _ (fun r hr => t2O2_zero_out j r (shell2_disj_s1_t2 r hr))
                    (fun r hr => t2O2_zero_out j r (shell2_disj_s3_t2 r hr)), s2_t2o2_gram]; simp; grind
    · rw [d3_zero _ (fun r hr => t2E3_zero_out j r (shell3_disj_s1_t2 r hr))
                    (fun r hr => t2E3_zero_out j r (shell3_disj_s2_t2 r hr)), s3_t2e3_gram]; simp; grind
    · rw [d3_zero _ (fun r hr => t2O3_zero_out j r (shell3_disj_s1_t2 r hr))
                    (fun r hr => t2O3_zero_out j r (shell3_disj_s2_t2 r hr)), s3_t2o3_gram]; simp; grind

/-- (2) Complete real solenoidal `T2` (`ρ = 4`) decomposition on `shell123Modes`:
    for every real divergence-free Fourier field `u`, `projField 4 u` equals the
    explicit 18-term linear combination `t2LinComb u` on all 26 modes of
    `shell123Modes`. -/
theorem abc_o24_shell123_t2_real_solenoidal_completeness (u : KVec → C3)
    (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    ∀ k ∈ shell123Modes, projField ⟨4, by decide⟩ u k = t2LinComb u k := by
  intro k hk
  simp only [shell123Modes, List.mem_append] at hk
  rcases hk with (h1 | h2) | h3
  · rw [shell1_t2_completeness u hReal k h1]
    simp only [t2LinComb, t2LinComb2, t2LinComb3, sumFin3C3,
               t2E2_zero_out _ k (shell2_disj_s1_t2 k h1),
               t2O2_zero_out _ k (shell2_disj_s1_t2 k h1),
               t2E3_zero_out _ k (shell3_disj_s1_t2 k h1),
               t2O3_zero_out _ k (shell3_disj_s1_t2 k h1),
               c3Scale_zero_vec_t2, c3Add_zero_right_t2]
  · rw [shell2_t2_completeness u hReal hDiv k h2]
    simp only [t2LinComb, t2LinComb1, t2LinComb3, sumFin3C3,
               t2E1_zero_out _ k (shell1_disj_s2_t2 k h2),
               t2O1_zero_out _ k (shell1_disj_s2_t2 k h2),
               t2E3_zero_out _ k (shell3_disj_s2_t2 k h2),
               t2O3_zero_out _ k (shell3_disj_s2_t2 k h2),
               c3Scale_zero_vec_t2, c3Add_zero_left_t2, c3Add_zero_right_t2]
  · rw [shell3_t2_completeness u hReal hDiv k h3]
    simp only [t2LinComb, t2LinComb1, t2LinComb2, sumFin3C3,
               t2E1_zero_out _ k (shell1_disj_s3_t2 k h3),
               t2O1_zero_out _ k (shell1_disj_s3_t2 k h3),
               t2E2_zero_out _ k (shell2_disj_s3_t2 k h3),
               t2O2_zero_out _ k (shell2_disj_s3_t2 k h3),
               c3Scale_zero_vec_t2, c3Add_zero_left_t2, c3Add_zero_right_t2]

/-- (3) Exact 18-coordinate Parseval formulas for `modeEnergy` and `modeDiss` of
    `projField 4 u` (`T2`, 18D) on `shell1Modes`, `shell2Modes`, `shell3Modes`,
    and `shell123Modes`, together with the sharp spectral bounds
    `E(P_{T2} u) ≤ D(P_{T2} u) ≤ 3 E(P_{T2} u)`. -/
theorem abc_o24_shell123_t2_exact_parseval (u : KVec → C3)
    (hReal : ∀ k, u (kNeg k) = (u k).conj)
    (hDiv : ∀ k, kDotC3 k (u k) = CRat.zero) :
    let e1 := 4 * sumFin3Rat (fun j => t2CoordE1 j u * t2CoordE1 j u) +
              4 * sumFin3Rat (fun j => t2CoordO1 j u * t2CoordO1 j u)
    let e2 := 16 * sumFin3Rat (fun j => t2CoordE2 j u * t2CoordE2 j u) +
              8 * sumFin3Rat (fun j => t2CoordO2 j u * t2CoordO2 j u)
    let e3 := 16 * sumFin3Rat (fun j => t2CoordE3 j u * t2CoordE3 j u) +
              48 * sumFin3Rat (fun j => t2CoordO3 j u * t2CoordO3 j u)
    modeEnergy shell1Modes (projField ⟨4, by decide⟩ u) = e1 ∧
    modeEnergy shell2Modes (projField ⟨4, by decide⟩ u) = e2 ∧
    modeEnergy shell3Modes (projField ⟨4, by decide⟩ u) = e3 ∧
    modeEnergy shell123Modes (projField ⟨4, by decide⟩ u) = e1 + e2 + e3 ∧
    modeDiss shell123Modes (projField ⟨4, by decide⟩ u) = e1 + 2 * e2 + 3 * e3 ∧
    modeEnergy shell123Modes (projField ⟨4, by decide⟩ u) ≤
      modeDiss shell123Modes (projField ⟨4, by decide⟩ u) ∧
    modeDiss shell123Modes (projField ⟨4, by decide⟩ u) ≤
      3 * modeEnergy shell123Modes (projField ⟨4, by decide⟩ u) := by
  have hE1 : modeEnergy shell1Modes (projField ⟨4, by decide⟩ u) =
      4 * sumFin3Rat (fun j => t2CoordE1 j u * t2CoordE1 j u) +
      4 * sumFin3Rat (fun j => t2CoordO1 j u * t2CoordO1 j u) := by
    rw [modeEnergy_congr_t2 shell1Modes _ (t2LinComb1 u) (shell1_t2_completeness u hReal)]
    have h_eo : modeInner shell1Modes
        (fun k => sumFin3C3 (fun j => c3Scale (t2CoordE1 j u) (t2BasisE1 j k)))
        (fun k => sumFin3C3 (fun j => c3Scale (t2CoordO1 j u) (t2BasisO1 j k))) = 0 :=
      modeInner_sumFin3_zero_t2 _ _ _ _ _ mi_t2_e1_o1
    rw [show t2LinComb1 u = fun k =>
          c3Add (sumFin3C3 (fun j => c3Scale (t2CoordE1 j u) (t2BasisE1 j k)))
                (sumFin3C3 (fun j => c3Scale (t2CoordO1 j u) (t2BasisO1 j k))) from rfl,
        modeEnergy_add_orth_t2 shell1Modes _ _ h_eo,
        modeEnergy_sumFin3_orth_t2 shell1Modes _ _ 4 s1_t2e1_gram,
        modeEnergy_sumFin3_orth_t2 shell1Modes _ _ 4 s1_t2o1_gram]
  have hE2 : modeEnergy shell2Modes (projField ⟨4, by decide⟩ u) =
      16 * sumFin3Rat (fun j => t2CoordE2 j u * t2CoordE2 j u) +
      8 * sumFin3Rat (fun j => t2CoordO2 j u * t2CoordO2 j u) := by
    rw [modeEnergy_congr_t2 shell2Modes _ (t2LinComb2 u) (shell2_t2_completeness u hReal hDiv)]
    have h_eo : modeInner shell2Modes
        (fun k => sumFin3C3 (fun j => c3Scale (t2CoordE2 j u) (t2BasisE2 j k)))
        (fun k => sumFin3C3 (fun j => c3Scale (t2CoordO2 j u) (t2BasisO2 j k))) = 0 :=
      modeInner_sumFin3_zero_t2 _ _ _ _ _ mi_t2_e2_o2
    rw [show t2LinComb2 u = fun k =>
          c3Add (sumFin3C3 (fun j => c3Scale (t2CoordE2 j u) (t2BasisE2 j k)))
                (sumFin3C3 (fun j => c3Scale (t2CoordO2 j u) (t2BasisO2 j k))) from rfl,
        modeEnergy_add_orth_t2 shell2Modes _ _ h_eo,
        modeEnergy_sumFin3_orth_t2 shell2Modes _ _ 16 s2_t2e2_gram,
        modeEnergy_sumFin3_orth_t2 shell2Modes _ _ 8 s2_t2o2_gram]
  have hE3 : modeEnergy shell3Modes (projField ⟨4, by decide⟩ u) =
      16 * sumFin3Rat (fun j => t2CoordE3 j u * t2CoordE3 j u) +
      48 * sumFin3Rat (fun j => t2CoordO3 j u * t2CoordO3 j u) := by
    rw [modeEnergy_congr_t2 shell3Modes _ (t2LinComb3 u) (shell3_t2_completeness u hReal hDiv)]
    have h_eo : modeInner shell3Modes
        (fun k => sumFin3C3 (fun j => c3Scale (t2CoordE3 j u) (t2BasisE3 j k)))
        (fun k => sumFin3C3 (fun j => c3Scale (t2CoordO3 j u) (t2BasisO3 j k))) = 0 :=
      modeInner_sumFin3_zero_t2 _ _ _ _ _ mi_t2_e3_o3
    rw [show t2LinComb3 u = fun k =>
          c3Add (sumFin3C3 (fun j => c3Scale (t2CoordE3 j u) (t2BasisE3 j k)))
                (sumFin3C3 (fun j => c3Scale (t2CoordO3 j u) (t2BasisO3 j k))) from rfl,
        modeEnergy_add_orth_t2 shell3Modes _ _ h_eo,
        modeEnergy_sumFin3_orth_t2 shell3Modes _ _ 16 s3_t2e3_gram,
        modeEnergy_sumFin3_orth_t2 shell3Modes _ _ 48 s3_t2o3_gram]
  have hD1 : modeDiss shell1Modes (projField ⟨4, by decide⟩ u) =
      1 * modeEnergy shell1Modes (projField ⟨4, by decide⟩ u) := by
    change modeDissInner shell1Modes _ _ = 1 * modeInner shell1Modes _ _
    exact modeDissInner_const_kNormSq_t2 shell1Modes 1 shell1_kNormSq_t2 _ _
  have hD2 : modeDiss shell2Modes (projField ⟨4, by decide⟩ u) =
      2 * modeEnergy shell2Modes (projField ⟨4, by decide⟩ u) := by
    change modeDissInner shell2Modes _ _ = 2 * modeInner shell2Modes _ _
    exact modeDissInner_const_kNormSq_t2 shell2Modes 2 shell2_kNormSq_t2 _ _
  have hD3 : modeDiss shell3Modes (projField ⟨4, by decide⟩ u) =
      3 * modeEnergy shell3Modes (projField ⟨4, by decide⟩ u) := by
    change modeDissInner shell3Modes _ _ = 3 * modeInner shell3Modes _ _
    exact modeDissInner_const_kNormSq_t2 shell3Modes 3 shell3_kNormSq_t2 _ _
  have hE123 : modeEnergy shell123Modes (projField ⟨4, by decide⟩ u) =
      modeEnergy shell1Modes (projField ⟨4, by decide⟩ u) +
      modeEnergy shell2Modes (projField ⟨4, by decide⟩ u) +
      modeEnergy shell3Modes (projField ⟨4, by decide⟩ u) := by
    change modeInner (shell1Modes ++ shell2Modes ++ shell3Modes) _ _ = _
    simp only [modeInner_append_t2]; rfl
  have hD123 : modeDiss shell123Modes (projField ⟨4, by decide⟩ u) =
      modeDiss shell1Modes (projField ⟨4, by decide⟩ u) +
      modeDiss shell2Modes (projField ⟨4, by decide⟩ u) +
      modeDiss shell3Modes (projField ⟨4, by decide⟩ u) := by
    change modeDissInner (shell1Modes ++ shell2Modes ++ shell3Modes) _ _ = _
    simp only [modeDissInner_append_t2]; rfl
  have he1_nn : (0 : Rat) ≤ modeEnergy shell1Modes (projField ⟨4, by decide⟩ u) := by
    rw [hE1]
    have a := sumFin3Rat_sq_nonneg_t2 (fun j => t2CoordE1 j u)
    have b := sumFin3Rat_sq_nonneg_t2 (fun j => t2CoordO1 j u)
    grind
  have he2_nn : (0 : Rat) ≤ modeEnergy shell2Modes (projField ⟨4, by decide⟩ u) := by
    rw [hE2]
    have a := sumFin3Rat_sq_nonneg_t2 (fun j => t2CoordE2 j u)
    have b := sumFin3Rat_sq_nonneg_t2 (fun j => t2CoordO2 j u)
    grind
  have he3_nn : (0 : Rat) ≤ modeEnergy shell3Modes (projField ⟨4, by decide⟩ u) := by
    rw [hE3]
    have a := sumFin3Rat_sq_nonneg_t2 (fun j => t2CoordE3 j u)
    have b := sumFin3Rat_sq_nonneg_t2 (fun j => t2CoordO3 j u)
    grind
  refine ⟨hE1, hE2, hE3, ?_, ?_, ?_, ?_⟩
  · rw [hE123, hE1, hE2, hE3]
  · rw [hD123, hD1, hD2, hD3, hE1, hE2, hE3]; grind
  · rw [hE123, hD123, hD1, hD2, hD3]; grind
  · rw [hE123, hD123, hD1, hD2, hD3]; grind

/-- (4) **52D/52D MILESTONE**: Complete real solenoidal irrep decomposition
    `A1(0D) ⊕ A2(2D) ⊕ E(8D) ⊕ T1(24D) ⊕ T2(18D) = 52D` on `shell123Modes`
    (`1 ≤ |k|² ≤ 3`), combining Part XXVII's pointwise partition of unity,
    Part XXIX's Parseval energy/dissipation decomposition, Part XXXI–XXXIV's
    complete `A1/A2/E/T1` bases, and Part XXXV's complete `T2` basis, bridged
    end-to-end to `ν > mu22` (`Re < 1.616185`) uniqueness and discrete Gronwall
    decay. -/
theorem abc_o24_shell123_full_52d_irrep_completeness_and_parseval_Re_lt_1616185
    (g : Fin 24) (k : KVec) (w : C3)
    (ρ σ : Fin 5)
    (v : KVec → C3) (nu : Rat)
    (c : O24ProjectedCert shell123Modes v)
    (hnu : mu22 < nu)
    (hRealV : ∀ q, v (kNeg q) = (v q).conj)
    (hDivAll : ∀ q, kDotC3 q (v q) = CRat.zero)
    (hSteady : nu * fourierDiss shell123Modes v +
      (trilinearAdvection shell123Modes v v v).re -
      c.B_S.eval v v ≤ 0)
    (vseq : Nat → KVec → C3) (dt : Rat)
    (cseq : ∀ n, O24ProjectedCert shell123Modes (vseq n))
    (hdt : (0 : Rat) < dt)
    (hRealSeq : ∀ n q, vseq n (kNeg q) = (vseq n q).conj)
    (hDivSeq : ∀ n, ∀ q ∈ shell123Modes, kDotC3 q (vseq n q) = CRat.zero)
    (hbal : ∀ n : Nat,
      fourierEnergy shell123Modes (vseq (n + 1)) - fourierEnergy shell123Modes (vseq n) ≤
        -2 * dt * (nu * fourierDiss shell123Modes (vseq (n + 1)) +
          (trilinearAdvection shell123Modes (vseq (n + 1)) (vseq (n + 1)) (vseq (n + 1))).re -
          (cseq (n + 1)).B_S.eval (vseq (n + 1)) (vseq (n + 1)))) :
    let rate : Rat := 2 * (nu - mu22)
    let eA2 : Rat := 12 * a2Coord1 v * a2Coord1 v + 24 * a2Coord2 v * a2Coord2 v
    let dA2 : Rat := 24 * a2Coord1 v * a2Coord1 v + 48 * a2Coord2 v * a2Coord2 v
    let eE : Rat :=
      24 * eCoordE2a v * eCoordE2a v + 8 * eCoordE2b v * eCoordE2b v +
      48 * eCoordO2a v * eCoordO2a v + 16 * eCoordO2b v * eCoordO2b v +
      48 * eCoordE3a v * eCoordE3a v + 16 * eCoordE3b v * eCoordE3b v +
      48 * eCoordO3a v * eCoordO3a v + 16 * eCoordO3b v * eCoordO3b v
    let dE : Rat :=
      48 * eCoordE2a v * eCoordE2a v + 16 * eCoordE2b v * eCoordE2b v +
      96 * eCoordO2a v * eCoordO2a v + 32 * eCoordO2b v * eCoordO2b v +
      144 * eCoordE3a v * eCoordE3a v + 48 * eCoordE3b v * eCoordE3b v +
      144 * eCoordO3a v * eCoordO3a v + 48 * eCoordO3b v * eCoordO3b v
    let eT1_1 : Rat := 4 * sumFin3Rat (fun j => t1CoordE1 j v * t1CoordE1 j v) +
                       4 * sumFin3Rat (fun j => t1CoordO1 j v * t1CoordO1 j v)
    let eT1_2 : Rat := 4 * sumFin3Rat (fun j => t1CoordE2a j v * t1CoordE2a j v) +
                       16 * sumFin3Rat (fun j => t1CoordE2b j v * t1CoordE2b j v) +
                       8 * sumFin3Rat (fun j => t1CoordO2a j v * t1CoordO2a j v) +
                       8 * sumFin3Rat (fun j => t1CoordO2b j v * t1CoordO2b j v)
    let eT1_3 : Rat := 48 * sumFin3Rat (fun j => t1CoordE3 j v * t1CoordE3 j v) +
                       16 * sumFin3Rat (fun j => t1CoordO3 j v * t1CoordO3 j v)
    let eT2_1 : Rat := 4 * sumFin3Rat (fun j => t2CoordE1 j v * t2CoordE1 j v) +
                       4 * sumFin3Rat (fun j => t2CoordO1 j v * t2CoordO1 j v)
    let eT2_2 : Rat := 16 * sumFin3Rat (fun j => t2CoordE2 j v * t2CoordE2 j v) +
                       8 * sumFin3Rat (fun j => t2CoordO2 j v * t2CoordO2 j v)
    let eT2_3 : Rat := 16 * sumFin3Rat (fun j => t2CoordE3 j v * t2CoordE3 j v) +
                       48 * sumFin3Rat (fun j => t2CoordO3 j v * t2CoordO3 j v)
    -- 1. Complete 52-coordinate pointwise reconstruction of v on shell123Modes
    (∀ q ∈ shell123Modes,
      v q =
        c3Add
          (c3Add
            (c3Add
              (c3Add (c3Scale (a2Coord1 v) (a2Basis q))
                     (c3Scale (a2Coord2 v) (a2BasisOdd q)))
              (eLinComb v q))
            (t1LinComb v q))
          (t2LinComb v q)) ∧
    -- 2. Complete 52-coordinate exact Parseval energy & dissipation identities
    (modeEnergy shell123Modes v =
       0 + eA2 + eE + (eT1_1 + eT1_2 + eT1_3) + (eT2_1 + eT2_2 + eT2_3) ∧
     modeDiss shell123Modes v =
       0 + dA2 + dE + (eT1_1 + 2 * eT1_2 + 3 * eT1_3) + (eT2_1 + 2 * eT2_2 + 3 * eT2_3)) ∧
    -- 3. End-to-end Re < 1.616185 uniqueness
    ((nu - mu22) * fourierEnergy shell123Modes v ≤
       nu * fourierDiss shell123Modes v - c.B_S.eval v v ∧
     trilinearAdvection shell123Modes v v v = CRat.zero ∧
     fourierDiss shell123Modes v = 0 ∧
     fourierEnergy shell123Modes v = 0) ∧
    -- 4. End-to-end discrete Gronwall decay
    ((0 : Rat) < rate ∧
     ∀ n : Nat, (1 + rate * dt) ^ n * fourierEnergy shell123Modes (vseq n) ≤
       fourierEnergy shell123Modes (vseq 0)) := by
  have h34 := abc_o24_shell123_a1_a2_e_t1_combined_end_to_end_Re_lt_1616185
    g k w ρ σ v nu c hnu hRealV hDivAll hSteady
    vseq dt cseq hdt hRealSeq hDivSeq hbal
  have ht2 := abc_o24_shell123_t2_real_solenoidal_completeness v hRealV hDivAll
  have hp_a1 := abc_o24_shell123_a1_exact_parseval v hRealV hDivAll
  have hp_a2 := abc_o24_shell123_a2_exact_2d_parseval v hRealV hDivAll
  have hp_e := abc_o24_shell123_e_exact_parseval v hRealV hDivAll
  have hp_t1 := abc_o24_shell123_t1_exact_parseval v hRealV hDivAll
  have hp_t2 := abc_o24_shell123_t2_exact_parseval v hRealV hDivAll
  have hpar := abc_o24_shell123_concrete_parseval_and_poincare v
  have hrecon : ∀ q ∈ shell123Modes,
      v q =
        c3Add
          (c3Add
            (c3Add
              (c3Add (c3Scale (a2Coord1 v) (a2Basis q))
                     (c3Scale (a2Coord2 v) (a2BasisOdd q)))
              (eLinComb v q))
            (t1LinComb v q))
          (t2LinComb v q) := by
    intro q hq
    have hpu := abc_o24_projField_partition_of_unity v q
    rw [← hpu, h34.1 q hq, ht2 q hq]
  have hE_all :
      modeEnergy shell123Modes v =
        0 +
        (12 * a2Coord1 v * a2Coord1 v + 24 * a2Coord2 v * a2Coord2 v) +
        (24 * eCoordE2a v * eCoordE2a v + 8 * eCoordE2b v * eCoordE2b v +
         48 * eCoordO2a v * eCoordO2a v + 16 * eCoordO2b v * eCoordO2b v +
         48 * eCoordE3a v * eCoordE3a v + 16 * eCoordE3b v * eCoordE3b v +
         48 * eCoordO3a v * eCoordO3a v + 16 * eCoordO3b v * eCoordO3b v) +
        ((4 * sumFin3Rat (fun j => t1CoordE1 j v * t1CoordE1 j v) +
          4 * sumFin3Rat (fun j => t1CoordO1 j v * t1CoordO1 j v)) +
         (4 * sumFin3Rat (fun j => t1CoordE2a j v * t1CoordE2a j v) +
          16 * sumFin3Rat (fun j => t1CoordE2b j v * t1CoordE2b j v) +
          8 * sumFin3Rat (fun j => t1CoordO2a j v * t1CoordO2a j v) +
          8 * sumFin3Rat (fun j => t1CoordO2b j v * t1CoordO2b j v)) +
         (48 * sumFin3Rat (fun j => t1CoordE3 j v * t1CoordE3 j v) +
          16 * sumFin3Rat (fun j => t1CoordO3 j v * t1CoordO3 j v))) +
        ((4 * sumFin3Rat (fun j => t2CoordE1 j v * t2CoordE1 j v) +
          4 * sumFin3Rat (fun j => t2CoordO1 j v * t2CoordO1 j v)) +
         (16 * sumFin3Rat (fun j => t2CoordE2 j v * t2CoordE2 j v) +
          8 * sumFin3Rat (fun j => t2CoordO2 j v * t2CoordO2 j v)) +
         (16 * sumFin3Rat (fun j => t2CoordE3 j v * t2CoordE3 j v) +
          48 * sumFin3Rat (fun j => t2CoordO3 j v * t2CoordO3 j v))) := by
    rw [hpar.1, hp_a1.1, hp_a2.1, hp_e.1, hp_t1.2.2.2.1, hp_t2.2.2.2.1]
  have hD_all :
      modeDiss shell123Modes v =
        0 +
        (24 * a2Coord1 v * a2Coord1 v + 48 * a2Coord2 v * a2Coord2 v) +
        (48 * eCoordE2a v * eCoordE2a v + 16 * eCoordE2b v * eCoordE2b v +
         96 * eCoordO2a v * eCoordO2a v + 32 * eCoordO2b v * eCoordO2b v +
         144 * eCoordE3a v * eCoordE3a v + 48 * eCoordE3b v * eCoordE3b v +
         144 * eCoordO3a v * eCoordO3a v + 48 * eCoordO3b v * eCoordO3b v) +
        ((4 * sumFin3Rat (fun j => t1CoordE1 j v * t1CoordE1 j v) +
          4 * sumFin3Rat (fun j => t1CoordO1 j v * t1CoordO1 j v)) +
         2 * (4 * sumFin3Rat (fun j => t1CoordE2a j v * t1CoordE2a j v) +
              16 * sumFin3Rat (fun j => t1CoordE2b j v * t1CoordE2b j v) +
              8 * sumFin3Rat (fun j => t1CoordO2a j v * t1CoordO2a j v) +
              8 * sumFin3Rat (fun j => t1CoordO2b j v * t1CoordO2b j v)) +
         3 * (48 * sumFin3Rat (fun j => t1CoordE3 j v * t1CoordE3 j v) +
              16 * sumFin3Rat (fun j => t1CoordO3 j v * t1CoordO3 j v))) +
        ((4 * sumFin3Rat (fun j => t2CoordE1 j v * t2CoordE1 j v) +
          4 * sumFin3Rat (fun j => t2CoordO1 j v * t2CoordO1 j v)) +
         2 * (16 * sumFin3Rat (fun j => t2CoordE2 j v * t2CoordE2 j v) +
              8 * sumFin3Rat (fun j => t2CoordO2 j v * t2CoordO2 j v)) +
         3 * (16 * sumFin3Rat (fun j => t2CoordE3 j v * t2CoordE3 j v) +
              48 * sumFin3Rat (fun j => t2CoordO3 j v * t2CoordO3 j v))) := by
    rw [hpar.2.1, hp_a1.2.1, hp_a2.2, hp_e.2.1, hp_t1.2.2.2.2.1, hp_t2.2.2.2.2.1]
  exact ⟨hrecon, ⟨hE_all, hD_all⟩, h34.2.2.1, h34.2.2.2⟩

end M6Part35O24ConcreteT2IrrepShell123

-- Axiom audits for all 4 public theorems in Part XXXV
#print axioms M6Part35O24ConcreteT2IrrepShell123.abc_o24_t2_shell123_exact_basis_and_orthogonality
#print axioms M6Part35O24ConcreteT2IrrepShell123.abc_o24_shell123_t2_real_solenoidal_completeness
#print axioms M6Part35O24ConcreteT2IrrepShell123.abc_o24_shell123_t2_exact_parseval
#print axioms M6Part35O24ConcreteT2IrrepShell123.abc_o24_shell123_full_52d_irrep_completeness_and_parseval_Re_lt_1616185
/-
  ==============================================================================
  PART XXXVI: Concrete ABC-Flow Symmetric Strain / Serrin Production Operator,
              Exact Affine O24 Invariance, 5-Irrep Block-Diagonality,
              A2(2D) & E(8D) Exact Zero Production, and 52D End-to-End Bridge
              (Re < 1.616185)
  ==============================================================================

  Constructs the exact Fourier symmetric strain tensor `strainABCHat p` and
  bilinear Serrin production form `abcStrainBilin modes u v` for the steady
  forced-T³ ABC flow `u_ABC(x) = (sin z + cos y, sin x + cos z, sin y + cos x)`:
    S_ABC(k) = (i/2) (u_ABC(k) kᵀ + k u_ABC(k)ᵀ),   k ∈ {±e₁, ±e₂, ±e₃}.

  Key mathematical finding proved formally:
  * `u_ABC` is NOT invariant under the pure linear `O24` action `actField` from
    Part XXVI (which drops phase shifts). It IS **exact** invariant under the
    **affine `O24` action** `affineActField g v k = i^{-(k · a_g)} R_g v(R_g⁻¹ k)`
    using the unique shifts `a_g ∈ (ℤ/4ℤ)³` from Part XVIII (`o24ShiftList`).
  * `affineActField` is an exact group homomorphism of `O24` preserving reality,
    solenoidality, energy, dissipation, AND `abcStrainBilin`.
  * The corresponding affine character projectors `affineProjField ρ` (`ρ : Fin 5`)
    satisfy exact partition of unity and **exact block-diagonality** of
    `abcStrainBilin shell123Modes` across all 5 irreps `A1 ⊕ A2 ⊕ E ⊕ T1 ⊕ T2`.
  * By the exact shell-parity selection rule (`k - p` shifts `|k|²` by `±1 (mod 2)`),
    `abcStrainBilin` ONLY couples `shell1 ↔ shell2` and `shell2 ↔ shell3` (zero
    intra-shell coupling), so Part XXXI's `A2(2D)` linear subspace (`projField 1 u`,
    supported solely on `shell2Modes`) has **identically zero** ABC production.
  * By exact evaluation of all `64 = 8×8` entries on Part XXXIII's explicit `E(8D)`
    basis (`e2a, e2b, o2a, o2b, e3a, e3b, o3a, o3b`), all 24 nonzero mode-pair
    contributions cancel identically, so `abcStrainQuad shell123Modes (eLinComb u) = 0`.
  * Bridges the concrete 52D block-diagonal Serrin functional with Part XXXV's
    `52D/52D` completeness & Parseval identities and `Re < 1.616185` uniqueness.
-/

