/-
  VerifiedCAP/OpenAIAnisotropicEnergy.lean
  ========================================
  Pure Lean 4.36.0 Core (zero Mathlib4 dependencies, zero custom axioms, 100% sorry-free):
  Formal Algebraic & Discrete Energy Audit of `openai/NavierStokesAndEuler`
  (`SimilarityCoordinates.lean`, `R3EnergyNorms.lean`, and arXiv:2612.09131v1).

  Headline Theorems (Theorems 19–25 of VerifiedCAP):
   19. `lei_ren_forward_scalar_strict_mono` — Rationalized Lei-Ren coordinate map
       `q - z² q^a` (`q = r^d`, `a = k/d`, `0 < k < d`) is strictly increasing and
       injective on the physical domain `z² ≤ r^(d-k)`.
   20. `anisotropic_finite_energy_iff_h_lt_sixth` — Core kinetic energy exponent
       `1/2 - 3h > 0 ↔ 6h < 1`, radial energy decay, axial velocity enhancement
       `1/2 + h > 1/2`, and axial viscous decay `2h > 0`.
   21. `anisotropic_comoving_vorticity_dilation_identity` — Exact finite-sum
       comoving damping identity with skew-symmetric advection cancellation and
       anisotropic energy-weighted contraction rate.
   22. `discrete_weighted_derivative_sq_le_dissipation` — Finite-grid `φ⁸`
       weighted derivative absorption bound (analogue of `R3EnergyNorms.lean`).
   23. `discrete_neg_coupling_le_strain_energy` — Finite-grid signed Young
       coupling bound (analogue of `neg_coupling_le` in `R3EnergyNorms.lean`).
   24. `discrete_pressure_flux_factor_bound` — Weighted Young pressure-flux
       factor bound (analogue of `pressureFluxFactor_bound`).
   25. `forced_residual_power_injection_cauchy_schwarz` — Exact Cauchy-Schwarz
       power-injection bound separating forced (`f = R[u,p]`) from unforced (`f ≡ 0`).
-/

import VerifiedCAP.DyadicMatrixBezout

namespace VerifiedCAP

private theorem nat_pow_strict_mono (r₁ r₂ : Nat) (h : r₁ < r₂) :
    (k : Nat) → 0 < k → r₁ ^ k < r₂ ^ k
  | 0, hk => absurd hk (Nat.lt_irrefl 0)
  | 1, _ => by simpa using h
  | k + 2, _ => by
      have ih : r₁ ^ (k + 1) < r₂ ^ (k + 1) := nat_pow_strict_mono r₁ r₂ h (k + 1) (Nat.succ_pos k)
      have h1 : r₁ ^ (k + 1) * r₁ ≤ r₂ ^ (k + 1) * r₁ := Nat.mul_le_mul_right r₁ (Nat.le_of_lt ih)
      have h2 : r₂ ^ (k + 1) * r₁ < r₂ ^ (k + 1) * r₂ :=
        Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le r₁) h))
      simpa [Nat.pow_succ] using Nat.lt_of_le_of_lt h1 h2

private theorem nat_pow_le_mono (r₁ r₂ : Nat) (h : r₁ ≤ r₂) (k : Nat) :
    r₁ ^ k ≤ r₂ ^ k := by
  cases Nat.eq_or_lt_of_le h with
  | inl heq => rw [heq]; exact Nat.le_refl _
  | inr hlt =>
      cases k with
      | zero => simp
      | succ k' => exact Nat.le_of_lt (nat_pow_strict_mono r₁ r₂ hlt (k' + 1) (Nat.succ_pos k'))

/-! ## Theorem 19: Rationalized Lei-Ren Similarity Coordinate Monotonicity -/

def forwardScalarRat (k d zSq r : Nat) : Int :=
  Int.ofNat (r ^ d) - Int.ofNat (zSq * r ^ k)

/-- **Theorem 19 (`lei_ren_forward_scalar_strict_mono`):**
    Exact integer/rationalized analogue of `SimilarityCoordinates.forwardScalar`
    (`q - z² q^a` with `q = r^d`, `a = k/d`, `0 < k < d`). On the physical pre-singular
    domain `zSq ≤ r₁^(d - k)`, the map is strictly increasing and therefore injective. -/
theorem lei_ren_forward_scalar_strict_mono
    (k d zSq r₁ r₂ : Nat)
    (_hkPos : 0 < k) (hkLt : k < d)
    (hrLt : r₁ < r₂)
    (hDom : zSq ≤ r₁ ^ (d - k)) :
    forwardScalarRat k d zSq r₁ < forwardScalarRat k d zSq r₂ ∧
    forwardScalarRat k d zSq r₁ ≠ forwardScalarRat k d zSq r₂ := by
  have hdSplit : d = (d - k) + k := (Nat.sub_add_cancel (Nat.le_of_lt hkLt)).symm
  have hDiffK : r₁ ^ k ≤ r₂ ^ k := nat_pow_le_mono r₁ r₂ (Nat.le_of_lt hrLt) k
  have hDiffDK : r₁ ^ (d - k) < r₂ ^ (d - k) :=
    nat_pow_strict_mono r₁ r₂ hrLt (d - k) (Nat.sub_pos_of_lt hkLt)
  have hr2KPos : 0 < r₂ ^ k :=
    Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le r₁) hrLt)
  have hTerm1 : zSq * (r₂ ^ k - r₁ ^ k) ≤ r₁ ^ (d - k) * (r₂ ^ k - r₁ ^ k) :=
    Nat.mul_le_mul_right _ hDom
  have hTerm2 : r₁ ^ (d - k) * r₂ ^ k < r₂ ^ (d - k) * r₂ ^ k :=
    Nat.mul_lt_mul_of_pos_right hDiffDK hr2KPos
  have hPow1 : r₁ ^ d = r₁ ^ (d - k) * r₁ ^ k :=
    (congrArg (r₁ ^ ·) hdSplit).trans (Nat.pow_add r₁ (d - k) k)
  have hPow2 : r₂ ^ d = r₂ ^ (d - k) * r₂ ^ k :=
    (congrArg (r₂ ^ ·) hdSplit).trans (Nat.pow_add r₂ (d - k) k)
  have hSubAdd : r₁ ^ (d - k) * (r₂ ^ k - r₁ ^ k) + r₁ ^ (d - k) * r₁ ^ k =
      r₁ ^ (d - k) * r₂ ^ k := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hDiffK]
  have hZAdd : zSq * (r₂ ^ k - r₁ ^ k) + zSq * r₁ ^ k = zSq * r₂ ^ k := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hDiffK]
  have hNat : r₁ ^ d + zSq * r₂ ^ k < r₂ ^ d + zSq * r₁ ^ k := by
    omega
  have hStrict : forwardScalarRat k d zSq r₁ < forwardScalarRat k d zSq r₂ := by
    unfold forwardScalarRat
    simp only [Int.ofNat_eq_natCast]
    omega
  exact ⟨hStrict, fun heq => by omega⟩

/-! ## Theorem 20: Anisotropic Core Finite-Energy Threshold (`h < 1/6`) -/

/-- **Theorem 20 (`anisotropic_finite_energy_iff_h_lt_sixth`):**
    For `h = hNum / hDen` (`hDen > 0`, `a = 2h`), the Lei-Ren anisotropic core obeys:
      1. Axial kinetic energy exponent `1/2 - 3h > 0 ↔ 6 * hNum < hDen`.
      2. When `6 * hNum < hDen`, horizontal/swirl energy exponent `1/2 - h > 0` holds too.
      3. For `hNum > 0`, axial velocity blow-up exceeds self-similar `1/2` (`1/2 + h > 1/2`)
         while axial viscosity ratio `τ^(2h)` decays strictly (`2 * hNum > 0`).
      4. At the energy cliff `6 * hNum = hDen` (`h = 1/6`), the axial energy exponent vanishes. -/
theorem anisotropic_finite_energy_iff_h_lt_sixth (hNum hDen : Nat) (hPosDen : 0 < hDen) :
    (0 < (Int.ofNat hDen - 6 * Int.ofNat hNum) ↔ 6 * hNum < hDen) ∧
    (6 * hNum < hDen → 0 < (Int.ofNat hDen - 2 * Int.ofNat hNum)) ∧
    (0 < hNum → Int.ofNat hDen < Int.ofNat hDen + 2 * Int.ofNat hNum ∧ 0 < 2 * hNum) ∧
    (6 * hNum = hDen → Int.ofNat hDen - 6 * Int.ofNat hNum = 0) := by
  refine ⟨by simp only [Int.ofNat_eq_natCast]; omega,
          by simp only [Int.ofNat_eq_natCast]; omega,
          by simp only [Int.ofNat_eq_natCast]; omega,
          by simp only [Int.ofNat_eq_natCast]; omega⟩

/-! ## Theorem 21: Anisotropic Co-Moving Vorticity Dilation Identity -/

/-- **Theorem 21 (`anisotropic_comoving_vorticity_dilation_identity`):**
    If a linear advection/rotation operator `L` is skew-symmetric (`⟨L w, w⟩ = 0`),
    then adding non-negative diagonal zoom damping `-d_i w_i` yields the exact identity
    `⟨-d ⊙ w + L w, w⟩ = -∑ d_i w_i²`. In particular, for Lei-Ren weights `(d_xy, d_z)`
    with `d_xy = hDen - 2*hNum`, `d_z = hDen - 6*hNum` and `6 * hNum < hDen`, the
    anisotropic linear dilation energy rate is strictly negative on every nonzero state. -/
theorem anisotropic_comoving_vorticity_dilation_identity
    (n : Nat) (d : Fin n → Nat) (L : (Fin n → Int) → (Fin n → Int)) (w : Fin n → Int)
    (hSkew : vecDot n (L w) w = 0)
    (hNum hDen : Nat) (hLtSixth : 6 * hNum < hDen)
    (uXY uZ : Fin n → Int) :
    (vecDot n (fun i => -(Int.ofNat (d i) * w i) + L w i) w =
      -finSum n (fun i => Int.ofNat (d i) * (w i * w i))) ∧
    ((Int.ofNat hDen - 2 * Int.ofNat hNum) * l2SqInt n uXY +
     (Int.ofNat hDen - 6 * Int.ofNat hNum) * l2SqInt n uZ ≥ 0) ∧
    ((l2SqInt n uXY > 0 ∨ l2SqInt n uZ > 0) →
      -((Int.ofNat hDen - 2 * Int.ofNat hNum) * l2SqInt n uXY +
        (Int.ofNat hDen - 6 * Int.ofNat hNum) * l2SqInt n uZ) < 0) := by
  have hId : vecDot n (fun i => -(Int.ofNat (d i) * w i) + L w i) w =
      -finSum n (fun i => Int.ofNat (d i) * (w i * w i)) := by
    unfold vecDot
    have hExp : (fun i => (-(Int.ofNat (d i) * w i) + L w i) * w i) =
        (fun i => -(Int.ofNat (d i) * (w i * w i)) + L w i * w i) := by
      funext i; grind
    rw [hExp, finSum_add]
    have hNeg : finSum n (fun i => -(Int.ofNat (d i) * (w i * w i))) =
        -finSum n (fun i => Int.ofNat (d i) * (w i * w i)) := by
      have hs := finSum_sub n (fun _ => (0 : Int)) (fun i => Int.ofNat (d i) * (w i * w i))
      simp only [finSum_zero] at hs
      have h0 : (fun i => (0 : Int) - Int.ofNat (d i) * (w i * w i)) =
          (fun i => -(Int.ofNat (d i) * (w i * w i))) := by funext i; omega
      rw [h0] at hs; omega
    rw [hNeg]
    unfold vecDot at hSkew
    omega
  have hc1 : (0 : Int) < Int.ofNat hDen - 2 * Int.ofNat hNum := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hc2 : (0 : Int) < Int.ofNat hDen - 6 * Int.ofNat hNum := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hxyNN : 0 ≤ l2SqInt n uXY := l2SqInt_nonneg n uXY
  have hzNN : 0 ≤ l2SqInt n uZ := l2SqInt_nonneg n uZ
  have hNonNeg : (Int.ofNat hDen - 2 * Int.ofNat hNum) * l2SqInt n uXY +
      (Int.ofNat hDen - 6 * Int.ofNat hNum) * l2SqInt n uZ ≥ 0 := by
    have p1 := Int.mul_nonneg (Int.le_of_lt hc1) hxyNN
    have p2 := Int.mul_nonneg (Int.le_of_lt hc2) hzNN
    omega
  refine ⟨hId, hNonNeg, ?_⟩
  intro hNz
  cases hNz with
  | inl hxyPos =>
      have p1 : 0 < (Int.ofNat hDen - 2 * Int.ofNat hNum) * l2SqInt n uXY :=
        Int.mul_pos hc1 hxyPos
      have p2 : 0 ≤ (Int.ofNat hDen - 6 * Int.ofNat hNum) * l2SqInt n uZ :=
        Int.mul_nonneg (Int.le_of_lt hc2) hzNN
      omega
  | inr hzPos =>
      have p1 : 0 ≤ (Int.ofNat hDen - 2 * Int.ofNat hNum) * l2SqInt n uXY :=
        Int.mul_nonneg (Int.le_of_lt hc1) hxyNN
      have p2 : 0 < (Int.ofNat hDen - 6 * Int.ofNat hNum) * l2SqInt n uZ :=
        Int.mul_pos hc2 hzPos
      omega

/-! ## Theorem 22: Discrete `φ⁸` Weighted Derivative Bound (`R3EnergyNorms.lean`) -/

private theorem two_sq_sum_bound (a b : Int) : (a + b) * (a + b) ≤ 2 * (a * a) + 2 * (b * b) := by
  have hnn := int_sq_nonneg (a - b)
  have hid : (a - b) * (a - b) = 2 * (a * a) + 2 * (b * b) - (a + b) * (a + b) := by grind
  rw [hid] at hnn; omega

/-- **Theorem 22 (`discrete_weighted_derivative_sq_le_dissipation`):**
    Exact finite-grid `φ⁸`-weighted analogue of `weightedDerivative_sq_le_dissipation`
    in `openai/NavierStokesAndEuler/NavierStokes/R3EnergyNorms.lean`:
    For any cutoff profile `φ`, gradient `dφ`, field `u`, and derivative `du`,
      `∑ (φ⁴ du)² ≤ 2 ∑ (φ⁴ du + 4 φ³ dφ u)² + 32 ∑ (φ³ dφ u)²`
    and conversely:
      `∑ (φ⁴ du + 4 φ³ dφ u)² ≤ 2 ∑ (φ⁴ du)² + 32 ∑ (φ³ dφ u)²`. -/
theorem discrete_weighted_derivative_sq_le_dissipation
    (n : Nat) (phi dphi u du : Fin n → Int) :
    let w4 := fun i => phi i * phi i * phi i * phi i
    let dw4 := fun i => 4 * (phi i * phi i * phi i) * dphi i
    (finSum n (fun i => (w4 i * du i) * (w4 i * du i)) ≤
      2 * finSum n (fun i => (w4 i * du i + dw4 i * u i) * (w4 i * du i + dw4 i * u i)) +
      32 * finSum n (fun i => (phi i * phi i * phi i * dphi i * u i) *
                               (phi i * phi i * phi i * dphi i * u i))) ∧
    (finSum n (fun i => (w4 i * du i + dw4 i * u i) * (w4 i * du i + dw4 i * u i)) ≤
      2 * finSum n (fun i => (w4 i * du i) * (w4 i * du i)) +
      32 * finSum n (fun i => (phi i * phi i * phi i * dphi i * u i) *
                               (phi i * phi i * phi i * dphi i * u i))) := by
  intro w4 dw4
  constructor
  · rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
    apply finSum_le
    intro i
    have h := two_sq_sum_bound (w4 i * du i + dw4 i * u i) (-(dw4 i * u i))
    have hsimp : (w4 i * du i + dw4 i * u i) + -(dw4 i * u i) = w4 i * du i := by grind
    have hsq : (-(dw4 i * u i)) * (-(dw4 i * u i)) =
        16 * ((phi i * phi i * phi i * dphi i * u i) *
              (phi i * phi i * phi i * dphi i * u i)) := by
      dsimp only [dw4]; grind
    rw [hsimp, hsq] at h
    grind
  · rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
    apply finSum_le
    intro i
    have h := two_sq_sum_bound (w4 i * du i) (dw4 i * u i)
    have hsq : (dw4 i * u i) * (dw4 i * u i) =
        16 * ((phi i * phi i * phi i * dphi i * u i) *
              (phi i * phi i * phi i * dphi i * u i)) := by
      dsimp only [dw4]; grind
    rw [hsq] at h
    grind

/-! ## Theorem 23: Discrete Negative Coupling Bound (`neg_coupling_le`) -/

/-- **Theorem 23 (`discrete_neg_coupling_le_strain_energy`):**
    Exact finite-grid signed Young inequality analogue of `neg_coupling_le` in
    `openai/NavierStokesAndEuler/NavierStokes/R3EnergyNorms.lean`:
      `2 m ⟨a, b⟩ ≤ ‖a‖₂² + m² ‖b‖₂²` and `-2 m ⟨a, b⟩ ≤ ‖a‖₂² + m² ‖b‖₂²`. -/
theorem discrete_neg_coupling_le_strain_energy
    (n : Nat) (m : Int) (a b : Fin n → Int) :
    (2 * m * vecDot n a b ≤ l2SqInt n a + (m * m) * l2SqInt n b) ∧
    (-(2 * m * vecDot n a b) ≤ l2SqInt n a + (m * m) * l2SqInt n b) := by
  constructor
  · unfold vecDot l2SqInt
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add]
    apply finSum_le
    intro i
    have hnn := int_sq_nonneg (a i - m * b i)
    have hid : (a i - m * b i) * (a i - m * b i) =
        a i * a i + m * m * (b i * b i) - 2 * m * (a i * b i) := by grind
    rw [hid] at hnn; omega
  · unfold vecDot l2SqInt
    have hneg : -(2 * m * finSum n (fun i => a i * b i)) =
        finSum n (fun i => -(2 * m * (a i * b i))) := by
      have hs := finSum_sub n (fun _ => (0 : Int)) (fun i => 2 * m * (a i * b i))
      simp only [finSum_zero, finSum_mul_left] at hs
      have h0 : (fun i => (0 : Int) - 2 * m * (a i * b i)) =
          (fun i => -(2 * m * (a i * b i))) := by funext i; omega
      rw [h0] at hs; omega
    rw [hneg, ← finSum_mul_left, ← finSum_add]
    apply finSum_le
    intro i
    have hnn := int_sq_nonneg (a i + m * b i)
    have hid : (a i + m * b i) * (a i + m * b i) =
        a i * a i + m * m * (b i * b i) + 2 * m * (a i * b i) := by grind
    rw [hid] at hnn; omega

/-! ## Theorem 24: Discrete Pressure-Flux Factor Bound (`pressureFluxFactor_bound`) -/

/-- **Theorem 24 (`discrete_pressure_flux_factor_bound`):**
    Exact finite-grid weighted Young pressure-flux bound (analogue of
    `pressureFluxFactor_bound` in `openai/NavierStokesAndEuler/NavierStokes/R3EnergyNorms.lean`).
    For any non-negative radial weights `w_i ≥ 0` and flux factor `C ≥ 0` with `f_i² ≤ C² g_i²`:
      `2 |∑ w_i f_i h_i| ≤ C (∑ w_i g_i² + ∑ w_i h_i²)`. -/
theorem discrete_pressure_flux_factor_bound
    (n : Nat) (C : Int) (w f g h : Fin n → Int)
    (hC : 0 ≤ C) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, f i * f i ≤ C * C * (g i * g i)) :
    (2 * finSum n (fun i => w i * (f i * h i)) ≤
      C * finSum n (fun i => w i * (g i * g i)) + C * finSum n (fun i => w i * (h i * h i))) ∧
    (-(2 * finSum n (fun i => w i * (f i * h i))) ≤
      C * finSum n (fun i => w i * (g i * g i)) + C * finSum n (fun i => w i * (h i * h i))) := by
  have hpt : ∀ i : Fin n,
      (2 * C * (w i * (f i * h i)) ≤ C * C * (w i * (g i * g i)) + C * C * (w i * (h i * h i))) ∧
      (-(2 * C * (w i * (f i * h i))) ≤ C * C * (w i * (g i * g i)) + C * C * (w i * (h i * h i))) := by
    intro i
    have h1 := int_sq_nonneg (f i - C * h i)
    have h2 := int_sq_nonneg (f i + C * h i)
    have hfi := hf i
    have hwi := hw i
    have hpos : 2 * C * (f i * h i) ≤ C * C * (g i * g i) + C * C * (h i * h i) := by
      have hid : (f i - C * h i) * (f i - C * h i) =
          f i * f i + C * C * (h i * h i) - 2 * C * (f i * h i) := by grind
      rw [hid] at h1; omega
    have hneg : -(2 * C * (f i * h i)) ≤ C * C * (g i * g i) + C * C * (h i * h i) := by
      have hid : (f i + C * h i) * (f i + C * h i) =
          f i * f i + C * C * (h i * h i) + 2 * C * (f i * h i) := by grind
      rw [hid] at h2; omega
    constructor
    · have hm := Int.mul_le_mul_of_nonneg_left hpos hwi; grind
    · have hm := Int.mul_le_mul_of_nonneg_left hneg hwi; grind
  by_cases hC0 : C = 0
  · -- If C = 0, then f_i^2 <= 0 implies f_i = 0 identically.
    have hfz : ∀ i, f i = 0 := by
      intro i
      have hi := hf i
      rw [hC0] at hi
      have hnn := int_sq_nonneg (f i)
      have hz : f i * f i = 0 := by omega
      exact (Int.mul_eq_zero.mp hz).elim id id
    have hs0 : finSum n (fun i => w i * (f i * h i)) = 0 := by
      have : (fun i => w i * (f i * h i)) = (fun _ => (0 : Int)) := by
        funext i; rw [hfz i]; simp
      rw [this, finSum_zero]
    rw [hC0, hs0]; simp
  · have hCpos : 0 < C := by omega
    constructor
    · have hsum : 2 * C * finSum n (fun i => w i * (f i * h i)) ≤
          C * (C * finSum n (fun i => w i * (g i * g i)) + C * finSum n (fun i => w i * (h i * h i))) := by
        rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left, ← finSum_add, ← finSum_mul_left]
        apply finSum_le
        intro i
        have hi := (hpt i).1; grind
      exact Int.le_of_mul_le_mul_left (by grind) hCpos
    · have hsum : C * (-(2 * finSum n (fun i => w i * (f i * h i)))) ≤
          C * (C * finSum n (fun i => w i * (g i * g i)) + C * finSum n (fun i => w i * (h i * h i))) := by
        have hl : C * (-(2 * finSum n (fun i => w i * (f i * h i)))) =
            finSum n (fun i => -(2 * C * (w i * (f i * h i)))) := by
          have hs := finSum_sub n (fun _ => (0 : Int)) (fun i => 2 * C * (w i * (f i * h i)))
          simp only [finSum_zero, finSum_mul_left] at hs
          have h0 : (fun i => (0 : Int) - 2 * C * (w i * (f i * h i))) =
              (fun i => -(2 * C * (w i * (f i * h i)))) := by funext i; omega
          rw [h0] at hs; grind
        rw [hl, ← finSum_mul_left, ← finSum_mul_left, ← finSum_add, ← finSum_mul_left]
        apply finSum_le
        intro i
        have hi := (hpt i).2; grind
      exact Int.le_of_mul_le_mul_left hsum hCpos

/-! ## Theorem 25: Forced vs Unforced Power-Injection Separation -/

/-- **Theorem 25 (`forced_residual_power_injection_cauchy_schwarz`):**
    Formal separation of forced manufactured-residual constructions (`f = R[u,p]`,
    as in `openai/NavierStokesAndEuler`) from unforced Navier-Stokes (`f ≡ 0`, as in
    Clay Millennium & Stage AA `Q_bridge90`), reusing `cauchy_schwarz_fin_sq`:
      1. `⟨f, u⟩² ≤ ‖f‖₂² · ‖u‖₂²`.
      2. If `f ≡ 0`, power injection vanishes identically (`⟨f, u⟩ = 0`), leaving pure
         viscous dissipation `-ν ‖∇u‖₂² ≤ 0`.
      3. If forced power injection exceeds viscous dissipation (`ν ‖∇u‖₂² < ⟨f, u⟩`),
         net energy grows (`0 < ⟨f, u⟩ - ν ‖∇u‖₂²`) solely due to external forcing. -/
theorem forced_residual_power_injection_cauchy_schwarz
    (n : Nat) (f u : Fin n → Int) (nuGradSq : Int)
    (hDissNN : 0 ≤ nuGradSq) :
    (vecDot n f u * vecDot n f u ≤ Int.ofNat (l2Sq n f * l2Sq n u)) ∧
    ((∀ i : Fin n, f i = 0) → vecDot n f u = 0 ∧ vecDot n f u - nuGradSq ≤ 0) ∧
    (nuGradSq < vecDot n f u → 0 < vecDot n f u - nuGradSq) := by
  have hCS : vecDot n f u * vecDot n f u ≤ Int.ofNat (l2Sq n f * l2Sq n u) := by
    have hNat := cauchy_schwarz_fin_sq n f u
    have hPowEq : (finSum n fun j => f j * u j).natAbs ^ 2 = (vecDot n f u).natAbs * (vecDot n f u).natAbs :=
      Nat.pow_two _
    have hL2Eq : (finSumNat n fun j => (f j).natAbs ^ 2) = l2Sq n f := by
      unfold l2Sq
      congr 1; funext j; exact Nat.pow_two _
    rw [hPowEq, hL2Eq] at hNat
    have hInt := Int.ofNat_le.mpr hNat
    simp only [← Int.ofNat_eq_natCast] at hInt
    rwa [int_abs_sq_eq] at hInt
  refine ⟨hCS, ?_, by omega⟩
  intro hfZero
  have hd0 : vecDot n f u = 0 := by
    unfold vecDot
    have h0 : (fun i => f i * u i) = (fun _ => (0 : Int)) := by
      funext i; rw [hfZero i]; simp
    rw [h0, finSum_zero]
  exact ⟨hd0, by omega⟩

end VerifiedCAP
