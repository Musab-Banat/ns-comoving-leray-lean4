/-!
# Stage AB-2: Fourier Spectral Gap, Geometric Depletion Barrier & Discrete Trapping Induction on Forced T^3

honesty_note:
This file formalizes ONLY:
  (1) The discrete Fourier Poincaré spectral gap (|k|^2 ≥ 1 for k ∈ Z^3 \ {0}) on T^3 = [0, 2π)^3,
  (2) The depletion-expanded algebraic Riccati barrier inequality for small-data / depleted vortex stretching, and
  (3) Global-in-time discrete trapping induction for bounded-step enstrophy sequences.
It does NOT prove global regularity for arbitrary large smooth data on T^3,
and it does NOT solve the Clay Millennium Problem on free R^3 (f ≡ 0).
-/

namespace NSForcedT3.StageAB2

def honesty_note : String :=
  "Stage AB-2 (Forced T^3): Formalizes the Fourier spectral gap (lambda_1 = 1), depletion-expanded Riccati barrier, and discrete trapping induction on T^3. Does NOT solve the Clay Millennium Problem on free R^3 (f == 0)."

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

theorem int_sq_pos_of_ne_zero (x : Int) (hx : x ≠ 0) : 1 ≤ x * x := by
  rcases Int.lt_trichotomy x 0 with hlt | heq | hgt
  · have h1 : 1 ≤ -x := by omega
    have h2 : (-x) * 1 ≤ (-x) * (-x) := Int.mul_le_mul_of_nonneg_left h1 (by omega)
    rw [Int.mul_one, Int.neg_mul_neg] at h2
    omega
  · exact absurd heq hx
  · have h1 : 1 ≤ x := by omega
    have h2 : x * 1 ≤ x * x := Int.mul_le_mul_of_nonneg_left h1 (by omega)
    rw [Int.mul_one] at h2
    omega

/-- Discrete Fourier Poincaré Spectral Gap on T^3 = [0, 2π)^3:
    Every nonzero wavevector k = (kx, ky, kz) ∈ Z^3 \ {0} satisfies |k|^2 ≥ 1 (lambda_1 = 1). -/
theorem poincare_spectral_gap_t3
    (kx ky kz : Int)
    (hne : kx ≠ 0 ∨ ky ≠ 0 ∨ kz ≠ 0) :
    1 ≤ kx * kx + ky * ky + kz * kz := by
  have hx0 := int_sq_nonneg kx
  have hy0 := int_sq_nonneg ky
  have hz0 := int_sq_nonneg kz
  rcases hne with hx | hy | hz
  · have hx1 := int_sq_pos_of_ne_zero kx hx
    omega
  · have hy1 := int_sq_pos_of_ne_zero ky hy
    omega
  · have hz1 := int_sq_pos_of_ne_zero kz hz
    omega

/-- Depletion-Expanded Algebraic Riccati Barrier on Forced T^3:
    If geometric depletion reduces the effective nonlinear constant to K_eff with
    `2 * (K_eff * d^2) * Y^2 ≤ nu^4` and forcing satisfies `4 * F ≤ nu^2 * (d * Y)`,
    then the Riccati barrier holds at the expanded enstrophy level `d * Y`. -/
theorem depletion_expanded_riccati_barrier
    (nu K_eff Y F d : Nat)
    (h_depleted : 2 * (K_eff * (d * d)) * (Y * Y) ≤ nu * nu * nu * nu)
    (h_forcing  : 4 * F ≤ nu * nu * (d * Y)) :
    2 * K_eff * ((d * Y) * (d * Y) * (d * Y)) + 4 * (nu * nu) * F ≤
      2 * (nu * nu * nu * nu) * (d * Y) := by
  have hrew : 2 * (K_eff * (d * d)) * (Y * Y) = 2 * K_eff * ((d * Y) * (d * Y)) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [hrew] at h_depleted
  have h1 : 2 * K_eff * ((d * Y) * (d * Y)) * (d * Y) ≤ (nu * nu * nu * nu) * (d * Y) :=
    Nat.mul_le_mul_right (d * Y) h_depleted
  have h1' : 2 * K_eff * ((d * Y) * (d * Y) * (d * Y)) ≤ (nu * nu * nu * nu) * (d * Y) := by
    rw [Nat.mul_assoc] at h1
    exact h1
  have h2 : (nu * nu) * (4 * F) ≤ (nu * nu) * (nu * nu * (d * Y)) :=
    Nat.mul_le_mul_left (nu * nu) h_forcing
  have h2' : 4 * (nu * nu) * F ≤ (nu * nu * nu * nu) * (d * Y) := by
    have hL : (nu * nu) * (4 * F) = 4 * (nu * nu) * F := by
      rw [← Nat.mul_assoc, Nat.mul_comm (nu * nu) 4]
    have hR : (nu * nu) * (nu * nu * (d * Y)) = (nu * nu * nu * nu) * (d * Y) := by
      simp only [Nat.mul_assoc]
    rw [hL, hR] at h2
    exact h2
  have hsum : 2 * K_eff * ((d * Y) * (d * Y) * (d * Y)) + 4 * (nu * nu) * F ≤
      (nu * nu * nu * nu) * (d * Y) + (nu * nu * nu * nu) * (d * Y) :=
    Nat.add_le_add h1' h2'
  have hRHS : (nu * nu * nu * nu) * (d * Y) + (nu * nu * nu * nu) * (d * Y) =
      2 * (nu * nu * nu * nu) * (d * Y) := by
    rw [← Nat.two_mul, ← Nat.mul_assoc]
  rw [hRHS] at hsum
  exact hsum

/-- Global-in-time Discrete Trapping Induction:
    Any discrete enstrophy sequence starting inside [0, Ymax] whose step preserves
    the barrier bound remains trapped in [0, Ymax] for all n ∈ Nat. -/
theorem discrete_riccati_trapping_induction
    (Y : Nat → Nat) (Ymax : Nat)
    (h0 : Y 0 ≤ Ymax)
    (hstep : ∀ n, Y n ≤ Ymax → Y (n + 1) ≤ Ymax) :
    ∀ n, Y n ≤ Ymax := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih => exact hstep k ih

#print axioms int_sq_nonneg
#print axioms int_sq_pos_of_ne_zero
#print axioms poincare_spectral_gap_t3
#print axioms depletion_expanded_riccati_barrier
#print axioms discrete_riccati_trapping_induction

end NSForcedT3.StageAB2
