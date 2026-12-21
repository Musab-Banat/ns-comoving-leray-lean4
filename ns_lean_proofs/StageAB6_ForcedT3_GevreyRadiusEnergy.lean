/-!
# Stage AB-6: Absorbing Energy Ball Invariance, Unforced Energy Decay &
#             Tripled Foias-Temam Gevrey-1 Enstrophy Threshold on Forced T^3

honesty_note:
This file formalizes ONLY:
  (1) Global-in-time invariance of the discrete L^2 absorbing energy ball
      `d * E(n+1) ≤ q * E(n) + d * F` under `(d - q) * E_abs ≥ d * F` on Forced T^3,
  (2) Exponential discrete energy decay `E(n) * d^n ≤ q^n * E(0)` in the unforced regime,
  (3) Tripling of the critical enstrophy threshold (`K_incomp * (3 * Y) ≤ nu^2`) for
      Foias-Temam Gevrey-1 radius preservation when `3 * K_incomp ≤ K_naive` (from AB-5 `1/sqrt(3)`), and
  (4) A concrete numerical absorbing-ball witness `(d = 10, q = 9, F = 10, E_abs = 100)`.
It does NOT prove global regularity for arbitrary large smooth data on T^3,
and it does NOT solve the Clay Millennium Problem on free R^3 (f ≡ 0).
-/

namespace NSForcedT3.StageAB6

def honesty_note : String :=
  "Stage AB-6 (Forced T^3): Formalizes discrete L^2 absorbing energy ball invariance, exponential unforced energy decay, and the 3x Gevrey-1 critical enstrophy threshold under AB-5's 1/sqrt(3) reduction on T^3. Does NOT solve the Clay Millennium Problem on free R^3 (f == 0)."

/-- Global-in-time invariance of the discrete L^2 absorbing energy ball on Forced T^3:
    If `0 < d`, `q ≤ d`, `d * F ≤ (d - q) * E_abs`, and `d * E(n+1) ≤ q * E(n) + d * F`,
    then `E(0) ≤ E_abs` implies `E(n) ≤ E_abs` for all `n ∈ Nat`. -/
theorem absorbing_energy_ball_invariance
    (E : Nat → Nat) (d q F E_abs : Nat)
    (hd    : 0 < d)
    (hq    : q ≤ d)
    (hball : d * F ≤ (d - q) * E_abs)
    (hstep : ∀ n, d * E (n + 1) ≤ q * E n + d * F)
    (h0    : E 0 ≤ E_abs) :
    ∀ n, E n ≤ E_abs := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih =>
    have h1 : d * E (k + 1) ≤ q * E k + d * F := hstep k
    have h2 : q * E k ≤ q * E_abs := Nat.mul_le_mul_left q ih
    have h3 : q * E k + d * F ≤ q * E_abs + (d - q) * E_abs :=
      Nat.add_le_add h2 hball
    have h4 : q * E_abs + (d - q) * E_abs = d * E_abs := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hq]
    rw [h4] at h3
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h3) hd

/-- Discrete exponential energy decay in the unforced dissipative regime:
    If `E(n+1) * d ≤ q * E(n)` for all `n`, then `E(n) * d^n ≤ q^n * E(0)`. -/
theorem discrete_energy_dissipation_decay
    (E : Nat → Nat) (d q : Nat)
    (hstep : ∀ n, E (n + 1) * d ≤ q * E n) :
    ∀ n, E n * d ^ n ≤ q ^ n * E 0 := by
  intro n
  induction n with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    exact Nat.le_refl (E 0)
  | succ k ih =>
    have h1 : E (k + 1) * d * d ^ k ≤ (q * E k) * d ^ k :=
      Nat.mul_le_mul_right (d ^ k) (hstep k)
    have hL : E (k + 1) * d * d ^ k = E (k + 1) * d ^ (k + 1) := by
      rw [Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (d ^ k) d]
    have hR : (q * E k) * d ^ k = q * (E k * d ^ k) := by
      rw [Nat.mul_assoc]
    rw [hL, hR] at h1
    have h2 : q * (E k * d ^ k) ≤ q * (q ^ k * E 0) :=
      Nat.mul_le_mul_left q ih
    have hR2 : q * (q ^ k * E 0) = q ^ (k + 1) * E 0 := by
      rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (q ^ k) q]
    rw [hR2] at h2
    exact Nat.le_trans h1 h2

/-- Tripled Critical Enstrophy Threshold for Foias-Temam Gevrey-1 Radius Preservation:
    From AB-5 (`C_incomp = C_naive / sqrt(3)`), squaring gives `3 * K_gev_incomp ≤ K_gev_naive`,
    which triples the admissible enstrophy threshold `Y -> 3 * Y`. -/
theorem gevrey_radius_threshold_tripled
    (nu K_gev_incomp K_gev_naive Y : Nat)
    (h_third : 3 * K_gev_incomp ≤ K_gev_naive)
    (h_base  : K_gev_naive * Y ≤ nu * nu) :
    K_gev_incomp * (3 * Y) ≤ nu * nu := by
  have h1 : 3 * K_gev_incomp * Y ≤ K_gev_naive * Y :=
    Nat.mul_le_mul_right Y h_third
  have hrew : 3 * K_gev_incomp * Y = K_gev_incomp * (3 * Y) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [hrew] at h1
  exact Nat.le_trans h1 h_base

/-- Concrete Numerical Witness for the Discrete Absorbing Energy Ball:
    With `d = 10, q = 9, F = 10, E_abs = 100`, `10 * 10 = 100 ≤ (10 - 9) * 100 = 100`. -/
theorem absorbing_ball_concrete_witness :
    10 * 10 ≤ (10 - 9) * 100 := by
  omega

#print axioms absorbing_energy_ball_invariance
#print axioms discrete_energy_dissipation_decay
#print axioms gevrey_radius_threshold_tripled
#print axioms absorbing_ball_concrete_witness

end NSForcedT3.StageAB6
