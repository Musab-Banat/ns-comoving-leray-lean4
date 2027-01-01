/-
  NS_FreeR3_GronwallLadyzBridgeQ.lean
  Genuine Structural-Induction Bridge Coupling Ladyzhenskaya Strict-Margin Contraction
  with Geometric Discrete Gronwall Power Decay, Uniform-in-Time L1 Enstrophy Integral
  Bound, and Bernoulli Rational Rate over Q (Rat) for free R^3 (f == 0).
  Pure Lean 4.36.0 Core, Zero Mathlib, Zero Boolean/Flag Scaffolds.

  Honesty Note:
    لم أثبت المسألة.
    This file proves exact rational geometric-series identities, uniform-in-time
    discrete L1 enstrophy integral bounds, and Bernoulli decay inequalities over Q (Rat)
    in the subcritical contraction regime. It does NOT solve the Clay Millennium
    large-data regularity problem on free R^3 (f == 0).
-/

namespace NS.GLBridgeQ

/-- Exact rational power d^n by structural recursion on n : Nat. -/
def powQ (d : Rat) : Nat → Rat
  | 0     => 1
  | n + 1 => d * powQ d n

/-- Exact finite geometric sum sum_{k=0}^{n-1} d^k over Q. -/
def sumPowQ (d : Rat) : Nat → Rat
  | 0     => 0
  | n + 1 => sumPowQ d n + powQ d n

/-- Cumulative sum sum_{k=0}^{n-1} f k over Q. -/
def cumSumQ (f : Nat → Rat) : Nat → Rat
  | 0     => 0
  | n + 1 => cumSumQ f n + f n

/-- Theorem #486: Non-negativity of contraction powers d^n for d >= 0. -/
theorem contraction_pow_nonneg (d : Rat) (hd : 0 ≤ d) : ∀ n : Nat, 0 ≤ powQ d n
  | 0 => by dsimp only [powQ]; grind
  | k + 1 => by
      dsimp only [powQ]
      exact Rat.mul_nonneg hd (contraction_pow_nonneg d hd k)

/-- Theorem #487: Upper bound d^n <= 1 for 0 <= d <= 1. -/
theorem contraction_pow_le_one (d : Rat) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    ∀ n : Nat, powQ d n ≤ 1
  | 0 => by dsimp only [powQ]; exact Rat.le_refl
  | k + 1 => by
      dsimp only [powQ]
      have ih : powQ d k ≤ 1 := contraction_pow_le_one d hd0 hd1 k
      have h1 : d * powQ d k ≤ d * 1 := Rat.mul_le_mul_of_nonneg_left ih hd0
      grind

/-- Theorem #488: One-step monotonicity d^(n+1) <= d^n for 0 <= d <= 1. -/
theorem contraction_pow_antitone_step (d : Rat) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (n : Nat) :
    powQ d (n + 1) ≤ powQ d n := by
  dsimp only [powQ]
  have hnn : 0 ≤ powQ d n := contraction_pow_nonneg d hd0 n
  have h1 : d * powQ d n ≤ 1 * powQ d n := Rat.mul_le_mul_of_nonneg_right hd1 hnn
  grind

/-- Theorem #489: Exact finite geometric series identity (1 - d) * sum_{k=0}^{n-1} d^k = 1 - d^n. -/
theorem geom_series_closed_identity (d : Rat) :
    ∀ n : Nat, (1 - d) * sumPowQ d n = 1 - powQ d n
  | 0 => by dsimp only [sumPowQ, powQ]; grind
  | k + 1 => by
      dsimp only [sumPowQ, powQ]
      have ih := geom_series_closed_identity d k
      grind

/-- Theorem #490: Uniform-in-time geometric series upper bound sum_{k=0}^{n-1} d^k <= 1/(1 - d). -/
theorem geom_series_uniform_bound (d : Rat) (hd0 : 0 ≤ d) (hd1 : d < 1) (n : Nat) :
    sumPowQ d n ≤ 1 / (1 - d) := by
  have hpos : 0 < 1 - d := by grind
  have hne : 1 - d ≠ 0 := by grind
  have hid := geom_series_closed_identity d n
  have hpnn : 0 ≤ powQ d n := contraction_pow_nonneg d hd0 n
  have hle1 : (1 - d) * sumPowQ d n ≤ 1 := by grind
  have hinv_nn : 0 ≤ (1 - d)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hpos)
  have hmul : ((1 - d) * sumPowQ d n) * (1 - d)⁻¹ ≤ 1 * (1 - d)⁻¹ :=
    Rat.mul_le_mul_of_nonneg_right hle1 hinv_nn
  have hlhs : ((1 - d) * sumPowQ d n) * (1 - d)⁻¹ = sumPowQ d n := by
    have hcan : (1 - d) * (1 - d)⁻¹ = 1 := Rat.mul_inv_cancel _ hne
    have hre : ((1 - d) * sumPowQ d n) * (1 - d)⁻¹ = ((1 - d) * (1 - d)⁻¹) * sumPowQ d n := by
      grind
    rw [hre, hcan, Rat.one_mul]
  rw [hlhs] at hmul
  rw [Rat.div_def]
  exact hmul

/-- Theorem #491: Coupled Ladyzhenskaya-Gronwall geometric enstrophy decay Omega n <= d^n * Omega 0. -/
theorem ladyz_gronwall_exp_decay_ind (Omega : Nat → Rat) (d : Rat)
    (hd0 : 0 ≤ d)
    (hstep : ∀ k : Nat, Omega (k + 1) ≤ d * Omega k) :
    ∀ n : Nat, Omega n ≤ powQ d n * Omega 0
  | 0 => by dsimp only [powQ]; grind
  | k + 1 => by
      dsimp only [powQ]
      have ih := ladyz_gronwall_exp_decay_ind Omega d hd0 hstep k
      have h1 : Omega (k + 1) ≤ d * Omega k := hstep k
      have h2 : d * Omega k ≤ d * (powQ d k * Omega 0) :=
        Rat.mul_le_mul_of_nonneg_left ih hd0
      have h3 : d * (powQ d k * Omega 0) = (d * powQ d k) * Omega 0 := by grind
      rw [← h3]
      exact Rat.le_trans h1 h2

/-- Theorem #492: Cumulative enstrophy bounded by geometric partial sum sumPowQ d n * Omega 0. -/
theorem coupled_cum_enstrophy_bound (Omega : Nat → Rat) (d : Rat)
    (hdec : ∀ k : Nat, Omega k ≤ powQ d k * Omega 0) :
    ∀ n : Nat, cumSumQ Omega n ≤ sumPowQ d n * Omega 0
  | 0 => by dsimp only [cumSumQ, sumPowQ]; grind
  | k + 1 => by
      dsimp only [cumSumQ, sumPowQ]
      have ih := coupled_cum_enstrophy_bound Omega d hdec k
      have hk := hdec k
      grind

/-- Theorem #493: Uniform-in-time discrete L1 enstrophy integral bound over Q:
    sum_{k=0}^{n-1} Omega k <= Omega 0 / (1 - d) for any contraction 0 <= d < 1. -/
theorem uniform_l1_enstrophy_integral_q (Omega : Nat → Rat) (d : Rat)
    (hd0 : 0 ≤ d) (hd1 : d < 1) (hO0 : 0 ≤ Omega 0)
    (hstep : ∀ k : Nat, Omega (k + 1) ≤ d * Omega k) (n : Nat) :
    cumSumQ Omega n ≤ Omega 0 / (1 - d) := by
  have hdec := ladyz_gronwall_exp_decay_ind Omega d hd0 hstep
  have hcum := coupled_cum_enstrophy_bound Omega d hdec n
  have hser := geom_series_uniform_bound d hd0 hd1 n
  have hmul : sumPowQ d n * Omega 0 ≤ (1 / (1 - d)) * Omega 0 :=
    Rat.mul_le_mul_of_nonneg_right hser hO0
  have heq : (1 / (1 - d)) * Omega 0 = Omega 0 / (1 - d) := by
    rw [Rat.div_def, Rat.div_def]
    grind
  rw [heq] at hmul
  exact Rat.le_trans hcum hmul

/-- Theorem #494: Exact Bernoulli inequality 1 + n * r <= (1 + r)^n over Q for r >= 0. -/
theorem bernoulli_lower_bound_q (r : Rat) (hr : 0 ≤ r) :
    ∀ n : Nat, 1 + (n : Rat) * r ≤ powQ (1 + r) n
  | 0 => by dsimp only [powQ]; grind
  | k + 1 => by
      dsimp only [powQ]
      have ih := bernoulli_lower_bound_q r hr k
      have h1r : 0 ≤ 1 + r := by grind
      have hmul : (1 + r) * (1 + (k : Rat) * r) ≤ (1 + r) * powQ (1 + r) k :=
        Rat.mul_le_mul_of_nonneg_left ih h1r
      have hkr2 : 0 ≤ (k : Rat) * (r * r) := by
        have hk0 : (0 : Rat) ≤ (k : Rat) := by grind
        exact Rat.mul_nonneg hk0 (Rat.mul_nonneg hr hr)
      have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by
        simp [Rat.natCast_add]
      have hstep_le : 1 + ((k + 1 : Nat) : Rat) * r ≤ (1 + r) * (1 + (k : Rat) * r) := by
        rw [hcast]
        grind
      exact Rat.le_trans hstep_le hmul

/-- Theorem #495: Non-vacuous Q witness certifying geometric sum and uniform L1 bound. -/
theorem gl_bridge_witness_certified :
    powQ (3 / 4 : Rat) 2 = (9 / 16 : Rat) ∧
    sumPowQ (3 / 4 : Rat) 2 = (7 / 4 : Rat) ∧
    sumPowQ (3 / 4 : Rat) 2 ≤ 1 / (1 - (3 / 4 : Rat)) := by
  dsimp only [powQ, sumPowQ]
  grind

#print axioms contraction_pow_nonneg
#print axioms contraction_pow_le_one
#print axioms contraction_pow_antitone_step
#print axioms geom_series_closed_identity
#print axioms geom_series_uniform_bound
#print axioms ladyz_gronwall_exp_decay_ind
#print axioms coupled_cum_enstrophy_bound
#print axioms uniform_l1_enstrophy_integral_q
#print axioms bernoulli_lower_bound_q
#print axioms gl_bridge_witness_certified

end NS.GLBridgeQ
