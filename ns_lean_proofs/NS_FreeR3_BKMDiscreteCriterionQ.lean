/-
  NS_FreeR3_BKMDiscreteCriterionQ.lean
  Genuine Structural-Induction Discrete Beale-Kato-Majda (BKM) Enstrophy Growth Bound,
  Generalized Bernoulli Product-Sum Inequality, and Contrapositive Blow-Up Criterion
  over Q (Rat) for 3D Navier-Stokes on free R^3 (f == 0).
  Pure Lean 4.36.0 Core, Zero Mathlib, Zero Boolean/Flag Scaffolds.

  Honesty Note:
    لم أثبت المسألة.
    This file proves exact discrete-time rational BKM multiplicative enstrophy bounds,
    product-sum inequalities, and the contrapositive vorticity-breach criterion over Q (Rat).
    It does NOT solve the Clay Millennium large-data regularity problem on free R^3 (f == 0).
-/

namespace NS.BKMDisQ

/-- Exact rational power r^n by structural recursion on n : Nat. -/
def powQ (r : Rat) : Nat → Rat
  | 0     => 1
  | n + 1 => r * powQ r n

/-- Cumulative sum sum_{k=0}^{n-1} f k over Q. -/
def sumQ (f : Nat → Rat) : Nat → Rat
  | 0     => 0
  | n + 1 => sumQ f n + f n

/-- Discrete BKM multiplicative growth factor prod_{k=0}^{n-1} (1 + f k) over Q. -/
def prodOnePlus (f : Nat → Rat) : Nat → Rat
  | 0     => 1
  | n + 1 => (1 + f n) * prodOnePlus f n

/-- Theorem #496: Lower bound 1 <= prod_{k=0}^{n-1} (1 + f k) for f k >= 0. -/
theorem bkm_prod_ge_one (f : Nat → Rat) (hf : ∀ k, 0 ≤ f k) :
    ∀ n : Nat, 1 ≤ prodOnePlus f n
  | 0 => by dsimp only [prodOnePlus]; exact Rat.le_refl
  | k + 1 => by
      dsimp only [prodOnePlus]
      have ih : 1 ≤ prodOnePlus f k := bkm_prod_ge_one f hf k
      have hk : 0 ≤ f k := hf k
      have h1 : 1 * 1 ≤ (1 + f k) * 1 := Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
      have h2 : (1 + f k) * 1 ≤ (1 + f k) * prodOnePlus f k :=
        Rat.mul_le_mul_of_nonneg_left ih (by grind)
      grind

/-- Theorem #497: Monotonicity of prod_{k=0}^{n-1} (1 + f k) under 0 <= f k <= g k. -/
theorem bkm_prod_mono (f g : Nat → Rat)
    (hf : ∀ k, 0 ≤ f k) (hfg : ∀ k, f k ≤ g k) :
    ∀ n : Nat, prodOnePlus f n ≤ prodOnePlus g n
  | 0 => by dsimp only [prodOnePlus]; exact Rat.le_refl
  | k + 1 => by
      dsimp only [prodOnePlus]
      have ih := bkm_prod_mono f g hf hfg k
      have hfk : 0 ≤ f k := hf k
      have hgk : 0 ≤ g k := Rat.le_trans hfk (hfg k)
      have hpf : 0 ≤ prodOnePlus f k :=
        Rat.le_trans (by grind : (0 : Rat) ≤ 1) (bkm_prod_ge_one f hf k)
      have h1 : (1 + f k) * prodOnePlus f k ≤ (1 + g k) * prodOnePlus f k :=
        Rat.mul_le_mul_of_nonneg_right (by grind) hpf
      have h2 : (1 + g k) * prodOnePlus f k ≤ (1 + g k) * prodOnePlus g k :=
        Rat.mul_le_mul_of_nonneg_left ih (by grind)
      exact Rat.le_trans h1 h2

/-- Theorem #498: Discrete BKM multiplicative enstrophy growth induction over Q:
    Omega(k+1) <= (1 + f k) * Omega k implies Omega n <= prod_{k=0}^{n-1}(1 + f k) * Omega 0. -/
theorem bkm_growth_ind (Omega f : Nat → Rat) (hf : ∀ k, 0 ≤ f k)
    (hstep : ∀ k, Omega (k + 1) ≤ (1 + f k) * Omega k) :
    ∀ n : Nat, Omega n ≤ prodOnePlus f n * Omega 0
  | 0 => by dsimp only [prodOnePlus]; grind
  | k + 1 => by
      dsimp only [prodOnePlus]
      have ih := bkm_growth_ind Omega f hf hstep k
      have hk := hstep k
      have hfk : 0 ≤ 1 + f k := by
        have := hf k
        grind
      have hmul : (1 + f k) * Omega k ≤ (1 + f k) * (prodOnePlus f k * Omega 0) :=
        Rat.mul_le_mul_of_nonneg_left ih hfk
      have hassoc : (1 + f k) * (prodOnePlus f k * Omega 0) =
          ((1 + f k) * prodOnePlus f k) * Omega 0 := by grind
      rw [← hassoc]
      exact Rat.le_trans hk hmul

/-- Theorem #499: Zero vorticity forcing f k = 0 preserves the initial enstrophy ceiling. -/
theorem bkm_zero_vorticity_ceil (Omega f : Nat → Rat)
    (hzero : ∀ k, f k = 0)
    (hstep : ∀ k, Omega (k + 1) ≤ (1 + f k) * Omega k) :
    ∀ n : Nat, Omega n ≤ Omega 0
  | 0 => Rat.le_refl
  | k + 1 => by
      have ih := bkm_zero_vorticity_ceil Omega f hzero hstep k
      have hk := hstep k
      rw [hzero k] at hk
      grind

/-- Theorem #500: Uniform vorticity cap f k <= B bounds the BKM product by (1 + B)^n. -/
theorem bkm_uniform_cap_pow (f : Nat → Rat) (B : Rat)
    (hf : ∀ k, 0 ≤ f k) (hB : ∀ k, f k ≤ B) :
    ∀ n : Nat, prodOnePlus f n ≤ powQ (1 + B) n
  | 0 => by dsimp only [prodOnePlus, powQ]; exact Rat.le_refl
  | k + 1 => by
      dsimp only [prodOnePlus, powQ]
      have ih := bkm_uniform_cap_pow f B hf hB k
      have hfk : 0 ≤ f k := hf k
      have hBk : f k ≤ B := hB k
      have hpf : 0 ≤ prodOnePlus f k :=
        Rat.le_trans (by grind : (0 : Rat) ≤ 1) (bkm_prod_ge_one f hf k)
      have h1 : (1 + f k) * prodOnePlus f k ≤ (1 + B) * prodOnePlus f k :=
        Rat.mul_le_mul_of_nonneg_right (by grind) hpf
      have h2 : (1 + B) * prodOnePlus f k ≤ (1 + B) * powQ (1 + B) k :=
        Rat.mul_le_mul_of_nonneg_left ih (by grind)
      exact Rat.le_trans h1 h2

/-- Theorem #501: Generalized Bernoulli inequality 1 + sum_{k=0}^{n-1} f k <= prod(1 + f k). -/
theorem bkm_prod_ge_one_plus_sum (f : Nat → Rat) (hf : ∀ k, 0 ≤ f k) :
    ∀ n : Nat, 1 + sumQ f n ≤ prodOnePlus f n
  | 0 => by dsimp only [sumQ, prodOnePlus]; grind
  | k + 1 => by
      dsimp only [sumQ, prodOnePlus]
      have ih := bkm_prod_ge_one_plus_sum f hf k
      have hfk : 0 ≤ f k := hf k
      have hmul : (1 + f k) * (1 + sumQ f k) ≤ (1 + f k) * prodOnePlus f k :=
        Rat.mul_le_mul_of_nonneg_left ih (by grind)
      have hsum_nn : 0 ≤ sumQ f k := by
        have h1 : 1 ≤ 1 + sumQ f k := by
          have : ∀ m : Nat, 0 ≤ sumQ f m := by
            intro m
            induction m with
            | zero => dsimp only [sumQ]; exact Rat.le_refl
            | succ j ihj =>
                dsimp only [sumQ]
                have := hf j
                grind
          have := this k
          grind
        grind
      have hprod_nn : 0 ≤ f k * sumQ f k := Rat.mul_nonneg hfk hsum_nn
      grind

/-- Theorem #502: Cumulative vorticity sum is bounded by prodOnePlus f n - 1. -/
theorem bkm_sum_le_prod_sub_one (f : Nat → Rat) (hf : ∀ k, 0 ≤ f k) (n : Nat) :
    sumQ f n ≤ prodOnePlus f n - 1 := by
  have h := bkm_prod_ge_one_plus_sum f hf n
  grind

/-- Theorem #503: Every term f k with k < n is bounded by the cumulative non-negative sum sumQ f n. -/
theorem bkm_sum_ge_term (f : Nat → Rat) (hf : ∀ j, 0 ≤ f j) :
    ∀ n k : Nat, k < n → f k ≤ sumQ f n
  | 0, _, hlt => by omega
  | m + 1, k, hlt => by
      dsimp only [sumQ]
      have hsum_nn : 0 ≤ sumQ f m := by
        have : ∀ r : Nat, 0 ≤ sumQ f r := by
          intro r
          induction r with
          | zero => dsimp only [sumQ]; exact Rat.le_refl
          | succ j ihj =>
              dsimp only [sumQ]
              have := hf j
              grind
        exact this m
      by_cases heq : k = m
      · rw [heq]
        have := hf m
        grind
      · have hkm : k < m := by omega
        have ih := bkm_sum_ge_term f hf m k hkm
        have hfm : 0 ≤ f m := hf m
        grind

/-- Theorem #504: Contrapositive discrete BKM blow-up criterion over Q:
    if Omega n > (1 + B)^n * Omega 0 with Omega 0 >= 0, vorticity f k cannot stay <= B. -/
theorem bkm_contrapositive_blowup_q (Omega f : Nat → Rat) (B : Rat) (n : Nat)
    (hO0 : 0 ≤ Omega 0) (hf : ∀ k, 0 ≤ f k)
    (hstep : ∀ k, Omega (k + 1) ≤ (1 + f k) * Omega k)
    (hexceed : powQ (1 + B) n * Omega 0 < Omega n) :
    ¬ (∀ k, f k ≤ B) := by
  intro hcap
  have hgrow := bkm_growth_ind Omega f hf hstep n
  have hpow := bkm_uniform_cap_pow f B hf hcap n
  have hmul : prodOnePlus f n * Omega 0 ≤ powQ (1 + B) n * Omega 0 :=
    Rat.mul_le_mul_of_nonneg_right hpow hO0
  have hle : Omega n ≤ powQ (1 + B) n * Omega 0 := Rat.le_trans hgrow hmul
  grind

/-- Theorem #505: Non-vacuous Q witness certifying BKM product, sum, and Bernoulli bound. -/
theorem bkm_witness_certified :
    prodOnePlus (fun _ => (1 / 2 : Rat)) 2 = (9 / 4 : Rat) ∧
    1 + sumQ (fun _ => (1 / 2 : Rat)) 2 ≤ prodOnePlus (fun _ => (1 / 2 : Rat)) 2 ∧
    prodOnePlus (fun _ => (1 / 2 : Rat)) 2 ≤ powQ (3 / 2 : Rat) 2 := by
  dsimp only [prodOnePlus, sumQ, powQ]
  grind

#print axioms bkm_prod_ge_one
#print axioms bkm_prod_mono
#print axioms bkm_growth_ind
#print axioms bkm_zero_vorticity_ceil
#print axioms bkm_uniform_cap_pow
#print axioms bkm_prod_ge_one_plus_sum
#print axioms bkm_sum_le_prod_sub_one
#print axioms bkm_sum_ge_term
#print axioms bkm_contrapositive_blowup_q
#print axioms bkm_witness_certified

end NS.BKMDisQ
