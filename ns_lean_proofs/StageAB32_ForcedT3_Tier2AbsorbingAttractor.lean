/-
Stage AB-32: Forced T^3 Direct Single-Tier Tier-2 Absorbing Attractor (Pure Lean 4.36.0 Core)
Strictly isolated from free R^3 (f ≡ 0).
Zero Mathlib, zero imports, 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, no by_contra.

Context from Stage AB-31 ([DEAD-END-AU]):
- Forced DNS at ν = 0.01 settles permanently inside Tier 2 (b = 5/4, τ_{5/4} = 0.1116, C_{5/4} = 1892).
- This module eliminates upshift penalties and formalizes direct single-tier Tier-2
  absorbing-ball invariance and enstrophy/palinstrophy closure.
- Exact sharp quadratic constant: C2_54 = ceil(max_{k ≥ 0} k^2 * (4/5)^k) = 11,
  attained at k2* = 9 (10.8716359680), with decay threshold k0 = 9 (4*(k+1)^2 ≤ 5*k^2 for k ≥ 9).
-/

namespace NSForcedT3.StageAB32

/-- Sharp integer quadratic constant C2_54 = ⌈max_{k ≥ 0} k² (4/5)^k⌉ = 11 (attained at k2* = 9). -/
def C2_54 : Nat := 11

/-- Finite sum ∑_{i=0}^{M-1} f i over Nat. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN f n + f n

/-- Scaled Tier-2 (b = 5/4) Gevrey weight over modes 0..M-1:
    represents 4^{kmax} ∑_{i=0}^{M-1} (5/4)^{kmag i} e i. -/
def tier2Weight (kmax : Nat) (kmag e : Nat → Nat) (M : Nat) : Nat :=
  sumN (fun i => 5 ^ kmag i * 4 ^ (kmax - kmag i) * e i) M

/-- Unscaled discrete enstrophy sum ∑_{i=0}^{M-1} (kmag i)² e i. -/
def enstrophySum (kmag e : Nat → Nat) (M : Nat) : Nat :=
  sumN (fun i => kmag i * kmag i * e i) M

private theorem sumN_le_sumN {f g : Nat → Nat} : ∀ {M : Nat},
    (∀ i, i < M → f i ≤ g i) → sumN f M ≤ sumN g M
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    unfold sumN
    apply Nat.add_le_add
    · exact sumN_le_sumN (fun i hi => h i (Nat.lt_succ_of_lt hi))
    · exact h n (Nat.lt_succ_self n)

private theorem sumN_mul_left (c : Nat) (f : Nat → Nat) : ∀ M : Nat,
    c * sumN f M = sumN (fun i => c * f i) M
  | 0 => by simp [sumN]
  | n + 1 => by
    simp only [sumN, Nat.mul_add]
    rw [sumN_mul_left c f n]

private theorem sumN_const (c : Nat) : ∀ M : Nat,
    sumN (fun _ => c) M = M * c
  | 0 => by simp [sumN]
  | n + 1 => by
    simp only [sumN, sumN_const c n, Nat.succ_mul]

private theorem pow_le_pow_left_nat {a b : Nat} (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (pow_le_pow_left_nat h n) h

private theorem pow_split {a k kmax : Nat} (hk : k ≤ kmax) :
    a ^ kmax = a ^ k * a ^ (kmax - k) := by
  rw [← Nat.pow_add, Nat.add_sub_of_le hk]

private theorem quad_decay_step {k : Nat} (hk : 9 ≤ k) :
    4 * ((k + 1) * (k + 1)) ≤ 5 * (k * k) := by
  have h : ∃ t, k = t + 9 := ⟨k - 9, by omega⟩
  rcases h with ⟨t, rfl⟩
  simp only [Nat.add_mul, Nat.mul_add]
  omega

private theorem quad_bound_ge_9 : ∀ k : Nat, 9 ≤ k → 4 ^ k * (k * k) ≤ C2_54 * 5 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases h9 : 9 ≤ k
    · have ih := quad_bound_ge_9 k h9
      have hdec := quad_decay_step h9
      calc
        4 ^ (k + 1) * ((k + 1) * (k + 1))
            = 4 ^ k * 4 * ((k + 1) * (k + 1)) := by rw [Nat.pow_succ]
        _   = 4 ^ k * (4 * ((k + 1) * (k + 1))) := by rw [Nat.mul_assoc]
        _   ≤ 4 ^ k * (5 * (k * k)) := Nat.mul_le_mul_left _ hdec
        _   = 5 * (4 ^ k * (k * k)) := by
              rw [Nat.mul_left_comm]
        _   ≤ 5 * (C2_54 * 5 ^ k) := Nat.mul_le_mul_left 5 ih
        _   = C2_54 * (5 ^ k * 5) := by
              rw [Nat.mul_left_comm, Nat.mul_comm 5 (5 ^ k)]
        _   = C2_54 * 5 ^ (k + 1) := by rw [Nat.pow_succ]
    · have hk8 : k = 8 := by omega
      subst hk8
      decide

private theorem quad_bound_all (k : Nat) : 4 ^ k * (k * k) ≤ C2_54 * 5 ^ k := by
  by_cases h9 : 9 ≤ k
  · exact quad_bound_ge_9 k h9
  · match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | 6 => decide
    | 7 => decide
    | 8 => decide
    | n + 9 => exact False.elim (h9 (Nat.le_add_left 9 n))

/-- Theorem 1: Tier-2 weight dominates scaled unweighted energy (since 4^k ≤ 5^k). -/
theorem tier2_weight_dominates_energy (kmax : Nat) (kmag e : Nat → Nat) (M : Nat)
    (hb : ∀ i, i < M → kmag i ≤ kmax) :
    4 ^ kmax * sumN e M ≤ tier2Weight kmax kmag e M := by
  unfold tier2Weight
  rw [sumN_mul_left]
  apply sumN_le_sumN
  intro i hi
  have hk := hb i hi
  rw [pow_split hk]
  have h45 : 4 ^ kmag i ≤ 5 ^ kmag i := pow_le_pow_left_nat (by decide) (kmag i)
  exact Nat.mul_le_mul_right (e i) (Nat.mul_le_mul_right (4 ^ (kmax - kmag i)) h45)

/-- Theorem 2: Uniform-in-time Tier-2 absorbing-ball invariance with ZERO switching overhead. -/
theorem tier2_affine_absorbing_ball_invariance {q p F_inj R : Nat} {G : Nat → Nat}
    (hq : 0 < q) (h0 : G 0 ≤ R) (hbal : p * R + F_inj ≤ q * R)
    (hstep : ∀ n, q * G (n + 1) ≤ p * G n + F_inj) :
    ∀ n, G n ≤ R
  | 0 => h0
  | n + 1 => by
    have ih := tier2_affine_absorbing_ball_invariance hq h0 hbal hstep n
    have hmul : q * G (n + 1) ≤ q * R :=
      Nat.le_trans (hstep n) (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left p ih) F_inj) hbal)
    exact Nat.le_of_mul_le_mul_left hmul hq

/-- Theorem 3: Sharp Tier-2 quadratic enstrophy bound (pointwise and lifted to finite sums). -/
theorem tier2_quadratic_enstrophy_bound (kmax : Nat) (kmag e : Nat → Nat) (M : Nat) :
    (∀ k : Nat, 4 ^ k * (k * k) ≤ C2_54 * 5 ^ k) ∧
    ((∀ i, i < M → kmag i ≤ kmax) →
      4 ^ kmax * enstrophySum kmag e M ≤ C2_54 * tier2Weight kmax kmag e M) := by
  refine ⟨quad_bound_all, ?_⟩
  intro hb
  unfold enstrophySum tier2Weight
  rw [sumN_mul_left, sumN_mul_left]
  apply sumN_le_sumN
  intro i hi
  have hk := hb i hi
  have hpt := quad_bound_all (kmag i)
  calc
    4 ^ kmax * (kmag i * kmag i * e i)
        = (4 ^ kmag i * 4 ^ (kmax - kmag i)) * (kmag i * kmag i * e i) := by
            rw [pow_split hk]
    _   = (4 ^ kmag i * (kmag i * kmag i)) * (4 ^ (kmax - kmag i) * e i) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (4 ^ (kmax - kmag i)), ← Nat.mul_assoc]
    _   ≤ (C2_54 * 5 ^ kmag i) * (4 ^ (kmax - kmag i) * e i) :=
            Nat.mul_le_mul_right _ hpt
    _   = C2_54 * (5 ^ kmag i * 4 ^ (kmax - kmag i) * e i) := by
            rw [Nat.mul_assoc, Nat.mul_assoc]

/-- Theorem 4: Uniform-in-time palinstrophy ceiling inside the Tier-2 absorbing ball. -/
theorem tier2_palinstrophy_from_absorbing_ball {q p F_inj R kmax : Nat} {G P : Nat → Nat}
    (hq : 0 < q) (h0 : G 0 ≤ R) (hbal : p * R + F_inj ≤ q * R)
    (hstep : ∀ n, q * G (n + 1) ≤ p * G n + F_inj)
    (hpal : ∀ n, 4 ^ kmax * P n ≤ 1892 * G n) :
    ∀ n, 4 ^ kmax * P n ≤ 1892 * R := by
  intro n
  have hG : G n ≤ R := tier2_affine_absorbing_ball_invariance hq h0 hbal hstep n
  exact Nat.le_trans (hpal n) (Nat.mul_le_mul_left 1892 hG)

/-- Theorem 5: Window-averaged palinstrophy budget over a finite horizon 0..N-1. -/
theorem tier2_window_averaged_palinstrophy_budget {kmax R N : Nat} {G P : Nat → Nat}
    (hpal : ∀ k, k < N → 4 ^ kmax * P k ≤ 1892 * G k)
    (hball : ∀ k, k < N → G k ≤ R) :
    4 ^ kmax * sumN P N ≤ N * (1892 * R) := by
  rw [sumN_mul_left, ← sumN_const (1892 * R) N]
  apply sumN_le_sumN
  intro k hk
  exact Nat.le_trans (hpal k hk) (Nat.mul_le_mul_left 1892 (hball k hk))

/-- Theorem 6: Certified concrete witness for sharpness of C2_54 = 11 at k2* = 9,
    sharpness of C_{5/4} = 1892 at k = 18, and absorbing-ball invariance at (q=10, p=9, R=150, F_inj=15). -/
theorem tier2_absorbing_attractor_witness_certified :
    ((C2_54 - 1) * 5 ^ 9 < 4 ^ 9 * (9 * 9) ∧ 4 ^ 9 * (9 * 9) ≤ C2_54 * 5 ^ 9) ∧
    (1891 * 5 ^ 18 < 4 ^ 18 * 18 ^ 4 ∧ 4 ^ 18 * 18 ^ 4 ≤ 1892 * 5 ^ 18) ∧
    (9 * 150 + 15 ≤ 10 * 150) := by
  decide

#print axioms tier2_weight_dominates_energy
#print axioms tier2_affine_absorbing_ball_invariance
#print axioms tier2_quadratic_enstrophy_bound
#print axioms tier2_palinstrophy_from_absorbing_ball
#print axioms tier2_window_averaged_palinstrophy_budget
#print axioms tier2_absorbing_attractor_witness_certified

end NSForcedT3.StageAB32
