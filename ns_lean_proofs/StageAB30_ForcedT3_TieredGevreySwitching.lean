/-
Stage AB-30: Forced T^3 Tiered Gevrey Switching (Pure Lean 4.36.0 Core)
Strictly isolated from free R^3 (f ≡ 0).
Zero Mathlib, zero imports, 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, no by_contra.
-/

namespace NSForcedT3.StageAB30

/-- Finite sum ∑_{i=0}^{M-1} f i over Nat. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN f n + f n

/-- Common-denominator (8) Gevrey-1 weight:
    representing tier b = q / 8 (so 3/2 = 12/8, 5/4 = 10/8, 9/8 = 9/8). -/
def commonDenomWeight (q kmax : Nat) (kmag e : Nat → Nat) (M : Nat) : Nat :=
  sumN (fun i => q ^ kmag i * 8 ^ (kmax - kmag i) * e i) M

private theorem pow_le_pow_left_nat {a b : Nat} (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (pow_le_pow_left_nat h n) h

private theorem sumN_le_sumN {f g : Nat → Nat} : ∀ {M : Nat}, (∀ i, i < M → f i ≤ g i) → sumN f M ≤ sumN g M
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    unfold sumN
    apply Nat.add_le_add
    · exact sumN_le_sumN (fun i hi => h i (Nat.lt_succ_of_lt hi))
    · exact h n (Nat.lt_succ_self n)

private theorem sumN_mul_left (c : Nat) (f : Nat → Nat) : ∀ M : Nat, c * sumN f M = sumN (fun i => c * f i) M
  | 0 => by simp [sumN]
  | n + 1 => by
    simp only [sumN, Nat.mul_add]
    rw [sumN_mul_left c f n]

private theorem pow_ratio_transfer {q_lo q_hi : Nat} (hlo_le : q_lo ≤ q_hi) {k kmax : Nat} (hk : k ≤ kmax) :
    q_lo ^ kmax * q_hi ^ k ≤ q_hi ^ kmax * q_lo ^ k := by
  have hlo : q_lo ^ kmax = q_lo ^ k * q_lo ^ (kmax - k) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  have hhi : q_hi ^ kmax = q_hi ^ k * q_hi ^ (kmax - k) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  rw [hlo, hhi]
  have hrem : q_lo ^ (kmax - k) ≤ q_hi ^ (kmax - k) := pow_le_pow_left_nat hlo_le (kmax - k)
  calc
    q_lo ^ k * q_lo ^ (kmax - k) * q_hi ^ k
        = (q_hi ^ k * q_lo ^ k) * q_lo ^ (kmax - k) := by ac_rfl
    _ ≤ (q_hi ^ k * q_lo ^ k) * q_hi ^ (kmax - k) := Nat.mul_le_mul_left _ hrem
    _ = q_hi ^ k * q_hi ^ (kmax - k) * q_lo ^ k := by ac_rfl

private theorem mul_pow4_succ (k : Nat) :
    (k + 1) * (k + 1) * (k + 1) * (k + 1) =
    k * k * k * k + 4 * (k * k * k) + 6 * (k * k) + 4 * k + 1 := by
  have h2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have h3 : (k * k + 2 * k + 1) * (k + 1) = k * k * k + 3 * (k * k) + 3 * k + 1 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_one]
    have : (2 * k) * k = 2 * (k * k) := by ac_rfl
    omega
  have h4 : (k * k * k + 3 * (k * k) + 3 * k + 1) * (k + 1) =
      k * k * k * k + 4 * (k * k * k) + 6 * (k * k) + 4 * k + 1 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_one, Nat.one_mul, Nat.mul_one, Nat.mul_one]
    have a1 : (3 * (k * k)) * k = 3 * (k * k * k) := by ac_rfl
    have a2 : (3 * k) * k = 3 * (k * k) := by ac_rfl
    omega
  rw [h2, h3, h4]

private theorem step_ratio_9_8 (k : Nat) (hk : 34 ≤ k) :
    8 * ((k + 1) * (k + 1) * (k + 1) * (k + 1)) ≤ 9 * (k * k * k * k) := by
  rw [mul_pow4_succ k]
  have hlin : 32 * k + 8 ≤ 20 * (k * k) := by
    have h1 : 32 * k + 8 ≤ 33 * k := by omega
    have h2 : 33 * k ≤ (20 * k) * k := Nat.mul_le_mul_right k (by omega)
    have h3 : (20 * k) * k = 20 * (k * k) := by ac_rfl
    omega
  have hquad : 48 * (k * k) + 32 * k + 8 ≤ 2 * (k * k * k) := by
    have h1 : 48 * (k * k) + 32 * k + 8 ≤ 68 * (k * k) := by omega
    have h2 : 68 * (k * k) ≤ (2 * k) * (k * k) := Nat.mul_le_mul_right (k * k) (by omega)
    have h3 : (2 * k) * (k * k) = 2 * (k * k * k) := by ac_rfl
    omega
  have hcub : 32 * (k * k * k) + 48 * (k * k) + 32 * k + 8 ≤ k * k * k * k := by
    have h1 : 32 * (k * k * k) + 48 * (k * k) + 32 * k + 8 ≤ 34 * (k * k * k) := by omega
    have h2 : 34 * (k * k * k) ≤ k * (k * k * k) := Nat.mul_le_mul_right (k * k * k) hk
    have h3 : k * (k * k * k) = k * k * k * k := by ac_rfl
    omega
  omega

private theorem base_9_8_tail : ∀ m : Nat,
    8 ^ (34 + m) * ((34 + m) * (34 + m) * (34 + m) * (34 + m)) ≤ 24363 * 9 ^ (34 + m)
  | 0 => by decide
  | m + 1 => by
    have ih := base_9_8_tail m
    have hstep := step_ratio_9_8 (34 + m) (Nat.le_add_right 34 m)
    have hadd : 34 + (m + 1) = (34 + m) + 1 := by omega
    rw [hadd, Nat.pow_succ, Nat.pow_succ]
    have hL : 8 ^ (34 + m) * 8 * (((34 + m) + 1) * ((34 + m) + 1) * ((34 + m) + 1) * ((34 + m) + 1)) =
        8 ^ (34 + m) * (8 * (((34 + m) + 1) * ((34 + m) + 1) * ((34 + m) + 1) * ((34 + m) + 1))) :=
      Nat.mul_assoc _ _ _
    have hM1 : 8 ^ (34 + m) * (8 * (((34 + m) + 1) * ((34 + m) + 1) * ((34 + m) + 1) * ((34 + m) + 1))) ≤
        8 ^ (34 + m) * (9 * ((34 + m) * (34 + m) * (34 + m) * (34 + m))) :=
      Nat.mul_le_mul_left _ hstep
    have hM2 : 8 ^ (34 + m) * (9 * ((34 + m) * (34 + m) * (34 + m) * (34 + m))) =
        9 * (8 ^ (34 + m) * ((34 + m) * (34 + m) * (34 + m) * (34 + m))) :=
      Nat.mul_left_comm _ _ _
    have hM3 : 9 * (8 ^ (34 + m) * ((34 + m) * (34 + m) * (34 + m) * (34 + m))) ≤
        9 * (24363 * 9 ^ (34 + m)) :=
      Nat.mul_le_mul_left 9 ih
    have hR : 9 * (24363 * 9 ^ (34 + m)) = 24363 * (9 ^ (34 + m) * 9) := by
      rw [Nat.mul_left_comm 9 24363 _, Nat.mul_comm 9 (9 ^ (34 + m))]
    rw [hL]
    exact Nat.le_trans hM1 (by rw [hM2]; exact Nat.le_trans hM3 (Nat.le_of_eq hR))

private theorem base_9_8_head : ∀ k : Nat, k < 34 →
    8 ^ k * (k * k * k * k) ≤ 24363 * 9 ^ k := by
  intro k hk
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29
  | 30 | 31 | 32 | 33 => decide
  | _ + 34 => omega

/-- Theorem 1: Sharp rational-base Gevrey-1 quartic bound for b = 9/8:
    8^k * k^4 ≤ 24363 * 9^k for all k ∈ Nat. -/
theorem adaptive_base_9_8_quartic_bound (k : Nat) :
    8 ^ k * (k * k * k * k) ≤ 24363 * 9 ^ k := by
  by_cases h : k < 34
  · exact base_9_8_head k h
  · have hk : k = 34 + (k - 34) := by omega
    rw [hk]
    exact base_9_8_tail (k - 34)

/-- Theorem 2: Exact zero-penalty contraction when downshifting tier (q_lo ≤ q_hi). -/
theorem tier_downshift_weight_contraction {q_lo q_hi : Nat} (hle : q_lo ≤ q_hi)
    (kmax : Nat) (kmag e : Nat → Nat) (M : Nat) :
    commonDenomWeight q_lo kmax kmag e M ≤ commonDenomWeight q_hi kmax kmag e M := by
  unfold commonDenomWeight
  apply sumN_le_sumN
  intro i _
  exact Nat.mul_le_mul_right (e i) (Nat.mul_le_mul_right (8 ^ (kmax - kmag i)) (pow_le_pow_left_nat hle (kmag i)))

/-- Theorem 3: Exact denominator-cleared upshift transfer cost (q_hi / q_lo)^kmax
    when recovering from a burst tier back to a tighter tier below cutoff kmax. -/
theorem tier_upshift_finite_cutoff_transfer {q_lo q_hi : Nat} (_hpos : 0 < q_lo) (hle : q_lo ≤ q_hi)
    (kmax : Nat) (kmag e : Nat → Nat) (M : Nat) (hcut : ∀ i, i < M → kmag i ≤ kmax) :
    q_lo ^ kmax * commonDenomWeight q_hi kmax kmag e M ≤
    q_hi ^ kmax * commonDenomWeight q_lo kmax kmag e M := by
  unfold commonDenomWeight
  rw [sumN_mul_left, sumN_mul_left]
  apply sumN_le_sumN
  intro i hi
  have hpr := pow_ratio_transfer hle (hcut i hi)
  calc
    q_lo ^ kmax * (q_hi ^ kmag i * 8 ^ (kmax - kmag i) * e i)
        = (q_lo ^ kmax * q_hi ^ kmag i) * (8 ^ (kmax - kmag i) * e i) := by ac_rfl
    _ ≤ (q_hi ^ kmax * q_lo ^ kmag i) * (8 ^ (kmax - kmag i) * e i) := Nat.mul_le_mul_right _ hpr
    _ = q_hi ^ kmax * (q_lo ^ kmag i * 8 ^ (kmax - kmag i) * e i) := by ac_rfl

/-- Theorem 4: Monotone three-tier hierarchy on common denominator 8:
    9/8 ≤ 5/4 ≤ 3/2 (i.e. 9 ≤ 10 ≤ 12) and prefactor growth 174 ≤ 1892 ≤ 24363. -/
theorem three_tier_monotone_hierarchy (kmax : Nat) (kmag e : Nat → Nat) (M : Nat) :
    commonDenomWeight 9 kmax kmag e M ≤ commonDenomWeight 10 kmax kmag e M ∧
    commonDenomWeight 10 kmax kmag e M ≤ commonDenomWeight 12 kmax kmag e M ∧
    174 ≤ 1892 ∧ 1892 ≤ 24363 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · exact tier_downshift_weight_contraction (by decide : 9 ≤ 10) kmax kmag e M
  · exact tier_downshift_weight_contraction (by decide : 10 ≤ 12) kmax kmag e M

/-- Theorem 5: Uniform switched palinstrophy envelope across calm and burst steps. -/
theorem two_tier_switching_palinstrophy_envelope
    (isBurst : Nat → Bool) (kmax C_calm C_burst G_max : Nat)
    (P G_calm G_burst : Nat → Nat)
    (hcalm : ∀ n, isBurst n = false → 8 ^ kmax * P n ≤ C_calm * G_calm n)
    (hburst : ∀ n, isBurst n = true → 8 ^ kmax * P n ≤ C_burst * G_burst n)
    (hGcalm : ∀ n, G_calm n ≤ G_max)
    (hGburst : ∀ n, G_burst n ≤ G_max)
    (hC : C_calm ≤ C_burst) :
    ∀ n, 8 ^ kmax * P n ≤ C_burst * G_max := by
  intro n
  cases hb : isBurst n
  · exact Nat.le_trans (hcalm n hb) (Nat.mul_le_mul hC (hGcalm n))
  · exact Nat.le_trans (hburst n hb) (Nat.mul_le_mul_left C_burst (hGburst n))

/-- Theorem 6: Concrete witness certifying sharpness of C_98 = 24363 at k* = 34,
    tier ordering 9 < 10 < 12, and verified prefactor jumps 174 * 10 < 1892
    and 1892 * 12 < 24363 (exact ratio 24363 / 1892 ≈ 12.87685; 1892 * 14 = 26488 > 24363). -/
theorem tiered_gevrey_switching_witness_certified :
    (24363 - 1) * 9 ^ 34 < 8 ^ 34 * (34 * 34 * 34 * 34) ∧
    8 ^ 34 * (34 * 34 * 34 * 34) ≤ 24363 * 9 ^ 34 ∧
    9 < 10 ∧ 10 < 12 ∧
    174 * 10 < 1892 ∧
    1892 * 12 < 24363 := by
  decide

#print axioms adaptive_base_9_8_quartic_bound
#print axioms tier_downshift_weight_contraction
#print axioms tier_upshift_finite_cutoff_transfer
#print axioms three_tier_monotone_hierarchy
#print axioms two_tier_switching_palinstrophy_envelope
#print axioms tiered_gevrey_switching_witness_certified

end NSForcedT3.StageAB30
