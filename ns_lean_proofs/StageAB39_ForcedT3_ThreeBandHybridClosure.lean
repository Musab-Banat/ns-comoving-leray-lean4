/-
Stage AB-39: Forced T^3 Three-Band Hybrid (Core + Tier-1 + Tier-2) Modal Closure
Pure Lean 4.36.0 Core.
Zero Mathlib, zero imports, 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, axioms subset of {propext, Classical.choice, Quot.sound}.

Mathematical goal:
Unify Tier-1 (rational base b = 3/2 = 6/4) and Tier-2 (rational base b = 5/4) under the
common denominator 4^N and prove a three-band hybrid decomposition separating:
  1. Core modes:   0 ≤ k ≤ K1        (bounded by K1^p · E_core)
  2. Tier-1 band:  K1 + 1 ≤ k ≤ K2   (weighted by 6^k / 4^k with Tier-1 constants)
  3. Tier-2 tail:  K2 + 1 ≤ k < N    (weighted by 5^k / 4^k with Tier-2 constants)

Exact verified crossover thresholds where Tier-2 (5/4)^k pointwise dominates Tier-1 (6/4)^k:
  * Global Y:        68112 * 5^k ≤ 6264 * 6^k      for all k ≥ 14 (fails at k = 13)
  * Global P:     33722136 * 5^k ≤ 936468 * 6^k    for all k ≥ 20 (fails at k = 19)
  * Far-tail Y:      14610 * 5^k ≤ 30 * 6^k        for all k ≥ 34 (fails at k = 33)
  * Far-tail P:   19983030 * 5^k ≤ 23520 * 6^k     for all k ≥ 37 (fails at k = 36)

Self-contained Tier-1 and Tier-2 global absorption constants:
  * Tier-1 (6/4): k^4 / (3/2)^k ≤ 174     (max at k = 10; 36 · 174 = 6264)
                  k^6 / (3/2)^k ≤ 26013   (max at k = 15; 36 · 26013 = 936468)
  * Tier-2 (5/4): k^4 / (5/4)^k ≤ 1892    (max at k = 18; 36 · 1892 = 68112)
                  k^6 / (5/4)^k ≤ 936726  (max at k = 27; 36 · 936726 = 33722136)
-/

namespace NSForcedT3.StageAB39

/-- Finite sum ∑_{i=0}^{M-1} f i over Nat. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN f n + f n

/-- Finite half-open band sum ∑_{i=lo}^{hi-1} f i over Nat (clipped to i < N). -/
def sumBand (f : Nat → Nat) (lo hi N : Nat) : Nat :=
  sumN (fun k => if lo ≤ k ∧ k < hi then f k else 0) N

/-- Finite tail sum ∑_{i=lo}^{N-1} f i over Nat (0 when N ≤ lo). -/
def sumTail (f : Nat → Nat) (lo N : Nat) : Nat :=
  sumN (fun k => if lo ≤ k then f k else 0) N

private theorem sumN_le_sumN {f g : Nat → Nat} : ∀ {M : Nat},
    (∀ i, i < M → f i ≤ g i) → sumN f M ≤ sumN g M
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    unfold sumN
    apply Nat.add_le_add
    · exact sumN_le_sumN (fun i hi => h i (Nat.lt_succ_of_lt hi))
    · exact h n (Nat.lt_succ_self n)

private theorem sumN_add (f g : Nat → Nat) : ∀ M : Nat,
    sumN (fun i => f i + g i) M = sumN f M + sumN g M
  | 0 => rfl
  | n + 1 => by
    simp only [sumN]
    rw [sumN_add f g n]
    ac_rfl

private theorem sumN_mul_left (c : Nat) (f : Nat → Nat) : ∀ M : Nat,
    c * sumN f M = sumN (fun i => c * f i) M
  | 0 => by simp [sumN]
  | n + 1 => by
    simp only [sumN, Nat.mul_add]
    rw [sumN_mul_left c f n]

private theorem sumN_split_three_bands (f : Nat → Nat) (K1 K2 N : Nat) (h12 : K1 ≤ K2) :
    sumN f N =
      sumN (fun k => if k ≤ K1 then f k else 0) N +
      sumBand f (K1 + 1) (K2 + 1) N +
      sumTail f (K2 + 1) N := by
  unfold sumBand sumTail
  rw [← sumN_add, ← sumN_add]
  have hpt : ∀ k : Nat,
      f k =
        (if k ≤ K1 then f k else 0) +
        (if K1 + 1 ≤ k ∧ k < K2 + 1 then f k else 0) +
        (if K2 + 1 ≤ k then f k else 0) := by
    intro k
    by_cases h1 : k ≤ K1
    · have hb : ¬ (K1 + 1 ≤ k ∧ k < K2 + 1) := by omega
      have ht : ¬ (K2 + 1 ≤ k) := by omega
      simp only [h1, hb, ht, ↓reduceIte, Nat.add_zero]
    · by_cases h2 : k ≤ K2
      · have hb : K1 + 1 ≤ k ∧ k < K2 + 1 := by omega
        have ht : ¬ (K2 + 1 ≤ k) := by omega
        simp only [h1, hb, ht, and_self, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      · have hb : ¬ (K1 + 1 ≤ k ∧ k < K2 + 1) := by omega
        have ht : K2 + 1 ≤ k := by omega
        simp only [h1, hb, ht, ↓reduceIte, Nat.zero_add]
  exact Nat.le_antisymm
    (sumN_le_sumN fun k _ => Nat.le_of_eq (hpt k))
    (sumN_le_sumN fun k _ => Nat.le_of_eq (hpt k).symm)

private theorem sumBand_add_sumTail (f : Nat → Nat) (K1 K2 N : Nat) (h12 : K1 ≤ K2) :
    sumBand f (K1 + 1) (K2 + 1) N + sumTail f (K2 + 1) N = sumTail f (K1 + 1) N := by
  unfold sumBand sumTail
  rw [← sumN_add]
  apply Nat.le_antisymm
  · apply sumN_le_sumN; intro k _
    by_cases h1 : K1 + 1 ≤ k
    · by_cases h2 : k < K2 + 1
      · have ht2 : ¬ (K2 + 1 ≤ k) := by omega
        simp [h1, h2, ht2]
      · have ht2 : K2 + 1 ≤ k := by omega
        simp [h1, h2, ht2]
    · have ht2 : ¬ (K2 + 1 ≤ k) := by omega
      simp [h1, ht2]
  · apply sumN_le_sumN; intro k _
    by_cases h1 : K1 + 1 ≤ k
    · by_cases h2 : k < K2 + 1
      · have ht2 : ¬ (K2 + 1 ≤ k) := by omega
        simp [h1, h2, ht2]
      · have ht2 : K2 + 1 ≤ k := by omega
        simp [h1, h2, ht2]
    · have ht2 : ¬ (K2 + 1 ≤ k) := by omega
      simp [h1, ht2]

private theorem sumN_core_le_sumN_succ (g : Nat → Nat) (K N : Nat) :
    sumN (fun k => if k ≤ K then g k else 0) N ≤ sumN g (K + 1) := by
  induction N with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    unfold sumN
    by_cases h : n ≤ K
    · simp only [h, ↓reduceIte]
      have hsub : sumN (fun k => if k ≤ K then g k else 0) n + g n ≤ sumN g (n + 1) := by
        have hle : sumN (fun k => if k ≤ K then g k else 0) n ≤ sumN g n := by
          apply sumN_le_sumN; intro k _
          by_cases hk : k ≤ K
          · simp only [hk, ↓reduceIte]; exact Nat.le_refl _
          · simp only [hk, ↓reduceIte]; exact Nat.zero_le _
        exact Nat.add_le_add_right hle (g n)
      have hmono : ∀ a b : Nat, a ≤ b → sumN g a ≤ sumN g b := by
        intro a b hab
        induction b with
        | zero =>
          have : a = 0 := by omega
          subst this; exact Nat.le_refl _
        | succ m ihm =>
          cases Nat.eq_or_lt_of_le hab with
          | inl heq => subst heq; exact Nat.le_refl _
          | inr hlt =>
            have ham : a ≤ m := Nat.lt_succ_iff.mp hlt
            exact Nat.le_trans (ihm ham) (Nat.le_add_right _ _)
      exact Nat.le_trans hsub (hmono (n + 1) (K + 1) (by omega))
    · simp only [h, ↓reduceIte, Nat.add_zero]
      exact ih

private theorem pow_split {a k N : Nat} (hk : k ≤ N) :
    a ^ N = a ^ (N - k) * a ^ k := by
  rw [← Nat.pow_add, Nat.sub_add_cancel hk]

private theorem pow_mono {a b n : Nat} (h : a ≤ b) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

/-- Binomial identity (t + c)^2 expressed as explicit Nat polynomial. -/
private theorem add_pow2 (t c : Nat) :
    (t + c) ^ 2 = t ^ 2 + 2 * (c * t) + c ^ 2 := by
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.two_mul]
  rw [Nat.mul_comm t c]
  omega

/-- Binomial identity (t + c)^4 expressed as explicit Nat polynomial. -/
private theorem add_pow4 (t c : Nat) :
    (t + c) ^ 4 =
      t ^ 4 + (4 * c) * t ^ 3 + (6 * c ^ 2) * t ^ 2 + (4 * c ^ 3) * t + c ^ 4 := by
  have h2 : (t + c) ^ 4 = (t + c) ^ 2 * (t + c) ^ 2 := by
    have : (4 : Nat) = 2 + 2 := rfl
    rw [this, Nat.pow_add]
  rw [h2, add_pow2 t c]
  simp only [Nat.add_mul, Nat.mul_add]
  have ht : ∀ a b : Nat, t ^ a * t ^ b = t ^ (a + b) := fun a b => (Nat.pow_add t a b).symm
  have hc : ∀ a b : Nat, c ^ a * c ^ b = c ^ (a + b) := fun a b => (Nat.pow_add c a b).symm
  have e1 : t ^ 2 * t ^ 2 = t ^ 4 := ht 2 2
  have e2 : t ^ 2 * (2 * (c * t)) = 2 * (c * t ^ 3) := by
    have : t ^ 2 * t = t ^ 3 := rfl
    calc t ^ 2 * (2 * (c * t)) = 2 * (c * (t ^ 2 * t)) := by ac_rfl
      _ = 2 * (c * t ^ 3) := by rw [this]
  have e3 : t ^ 2 * c ^ 2 = c ^ 2 * t ^ 2 := Nat.mul_comm _ _
  have e4 : 2 * (c * t) * t ^ 2 = 2 * (c * t ^ 3) := by
    have : t ^ 2 * t = t ^ 3 := rfl
    calc 2 * (c * t) * t ^ 2 = 2 * (c * (t ^ 2 * t)) := by ac_rfl
      _ = 2 * (c * t ^ 3) := by rw [this]
  have e5 : 2 * (c * t) * (2 * (c * t)) = 4 * (c ^ 2 * t ^ 2) := by
    rw [Nat.pow_two c, Nat.pow_two t]
    have : (2 : Nat) * 2 = 4 := rfl
    calc 2 * (c * t) * (2 * (c * t)) = (2 * 2) * (c * c * (t * t)) := by ac_rfl
      _ = 4 * (c * c * (t * t)) := by rw [this]
  have e6 : 2 * (c * t) * c ^ 2 = 2 * (c ^ 3 * t) := by
    have : c ^ 2 * c = c ^ 3 := rfl
    calc 2 * (c * t) * c ^ 2 = 2 * ((c ^ 2 * c) * t) := by ac_rfl
      _ = 2 * (c ^ 3 * t) := by rw [this]
  have e7 : c ^ 2 * (2 * (c * t)) = 2 * (c ^ 3 * t) := by
    have : c ^ 2 * c = c ^ 3 := rfl
    calc c ^ 2 * (2 * (c * t)) = 2 * ((c ^ 2 * c) * t) := by ac_rfl
      _ = 2 * (c ^ 3 * t) := by rw [this]
  have e8 : c ^ 2 * c ^ 2 = c ^ 4 := hc 2 2
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  rw [Nat.mul_assoc 4 c (t ^ 3), Nat.mul_assoc 6 (c ^ 2) (t ^ 2), Nat.mul_assoc 4 (c ^ 3) t]
  omega

/-- Binomial identity (t + c)^6 expressed as explicit Nat polynomial. -/
private theorem add_pow6 (t c : Nat) :
    (t + c) ^ 6 =
      t ^ 6 + (6 * c) * t ^ 5 + (15 * c ^ 2) * t ^ 4 + (20 * c ^ 3) * t ^ 3 +
      (15 * c ^ 4) * t ^ 2 + (6 * c ^ 5) * t + c ^ 6 := by
  have h6 : (t + c) ^ 6 = (t + c) ^ 4 * (t + c) ^ 2 := by
    have : (6 : Nat) = 4 + 2 := rfl
    rw [this, Nat.pow_add]
  rw [h6, add_pow4 t c, add_pow2 t c]
  simp only [Nat.add_mul, Nat.mul_add]
  have ht : ∀ a b : Nat, t ^ a * t ^ b = t ^ (a + b) := fun a b => (Nat.pow_add t a b).symm
  have hc : ∀ a b : Nat, c ^ a * c ^ b = c ^ (a + b) := fun a b => (Nat.pow_add c a b).symm
  have ht1 : ∀ a : Nat, t ^ a * t = t ^ (a + 1) := fun _ => rfl
  have hc1 : ∀ a : Nat, c ^ a * c = c ^ (a + 1) := fun _ => rfl
  have m1 : t ^ 4 * t ^ 2 = t ^ 6 := ht 4 2
  have m2 : 4 * c * t ^ 3 * t ^ 2 = 4 * (c * t ^ 5) := by
    calc 4 * c * t ^ 3 * t ^ 2 = 4 * (c * (t ^ 3 * t ^ 2)) := by ac_rfl
      _ = 4 * (c * t ^ 5) := by rw [ht 3 2]
  have m3 : 6 * c ^ 2 * t ^ 2 * t ^ 2 = 6 * (c ^ 2 * t ^ 4) := by
    calc 6 * c ^ 2 * t ^ 2 * t ^ 2 = 6 * (c ^ 2 * (t ^ 2 * t ^ 2)) := by ac_rfl
      _ = 6 * (c ^ 2 * t ^ 4) := by rw [ht 2 2]
  have m4 : 4 * c ^ 3 * t * t ^ 2 = 4 * (c ^ 3 * t ^ 3) := by
    calc 4 * c ^ 3 * t * t ^ 2 = 4 * (c ^ 3 * (t ^ 2 * t)) := by ac_rfl
      _ = 4 * (c ^ 3 * t ^ 3) := by rw [ht1 2]
  have m6 : t ^ 4 * (2 * (c * t)) = 2 * (c * t ^ 5) := by
    calc t ^ 4 * (2 * (c * t)) = 2 * (c * (t ^ 4 * t)) := by ac_rfl
      _ = 2 * (c * t ^ 5) := by rw [ht1 4]
  have m7 : 4 * c * t ^ 3 * (2 * (c * t)) = 8 * (c ^ 2 * t ^ 4) := by
    have h24 : (2 : Nat) * 4 = 8 := rfl
    calc 4 * c * t ^ 3 * (2 * (c * t)) = (2 * 4) * ((c * c) * (t ^ 3 * t)) := by ac_rfl
      _ = 8 * (c ^ 2 * t ^ 4) := by rw [h24, ← Nat.pow_two c, ht1 3]
  have m8 : 6 * c ^ 2 * t ^ 2 * (2 * (c * t)) = 12 * (c ^ 3 * t ^ 3) := by
    have h26 : (2 : Nat) * 6 = 12 := rfl
    calc 6 * c ^ 2 * t ^ 2 * (2 * (c * t)) = (2 * 6) * ((c ^ 2 * c) * (t ^ 2 * t)) := by ac_rfl
      _ = 12 * (c ^ 3 * t ^ 3) := by rw [h26, hc1 2, ht1 2]
  have m9 : 4 * c ^ 3 * t * (2 * (c * t)) = 8 * (c ^ 4 * t ^ 2) := by
    have h24 : (2 : Nat) * 4 = 8 := rfl
    calc 4 * c ^ 3 * t * (2 * (c * t)) = (2 * 4) * ((c ^ 3 * c) * (t * t)) := by ac_rfl
      _ = 8 * (c ^ 4 * t ^ 2) := by rw [h24, hc1 3, ← Nat.pow_two t]
  have m10 : c ^ 4 * (2 * (c * t)) = 2 * (c ^ 5 * t) := by
    calc c ^ 4 * (2 * (c * t)) = 2 * ((c ^ 4 * c) * t) := by ac_rfl
      _ = 2 * (c ^ 5 * t) := by rw [hc1 4]
  have m11 : t ^ 4 * c ^ 2 = c ^ 2 * t ^ 4 := Nat.mul_comm _ _
  have m12 : 4 * c * t ^ 3 * c ^ 2 = 4 * (c ^ 3 * t ^ 3) := by
    calc 4 * c * t ^ 3 * c ^ 2 = 4 * ((c ^ 2 * c) * t ^ 3) := by ac_rfl
      _ = 4 * (c ^ 3 * t ^ 3) := by rw [hc1 2]
  have m13 : 6 * c ^ 2 * t ^ 2 * c ^ 2 = 6 * (c ^ 4 * t ^ 2) := by
    calc 6 * c ^ 2 * t ^ 2 * c ^ 2 = 6 * ((c ^ 2 * c ^ 2) * t ^ 2) := by ac_rfl
      _ = 6 * (c ^ 4 * t ^ 2) := by rw [hc 2 2]
  have m14 : 4 * c ^ 3 * t * c ^ 2 = 4 * (c ^ 5 * t) := by
    calc 4 * c ^ 3 * t * c ^ 2 = 4 * ((c ^ 3 * c ^ 2) * t) := by ac_rfl
      _ = 4 * (c ^ 5 * t) := by rw [hc 3 2]
  have m15 : c ^ 4 * c ^ 2 = c ^ 6 := hc 4 2
  rw [m1, m2, m3, m4, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15]
  rw [Nat.mul_assoc 6 c (t ^ 5), Nat.mul_assoc 15 (c ^ 2) (t ^ 4),
      Nat.mul_assoc 20 (c ^ 3) (t ^ 3), Nat.mul_assoc 15 (c ^ 4) (t ^ 2),
      Nat.mul_assoc 6 (c ^ 5) t]
  omega

/-- Generic exponential monotonicity: if a * 5^k0 ≤ b * 6^k0 then a * 5^k ≤ b * 6^k for all k ≥ k0. -/
private theorem exp_5_6_mono {a b k0 : Nat} (hbase : a * 5 ^ k0 ≤ b * 6 ^ k0) :
    ∀ k : Nat, k0 ≤ k → a * 5 ^ k ≤ b * 6 ^ k := by
  intro k hk
  have hd : ∃ d, k = k0 + d := ⟨k - k0, by omega⟩
  rcases hd with ⟨d, rfl⟩
  rw [Nat.pow_add 5 k0 d, Nat.pow_add 6 k0 d, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul hbase (pow_mono (by decide : 5 ≤ 6))

-- ============================================================
-- Self-contained Tier-1 (b = 3/2 = 6/4) global absorption bounds
-- ============================================================

private theorem decay_step_k4_32 {k : Nat} (hk : 10 ≤ k) :
    2 * (k + 1) ^ 4 ≤ 3 * k ^ 4 := by
  have h : ∃ t, k = t + 10 := ⟨k - 10, by omega⟩
  rcases h with ⟨t, rfl⟩
  have h11 : t + 10 + 1 = t + 11 := by omega
  rw [h11, add_pow4 t 11, add_pow4 t 10]
  omega

private theorem decay_step_k6_32 {k : Nat} (hk : 15 ≤ k) :
    2 * (k + 1) ^ 6 ≤ 3 * k ^ 6 := by
  have h : ∃ t, k = t + 15 := ⟨k - 15, by omega⟩
  rcases h with ⟨t, rfl⟩
  have h16 : t + 15 + 1 = t + 16 := by omega
  rw [h16, add_pow6 t 16, add_pow6 t 15]
  omega

private theorem bound_k4_ge_10_32 : ∀ k : Nat, 10 ≤ k → 2 ^ k * k ^ 4 ≤ 174 * 3 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases h10 : 10 ≤ k
    · have ih := bound_k4_ge_10_32 k h10
      have hdec := decay_step_k4_32 h10
      calc
        2 ^ (k + 1) * (k + 1) ^ 4
            = 2 ^ k * 2 * (k + 1) ^ 4 := by rw [Nat.pow_succ]
        _   = 2 ^ k * (2 * (k + 1) ^ 4) := by rw [Nat.mul_assoc]
        _   ≤ 2 ^ k * (3 * k ^ 4) := Nat.mul_le_mul_left _ hdec
        _   = 3 * (2 ^ k * k ^ 4) := by rw [Nat.mul_left_comm]
        _   ≤ 3 * (174 * 3 ^ k) := Nat.mul_le_mul_left 3 ih
        _   = 174 * (3 ^ k * 3) := by rw [Nat.mul_left_comm, Nat.mul_comm 3 (3 ^ k)]
        _   = 174 * 3 ^ (k + 1) := by rw [Nat.pow_succ]
    · have hk9 : k = 9 := by omega
      subst hk9
      decide

private theorem bound_k6_ge_15_32 : ∀ k : Nat, 15 ≤ k → 2 ^ k * k ^ 6 ≤ 26013 * 3 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases h15 : 15 ≤ k
    · have ih := bound_k6_ge_15_32 k h15
      have hdec := decay_step_k6_32 h15
      calc
        2 ^ (k + 1) * (k + 1) ^ 6
            = 2 ^ k * 2 * (k + 1) ^ 6 := by rw [Nat.pow_succ]
        _   = 2 ^ k * (2 * (k + 1) ^ 6) := by rw [Nat.mul_assoc]
        _   ≤ 2 ^ k * (3 * k ^ 6) := Nat.mul_le_mul_left _ hdec
        _   = 3 * (2 ^ k * k ^ 6) := by rw [Nat.mul_left_comm]
        _   ≤ 3 * (26013 * 3 ^ k) := Nat.mul_le_mul_left 3 ih
        _   = 26013 * (3 ^ k * 3) := by rw [Nat.mul_left_comm, Nat.mul_comm 3 (3 ^ k)]
        _   = 26013 * 3 ^ (k + 1) := by rw [Nat.pow_succ]
    · have hk14 : k = 14 := by omega
      subst hk14
      decide

private theorem k4_le_174_pow_32 : ∀ k : Nat, 2 ^ k * k ^ 4 ≤ 174 * 3 ^ k := by
  intro k
  by_cases h10 : 10 ≤ k
  · exact bound_k4_ge_10_32 k h10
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
    | 9 => decide
    | n + 10 => exact False.elim (h10 (Nat.le_add_left 10 n))

private theorem k6_le_26013_pow_32 : ∀ k : Nat, 2 ^ k * k ^ 6 ≤ 26013 * 3 ^ k := by
  intro k
  by_cases h15 : 15 ≤ k
  · exact bound_k6_ge_15_32 k h15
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
    | 9 => decide
    | 10 => decide
    | 11 => decide
    | 12 => decide
    | 13 => decide
    | 14 => decide
    | n + 15 => exact False.elim (h15 (Nat.le_add_left 15 n))

private theorem k4_le_174_pow_64 (k : Nat) : 4 ^ k * k ^ 4 ≤ 174 * 6 ^ k := by
  have h4 : (4 : Nat) ^ k = 2 ^ k * 2 ^ k := by
    rw [← Nat.mul_pow]
  have h6 : (6 : Nat) ^ k = 2 ^ k * 3 ^ k := by
    rw [← Nat.mul_pow]
  rw [h4, h6, Nat.mul_assoc]
  calc
    2 ^ k * (2 ^ k * k ^ 4) ≤ 2 ^ k * (174 * 3 ^ k) :=
      Nat.mul_le_mul_left (2 ^ k) (k4_le_174_pow_32 k)
    _ = 174 * (2 ^ k * 3 ^ k) := by ac_rfl

private theorem k6_le_26013_pow_64 (k : Nat) : 4 ^ k * k ^ 6 ≤ 26013 * 6 ^ k := by
  have h4 : (4 : Nat) ^ k = 2 ^ k * 2 ^ k := by
    rw [← Nat.mul_pow]
  have h6 : (6 : Nat) ^ k = 2 ^ k * 3 ^ k := by
    rw [← Nat.mul_pow]
  rw [h4, h6, Nat.mul_assoc]
  calc
    2 ^ k * (2 ^ k * k ^ 6) ≤ 2 ^ k * (26013 * 3 ^ k) :=
      Nat.mul_le_mul_left (2 ^ k) (k6_le_26013_pow_32 k)
    _ = 26013 * (2 ^ k * 3 ^ k) := by ac_rfl

-- ============================================================
-- Self-contained Tier-2 (b = 5/4) global absorption bounds
-- ============================================================

private theorem decay_step_k4_54 {k : Nat} (hk : 18 ≤ k) :
    4 * (k + 1) ^ 4 ≤ 5 * k ^ 4 := by
  have h : ∃ t, k = t + 18 := ⟨k - 18, by omega⟩
  rcases h with ⟨t, rfl⟩
  have h19 : t + 18 + 1 = t + 19 := by omega
  rw [h19, add_pow4 t 19, add_pow4 t 18]
  omega

private theorem decay_step_k6_54 {k : Nat} (hk : 27 ≤ k) :
    4 * (k + 1) ^ 6 ≤ 5 * k ^ 6 := by
  have h : ∃ t, k = t + 27 := ⟨k - 27, by omega⟩
  rcases h with ⟨t, rfl⟩
  have h28 : t + 27 + 1 = t + 28 := by omega
  rw [h28, add_pow6 t 28, add_pow6 t 27]
  omega

private theorem bound_k4_ge_18_54 : ∀ k : Nat, 18 ≤ k → 4 ^ k * k ^ 4 ≤ 1892 * 5 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases h18 : 18 ≤ k
    · have ih := bound_k4_ge_18_54 k h18
      have hdec := decay_step_k4_54 h18
      calc
        4 ^ (k + 1) * (k + 1) ^ 4
            = 4 ^ k * 4 * (k + 1) ^ 4 := by rw [Nat.pow_succ]
        _   = 4 ^ k * (4 * (k + 1) ^ 4) := by rw [Nat.mul_assoc]
        _   ≤ 4 ^ k * (5 * k ^ 4) := Nat.mul_le_mul_left _ hdec
        _   = 5 * (4 ^ k * k ^ 4) := by rw [Nat.mul_left_comm]
        _   ≤ 5 * (1892 * 5 ^ k) := Nat.mul_le_mul_left 5 ih
        _   = 1892 * (5 ^ k * 5) := by rw [Nat.mul_left_comm, Nat.mul_comm 5 (5 ^ k)]
        _   = 1892 * 5 ^ (k + 1) := by rw [Nat.pow_succ]
    · have hk17 : k = 17 := by omega
      subst hk17
      decide

private theorem bound_k6_ge_27_54 : ∀ k : Nat, 27 ≤ k → 4 ^ k * k ^ 6 ≤ 936726 * 5 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases h27 : 27 ≤ k
    · have ih := bound_k6_ge_27_54 k h27
      have hdec := decay_step_k6_54 h27
      calc
        4 ^ (k + 1) * (k + 1) ^ 6
            = 4 ^ k * 4 * (k + 1) ^ 6 := by rw [Nat.pow_succ]
        _   = 4 ^ k * (4 * (k + 1) ^ 6) := by rw [Nat.mul_assoc]
        _   ≤ 4 ^ k * (5 * k ^ 6) := Nat.mul_le_mul_left _ hdec
        _   = 5 * (4 ^ k * k ^ 6) := by rw [Nat.mul_left_comm]
        _   ≤ 5 * (936726 * 5 ^ k) := Nat.mul_le_mul_left 5 ih
        _   = 936726 * (5 ^ k * 5) := by rw [Nat.mul_left_comm, Nat.mul_comm 5 (5 ^ k)]
        _   = 936726 * 5 ^ (k + 1) := by rw [Nat.pow_succ]
    · have hk26 : k = 26 := by omega
      subst hk26
      decide

private theorem k4_le_1892_pow_54 : ∀ k : Nat, 4 ^ k * k ^ 4 ≤ 1892 * 5 ^ k := by
  intro k
  by_cases h18 : 18 ≤ k
  · exact bound_k4_ge_18_54 k h18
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
    | 9 => decide
    | 10 => decide
    | 11 => decide
    | 12 => decide
    | 13 => decide
    | 14 => decide
    | 15 => decide
    | 16 => decide
    | 17 => decide
    | n + 18 => exact False.elim (h18 (Nat.le_add_left 18 n))

private theorem k6_le_936726_pow_54 : ∀ k : Nat, 4 ^ k * k ^ 6 ≤ 936726 * 5 ^ k := by
  intro k
  by_cases h27 : 27 ≤ k
  · exact bound_k6_ge_27_54 k h27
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
    | 9 => decide
    | 10 => decide
    | 11 => decide
    | 12 => decide
    | 13 => decide
    | 14 => decide
    | 15 => decide
    | 16 => decide
    | 17 => decide
    | 18 => decide
    | 19 => decide
    | 20 => decide
    | 21 => decide
    | 22 => decide
    | 23 => decide
    | 24 => decide
    | 25 => decide
    | 26 => decide
    | n + 27 => exact False.elim (h27 (Nat.le_add_left 27 n))

-- ============================================================
-- Public Theorems (6)
-- ============================================================

/-- Theorem 1: Global enstrophy crossover — Tier-2 (5/4)^k pointwise dominates
    Tier-1 (6/4)^k for all k ≥ 14 (exact threshold; fails at k = 13). -/
theorem tier2_beats_tier1_enstrophy_from_14 :
    ∀ k : Nat, 14 ≤ k → 68112 * 5 ^ k ≤ 6264 * 6 ^ k :=
  exp_5_6_mono (by decide : 68112 * 5 ^ 14 ≤ 6264 * 6 ^ 14)

/-- Theorem 2: Global palinstrophy crossover — Tier-2 (5/4)^k pointwise dominates
    Tier-1 (6/4)^k for all k ≥ 20 (exact threshold; fails at k = 19). -/
theorem tier2_beats_tier1_palinstrophy_from_20 :
    ∀ k : Nat, 20 ≤ k → 33722136 * 5 ^ k ≤ 936468 * 6 ^ k :=
  exp_5_6_mono (by decide : 33722136 * 5 ^ 20 ≤ 936468 * 6 ^ 20)

/-- Theorem 3: Three-band hybrid (Core + Tier-1 + Tier-2) enstrophy bound under
    common denominator 4^N for any cutoffs K1 ≤ K2. -/
theorem three_band_hybrid_enstrophy_bound (m E : Nat → Nat) (K1 K2 N : Nat)
    (h12 : K1 ≤ K2)
    (hE : ∀ k, K1 < k → E k ≤ 36 * k ^ 2 * m k) :
    4 ^ N * sumN (fun k => k ^ 2 * E k) N ≤
      4 ^ N * (K1 ^ 2 * sumN E (K1 + 1)) +
      6264 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K1 + 1) (K2 + 1) N +
      68112 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * m k) (K2 + 1) N := by
  rw [sumN_split_three_bands (fun k => k ^ 2 * E k) K1 K2 N h12, Nat.mul_add, Nat.mul_add]
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply Nat.mul_le_mul_left
      have hpt :
          sumN (fun k => if k ≤ K1 then k ^ 2 * E k else 0) N ≤
          sumN (fun k => if k ≤ K1 then K1 ^ 2 * E k else 0) N := by
        apply sumN_le_sumN; intro k _
        by_cases hk : k ≤ K1
        · simp only [hk, ↓reduceIte]
          exact Nat.mul_le_mul_right (E k) (pow_mono hk)
        · simp [hk]
      have hcore := sumN_core_le_sumN_succ (fun k => K1 ^ 2 * E k) K1 N
      rw [← sumN_mul_left (K1 ^ 2) E (K1 + 1)] at hcore
      exact Nat.le_trans hpt hcore
    · unfold sumBand
      rw [sumN_mul_left, sumN_mul_left]
      apply sumN_le_sumN
      intro k hkN
      by_cases h1 : K1 + 1 ≤ k
      · by_cases h2 : k < K2 + 1
        · have hb : K1 + 1 ≤ k ∧ k < K2 + 1 := ⟨h1, h2⟩
          simp only [hb, and_self, ↓reduceIte]
          have hle : k ≤ N := Nat.le_of_lt hkN
          have hsplit : 4 ^ N = 4 ^ (N - k) * 4 ^ k := pow_split hle
          have hk4 : 4 ^ k * k ^ 4 ≤ 174 * 6 ^ k := k4_le_174_pow_64 k
          have hk22 : k ^ 2 * k ^ 2 = k ^ 4 := by
            have : (4 : Nat) = 2 + 2 := rfl
            rw [this, Nat.pow_add]
          calc
            4 ^ N * (k ^ 2 * E k)
                ≤ 4 ^ N * (k ^ 2 * (36 * k ^ 2 * m k)) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hE k (by omega)))
            _   = 4 ^ (N - k) * (4 ^ k * (36 * (k ^ 2 * k ^ 2) * m k)) := by
                    rw [hsplit]; ac_rfl
            _   = 4 ^ (N - k) * (36 * (4 ^ k * k ^ 4) * m k) := by
                    rw [hk22]; ac_rfl
            _   ≤ 4 ^ (N - k) * (36 * (174 * 6 ^ k) * m k) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 36 hk4))
            _   = 6264 * (4 ^ (N - k) * 6 ^ k * m k) := by
                    have hconst : (36 : Nat) * 174 = 6264 := rfl
                    rw [← Nat.mul_assoc 36 174 (6 ^ k), hconst]
                    ac_rfl
        · simp [h1, h2]
      · simp [h1]
  · unfold sumTail
    rw [sumN_mul_left, sumN_mul_left]
    apply sumN_le_sumN
    intro k hkN
    by_cases ht : K2 + 1 ≤ k
    · simp only [ht, ↓reduceIte]
      have hle : k ≤ N := Nat.le_of_lt hkN
      have hsplit : 4 ^ N = 4 ^ (N - k) * 4 ^ k := pow_split hle
      have hk4 : 4 ^ k * k ^ 4 ≤ 1892 * 5 ^ k := k4_le_1892_pow_54 k
      have hk22 : k ^ 2 * k ^ 2 = k ^ 4 := by
        have : (4 : Nat) = 2 + 2 := rfl
        rw [this, Nat.pow_add]
      calc
        4 ^ N * (k ^ 2 * E k)
            ≤ 4 ^ N * (k ^ 2 * (36 * k ^ 2 * m k)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hE k (by omega)))
        _   = 4 ^ (N - k) * (4 ^ k * (36 * (k ^ 2 * k ^ 2) * m k)) := by
                rw [hsplit]; ac_rfl
        _   = 4 ^ (N - k) * (36 * (4 ^ k * k ^ 4) * m k) := by
                rw [hk22]; ac_rfl
        _   ≤ 4 ^ (N - k) * (36 * (1892 * 5 ^ k) * m k) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 36 hk4))
        _   = 68112 * (4 ^ (N - k) * 5 ^ k * m k) := by
                have hconst : (36 : Nat) * 1892 = 68112 := rfl
                rw [← Nat.mul_assoc 36 1892 (5 ^ k), hconst]
                ac_rfl
    · simp [ht]

/-- Theorem 4: Three-band hybrid (Core + Tier-1 + Tier-2) palinstrophy bound under
    common denominator 4^N for any cutoffs K1 ≤ K2. -/
theorem three_band_hybrid_palinstrophy_bound (m E : Nat → Nat) (K1 K2 N : Nat)
    (h12 : K1 ≤ K2)
    (hE : ∀ k, K1 < k → E k ≤ 36 * k ^ 2 * m k) :
    4 ^ N * sumN (fun k => k ^ 4 * E k) N ≤
      4 ^ N * (K1 ^ 4 * sumN E (K1 + 1)) +
      936468 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K1 + 1) (K2 + 1) N +
      33722136 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * m k) (K2 + 1) N := by
  rw [sumN_split_three_bands (fun k => k ^ 4 * E k) K1 K2 N h12, Nat.mul_add, Nat.mul_add]
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply Nat.mul_le_mul_left
      have hpt :
          sumN (fun k => if k ≤ K1 then k ^ 4 * E k else 0) N ≤
          sumN (fun k => if k ≤ K1 then K1 ^ 4 * E k else 0) N := by
        apply sumN_le_sumN; intro k _
        by_cases hk : k ≤ K1
        · simp only [hk, ↓reduceIte]
          exact Nat.mul_le_mul_right (E k) (pow_mono hk)
        · simp [hk]
      have hcore := sumN_core_le_sumN_succ (fun k => K1 ^ 4 * E k) K1 N
      rw [← sumN_mul_left (K1 ^ 4) E (K1 + 1)] at hcore
      exact Nat.le_trans hpt hcore
    · unfold sumBand
      rw [sumN_mul_left, sumN_mul_left]
      apply sumN_le_sumN
      intro k hkN
      by_cases h1 : K1 + 1 ≤ k
      · by_cases h2 : k < K2 + 1
        · have hb : K1 + 1 ≤ k ∧ k < K2 + 1 := ⟨h1, h2⟩
          simp only [hb, and_self, ↓reduceIte]
          have hle : k ≤ N := Nat.le_of_lt hkN
          have hsplit : 4 ^ N = 4 ^ (N - k) * 4 ^ k := pow_split hle
          have hk6 : 4 ^ k * k ^ 6 ≤ 26013 * 6 ^ k := k6_le_26013_pow_64 k
          have hk42 : k ^ 4 * k ^ 2 = k ^ 6 := by
            have : (6 : Nat) = 4 + 2 := rfl
            rw [this, Nat.pow_add]
          calc
            4 ^ N * (k ^ 4 * E k)
                ≤ 4 ^ N * (k ^ 4 * (36 * k ^ 2 * m k)) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hE k (by omega)))
            _   = 4 ^ (N - k) * (4 ^ k * (36 * (k ^ 4 * k ^ 2) * m k)) := by
                    rw [hsplit]; ac_rfl
            _   = 4 ^ (N - k) * (36 * (4 ^ k * k ^ 6) * m k) := by
                    rw [hk42]; ac_rfl
            _   ≤ 4 ^ (N - k) * (36 * (26013 * 6 ^ k) * m k) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 36 hk6))
            _   = 936468 * (4 ^ (N - k) * 6 ^ k * m k) := by
                    have hconst : (36 : Nat) * 26013 = 936468 := rfl
                    rw [← Nat.mul_assoc 36 26013 (6 ^ k), hconst]
                    ac_rfl
        · simp [h1, h2]
      · simp [h1]
  · unfold sumTail
    rw [sumN_mul_left, sumN_mul_left]
    apply sumN_le_sumN
    intro k hkN
    by_cases ht : K2 + 1 ≤ k
    · simp only [ht, ↓reduceIte]
      have hle : k ≤ N := Nat.le_of_lt hkN
      have hsplit : 4 ^ N = 4 ^ (N - k) * 4 ^ k := pow_split hle
      have hk6 : 4 ^ k * k ^ 6 ≤ 936726 * 5 ^ k := k6_le_936726_pow_54 k
      have hk42 : k ^ 4 * k ^ 2 = k ^ 6 := by
        have : (6 : Nat) = 4 + 2 := rfl
        rw [this, Nat.pow_add]
      calc
        4 ^ N * (k ^ 4 * E k)
            ≤ 4 ^ N * (k ^ 4 * (36 * k ^ 2 * m k)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hE k (by omega)))
        _   = 4 ^ (N - k) * (4 ^ k * (36 * (k ^ 4 * k ^ 2) * m k)) := by
                rw [hsplit]; ac_rfl
        _   = 4 ^ (N - k) * (36 * (4 ^ k * k ^ 6) * m k) := by
                rw [hk42]; ac_rfl
        _   ≤ 4 ^ (N - k) * (36 * (936726 * 5 ^ k) * m k) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 36 hk6))
        _   = 33722136 * (4 ^ (N - k) * 5 ^ k * m k) := by
                have hconst : (36 : Nat) * 936726 = 33722136 := rfl
                rw [← Nat.mul_assoc 36 936726 (5 ^ k), hconst]
                ac_rfl
    · simp [ht]

/-- Theorem 5: Three-band hybrid tail strictly dominates the pure Tier-1 two-band tail
    for both enstrophy (when K2 ≥ 13) and palinstrophy (when K2 ≥ 19). -/
theorem three_band_strict_dominance_over_tier1_two_band (m : Nat → Nat) (K1 K2 N : Nat)
    (h12 : K1 ≤ K2)
    (hK2Y : 13 ≤ K2)
    (hK2P : 19 ≤ K2) :
    (6264 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K1 + 1) (K2 + 1) N +
     68112 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * m k) (K2 + 1) N ≤
     6264 * sumTail (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K1 + 1) N) ∧
    (936468 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K1 + 1) (K2 + 1) N +
     33722136 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * m k) (K2 + 1) N ≤
     936468 * sumTail (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K1 + 1) N) := by
  constructor
  · have htail :
        68112 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * m k) (K2 + 1) N ≤
        6264 * sumTail (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K2 + 1) N := by
      unfold sumTail
      rw [sumN_mul_left, sumN_mul_left]
      apply sumN_le_sumN
      intro k _
      by_cases ht : K2 + 1 ≤ k
      · simp only [ht, ↓reduceIte]
        have hcross := tier2_beats_tier1_enstrophy_from_14 k (Nat.le_trans (Nat.succ_le_succ hK2Y) ht)
        calc
          68112 * (4 ^ (N - k) * 5 ^ k * m k)
              = (68112 * 5 ^ k) * (4 ^ (N - k) * m k) := by ac_rfl
          _   ≤ (6264 * 6 ^ k) * (4 ^ (N - k) * m k) :=
                Nat.mul_le_mul_right (4 ^ (N - k) * m k) hcross
          _   = 6264 * (4 ^ (N - k) * 6 ^ k * m k) := by ac_rfl
      · simp [ht]
    calc
      6264 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K1 + 1) (K2 + 1) N +
          68112 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * m k) (K2 + 1) N
          ≤ 6264 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K1 + 1) (K2 + 1) N +
            6264 * sumTail (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K2 + 1) N :=
              Nat.add_le_add_left htail _
      _   = 6264 * (sumBand (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K1 + 1) (K2 + 1) N +
                    sumTail (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K2 + 1) N) := by
              rw [← Nat.mul_add]
      _   = 6264 * sumTail (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K1 + 1) N := by
              rw [sumBand_add_sumTail _ K1 K2 N h12]
  · have htail :
        33722136 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * m k) (K2 + 1) N ≤
        936468 * sumTail (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K2 + 1) N := by
      unfold sumTail
      rw [sumN_mul_left, sumN_mul_left]
      apply sumN_le_sumN
      intro k _
      by_cases ht : K2 + 1 ≤ k
      · simp only [ht, ↓reduceIte]
        have hcross := tier2_beats_tier1_palinstrophy_from_20 k (by omega)
        calc
          33722136 * (4 ^ (N - k) * 5 ^ k * m k)
              = (33722136 * 5 ^ k) * (4 ^ (N - k) * m k) := by ac_rfl
          _   ≤ (936468 * 6 ^ k) * (4 ^ (N - k) * m k) :=
                Nat.mul_le_mul_right (4 ^ (N - k) * m k) hcross
          _   = 936468 * (4 ^ (N - k) * 6 ^ k * m k) := by ac_rfl
      · simp [ht]
    calc
      936468 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K1 + 1) (K2 + 1) N +
          33722136 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * m k) (K2 + 1) N
          ≤ 936468 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K1 + 1) (K2 + 1) N +
            936468 * sumTail (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K2 + 1) N :=
              Nat.add_le_add_left htail _
      _   = 936468 * (sumBand (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K1 + 1) (K2 + 1) N +
                      sumTail (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K2 + 1) N) := by
              rw [← Nat.mul_add]
      _   = 936468 * sumTail (fun k => 4 ^ (N - k) * 6 ^ k * m k) (K1 + 1) N := by
              rw [sumBand_add_sumTail _ K1 K2 N h12]

/-- Theorem 6: Decide-certified sharpness witnesses for all four crossover boundaries:
    Global Y (k = 13/14), Global P (k = 19/20), Far-tail k≥37 Y (k = 33/34),
    and Far-tail k≥37 P (k = 36/37). -/
theorem three_band_crossover_witnesses_certified :
    6264 * 6 ^ 13 < 68112 * 5 ^ 13 ∧
    68112 * 5 ^ 14 ≤ 6264 * 6 ^ 14 ∧
    936468 * 6 ^ 19 < 33722136 * 5 ^ 19 ∧
    33722136 * 5 ^ 20 ≤ 936468 * 6 ^ 20 ∧
    30 * 6 ^ 33 < 14610 * 5 ^ 33 ∧
    14610 * 5 ^ 34 ≤ 30 * 6 ^ 34 ∧
    23520 * 6 ^ 36 < 19983030 * 5 ^ 36 ∧
    19983030 * 5 ^ 37 ≤ 23520 * 6 ^ 37 := by
  decide

end NSForcedT3.StageAB39

#print axioms NSForcedT3.StageAB39.tier2_beats_tier1_enstrophy_from_14
#print axioms NSForcedT3.StageAB39.tier2_beats_tier1_palinstrophy_from_20
#print axioms NSForcedT3.StageAB39.three_band_hybrid_enstrophy_bound
#print axioms NSForcedT3.StageAB39.three_band_hybrid_palinstrophy_bound
#print axioms NSForcedT3.StageAB39.three_band_strict_dominance_over_tier1_two_band
#print axioms NSForcedT3.StageAB39.three_band_crossover_witnesses_certified
