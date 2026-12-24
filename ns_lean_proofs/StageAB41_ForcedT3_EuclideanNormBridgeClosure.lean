/-
Stage AB-41: Forced T^3 Exact 3D Euclidean L² vs ℓ^∞ Norm Bridge & Direct Spherical-Shell Closure
Pure Lean 4.36.0 Core.
Zero Mathlib, zero imports, 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, axioms subset of {propext, Classical.choice, Quot.sound}.

Mathematical goal (resolving [DEAD-END-BD]):
Bridge the exact 3D Euclidean L² norm |k|₂² = a² + b² + c² to the cubic ℓ^∞ norm max3 a b c
and establish direct spherical-shell three-band hybrid (Core + Tier-1 + Tier-2) closure:
  1. Sharp norm equivalence:
       (max3 a b c)² ≤ a² + b² + c² ≤ 3 * (max3 a b c)²
       (max3 a b c)⁴ ≤ (a² + b² + c²)² ≤ 9 * (max3 a b c)⁴
     (diagonal equality attained at a = b = c, e.g. (7, 7, 7)).
  2. Bridged ℓ^∞ → L² three-band closure under common denominator 4^N:
       * Enstrophy (3×):    4^N * Y_L2 ≤ 4^N * (3 K1² E_core) + 12 * T1 + 33 * T2
       * Palinstrophy (9×): 4^N * P_L2 ≤ 4^N * (9 K1⁴ E_core) + 1566 * T1 + 17028 * T2
     preserving exact Tier-2 vs Tier-1 crossover thresholds (k = 6 for Y, k = 14 for P).
  3. Direct spherical-shell three-band closure without the 3×/9× anisotropy factor:
       * Enstrophy:         4^N * Y_L2 ≤ 4^N * (K1² E_euc,core) + 4 * T1 + 11 * T2
       * Palinstrophy:      4^N * P_L2 ≤ 4^N * (K1⁴ E_euc,core) + 174 * T1 + 1892 * T2

Self-contained Tier-1 (6/4) and Tier-2 (5/4) sharp global absorption constants (matching Stage AB-40):
  * Tier-1 (6/4): 4^k * k^2 ≤ 4 * 6^k     (max at k = 5)
                  4^k * k^4 ≤ 174 * 6^k   (max at k = 10)
  * Tier-2 (5/4): 4^k * k^2 ≤ 11 * 5^k    (max at k = 9)
                  4^k * k^4 ≤ 1892 * 5^k  (max at k = 18)
-/

namespace NSForcedT3.StageAB41

/-- Three-argument maximum over Nat (ℓ^∞ norm of a 3D integer wavevector). -/
def max3 (a b c : Nat) : Nat := max a (max b c)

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

-- ============================================================
-- Self-contained Tier-1 (b = 3/2 = 6/4) global absorption bounds
-- ============================================================

private theorem decay_step_k2_32 {k : Nat} (hk : 5 ≤ k) :
    2 * (k + 1) ^ 2 ≤ 3 * k ^ 2 := by
  have h : ∃ t, k = t + 5 := ⟨k - 5, by omega⟩
  rcases h with ⟨t, rfl⟩
  have h6 : t + 5 + 1 = t + 6 := by omega
  rw [h6, add_pow2 t 6, add_pow2 t 5]
  omega

private theorem decay_step_k4_32 {k : Nat} (hk : 10 ≤ k) :
    2 * (k + 1) ^ 4 ≤ 3 * k ^ 4 := by
  have h : ∃ t, k = t + 10 := ⟨k - 10, by omega⟩
  rcases h with ⟨t, rfl⟩
  have h11 : t + 10 + 1 = t + 11 := by omega
  rw [h11, add_pow4 t 11, add_pow4 t 10]
  omega

private theorem bound_k2_ge_5_32 : ∀ k : Nat, 5 ≤ k → 2 ^ k * k ^ 2 ≤ 4 * 3 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases h5 : 5 ≤ k
    · have ih := bound_k2_ge_5_32 k h5
      have hdec := decay_step_k2_32 h5
      calc
        2 ^ (k + 1) * (k + 1) ^ 2
            = 2 ^ k * 2 * (k + 1) ^ 2 := by rw [Nat.pow_succ]
        _   = 2 ^ k * (2 * (k + 1) ^ 2) := by rw [Nat.mul_assoc]
        _   ≤ 2 ^ k * (3 * k ^ 2) := Nat.mul_le_mul_left _ hdec
        _   = 3 * (2 ^ k * k ^ 2) := by rw [Nat.mul_left_comm]
        _   ≤ 3 * (4 * 3 ^ k) := Nat.mul_le_mul_left 3 ih
        _   = 4 * (3 ^ k * 3) := by rw [Nat.mul_left_comm, Nat.mul_comm 3 (3 ^ k)]
        _   = 4 * 3 ^ (k + 1) := by rw [Nat.pow_succ]
    · have hk4 : k = 4 := by omega
      subst hk4
      decide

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

private theorem k2_le_4_pow_32 : ∀ k : Nat, 2 ^ k * k ^ 2 ≤ 4 * 3 ^ k := by
  intro k
  by_cases h5 : 5 ≤ k
  · exact bound_k2_ge_5_32 k h5
  · match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | n + 5 => exact False.elim (h5 (Nat.le_add_left 5 n))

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

private theorem k2_le_4_pow_64 (k : Nat) : 4 ^ k * k ^ 2 ≤ 4 * 6 ^ k := by
  have h4 : (4 : Nat) ^ k = 2 ^ k * 2 ^ k := by
    rw [← Nat.mul_pow]
  have h6 : (6 : Nat) ^ k = 2 ^ k * 3 ^ k := by
    rw [← Nat.mul_pow]
  rw [h4, h6, Nat.mul_assoc]
  calc
    2 ^ k * (2 ^ k * k ^ 2) ≤ 2 ^ k * (4 * 3 ^ k) :=
      Nat.mul_le_mul_left (2 ^ k) (k2_le_4_pow_32 k)
    _ = 4 * (2 ^ k * 3 ^ k) := by ac_rfl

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

-- ============================================================
-- Self-contained Tier-2 (b = 5/4) global absorption bounds
-- ============================================================

private theorem decay_step_k2_54 {k : Nat} (hk : 9 ≤ k) :
    4 * (k + 1) ^ 2 ≤ 5 * k ^ 2 := by
  have h : ∃ t, k = t + 9 := ⟨k - 9, by omega⟩
  rcases h with ⟨t, rfl⟩
  have h10 : t + 9 + 1 = t + 10 := by omega
  rw [h10, add_pow2 t 10, add_pow2 t 9]
  omega

private theorem decay_step_k4_54 {k : Nat} (hk : 18 ≤ k) :
    4 * (k + 1) ^ 4 ≤ 5 * k ^ 4 := by
  have h : ∃ t, k = t + 18 := ⟨k - 18, by omega⟩
  rcases h with ⟨t, rfl⟩
  have h19 : t + 18 + 1 = t + 19 := by omega
  rw [h19, add_pow4 t 19, add_pow4 t 18]
  omega

private theorem bound_k2_ge_9_54 : ∀ k : Nat, 9 ≤ k → 4 ^ k * k ^ 2 ≤ 11 * 5 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases h9 : 9 ≤ k
    · have ih := bound_k2_ge_9_54 k h9
      have hdec := decay_step_k2_54 h9
      calc
        4 ^ (k + 1) * (k + 1) ^ 2
            = 4 ^ k * 4 * (k + 1) ^ 2 := by rw [Nat.pow_succ]
        _   = 4 ^ k * (4 * (k + 1) ^ 2) := by rw [Nat.mul_assoc]
        _   ≤ 4 ^ k * (5 * k ^ 2) := Nat.mul_le_mul_left _ hdec
        _   = 5 * (4 ^ k * k ^ 2) := by rw [Nat.mul_left_comm]
        _   ≤ 5 * (11 * 5 ^ k) := Nat.mul_le_mul_left 5 ih
        _   = 11 * (5 ^ k * 5) := by rw [Nat.mul_left_comm, Nat.mul_comm 5 (5 ^ k)]
        _   = 11 * 5 ^ (k + 1) := by rw [Nat.pow_succ]
    · have hk8 : k = 8 := by omega
      subst hk8
      decide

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

private theorem k2_le_11_pow_54 : ∀ k : Nat, 4 ^ k * k ^ 2 ≤ 11 * 5 ^ k := by
  intro k
  by_cases h9 : 9 ≤ k
  · exact bound_k2_ge_9_54 k h9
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

-- ============================================================
-- Private three-band shell helpers
-- ============================================================

private theorem shell_three_band_enstrophy (E : Nat → Nat) (K1 K2 N : Nat)
    (h12 : K1 ≤ K2) :
    4 ^ N * sumN (fun k => k ^ 2 * E k) N ≤
      4 ^ N * (K1 ^ 2 * sumN E (K1 + 1)) +
      4 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * E k) (K1 + 1) (K2 + 1) N +
      11 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * E k) (K2 + 1) N := by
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
          have hk2 : 4 ^ k * k ^ 2 ≤ 4 * 6 ^ k := k2_le_4_pow_64 k
          calc
            4 ^ N * (k ^ 2 * E k)
                = 4 ^ (N - k) * ((4 ^ k * k ^ 2) * E k) := by rw [hsplit]; ac_rfl
            _   ≤ 4 ^ (N - k) * ((4 * 6 ^ k) * E k) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (E k) hk2)
            _   = 4 * (4 ^ (N - k) * 6 ^ k * E k) := by ac_rfl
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
      have hk2 : 4 ^ k * k ^ 2 ≤ 11 * 5 ^ k := k2_le_11_pow_54 k
      calc
        4 ^ N * (k ^ 2 * E k)
            = 4 ^ (N - k) * ((4 ^ k * k ^ 2) * E k) := by rw [hsplit]; ac_rfl
        _   ≤ 4 ^ (N - k) * ((11 * 5 ^ k) * E k) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (E k) hk2)
        _   = 11 * (4 ^ (N - k) * 5 ^ k * E k) := by ac_rfl
    · simp [ht]

private theorem shell_three_band_palinstrophy (E : Nat → Nat) (K1 K2 N : Nat)
    (h12 : K1 ≤ K2) :
    4 ^ N * sumN (fun k => k ^ 4 * E k) N ≤
      4 ^ N * (K1 ^ 4 * sumN E (K1 + 1)) +
      174 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * E k) (K1 + 1) (K2 + 1) N +
      1892 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * E k) (K2 + 1) N := by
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
          have hk4 : 4 ^ k * k ^ 4 ≤ 174 * 6 ^ k := k4_le_174_pow_64 k
          calc
            4 ^ N * (k ^ 4 * E k)
                = 4 ^ (N - k) * ((4 ^ k * k ^ 4) * E k) := by rw [hsplit]; ac_rfl
            _   ≤ 4 ^ (N - k) * ((174 * 6 ^ k) * E k) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (E k) hk4)
            _   = 174 * (4 ^ (N - k) * 6 ^ k * E k) := by ac_rfl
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
      calc
        4 ^ N * (k ^ 4 * E k)
            = 4 ^ (N - k) * ((4 ^ k * k ^ 4) * E k) := by rw [hsplit]; ac_rfl
        _   ≤ 4 ^ (N - k) * ((1892 * 5 ^ k) * E k) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (E k) hk4)
        _   = 1892 * (4 ^ (N - k) * 5 ^ k * E k) := by ac_rfl
    · simp [ht]

-- ============================================================
-- Public Theorems (6)
-- ============================================================

/-- Theorem 1: Exact 3D squared Euclidean vs ℓ^∞ norm equivalence:
    (max3 a b c)² ≤ a² + b² + c² ≤ 3 * (max3 a b c)². -/
theorem linf_sq_le_l2_sq_le_three_linf_sq (a b c : Nat) :
    (max3 a b c) ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 ∧
    a ^ 2 + b ^ 2 + c ^ 2 ≤ 3 * (max3 a b c) ^ 2 := by
  have ha : a ≤ max3 a b c := Nat.le_max_left a (max b c)
  have hb : b ≤ max3 a b c := Nat.le_trans (Nat.le_max_left b c) (Nat.le_max_right a (max b c))
  have hc : c ≤ max3 a b c := Nat.le_trans (Nat.le_max_right b c) (Nat.le_max_right a (max b c))
  constructor
  · have hcases : max3 a b c = a ∨ max3 a b c = b ∨ max3 a b c = c := by
      unfold max3
      by_cases h1 : max b c ≤ a
      · left; exact Nat.max_eq_left h1
      · right
        have hm : max a (max b c) = max b c := Nat.max_eq_right (Nat.le_of_not_le h1)
        by_cases h2 : c ≤ b
        · left; rw [hm]; exact Nat.max_eq_left h2
        · right; rw [hm]; exact Nat.max_eq_right (Nat.le_of_not_le h2)
    rcases hcases with h | h | h
    · rw [h]; omega
    · rw [h]; omega
    · rw [h]; omega
  · have ha2 : a ^ 2 ≤ (max3 a b c) ^ 2 := pow_mono ha
    have hb2 : b ^ 2 ≤ (max3 a b c) ^ 2 := pow_mono hb
    have hc2 : c ^ 2 ≤ (max3 a b c) ^ 2 := pow_mono hc
    omega

/-- Theorem 2: Exact 3D fourth-power Euclidean vs ℓ^∞ norm equivalence:
    (max3 a b c)⁴ ≤ (a² + b² + c²)² ≤ 9 * (max3 a b c)⁴. -/
theorem linf_pow4_le_l2_pow4_le_nine_linf_pow4 (a b c : Nat) :
    (max3 a b c) ^ 4 ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ∧
    (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 9 * (max3 a b c) ^ 4 := by
  have ⟨hlo, hhi⟩ := linf_sq_le_l2_sq_le_three_linf_sq a b c
  have hpow : ∀ x : Nat, (x ^ 2) ^ 2 = x ^ 4 := fun x => by
    rw [← Nat.pow_mul]
  constructor
  · have h1 := pow_mono (n := 2) hlo
    rwa [hpow] at h1
  · have h2 := pow_mono (n := 2) hhi
    rw [Nat.mul_pow, hpow] at h2
    exact h2

/-- Theorem 3: Bridged Euclidean L² enstrophy bound from ℓ^∞ shell energies under common
    denominator 4^N (factor 3× lifts 4 → 12 and 11 → 33). -/
theorem euclidean_enstrophy_from_linf_three_band (E : Nat → Nat) (Y_L2 K1 K2 N : Nat)
    (h12 : K1 ≤ K2)
    (hY : Y_L2 ≤ 3 * sumN (fun k => k ^ 2 * E k) N) :
    4 ^ N * Y_L2 ≤
      4 ^ N * (3 * K1 ^ 2 * sumN E (K1 + 1)) +
      12 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * E k) (K1 + 1) (K2 + 1) N +
      33 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * E k) (K2 + 1) N := by
  have hbase := shell_three_band_enstrophy E K1 K2 N h12
  calc
    4 ^ N * Y_L2
        ≤ 4 ^ N * (3 * sumN (fun k => k ^ 2 * E k) N) := Nat.mul_le_mul_left _ hY
    _   = 3 * (4 ^ N * sumN (fun k => k ^ 2 * E k) N) := by ac_rfl
    _   ≤ 3 * (4 ^ N * (K1 ^ 2 * sumN E (K1 + 1)) +
               4 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * E k) (K1 + 1) (K2 + 1) N +
               11 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * E k) (K2 + 1) N) :=
            Nat.mul_le_mul_left 3 hbase
    _   = 4 ^ N * (3 * K1 ^ 2 * sumN E (K1 + 1)) +
          12 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * E k) (K1 + 1) (K2 + 1) N +
          33 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * E k) (K2 + 1) N := by
            simp only [Nat.mul_add]
            have h1 : 3 * (4 ^ N * (K1 ^ 2 * sumN E (K1 + 1))) = 4 ^ N * (3 * K1 ^ 2 * sumN E (K1 + 1)) := by
              ac_rfl
            have h2 : 3 * (4 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * E k) (K1 + 1) (K2 + 1) N) =
                      12 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * E k) (K1 + 1) (K2 + 1) N := by
              rw [← Nat.mul_assoc]
            have h3 : 3 * (11 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * E k) (K2 + 1) N) =
                      33 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * E k) (K2 + 1) N := by
              rw [← Nat.mul_assoc]
            rw [h1, h2, h3]

/-- Theorem 4: Bridged Euclidean L² palinstrophy bound from ℓ^∞ shell energies under common
    denominator 4^N (factor 9× lifts 174 → 1566 and 1892 → 17028). -/
theorem euclidean_palinstrophy_from_linf_three_band (E : Nat → Nat) (P_L2 K1 K2 N : Nat)
    (h12 : K1 ≤ K2)
    (hP : P_L2 ≤ 9 * sumN (fun k => k ^ 4 * E k) N) :
    4 ^ N * P_L2 ≤
      4 ^ N * (9 * K1 ^ 4 * sumN E (K1 + 1)) +
      1566 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * E k) (K1 + 1) (K2 + 1) N +
      17028 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * E k) (K2 + 1) N := by
  have hbase := shell_three_band_palinstrophy E K1 K2 N h12
  calc
    4 ^ N * P_L2
        ≤ 4 ^ N * (9 * sumN (fun k => k ^ 4 * E k) N) := Nat.mul_le_mul_left _ hP
    _   = 9 * (4 ^ N * sumN (fun k => k ^ 4 * E k) N) := by ac_rfl
    _   ≤ 9 * (4 ^ N * (K1 ^ 4 * sumN E (K1 + 1)) +
               174 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * E k) (K1 + 1) (K2 + 1) N +
               1892 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * E k) (K2 + 1) N) :=
            Nat.mul_le_mul_left 9 hbase
    _   = 4 ^ N * (9 * K1 ^ 4 * sumN E (K1 + 1)) +
          1566 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * E k) (K1 + 1) (K2 + 1) N +
          17028 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * E k) (K2 + 1) N := by
            simp only [Nat.mul_add]
            have h1 : 9 * (4 ^ N * (K1 ^ 4 * sumN E (K1 + 1))) = 4 ^ N * (9 * K1 ^ 4 * sumN E (K1 + 1)) := by
              ac_rfl
            have h2 : 9 * (174 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * E k) (K1 + 1) (K2 + 1) N) =
                      1566 * sumBand (fun k => 4 ^ (N - k) * 6 ^ k * E k) (K1 + 1) (K2 + 1) N := by
              rw [← Nat.mul_assoc]
            have h3 : 9 * (1892 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * E k) (K2 + 1) N) =
                      17028 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * E k) (K2 + 1) N := by
              rw [← Nat.mul_assoc]
            rw [h1, h2, h3]

/-- Theorem 5: Direct spherical-shell Euclidean three-band closure for both enstrophy Y_L2
    and palinstrophy P_L2 without the 3×/9× ℓ^∞ anisotropy inflation factor. -/
theorem direct_euclidean_shell_three_band_closure (E_euc : Nat → Nat)
    (Y_L2 P_L2 K1 K2 N : Nat)
    (h12 : K1 ≤ K2)
    (hY : Y_L2 ≤ sumN (fun r => r ^ 2 * E_euc r) N)
    (hP : P_L2 ≤ sumN (fun r => r ^ 4 * E_euc r) N) :
    (4 ^ N * Y_L2 ≤
      4 ^ N * (K1 ^ 2 * sumN E_euc (K1 + 1)) +
      4 * sumBand (fun r => 4 ^ (N - r) * 6 ^ r * E_euc r) (K1 + 1) (K2 + 1) N +
      11 * sumTail (fun r => 4 ^ (N - r) * 5 ^ r * E_euc r) (K2 + 1) N) ∧
    (4 ^ N * P_L2 ≤
      4 ^ N * (K1 ^ 4 * sumN E_euc (K1 + 1)) +
      174 * sumBand (fun r => 4 ^ (N - r) * 6 ^ r * E_euc r) (K1 + 1) (K2 + 1) N +
      1892 * sumTail (fun r => 4 ^ (N - r) * 5 ^ r * E_euc r) (K2 + 1) N) :=
  ⟨Nat.le_trans (Nat.mul_le_mul_left (4 ^ N) hY) (shell_three_band_enstrophy E_euc K1 K2 N h12),
   Nat.le_trans (Nat.mul_le_mul_left (4 ^ N) hP) (shell_three_band_palinstrophy E_euc K1 K2 N h12)⟩

/-- Theorem 6: Decide-certified diagonal sharpness witnesses at (7, 7, 7), exact bridge
    prefactors, and preserved Tier-2 vs Tier-1 crossover thresholds. -/
theorem euclidean_bridge_witnesses_certified :
    (3 * 7 ^ 2 = 7 ^ 2 + 7 ^ 2 + 7 ^ 2 ∧ 9 * 7 ^ 4 = (7 ^ 2 + 7 ^ 2 + 7 ^ 2) ^ 2) ∧
    (3 * 4 = 12 ∧ 3 * 11 = 33 ∧ 9 * 174 = 1566 ∧ 9 * 1892 = 17028) ∧
    (12 * 6 ^ 5 < 33 * 5 ^ 5 ∧ 33 * 5 ^ 6 ≤ 12 * 6 ^ 6) ∧
    (1566 * 6 ^ 13 < 17028 * 5 ^ 13 ∧ 17028 * 5 ^ 14 ≤ 1566 * 6 ^ 14) := by
  decide

end NSForcedT3.StageAB41

#print axioms NSForcedT3.StageAB41.linf_sq_le_l2_sq_le_three_linf_sq
#print axioms NSForcedT3.StageAB41.linf_pow4_le_l2_pow4_le_nine_linf_pow4
#print axioms NSForcedT3.StageAB41.euclidean_enstrophy_from_linf_three_band
#print axioms NSForcedT3.StageAB41.euclidean_palinstrophy_from_linf_three_band
#print axioms NSForcedT3.StageAB41.direct_euclidean_shell_three_band_closure
#print axioms NSForcedT3.StageAB41.euclidean_bridge_witnesses_certified
