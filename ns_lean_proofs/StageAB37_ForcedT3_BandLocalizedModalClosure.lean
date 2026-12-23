/-
Stage AB-37: Forced T^3 Band-Localized Modal-to-Enstrophy & Modal-to-Palinstrophy Closure
Pure Lean 4.36.0 Core.
Zero Mathlib, zero imports, 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, no Classical.choice.

Mathematical goal:
Refine Stage AB-36's global modal-to-enstrophy (6264) and modal-to-palinstrophy (936468)
bounds by splitting the spectrum into a low-mode core (0 ≤ k ≤ K) and a high-mode tail
(K < k < N), and establish dramatically sharper asymptotic tail constants for k ≥ 37
using Stage AB-35's tighter shell multiplicity E(k) ≤ 30 · k^2 · m(k):

- Sharp (3/2)^k tail absorption for k ≥ 37 (note k^4 ≤ (3/2)^k already holds for k ≥ 36;
  k = 35 is the last failure):
  * k^4 / (3/2)^k ≤ 1     for all k ≥ 37  (exact threshold k ≥ 36; 35^4 / 1.5^35 > 1)
  * k^6 / (3/2)^k ≤ 784   for all k ≥ 37  (exact sharp ceiling at k = 37: 37^6 / 1.5^37 ≈ 783.13)
- Two-band core + modal tail closure (for any cutoff K ≤ N with E k ≤ 36 · k^2 · m k for k > K):
  * Enstrophy Y:    core K^2 · E_core + 6264 · G_tail
  * Palinstrophy P: core K^4 · E_core + 936468 · G_tail
- Far-tail k ≥ 37 closure with Stage AB-35's asymptotic shell multiplicity 30 · k^2:
  * Enstrophy Y:    30 · G_tail37     (208.8× sharper than 6264)
  * Palinstrophy P: 23520 · G_tail37  (39.8× sharper than 936468; 30 · 784 = 23520)
-/

namespace NSForcedT3.StageAB37

/-- Finite sum ∑_{i=0}^{M-1} f i over Nat. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN f n + f n

/-- Finite tail sum ∑_{i=start}^{N-1} f i over Nat (0 when N ≤ start). -/
def sumTail (f : Nat → Nat) (start N : Nat) : Nat :=
  sumN (fun k => if start ≤ k then f k else 0) N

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

private theorem sumN_split_cutoff (f : Nat → Nat) (K N : Nat) :
    sumN f N =
      sumN (fun k => if k ≤ K then f k else 0) N + sumTail f (K + 1) N := by
  unfold sumTail
  rw [← sumN_add]
  apply Nat.le_antisymm
  · apply sumN_le_sumN; intro k _
    by_cases h : k ≤ K
    · have hnot : ¬ (K + 1 ≤ k) := by omega
      simp [h, hnot]
    · have hge : K + 1 ≤ k := by omega
      simp [h, hge]
  · apply sumN_le_sumN; intro k _
    by_cases h : k ≤ K
    · have hnot : ¬ (K + 1 ≤ k) := by omega
      simp [h, hnot]
    · have hge : K + 1 ≤ k := by omega
      simp [h, hge]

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
          split
          · exact Nat.le_refl _
          · exact Nat.zero_le _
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

/-- Decay step for k^4: for all k ≥ 10, 2 * (k + 1)^4 ≤ 3 * k^4. -/
private theorem decay_step_k4 {k : Nat} (hk : 10 ≤ k) :
    2 * (k + 1) ^ 4 ≤ 3 * k ^ 4 := by
  have h : ∃ t, k = t + 10 := ⟨k - 10, by omega⟩
  rcases h with ⟨t, rfl⟩
  have h11 : t + 10 + 1 = t + 11 := by omega
  rw [h11, add_pow4 t 11, add_pow4 t 10]
  omega

/-- Decay step for k^6: for all k ≥ 15, 2 * (k + 1)^6 ≤ 3 * k^6. -/
private theorem decay_step_k6 {k : Nat} (hk : 15 ≤ k) :
    2 * (k + 1) ^ 6 ≤ 3 * k ^ 6 := by
  have h : ∃ t, k = t + 15 := ⟨k - 15, by omega⟩
  rcases h with ⟨t, rfl⟩
  have h16 : t + 15 + 1 = t + 16 := by omega
  rw [h16, add_pow6 t 16, add_pow6 t 15]
  omega

private theorem bound_k4_ge_10 : ∀ k : Nat, 10 ≤ k → 2 ^ k * k ^ 4 ≤ 174 * 3 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases h10 : 10 ≤ k
    · have ih := bound_k4_ge_10 k h10
      have hdec := decay_step_k4 h10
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

private theorem bound_k6_ge_15 : ∀ k : Nat, 15 ≤ k → 2 ^ k * k ^ 6 ≤ 26013 * 3 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases h15 : 15 ≤ k
    · have ih := bound_k6_ge_15 k h15
      have hdec := decay_step_k6 h15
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
  · exact bound_k4_ge_10 k h10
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
  · exact bound_k6_ge_15 k h15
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

/-- Theorem 1: Sharp far-tail bound k^4 ≤ (3/2)^k for all k ≥ 37, cleared of denominators.
    (Note: the exact threshold is k ≥ 36; k = 35 is the last failure. We state k ≥ 37
    to align with Stage AB-35's asymptotic shell multiplicity bound 30 * k^2.) -/
theorem k4_tail37_le_pow_32 : ∀ k : Nat, 37 ≤ k → 2 ^ k * k ^ 4 ≤ 3 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases h37 : 37 ≤ k
    · have ih := k4_tail37_le_pow_32 k h37
      have hdec := decay_step_k4 (by omega : 10 ≤ k)
      calc
        2 ^ (k + 1) * (k + 1) ^ 4
            = 2 ^ k * 2 * (k + 1) ^ 4 := by rw [Nat.pow_succ]
        _   = 2 ^ k * (2 * (k + 1) ^ 4) := by rw [Nat.mul_assoc]
        _   ≤ 2 ^ k * (3 * k ^ 4) := Nat.mul_le_mul_left _ hdec
        _   = 3 * (2 ^ k * k ^ 4) := by rw [Nat.mul_left_comm]
        _   ≤ 3 * 3 ^ k := Nat.mul_le_mul_left 3 ih
        _   = 3 ^ k * 3 := Nat.mul_comm 3 (3 ^ k)
        _   = 3 ^ (k + 1) := by rw [Nat.pow_succ]
    · have hk36 : k = 36 := by omega
      subst hk36
      decide

/-- Theorem 2: Exact sharp far-tail bound k^6 / (3/2)^k ≤ 784 for all k ≥ 37,
    cleared of denominators. Attained at k = 37 (37^6 / 1.5^37 ≈ 783.13;
    783 * 3^37 < 2^37 * 37^6 ≤ 784 * 3^37). -/
theorem k6_tail37_le_784_pow_32 : ∀ k : Nat, 37 ≤ k → 2 ^ k * k ^ 6 ≤ 784 * 3 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases h37 : 37 ≤ k
    · have ih := k6_tail37_le_784_pow_32 k h37
      have hdec := decay_step_k6 (by omega : 15 ≤ k)
      calc
        2 ^ (k + 1) * (k + 1) ^ 6
            = 2 ^ k * 2 * (k + 1) ^ 6 := by rw [Nat.pow_succ]
        _   = 2 ^ k * (2 * (k + 1) ^ 6) := by rw [Nat.mul_assoc]
        _   ≤ 2 ^ k * (3 * k ^ 6) := Nat.mul_le_mul_left _ hdec
        _   = 3 * (2 ^ k * k ^ 6) := by rw [Nat.mul_left_comm]
        _   ≤ 3 * (784 * 3 ^ k) := Nat.mul_le_mul_left 3 ih
        _   = 784 * (3 ^ k * 3) := by rw [Nat.mul_left_comm, Nat.mul_comm 3 (3 ^ k)]
        _   = 784 * 3 ^ (k + 1) := by rw [Nat.pow_succ]
    · have hk36 : k = 36 := by omega
      subst hk36
      decide

/-- Theorem 3: Two-band core-plus-modal enstrophy bound for any cutoff K ≤ N.
    Separates core modes 0 ≤ k ≤ K (bounded by K^2 * sumN E (K + 1)) from
    tail modes K + 1 ≤ k < N (bounded by 6264 * G_tail). -/
theorem two_band_core_plus_modal_enstrophy_bound (m E : Nat → Nat) (K N : Nat)
    (_hKN : K ≤ N)
    (hE : ∀ k, K < k → E k ≤ 36 * k ^ 2 * m k) :
    2 ^ N * sumN (fun k => k ^ 2 * E k) N ≤
      2 ^ N * (K ^ 2 * sumN E (K + 1)) +
      6264 * sumTail (fun k => 2 ^ (N - k) * 3 ^ k * m k) (K + 1) N := by
  rw [sumN_split_cutoff (fun k => k ^ 2 * E k) K N, Nat.mul_add]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    have hpt :
        sumN (fun k => if k ≤ K then k ^ 2 * E k else 0) N ≤
        sumN (fun k => if k ≤ K then K ^ 2 * E k else 0) N := by
      apply sumN_le_sumN; intro k _
      by_cases hk : k ≤ K
      · simp only [hk, ↓reduceIte]
        exact Nat.mul_le_mul_right (E k) (pow_mono hk)
      · simp [hk]
    have hcore := sumN_core_le_sumN_succ (fun k => K ^ 2 * E k) K N
    rw [← sumN_mul_left (K ^ 2) E (K + 1)] at hcore
    exact Nat.le_trans hpt hcore
  · unfold sumTail
    rw [sumN_mul_left, sumN_mul_left]
    apply sumN_le_sumN
    intro k hkN
    by_cases hgt : K + 1 ≤ k
    · simp only [hgt, ↓reduceIte]
      have hle : k ≤ N := Nat.le_of_lt hkN
      have hsplit : 2 ^ N = 2 ^ (N - k) * 2 ^ k := pow_split hle
      have hk4 : 2 ^ k * k ^ 4 ≤ 174 * 3 ^ k := k4_le_174_pow_32 k
      have hk22 : k ^ 2 * k ^ 2 = k ^ 4 := by
        have : (4 : Nat) = 2 + 2 := rfl
        rw [this, Nat.pow_add]
      calc
        2 ^ N * (k ^ 2 * E k)
            ≤ 2 ^ N * (k ^ 2 * (36 * k ^ 2 * m k)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hE k (by omega)))
        _   = 2 ^ (N - k) * (2 ^ k * (36 * (k ^ 2 * k ^ 2) * m k)) := by
                rw [hsplit]; ac_rfl
        _   = 2 ^ (N - k) * (36 * (2 ^ k * k ^ 4) * m k) := by
                rw [hk22]; ac_rfl
        _   ≤ 2 ^ (N - k) * (36 * (174 * 3 ^ k) * m k) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 36 hk4))
        _   = 6264 * (2 ^ (N - k) * 3 ^ k * m k) := by
                have hconst : (36 : Nat) * 174 = 6264 := rfl
                rw [← Nat.mul_assoc 36 174 (3 ^ k), hconst]
                ac_rfl
    · simp [hgt]

/-- Theorem 4: Two-band core-plus-modal palinstrophy bound for any cutoff K ≤ N.
    Separates core modes 0 ≤ k ≤ K (bounded by K^4 * sumN E (K + 1)) from
    tail modes K + 1 ≤ k < N (bounded by 936468 * G_tail). -/
theorem two_band_core_plus_modal_palinstrophy_bound (m E : Nat → Nat) (K N : Nat)
    (_hKN : K ≤ N)
    (hE : ∀ k, K < k → E k ≤ 36 * k ^ 2 * m k) :
    2 ^ N * sumN (fun k => k ^ 4 * E k) N ≤
      2 ^ N * (K ^ 4 * sumN E (K + 1)) +
      936468 * sumTail (fun k => 2 ^ (N - k) * 3 ^ k * m k) (K + 1) N := by
  rw [sumN_split_cutoff (fun k => k ^ 4 * E k) K N, Nat.mul_add]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    have hpt :
        sumN (fun k => if k ≤ K then k ^ 4 * E k else 0) N ≤
        sumN (fun k => if k ≤ K then K ^ 4 * E k else 0) N := by
      apply sumN_le_sumN; intro k _
      by_cases hk : k ≤ K
      · simp only [hk, ↓reduceIte]
        exact Nat.mul_le_mul_right (E k) (pow_mono hk)
      · simp [hk]
    have hcore := sumN_core_le_sumN_succ (fun k => K ^ 4 * E k) K N
    rw [← sumN_mul_left (K ^ 4) E (K + 1)] at hcore
    exact Nat.le_trans hpt hcore
  · unfold sumTail
    rw [sumN_mul_left, sumN_mul_left]
    apply sumN_le_sumN
    intro k hkN
    by_cases hgt : K + 1 ≤ k
    · simp only [hgt, ↓reduceIte]
      have hle : k ≤ N := Nat.le_of_lt hkN
      have hsplit : 2 ^ N = 2 ^ (N - k) * 2 ^ k := pow_split hle
      have hk6 : 2 ^ k * k ^ 6 ≤ 26013 * 3 ^ k := k6_le_26013_pow_32 k
      have hk42 : k ^ 4 * k ^ 2 = k ^ 6 := by
        have : (6 : Nat) = 4 + 2 := rfl
        rw [this, Nat.pow_add]
      calc
        2 ^ N * (k ^ 4 * E k)
            ≤ 2 ^ N * (k ^ 4 * (36 * k ^ 2 * m k)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hE k (by omega)))
        _   = 2 ^ (N - k) * (2 ^ k * (36 * (k ^ 4 * k ^ 2) * m k)) := by
                rw [hsplit]; ac_rfl
        _   = 2 ^ (N - k) * (36 * (2 ^ k * k ^ 6) * m k) := by
                rw [hk42]; ac_rfl
        _   ≤ 2 ^ (N - k) * (36 * (26013 * 3 ^ k) * m k) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 36 hk6))
        _   = 936468 * (2 ^ (N - k) * 3 ^ k * m k) := by
                have hconst : (36 : Nat) * 26013 = 936468 := rfl
                rw [← Nat.mul_assoc 36 26013 (3 ^ k), hconst]
                ac_rfl
    · simp [hgt]

/-- Theorem 5: Sharp far-tail k ≥ 37 enstrophy and palinstrophy bounds under
    Stage AB-35's tighter asymptotic shell multiplicity E k ≤ 30 * k^2 * m k.
    Improves the global constants from 6264 → 30 (208.8×) and 936468 → 23520 (39.8×). -/
theorem far_tail37_tight_enstrophy_palinstrophy_bound (m E : Nat → Nat) (N : Nat)
    (hE : ∀ k, 37 ≤ k → E k ≤ 30 * k ^ 2 * m k) :
    2 ^ N * sumTail (fun k => k ^ 2 * E k) 37 N ≤
      30 * sumTail (fun k => 2 ^ (N - k) * 3 ^ k * m k) 37 N ∧
    2 ^ N * sumTail (fun k => k ^ 4 * E k) 37 N ≤
      23520 * sumTail (fun k => 2 ^ (N - k) * 3 ^ k * m k) 37 N := by
  constructor
  · unfold sumTail
    rw [sumN_mul_left, sumN_mul_left]
    apply sumN_le_sumN
    intro k hkN
    by_cases h37 : 37 ≤ k
    · simp only [h37, ↓reduceIte]
      have hle : k ≤ N := Nat.le_of_lt hkN
      have hsplit : 2 ^ N = 2 ^ (N - k) * 2 ^ k := pow_split hle
      have hk4 : 2 ^ k * k ^ 4 ≤ 3 ^ k := k4_tail37_le_pow_32 k h37
      have hk22 : k ^ 2 * k ^ 2 = k ^ 4 := by
        have : (4 : Nat) = 2 + 2 := rfl
        rw [this, Nat.pow_add]
      calc
        2 ^ N * (k ^ 2 * E k)
            ≤ 2 ^ N * (k ^ 2 * (30 * k ^ 2 * m k)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hE k h37))
        _   = 2 ^ (N - k) * (2 ^ k * (30 * (k ^ 2 * k ^ 2) * m k)) := by
                rw [hsplit]; ac_rfl
        _   = 2 ^ (N - k) * (30 * (2 ^ k * k ^ 4) * m k) := by
                rw [hk22]; ac_rfl
        _   ≤ 2 ^ (N - k) * (30 * 3 ^ k * m k) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 30 hk4))
        _   = 30 * (2 ^ (N - k) * 3 ^ k * m k) := by ac_rfl
    · simp [h37]
  · unfold sumTail
    rw [sumN_mul_left, sumN_mul_left]
    apply sumN_le_sumN
    intro k hkN
    by_cases h37 : 37 ≤ k
    · simp only [h37, ↓reduceIte]
      have hle : k ≤ N := Nat.le_of_lt hkN
      have hsplit : 2 ^ N = 2 ^ (N - k) * 2 ^ k := pow_split hle
      have hk6 : 2 ^ k * k ^ 6 ≤ 784 * 3 ^ k := k6_tail37_le_784_pow_32 k h37
      have hk42 : k ^ 4 * k ^ 2 = k ^ 6 := by
        have : (6 : Nat) = 4 + 2 := rfl
        rw [this, Nat.pow_add]
      calc
        2 ^ N * (k ^ 4 * E k)
            ≤ 2 ^ N * (k ^ 4 * (30 * k ^ 2 * m k)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hE k h37))
        _   = 2 ^ (N - k) * (2 ^ k * (30 * (k ^ 4 * k ^ 2) * m k)) := by
                rw [hsplit]; ac_rfl
        _   = 2 ^ (N - k) * (30 * (2 ^ k * k ^ 6) * m k) := by
                rw [hk42]; ac_rfl
        _   ≤ 2 ^ (N - k) * (30 * (784 * 3 ^ k) * m k) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 30 hk6))
        _   = 23520 * (2 ^ (N - k) * 3 ^ k * m k) := by
                have hconst : (30 : Nat) * 784 = 23520 := rfl
                rw [← Nat.mul_assoc 30 784 (3 ^ k), hconst]
                ac_rfl
    · simp [h37]

/-- Theorem 6: Decide-certified sharpness witnesses for k^4 tail threshold (35 fails, 36/37 pass),
    k^6 tail ceiling at k = 37 (783 fails, 784 passes), and exact improvement ratios
    (30 * 208 < 6264 < 30 * 209 and 23520 * 39 < 936468 < 23520 * 40). -/
theorem band_localized_closure_witnesses_certified :
    3 ^ 35 < 2 ^ 35 * 35 ^ 4 ∧
    2 ^ 36 * 36 ^ 4 ≤ 3 ^ 36 ∧
    2 ^ 37 * 37 ^ 4 ≤ 3 ^ 37 ∧
    783 * 3 ^ 37 < 2 ^ 37 * 37 ^ 6 ∧
    2 ^ 37 * 37 ^ 6 ≤ 784 * 3 ^ 37 ∧
    30 * 784 = 23520 ∧
    30 * 208 < 6264 ∧
    6264 < 30 * 209 ∧
    23520 * 39 < 936468 ∧
    936468 < 23520 * 40 := by
  decide

end NSForcedT3.StageAB37

#print axioms NSForcedT3.StageAB37.k4_tail37_le_pow_32
#print axioms NSForcedT3.StageAB37.k6_tail37_le_784_pow_32
#print axioms NSForcedT3.StageAB37.two_band_core_plus_modal_enstrophy_bound
#print axioms NSForcedT3.StageAB37.two_band_core_plus_modal_palinstrophy_bound
#print axioms NSForcedT3.StageAB37.far_tail37_tight_enstrophy_palinstrophy_bound
#print axioms NSForcedT3.StageAB37.band_localized_closure_witnesses_certified
