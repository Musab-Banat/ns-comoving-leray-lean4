/-
Stage AB-38: Forced T^3 Tier-2 Band-Localized Modal-to-Enstrophy & Modal-to-Palinstrophy Closure
Pure Lean 4.36.0 Core.
Zero Mathlib, zero imports, 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, no Classical.choice.

Mathematical goal:
Establish Tier-2 (rational base b = 5/4) global and band-localized modal-to-enstrophy
and modal-to-palinstrophy closure bounds, and dramatically sharper far-tail bounds
for k ≥ 37 using Stage AB-35's tighter shell multiplicity E(k) ≤ 30 · k^2 · m(k):

- Global sharp (5/4)^k absorption:
  * k^4 / (5/4)^k ≤ 1892      for all k ≥ 0  (max ≈ 1891.079498 at k = 18; 36 · 1892 = 68112)
  * k^6 / (5/4)^k ≤ 936726    for all k ≥ 0  (max ≈ 936725.264400 at k = 27; 36 · 936726 = 33722136)
- Far-tail k ≥ 37 sharp (5/4)^k absorption:
  * k^4 / (5/4)^k ≤ 487       for all k ≥ 37 (attained at k = 37: ≈ 486.560014; 30 · 487 = 14610)
  * k^6 / (5/4)^k ≤ 666101    for all k ≥ 37 (attained at k = 37: ≈ 666100.658666; 30 · 666101 = 19983030)
- Two-band core + modal tail closure (for any cutoff K ≤ N with E k ≤ 36 · k^2 · m k for k > K):
  * Enstrophy Y:    core K^2 · E_core + 68112 · G_tail
  * Palinstrophy P: core K^4 · E_core + 33722136 · G_tail
- Far-tail k ≥ 37 closure with Stage AB-35's asymptotic shell multiplicity 30 · k^2:
  * Enstrophy Y:    14610 · G_tail37     (4.66× sharper than 68112)
  * Palinstrophy P: 19983030 · G_tail37  (1.69× sharper than 33722136)
-/

namespace NSForcedT3.StageAB38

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

/-- Decay step for k^4 under base 5/4: for all k ≥ 18, 4 * (k + 1)^4 ≤ 5 * k^4. -/
private theorem decay_step_k4_54 {k : Nat} (hk : 18 ≤ k) :
    4 * (k + 1) ^ 4 ≤ 5 * k ^ 4 := by
  have h : ∃ t, k = t + 18 := ⟨k - 18, by omega⟩
  rcases h with ⟨t, rfl⟩
  have h19 : t + 18 + 1 = t + 19 := by omega
  rw [h19, add_pow4 t 19, add_pow4 t 18]
  omega

/-- Decay step for k^6 under base 5/4: for all k ≥ 27, 4 * (k + 1)^6 ≤ 5 * k^6. -/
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

/-- Theorem 1: Global sharp Tier-2 bound k^4 / (5/4)^k ≤ 1892 for all k : Nat,
    cleared of denominators. Attained at k = 18 (18^4 / 1.25^18 ≈ 1891.079498). -/
theorem k4_le_1892_pow_54 : ∀ k : Nat, 4 ^ k * k ^ 4 ≤ 1892 * 5 ^ k := by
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

/-- Theorem 2: Global sharp Tier-2 bound k^6 / (5/4)^k ≤ 936726 for all k : Nat,
    cleared of denominators. Attained at k = 27 (27^6 / 1.25^27 ≈ 936725.264400). -/
theorem k6_le_936726_pow_54 : ∀ k : Nat, 4 ^ k * k ^ 6 ≤ 936726 * 5 ^ k := by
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

/-- Sharp far-tail Tier-2 bound k^4 / (5/4)^k ≤ 487 for all k ≥ 37,
    cleared of denominators. Attained at k = 37 (37^4 / 1.25^37 ≈ 486.560014). -/
private theorem k4_tail37_le_487_pow_54 : ∀ k : Nat, 37 ≤ k → 4 ^ k * k ^ 4 ≤ 487 * 5 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases h37 : 37 ≤ k
    · have ih := k4_tail37_le_487_pow_54 k h37
      have hdec := decay_step_k4_54 (by omega : 18 ≤ k)
      calc
        4 ^ (k + 1) * (k + 1) ^ 4
            = 4 ^ k * 4 * (k + 1) ^ 4 := by rw [Nat.pow_succ]
        _   = 4 ^ k * (4 * (k + 1) ^ 4) := by rw [Nat.mul_assoc]
        _   ≤ 4 ^ k * (5 * k ^ 4) := Nat.mul_le_mul_left _ hdec
        _   = 5 * (4 ^ k * k ^ 4) := by rw [Nat.mul_left_comm]
        _   ≤ 5 * (487 * 5 ^ k) := Nat.mul_le_mul_left 5 ih
        _   = 487 * (5 ^ k * 5) := by rw [Nat.mul_left_comm, Nat.mul_comm 5 (5 ^ k)]
        _   = 487 * 5 ^ (k + 1) := by rw [Nat.pow_succ]
    · have hk36 : k = 36 := by omega
      subst hk36
      decide

/-- Sharp far-tail Tier-2 bound k^6 / (5/4)^k ≤ 666101 for all k ≥ 37,
    cleared of denominators. Attained at k = 37 (37^6 / 1.25^37 ≈ 666100.658666). -/
private theorem k6_tail37_le_666101_pow_54 : ∀ k : Nat, 37 ≤ k → 4 ^ k * k ^ 6 ≤ 666101 * 5 ^ k
  | 0, hk => by omega
  | k + 1, hk => by
    by_cases h37 : 37 ≤ k
    · have ih := k6_tail37_le_666101_pow_54 k h37
      have hdec := decay_step_k6_54 (by omega : 27 ≤ k)
      calc
        4 ^ (k + 1) * (k + 1) ^ 6
            = 4 ^ k * 4 * (k + 1) ^ 6 := by rw [Nat.pow_succ]
        _   = 4 ^ k * (4 * (k + 1) ^ 6) := by rw [Nat.mul_assoc]
        _   ≤ 4 ^ k * (5 * k ^ 6) := Nat.mul_le_mul_left _ hdec
        _   = 5 * (4 ^ k * k ^ 6) := by rw [Nat.mul_left_comm]
        _   ≤ 5 * (666101 * 5 ^ k) := Nat.mul_le_mul_left 5 ih
        _   = 666101 * (5 ^ k * 5) := by rw [Nat.mul_left_comm, Nat.mul_comm 5 (5 ^ k)]
        _   = 666101 * 5 ^ (k + 1) := by rw [Nat.pow_succ]
    · have hk36 : k = 36 := by omega
      subst hk36
      decide

/-- Theorem 3: Two-band Tier-2 (b = 5/4) enstrophy bound for any cutoff K ≤ N.
    Separates core modes 0 ≤ k ≤ K (bounded by K^2 * sumN E (K + 1)) from
    tail modes K + 1 ≤ k < N (bounded by 68112 * G_tail; 36 * 1892 = 68112). -/
theorem two_band_tier2_enstrophy_bound (m E : Nat → Nat) (K N : Nat)
    (_hKN : K ≤ N)
    (hE : ∀ k, K < k → E k ≤ 36 * k ^ 2 * m k) :
    4 ^ N * sumN (fun k => k ^ 2 * E k) N ≤
      4 ^ N * (K ^ 2 * sumN E (K + 1)) +
      68112 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * m k) (K + 1) N := by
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
    · simp [hgt]

/-- Theorem 4: Two-band Tier-2 (b = 5/4) palinstrophy bound for any cutoff K ≤ N.
    Separates core modes 0 ≤ k ≤ K (bounded by K^4 * sumN E (K + 1)) from
    tail modes K + 1 ≤ k < N (bounded by 33722136 * G_tail; 36 * 936726 = 33722136). -/
theorem two_band_tier2_palinstrophy_bound (m E : Nat → Nat) (K N : Nat)
    (_hKN : K ≤ N)
    (hE : ∀ k, K < k → E k ≤ 36 * k ^ 2 * m k) :
    4 ^ N * sumN (fun k => k ^ 4 * E k) N ≤
      4 ^ N * (K ^ 4 * sumN E (K + 1)) +
      33722136 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * m k) (K + 1) N := by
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
    · simp [hgt]

/-- Theorem 5: Sharp far-tail k ≥ 37 Tier-2 enstrophy and palinstrophy bounds under
    Stage AB-35's tighter asymptotic shell multiplicity E k ≤ 30 * k^2 * m k.
    Improves global Tier-2 constants from 68112 → 14610 (4.66×) and 33722136 → 19983030 (1.69×). -/
theorem far_tail37_tier2_tight_enstrophy_palinstrophy_bound (m E : Nat → Nat) (N : Nat)
    (hE : ∀ k, 37 ≤ k → E k ≤ 30 * k ^ 2 * m k) :
    4 ^ N * sumTail (fun k => k ^ 2 * E k) 37 N ≤
      14610 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * m k) 37 N ∧
    4 ^ N * sumTail (fun k => k ^ 4 * E k) 37 N ≤
      19983030 * sumTail (fun k => 4 ^ (N - k) * 5 ^ k * m k) 37 N := by
  constructor
  · unfold sumTail
    rw [sumN_mul_left, sumN_mul_left]
    apply sumN_le_sumN
    intro k hkN
    by_cases h37 : 37 ≤ k
    · simp only [h37, ↓reduceIte]
      have hle : k ≤ N := Nat.le_of_lt hkN
      have hsplit : 4 ^ N = 4 ^ (N - k) * 4 ^ k := pow_split hle
      have hk4 : 4 ^ k * k ^ 4 ≤ 487 * 5 ^ k := k4_tail37_le_487_pow_54 k h37
      have hk22 : k ^ 2 * k ^ 2 = k ^ 4 := by
        have : (4 : Nat) = 2 + 2 := rfl
        rw [this, Nat.pow_add]
      calc
        4 ^ N * (k ^ 2 * E k)
            ≤ 4 ^ N * (k ^ 2 * (30 * k ^ 2 * m k)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hE k h37))
        _   = 4 ^ (N - k) * (4 ^ k * (30 * (k ^ 2 * k ^ 2) * m k)) := by
                rw [hsplit]; ac_rfl
        _   = 4 ^ (N - k) * (30 * (4 ^ k * k ^ 4) * m k) := by
                rw [hk22]; ac_rfl
        _   ≤ 4 ^ (N - k) * (30 * (487 * 5 ^ k) * m k) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 30 hk4))
        _   = 14610 * (4 ^ (N - k) * 5 ^ k * m k) := by
                have hconst : (30 : Nat) * 487 = 14610 := rfl
                rw [← Nat.mul_assoc 30 487 (5 ^ k), hconst]
                ac_rfl
    · simp [h37]
  · unfold sumTail
    rw [sumN_mul_left, sumN_mul_left]
    apply sumN_le_sumN
    intro k hkN
    by_cases h37 : 37 ≤ k
    · simp only [h37, ↓reduceIte]
      have hle : k ≤ N := Nat.le_of_lt hkN
      have hsplit : 4 ^ N = 4 ^ (N - k) * 4 ^ k := pow_split hle
      have hk6 : 4 ^ k * k ^ 6 ≤ 666101 * 5 ^ k := k6_tail37_le_666101_pow_54 k h37
      have hk42 : k ^ 4 * k ^ 2 = k ^ 6 := by
        have : (6 : Nat) = 4 + 2 := rfl
        rw [this, Nat.pow_add]
      calc
        4 ^ N * (k ^ 4 * E k)
            ≤ 4 ^ N * (k ^ 4 * (30 * k ^ 2 * m k)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hE k h37))
        _   = 4 ^ (N - k) * (4 ^ k * (30 * (k ^ 4 * k ^ 2) * m k)) := by
                rw [hsplit]; ac_rfl
        _   = 4 ^ (N - k) * (30 * (4 ^ k * k ^ 6) * m k) := by
                rw [hk42]; ac_rfl
        _   ≤ 4 ^ (N - k) * (30 * (666101 * 5 ^ k) * m k) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 30 hk6))
        _   = 19983030 * (4 ^ (N - k) * 5 ^ k * m k) := by
                have hconst : (30 : Nat) * 666101 = 19983030 := rfl
                rw [← Nat.mul_assoc 30 666101 (5 ^ k), hconst]
                ac_rfl
    · simp [h37]

/-- Theorem 6: Decide-certified sharpness witnesses for Tier-2 (b = 5/4) global peaks
    (k = 18 for k^4, k = 27 for k^6), far-tail ceilings at k = 37, and exact constant products. -/
theorem tier2_band_closure_witnesses_certified :
    1891 * 5 ^ 18 < 4 ^ 18 * 18 ^ 4 ∧
    4 ^ 18 * 18 ^ 4 ≤ 1892 * 5 ^ 18 ∧
    936725 * 5 ^ 27 < 4 ^ 27 * 27 ^ 6 ∧
    4 ^ 27 * 27 ^ 6 ≤ 936726 * 5 ^ 27 ∧
    486 * 5 ^ 37 < 4 ^ 37 * 37 ^ 4 ∧
    4 ^ 37 * 37 ^ 4 ≤ 487 * 5 ^ 37 ∧
    666100 * 5 ^ 37 < 4 ^ 37 * 37 ^ 6 ∧
    4 ^ 37 * 37 ^ 6 ≤ 666101 * 5 ^ 37 ∧
    36 * 1892 = 68112 ∧
    36 * 936726 = 33722136 ∧
    30 * 487 = 14610 ∧
    30 * 666101 = 19983030 := by
  decide

end NSForcedT3.StageAB38

#print axioms NSForcedT3.StageAB38.k4_le_1892_pow_54
#print axioms NSForcedT3.StageAB38.k6_le_936726_pow_54
#print axioms NSForcedT3.StageAB38.two_band_tier2_enstrophy_bound
#print axioms NSForcedT3.StageAB38.two_band_tier2_palinstrophy_bound
#print axioms NSForcedT3.StageAB38.far_tail37_tier2_tight_enstrophy_palinstrophy_bound
#print axioms NSForcedT3.StageAB38.tier2_band_closure_witnesses_certified
