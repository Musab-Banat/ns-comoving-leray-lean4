/-
Stage AB-36: Forced T^3 Direct Modal-to-Enstrophy & Modal-to-Palinstrophy Closure
Pure Lean 4.36.0 Core.
Zero Mathlib, zero imports, 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, no Classical.choice.

Mathematical goal:
Combine Stage AB-35's universal Z^3 lattice bound E(k) ≤ 36 · k^2 · m(k) directly
with sharp (3/2)^k Gevrey-1 polynomial absorption, strictly beating the naive
composition of Stage AB-35 + Stage AB-33 + Stage AB-32:
- Naive composition:
  * Enstrophy Y:    11 · 36 · 17 = 6732
  * Palinstrophy P: 1892 · 36 · 17 = 1157904
- Direct sharp bounds on (3/2)^k:
  * k^4 / (3/2)^k ≤ 174   (attained at k = 10: 10^4 / 1.5^10 ≈ 173.415) => 36 · 174   = 6264   < 6732
  * k^6 / (3/2)^k ≤ 26013 (attained at k = 15: 15^6 / 1.5^15 ≈ 26012.29) => 36 · 26013 = 936468 < 1157904
-/

namespace NSForcedT3.StageAB36

/-- Finite sum ∑_{i=0}^{M-1} f i over Nat. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN f n + f n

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

private theorem pow_split {a k N : Nat} (hk : k ≤ N) :
    a ^ N = a ^ (N - k) * a ^ k := by
  rw [← Nat.pow_add, Nat.sub_add_cancel hk]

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

/-- Decay step for k^4: for all k ≥ 10, 2 * (k + 1)^4 ≤ 3 * k^4. -/
private theorem decay_step_k4 {k : Nat} (hk : 10 ≤ k) :
    2 * (k + 1) ^ 4 ≤ 3 * k ^ 4 := by
  have h : ∃ t, k = t + 10 := ⟨k - 10, by omega⟩
  rcases h with ⟨t, rfl⟩
  have h11 : t + 10 + 1 = t + 11 := by omega
  rw [h11, add_pow4 t 11, add_pow4 t 10]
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

/-- Theorem 1: Sharp pointwise bound k^4 / (3/2)^k ≤ 174, cleared of denominators. -/
theorem k4_le_174_pow_32 : ∀ k : Nat, 2 ^ k * k ^ 4 ≤ 174 * 3 ^ k := by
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

/-- Theorem 2: Sharp pointwise bound k^6 / (3/2)^k ≤ 26013, cleared of denominators. -/
theorem k6_le_26013_pow_32 : ∀ k : Nat, 2 ^ k * k ^ 6 ≤ 26013 * 3 ^ k := by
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

/-- Theorem 3: Direct modal (3/2)^k to enstrophy bound with sharp constant 36 · 174 = 6264. -/
theorem direct_modal_32_to_enstrophy_bound (m E : Nat → Nat)
    (hE : ∀ k, E k ≤ 36 * k ^ 2 * m k) (N : Nat) :
    2 ^ N * sumN (fun k => k ^ 2 * E k) N ≤
      6264 * sumN (fun k => 2 ^ (N - k) * 3 ^ k * m k) N := by
  rw [sumN_mul_left, sumN_mul_left]
  apply sumN_le_sumN
  intro k hk
  have hle : k ≤ N := Nat.le_of_lt hk
  have hsplit : 2 ^ N = 2 ^ (N - k) * 2 ^ k := pow_split hle
  have hk4 : 2 ^ k * k ^ 4 ≤ 174 * 3 ^ k := k4_le_174_pow_32 k
  have hk22 : k ^ 2 * k ^ 2 = k ^ 4 := by
    have : (4 : Nat) = 2 + 2 := rfl
    rw [this, Nat.pow_add]
  calc
    2 ^ N * (k ^ 2 * E k)
        ≤ 2 ^ N * (k ^ 2 * (36 * k ^ 2 * m k)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hE k))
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

/-- Theorem 4: Direct modal (3/2)^k to palinstrophy bound with sharp constant 36 · 26013 = 936468. -/
theorem direct_modal_32_to_palinstrophy_bound (m E : Nat → Nat)
    (hE : ∀ k, E k ≤ 36 * k ^ 2 * m k) (N : Nat) :
    2 ^ N * sumN (fun k => k ^ 4 * E k) N ≤
      936468 * sumN (fun k => 2 ^ (N - k) * 3 ^ k * m k) N := by
  rw [sumN_mul_left, sumN_mul_left]
  apply sumN_le_sumN
  intro k hk
  have hle : k ≤ N := Nat.le_of_lt hk
  have hsplit : 2 ^ N = 2 ^ (N - k) * 2 ^ k := pow_split hle
  have hk6 : 2 ^ k * k ^ 6 ≤ 26013 * 3 ^ k := k6_le_26013_pow_32 k
  have hk42 : k ^ 4 * k ^ 2 = k ^ 6 := by
    have : (6 : Nat) = 4 + 2 := rfl
    rw [this, Nat.pow_add]
  calc
    2 ^ N * (k ^ 4 * E k)
        ≤ 2 ^ N * (k ^ 4 * (36 * k ^ 2 * m k)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hE k))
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

/-- Theorem 5: Uniform-in-time modal attractor invariance propagates directly
    to uniform enstrophy (6264) and palinstrophy (936468) bounds. -/
theorem modal_attractor_uniform_enstrophy_palinstrophy_closure
    (G Y P : Nat → Nat) (p q F_mod B S : Nat)
    (hq : 0 < q)
    (hG0 : G 0 ≤ B)
    (habs : p * B + F_mod ≤ q * B)
    (hstep : ∀ t, q * G (t + 1) ≤ p * G t + F_mod)
    (hY : ∀ t, S * Y t ≤ 6264 * G t)
    (hP : ∀ t, S * P t ≤ 936468 * G t) :
    ∀ t, G t ≤ B ∧ S * Y t ≤ 6264 * B ∧ S * P t ≤ 936468 * B := by
  have hG : ∀ t, G t ≤ B := by
    intro t
    induction t with
    | zero => exact hG0
    | succ t ih =>
      have hmul : q * G (t + 1) ≤ q * B := by
        calc
          q * G (t + 1) ≤ p * G t + F_mod := hstep t
          _ ≤ p * B + F_mod := Nat.add_le_add_right (Nat.mul_le_mul_left p ih) F_mod
          _ ≤ q * B := habs
      exact Nat.le_of_mul_le_mul_left hmul hq
  intro t
  have hGt := hG t
  exact ⟨hGt, Nat.le_trans (hY t) (Nat.mul_le_mul_left 6264 hGt),
    Nat.le_trans (hP t) (Nat.mul_le_mul_left 936468 hGt)⟩

/-- Theorem 6: Certified concrete witnesses for sharpness of 174 at k = 10,
    sharpness of 26013 at k = 15, and strict improvement over naive composition
    (6264 < 6732 and 936468 < 1157904). -/
theorem modal_to_palinstrophy_closure_witnesses_certified :
    173 * 3 ^ 10 < 2 ^ 10 * 10 ^ 4 ∧
    2 ^ 10 * 10 ^ 4 ≤ 174 * 3 ^ 10 ∧
    26012 * 3 ^ 15 < 2 ^ 15 * 15 ^ 6 ∧
    2 ^ 15 * 15 ^ 6 ≤ 26013 * 3 ^ 15 ∧
    36 * 174 = 6264 ∧
    6264 < 6732 ∧
    36 * 26013 = 936468 ∧
    936468 < 1157904 := by
  decide

end NSForcedT3.StageAB36

#print axioms NSForcedT3.StageAB36.k4_le_174_pow_32
#print axioms NSForcedT3.StageAB36.k6_le_26013_pow_32
#print axioms NSForcedT3.StageAB36.direct_modal_32_to_enstrophy_bound
#print axioms NSForcedT3.StageAB36.direct_modal_32_to_palinstrophy_bound
#print axioms NSForcedT3.StageAB36.modal_attractor_uniform_enstrophy_palinstrophy_closure
#print axioms NSForcedT3.StageAB36.modal_to_palinstrophy_closure_witnesses_certified
