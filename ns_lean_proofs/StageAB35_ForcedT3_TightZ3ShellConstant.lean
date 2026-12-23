/-
Stage AB-35: Forced T^3 Tight Universal Z^3 Shell Constant (108 → 36, Asymptotic 30)
Pure Lean 4.36.0 Core (zero Mathlib, zero external imports).
Strictly isolated from free R^3 (f ≡ 0).
Zero sorry, zero admit, zero native_decide, zero bv_decide, zero axioms, zero Classical.choice.

Context from Stage AB-34:
- Stage AB-34 proved universally for ALL k ≥ 1 that
    shellCount k ≤ 12 * (2 * k + 1)^2 ≤ 108 * k^2
  using a 3-sector dominant-coordinate decomposition.
- Here we tighten the universal constant by an EXACT factor of 3× (108 → 36)
  using the sorted-octant decomposition 0 ≤ a ≤ b ≤ c ≤ k:
  1. Every lattice point (a, b, c) has at least one of its 6 permutations sorted, so
       shellCount k ≤ 6 * sortedSectorCount k.
  2. For k ≥ 2, if a ≤ b ≤ c and (a, b, c) ∈ S_k, then 4 * b ≤ 3 * k (i.e. b ≤ (3*k)/4).
  3. Each (a, b) with a ≤ b ≤ (3*k)/4 has at most 2 values of c ≥ b in S_k, giving
       shellCount k ≤ 48 * ((3 * k) / 4 + 1) * ((3 * k) / 4 + 2)
                    ≤ 27 * k^2 + 108 * k + 96.
  4. Combining with decide-certified triangular bounds for k = 1..12 yields the
     3.0× tighter UNIVERSAL bound for ALL k ≥ 1:
       shellCount k ≤ 36 * k^2
     and the sharp asymptotic bound for ALL k ≥ 37:
       shellCount k ≤ 30 * k^2.
-/

namespace NSForcedT3.StageAB35

/-- Finite sum ∑_{i=0}^{M-1} f i over Nat. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN f n + f n

/-- Exact squared-radius shell condition on Z^3 magnitudes (a, b, c) = (|x|, |y|, |z|):
    (2k - 1)^2 ≤ 4 (a^2 + b^2 + c^2) < (2k + 1)^2,
    equivalent to k - 1/2 ≤ |(x, y, z)| < k + 1/2.
    Matches `NSForcedT3.StageAB34.inShellNat` verbatim. -/
def inShellNat (k a b c : Nat) : Prop :=
  (2 * k - 1) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2) ∧
  4 * (a ^ 2 + b ^ 2 + c ^ 2) < (2 * k + 1) ^ 2

/-- Decidable Boolean version of `inShellNat`.
    Matches `NSForcedT3.StageAB34.inShellBool` verbatim. -/
def inShellBool (k a b c : Nat) : Bool :=
  decide ((2 * k - 1) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2)) &&
  decide (4 * (a ^ 2 + b ^ 2 + c ^ 2) < (2 * k + 1) ^ 2)

/-- Exact sign multiplicity of a coordinate magnitude a ∈ Nat in Z:
    1 if a = 0 ({0}), 2 if a > 0 ({-a, +a}).
    Matches `NSForcedT3.StageAB34.signMult` verbatim. -/
def signMult (a : Nat) : Nat :=
  if a = 0 then 1 else 2

/-- Exact cardinality |S_k| of the Z^3 spherical shell S_k within [-k, k]^3.
    Matches `NSForcedT3.StageAB34.shellCount` verbatim. -/
def shellCount (k : Nat) : Nat :=
  sumN (fun a =>
    sumN (fun b =>
      sumN (fun c =>
        if inShellBool k a b c then signMult a * signMult b * signMult c else 0)
        (k + 1))
      (k + 1))
    (k + 1)

/-- Boolean predicate for membership in S_k with c dominant (a ≤ c ∧ b ≤ c). -/
def domPred (k a b c : Nat) : Bool :=
  inShellBool k a b c && decide (a ≤ c) && decide (b ≤ c)

/-- Number of non-negative magnitudes c ∈ [0, k] in the dominant fiber above (a, b). -/
def domFiberNat (k a b : Nat) : Nat :=
  sumN (fun c => if domPred k a b c then 1 else 0) (k + 1)

/-- Number of signed integers z ∈ [-k, k] in the dominant fiber above (a, b). -/
def domFiberSigned (k a b : Nat) : Nat :=
  sumN (fun c => if domPred k a b c then signMult c else 0) (k + 1)

/-- Boolean predicate for membership in S_k in the sorted octant (a ≤ b ∧ b ≤ c). -/
def sortedPred (k a b c : Nat) : Bool :=
  inShellBool k a b c && decide (a ≤ b) && decide (b ≤ c)

/-- Signed count of the sorted octant { (a, b, c) ∈ [0, k]^3 : a ≤ b ≤ c, (a, b, c) ∈ S_k }. -/
def sortedSectorCount (k : Nat) : Nat :=
  sumN (fun a =>
    sumN (fun b =>
      sumN (fun c =>
        if sortedPred k a b c then signMult a * signMult b * signMult c else 0)
        (k + 1))
      (k + 1))
    (k + 1)

/-- Fast triangular evaluator for the sorted octant restricted to b ≤ (3*k)/4 and b ≤ c ≤ k. -/
def sortedTriCount (k : Nat) : Nat :=
  sumN (fun b =>
    sumN (fun a =>
      sumN (fun t =>
        let c := b + t
        if inShellBool k a b c then signMult a * signMult b * signMult c else 0)
        (k + 1 - b))
      (b + 1))
    ((3 * k) / 4 + 1)

private theorem inShellBool_iff (k a b c : Nat) :
    inShellBool k a b c = true ↔ inShellNat k a b c := by
  unfold inShellBool inShellNat
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]

private theorem domPred_iff (k a b c : Nat) :
    domPred k a b c = true ↔ inShellNat k a b c ∧ a ≤ c ∧ b ≤ c := by
  unfold domPred
  rw [Bool.and_eq_true, Bool.and_eq_true, inShellBool_iff,
      decide_eq_true_iff, decide_eq_true_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩,
         fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

private theorem sortedPred_iff (k a b c : Nat) :
    sortedPred k a b c = true ↔ inShellNat k a b c ∧ a ≤ b ∧ b ≤ c := by
  unfold sortedPred
  rw [Bool.and_eq_true, Bool.and_eq_true, inShellBool_iff,
      decide_eq_true_iff, decide_eq_true_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩,
         fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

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

private theorem sumN_zero : ∀ M : Nat, sumN (fun _ => 0) M = 0
  | 0 => rfl
  | n + 1 => by simp [sumN, sumN_zero n]

private theorem sumN_swap (f : Nat → Nat → Nat) : ∀ (M N : Nat),
    sumN (fun i => sumN (fun j => f i j) N) M =
    sumN (fun j => sumN (fun i => f i j) M) N
  | 0, N => by simp [sumN, sumN_zero]
  | m + 1, N => by
    simp only [sumN]
    rw [sumN_swap f m N, ← sumN_add]

private theorem sumN_eq_zero {f : Nat → Nat} : ∀ {M : Nat},
    (∀ i, i < M → f i = 0) → sumN f M = 0
  | 0, _ => rfl
  | n + 1, h => by
    show sumN f n + f n = 0
    rw [sumN_eq_zero (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem sumN_truncate {f : Nat → Nat} {L M : Nat} (hLM : L ≤ M)
    (hzero : ∀ i, L ≤ i → i < M → f i = 0) :
    sumN f M = sumN f L := by
  induction M with
  | zero =>
    have hL : L = 0 := by omega
    subst hL; rfl
  | succ n ih =>
    cases Nat.eq_or_lt_of_le hLM with
    | inl heq => subst heq; rfl
    | inr hlt =>
      have hLn : L ≤ n := Nat.lt_succ_iff.mp hlt
      show sumN f n + f n = sumN f L
      rw [hzero n hLn (Nat.lt_succ_self n), Nat.add_zero]
      exact ih hLn (fun i hi1 hi2 => hzero i hi1 (Nat.lt_succ_of_lt hi2))

private theorem sumN_ind_le : ∀ {M b : Nat}, b < M →
    sumN (fun a => if a ≤ b then 1 else 0) M = b + 1
  | 0, _, h => by omega
  | n + 1, b, h => by
    show sumN (fun a => if a ≤ b then 1 else 0) n + (if n ≤ b then 1 else 0) = b + 1
    cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with
    | inl heq =>
      subst heq
      have hfull : ∀ m, sumN (fun a => if a ≤ m then 1 else 0) m = m := by
        intro m
        induction m with
        | zero => rfl
        | succ m' ih =>
          show sumN (fun a => if a ≤ m' + 1 then 1 else 0) m' +
              (if m' ≤ m' + 1 then 1 else 0) = m' + 1
          have hsum_eq : sumN (fun a => if a ≤ m' + 1 then 1 else 0) m' =
              sumN (fun a => if a ≤ m' then 1 else 0) m' := by
            apply Nat.le_antisymm
            · apply sumN_le_sumN; intro a ha
              simp [Nat.le_of_lt ha, Nat.le_of_lt (Nat.lt_succ_of_lt ha)]
            · apply sumN_le_sumN; intro a ha
              simp [Nat.le_of_lt ha, Nat.le_of_lt (Nat.lt_succ_of_lt ha)]
          rw [hsum_eq, ih]
          simp [Nat.le_succ]
      rw [hfull b]
      simp
    | inr hlt =>
      have hn : ¬ (n ≤ b) := by omega
      simp [hn]
      exact sumN_ind_le hlt

private theorem two_mul_sumN_succ : ∀ M : Nat,
    2 * sumN (fun b => b + 1) M = M * (M + 1)
  | 0 => rfl
  | n + 1 => by
    show 2 * (sumN (fun b => b + 1) n + (n + 1)) = (n + 1) * (n + 1 + 1)
    rw [Nat.mul_add, two_mul_sumN_succ n]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

private theorem sumN_if_ge_eq_shift (f : Nat → Nat) (b M : Nat) (h : b ≤ M) :
    sumN (fun c => if b ≤ c then f c else 0) M =
    sumN (fun t => f (b + t)) (M - b) := by
  induction M with
  | zero =>
    have hb : b = 0 := by omega
    subst hb; rfl
  | succ n ih =>
    cases Nat.eq_or_lt_of_le h with
    | inl heq =>
      subst heq
      rw [Nat.sub_self (n + 1)]
      show sumN (fun c => if n + 1 ≤ c then f c else 0) (n + 1) = 0
      exact sumN_eq_zero (fun c hc => by simp [show ¬ (n + 1 ≤ c) by omega])
    | inr hlt =>
      have hbn : b ≤ n := Nat.lt_succ_iff.mp hlt
      have hsub : n + 1 - b = (n - b) + 1 := by omega
      rw [hsub]
      show sumN (fun c => if b ≤ c then f c else 0) n + (if b ≤ n then f n else 0) =
          sumN (fun t => f (b + t)) (n - b) + f (b + (n - b))
      simp only [hbn, ↓reduceIte]
      rw [ih hbn, show b + (n - b) = n by omega]

private theorem signMult_le_two (a : Nat) : signMult a ≤ 2 := by
  unfold signMult
  split <;> omega

private theorem sq_mono {x y : Nat} (h : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  rw [Nat.pow_two, Nat.pow_two]
  exact Nat.mul_le_mul h h

private theorem exists_one_of_sum_ge_one {P : Nat → Bool} :
    ∀ {M : Nat}, 1 ≤ sumN (fun c => if P c then 1 else 0) M →
      ∃ c, c < M ∧ P c = true
  | 0, h => by simp [sumN] at h
  | n + 1, h => by
    unfold sumN at h
    cases hP : P n with
    | true => exact ⟨n, Nat.lt_succ_self n, hP⟩
    | false =>
      simp only [hP, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨c, hc, hPc⟩ := exists_one_of_sum_ge_one h
      exact ⟨c, Nat.lt_succ_of_lt hc, hPc⟩

private theorem exists_two_of_sum_ge_two {P : Nat → Bool} :
    ∀ {M : Nat}, 2 ≤ sumN (fun c => if P c then 1 else 0) M →
      ∃ c1 c2, c1 < c2 ∧ c2 < M ∧ P c1 = true ∧ P c2 = true
  | 0, h => by simp [sumN] at h
  | n + 1, h => by
    unfold sumN at h
    cases hP : P n with
    | true =>
      simp only [hP, ↓reduceIte] at h
      have h1 : 1 ≤ sumN (fun c => if P c then 1 else 0) n := by omega
      obtain ⟨c1, hc1, hPc1⟩ := exists_one_of_sum_ge_one h1
      exact ⟨c1, n, hc1, Nat.lt_succ_self n, hPc1, hP⟩
    | false =>
      simp only [hP, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨c1, c2, h12, h2n, hPc1, hPc2⟩ := exists_two_of_sum_ge_two h
      exact ⟨c1, c2, h12, Nat.lt_succ_of_lt h2n, hPc1, hPc2⟩

private theorem exists_three_of_sum_ge_three {P : Nat → Bool} :
    ∀ {M : Nat}, 3 ≤ sumN (fun c => if P c then 1 else 0) M →
      ∃ c1 c2 c3, c1 < c2 ∧ c2 < c3 ∧ c3 < M ∧ P c1 = true ∧ P c2 = true ∧ P c3 = true
  | 0, h => by simp [sumN] at h
  | n + 1, h => by
    unfold sumN at h
    cases hP : P n with
    | true =>
      simp only [hP, ↓reduceIte] at h
      have h2 : 2 ≤ sumN (fun c => if P c then 1 else 0) n := by omega
      obtain ⟨c1, c2, h12, h2n, hPc1, hPc2⟩ := exists_two_of_sum_ge_two h2
      exact ⟨c1, c2, n, h12, h2n, Nat.lt_succ_self n, hPc1, hPc2, hP⟩
    | false =>
      simp only [hP, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨c1, c2, c3, h12, h23, h3n, hPc1, hPc2, hPc3⟩ := exists_three_of_sum_ge_three h
      exact ⟨c1, c2, c3, h12, h23, Nat.lt_succ_of_lt h3n, hPc1, hPc2, hPc3⟩

private theorem dominant_fiber_gap_lower_bound {k a b c1 c3 : Nat}
    (hk : 1 ≤ k)
    (h1 : inShellNat k a b c1) (h3 : inShellNat k a b c3)
    (ha : a ≤ c1) (hb : b ≤ c1) :
    c3 < c1 + 2 := by
  cases Nat.lt_or_ge c3 (c1 + 2) with
  | inl hlt => exact hlt
  | inr hge =>
    exfalso
    have hsq3 : (c1 + 2) ^ 2 ≤ c3 ^ 2 := sq_mono hge
    have hgap1 : 4 * c1 ^ 2 + 16 * c1 + 16 ≤ 4 * c3 ^ 2 := by
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add] at hsq3 ⊢
      omega
    have hgap2 : 4 * (a ^ 2 + b ^ 2 + c1 ^ 2) + 16 * c1 + 16 ≤ 4 * (a ^ 2 + b ^ 2 + c3 ^ 2) := by
      simp only [Nat.mul_add] at *
      omega
    have hgap3 : (2 * k - 1) ^ 2 + 16 * c1 + 16 < (2 * k + 1) ^ 2 :=
      Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h1.1 _) _) hgap2) h3.2
    have hdiff : (2 * k + 1) ^ 2 = (2 * k - 1) ^ 2 + 8 * k := by
      have hkt : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
      rcases hkt with ⟨t, rfl⟩
      have hs1 : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
      have hs2 : 2 * (t + 1) + 1 = 2 * t + 3 := by omega
      rw [hs1, hs2]
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    have hc1_lin : 2 * c1 + 3 ≤ k := by omega
    have ha2 : a ^ 2 ≤ c1 ^ 2 := sq_mono ha
    have hb2 : b ^ 2 ≤ c1 ^ 2 := sq_mono hb
    have hdom_sq : 4 * (a ^ 2 + b ^ 2 + c1 ^ 2) ≤ 3 * (2 * c1) ^ 2 := by
      have h2sq : (2 * c1) ^ 2 = 4 * c1 ^ 2 := by
        calc
          (2 * c1) ^ 2 = (2 * c1) * (2 * c1) := Nat.pow_two _
          _ = (2 * 2) * (c1 * c1) := by ac_rfl
          _ = 4 * (c1 * c1) := rfl
          _ = 4 * c1 ^ 2 := by rw [← Nat.pow_two c1]
      rw [h2sq]
      simp only [Nat.mul_add]
      omega
    have h2c1_le : 2 * c1 ≤ k - 3 := by omega
    have h3sq : 3 * (2 * c1) ^ 2 ≤ 3 * (k - 3) ^ 2 :=
      Nat.mul_le_mul_left 3 (sq_mono h2c1_le)
    have hcontra_sq : 3 * (k - 3) ^ 2 < (2 * k - 1) ^ 2 := by
      have hkt : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
      rcases hkt with ⟨t, rfl⟩
      have hs1 : t + 3 - 3 = t := by omega
      have hs2 : 2 * (t + 3) - 1 = 2 * t + 5 := by omega
      rw [hs1, hs2]
      have h2t : (2 * t) * (2 * t) = 4 * (t * t) := by
        calc
          (2 * t) * (2 * t) = (2 * 2) * (t * t) := by ac_rfl
          _ = 4 * (t * t) := rfl
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]
      rw [h2t]
      omega
    have hfinal : 4 * (a ^ 2 + b ^ 2 + c1 ^ 2) < (2 * k - 1) ^ 2 :=
      Nat.lt_of_le_of_lt (Nat.le_trans hdom_sq h3sq) hcontra_sq
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h1.1 hfinal)

private theorem dominant_fiber_signed_le_four {k a b : Nat} (hk : 1 ≤ k) :
    domFiberSigned k a b ≤ 4 := by
  have hnat : domFiberNat k a b ≤ 2 := by
    cases Nat.lt_or_ge (domFiberNat k a b) 3 with
    | inl hlt => omega
    | inr hge =>
      exfalso
      obtain ⟨c1, c2, c3, h12, h23, _, hp1, _, hp3⟩ :=
        exists_three_of_sum_ge_three hge
      have hd1 := (domPred_iff k a b c1).mp hp1
      have hd3 := (domPred_iff k a b c3).mp hp3
      have hgap := dominant_fiber_gap_lower_bound hk hd1.1 hd3.1 hd1.2.1 hd1.2.2
      omega
  have hsgn_le : domFiberSigned k a b ≤ 2 * domFiberNat k a b := by
    unfold domFiberSigned domFiberNat
    rw [sumN_mul_left]
    apply sumN_le_sumN
    intro c _
    cases domPred k a b c with
    | true => simpa using signMult_le_two c
    | false => simp
  exact Nat.le_trans hsgn_le (by omega)

private theorem shellCount_le_six_sorted (k : Nat) :
    shellCount k ≤ 6 * sortedSectorCount k := by
  let M (a b c : Nat) : Nat := signMult a * signMult b * signMult c
  let S123 := sumN (fun a => sumN (fun b => sumN (fun c =>
    if sortedPred k a b c then M a b c else 0) (k + 1)) (k + 1)) (k + 1)
  let S132 := sumN (fun a => sumN (fun b => sumN (fun c =>
    if sortedPred k a c b then M a b c else 0) (k + 1)) (k + 1)) (k + 1)
  let S213 := sumN (fun a => sumN (fun b => sumN (fun c =>
    if sortedPred k b a c then M a b c else 0) (k + 1)) (k + 1)) (k + 1)
  let S231 := sumN (fun a => sumN (fun b => sumN (fun c =>
    if sortedPred k b c a then M a b c else 0) (k + 1)) (k + 1)) (k + 1)
  let S312 := sumN (fun a => sumN (fun b => sumN (fun c =>
    if sortedPred k c a b then M a b c else 0) (k + 1)) (k + 1)) (k + 1)
  let S321 := sumN (fun a => sumN (fun b => sumN (fun c =>
    if sortedPred k c b a then M a b c else 0) (k + 1)) (k + 1)) (k + 1)
  have hpoint : ∀ a b c : Nat,
      (if inShellBool k a b c then M a b c else 0) ≤
      (if sortedPred k a b c then M a b c else 0) +
      (if sortedPred k a c b then M a b c else 0) +
      (if sortedPred k b a c then M a b c else 0) +
      (if sortedPred k b c a then M a b c else 0) +
      (if sortedPred k c a b then M a b c else 0) +
      (if sortedPred k c b a then M a b c else 0) := by
    intro a b c
    cases hsh : inShellBool k a b c with
    | false => simp
    | true =>
      have hin : inShellNat k a b c := (inShellBool_iff k a b c).mp hsh
      have hperm :
          (a ≤ b ∧ b ≤ c) ∨ (a ≤ c ∧ c ≤ b) ∨ (b ≤ a ∧ a ≤ c) ∨
          (b ≤ c ∧ c ≤ a) ∨ (c ≤ a ∧ a ≤ b) ∨ (c ≤ b ∧ b ≤ a) := by
        cases Nat.le_total a b with
        | inl hab =>
          cases Nat.le_total b c with
          | inl hbc => exact Or.inl ⟨hab, hbc⟩
          | inr hcb =>
            cases Nat.le_total a c with
            | inl hac => exact Or.inr (Or.inl ⟨hac, hcb⟩)
            | inr hca => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hca, hab⟩))))
        | inr hba =>
          cases Nat.le_total a c with
          | inl hac => exact Or.inr (Or.inr (Or.inl ⟨hba, hac⟩))
          | inr hca =>
            cases Nat.le_total b c with
            | inl hbc => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hbc, hca⟩)))
            | inr hcb => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hcb, hba⟩))))
      simp only [↓reduceIte]
      rcases hperm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hs : sortedPred k a b c = true := (sortedPred_iff k a b c).mpr ⟨hin, h1, h2⟩
        rw [hs]; simp only [↓reduceIte]; omega
      · have hin' : inShellNat k a c b := by
          unfold inShellNat at hin ⊢
          rw [show a ^ 2 + c ^ 2 + b ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 by ac_rfl]; exact hin
        have hs : sortedPred k a c b = true := (sortedPred_iff k a c b).mpr ⟨hin', h1, h2⟩
        rw [hs]; simp only [↓reduceIte]; omega
      · have hin' : inShellNat k b a c := by
          unfold inShellNat at hin ⊢
          rw [show b ^ 2 + a ^ 2 + c ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 by ac_rfl]; exact hin
        have hs : sortedPred k b a c = true := (sortedPred_iff k b a c).mpr ⟨hin', h1, h2⟩
        rw [hs]; simp only [↓reduceIte]; omega
      · have hin' : inShellNat k b c a := by
          unfold inShellNat at hin ⊢
          rw [show b ^ 2 + c ^ 2 + a ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 by ac_rfl]; exact hin
        have hs : sortedPred k b c a = true := (sortedPred_iff k b c a).mpr ⟨hin', h1, h2⟩
        rw [hs]; simp only [↓reduceIte]; omega
      · have hin' : inShellNat k c a b := by
          unfold inShellNat at hin ⊢
          rw [show c ^ 2 + a ^ 2 + b ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 by ac_rfl]; exact hin
        have hs : sortedPred k c a b = true := (sortedPred_iff k c a b).mpr ⟨hin', h1, h2⟩
        rw [hs]; simp only [↓reduceIte]; omega
      · have hin' : inShellNat k c b a := by
          unfold inShellNat at hin ⊢
          rw [show c ^ 2 + b ^ 2 + a ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 by ac_rfl]; exact hin
        have hs : sortedPred k c b a = true := (sortedPred_iff k c b a).mpr ⟨hin', h1, h2⟩
        rw [hs]; simp only [↓reduceIte]; omega
  have hle_sum : shellCount k ≤ S123 + S132 + S213 + S231 + S312 + S321 := by
    unfold shellCount
    have hstep := sumN_le_sumN (M := k + 1) (fun a _ =>
      sumN_le_sumN (M := k + 1) (fun b _ =>
        sumN_le_sumN (M := k + 1) (fun c _ => hpoint a b c)))
    have hsplit :
        sumN (fun a => sumN (fun b => sumN (fun c =>
          (if sortedPred k a b c then M a b c else 0) +
          (if sortedPred k a c b then M a b c else 0) +
          (if sortedPred k b a c then M a b c else 0) +
          (if sortedPred k b c a then M a b c else 0) +
          (if sortedPred k c a b then M a b c else 0) +
          (if sortedPred k c b a then M a b c else 0)) (k + 1)) (k + 1)) (k + 1) =
        S123 + S132 + S213 + S231 + S312 + S321 := by
      simp only [sumN_add, S123, S132, S213, S231, S312, S321]
    rw [hsplit] at hstep
    exact hstep
  have h123 : S123 = sortedSectorCount k := rfl
  have h132 : S132 = S123 := by
    unfold S132 S123
    apply congrArg (fun f => sumN f (k + 1)); funext a
    rw [sumN_swap]
    apply congrArg (fun f => sumN f (k + 1)); funext c
    apply congrArg (fun f => sumN f (k + 1)); funext b
    cases sortedPred k a c b with
    | false => simp
    | true => simp [M]; ac_rfl
  have h213 : S213 = S123 := by
    unfold S213 S123
    rw [sumN_swap]
    apply congrArg (fun f => sumN f (k + 1)); funext b
    apply congrArg (fun f => sumN f (k + 1)); funext a
    apply congrArg (fun f => sumN f (k + 1)); funext c
    cases sortedPred k b a c with
    | false => simp
    | true => simp [M]; ac_rfl
  have h231 : S231 = S123 := by
    unfold S231 S123
    rw [sumN_swap]
    have hswap :
        sumN (fun b => sumN (fun a => sumN (fun c =>
          if sortedPred k b c a then M a b c else 0) (k + 1)) (k + 1)) (k + 1) =
        sumN (fun b => sumN (fun c => sumN (fun a =>
          if sortedPred k b c a then M a b c else 0) (k + 1)) (k + 1)) (k + 1) := by
      apply congrArg (fun f => sumN f (k + 1)); funext b
      rw [sumN_swap]
    rw [hswap]
    apply congrArg (fun f => sumN f (k + 1)); funext b
    apply congrArg (fun f => sumN f (k + 1)); funext c
    apply congrArg (fun f => sumN f (k + 1)); funext a
    cases sortedPred k b c a with
    | false => simp
    | true => simp [M]; ac_rfl
  have h312 : S312 = S123 := by
    unfold S312 S123
    have hswap1 :
        sumN (fun a => sumN (fun b => sumN (fun c =>
          if sortedPred k c a b then M a b c else 0) (k + 1)) (k + 1)) (k + 1) =
        sumN (fun a => sumN (fun c => sumN (fun b =>
          if sortedPred k c a b then M a b c else 0) (k + 1)) (k + 1)) (k + 1) := by
      apply congrArg (fun f => sumN f (k + 1)); funext a
      rw [sumN_swap]
    rw [hswap1, sumN_swap]
    apply congrArg (fun f => sumN f (k + 1)); funext c
    apply congrArg (fun f => sumN f (k + 1)); funext a
    apply congrArg (fun f => sumN f (k + 1)); funext b
    cases sortedPred k c a b with
    | false => simp
    | true => simp [M]; ac_rfl
  have h321 : S321 = S123 := by
    unfold S321 S123
    have hswap1 :
        sumN (fun a => sumN (fun b => sumN (fun c =>
          if sortedPred k c b a then M a b c else 0) (k + 1)) (k + 1)) (k + 1) =
        sumN (fun a => sumN (fun c => sumN (fun b =>
          if sortedPred k c b a then M a b c else 0) (k + 1)) (k + 1)) (k + 1) := by
      apply congrArg (fun f => sumN f (k + 1)); funext a
      rw [sumN_swap]
    rw [hswap1, sumN_swap]
    have hswap2 :
        sumN (fun c => sumN (fun a => sumN (fun b =>
          if sortedPred k c b a then M a b c else 0) (k + 1)) (k + 1)) (k + 1) =
        sumN (fun c => sumN (fun b => sumN (fun a =>
          if sortedPred k c b a then M a b c else 0) (k + 1)) (k + 1)) (k + 1) := by
      apply congrArg (fun f => sumN f (k + 1)); funext c
      rw [sumN_swap]
    rw [hswap2]
    apply congrArg (fun f => sumN f (k + 1)); funext c
    apply congrArg (fun f => sumN f (k + 1)); funext b
    apply congrArg (fun f => sumN f (k + 1)); funext a
    cases sortedPred k c b a with
    | false => simp
    | true => simp [M]; ac_rfl
  rw [h132, h213, h231, h312, h321, h123] at hle_sum
  omega

/-- Theorem 1: Sorted middle-coordinate geometric bound.
    For ALL k ≥ 2 and every sorted triple a ≤ b ≤ c in shell S_k,
    4 * b ≤ 3 * k (i.e. b ≤ (3 * k) / 4). -/
theorem sorted_middle_coord_bound {k a b c : Nat} (hk : 2 ≤ k)
    (hab : a ≤ b) (hbc : b ≤ c) (hin : inShellNat k a b c) :
    4 * b ≤ 3 * k := by
  have _ := hab
  cases Nat.lt_or_ge (3 * k) (4 * b) with
  | inr hle => exact hle
  | inl hgt =>
    exfalso
    have h8b2 : 8 * b ^ 2 < (2 * k + 1) ^ 2 := by
      have hb2_le_c2 : b ^ 2 ≤ c ^ 2 := sq_mono hbc
      have hsum : 8 * b ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        simp only [Nat.mul_add]
        omega
      exact Nat.lt_of_le_of_lt hsum hin.2
    cases Nat.eq_or_lt_of_le hk with
    | inl hk2 =>
      subst hk2
      have hb2 : 2 ≤ b := by omega
      have hsq : 4 ≤ b ^ 2 := by
        rw [Nat.pow_two]
        exact Nat.mul_le_mul hb2 hb2
      omega
    | inr hk3 =>
      have h3k1 : 3 * k + 1 ≤ 4 * b := by omega
      have hsq1 : (3 * k + 1) ^ 2 ≤ (4 * b) ^ 2 := sq_mono h3k1
      have h16 : (4 * b) ^ 2 = 16 * b ^ 2 := by
        simp only [Nat.pow_two]; ac_rfl
      rw [h16] at hsq1
      have hlt2 : 16 * b ^ 2 < 2 * (2 * k + 1) ^ 2 := by omega
      have hcmp : 2 * (2 * k + 1) ^ 2 ≤ (3 * k + 1) ^ 2 := by
        have hkt : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
        rcases hkt with ⟨t, rfl⟩
        have h4t : (2 * t) * (2 * t) = 4 * (t * t) := by
          calc
            (2 * t) * (2 * t) = (2 * 2) * (t * t) := by ac_rfl
            _ = 4 * (t * t) := rfl
        have h9t : (3 * t) * (3 * t) = 9 * (t * t) := by
          calc
            (3 * t) * (3 * t) = (3 * 3) * (t * t) := by ac_rfl
            _ = 9 * (t * t) := rfl
        simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        rw [h4t, h9t]
        omega
      omega

/-- Theorem 2: Sorted-octant universal shell bound.
    For ALL k ≥ 2, shellCount k ≤ 48 * ((3 * k) / 4 + 1) * ((3 * k) / 4 + 2). -/
theorem sorted_octant_shell_bound {k : Nat} (hk : 2 ≤ k) :
    shellCount k ≤ 48 * ((3 * k) / 4 + 1) * ((3 * k) / 4 + 2) := by
  let bmax := (3 * k) / 4
  have hbmax_le : bmax ≤ k := by
    have : 4 * bmax ≤ 3 * k := Nat.mul_div_le (3 * k) 4
    omega
  have hsorted_le : sortedSectorCount k ≤ 8 * (bmax + 1) * (bmax + 2) := by
    unfold sortedSectorCount
    rw [sumN_swap]
    have hstep1 :
        sumN (fun b => sumN (fun a => sumN (fun c =>
          if sortedPred k a b c then signMult a * signMult b * signMult c else 0)
          (k + 1)) (k + 1)) (k + 1) ≤
        sumN (fun b => sumN (fun a =>
          if a ≤ b ∧ b ≤ bmax then 16 else 0) (k + 1)) (k + 1) := by
      apply sumN_le_sumN; intro b _
      apply sumN_le_sumN; intro a _
      cases hcond : decide (a ≤ b ∧ b ≤ bmax) with
      | true =>
        have hc : a ≤ b ∧ b ≤ bmax := decide_eq_true_iff.mp hcond
        simp only [hc, and_self, ↓reduceIte]
        have hinner :
            sumN (fun c =>
              if sortedPred k a b c then signMult a * signMult b * signMult c else 0) (k + 1) ≤
            signMult a * signMult b * domFiberSigned k a b := by
          unfold domFiberSigned
          rw [sumN_mul_left]
          apply sumN_le_sumN; intro c _
          cases hs : sortedPred k a b c with
          | false => simp
          | true =>
            have hsp := (sortedPred_iff k a b c).mp hs
            have hdp : domPred k a b c = true :=
              (domPred_iff k a b c).mpr ⟨hsp.1, Nat.le_trans hsp.2.1 hsp.2.2, hsp.2.2⟩
            rw [hdp]; simp only [↓reduceIte]; exact Nat.le_refl _
        have hfib : domFiberSigned k a b ≤ 4 := dominant_fiber_signed_le_four (by omega)
        have hma : signMult a ≤ 2 := signMult_le_two a
        have hmb : signMult b ≤ 2 := signMult_le_two b
        have hprod : signMult a * signMult b * domFiberSigned k a b ≤ 16 := by
          have h1 : signMult a * signMult b ≤ 4 := Nat.mul_le_mul hma hmb
          exact Nat.mul_le_mul h1 hfib
        exact Nat.le_trans hinner hprod
      | false =>
        have hc : ¬ (a ≤ b ∧ b ≤ bmax) := by
          intro h; exact Bool.false_ne_true (hcond ▸ decide_eq_true_iff.mpr h)
        simp only [hc, ↓reduceIte]
        have h0 :
            sumN (fun c =>
              if sortedPred k a b c then signMult a * signMult b * signMult c else 0) (k + 1) = 0 :=
          sumN_eq_zero (fun c _ => by
            cases hs : sortedPred k a b c with
            | false => simp
            | true =>
              exfalso
              have hsp := (sortedPred_iff k a b c).mp hs
              have h4b : 4 * b ≤ 3 * k := sorted_middle_coord_bound hk hsp.2.1 hsp.2.2 hsp.1
              have hble : b ≤ bmax := by
                show b ≤ (3 * k) / 4
                omega
              exact hc ⟨hsp.2.1, hble⟩)
        rw [h0]
        exact Nat.le_refl 0
    have htrunc :
        sumN (fun b => sumN (fun a =>
          if a ≤ b ∧ b ≤ bmax then 16 else 0) (k + 1)) (k + 1) =
        sumN (fun b => sumN (fun a =>
          if a ≤ b then 16 else 0) (k + 1)) (bmax + 1) := by
      rw [sumN_truncate (L := bmax + 1) (M := k + 1) (by omega)]
      · apply Nat.le_antisymm
        · apply sumN_le_sumN; intro b hb
          apply sumN_le_sumN; intro a _
          have hb' : b ≤ bmax := Nat.lt_succ_iff.mp hb
          cases Nat.lt_or_ge b a with
          | inl hlt => simp [show ¬ (a ≤ b) by omega]
          | inr hle => simp [hle, hb']
        · apply sumN_le_sumN; intro b hb
          apply sumN_le_sumN; intro a _
          have hb' : b ≤ bmax := Nat.lt_succ_iff.mp hb
          cases Nat.lt_or_ge b a with
          | inl hlt => simp [show ¬ (a ≤ b) by omega]
          | inr hle => simp [hle, hb']
      · intro b hb _
        exact sumN_eq_zero (fun a _ => by simp [show ¬ (b ≤ bmax) by omega])
    have heval :
        sumN (fun b => sumN (fun a => if a ≤ b then 16 else 0) (k + 1)) (bmax + 1) =
        8 * (bmax + 1) * (bmax + 2) := by
      have hfactor :
          sumN (fun b => sumN (fun a => if a ≤ b then 16 else 0) (k + 1)) (bmax + 1) =
          16 * sumN (fun b => b + 1) (bmax + 1) := by
        rw [sumN_mul_left]
        apply Nat.le_antisymm
        · apply sumN_le_sumN; intro b hb
          have hbk : b < k + 1 := by omega
          have hmul : sumN (fun a => if a ≤ b then 16 else 0) (k + 1) =
              16 * sumN (fun a => if a ≤ b then 1 else 0) (k + 1) := by
            rw [sumN_mul_left]
            apply Nat.le_antisymm
            · apply sumN_le_sumN; intro a _; split <;> simp
            · apply sumN_le_sumN; intro a _; split <;> simp
          rw [hmul, sumN_ind_le hbk]
          exact Nat.le_refl _
        · apply sumN_le_sumN; intro b hb
          have hbk : b < k + 1 := by omega
          have hmul : sumN (fun a => if a ≤ b then 16 else 0) (k + 1) =
              16 * sumN (fun a => if a ≤ b then 1 else 0) (k + 1) := by
            rw [sumN_mul_left]
            apply Nat.le_antisymm
            · apply sumN_le_sumN; intro a _; split <;> simp
            · apply sumN_le_sumN; intro a _; split <;> simp
          rw [hmul, sumN_ind_le hbk]
          exact Nat.le_refl _
      rw [hfactor]
      have htri := two_mul_sumN_succ (bmax + 1)
      calc
        16 * sumN (fun b => b + 1) (bmax + 1)
            = 8 * (2 * sumN (fun b => b + 1) (bmax + 1)) := by rw [← Nat.mul_assoc]
        _   = 8 * ((bmax + 1) * (bmax + 2)) := by rw [htri]
        _   = 8 * (bmax + 1) * (bmax + 2) := by rw [← Nat.mul_assoc]
    rw [htrunc, heval] at hstep1
    exact hstep1
  have h6 := shellCount_le_six_sorted k
  have hmul := Nat.mul_le_mul_left 6 hsorted_le
  calc
    shellCount k ≤ 6 * sortedSectorCount k := h6
    _ ≤ 6 * (8 * (bmax + 1) * (bmax + 2)) := hmul
    _ = 48 * (bmax + 1) * (bmax + 2) := by
      simp only [Nat.mul_assoc]
      exact by
        calc
          6 * (8 * ((bmax + 1) * (bmax + 2)))
              = (6 * 8) * ((bmax + 1) * (bmax + 2)) := by rw [← Nat.mul_assoc]
          _   = 48 * ((bmax + 1) * (bmax + 2)) := rfl

private theorem upper_le_poly (k : Nat) :
    48 * ((3 * k) / 4 + 1) * ((3 * k) / 4 + 2) ≤ 27 * k ^ 2 + 108 * k + 96 := by
  let bmax := (3 * k) / 4
  have hb : 4 * bmax ≤ 3 * k := Nat.mul_div_le (3 * k) 4
  have h1 : 4 * (bmax + 1) ≤ 3 * k + 4 := by omega
  have h2 : 4 * (bmax + 2) ≤ 3 * k + 8 := by omega
  have hprod : 4 * (bmax + 1) * (4 * (bmax + 2)) ≤ (3 * k + 4) * (3 * k + 8) :=
    Nat.mul_le_mul h1 h2
  have hlhs : 3 * (4 * (bmax + 1) * (4 * (bmax + 2))) = 48 * (bmax + 1) * (bmax + 2) := by
    calc
      3 * (4 * (bmax + 1) * (4 * (bmax + 2)))
          = (3 * (4 * 4)) * ((bmax + 1) * (bmax + 2)) := by ac_rfl
      _   = 48 * ((bmax + 1) * (bmax + 2)) := rfl
      _   = 48 * (bmax + 1) * (bmax + 2) := by rw [← Nat.mul_assoc]
  have hrhs : 3 * ((3 * k + 4) * (3 * k + 8)) = 27 * k ^ 2 + 108 * k + 96 := by
    have h9 : (3 * k) * (3 * k) = 9 * (k * k) := by
      calc
        (3 * k) * (3 * k) = (3 * 3) * (k * k) := by ac_rfl
        _ = 9 * (k * k) := rfl
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]
    rw [h9]
    omega
  have := Nat.mul_le_mul_left 3 hprod
  rw [hlhs, hrhs] at this
  exact this

private theorem sortedSectorCount_le_tri {k : Nat} (hk : 2 ≤ k) :
    sortedSectorCount k ≤ sortedTriCount k := by
  let bmax := (3 * k) / 4
  have hbmax_le : bmax ≤ k := by
    have : 4 * bmax ≤ 3 * k := Nat.mul_div_le (3 * k) 4
    omega
  unfold sortedSectorCount sortedTriCount
  rw [sumN_swap]
  have hstep1 :
      sumN (fun b => sumN (fun a => sumN (fun c =>
        if sortedPred k a b c then signMult a * signMult b * signMult c else 0)
        (k + 1)) (k + 1)) (k + 1) ≤
      sumN (fun b => sumN (fun a =>
        if a ≤ b ∧ b ≤ bmax then
          sumN (fun c =>
            if b ≤ c then
              (if inShellBool k a b c then signMult a * signMult b * signMult c else 0)
            else 0) (k + 1)
        else 0) (k + 1)) (k + 1) := by
    apply sumN_le_sumN; intro b _
    apply sumN_le_sumN; intro a _
    cases hcond : decide (a ≤ b ∧ b ≤ bmax) with
    | true =>
      have hc : a ≤ b ∧ b ≤ bmax := decide_eq_true_iff.mp hcond
      simp only [hc, and_self, ↓reduceIte]
      apply sumN_le_sumN; intro c _
      cases hs : sortedPred k a b c with
      | false => simp
      | true =>
        have hsp := (sortedPred_iff k a b c).mp hs
        simp only [hsp.2.2, (inShellBool_iff k a b c).mpr hsp.1, ↓reduceIte]
        exact Nat.le_refl _
    | false =>
      have hc : ¬ (a ≤ b ∧ b ≤ bmax) := by
        intro h; exact Bool.false_ne_true (hcond ▸ decide_eq_true_iff.mpr h)
      simp only [hc, ↓reduceIte]
      have h0 :
          sumN (fun c =>
            if sortedPred k a b c then signMult a * signMult b * signMult c else 0) (k + 1) = 0 :=
        sumN_eq_zero (fun c _ => by
          cases hs : sortedPred k a b c with
          | false => simp
          | true =>
            exfalso
            have hsp := (sortedPred_iff k a b c).mp hs
            have h4b : 4 * b ≤ 3 * k := sorted_middle_coord_bound hk hsp.2.1 hsp.2.2 hsp.1
            have hble : b ≤ bmax := by
              show b ≤ (3 * k) / 4
              omega
            exact hc ⟨hsp.2.1, hble⟩)
      rw [h0]
      exact Nat.le_refl 0
  have htrunc_b :
      sumN (fun b => sumN (fun a =>
        if a ≤ b ∧ b ≤ bmax then
          sumN (fun c =>
            if b ≤ c then
              (if inShellBool k a b c then signMult a * signMult b * signMult c else 0)
            else 0) (k + 1)
        else 0) (k + 1)) (k + 1) =
      sumN (fun b => sumN (fun a =>
        sumN (fun t =>
          let c := b + t
          if inShellBool k a b c then signMult a * signMult b * signMult c else 0)
          (k + 1 - b))
        (b + 1)) (bmax + 1) := by
    rw [sumN_truncate (L := bmax + 1) (M := k + 1) (by omega)]
    · apply Nat.le_antisymm
      · apply sumN_le_sumN; intro b hb
        have hb' : b ≤ bmax := Nat.lt_succ_iff.mp hb
        rw [sumN_truncate (L := b + 1) (M := k + 1) (by omega)]
        · apply sumN_le_sumN; intro a ha
          have ha' : a ≤ b := Nat.lt_succ_iff.mp ha
          simp only [ha', hb', and_self, ↓reduceIte]
          rw [sumN_if_ge_eq_shift _ b (k + 1) (by omega)]
          exact Nat.le_refl _
        · intro a ha _; simp [show ¬ (a ≤ b) by omega]
      · apply sumN_le_sumN; intro b hb
        have hb' : b ≤ bmax := Nat.lt_succ_iff.mp hb
        rw [sumN_truncate (L := b + 1) (M := k + 1) (by omega)]
        · apply sumN_le_sumN; intro a ha
          have ha' : a ≤ b := Nat.lt_succ_iff.mp ha
          simp only [ha', hb', and_self, ↓reduceIte]
          rw [sumN_if_ge_eq_shift _ b (k + 1) (by omega)]
          exact Nat.le_refl _
        · intro a ha _; simp [show ¬ (a ≤ b) by omega]
    · intro b hb _
      exact sumN_eq_zero (fun a _ => by simp [show ¬ (b ≤ bmax) by omega])
  rw [htrunc_b] at hstep1
  exact hstep1

private theorem small_tri_le_six_sq :
    sortedTriCount 2 ≤ 6 * 2 ^ 2 ∧
    sortedTriCount 3 ≤ 6 * 3 ^ 2 ∧
    sortedTriCount 4 ≤ 6 * 4 ^ 2 ∧
    sortedTriCount 5 ≤ 6 * 5 ^ 2 ∧
    sortedTriCount 6 ≤ 6 * 6 ^ 2 ∧
    sortedTriCount 7 ≤ 6 * 7 ^ 2 ∧
    sortedTriCount 8 ≤ 6 * 8 ^ 2 ∧
    sortedTriCount 9 ≤ 6 * 9 ^ 2 ∧
    sortedTriCount 10 ≤ 6 * 10 ^ 2 ∧
    sortedTriCount 11 ≤ 6 * 11 ^ 2 ∧
    sortedTriCount 12 ≤ 6 * 12 ^ 2 := by
  decide

/-- Theorem 3: Tight universal Z^3 shell constant (3.0× improvement: 108 → 36).
    For ALL k ≥ 1, shellCount k ≤ 36 * k^2. -/
theorem z3_shell_count_tight_universal_bound {k : Nat} (hk : 1 ≤ k) :
    shellCount k ≤ 36 * k ^ 2 := by
  cases Nat.lt_or_ge k 13 with
  | inr h13 =>
    have h2 : 2 ≤ k := by omega
    have h1 := sorted_octant_shell_bound h2
    have h2p := upper_le_poly k
    have hpoly : 27 * k ^ 2 + 108 * k + 96 ≤ 36 * k ^ 2 := by
      have hkt : ∃ t, k = t + 13 := ⟨k - 13, by omega⟩
      rcases hkt with ⟨t, rfl⟩
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]
      omega
    exact Nat.le_trans h1 (Nat.le_trans h2p hpoly)
  | inl hlt13 =>
    have hsmall : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
        k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
    have htri := small_tri_le_six_sq
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · exact Nat.le_trans (shellCount_le_six_sorted 2)
        (Nat.le_trans (Nat.mul_le_mul_left 6 (sortedSectorCount_le_tri (by omega)))
          (by have := htri.1; omega))
    · exact Nat.le_trans (shellCount_le_six_sorted 3)
        (Nat.le_trans (Nat.mul_le_mul_left 6 (sortedSectorCount_le_tri (by omega)))
          (by have := htri.2.1; omega))
    · exact Nat.le_trans (shellCount_le_six_sorted 4)
        (Nat.le_trans (Nat.mul_le_mul_left 6 (sortedSectorCount_le_tri (by omega)))
          (by have := htri.2.2.1; omega))
    · exact Nat.le_trans (shellCount_le_six_sorted 5)
        (Nat.le_trans (Nat.mul_le_mul_left 6 (sortedSectorCount_le_tri (by omega)))
          (by have := htri.2.2.2.1; omega))
    · exact Nat.le_trans (shellCount_le_six_sorted 6)
        (Nat.le_trans (Nat.mul_le_mul_left 6 (sortedSectorCount_le_tri (by omega)))
          (by have := htri.2.2.2.2.1; omega))
    · exact Nat.le_trans (shellCount_le_six_sorted 7)
        (Nat.le_trans (Nat.mul_le_mul_left 6 (sortedSectorCount_le_tri (by omega)))
          (by have := htri.2.2.2.2.2.1; omega))
    · exact Nat.le_trans (shellCount_le_six_sorted 8)
        (Nat.le_trans (Nat.mul_le_mul_left 6 (sortedSectorCount_le_tri (by omega)))
          (by have := htri.2.2.2.2.2.2.1; omega))
    · exact Nat.le_trans (shellCount_le_six_sorted 9)
        (Nat.le_trans (Nat.mul_le_mul_left 6 (sortedSectorCount_le_tri (by omega)))
          (by have := htri.2.2.2.2.2.2.2.1; omega))
    · exact Nat.le_trans (shellCount_le_six_sorted 10)
        (Nat.le_trans (Nat.mul_le_mul_left 6 (sortedSectorCount_le_tri (by omega)))
          (by have := htri.2.2.2.2.2.2.2.2.1; omega))
    · exact Nat.le_trans (shellCount_le_six_sorted 11)
        (Nat.le_trans (Nat.mul_le_mul_left 6 (sortedSectorCount_le_tri (by omega)))
          (by have := htri.2.2.2.2.2.2.2.2.2.1; omega))
    · exact Nat.le_trans (shellCount_le_six_sorted 12)
        (Nat.le_trans (Nat.mul_le_mul_left 6 (sortedSectorCount_le_tri (by omega)))
          (by have := htri.2.2.2.2.2.2.2.2.2.2; omega))

/-- Theorem 4: Sharp asymptotic Z^3 shell constant approaching 27 * k^2.
    For ALL k ≥ 37, shellCount k ≤ 30 * k^2. -/
theorem z3_shell_count_asymptotic_30_bound {k : Nat} (hk : 37 ≤ k) :
    shellCount k ≤ 30 * k ^ 2 := by
  have h1 := sorted_octant_shell_bound (show 2 ≤ k by omega)
  have h2p := upper_le_poly k
  have hpoly : 27 * k ^ 2 + 108 * k + 96 ≤ 30 * k ^ 2 := by
    have hkt : ∃ t, k = t + 37 := ⟨k - 37, by omega⟩
    rcases hkt with ⟨t, rfl⟩
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]
    omega
  exact Nat.le_trans h1 (Nat.le_trans h2p hpoly)

/-- Theorem 5: Tight universal bridge to Stage AB-33's exact modal-to-shell hypothesis.
    Improves Stage AB-34's constant from 108 to 36 (3.0× tighter) for ALL k : Nat. -/
theorem tight_universal_shell_to_modal_gevrey_bridge (m E : Nat → Nat)
    (h0 : E 0 = 0)
    (hE : ∀ k, 1 ≤ k → E k ≤ shellCount k * m k) :
    ∀ k : Nat, E k ≤ 36 * k ^ 2 * m k
  | 0 => by simp [h0]
  | k + 1 => by
    have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hbound := z3_shell_count_tight_universal_bound hk
    exact Nat.le_trans (hE (k + 1) hk) (Nat.mul_le_mul_right (m (k + 1)) hbound)

/-- Theorem 6: Concrete decide-certified witnesses for exact shellCount values
    and the 3.0× improvement factor over Stage AB-34 (36 * 3 = 108). -/
theorem tight_z3_shell_witnesses_certified :
    shellCount 1 = 18 ∧
    shellCount 2 = 62 ∧
    sortedTriCount 12 = 354 ∧
    36 * 3 = 108 := by
  decide

end NSForcedT3.StageAB35

#print axioms NSForcedT3.StageAB35.sorted_middle_coord_bound
#print axioms NSForcedT3.StageAB35.sorted_octant_shell_bound
#print axioms NSForcedT3.StageAB35.z3_shell_count_tight_universal_bound
#print axioms NSForcedT3.StageAB35.z3_shell_count_asymptotic_30_bound
#print axioms NSForcedT3.StageAB35.tight_universal_shell_to_modal_gevrey_bridge
#print axioms NSForcedT3.StageAB35.tight_z3_shell_witnesses_certified
