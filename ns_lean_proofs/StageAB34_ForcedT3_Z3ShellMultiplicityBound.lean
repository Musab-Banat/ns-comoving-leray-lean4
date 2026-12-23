/-
Stage AB-34: Forced T^3 Universal Z^3 Integer-Lattice Spherical Shell Multiplicity Bound
Pure Lean 4.36.0 Core (zero Mathlib, zero external imports).
Strictly isolated from free R^3 (f ≡ 0).
Zero sorry, zero admit, zero native_decide, zero bv_decide, zero axioms, zero Classical.choice.

Context from Stage AB-33:
- Stage AB-33 proved the Modal-to-Shell Gevrey bridge under the hypothesis
  `∀ k, E k ≤ D * k ^ 2 * m k`, and verified numerically that the 3D integer lattice shell
  `S_k = { (x, y, z) ∈ Z^3 : k - 1/2 ≤ |(x, y, z)| < k + 1/2 }`
  satisfies `|S_k| ≤ 18 * k^2` for `k = 1..100`.
- Here we prove UNIVERSALLY for ALL `k ≥ 1` in pure Lean 4.36.0 Core that:
  `|S_k| ≤ 12 * (2 * k + 1)^2 ≤ 108 * k^2`.
- Consequently, `D = 108` satisfies Stage AB-33's modal-to-shell hypothesis for ALL `k : Nat`,
  eliminating the finite-range `k ≤ 100` caveat.
-/

namespace NSForcedT3.StageAB34

/-- Finite sum ∑_{i=0}^{M-1} f i over Nat. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN f n + f n

/-- Exact squared-radius shell condition on Z^3 magnitudes (a, b, c) = (|x|, |y|, |z|):
    (2k - 1)^2 ≤ 4 (a^2 + b^2 + c^2) < (2k + 1)^2,
    equivalent to k - 1/2 ≤ |(x, y, z)| < k + 1/2. -/
def inShellNat (k a b c : Nat) : Prop :=
  (2 * k - 1) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2) ∧
  4 * (a ^ 2 + b ^ 2 + c ^ 2) < (2 * k + 1) ^ 2

/-- Decidable Boolean version of `inShellNat`. -/
def inShellBool (k a b c : Nat) : Bool :=
  decide ((2 * k - 1) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2)) &&
  decide (4 * (a ^ 2 + b ^ 2 + c ^ 2) < (2 * k + 1) ^ 2)

/-- Exact sign multiplicity of a coordinate magnitude a ∈ Nat in Z:
    1 if a = 0 ({0}), 2 if a > 0 ({-a, +a}). -/
def signMult (a : Nat) : Nat :=
  if a = 0 then 1 else 2

/-- Exact cardinality |S_k| of the Z^3 spherical shell S_k within [-k, k]^3
    (certified complete by `shell_box_containment`). -/
def shellCount (k : Nat) : Nat :=
  sumN (fun a =>
    sumN (fun b =>
      sumN (fun c =>
        if inShellBool k a b c then signMult a * signMult b * signMult c else 0)
        (k + 1))
      (k + 1))
    (k + 1)

/-- Boolean predicate for membership in S_k with c as a dominant coordinate (a ≤ c ∧ b ≤ c). -/
def domPred (k a b c : Nat) : Bool :=
  inShellBool k a b c && decide (a ≤ c) && decide (b ≤ c)

/-- Number of non-negative magnitudes c ∈ [0, k] in the dominant fiber above (a, b). -/
def domFiberNat (k a b : Nat) : Nat :=
  sumN (fun c => if domPred k a b c then 1 else 0) (k + 1)

/-- Number of signed integers z ∈ [-k, k] in the dominant fiber above (a, b). -/
def domFiberSigned (k a b : Nat) : Nat :=
  sumN (fun c => if domPred k a b c then signMult c else 0) (k + 1)

/-- Total signed count of the c-dominant sector { (x, y, z) ∈ S_k : |x| ≤ |z| ∧ |y| ≤ |z| }. -/
def domSectorSigned (k : Nat) : Nat :=
  sumN (fun a =>
    sumN (fun b =>
      signMult a * signMult b * domFiberSigned k a b)
      (k + 1))
    (k + 1)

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

private theorem sumN_mul_right (f : Nat → Nat) (c : Nat) : ∀ M : Nat,
    sumN f M * c = sumN (fun i => f i * c) M
  | 0 => by simp [sumN]
  | n + 1 => by
    simp only [sumN, Nat.add_mul]
    rw [sumN_mul_right f c n]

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

private theorem sumN_signMult : ∀ k : Nat, sumN signMult (k + 1) = 2 * k + 1
  | 0 => rfl
  | k + 1 => by
    unfold sumN
    rw [sumN_signMult k]
    have hsm : signMult (k + 1) = 2 := by
      unfold signMult
      simp
    rw [hsm]
    omega

private theorem signMult_le_two (a : Nat) : signMult a ≤ 2 := by
  unfold signMult
  split <;> omega

private theorem sq_mono {x y : Nat} (h : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  rw [Nat.pow_two, Nat.pow_two]
  exact Nat.mul_le_mul h h

/-- Helper: if a Boolean indicator sum is at least 1, some index < M satisfies P. -/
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

/-- Helper: if a Boolean indicator sum is at least 2, two distinct ordered indices < M satisfy P. -/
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

/-- Helper: if a Boolean indicator sum is at least 3, three strictly ordered indices < M satisfy P. -/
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

/-- Theorem 1: Box containment S_k ⊂ [-k, k]^3.
    For every k ≥ 1 and (a, b, c) in S_k, a ≤ k ∧ b ≤ k ∧ c ≤ k,
    so `shellCount k` misses ZERO lattice points of Z^3. -/
theorem shell_box_containment {k a b c : Nat} (hk : 1 ≤ k) (h : inShellNat k a b c) :
    a ≤ k ∧ b ≤ k ∧ c ≤ k := by
  have bound : ∀ x : Nat, 4 * x ^ 2 < (2 * k + 1) ^ 2 → x ≤ k := by
    intro x hx
    cases Nat.lt_or_ge k x with
    | inl hkx =>
      have hk1 : k + 1 ≤ x := hkx
      have hsq : (k + 1) ^ 2 ≤ x ^ 2 := sq_mono hk1
      have h4 : 4 * (k + 1) ^ 2 ≤ 4 * x ^ 2 := Nat.mul_le_mul_left 4 hsq
      have hlt : 4 * (k + 1) ^ 2 < (2 * k + 1) ^ 2 := Nat.lt_of_le_of_lt h4 hx
      have h4k : (2 * k + 1) ^ 2 < 4 * (k + 1) ^ 2 := by
        simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        have h22 : 2 * k * (2 * k) = 4 * (k * k) := by
          calc
            2 * k * (2 * k) = (2 * 2) * (k * k) := by ac_rfl
            _ = 4 * (k * k) := rfl
        rw [h22]
        omega
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans hlt h4k))
    | inr hxk => exact hxk
  have _ := hk
  refine ⟨bound a ?_, bound b ?_, bound c ?_⟩
  · have : 4 * a ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      apply Nat.mul_le_mul_left
      omega
    exact Nat.lt_of_le_of_lt this h.2
  · have : 4 * b ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      apply Nat.mul_le_mul_left
      omega
    exact Nat.lt_of_le_of_lt this h.2
  · have : 4 * c ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      apply Nat.mul_le_mul_left
      omega
    exact Nat.lt_of_le_of_lt this h.2

/-- Theorem 2: Dominant fiber gap lower bound.
    If c1 is a dominant coordinate (a ≤ c1, b ≤ c1) in shell S_k and c3 is also in S_k
    with the same (a, b), then c3 < c1 + 2. -/
theorem dominant_fiber_gap_lower_bound {k a b c1 c3 : Nat}
    (hk : 1 ≤ k)
    (h1 : inShellNat k a b c1) (h3 : inShellNat k a b c3)
    (ha : a ≤ c1) (hb : b ≤ c1) :
    c3 < c1 + 2 := by
  cases Nat.lt_or_ge c3 (c1 + 2) with
  | inl hlt => exact hlt
  | inr hge =>
    exfalso
    -- Step 1: From c1 + 2 ≤ c3, deduce (2k-1)^2 + 16*c1 + 16 < (2k+1)^2.
    have hsq3 : (c1 + 2) ^ 2 ≤ c3 ^ 2 := sq_mono hge
    have hgap1 : 4 * c1 ^ 2 + 16 * c1 + 16 ≤ 4 * c3 ^ 2 := by
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add] at hsq3 ⊢
      omega
    have hgap2 : 4 * (a ^ 2 + b ^ 2 + c1 ^ 2) + 16 * c1 + 16 ≤ 4 * (a ^ 2 + b ^ 2 + c3 ^ 2) := by
      simp only [Nat.mul_add] at *
      omega
    have hgap3 : (2 * k - 1) ^ 2 + 16 * c1 + 16 < (2 * k + 1) ^ 2 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h1.1 _) _) hgap2) h3.2
    -- Step 2: Since (2k+1)^2 - (2k-1)^2 = 8k for k ≥ 1, deduce 2*c1 + 3 ≤ k.
    have hdiff : (2 * k + 1) ^ 2 = (2 * k - 1) ^ 2 + 8 * k := by
      have hkt : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
      rcases hkt with ⟨t, rfl⟩
      have hs1 : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
      have hs2 : 2 * (t + 1) + 1 = 2 * t + 3 := by omega
      rw [hs1, hs2]
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    have hc1_lin : 2 * c1 + 3 ≤ k := by omega
    -- Step 3: Dominance gives 4*(a^2 + b^2 + c1^2) ≤ 3*(2*c1)^2 ≤ 3*(k-3)^2 < (2k-1)^2.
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

/-- Theorem 3: Every dominant fiber over (a, b) contains at most 2 non-negative magnitudes
    c ∈ [0, k] (and hence at most 4 signed integers z ∈ [-k, k]). -/
theorem dominant_fiber_at_most_two_nat {k a b : Nat} (hk : 1 ≤ k) :
    domFiberNat k a b ≤ 2 ∧ domFiberSigned k a b ≤ 4 := by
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
  exact ⟨hnat, Nat.le_trans hsgn_le (by omega)⟩

private theorem shellCount_le_three_dom (k : Nat) :
    shellCount k ≤ 3 * domSectorSigned k := by
  let M (a b c : Nat) : Nat := signMult a * signMult b * signMult c
  -- Sector 1: c dominant (equals domSectorSigned k directly)
  let S_c : Nat :=
    sumN (fun a => sumN (fun b => sumN (fun c =>
      if domPred k a b c then M a b c else 0) (k + 1)) (k + 1)) (k + 1)
  -- Sector 2: b dominant (equals domSectorSigned k by swapping b and c)
  let S_b : Nat :=
    sumN (fun a => sumN (fun b => sumN (fun c =>
      if domPred k a c b then M a b c else 0) (k + 1)) (k + 1)) (k + 1)
  -- Sector 3: a dominant (equals domSectorSigned k by cycling a, b, c)
  let S_a : Nat :=
    sumN (fun a => sumN (fun b => sumN (fun c =>
      if domPred k b c a then M a b c else 0) (k + 1)) (k + 1)) (k + 1)
  have hpoint : ∀ a b c : Nat,
      (if inShellBool k a b c then M a b c else 0) ≤
      (if domPred k a b c then M a b c else 0) +
      (if domPred k a c b then M a b c else 0) +
      (if domPred k b c a then M a b c else 0) := by
    intro a b c
    cases hsh : inShellBool k a b c with
    | false => simp
    | true =>
      have hin : inShellNat k a b c := (inShellBool_iff k a b c).mp hsh
      have hmax : (a ≤ c ∧ b ≤ c) ∨ (a ≤ b ∧ c ≤ b) ∨ (b ≤ a ∧ c ≤ a) := by
        cases Nat.le_total a b with
        | inl hab =>
          cases Nat.le_total b c with
          | inl hbc => exact Or.inl ⟨Nat.le_trans hab hbc, hbc⟩
          | inr hcb => exact Or.inr (Or.inl ⟨hab, hcb⟩)
        | inr hba =>
          cases Nat.le_total a c with
          | inl hac => exact Or.inl ⟨hac, Nat.le_trans hba hac⟩
          | inr hca => exact Or.inr (Or.inr ⟨hba, hca⟩)
      simp only [↓reduceIte]
      rcases hmax with ⟨hac, hbc⟩ | ⟨hab, hcb⟩ | ⟨hba, hca⟩
      · have hd : domPred k a b c = true := (domPred_iff k a b c).mpr ⟨hin, hac, hbc⟩
        rw [hd]; simp only [↓reduceIte]; omega
      · have hin' : inShellNat k a c b := by
          unfold inShellNat at hin ⊢
          have heq : a ^ 2 + c ^ 2 + b ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by ac_rfl
          rw [heq]; exact hin
        have hd : domPred k a c b = true := (domPred_iff k a c b).mpr ⟨hin', hab, hcb⟩
        rw [hd]; simp only [↓reduceIte]; omega
      · have hin' : inShellNat k b c a := by
          unfold inShellNat at hin ⊢
          have heq : b ^ 2 + c ^ 2 + a ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by ac_rfl
          rw [heq]; exact hin
        have hd : domPred k b c a = true := (domPred_iff k b c a).mpr ⟨hin', hba, hca⟩
        rw [hd]; simp only [↓reduceIte]; omega
  have hle_sum : shellCount k ≤ S_c + S_b + S_a := by
    unfold shellCount
    have hstep :
        sumN (fun a => sumN (fun b => sumN (fun c =>
          if inShellBool k a b c then M a b c else 0) (k + 1)) (k + 1)) (k + 1) ≤
        sumN (fun a => sumN (fun b => sumN (fun c =>
          (if domPred k a b c then M a b c else 0) +
          (if domPred k a c b then M a b c else 0) +
          (if domPred k b c a then M a b c else 0)) (k + 1)) (k + 1)) (k + 1) := by
      apply sumN_le_sumN; intro a _
      apply sumN_le_sumN; intro b _
      apply sumN_le_sumN; intro c _
      exact hpoint a b c
    have hsplit :
        sumN (fun a => sumN (fun b => sumN (fun c =>
          (if domPred k a b c then M a b c else 0) +
          (if domPred k a c b then M a b c else 0) +
          (if domPred k b c a then M a b c else 0)) (k + 1)) (k + 1)) (k + 1) =
        S_c + S_b + S_a := by
      simp only [sumN_add, S_c, S_b, S_a]
    rw [hsplit] at hstep
    exact hstep
  have hSc : S_c = domSectorSigned k := by
    unfold S_c domSectorSigned domFiberSigned
    apply congrArg (fun f => sumN f (k + 1)); funext a
    apply congrArg (fun f => sumN f (k + 1)); funext b
    rw [sumN_mul_left]
    apply congrArg (fun f => sumN f (k + 1)); funext c
    cases domPred k a b c <;> simp [M]
  have hSb : S_b = S_c := by
    unfold S_b S_c
    apply congrArg (fun f => sumN f (k + 1)); funext a
    rw [sumN_swap]
    apply congrArg (fun f => sumN f (k + 1)); funext c
    apply congrArg (fun f => sumN f (k + 1)); funext b
    cases domPred k a c b with
    | false => simp
    | true => simp [M]; ac_rfl
  have hSa : S_a = S_c := by
    unfold S_a S_c
    -- Swap outer a, b:
    rw [sumN_swap]
    have h1 :
        sumN (fun b => sumN (fun a => sumN (fun c =>
          if domPred k b c a then M a b c else 0) (k + 1)) (k + 1)) (k + 1) =
        sumN (fun b => sumN (fun c => sumN (fun a =>
          if domPred k b c a then M a b c else 0) (k + 1)) (k + 1)) (k + 1) := by
      apply congrArg (fun f => sumN f (k + 1)); funext b
      rw [sumN_swap]
    rw [h1]
    apply congrArg (fun f => sumN f (k + 1)); funext b
    apply congrArg (fun f => sumN f (k + 1)); funext c
    apply congrArg (fun f => sumN f (k + 1)); funext a
    cases domPred k b c a with
    | false => simp
    | true => simp [M]; ac_rfl
  rw [hSb, hSa, hSc] at hle_sum
  omega

/-- Theorem 4: Universal Z^3 integer-lattice spherical shell multiplicity bound.
    For ALL k ≥ 1, |S_k| ≤ 12 * (2k + 1)^2 ≤ 108 * k^2. -/
theorem z3_shell_count_universal_quadratic_bound {k : Nat} (hk : 1 ≤ k) :
    shellCount k ≤ 12 * (2 * k + 1) ^ 2 ∧ shellCount k ≤ 108 * k ^ 2 := by
  have hdom_le : domSectorSigned k ≤ 4 * (2 * k + 1) ^ 2 := by
    unfold domSectorSigned
    have hstep :
        sumN (fun a => sumN (fun b =>
          signMult a * signMult b * domFiberSigned k a b) (k + 1)) (k + 1) ≤
        sumN (fun a => sumN (fun b =>
          signMult a * signMult b * 4) (k + 1)) (k + 1) := by
      apply sumN_le_sumN; intro a _
      apply sumN_le_sumN; intro b _
      exact Nat.mul_le_mul_left _ (dominant_fiber_at_most_two_nat hk).2
    have heval :
        sumN (fun a => sumN (fun b =>
          signMult a * signMult b * 4) (k + 1)) (k + 1) = 4 * (2 * k + 1) ^ 2 := by
      calc
        sumN (fun a => sumN (fun b => signMult a * signMult b * 4) (k + 1)) (k + 1)
            = sumN (fun a => sumN (fun b => signMult a * (signMult b * 4)) (k + 1)) (k + 1) := by
                apply congrArg (fun f => sumN f (k + 1)); funext a
                apply congrArg (fun f => sumN f (k + 1)); funext b
                rw [Nat.mul_assoc]
        _   = sumN (fun a => signMult a * sumN (fun b => signMult b * 4) (k + 1)) (k + 1) := by
                apply congrArg (fun f => sumN f (k + 1)); funext a
                rw [← sumN_mul_left]
        _   = sumN signMult (k + 1) * (sumN signMult (k + 1) * 4) := by
                rw [← sumN_mul_right, ← sumN_mul_right]
        _   = (2 * k + 1) * ((2 * k + 1) * 4) := by
                rw [sumN_signMult k]
        _   = 4 * (2 * k + 1) ^ 2 := by
                rw [Nat.pow_two]; ac_rfl
    rw [heval] at hstep
    exact hstep
  have h12 : shellCount k ≤ 12 * (2 * k + 1) ^ 2 :=
    Nat.le_trans (shellCount_le_three_dom k) (by
      have := Nat.mul_le_mul_left 3 hdom_le
      omega)
  have h108 : 12 * (2 * k + 1) ^ 2 ≤ 108 * k ^ 2 := by
    have hlin : 2 * k + 1 ≤ 3 * k := by omega
    have hsq : (2 * k + 1) ^ 2 ≤ (3 * k) ^ 2 := sq_mono hlin
    have h9 : (3 * k) ^ 2 = 9 * k ^ 2 := by
      simp only [Nat.pow_two]; ac_rfl
    rw [h9] at hsq
    have := Nat.mul_le_mul_left 12 hsq
    omega
  exact ⟨h12, Nat.le_trans h12 h108⟩

/-- Theorem 5: Universal bridge to Stage AB-33's exact weighted-sum hypothesis.
    If E 0 = 0 and E k ≤ shellCount k * m k for all k ≥ 1,
    then E k ≤ 108 * k^2 * m k for ALL k : Nat (removing the finite-range k ≤ 100 caveat). -/
theorem universal_shell_to_modal_gevrey_bridge (m E : Nat → Nat)
    (h0 : E 0 = 0)
    (hE : ∀ k, 1 ≤ k → E k ≤ shellCount k * m k) :
    ∀ k : Nat, E k ≤ 108 * k ^ 2 * m k
  | 0 => by simp [h0]
  | k + 1 => by
    have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hbound := (z3_shell_count_universal_quadratic_bound hk).2
    exact Nat.le_trans (hE (k + 1) hk) (Nat.mul_le_mul_right (m (k + 1)) hbound)

/-- Theorem 6: Exact certified witnesses for shellCount on Z^3:
    |S_1| = 18 and |S_2| = 62, both strictly within the universal envelope 108 * k^2. -/
theorem z3_shell_count_exact_witnesses_certified :
    shellCount 1 = 18 ∧
    shellCount 2 = 62 ∧
    18 ≤ 108 * 1 ^ 2 ∧
    62 ≤ 108 * 2 ^ 2 := by
  decide

end NSForcedT3.StageAB34

#print axioms NSForcedT3.StageAB34.shell_box_containment
#print axioms NSForcedT3.StageAB34.dominant_fiber_gap_lower_bound
#print axioms NSForcedT3.StageAB34.dominant_fiber_at_most_two_nat
#print axioms NSForcedT3.StageAB34.z3_shell_count_universal_quadratic_bound
#print axioms NSForcedT3.StageAB34.universal_shell_to_modal_gevrey_bridge
#print axioms NSForcedT3.StageAB34.z3_shell_count_exact_witnesses_certified
