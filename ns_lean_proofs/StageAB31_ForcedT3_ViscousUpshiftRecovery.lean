/-
Stage AB-31: Forced T^3 Viscous Upshift Recovery (Pure Lean 4.36.0 Core)
Strictly isolated from free R^3 (f ≡ 0).
Zero Mathlib, zero imports, 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, no by_contra.
-/

namespace NSForcedT3.StageAB31

/-- Finite sum ∑_{i=0}^{M-1} f i over Nat. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN f n + f n

/-- Single-mode common-denominator (8) Gevrey-1 weight term:
    representing tier b = q / 8 (so 3/2 = 12/8, 5/4 = 10/8, 9/8 = 9/8). -/
def modeTerm (q kmax : Nat) (kmag e : Nat → Nat) (i : Nat) : Nat :=
  q ^ kmag i * 8 ^ (kmax - kmag i) * e i

/-- Total common-denominator Gevrey-1 weight over modes 0..M-1. -/
def commonDenomWeight (q kmax : Nat) (kmag e : Nat → Nat) (M : Nat) : Nat :=
  sumN (modeTerm q kmax kmag e) M

/-- Low-mode core weight: modes with kmag i < K_cut. -/
def coreWeight (q kmax K_cut : Nat) (kmag e : Nat → Nat) (M : Nat) : Nat :=
  sumN (fun i => if kmag i < K_cut then modeTerm q kmax kmag e i else 0) M

/-- High-mode tail weight: modes with kmag i ≥ K_cut. -/
def tailWeight (q kmax K_cut : Nat) (kmag e : Nat → Nat) (M : Nat) : Nat :=
  sumN (fun i => if kmag i < K_cut then 0 else modeTerm q kmax kmag e i) M

private theorem sumN_add (f g : Nat → Nat) : ∀ M : Nat,
    sumN (fun i => f i + g i) M = sumN f M + sumN g M
  | 0 => rfl
  | n + 1 => by
    simp only [sumN]
    rw [sumN_add f g n]
    omega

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

private theorem pow_le_pow_left_nat {a b : Nat} (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (pow_le_pow_left_nat h n) h

private theorem pow_pos_nat {a : Nat} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (pow_pos_nat ha n) ha

private theorem pow_ratio_transfer {q_lo q_hi : Nat} (hlo_le : q_lo ≤ q_hi) {k K : Nat} (hk : k ≤ K) :
    q_lo ^ K * q_hi ^ k ≤ q_hi ^ K * q_lo ^ k := by
  have hlo : q_lo ^ K = q_lo ^ k * q_lo ^ (K - k) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  have hhi : q_hi ^ K = q_hi ^ k * q_hi ^ (K - k) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  rw [hlo, hhi]
  have hpow : q_lo ^ (K - k) ≤ q_hi ^ (K - k) := pow_le_pow_left_nat hlo_le (K - k)
  calc
    q_lo ^ k * q_lo ^ (K - k) * q_hi ^ k
        = (q_lo ^ k * q_hi ^ k) * q_lo ^ (K - k) := by
          rw [Nat.mul_right_comm]
    _ ≤ (q_lo ^ k * q_hi ^ k) * q_hi ^ (K - k) :=
          Nat.mul_le_mul_left _ hpow
    _ = q_hi ^ k * q_hi ^ (K - k) * q_lo ^ k := by
          rw [Nat.mul_comm (q_lo ^ k) (q_hi ^ k), Nat.mul_right_comm]

/-- Theorem 1: Exact core/tail decomposition of the common-denominator Gevrey-1 weight. -/
theorem split_common_denom_weight (q kmax K_cut : Nat) (kmag e : Nat → Nat) (M : Nat) :
    commonDenomWeight q kmax kmag e M =
      coreWeight q kmax K_cut kmag e M + tailWeight q kmax K_cut kmag e M := by
  unfold commonDenomWeight coreWeight tailWeight
  rw [← sumN_add]
  congr 1
  funext i
  by_cases h : kmag i < K_cut
  · simp [h]
  · simp [h]

/-- Theorem 2: On the low-mode core (kmag i < K_cut), upshifting from q_lo to q_hi
    incurs at most the cutoff-independent factor (q_hi / q_lo)^K_cut (independent of kmax). -/
theorem core_upshift_cutoff_independent_bound
    {q_lo q_hi : Nat} (hq_lo : 0 < q_lo) (hlo_le : q_lo ≤ q_hi)
    (kmax K_cut : Nat) (kmag e : Nat → Nat) (M : Nat) :
    q_lo ^ K_cut * coreWeight q_hi kmax K_cut kmag e M ≤
      q_hi ^ K_cut * coreWeight q_lo kmax K_cut kmag e M := by
  have _ := hq_lo
  unfold coreWeight
  rw [sumN_mul_left, sumN_mul_left]
  apply sumN_le_sumN
  intro i _hi
  by_cases hlt : kmag i < K_cut
  · simp only [hlt, ite_true, modeTerm]
    have htr := pow_ratio_transfer hlo_le (Nat.le_of_lt hlt)
    calc
      q_lo ^ K_cut * (q_hi ^ kmag i * 8 ^ (kmax - kmag i) * e i)
          = (q_lo ^ K_cut * q_hi ^ kmag i) * (8 ^ (kmax - kmag i) * e i) := by
            simp only [Nat.mul_assoc]
      _ ≤ (q_hi ^ K_cut * q_lo ^ kmag i) * (8 ^ (kmax - kmag i) * e i) :=
            Nat.mul_le_mul_right _ htr
      _ = q_hi ^ K_cut * (q_lo ^ kmag i * 8 ^ (kmax - kmag i) * e i) := by
            simp only [Nat.mul_assoc]
  · simp [hlt]

/-- Theorem 3: On the high-mode tail (K_cut ≤ kmag i), mode-wise viscous damping
    cancels the upshift factor completely (zero upshift penalty on the tail). -/
theorem viscous_tail_decay_cancels_upshift
    (q_lo q_hi kmax K_cut : Nat) (kmag e_burst e_rec : Nat → Nat) (M : Nat)
    (htail : ∀ i, i < M → K_cut ≤ kmag i →
      q_hi ^ kmag i * e_rec i ≤ q_lo ^ kmag i * e_burst i) :
    tailWeight q_hi kmax K_cut kmag e_rec M ≤
      tailWeight q_lo kmax K_cut kmag e_burst M := by
  unfold tailWeight
  apply sumN_le_sumN
  intro i hi
  by_cases hlt : kmag i < K_cut
  · simp [hlt]
  · simp only [hlt, ite_false, modeTerm]
    have hge : K_cut ≤ kmag i := Nat.le_of_not_lt hlt
    have hd := htail i hi hge
    calc
      q_hi ^ kmag i * 8 ^ (kmax - kmag i) * e_rec i
          = 8 ^ (kmax - kmag i) * (q_hi ^ kmag i * e_rec i) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ 8 ^ (kmax - kmag i) * (q_lo ^ kmag i * e_burst i) :=
            Nat.mul_le_mul_left _ hd
      _ = q_lo ^ kmag i * 8 ^ (kmax - kmag i) * e_burst i := by
            rw [Nat.mul_left_comm, ← Nat.mul_assoc]

/-- Theorem 4: Full core/tail viscous upshift recovery bound.
    Combines Theorems 1–3 to reduce the global upshift factor from (q_hi/q_lo)^kmax
    to the kmax-independent factor (q_hi/q_lo)^K_cut. -/
theorem full_viscous_upshift_recovery_bound
    {q_lo q_hi : Nat} (hq_lo : 0 < q_lo) (hlo_le : q_lo ≤ q_hi)
    (kmax K_cut : Nat) (kmag e_burst e_rec : Nat → Nat) (M : Nat)
    (hcore : ∀ i, i < M → kmag i < K_cut → e_rec i ≤ e_burst i)
    (htail : ∀ i, i < M → K_cut ≤ kmag i →
      q_hi ^ kmag i * e_rec i ≤ q_lo ^ kmag i * e_burst i) :
    q_lo ^ K_cut * commonDenomWeight q_hi kmax kmag e_rec M ≤
      q_hi ^ K_cut * commonDenomWeight q_lo kmax kmag e_burst M := by
  rw [split_common_denom_weight q_hi kmax K_cut kmag e_rec M,
      split_common_denom_weight q_lo kmax K_cut kmag e_burst M,
      Nat.mul_add, Nat.mul_add]
  have hcore_energy :
      coreWeight q_hi kmax K_cut kmag e_rec M ≤
        coreWeight q_hi kmax K_cut kmag e_burst M := by
    unfold coreWeight
    apply sumN_le_sumN
    intro i hi
    by_cases hlt : kmag i < K_cut
    · simp only [hlt, ite_true, modeTerm]
      exact Nat.mul_le_mul_left _ (hcore i hi hlt)
    · simp [hlt]
  have hcore_step :
      q_lo ^ K_cut * coreWeight q_hi kmax K_cut kmag e_rec M ≤
        q_hi ^ K_cut * coreWeight q_lo kmax K_cut kmag e_burst M :=
    Nat.le_trans
      (Nat.mul_le_mul_left _ hcore_energy)
      (core_upshift_cutoff_independent_bound hq_lo hlo_le kmax K_cut kmag e_burst M)
  have htail_energy :
      tailWeight q_hi kmax K_cut kmag e_rec M ≤
        tailWeight q_lo kmax K_cut kmag e_burst M :=
    viscous_tail_decay_cancels_upshift q_lo q_hi kmax K_cut kmag e_burst e_rec M htail
  have hpow_le : q_lo ^ K_cut ≤ q_hi ^ K_cut := pow_le_pow_left_nat hlo_le K_cut
  have htail_step :
      q_lo ^ K_cut * tailWeight q_hi kmax K_cut kmag e_rec M ≤
        q_hi ^ K_cut * tailWeight q_lo kmax K_cut kmag e_burst M :=
    Nat.le_trans
      (Nat.mul_le_mul_left _ htail_energy)
      (Nat.mul_le_mul_right _ hpow_le)
  exact Nat.add_le_add hcore_step htail_step

/-- Theorem 5: Uniform closed burst–recovery cycle invariance across arbitrarily many cycles. -/
theorem closed_burst_recovery_cycle_invariance
    {q_lo q_hi : Nat} (hq_lo : 0 < q_lo) (hq_hi : 0 < q_hi) (K_cut : Nat)
    (G G_lo G_rec : Nat → Nat)
    (hdown : ∀ m, G_lo m ≤ G m)
    (hrec : ∀ m, q_lo ^ K_cut * G_rec m ≤ q_hi ^ K_cut * G_lo m)
    (hcalm : ∀ m, q_hi ^ K_cut * G (m + 1) ≤ q_lo ^ K_cut * G_rec m) :
    ∀ m : Nat, G m ≤ G 0 := by
  have _ := hq_lo
  have hpos : 0 < q_hi ^ K_cut := pow_pos_nat hq_hi K_cut
  have hstep : ∀ m : Nat, G (m + 1) ≤ G m := by
    intro m
    have hmul : q_hi ^ K_cut * G (m + 1) ≤ q_hi ^ K_cut * G m :=
      Nat.le_trans (hcalm m)
        (Nat.le_trans (hrec m) (Nat.mul_le_mul_left _ (hdown m)))
    exact Nat.le_of_mul_le_mul_left hmul hpos
  intro m
  induction m with
  | zero => exact Nat.le_refl (G 0)
  | succ k ih => exact Nat.le_trans (hstep k) ih

/-- Theorem 6: Concrete arithmetic witness at q_lo = 10, q_hi = 12 (5/4 → 3/2),
    K_cut = 4, kmax = 21 (64^3), demonstrating > 22× reduction in upshift cost. -/
theorem viscous_upshift_recovery_witness_certified :
    12 ^ 4 = 20736 ∧
    10 ^ 4 = 10000 ∧
    20736 ≤ 21 * 1000 ∧
    46 * 10 ^ 21 < 12 ^ 21 ∧
    22 * 12 ^ 4 * 10 ^ 17 < 12 ^ 21 := by
  decide

#print axioms split_common_denom_weight
#print axioms core_upshift_cutoff_independent_bound
#print axioms viscous_tail_decay_cancels_upshift
#print axioms full_viscous_upshift_recovery_bound
#print axioms closed_burst_recovery_cycle_invariance
#print axioms viscous_upshift_recovery_witness_certified

end NSForcedT3.StageAB31
