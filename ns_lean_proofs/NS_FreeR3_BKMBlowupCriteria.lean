/-!
# Free R^3 (f === 0) Sub-Problem — Beale-Kato-Majda (BKM) Blow-up Criteria

Branch: neon/forced-t3-stage-ab | Directory: ns_lean_proofs/
Toolchain: leanprover/lean4:v4.36.0 (pure Lean 4 Core, ZERO Mathlib)

honesty_note:
لم أثبت المسألة.
This file belongs strictly to the **unforced free R^3 (f === 0, Clay/Fefferman)**
track and implements **Layer 3 (Formal Statement Review)** by separating target
BKM continuation / blow-up predicates from supporting algebraic lemmas and
including explicit non-vacuity and Forced-T^3 isolation guards.

It covers:
  (1) **Discrete BKM vorticity integral & product factor** over `Nat`:
      - `bkmSum W n` (discrete analog of `∫_0^{t_n} ‖ω(s)‖_{L^∞} ds`);
      - `prodFactor W n` (discrete analog of `∏_{k < n} (1 + W_k)`);
      - elementary exponential bound `1 + x ≤ 2 ^ x`;
      - discrete product-to-exponential bound `prodFactor W n ≤ 2 ^ (bkmSum W n)`
        with zero `n`-dependence in the exponent;
      - monotonicity and additivity of `bkmSum`.
  (2) **Homogeneous (`f === 0`) discrete Gronwall, continuation, and blow-up**:
      - product Gronwall bound `Y n ≤ prodFactor W n * Y 0`;
      - exponential BKM Gronwall bound `Y n ≤ 2 ^ (bkmSum W n) * Y 0`;
      - uniform continuation theorem (`∀ n, bkmSum W n ≤ M → ∀ n, Y n ≤ 2 ^ M * Y 0`);
      - contrapositive BKM blow-up criterion (`2 ^ M * Y 0 < Y n → M < bkmSum W n`).
  (3) **Layer 3 Pass-2 Non-Vacuity & Forced-T^3 Isolation**:
      - concrete finite-integral non-zero trajectory (`W = [2, 1, 0, ...]`, `M = 3`,
        `Y 0 = 5`, `∀ n, Y n ≤ 40`);
      - concrete diverging trajectory (`W k = 1`, `Y k = 2 ^ k`, `bkmSum W n = n`);
      - explicit Forced-T^3 isolation theorem proving any positive forcing
        injection `fInj > 0` breaks the homogeneous `f === 0` BKM step inequality.

These discrete algebraic and inductive BKM criteria do NOT prove global
regularity for arbitrary large smooth data on free R^3 (f === 0) and do NOT
solve the Clay Millennium Problem.
-/

namespace NS.BKM

def honesty_note : String :=
  "Free R^3 (f == 0) NS.BKM: Discrete Beale-Kato-Majda product-to-exponential Gronwall bound, uniform continuation, and contrapositive blow-up criterion in pure Lean 4.36.0 Core (zero Mathlib). Strictly isolated from Forced T^3. Does NOT solve the Clay Millennium Problem."

/-! ## Core Discrete Definitions -/

/-- Discrete BKM vorticity integral `∑_{k < n} W k`. -/
def bkmSum (W : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => bkmSum W n + W n

/-- Discrete BKM Gronwall product factor `∏_{k < n} (1 + W k)`. -/
def prodFactor (W : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => (1 + W n) * prodFactor W n

/-! ## Layer 3 Statement Predicates (Separated from Proofs) -/

/-- Homogeneous (`f === 0`) discrete BKM one-step growth inequality. -/
def bkmStepHyp (Y W : Nat → Nat) : Prop :=
  ∀ k : Nat, Y (k + 1) ≤ (1 + W k) * Y k

/-- Uniform bound on the discrete BKM vorticity integral across all steps `n`. -/
def bkmIntegralBounded (W : Nat → Nat) (M : Nat) : Prop :=
  ∀ n : Nat, bkmSum W n ≤ M

/-- Target statement predicate for uniform BKM continuation (no blow-up). -/
def bkmContinuationClaim (Y : Nat → Nat) (M : Nat) : Prop :=
  ∀ n : Nat, Y n ≤ 2 ^ M * Y 0

/-- Target statement predicate stating the BKM vorticity integral exceeds threshold `M`. -/
def bkmIntegralDivergesPast (W : Nat → Nat) (M : Nat) : Prop :=
  ∃ n : Nat, M < bkmSum W n

/-- Concrete finite-integral witness vorticity sequence: `2, 1, 0, 0, ...`. -/
def bkmFiniteWitnessW : Nat → Nat
  | 0 => 2
  | 1 => 1
  | _ => 0

/-- Concrete finite-integral witness trajectory: `5, 15, 30, 30, ...`. -/
def bkmFiniteWitnessY : Nat → Nat
  | 0 => 5
  | 1 => 15
  | _ => 30

/-- Concrete diverging witness vorticity sequence: `W k = 1`. -/
def bkmDivergingWitnessW (_ : Nat) : Nat := 1

/-- Concrete diverging witness trajectory: `Y k = 2 ^ k`. -/
def bkmDivergingWitnessY (k : Nat) : Nat := 2 ^ k

/-! ## Part 1: Product-to-Exponential Bound & Monotonicity -/

/-- Elementary exponential inequality `1 + x ≤ 2 ^ x` for all `x : Nat`. -/
theorem elem_exp_bound (x : Nat) : 1 + x ≤ 2 ^ x := by
  induction x with
  | zero =>
    decide
  | succ x ih =>
    have hpow : 2 ^ (x + 1) = 2 ^ x * 2 := Nat.pow_succ 2 x
    omega

/-- Discrete BKM product-to-exponential bound:
    `∏_{k < n} (1 + W k) ≤ 2 ^ (∑_{k < n} W k)` with zero `n`-dependence in the exponent. -/
theorem bkm_prod_le_two_pow_sum (W : Nat → Nat) (n : Nat) :
    prodFactor W n ≤ 2 ^ (bkmSum W n) := by
  induction n with
  | zero =>
    simp [prodFactor, bkmSum]
  | succ n ih =>
    have helem : 1 + W n ≤ 2 ^ (W n) := elem_exp_bound (W n)
    have hmul : (1 + W n) * prodFactor W n ≤ 2 ^ (W n) * 2 ^ (bkmSum W n) :=
      Nat.mul_le_mul helem ih
    have hpow : 2 ^ (W n) * 2 ^ (bkmSum W n) = 2 ^ (W n + bkmSum W n) := by
      rw [← Nat.pow_add]
    have hcomm : W n + bkmSum W n = bkmSum W n + W n := Nat.add_comm (W n) (bkmSum W n)
    simp only [prodFactor, bkmSum]
    rw [← hcomm, ← hpow]
    exact hmul

/-- One-step monotonicity of `bkmSum`. -/
theorem bkm_sum_step_le (W : Nat → Nat) (n : Nat) :
    bkmSum W n ≤ bkmSum W (n + 1) := by
  simp [bkmSum]

/-- Additivity monotonicity: `bkmSum W m ≤ bkmSum W (m + k)` for all `m, k : Nat`. -/
theorem bkm_sum_mono_add (W : Nat → Nat) (m k : Nat) :
    bkmSum W m ≤ bkmSum W (m + k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hstep : bkmSum W (m + k) ≤ bkmSum W (m + k + 1) :=
      bkm_sum_step_le W (m + k)
    have heq : m + (k + 1) = m + k + 1 := by omega
    rw [heq]
    exact Nat.le_trans ih hstep

/-- General monotonicity of `bkmSum`: `m ≤ n → bkmSum W m ≤ bkmSum W n`. -/
theorem bkm_sum_mono (W : Nat → Nat) (m n : Nat) (h : m ≤ n) :
    bkmSum W m ≤ bkmSum W n := by
  have heq : m + (n - m) = n := by omega
  rw [← heq]
  exact bkm_sum_mono_add W m (n - m)

/-! ## Part 2: Homogeneous (f === 0) Gronwall, Continuation & Blow-Up Criterion -/

/-- Homogeneous (`f === 0`) discrete Gronwall product bound:
    if `∀ k, Y (k + 1) ≤ (1 + W k) * Y k`, then `∀ n, Y n ≤ prodFactor W n * Y 0`. -/
theorem bkm_gronwall_prod_bound (Y W : Nat → Nat) (hstep : bkmStepHyp Y W) :
    ∀ n : Nat, Y n ≤ prodFactor W n * Y 0 := by
  intro n
  induction n with
  | zero =>
    simp [prodFactor]
  | succ n ih =>
    have hk : Y (n + 1) ≤ (1 + W n) * Y n := hstep n
    have hmul : (1 + W n) * Y n ≤ (1 + W n) * (prodFactor W n * Y 0) :=
      Nat.mul_le_mul_left (1 + W n) ih
    have hassoc : (1 + W n) * (prodFactor W n * Y 0) =
        ((1 + W n) * prodFactor W n) * Y 0 := (Nat.mul_assoc (1 + W n) (prodFactor W n) (Y 0)).symm
    simp only [prodFactor]
    rw [← hassoc]
    exact Nat.le_trans hk hmul

/-- Homogeneous (`f === 0`) exponential BKM Gronwall bound:
    if `∀ k, Y (k + 1) ≤ (1 + W k) * Y k`, then `∀ n, Y n ≤ 2 ^ (bkmSum W n) * Y 0`. -/
theorem bkm_gronwall_exp_bound (Y W : Nat → Nat) (hstep : bkmStepHyp Y W) :
    ∀ n : Nat, Y n ≤ 2 ^ (bkmSum W n) * Y 0 := by
  intro n
  have hprod : Y n ≤ prodFactor W n * Y 0 := bkm_gronwall_prod_bound Y W hstep n
  have hexp : prodFactor W n ≤ 2 ^ (bkmSum W n) := bkm_prod_le_two_pow_sum W n
  have hmul : prodFactor W n * Y 0 ≤ 2 ^ (bkmSum W n) * Y 0 :=
    Nat.mul_le_mul_right (Y 0) hexp
  exact Nat.le_trans hprod hmul

/-- BKM Uniform Continuation Theorem:
    if the homogeneous step inequality holds and the BKM vorticity integral is uniformly
    bounded by `M`, then `Y n ≤ 2 ^ M * Y 0` for all `n` (no blow-up). -/
theorem bkm_uniform_continuation (Y W : Nat → Nat) (M : Nat)
    (hstep : bkmStepHyp Y W)
    (hbd : bkmIntegralBounded W M) :
    bkmContinuationClaim Y M := by
  intro n
  have hgron : Y n ≤ 2 ^ (bkmSum W n) * Y 0 := bkm_gronwall_exp_bound Y W hstep n
  have hpow : 2 ^ (bkmSum W n) ≤ 2 ^ M :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (hbd n)
  have hmul : 2 ^ (bkmSum W n) * Y 0 ≤ 2 ^ M * Y 0 :=
    Nat.mul_le_mul_right (Y 0) hpow
  exact Nat.le_trans hgron hmul

/-- BKM Contrapositive Blow-Up Criterion:
    if the homogeneous step inequality holds and `Y n` strictly exceeds `2 ^ M * Y 0`,
    then the discrete BKM vorticity integral strictly exceeds `M`. -/
theorem bkm_blowup_criterion (Y W : Nat → Nat) (M n : Nat)
    (hstep : bkmStepHyp Y W)
    (hblow : 2 ^ M * Y 0 < Y n) :
    M < bkmSum W n := by
  by_cases hle : bkmSum W n ≤ M
  · have hgron : Y n ≤ 2 ^ (bkmSum W n) * Y 0 := bkm_gronwall_exp_bound Y W hstep n
    have hpow : 2 ^ (bkmSum W n) ≤ 2 ^ M :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hle
    have hmul : 2 ^ (bkmSum W n) * Y 0 ≤ 2 ^ M * Y 0 :=
      Nat.mul_le_mul_right (Y 0) hpow
    have hcontr : Y n ≤ 2 ^ M * Y 0 := Nat.le_trans hgron hmul
    omega
  · omega

/-! ## Part 3: Layer 3 Non-Vacuity Witnesses & Forced-T^3 Isolation -/

/-- Layer 3 Pass-2 Non-Vacuity Witness (Continuation):
    concrete finite-integral non-zero trajectory (`W 0 = 2, W 1 = 1, W (k+2) = 0`,
    `M = 3`, `Y 0 = 5`) proving `∀ n, bkmSum W n ≤ 3` and `∀ n, Y n ≤ 40`. -/
theorem bkm_nonvacuous_continuation_witness :
    bkmFiniteWitnessW 0 = 2 ∧
    bkmFiniteWitnessW 1 = 1 ∧
    bkmFiniteWitnessY 0 = 5 ∧
    bkmStepHyp bkmFiniteWitnessY bkmFiniteWitnessW ∧
    bkmIntegralBounded bkmFiniteWitnessW 3 ∧
    bkmContinuationClaim bkmFiniteWitnessY 3 ∧
    (∀ n : Nat, bkmFiniteWitnessY n ≤ 40) := by
  have hstep : bkmStepHyp bkmFiniteWitnessY bkmFiniteWitnessW := by
    intro k
    match k with
    | 0 => decide
    | 1 => decide
    | _ + 2 => simp [bkmFiniteWitnessY, bkmFiniteWitnessW]
  have hbd : bkmIntegralBounded bkmFiniteWitnessW 3 := by
    intro n
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      have hconst : ∀ m : Nat, bkmSum bkmFiniteWitnessW (m + 2) = 3 := by
        intro m
        induction m with
        | zero => decide
        | succ m ih =>
          simp only [bkmSum, bkmFiniteWitnessW, Nat.add_zero]
          exact ih
      have hval : bkmSum bkmFiniteWitnessW (k + 3) = 3 := hconst (k + 1)
      omega
  have hcont : bkmContinuationClaim bkmFiniteWitnessY 3 :=
    bkm_uniform_continuation bkmFiniteWitnessY bkmFiniteWitnessW 3 hstep hbd
  have h40 : ∀ n : Nat, bkmFiniteWitnessY n ≤ 40 := by
    intro n
    have h := hcont n
    have heval : 2 ^ 3 * bkmFiniteWitnessY 0 = 40 := by decide
    omega
  exact ⟨rfl, rfl, rfl, hstep, hbd, hcont, h40⟩

/-- Layer 3 Pass-2 Non-Vacuity Witness (Divergence / Blow-Up Criterion):
    concrete diverging trajectory (`W k = 1`, `Y k = 2 ^ k`) proving `bkmSum W n = n`,
    so for every threshold `M` there exists `n` with `M < bkmSum W n`. -/
theorem bkm_nonvacuous_diverging_witness :
    (∀ n : Nat, bkmSum bkmDivergingWitnessW n = n) ∧
    bkmStepHyp bkmDivergingWitnessY bkmDivergingWitnessW ∧
    (∀ M : Nat, bkmIntegralDivergesPast bkmDivergingWitnessW M) := by
  have hsum : ∀ n : Nat, bkmSum bkmDivergingWitnessW n = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [bkmSum, bkmDivergingWitnessW]
      omega
  have hstep : bkmStepHyp bkmDivergingWitnessY bkmDivergingWitnessW := by
    intro k
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    simp only [bkmDivergingWitnessY, bkmDivergingWitnessW]
    omega
  have hdiv : ∀ M : Nat, bkmIntegralDivergesPast bkmDivergingWitnessW M := by
    intro M
    refine ⟨M + 1, ?_⟩
    have h := hsum (M + 1)
    omega
  exact ⟨hsum, hstep, hdiv⟩

/-- Layer 3 Forced-T^3 Isolation Theorem:
    any strictly positive external forcing injection `fInj > 0` yielding
    `yNext = (1 + wCurr) * yCurr + fInj` strictly breaks the homogeneous
    free `R^3` (`f === 0`) BKM step inequality. -/
theorem bkm_forced_t3_isolation_violation (yCurr wCurr yNext fInj : Nat)
    (hf : 0 < fInj)
    (hforced : yNext = (1 + wCurr) * yCurr + fInj) :
    ¬ (yNext ≤ (1 + wCurr) * yCurr) := by
  intro hhom
  omega

#print axioms NS.BKM.elem_exp_bound
#print axioms NS.BKM.bkm_prod_le_two_pow_sum
#print axioms NS.BKM.bkm_sum_step_le
#print axioms NS.BKM.bkm_sum_mono_add
#print axioms NS.BKM.bkm_sum_mono
#print axioms NS.BKM.bkm_gronwall_prod_bound
#print axioms NS.BKM.bkm_gronwall_exp_bound
#print axioms NS.BKM.bkm_uniform_continuation
#print axioms NS.BKM.bkm_blowup_criterion
#print axioms NS.BKM.bkm_nonvacuous_continuation_witness
#print axioms NS.BKM.bkm_nonvacuous_diverging_witness
#print axioms NS.BKM.bkm_forced_t3_isolation_violation

end NS.BKM
