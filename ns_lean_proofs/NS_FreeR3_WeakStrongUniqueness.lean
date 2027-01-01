/-
  NS_FreeR3_WeakStrongUniqueness.lean
  ==============================================================================
  Domain: FREE R^3 (f ≡ 0) — Clay / Fefferman Navier-Stokes Structural Track
  STRICTLY ISOLATED from Forced T^3 (StageAB).
  Compiler: Pure Lean 4.36.0 Core (ZERO Mathlib, ZERO sorry/admit/native_decide).

  honesty_note:
    This module formalizes exact discrete-time algebraic inequalities for the
    Serrin-Prodi-Lions weak-strong uniqueness principle and discrete Gronwall
    stability framework on free R^3 (f ≡ 0). It does NOT prove global existence
    of strong solutions for arbitrary large smooth data and does NOT solve the
    Clay Millennium Prize Problem for 3D Navier-Stokes on R^3.

  Layer 3 (Formal Statement Review):
    - Pass 1 (Separation): Target predicates and definitions (prodFactor,
      wsuRelativeEnergyStep, prodiSerrinStretchBound, wsuGronwallTrajectory)
      are declared separately from the algebraic proof lemmas below.
    - Pass 2 (Non-Vacuity & Domain Isolation): Explicit non-vacuous witnesses
      for (a) a non-trivial growth schedule g k = 2 + k with E 0 = 0 forcing
      E 5 = 0, (b) a nonzero perturbation E 0 = 3 with g = [1, 2, 0, ...]
      achieving exact tight saturation prodFactor g 3 * 3 = 18, and (c) strict
      breakdown of weak-strong uniqueness under Forced T^3 forcing mismatch
      (Δf > 0).
-/

namespace NS.WSU

/-! ## Section 1: Layer 3 Separated Target Predicates & Growth Product -/

/-- Cumulative discrete Gronwall product factor:
    `prodFactor g 0 = 1`, `prodFactor g (n + 1) = (1 + g n) * prodFactor g n`. -/
def prodFactor (g : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => (1 + g n) * prodFactor g n

/-- One-step discrete relative energy inequality between a Leray-Hopf weak
    solution and a strong solution on free `R^3` (`f ≡ 0`):
    `E_next + D_visc ≤ E + S_diff`. -/
def wsuRelativeEnergyStep (E E_next D_visc S_diff : Nat) : Prop :=
  E_next + D_visc ≤ E + S_diff

/-- Discrete Prodi-Serrin stretching / perturbation absorption bound:
    `S_diff ≤ g * E + D_visc`. -/
def prodiSerrinStretchBound (S_diff D_visc g E : Nat) : Prop :=
  S_diff ≤ g * E + D_visc

/-- Discrete Gronwall trajectory recurrence:
    `E (k + 1) ≤ (1 + g k) * E k` for all `k`. -/
def wsuGronwallTrajectory (E g : Nat → Nat) : Prop :=
  ∀ k, E (k + 1) ≤ (1 + g k) * E k

/-! ## Section 2: Core Weak-Strong Uniqueness & Discrete Gronwall Theorems -/

/-- Theorem 1: Viscous margin absorption turns a relative energy step and a
    Prodi-Serrin stretching bound into a one-step Gronwall inequality. -/
theorem wsu_viscous_margin_absorbs_perturbation
    (E E_next D_visc S_diff g : Nat)
    (hstep : wsuRelativeEnergyStep E E_next D_visc S_diff)
    (hbound : prodiSerrinStretchBound S_diff D_visc g E) :
    E_next ≤ (1 + g) * E := by
  unfold wsuRelativeEnergyStep at hstep
  unfold prodiSerrinStretchBound at hbound
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Theorem 2: When the perturbation stretching term is fully dominated by the
    viscous dissipation (`S_diff ≤ D_visc`), relative energy contracts. -/
theorem wsu_dissipative_contraction
    (E E_next D_visc S_diff : Nat)
    (hstep : wsuRelativeEnergyStep E E_next D_visc S_diff)
    (hdom : S_diff ≤ D_visc) :
    E_next ≤ E := by
  unfold wsuRelativeEnergyStep at hstep
  omega

/-- Theorem 3: Discrete Gronwall product bound obtained by induction over steps. -/
theorem gronwall_step_product_bound
    (E g : Nat → Nat)
    (hgron : wsuGronwallTrajectory E g) :
    ∀ n, E n ≤ prodFactor g n * E 0 := by
  intro n
  induction n with
  | zero =>
    simp [prodFactor]
  | succ k ih =>
    have hk : E (k + 1) ≤ (1 + g k) * E k := hgron k
    have hmul : (1 + g k) * E k ≤ (1 + g k) * (prodFactor g k * E 0) :=
      Nat.mul_le_mul_left (1 + g k) ih
    have hstep : E (k + 1) ≤ (1 + g k) * (prodFactor g k * E 0) :=
      Nat.le_trans hk hmul
    rw [prodFactor, Nat.mul_assoc]
    exact hstep

/-- Theorem 4: Under any discrete Gronwall trajectory, zero initial relative
    energy remains identically zero for all steps. -/
theorem gronwall_zero_init_stays_zero
    (E g : Nat → Nat)
    (hgron : wsuGronwallTrajectory E g)
    (hE0 : E 0 = 0) :
    ∀ n, E n = 0 := by
  intro n
  have hbound : E n ≤ prodFactor g n * E 0 :=
    gronwall_step_product_bound E g hgron n
  rw [hE0, Nat.mul_zero] at hbound
  omega

/-- Theorem 5: Serrin-Prodi-Lions weak-strong uniqueness in the discrete
    Leray-Hopf class: identical initial data (`E 0 = 0`) with step-wise
    relative energy and Prodi-Serrin bounds forces `E n = 0` for all `n`. -/
theorem wsu_strong_solution_unique_in_leray_hopf_class
    (E D_visc S_diff g : Nat → Nat)
    (hstep : ∀ k, wsuRelativeEnergyStep (E k) (E (k + 1)) (D_visc k) (S_diff k))
    (hbound : ∀ k, prodiSerrinStretchBound (S_diff k) (D_visc k) (g k) (E k))
    (hE0 : E 0 = 0) :
    ∀ n, E n = 0 := by
  have hgron : wsuGronwallTrajectory E g := by
    intro k
    exact wsu_viscous_margin_absorbs_perturbation
      (E k) (E (k + 1)) (D_visc k) (S_diff k) (g k) (hstep k) (hbound k)
  exact gronwall_zero_init_stays_zero E g hgron hE0

/-- Theorem 6: Uniform growth cap `g k ≤ G` implies the cumulative product
    factor is bounded by `(1 + G) ^ n`. -/
theorem gronwall_uniform_growth_pow
    (g : Nat → Nat) (G : Nat)
    (hcap : ∀ k, g k ≤ G) :
    ∀ n, prodFactor g n ≤ (1 + G) ^ n := by
  intro n
  induction n with
  | zero =>
    simp [prodFactor]
  | succ k ih =>
    have hk : 1 + g k ≤ 1 + G := Nat.add_le_add_left (hcap k) 1
    have hmul : (1 + g k) * prodFactor g k ≤ (1 + G) * (1 + G) ^ k :=
      Nat.mul_le_mul hk ih
    rw [prodFactor, Nat.pow_succ, Nat.mul_comm ((1 + G) ^ k) (1 + G)]
    exact hmul

/-- Theorem 7: Uniform exponential envelope for discrete Gronwall trajectories
    under a uniform growth bound `g k ≤ G`. -/
theorem wsu_uniform_exponential_envelope
    (E g : Nat → Nat) (G : Nat)
    (hgron : wsuGronwallTrajectory E g)
    (hcap : ∀ k, g k ≤ G) :
    ∀ n, E n ≤ (1 + G) ^ n * E 0 := by
  intro n
  have h1 : E n ≤ prodFactor g n * E 0 :=
    gronwall_step_product_bound E g hgron n
  have h2 : prodFactor g n ≤ (1 + G) ^ n :=
    gronwall_uniform_growth_pow g G hcap n
  exact Nat.le_trans h1 (Nat.mul_le_mul_right (E 0) h2)

/-- Theorem 8: Monotonicity of `prodFactor` in the step-wise growth schedule. -/
theorem wsu_monotone_in_growth_factor
    (g₁ g₂ : Nat → Nat)
    (hle : ∀ k, g₁ k ≤ g₂ k) :
    ∀ n, prodFactor g₁ n ≤ prodFactor g₂ n := by
  intro n
  induction n with
  | zero =>
    simp [prodFactor]
  | succ k ih =>
    have hk : 1 + g₁ k ≤ 1 + g₂ k := Nat.add_le_add_left (hle k) 1
    rw [prodFactor, prodFactor]
    exact Nat.mul_le_mul hk ih

/-- Theorem 9: Identically zero growth preserves the unit product factor and
    keeps every step bounded by the initial relative energy gap `E 0`. -/
theorem wsu_zero_growth_preserves_initial_gap
    (E g : Nat → Nat)
    (hzero : ∀ k, g k = 0) :
    ∀ n, prodFactor g n = 1 ∧ (wsuGronwallTrajectory E g → E n ≤ E 0) := by
  intro n
  have hpf : prodFactor g n = 1 := by
    induction n with
    | zero =>
      simp [prodFactor]
    | succ k ih =>
      rw [prodFactor, hzero k, ih]
  refine ⟨hpf, ?_⟩
  intro hgron
  have hbound : E n ≤ prodFactor g n * E 0 :=
    gronwall_step_product_bound E g hgron n
  rw [hpf, Nat.one_mul] at hbound
  exact hbound

/-- Theorem 10: Continuous-dependence / perturbation stability window over a
    finite horizon `N` with initial tolerance `eps` and final tolerance `tol`. -/
theorem wsu_perturbation_stability_window
    (E g : Nat → Nat) (eps tol N : Nat)
    (hgron : wsuGronwallTrajectory E g)
    (hinit : E 0 ≤ eps)
    (hwin : prodFactor g N * eps ≤ tol) :
    E N ≤ tol := by
  have h1 : E N ≤ prodFactor g N * E 0 :=
    gronwall_step_product_bound E g hgron N
  have h2 : prodFactor g N * E 0 ≤ prodFactor g N * eps :=
    Nat.mul_le_mul_left (prodFactor g N) hinit
  exact Nat.le_trans h1 (Nat.le_trans h2 hwin)

/-! ## Section 3: Layer 3 Non-Vacuous Witnesses & Forced-T^3 Isolation Guard -/

/-- Sample growth schedule for tight saturation witness: `[1, 2, 0, 0, ...]`. -/
def sampleGrowth : Nat → Nat :=
  fun k => if k = 0 then 1 else if k = 1 then 2 else 0

/-- Sample saturated trajectory starting from `E 0 = 3`: `[3, 6, 18, 18, ...]`. -/
def sampleSatE : Nat → Nat
  | 0 => 3
  | 1 => 6
  | _ => 18

/-- Theorem 11: Layer 3 Pass 2 non-vacuity and non-tautology witness proving:
    (a) a concrete non-trivial growth schedule `g k = 2 + k` with `E 0 = 0`
        forces `E 5 = 0`, and
    (b) a concrete nonzero perturbation `E 0 = 3` with
        `g = fun k => if k = 0 then 1 else if k = 1 then 2 else 0`
        achieves exact tight saturation `prodFactor g 3 * 3 = 18` while
        satisfying `wsuGronwallTrajectory`. -/
theorem witness_wsu_zero_and_nonzero_stability :
    (∀ E : Nat → Nat,
      wsuGronwallTrajectory E (fun k => 2 + k) → E 0 = 0 → E 5 = 0) ∧
    (wsuGronwallTrajectory sampleSatE sampleGrowth ∧
      sampleSatE 0 = 3 ∧
      prodFactor sampleGrowth 3 * 3 = 18 ∧
      sampleSatE 3 = 18) := by
  refine ⟨?_, ?_⟩
  · intro E hgron hE0
    exact gronwall_zero_init_stays_zero E (fun k => 2 + k) hgron hE0 5
  · refine ⟨?_, rfl, ?_, rfl⟩
    · intro k
      match k with
      | 0 => simp [sampleSatE, sampleGrowth]
      | 1 => simp [sampleSatE, sampleGrowth]
      | 2 => simp [sampleSatE, sampleGrowth]
      | n + 3 => simp [sampleSatE, sampleGrowth]
    · simp [prodFactor, sampleGrowth]

/-- Theorem 12: Layer 3 Pass 2 Forced-T^3 isolation witness proving that if an
    external forcing mismatch `Δf > 0` enters the relative energy step
    (`E 0 = 0`, `E 1 = Δf`), then `E 1 > 0` and weak-strong uniqueness fails
    unless forcing matches identically (`f₁ = f₂`, e.g., free `R^3` with `f ≡ 0`). -/
theorem forced_t3_forcing_mismatch_breaks_wsu
    (E : Nat → Nat) (df : Nat)
    (hdf : 0 < df)
    (hE0 : E 0 = 0)
    (hE1 : E 1 = df) :
    0 < E 1 ∧ ¬ (∀ n, E n = 0) ∧ (∀ g : Nat → Nat, ¬ wsuGronwallTrajectory E g) := by
  refine ⟨?_, ?_, ?_⟩
  · omega
  · intro hall
    have hzero : E 1 = 0 := hall 1
    omega
  · intro g hgron
    have h1 : E 1 ≤ (1 + g 0) * E 0 := hgron 0
    rw [hE0, Nat.mul_zero, hE1] at h1
    omega

end NS.WSU

/-! ## Section 4: Axiom Footprint Audit (All 12 Public Theorems) -/

#print axioms NS.WSU.wsu_viscous_margin_absorbs_perturbation
#print axioms NS.WSU.wsu_dissipative_contraction
#print axioms NS.WSU.gronwall_step_product_bound
#print axioms NS.WSU.gronwall_zero_init_stays_zero
#print axioms NS.WSU.wsu_strong_solution_unique_in_leray_hopf_class
#print axioms NS.WSU.gronwall_uniform_growth_pow
#print axioms NS.WSU.wsu_uniform_exponential_envelope
#print axioms NS.WSU.wsu_monotone_in_growth_factor
#print axioms NS.WSU.wsu_zero_growth_preserves_initial_gap
#print axioms NS.WSU.wsu_perturbation_stability_window
#print axioms NS.WSU.witness_wsu_zero_and_nonzero_stability
#print axioms NS.WSU.forced_t3_forcing_mismatch_breaks_wsu
