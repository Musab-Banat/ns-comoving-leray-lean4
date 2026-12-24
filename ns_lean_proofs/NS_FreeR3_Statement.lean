/-!
# Free R^3 (f === 0) Sub-Problem — Layer 3 Formal Statement & Non-Vacuity Review

Branch: neon/forced-t3-stage-ab | Directory: ns_lean_proofs/
Toolchain: leanprover/lean4:v4.36.0 (pure Lean 4 Core, ZERO Mathlib)

honesty_note:
لم أثبت المسألة.
This file implements **Layer 3 (Formal Statement Review)** for the unforced 3D
Navier-Stokes equations on free R^3 (f === 0), strictly separating target theorem
statement predicates from proof modules and strictly isolating the Forced T^3
(f != 0, StageAB) regime.

It provides:
  (1) Clean algebraic/structural predicates for Clay/Fefferman free R^3 (f === 0):
      finite-energy smooth initial data, zero forcing, global regularity,
      finite-time blow-up, and the Forced T^3 regime predicate;
  (2) Layer 3 Pass-2 non-vacuity and non-tautology guard theorems:
      - trivial zero-state witness satisfies zero forcing and global regularity;
      - non-trivial finite-energy initial datum witness exists;
      - mutual exclusion of global regularity and finite-time blow-up;
      - explicit domain isolation proving Forced T^3 (f != 0) does NOT satisfy
        the free R^3 zero-forcing hypothesis;
      - non-circularity / strict implication guard showing `¬ blowUp` does not
        tautologically imply `globalRegularity`;
      - necessity of zero forcing for the Clay/Fefferman regime;
      - independent satisfiability of both dichotomy branches as predicates.
These structural statement checks do NOT solve the Clay Millennium Problem.
-/

namespace NS.Statement

def honesty_note : String :=
  "Free R^3 (f == 0) NS.Statement: Layer 3 formal statement predicates and Pass-2 non-vacuity/isolation guards in pure Lean 4.36.0 Core (zero Mathlib). Does NOT solve the Clay Millennium Problem."

/-- Domain tag distinguishing unforced free R^3 from forced periodic T^3. -/
inductive DomainTag where
  | freeR3
  | forcedT3
  deriving DecidableEq, Repr

/-- Abstract finite-energy initial datum record for statement-layer auditing. -/
structure InitialData where
  amplitudeSq : Int
  energy      : Int
  isSmooth    : Bool
  hasDecay    : Bool
  deriving DecidableEq, Repr

/-- Finite-energy smooth initial datum predicate (Clay/Fefferman input class). -/
def isFiniteEnergySmooth (u0 : InitialData) : Prop :=
  0 ≤ u0.amplitudeSq ∧ 0 ≤ u0.energy ∧ u0.isSmooth = true ∧ u0.hasDecay = true

/-- Abstract trajectory record separating forcing, domain, and regularity status. -/
structure Trajectory where
  domain        : DomainTag
  u0            : InitialData
  forcingNormSq : Int
  /-- Finite bound on the solution's global regularity functional (if any). -/
  globalBound   : Option Int
  /-- Finite blow-up time marker (if a singularity occurs in finite time). -/
  blowUpTime    : Option Int
  deriving DecidableEq, Repr

/-- Zero-forcing condition `f === 0` expressed via non-negative forcing norm squared. -/
def isZeroForcing (tr : Trajectory) : Prop :=
  tr.forcingNormSq = 0

/-- Global regularity predicate: a finite non-negative global bound exists and no blow-up occurs. -/
def hasGlobalRegularity (tr : Trajectory) : Prop :=
  (∃ B : Int, 0 ≤ B ∧ tr.globalBound = some B) ∧ tr.blowUpTime = none

/-- Finite-time blow-up predicate: a strictly positive finite blow-up time exists and no global bound holds. -/
def hasFiniteTimeBlowUp (tr : Trajectory) : Prop :=
  (∃ T : Int, 0 < T ∧ tr.blowUpTime = some T) ∧ tr.globalBound = none

/-- Clay/Fefferman free R^3 (f === 0) trajectory regime predicate. -/
def isFreeR3Trajectory (tr : Trajectory) : Prop :=
  tr.domain = DomainTag.freeR3 ∧ isFiniteEnergySmooth tr.u0 ∧ isZeroForcing tr

/-- Forced T^3 (f != 0, StageAB) trajectory regime predicate — strictly isolated. -/
def isForcedT3Trajectory (tr : Trajectory) : Prop :=
  tr.domain = DomainTag.forcedT3 ∧ 0 < tr.forcingNormSq

/-- Target statement predicate for global regularity (separated from any proof). -/
def ClayGlobalRegularityClaim (admissible : Trajectory → Prop) : Prop :=
  ∀ tr : Trajectory, admissible tr → hasGlobalRegularity tr

/-- Target statement predicate for finite-time blow-up (separated from any proof). -/
def ClayFiniteTimeBlowUpClaim (admissible : Trajectory → Prop) : Prop :=
  ∃ tr : Trajectory, admissible tr ∧ hasFiniteTimeBlowUp tr

/-- Trivial zero-state initial datum. -/
def zeroDatum : InitialData :=
  { amplitudeSq := 0, energy := 0, isSmooth := true, hasDecay := true }

/-- Trivial zero-state free R^3 trajectory witness. -/
def zeroTrajectory : Trajectory :=
  { domain := DomainTag.freeR3
    u0 := zeroDatum
    forcingNormSq := 0
    globalBound := some 0
    blowUpTime := none }

/-- Non-trivial finite-energy smooth initial datum witness (energy = 1, amplitudeSq = 1). -/
def nontrivialDatum : InitialData :=
  { amplitudeSq := 1, energy := 1, isSmooth := true, hasDecay := true }

/-- Concrete Forced T^3 trajectory witness with strictly positive forcing (`forcingNormSq = 4`). -/
def forcedT3Witness : Trajectory :=
  { domain := DomainTag.forcedT3
    u0 := nontrivialDatum
    forcingNormSq := 4
    globalBound := none
    blowUpTime := none }

/-- Indeterminate trajectory witness: neither global regularity nor finite-time blow-up. -/
def indeterminateWitness : Trajectory :=
  { domain := DomainTag.freeR3
    u0 := nontrivialDatum
    forcingNormSq := 0
    globalBound := none
    blowUpTime := none }

/-- Abstract finite-time blow-up witness (shows the blow-up predicate itself is non-vacuous). -/
def abstractBlowUpWitness : Trajectory :=
  { domain := DomainTag.freeR3
    u0 := nontrivialDatum
    forcingNormSq := 0
    globalBound := none
    blowUpTime := some 1 }

/-- Guard 1: Trivial zero-state witness satisfies zero forcing, free R^3 domain, and global regularity. -/
theorem zero_state_satisfies_zero_forcing_and_regularity :
    isFreeR3Trajectory zeroTrajectory ∧ hasGlobalRegularity zeroTrajectory := by
  refine ⟨⟨rfl, ?_, rfl⟩, ⟨⟨0, by decide, rfl⟩, rfl⟩⟩
  exact ⟨by decide, by decide, rfl, rfl⟩

/-- Guard 2: A non-trivial finite-energy smooth initial datum witness exists (domain is non-empty). -/
theorem nontrivial_finite_energy_datum_exists :
    ∃ u0 : InitialData, isFiniteEnergySmooth u0 ∧ 0 < u0.energy ∧ 0 < u0.amplitudeSq := by
  refine ⟨nontrivialDatum, ?_, by decide, by decide⟩
  exact ⟨by decide, by decide, rfl, rfl⟩

/-- Guard 3: Global regularity and finite-time blow-up are mutually exclusive for every trajectory. -/
theorem global_regularity_and_blowup_mutually_exclusive (tr : Trajectory) :
    ¬ (hasGlobalRegularity tr ∧ hasFiniteTimeBlowUp tr) := by
  intro ⟨⟨⟨_, _, hBound⟩, _⟩, ⟨_, hNoBound⟩⟩
  rw [hBound] at hNoBound
  cases hNoBound

/-- Guard 4: Concrete Forced T^3 (f != 0) witness does NOT satisfy free R^3 zero forcing. -/
theorem forced_t3_not_free_r3_zero_forcing :
    isForcedT3Trajectory forcedT3Witness ∧ ¬ isZeroForcing forcedT3Witness := by
  refine ⟨⟨rfl, by decide⟩, ?_⟩
  intro hZero
  unfold isZeroForcing forcedT3Witness at hZero
  dsimp at hZero
  omega

/-- Guard 5: Universal domain isolation — no Forced T^3 trajectory satisfies the free R^3 predicate. -/
theorem forced_t3_domain_isolation_universal (tr : Trajectory) :
    isForcedT3Trajectory tr → ¬ isFreeR3Trajectory tr := by
  intro ⟨hDom, hForcePos⟩ ⟨hFreeDom, _, hZero⟩
  rw [hDom] at hFreeDom
  cases hFreeDom

/-- Guard 6: Non-circularity / strict implication guard.
    Global regularity strictly implies not-blow-up, whereas not-blow-up does NOT tautologically
    imply global regularity (witnessed by `indeterminateWitness`). -/
theorem regularity_implies_not_blowup_noncircular :
    (∀ tr : Trajectory, hasGlobalRegularity tr → ¬ hasFiniteTimeBlowUp tr) ∧
    (∃ tr : Trajectory, ¬ hasFiniteTimeBlowUp tr ∧ ¬ hasGlobalRegularity tr) := by
  refine ⟨?_, ?_⟩
  · intro tr hReg hBlow
    exact global_regularity_and_blowup_mutually_exclusive tr ⟨hReg, hBlow⟩
  · refine ⟨indeterminateWitness, ?_, ?_⟩
    · intro ⟨⟨T, _, hT⟩, _⟩
      unfold indeterminateWitness at hT
      cases hT
    · intro ⟨⟨B, _, hB⟩, _⟩
      unfold indeterminateWitness at hB
      cases hB

/-- Guard 7: Zero forcing (`forcingNormSq = 0`) is strictly necessary for the free R^3 regime. -/
theorem zero_forcing_necessary_for_clay_regime (tr : Trajectory) :
    isFreeR3Trajectory tr → tr.forcingNormSq = 0 := by
  intro ⟨_, _, hZero⟩
  exact hZero

/-- Guard 8: Both branches of the Clay dichotomy predicate are individually satisfiable
    on admissible-shaped free R^3 records (proving the statement layer is neither vacuous nor inconsistent). -/
theorem clay_statement_dichotomy_consistent :
    (∃ tr : Trajectory, isFreeR3Trajectory tr ∧ hasGlobalRegularity tr) ∧
    (∃ tr : Trajectory, isFreeR3Trajectory tr ∧ hasFiniteTimeBlowUp tr) := by
  refine ⟨⟨zeroTrajectory, zero_state_satisfies_zero_forcing_and_regularity⟩, ?_⟩
  refine ⟨abstractBlowUpWitness, ⟨rfl, ⟨by decide, by decide, rfl, rfl⟩, rfl⟩, ?_⟩
  exact ⟨⟨1, by decide, rfl⟩, rfl⟩

#print axioms NS.Statement.zero_state_satisfies_zero_forcing_and_regularity
#print axioms NS.Statement.nontrivial_finite_energy_datum_exists
#print axioms NS.Statement.global_regularity_and_blowup_mutually_exclusive
#print axioms NS.Statement.forced_t3_not_free_r3_zero_forcing
#print axioms NS.Statement.forced_t3_domain_isolation_universal
#print axioms NS.Statement.regularity_implies_not_blowup_noncircular
#print axioms NS.Statement.zero_forcing_necessary_for_clay_regime
#print axioms NS.Statement.clay_statement_dichotomy_consistent

end NS.Statement
