/-!
# Free R^3 (f === 0) Sub-Problem — CKN Partial Regularity & Prodi-Serrin Scaling

Branch: neon/forced-t3-stage-ab | Directory: ns_lean_proofs/
Toolchain: leanprover/lean4:v4.36.0 (pure Lean 4 Core, ZERO Mathlib)

honesty_note:
لم أثبت المسألة.
This file belongs strictly to the **unforced free R^3 (f === 0, Clay/Fefferman)**
track and implements **Layer 3 (Formal Statement Review)** by separating target
statement predicates from supporting algebraic lemmas and including explicit
non-vacuity and Forced-T^3 isolation guards.

It covers:
  (1) **Prodi-Serrin critical scaling balance** (`2/p + 3/q = 1` cleared to
      `2 * q + 3 * p = p * q` over `Nat` with `p > 0, q > 0`):
      - subcritical / critical / supercritical trichotomy;
      - exact critical witnesses `(p, q) = (4, 6)` and `(3, 9)`;
      - `L^3_x` endpoint barrier: `q ≤ 3` is strictly supercritical for every
        finite `p > 0` (`q > 3` is strictly necessary for finite `p`);
      - monotonicity in both `p` and `q` preserving subcriticality.
  (2) **CKN (Caffarelli-Kohn-Nirenberg) parabolic cylinder epsilon-regularity
      iteration** (scaled exact `Nat` quantities `C(k), D(k)` at dyadic radius
      `theta^k r` with zero forcing `f === 0`):
      - one-step halving contraction;
      - iterated `k`-step Morrey/Campanato decay by induction on `k`;
      - threshold preservation inside `eps_CKN`;
      - Layer 3 Pass-2 non-vacuity and non-tautology witness (`8 -> 4 -> 2 -> 1`);
      - explicit Forced-T^3 isolation lemma showing any positive forcing
        injection `F_inj > 0` breaks the homogeneous CKN halving bound.

These structural scaling and discrete iteration results do NOT prove global
regularity for arbitrary large smooth data on free R^3 (f === 0) and do NOT
solve the Clay Millennium Problem.
-/

namespace NS.CKN

def honesty_note : String :=
  "Free R^3 (f == 0) NS.CKN: Prodi-Serrin scaling balance and CKN parabolic cylinder epsilon-regularity iteration in pure Lean 4.36.0 Core (zero Mathlib). Strictly isolated from Forced T^3. Does NOT solve the Clay Millennium Problem."

/-! ## Layer 3 Statement Predicates (Separated from Proofs) -/

/-- Cleared-denominator Prodi-Serrin subcritical-or-critical predicate:
    `2/p + 3/q ≤ 1`, i.e., `2 * q + 3 * p ≤ p * q` for positive `p, q : Nat`. -/
def isPSSubcritical (p q : Nat) : Prop :=
  0 < p ∧ 0 < q ∧ 2 * q + 3 * p ≤ p * q

/-- Cleared-denominator Prodi-Serrin exact critical balance:
    `2/p + 3/q = 1`, i.e., `2 * q + 3 * p = p * q` for positive `p, q : Nat`. -/
def isPSCritical (p q : Nat) : Prop :=
  0 < p ∧ 0 < q ∧ 2 * q + 3 * p = p * q

/-- Cleared-denominator Prodi-Serrin strictly supercritical predicate:
    `2/p + 3/q > 1`, i.e., `p * q < 2 * q + 3 * p` for positive `p, q : Nat`. -/
def isPSSupercritical (p q : Nat) : Prop :=
  0 < p ∧ 0 < q ∧ p * q < 2 * q + 3 * p

/-- Homogeneous (`f === 0`) one-step CKN parabolic cylinder halving contraction. -/
def cknOneStepContraction (cCurr dCurr cNext dNext : Nat) : Prop :=
  2 * (cNext + dNext) ≤ cCurr + dCurr

/-- Homogeneous (`f === 0`) iterated CKN contraction across all dyadic scales `k`. -/
def cknSequenceContracts (C D : Nat → Nat) : Prop :=
  ∀ k : Nat, cknOneStepContraction (C k) (D k) (C (k + 1)) (D (k + 1))

/-- Target statement predicate for trapped CKN Morrey/Campanato decay. -/
def cknTrappedDecayClaim (C D : Nat → Nat) (epsCKN : Nat) : Prop :=
  ∀ k : Nat, 2 ^ k * (C k + D k) ≤ epsCKN

/-- Concrete Layer 3 non-vacuity witness sequence for `C` (`4, 2, 1, 0, 0, ...`). -/
def cknWitnessC : Nat → Nat
  | 0 => 4
  | 1 => 2
  | 2 => 1
  | _ => 0

/-- Concrete Layer 3 non-vacuity witness sequence for `D` (`4, 2, 1, 1, 0, ...`). -/
def cknWitnessD : Nat → Nat
  | 0 => 4
  | 1 => 2
  | 2 => 1
  | 3 => 1
  | _ => 0

/-! ## Part 1: Prodi-Serrin Critical Scaling Balance -/

/-- Exact trichotomy for positive exponents `(p, q)`: every pair is subcritical-or-critical
    or strictly supercritical, and critically balanced pairs satisfy both `isPSSubcritical`
    and `¬ isPSSupercritical`. -/
theorem prodi_serrin_trichotomy (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    (isPSSubcritical p q ∧ ¬ isPSSupercritical p q) ∨
    (isPSSupercritical p q ∧ ¬ isPSSubcritical p q) := by
  by_cases h : 2 * q + 3 * p ≤ p * q
  · left
    refine ⟨⟨hp, hq, h⟩, ?_⟩
    intro ⟨_, _, hsup⟩
    omega
  · right
    have hsup : p * q < 2 * q + 3 * p := by omega
    refine ⟨⟨hp, hq, hsup⟩, ?_⟩
    intro ⟨_, _, hsub⟩
    omega

/-- Equivalence: exact critical balance holds iff the pair is subcritical-or-critical
    and fails the strict subcritical inequality `2 * q + 3 * p < p * q`. -/
theorem prodi_serrin_critical_iff_boundary (p q : Nat) :
    isPSCritical p q ↔
      isPSSubcritical p q ∧ ¬ (2 * q + 3 * p < p * q) := by
  constructor
  · intro ⟨hp, hq, heq⟩
    exact ⟨⟨hp, hq, by omega⟩, by omega⟩
  · intro ⟨⟨hp, hq, hle⟩, hnot⟩
    exact ⟨hp, hq, by omega⟩

/-- Exact critical witness `(p, q) = (4, 6)`: `2*6 + 3*4 = 24 = 4*6`. -/
theorem prodi_serrin_critical_witness_4_6 : isPSCritical 4 6 := by
  refine ⟨by decide, by decide, by decide⟩

/-- Exact critical witness `(p, q) = (3, 9)`: `2*9 + 3*3 = 27 = 3*9`. -/
theorem prodi_serrin_critical_witness_3_9 : isPSCritical 3 9 := by
  refine ⟨by decide, by decide, by decide⟩

/-- Classical `L^3_x` endpoint barrier: for any finite `p > 0` and any `q ≤ 3`,
    the pair `(p, q)` is strictly supercritical and can NEVER satisfy the
    Prodi-Serrin critical balance `2 * q + 3 * p = p * q`.
    Hence `q > 3` is strictly necessary for finite `p`. -/
theorem prodi_serrin_l3_endpoint_barrier (p q : Nat) (hp : 0 < p) (hqpos : 0 < q) (hq3 : q ≤ 3) :
    isPSSupercritical p q ∧ ¬ isPSCritical p q := by
  have hmul : p * q ≤ p * 3 := Nat.mul_le_mul_left p hq3
  have hlt : p * q < 2 * q + 3 * p := by omega
  refine ⟨⟨hp, hqpos, hlt⟩, ?_⟩
  intro ⟨_, _, heq⟩
  omega

/-- Monotonicity in time exponent `p`: raising `p` preserves `isPSSubcritical`. -/
theorem prodi_serrin_monotone_p (p p' q : Nat)
    (hsub : isPSSubcritical p q) (hpp' : p ≤ p') :
    isPSSubcritical p' q := by
  rcases hsub with ⟨hp, hq, hle⟩
  have hq3 : 3 ≤ q := by
    by_cases h : q ≤ 2
    · have hm : p * q ≤ p * 2 := Nat.mul_le_mul_left p h
      omega
    · omega
  have hstep : 3 * (p' - p) ≤ q * (p' - p) := Nat.mul_le_mul_right (p' - p) hq3
  have hp_eq : p + (p' - p) = p' := by omega
  have hdist1 : 3 * p' = 3 * p + 3 * (p' - p) := by
    have : 3 * (p + (p' - p)) = 3 * p + 3 * (p' - p) := Nat.mul_add 3 p (p' - p)
    rwa [hp_eq] at this
  have hdist2 : p' * q = p * q + (p' - p) * q := by
    have : (p + (p' - p)) * q = p * q + (p' - p) * q := Nat.add_mul p (p' - p) q
    rwa [hp_eq] at this
  have hcomm : (p' - p) * q = q * (p' - p) := Nat.mul_comm (p' - p) q
  refine ⟨by omega, hq, ?_⟩
  omega

/-- Monotonicity in space exponent `q`: raising `q` preserves `isPSSubcritical`. -/
theorem prodi_serrin_monotone_q (p q q' : Nat)
    (hsub : isPSSubcritical p q) (hqq' : q ≤ q') :
    isPSSubcritical p q' := by
  rcases hsub with ⟨hp, hq, hle⟩
  have hp2 : 2 ≤ p := by
    by_cases h : p ≤ 1
    · have hm : p * q ≤ 1 * q := Nat.mul_le_mul_right q h
      omega
    · omega
  have hstep : 2 * (q' - q) ≤ p * (q' - q) := Nat.mul_le_mul_right (q' - q) hp2
  have hq_eq : q + (q' - q) = q' := by omega
  have hdist1 : 2 * q' = 2 * q + 2 * (q' - q) := by
    have : 2 * (q + (q' - q)) = 2 * q + 2 * (q' - q) := Nat.mul_add 2 q (q' - q)
    rwa [hq_eq] at this
  have hdist2 : p * q' = p * q + p * (q' - q) := by
    have : p * (q + (q' - q)) = p * q + p * (q' - q) := Nat.mul_add p q (q' - q)
    rwa [hq_eq] at this
  refine ⟨hp, by omega, ?_⟩
  omega

/-! ## Part 2: CKN Parabolic Cylinder Epsilon-Regularity Iteration -/

/-- One-step CKN contraction yields exact halving and monotone non-increase. -/
theorem ckn_onestep_halving (cCurr dCurr cNext dNext : Nat)
    (hstep : cknOneStepContraction cCurr dCurr cNext dNext) :
    2 * (cNext + dNext) ≤ cCurr + dCurr ∧ cNext + dNext ≤ cCurr + dCurr := by
  unfold cknOneStepContraction at hstep
  exact ⟨hstep, by omega⟩

/-- Iterated `k`-step Morrey/Campanato decay by induction on `k`:
    if every dyadic step halves the scaled energy `C(j) + D(j)`, then
    `2^k * (C k + D k) ≤ C 0 + D 0` for all `k : Nat`. -/
theorem ckn_iterated_morrey_decay (C D : Nat → Nat)
    (hcont : cknSequenceContracts C D) :
    ∀ k : Nat, 2 ^ k * (C k + D k) ≤ C 0 + D 0 := by
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hstep : 2 * (C (k + 1) + D (k + 1)) ≤ C k + D k := hcont k
    have hmul : 2 ^ k * (2 * (C (k + 1) + D (k + 1))) ≤ 2 ^ k * (C k + D k) :=
      Nat.mul_le_mul_left (2 ^ k) hstep
    have hpow : 2 ^ (k + 1) * (C (k + 1) + D (k + 1)) =
        2 ^ k * (2 * (C (k + 1) + D (k + 1))) := by
      rw [Nat.pow_succ]
      rw [Nat.mul_assoc]
    rw [hpow]
    exact Nat.le_trans hmul ih

/-- Threshold preservation: once `C 0 + D 0 ≤ epsCKN` on a free `R^3` cylinder
    (`f === 0`) satisfying the homogeneous CKN contraction, the scaled energy
    remains trapped below `epsCKN` at every dyadic scale `k` and decays geometrically. -/
theorem ckn_threshold_preservation (C D : Nat → Nat) (epsCKN : Nat)
    (hinit : C 0 + D 0 ≤ epsCKN)
    (hcont : cknSequenceContracts C D) :
    cknTrappedDecayClaim C D epsCKN := by
  intro k
  exact Nat.le_trans (ckn_iterated_morrey_decay C D hcont k) hinit

/-- Layer 3 Pass-2 Non-Vacuity & Non-Tautology Witness:
    a concrete non-zero sequence with `C 0 = 4, D 0 = 4, epsCKN = 8` satisfies
    the exact homogeneous CKN contraction at every `k`, remains trapped under
    `epsCKN = 8`, and decays strictly `8 -> 4 -> 2 -> 1`. -/
theorem ckn_nonvacuous_decay_witness :
    cknWitnessC 0 = 4 ∧
    cknWitnessD 0 = 4 ∧
    cknSequenceContracts cknWitnessC cknWitnessD ∧
    cknTrappedDecayClaim cknWitnessC cknWitnessD 8 ∧
    (cknWitnessC 0 + cknWitnessD 0 = 8) ∧
    (cknWitnessC 1 + cknWitnessD 1 = 4) ∧
    (cknWitnessC 2 + cknWitnessD 2 = 2) ∧
    (cknWitnessC 3 + cknWitnessD 3 = 1) := by
  have hcont : cknSequenceContracts cknWitnessC cknWitnessD := by
    intro k
    unfold cknOneStepContraction
    match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | _ + 4 => simp [cknWitnessC, cknWitnessD]
  have htrap : cknTrappedDecayClaim cknWitnessC cknWitnessD 8 :=
    ckn_threshold_preservation cknWitnessC cknWitnessD 8 (by decide) hcont
  exact ⟨rfl, rfl, hcont, htrap, rfl, rfl, rfl, rfl⟩

/-- Explicit Forced-T^3 isolation lemma: any strictly positive forcing injection
    `F_inj > 0` satisfying `2 * (cNext + dNext) = cCurr + dCurr + F_inj` strictly
    violates the homogeneous free `R^3` (`f === 0`) CKN halving contraction. -/
theorem ckn_forced_t3_isolation_violation (cCurr dCurr cNext dNext fInj : Nat)
    (hf : 0 < fInj)
    (hforced : 2 * (cNext + dNext) = cCurr + dCurr + fInj) :
    ¬ cknOneStepContraction cCurr dCurr cNext dNext := by
  intro hhom
  unfold cknOneStepContraction at hhom
  omega

#print axioms NS.CKN.prodi_serrin_trichotomy
#print axioms NS.CKN.prodi_serrin_critical_iff_boundary
#print axioms NS.CKN.prodi_serrin_critical_witness_4_6
#print axioms NS.CKN.prodi_serrin_critical_witness_3_9
#print axioms NS.CKN.prodi_serrin_l3_endpoint_barrier
#print axioms NS.CKN.prodi_serrin_monotone_p
#print axioms NS.CKN.prodi_serrin_monotone_q
#print axioms NS.CKN.ckn_onestep_halving
#print axioms NS.CKN.ckn_iterated_morrey_decay
#print axioms NS.CKN.ckn_threshold_preservation
#print axioms NS.CKN.ckn_nonvacuous_decay_witness
#print axioms NS.CKN.ckn_forced_t3_isolation_violation

end NS.CKN
