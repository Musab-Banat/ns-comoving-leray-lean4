/-
  NS_FreeR3_CriticalL3BlowupExclusion.lean
  ==============================================================================
  Domain: FREE R^3 (f ≡ 0) — Clay / Fefferman Navier-Stokes Structural Track
  STRICTLY ISOLATED from Forced T^3 (StageAB).
  Compiler: Pure Lean 4.36.0 Core (ZERO Mathlib, ZERO sorry/admit/native_decide).

  honesty_note:
    This module formalizes exact discrete/algebraic inequalities capturing the
    Escauriaza-Seregin-Sverak (2003) critical L^∞_t L^3_x blow-up exclusion,
    parabolic scale invariance, Ladyzhenskaya L^3 energy-enstrophy forcing,
    Type-I ball bounds, and backward zero-propagation on free R^3 (f ≡ 0).
    It does NOT formalize the continuum Carleman/backward-uniqueness PDE proof
    for weak solutions and does NOT solve the Clay Millennium Prize Problem
    for 3D Navier-Stokes on R^3.

  Layer 3 (Formal Statement Review):
    - Pass 1 (Separation): Target predicates (criticalL3Bounded,
      criticalL3Concentration, typeIBound, ladyzhenskayaL3Bound,
      essRegularityImplication) are declared separately from the proof lemmas
      below.
    - Pass 2 (Non-Vacuity & Domain Isolation): Explicit non-vacuous witnesses
      for (a) concrete critical L^3 scaling invariance (lam = 4, U3 = 5),
      Ladyzhenskaya enstrophy forcing (C_S2 = 1, E_0 = 2, Omega_cap = 12,
      M3 = 5, N3 = 6 ⇒ 12 < Omega), and Type-I ball saturation
      (U_inf = 3, r = 4, C_I = 12 ⇒ 4^3 * 3^3 = 12^3), and (b) strict
      breakdown of parabolic scale invariance under Forced T^3 external
      forcing (f_amp > 0, lam > 1 ⇒ f_amp < lam^3 * f_amp, vs lam^3 * 0 = 0
      on free R^3).
-/

namespace NS.ESS

/-! ## Section 1: Layer 3 Separated Target Predicates -/

/-- Uniform critical `L^∞_t L^3_x` norm bound over discrete time indices:
    `U3 k ≤ M3` for all `k`. -/
def criticalL3Bounded (M3 : Nat) (U3 : Nat → Nat) : Prop :=
  ∀ k, U3 k ≤ M3

/-- Persistent local critical `L^3` concentration near a putative blow-up point:
    `eps3 ≤ U3_loc k` for all `k`. -/
def criticalL3Concentration (eps3 : Nat) (U3_loc : Nat → Nat) : Prop :=
  ∀ k, eps3 ≤ U3_loc k

/-- Type-I scale-invariant velocity bound: `‖u‖_{L^∞} · r ≤ C_I`. -/
def typeIBound (C_I U_inf r : Nat) : Prop :=
  U_inf * r ≤ C_I

/-- Dimensionally exact 3D Ladyzhenskaya / Sobolev `L^3` interpolation bound
    with `N3 = ‖u‖_{L^3}^2`:
    `‖u‖_{L^3}^4 = N3^2 ≤ C_S^2 · ‖u‖_{L^2}^2 · ‖∇u‖_{L^2}^2 = C_S2 · E · Omega`. -/
def ladyzhenskayaL3Bound (C_S2 N3 E Omega : Nat) : Prop :=
  N3 ^ 2 ≤ C_S2 * E * Omega

/-- Abstract Escauriaza-Seregin-Sverak regularity implication:
    bounded critical `L^3` norm rules out blow-up at index `k`. -/
def essRegularityImplication (M3 : Nat) (U3 : Nat → Nat) (BlowupAt : Nat → Prop) : Prop :=
  ∀ k, U3 k ≤ M3 → ¬ BlowupAt k

/-! ## Section 2: Critical Scaling, Concentration Exclusion & Enstrophy Forcing -/

/-- Theorem 1: Exact critical parabolic scaling cancellation for `‖u_λ‖_{L^3}^3`. -/
theorem critical_L3_scale_invariance
    (lam U3 : Nat)
    (hlam : 0 < lam) :
    (lam ^ 3 * U3) / (lam ^ 3) = U3 := by
  have hpow : 0 < lam ^ 3 := Nat.pow_pos hlam
  exact Nat.mul_div_right U3 hpow

/-- Theorem 2: Supercritical `L^2` energy shrinks under parabolic zoom (`1 ≤ λ`). -/
theorem supercritical_energy_shrinks_under_zoom
    (lam E E_scaled : Nat)
    (hlam : 1 ≤ lam)
    (hscale : E_scaled * lam = E) :
    E_scaled ≤ E := by
  have h : E_scaled * 1 ≤ E_scaled * lam := Nat.mul_le_mul_left E_scaled hlam
  rw [Nat.mul_one, hscale] at h
  exact h

/-- Theorem 3: Subcritical `H^1` enstrophy amplifies under parabolic zoom (`1 ≤ λ`). -/
theorem subcritical_enstrophy_amplifies_under_zoom
    (lam Omega Omega_scaled : Nat)
    (hlam : 1 ≤ lam)
    (hscale : Omega_scaled = lam * Omega) :
    Omega ≤ Omega_scaled := by
  have h : 1 * Omega ≤ lam * Omega := Nat.mul_le_mul_right Omega hlam
  rw [Nat.one_mul, ← hscale] at h
  exact h

/-- Theorem 4: Persistent local `L^3` concentration contradicts a strictly
    smaller uniform critical `L^3` bound. -/
theorem ess_L3_concentration_contradicts_small_norm
    (eps3 M3 : Nat) (U3_loc : Nat → Nat)
    (hconc : criticalL3Concentration eps3 U3_loc)
    (hbound : criticalL3Bounded M3 U3_loc)
    (hsmall : M3 < eps3) :
    False := by
  have h1 : eps3 ≤ U3_loc 0 := hconc 0
  have h2 : U3_loc 0 ≤ M3 := hbound 0
  omega

/-- Theorem 5: Pointwise small critical `L^3` norm precludes concentration
    above `eps3` at index `k`. -/
theorem ess_small_L3_precludes_concentration
    (eps3 M3 k : Nat) (U3_loc : Nat → Nat)
    (hle : U3_loc k ≤ M3)
    (hsmall : M3 < eps3) :
    ¬ (eps3 ≤ U3_loc k) := by
  omega

/-- Theorem 6: Global critical `L^∞_t L^3_x` boundedness combined with the ESS
    regularity implication excludes blow-up at every discrete index `k`. -/
theorem ess_critical_L3_excludes_blowup
    (M3 : Nat) (U3 : Nat → Nat) (BlowupAt : Nat → Prop)
    (hbound : criticalL3Bounded M3 U3)
    (hess : essRegularityImplication M3 U3 BlowupAt) :
    ∀ k, ¬ BlowupAt k := by
  intro k
  exact hess k (hbound k)

/-- Theorem 7: Monotonicity of the 3D Ladyzhenskaya `L^3` interpolation bound
    in energy `E` and enstrophy `Omega`. -/
theorem ess_L3_energy_enstrophy_monotone
    (C_S2 N3 E E_0 Omega Omega_cap : Nat)
    (hgn : ladyzhenskayaL3Bound C_S2 N3 E Omega)
    (hE : E ≤ E_0)
    (hOm : Omega ≤ Omega_cap) :
    N3 ^ 2 ≤ C_S2 * E_0 * Omega_cap := by
  unfold ladyzhenskayaL3Bound at hgn
  have h1 : C_S2 * E ≤ C_S2 * E_0 := Nat.mul_le_mul_left C_S2 hE
  have h2 : C_S2 * E * Omega ≤ C_S2 * E_0 * Omega_cap :=
    Nat.mul_le_mul h1 hOm
  exact Nat.le_trans hgn h2

/-- Theorem 8: Under bounded energy `E ≤ E_0`, exceeding the critical `L^3`
    threshold `M3` forces enstrophy `Omega` above any cap `Omega_cap`
    compatible with `M3`. -/
theorem ess_L3_blowup_forces_enstrophy_blowup
    (C_S2 N3 E E_0 Omega Omega_cap M3 : Nat)
    (hgn : ladyzhenskayaL3Bound C_S2 N3 E Omega)
    (hE : E ≤ E_0)
    (hN : M3 < N3)
    (hcap : C_S2 * E_0 * Omega_cap ≤ M3 ^ 2) :
    Omega_cap < Omega := by
  unfold ladyzhenskayaL3Bound at hgn
  have hsq : M3 ^ 2 < N3 ^ 2 := by
    have h1 : M3 * M3 < N3 * N3 := by
      have hm1 : M3 * M3 ≤ M3 * N3 := Nat.mul_le_mul_left M3 (Nat.le_of_lt hN)
      have hm2 : M3 * N3 < N3 * N3 := Nat.mul_lt_mul_of_pos_right hN (Nat.lt_of_le_of_lt (Nat.zero_le M3) hN)
      exact Nat.lt_of_le_of_lt hm1 hm2
    simpa [Nat.pow_two] using h1
  have hE_mul : C_S2 * E * Omega ≤ C_S2 * E_0 * Omega :=
    Nat.mul_le_mul_right Omega (Nat.mul_le_mul_left C_S2 hE)
  have hstrict : C_S2 * E_0 * Omega_cap < C_S2 * E_0 * Omega :=
    Nat.lt_of_le_of_lt hcap (Nat.lt_of_lt_of_le hsq (Nat.le_trans hgn hE_mul))
  by_cases hle : Omega ≤ Omega_cap
  · have hcontra : C_S2 * E_0 * Omega ≤ C_S2 * E_0 * Omega_cap :=
      Nat.mul_le_mul_left (C_S2 * E_0) hle
    omega
  · omega

/-- Theorem 9: A Type-I pointwise bound implies a uniform scale-invariant
    local `L^3` ball bound. -/
theorem ess_typeI_implies_uniform_L3_ball_bound
    (C_I U_inf r L3_cube : Nat)
    (htype : typeIBound C_I U_inf r)
    (hball : L3_cube ≤ r ^ 3 * U_inf ^ 3) :
    L3_cube ≤ C_I ^ 3 := by
  unfold typeIBound at htype
  have hprod : r ^ 3 * U_inf ^ 3 = (U_inf * r) ^ 3 := by
    rw [Nat.mul_comm (r ^ 3) (U_inf ^ 3), Nat.mul_pow]
  have hpow : (U_inf * r) ^ 3 ≤ C_I ^ 3 :=
    Nat.pow_le_pow_left htype 3
  rw [hprod] at hball
  exact Nat.le_trans hball hpow

/-- Theorem 10: Discrete backward zero-propagation along a monotone sequence:
    vanishing at terminal index `N` forces vanishing at all `k ≤ N`. -/
theorem ess_backward_uniqueness_zero_tail
    (U3 : Nat → Nat) (N : Nat)
    (hmono : ∀ k, U3 k ≤ U3 (k + 1))
    (hzero : U3 N = 0) :
    ∀ k, k ≤ N → U3 k = 0 := by
  have hstep : ∀ d k, U3 k ≤ U3 (k + d) := by
    intro d
    induction d with
    | zero =>
      intro k
      exact Nat.le_refl (U3 k)
    | succ d ih =>
      intro k
      have h1 : U3 k ≤ U3 (k + d) := ih k
      have h2 : U3 (k + d) ≤ U3 (k + d + 1) := hmono (k + d)
      have hadd : k + d + 1 = k + (d + 1) := by omega
      rw [← hadd]
      exact Nat.le_trans h1 h2
  intro k hk
  have hle : U3 k ≤ U3 N := by
    have hd : k + (N - k) = N := by omega
    have h := hstep (N - k) k
    rw [hd] at h
    exact h
  rw [hzero] at hle
  omega

/-! ## Section 3: Layer 3 Pass 2 Non-Vacuity & Domain Isolation Witnesses -/

/-- Theorem 11: Non-vacuity and non-tautology witness covering concrete
    critical `L^3` scaling invariance (`lam = 4, U3 = 5`), Ladyzhenskaya
    enstrophy forcing (`C_S2 = 1, E_0 = 2, Omega_cap = 12, M3 = 5, N3 = 6`),
    and exact Type-I ball saturation (`U_inf = 3, r = 4, C_I = 12`). -/
theorem witness_ess_critical_scaling_and_small_L3 :
    ((4 ^ 3 * 5) / 4 ^ 3 = 5) ∧
    (∀ (E Omega : Nat),
      ladyzhenskayaL3Bound 1 6 E Omega → E ≤ 2 → 12 < Omega) ∧
    (4 ^ 3 * 3 ^ 3 = 12 ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · exact critical_L3_scale_invariance 4 5 (by decide)
  · intro E Omega hgn hE
    exact ess_L3_blowup_forces_enstrophy_blowup 1 6 E 2 Omega 12 5
      hgn hE (by decide) (by decide)
  · decide

/-- Theorem 12: Domain isolation witness for Forced `T^3` (`f ≠ 0`):
    under parabolic zoom `1 < lam`, any fixed nonzero external force
    `0 < f_amp` rescales to `f_scaled = lam^3 * f_amp` with `f_amp < f_scaled`,
    strictly breaking Navier-Stokes scale invariance (unlike free `R^3`, where
    `f ≡ 0` satisfies `lam^3 * 0 = 0`). -/
theorem forced_t3_external_force_breaks_scale_invariance
    (lam f_amp f_scaled : Nat)
    (hlam : 1 < lam)
    (hf : 0 < f_amp)
    (hscale : f_scaled = lam ^ 3 * f_amp) :
    f_amp < f_scaled ∧ lam ^ 3 * 0 = 0 := by
  refine ⟨?_, Nat.mul_zero (lam ^ 3)⟩
  have hpow1 : 1 < lam ^ 3 := by
    have h2 : lam ≤ lam * lam := Nat.le_mul_of_pos_right lam (Nat.lt_of_succ_lt hlam)
    have h3 : lam ≤ lam * lam * lam :=
      Nat.le_trans h2 (Nat.le_mul_of_pos_right (lam * lam) (Nat.lt_of_succ_lt hlam))
    have heq : lam ^ 3 = lam * lam * lam := by
      simp [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [heq]
    exact Nat.lt_of_lt_of_le hlam h3
  have hmul : 1 * f_amp < lam ^ 3 * f_amp := Nat.mul_lt_mul_of_pos_right hpow1 hf
  rw [Nat.one_mul, ← hscale] at hmul
  exact hmul

end NS.ESS

/-! ## Explicit `#print axioms` Verification (1:1 for all 12 public theorems) -/
#print axioms NS.ESS.critical_L3_scale_invariance
#print axioms NS.ESS.supercritical_energy_shrinks_under_zoom
#print axioms NS.ESS.subcritical_enstrophy_amplifies_under_zoom
#print axioms NS.ESS.ess_L3_concentration_contradicts_small_norm
#print axioms NS.ESS.ess_small_L3_precludes_concentration
#print axioms NS.ESS.ess_critical_L3_excludes_blowup
#print axioms NS.ESS.ess_L3_energy_enstrophy_monotone
#print axioms NS.ESS.ess_L3_blowup_forces_enstrophy_blowup
#print axioms NS.ESS.ess_typeI_implies_uniform_L3_ball_bound
#print axioms NS.ESS.ess_backward_uniqueness_zero_tail
#print axioms NS.ESS.witness_ess_critical_scaling_and_small_L3
#print axioms NS.ESS.forced_t3_external_force_breaks_scale_invariance
