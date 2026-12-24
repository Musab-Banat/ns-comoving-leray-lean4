/-
  NS_FreeR3_ScaleInvariantBarrierObstruction.lean
  Free R^3 (f == 0) 3D Navier-Stokes: Supercriticality vs Criticality
  Scale-Invariance Barrier Obstruction (Pure Lean 4.36.0 Core, Zero Mathlib).

  Honesty Note:
    لم أثبت المسألة.
    This file formalizes the algebraic scaling obstruction on free R^3 (f == 0)
    showing why L^2 energy monotonicity (supercritical, lambda^-1) cannot by itself
    close scale-invariant critical norms (L^3, BKM, Prodi-Serrin, lambda^0) or
    subcritical enstrophy (H^1, lambda^1), while nonzero Forced T^3 forcing (f != 0)
    explicitly breaks Navier-Stokes scaling symmetry (lambda^3).
-/

namespace NS.ScaleObstruction

/-- Algebraic Navier-Stokes scaling profile under u_lam(x,t) = lam * u(lam*x, lam^2*t). -/
structure ScaleProfile where
  lam        : Nat
  E_base     : Nat
  L3_base    : Nat
  BKM_base   : Nat
  Omega_base : Nat
  f_amp      : Nat
  nu         : Nat

/-- Free R^3 condition: identically zero external forcing (f == 0) and positive viscosity. -/
def isFreeR3 (p : ScaleProfile) : Prop :=
  p.f_amp = 0 ∧ 0 < p.nu

/-- Forced T^3 condition: nonzero external forcing (f != 0). -/
def isForcedT3 (p : ScaleProfile) : Prop :=
  0 < p.f_amp

/-- Supercritical L^2 energy under zoom-in scale lam >= 1: E_lam = floor(E_base / lam). -/
def energyScaled (p : ScaleProfile) : Nat :=
  p.E_base / p.lam

/-- Scale-invariant critical L^3 norm: ||u_lam||_{L^3} = ||u||_{L^3}. -/
def l3Scaled (p : ScaleProfile) : Nat :=
  p.L3_base

/-- Scale-invariant critical BKM integral: int ||omega_lam||_inf = int ||omega||_inf. -/
def bkmScaled (p : ScaleProfile) : Nat :=
  p.BKM_base

/-- Subcritical H^1 enstrophy under zoom-in scale lam >= 1: Omega_lam = lam * Omega_base. -/
def omegaScaled (p : ScaleProfile) : Nat :=
  p.lam * p.Omega_base

/-- External forcing scaling under u_lam: f_lam = lam^3 * f_amp. -/
def forcingScaled (p : ScaleProfile) : Nat :=
  p.lam * p.lam * p.lam * p.f_amp

/-- Exact integer Prodi-Serrin critical scaling balance: 2/p + 3/q = 1 <-> 2*q + 3*p = p*q. -/
def isProdiSerrinCritical (p q : Nat) : Prop :=
  0 < p ∧ 0 < q ∧ 2 * q + 3 * p = p * q

/-- Theorem #434: Supercritical L^2 energy strictly shrinks under zoom-in (lam >= 2, E_base > 0). -/
theorem energy_supercritical_shrinks (p : ScaleProfile)
    (hlam : 2 ≤ p.lam) (hE : 0 < p.E_base) :
    energyScaled p < p.E_base := by
  unfold energyScaled
  exact Nat.div_lt_self hE hlam

/-- Theorem #435: For any base energy E_base and any target cap eps, fine-scale zoom makes E_lam <= eps. -/
theorem energy_small_at_fine_scale (E_base eps : Nat) :
    ∃ lam : Nat, 1 ≤ lam ∧ E_base / lam ≤ eps := by
  refine ⟨E_base + 1, Nat.succ_le_succ (Nat.zero_le E_base), ?_⟩
  have hlt : E_base < E_base + 1 := Nat.lt_succ_self E_base
  have hzero : E_base / (E_base + 1) = 0 := Nat.div_eq_of_lt hlt
  rw [hzero]
  exact Nat.zero_le eps

/-- Theorem #436: Critical L^3 norm is invariant under all Navier-Stokes rescalings lam >= 1. -/
theorem l3_norm_scale_invariant (p : ScaleProfile) :
    l3Scaled p = p.L3_base := rfl

/-- Theorem #437: Critical BKM integral is invariant under all Navier-Stokes rescalings lam >= 1. -/
theorem bkm_integral_scale_invariant (p : ScaleProfile) :
    bkmScaled p = p.BKM_base := rfl

/-- Theorem #438: Subcritical H^1 enstrophy strictly amplifies under zoom-in (lam >= 2, Omega_base > 0). -/
theorem enstrophy_subcritical_amplifies (p : ScaleProfile)
    (hlam : 2 ≤ p.lam) (hOm : 0 < p.Omega_base) :
    p.Omega_base < omegaScaled p := by
  unfold omegaScaled
  have h1 : 1 * p.Omega_base < p.lam * p.Omega_base :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hlam) hOm
  simpa [Nat.one_mul] using h1

/-- Theorem #439: Concrete integer Prodi-Serrin critical pairs (4, 6) and (5, 5) satisfy 2q + 3p = pq. -/
theorem prodi_serrin_critical_pairs :
    isProdiSerrinCritical 4 6 ∧ isProdiSerrinCritical 5 5 := by
  refine ⟨⟨Nat.zero_lt_succ 3, Nat.zero_lt_succ 5, rfl⟩,
          ⟨Nat.zero_lt_succ 4, Nat.zero_lt_succ 4, rfl⟩⟩

/-- Theorem #440: Energy-enstrophy scale product stays bounded by E_base * Omega_base while Omega grows by lam. -/
theorem energy_enstrophy_scale_product (p : ScaleProfile) :
    energyScaled p * omegaScaled p ≤ p.E_base * p.Omega_base := by
  unfold energyScaled omegaScaled
  have hdiv : (p.E_base / p.lam) * p.lam ≤ p.E_base := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le p.E_base p.lam
  calc
    (p.E_base / p.lam) * (p.lam * p.Omega_base)
        = ((p.E_base / p.lam) * p.lam) * p.Omega_base := by rw [Nat.mul_assoc]
    _   ≤ p.E_base * p.Omega_base := Nat.mul_le_mul_right p.Omega_base hdiv

/-- Theorem #441: Scale-invariance barrier obstruction — for any energy cap E_cap and arbitrarily
    large critical L^3 target M, there exists a free R^3 profile with E_lam <= E_cap yet L3_lam = M. -/
theorem scale_invariant_barrier_obstruction (E_cap M nu : Nat) (hnu : 0 < nu) :
    ∃ p : ScaleProfile,
      isFreeR3 p ∧ 1 ≤ p.lam ∧ energyScaled p ≤ E_cap ∧ l3Scaled p = M := by
  refine ⟨⟨E_cap + 1, E_cap, M, M, 1, 0, nu⟩, ⟨rfl, hnu⟩,
          Nat.succ_le_succ (Nat.zero_le E_cap), ?_, rfl⟩
  unfold energyScaled
  have hzero : E_cap / (E_cap + 1) = 0 := Nat.div_eq_of_lt (Nat.lt_succ_self E_cap)
  rw [hzero]
  exact Nat.zero_le E_cap

/-- Theorem #442: Supercritical L^2 energy bound E_lam <= E_cap cannot prevent arbitrarily large
    subcritical enstrophy Omega_lam >= Omega_target on free R^3. -/
theorem supercritical_energy_allows_large_omega (E_cap Omega_target nu : Nat) (hnu : 0 < nu) :
    ∃ p : ScaleProfile,
      isFreeR3 p ∧ 1 ≤ p.lam ∧ energyScaled p ≤ E_cap ∧ Omega_target ≤ omegaScaled p := by
  let L := E_cap + Omega_target + 1
  refine ⟨⟨L, E_cap, 1, 1, 1, 0, nu⟩, ⟨rfl, hnu⟩, ?_, ?_, ?_⟩
  · exact Nat.succ_le_succ (Nat.zero_le (E_cap + Omega_target))
  · unfold energyScaled
    have hlt : E_cap < L := by
      have h1 : E_cap ≤ E_cap + Omega_target := Nat.le_add_right E_cap Omega_target
      exact Nat.lt_succ_of_le h1
    have hzero : E_cap / L = 0 := Nat.div_eq_of_lt hlt
    rw [hzero]
    exact Nat.zero_le E_cap
  · unfold omegaScaled
    rw [Nat.mul_one]
    have h1 : Omega_target ≤ E_cap + Omega_target := Nat.le_add_left Omega_target E_cap
    exact Nat.le_trans h1 (Nat.le_succ (E_cap + Omega_target))

/-- Theorem #443: Zero forcing (free R^3) is strictly preserved under all Navier-Stokes rescalings. -/
theorem free_r3_forcing_scale_invariant (p : ScaleProfile) (hf : isFreeR3 p) :
    forcingScaled p = 0 := by
  unfold forcingScaled
  rw [hf.1, Nat.mul_zero]

/-- Theorem #444: Forced T^3 isolation — nonzero forcing (f_amp > 0) breaks scale invariance
    strictly (f_amp < lam^3 * f_amp for lam >= 2). -/
theorem forced_t3_breaks_scale_invariance (p : ScaleProfile)
    (hf : isForcedT3 p) (hlam : 2 ≤ p.lam) :
    ¬ isFreeR3 p ∧ p.f_amp < forcingScaled p := by
  unfold isForcedT3 at hf
  constructor
  · intro hfree
    have h0 : 0 < 0 := hfree.1 ▸ hf
    exact Nat.lt_irrefl 0 h0
  · unfold forcingScaled
    have hgt1 : 1 < p.lam := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hlam
    have hlam2 : 1 < p.lam * p.lam := by
      have h1 : 1 * 1 < p.lam * p.lam := Nat.mul_lt_mul_of_lt_of_lt hgt1 hgt1
      simpa [Nat.one_mul] using h1
    have hlam3 : 1 < p.lam * p.lam * p.lam := by
      have h1 : 1 * 1 < (p.lam * p.lam) * p.lam := Nat.mul_lt_mul_of_lt_of_lt hlam2 hgt1
      simpa [Nat.one_mul] using h1
    have hmul : 1 * p.f_amp < (p.lam * p.lam * p.lam) * p.f_amp :=
      Nat.mul_lt_mul_of_pos_right hlam3 hf
    simpa [Nat.one_mul] using hmul

/-- Theorem #445: Concrete non-vacuous witness of supercritical energy collapse with large L^3 & Omega. -/
theorem witness_scale_obstruction_certified :
    let p : ScaleProfile := ⟨1000, 100, 50, 50, 10, 0, 1⟩
    isFreeR3 p ∧ energyScaled p = 0 ∧ l3Scaled p = 50 ∧ omegaScaled p = 10000 ∧ forcingScaled p = 0 :=
  ⟨⟨rfl, Nat.zero_lt_succ 0⟩, rfl, rfl, rfl, rfl⟩

#print axioms NS.ScaleObstruction.energy_supercritical_shrinks
#print axioms NS.ScaleObstruction.energy_small_at_fine_scale
#print axioms NS.ScaleObstruction.l3_norm_scale_invariant
#print axioms NS.ScaleObstruction.bkm_integral_scale_invariant
#print axioms NS.ScaleObstruction.enstrophy_subcritical_amplifies
#print axioms NS.ScaleObstruction.prodi_serrin_critical_pairs
#print axioms NS.ScaleObstruction.energy_enstrophy_scale_product
#print axioms NS.ScaleObstruction.scale_invariant_barrier_obstruction
#print axioms NS.ScaleObstruction.supercritical_energy_allows_large_omega
#print axioms NS.ScaleObstruction.free_r3_forcing_scale_invariant
#print axioms NS.ScaleObstruction.forced_t3_breaks_scale_invariance
#print axioms NS.ScaleObstruction.witness_scale_obstruction_certified

end NS.ScaleObstruction
