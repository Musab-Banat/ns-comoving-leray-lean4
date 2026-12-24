/-
  NS_FreeR3_LadyzhenskayaStepQ.lean
  Genuine Algebraic Ladyzhenskaya Vorticity-Stretching Absorption, Enstrophy-Palinstrophy
  Dissipation Inequality, and Subcritical Small-Data Global Discrete Decay over Q (Rat)
  for 3D Navier-Stokes on free R^3 (f == 0).
  Pure Lean 4.36.0 Core, Zero Mathlib, Zero Boolean/Flag Scaffolds.

  Honesty Note:
    لم أثبت المسألة.
    This file proves exact rational algebraic inequalities and discrete-time structural
    induction for the small-data subcritical enstrophy regime (C^2 * Omega_0^2 <= nu^2 * lam)
    over Q (Rat). It does NOT solve the Clay Millennium large-data regularity problem on free R^3.
-/

namespace NS.LadyzQ

/-- Theorem #476: Square comparison lemma over Q: if y >= 0 and x^2 <= y^2 then x <= y. -/
theorem sq_le_implies_le_nonneg (x y : Rat) (hy : 0 ≤ y) (hsq : x * x ≤ y * y) : x ≤ y := by
  by_cases h : x ≤ y
  · exact h
  · have hlt : y < x := by grind
    have hx_pos : 0 < x := by grind
    have h1 : y * y ≤ x * y := Rat.mul_le_mul_of_nonneg_right (by grind) hy
    have h2 : x * y < x * x := by
      have hdiff : 0 < x - y := by grind
      have hp : 0 < x * (x - y) := Rat.mul_pos hx_pos hdiff
      grind
    grind

/-- Theorem #477: Exact Young / AM-GM square absorption over Q:
    if nu > 0, P >= 0, A >= 0, and S^2 <= A * P, then S <= (nu / 2) * P + A / (2 * nu). -/
theorem amgm_sq_absorption_q (nu S P A : Rat)
    (hnu : 0 < nu) (hP : 0 ≤ P) (hA : 0 ≤ A) (hS : S * S ≤ A * P) :
    S ≤ (nu / 2) * P + A / (2 * nu) := by
  let x := (nu / 2) * P
  let y := A / (2 * nu)
  have h2nu : 0 < 2 * nu := by grind
  have hx_nn : 0 ≤ x := Rat.mul_nonneg (by grind) hP
  have hy_nn : 0 ≤ y := by
    dsimp only [y]; rw [Rat.div_def]; exact Rat.mul_nonneg hA (Rat.le_of_lt (Rat.inv_pos.mpr h2nu))
  have hxy_nn : 0 ≤ x + y := by grind
  have hne : nu ≠ 0 := by grind
  have h4xy : 4 * (x * y) = A * P := by
    have hinv : nu * (2 * nu)⁻¹ = 1 / 2 := by
      have hne2 : 2 * nu ≠ 0 := by grind
      have h1 : (2 * nu) * (2 * nu)⁻¹ = 1 := Rat.mul_inv_cancel _ hne2
      grind
    have hydef : y = A * (2 * nu)⁻¹ := Rat.div_def A (2 * nu)
    rw [hydef]
    have h2 : 4 * (x * (A * (2 * nu)⁻¹)) = 2 * (nu * (2 * nu)⁻¹) * (A * P) := by
      dsimp only [x]
      grind
    rw [h2, hinv]
    grind
  have hdiff_sq : 0 ≤ (x - y) * (x - y) := by
    by_cases h : 0 ≤ x - y
    · exact Rat.mul_nonneg h h
    · have hneg : 0 ≤ -(x - y) := by grind
      have hp := Rat.mul_nonneg hneg hneg
      have heq : -(x - y) * -(x - y) = (x - y) * (x - y) := by grind
      rw [heq] at hp
      exact hp
  have hid : (x + y) * (x + y) = (x - y) * (x - y) + 4 * (x * y) := by grind
  have hsq : S * S ≤ (x + y) * (x + y) := by
    rw [hid, h4xy]
    grind
  exact sq_le_implies_le_nonneg S (x + y) hxy_nn hsq

/-- Theorem #478: 3D Ladyzhenskaya vorticity-stretching Young absorption over Q:
    S^2 <= C^2 * Omega^3 * P implies S <= (nu / 2) * P + (C^2 * Omega^3) / (2 * nu). -/
theorem ladyz_stretch_young_q (nu C Omega P S : Rat)
    (hnu : 0 < nu) (hO : 0 ≤ Omega) (hP : 0 ≤ P)
    (hstretch : S * S ≤ (C * C * (Omega * Omega * Omega)) * P) :
    S ≤ (nu / 2) * P + (C * C * (Omega * Omega * Omega)) / (2 * nu) := by
  have hC2 : 0 ≤ C * C := by
    by_cases h : 0 ≤ C
    · exact Rat.mul_nonneg h h
    · have hneg : 0 ≤ -C := by grind
      have hp := Rat.mul_nonneg hneg hneg
      have heq : (-C) * (-C) = C * C := by grind
      rw [heq] at hp
      exact hp
  have hO3 : 0 ≤ Omega * Omega * Omega :=
    Rat.mul_nonneg (Rat.mul_nonneg hO hO) hO
  have hA : 0 ≤ C * C * (Omega * Omega * Omega) := Rat.mul_nonneg hC2 hO3
  exact amgm_sq_absorption_q nu S P (C * C * (Omega * Omega * Omega)) hnu hP hA hstretch

/-- Theorem #479: 3D enstrophy-palinstrophy net dissipation inequality over Q:
    dOmega + nu * P = S and Ladyzhenskaya bound imply
    dOmega + (nu / 2) * P <= (C^2 * Omega^3) / (2 * nu). -/
theorem enstrophy_net_dissip_bound (nu C Omega P S dOmega : Rat)
    (hnu : 0 < nu) (hO : 0 ≤ Omega) (hP : 0 ≤ P)
    (hbal : dOmega + nu * P = S)
    (hstretch : S * S ≤ (C * C * (Omega * Omega * Omega)) * P) :
    dOmega + (nu / 2) * P ≤ (C * C * (Omega * Omega * Omega)) / (2 * nu) := by
  have hy := ladyz_stretch_young_q nu C Omega P S hnu hO hP hstretch
  grind

/-- Theorem #480: Poincare/spectral palinstrophy closure P >= lam * Omega over Q:
    reduces net dissipation to cubic-dissipative balance on Omega. -/
theorem poincare_palin_closure_step (nu C lam Omega P dOmega : Rat)
    (hnu : 0 < nu) (hpoinc : lam * Omega ≤ P)
    (hnet : dOmega + (nu / 2) * P ≤ (C * C * (Omega * Omega * Omega)) / (2 * nu)) :
    dOmega ≤ (C * C * (Omega * Omega * Omega)) / (2 * nu) - (nu / 2) * (lam * Omega) := by
  have hmul : (nu / 2) * (lam * Omega) ≤ (nu / 2) * P :=
    Rat.mul_le_mul_of_nonneg_left hpoinc (by grind)
  grind

/-- Theorem #481: Small-data Fujita-Kato / Ladyzhenskaya threshold over Q:
    if C^2 * Omega^2 <= nu^2 * lam and Omega >= 0, then the cubic RHS is non-positive. -/
theorem small_data_threshold_nonpos (nu C lam Omega : Rat)
    (hnu : 0 < nu) (hO : 0 ≤ Omega)
    (hsmall : C * C * (Omega * Omega) ≤ nu * nu * lam) :
    (C * C * (Omega * Omega * Omega)) / (2 * nu) - (nu / 2) * (lam * Omega) ≤ 0 := by
  have h2nu : 0 < 2 * nu := by grind
  have hne : 2 * nu ≠ 0 := by grind
  have h1 : C * C * (Omega * Omega * Omega) ≤ nu * nu * lam * Omega := by
    have hm := Rat.mul_le_mul_of_nonneg_right hsmall hO
    grind
  have hinv_nn : 0 ≤ (2 * nu)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr h2nu)
  have h2 : (C * C * (Omega * Omega * Omega)) * (2 * nu)⁻¹ ≤
      (nu * nu * lam * Omega) * (2 * nu)⁻¹ :=
    Rat.mul_le_mul_of_nonneg_right h1 hinv_nn
  have hrhs : (nu * nu * lam * Omega) * (2 * nu)⁻¹ = (nu / 2) * (lam * Omega) := by
    have hcan : (2 * nu) * (2 * nu)⁻¹ = 1 := Rat.mul_inv_cancel _ hne
    have hsplit : (nu * nu * lam * Omega) * (2 * nu)⁻¹ =
        ((2 * nu) * (2 * nu)⁻¹) * ((nu / 2) * (lam * Omega)) := by grind
    rw [hsplit, hcan, Rat.one_mul]
  rw [Rat.div_def]
  rw [hrhs] at h2
  grind

/-- Theorem #482: One-step small-data enstrophy non-increase over Q. -/
theorem small_data_one_step_decay (dt nu C lam Omega Omega_next : Rat)
    (hdt : 0 ≤ dt) (hnu : 0 < nu) (hO : 0 ≤ Omega)
    (hsmall : C * C * (Omega * Omega) ≤ nu * nu * lam)
    (hstep : Omega_next ≤ Omega + dt *
      ((C * C * (Omega * Omega * Omega)) / (2 * nu) - (nu / 2) * (lam * Omega))) :
    Omega_next ≤ Omega := by
  have hnp := small_data_threshold_nonpos nu C lam Omega hnu hO hsmall
  have hneg : 0 ≤ -((C * C * (Omega * Omega * Omega)) / (2 * nu) - (nu / 2) * (lam * Omega)) := by
    grind
  have hp := Rat.mul_nonneg hdt hneg
  have heq : dt * -((C * C * (Omega * Omega * Omega)) / (2 * nu) - (nu / 2) * (lam * Omega)) =
      -(dt * ((C * C * (Omega * Omega * Omega)) / (2 * nu) - (nu / 2) * (lam * Omega))) := by
    grind
  grind

/-- Theorem #483: Structural induction for global discrete small-data enstrophy stability over Q. -/
theorem small_data_global_ind (Omega : Nat → Rat) (dt nu C lam : Rat)
    (hdt : 0 ≤ dt) (hnu : 0 < nu)
    (hnn : ∀ k, 0 ≤ Omega k)
    (hsmall0 : C * C * (Omega 0 * Omega 0) ≤ nu * nu * lam)
    (hstep : ∀ k, Omega (k + 1) ≤ Omega k + dt *
      ((C * C * (Omega k * Omega k * Omega k)) / (2 * nu) - (nu / 2) * (lam * Omega k))) :
    ∀ n : Nat, Omega n ≤ Omega 0
  | 0 => Rat.le_refl
  | k + 1 => by
      have ih : Omega k ≤ Omega 0 :=
        small_data_global_ind Omega dt nu C lam hdt hnu hnn hsmall0 hstep k
      have hOk : 0 ≤ Omega k := hnn k
      have hO0 : 0 ≤ Omega 0 := hnn 0
      have hsq : Omega k * Omega k ≤ Omega 0 * Omega 0 := by
        have h1 : Omega k * Omega k ≤ Omega 0 * Omega k :=
          Rat.mul_le_mul_of_nonneg_right ih hOk
        have h2 : Omega 0 * Omega k ≤ Omega 0 * Omega 0 :=
          Rat.mul_le_mul_of_nonneg_left ih hO0
        exact Rat.le_trans h1 h2
      have hC2 : 0 ≤ C * C := by
        by_cases h : 0 ≤ C
        · exact Rat.mul_nonneg h h
        · have hneg : 0 ≤ -C := by grind
          have hp := Rat.mul_nonneg hneg hneg
          have heq : (-C) * (-C) = C * C := by grind
          rw [heq] at hp
          exact hp
      have hsmallk : C * C * (Omega k * Omega k) ≤ nu * nu * lam :=
        Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hsq hC2) hsmall0
      have hdec := small_data_one_step_decay dt nu C lam (Omega k) (Omega (k + 1))
        hdt hnu hOk hsmallk (hstep k)
      exact Rat.le_trans hdec ih

/-- Theorem #484: Strict-margin small-data contraction step over Q:
    if C^2 * Omega^2 <= (nu^2 * lam) / 2, then Omega_next <= (1 - dt * nu * lam / 4) * Omega. -/
theorem small_data_strict_contraction (dt nu C lam Omega Omega_next : Rat)
    (hdt : 0 ≤ dt) (hnu : 0 < nu) (hO : 0 ≤ Omega)
    (hmargin : C * C * (Omega * Omega) ≤ (nu * nu * lam) / 2)
    (hstep : Omega_next ≤ Omega + dt *
      ((C * C * (Omega * Omega * Omega)) / (2 * nu) - (nu / 2) * (lam * Omega))) :
    Omega_next ≤ (1 - dt * (nu * lam / 4)) * Omega := by
  have h2nu : 0 < 2 * nu := by grind
  have hne : 2 * nu ≠ 0 := by grind
  have h1 : C * C * (Omega * Omega * Omega) ≤ ((nu * nu * lam) / 2) * Omega := by
    have hm := Rat.mul_le_mul_of_nonneg_right hmargin hO
    grind
  have hinv_nn : 0 ≤ (2 * nu)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr h2nu)
  have h2 : (C * C * (Omega * Omega * Omega)) * (2 * nu)⁻¹ ≤
      (((nu * nu * lam) / 2) * Omega) * (2 * nu)⁻¹ :=
    Rat.mul_le_mul_of_nonneg_right h1 hinv_nn
  have hrhs : (((nu * nu * lam) / 2) * Omega) * (2 * nu)⁻¹ = (nu * lam / 4) * Omega := by
    have hcan : (2 * nu) * (2 * nu)⁻¹ = 1 := Rat.mul_inv_cancel _ hne
    have hsplit : (((nu * nu * lam) / 2) * Omega) * (2 * nu)⁻¹ =
        ((2 * nu) * (2 * nu)⁻¹) * ((nu * lam / 4) * Omega) := by grind
    rw [hsplit, hcan, Rat.one_mul]
  rw [Rat.div_def] at hstep
  rw [hrhs] at h2
  have h3 : (C * C * (Omega * Omega * Omega)) * (2 * nu)⁻¹ - (nu / 2) * (lam * Omega) ≤
      -((nu * lam / 4) * Omega) := by grind
  have h4 : dt * ((C * C * (Omega * Omega * Omega)) * (2 * nu)⁻¹ - (nu / 2) * (lam * Omega)) ≤
      dt * (-((nu * lam / 4) * Omega)) :=
    Rat.mul_le_mul_of_nonneg_left h3 hdt
  grind

/-- Theorem #485: Non-vacuous Q witness certifying subcritical Ladyzhenskaya absorption & decay. -/
theorem ladyz_witness_certified :
    ((1 : Rat) * 1 * (1 * 1) ≤ (1 : Rat) * 1 * 4) ∧
    ((2 : Rat) * 2 ≤ (1 * 1 * (1 * 1 * 1)) * 4) ∧
    ((2 : Rat) ≤ ((1 : Rat) / 2) * 4 + (1 * 1 * (1 * 1 * 1)) / (2 * 1)) := by
  grind

#print axioms sq_le_implies_le_nonneg
#print axioms amgm_sq_absorption_q
#print axioms ladyz_stretch_young_q
#print axioms enstrophy_net_dissip_bound
#print axioms poincare_palin_closure_step
#print axioms small_data_threshold_nonpos
#print axioms small_data_one_step_decay
#print axioms small_data_global_ind
#print axioms small_data_strict_contraction
#print axioms ladyz_witness_certified

end NS.LadyzQ
