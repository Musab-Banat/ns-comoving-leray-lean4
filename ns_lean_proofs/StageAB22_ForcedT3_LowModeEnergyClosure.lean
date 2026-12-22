/-
Stage AB-22: Low-Mode Energy-Ball & Burst-Calm Closure
Forced 3D Navier-Stokes on T^3 = (R / 2pi Z)^3
Branch: neon/forced-t3-stage-ab | Directory: ns_lean_proofs/
Toolchain: Lean 4 Core (Init only: Nat and Bool, ZERO Mathlib)

Honesty note:
لم أثبت المسألة.
This file formalizes pure algebraic low-mode enstrophy energy-ball caps
(Y_lo <= K^2 * E_max), low-mode weak-floor residual bounds curing DEAD-END-AB
without Poincare λ_1 = 1, shell-split full budgets with constant additive
energy-ball floors, augmented-floor calm excess contraction, and coupled
burst-calm shell energy-ball invariance.
These Forced T^3 Stage AB results do NOT prove global regularity for arbitrary
large smooth initial data on T^3 and do NOT solve the Clay Millennium Problem
for free 3D Navier-Stokes on R^3 (f === 0).
-/

namespace NSForcedT3.StageAB22

/-- Excess above equilibrium (saturating Nat subtraction). -/
def excess (Y Y_eq : Nat) : Nat := Y - Y_eq

/-- Theorem 1: On the finite-dimensional low-mode shell `|k| < K` (represented by `K2 = K^2`),
    the low-mode enstrophy is uniformly capped by the absorbing energy ball `K2 * E_max`,
    independent of total enstrophy `Y`. -/
theorem low_mode_enstrophy_energy_cap
    (Y_lo K2 E_lo E_max : Nat)
    (h_shell : Y_lo ≤ K2 * E_lo)
    (h_ball : E_lo ≤ E_max) :
    Y_lo ≤ K2 * E_max :=
  Nat.le_trans h_shell (Nat.mul_le_mul_left K2 h_ball)

/-- Theorem 2: Combining `S_wf_lo ≤ G_wf * Y_lo` with the low-mode energy-ball cap
    replaces the unclosed `G_wf * Y_lo` term (DEAD-END-AB) with a constant additive floor
    `G_wf * K2 * E_max`. -/
theorem low_mode_residual_energy_ball_bound
    (S_wf_lo G_wf Y_lo K2 E_lo E_max : Nat)
    (h_res : S_wf_lo ≤ G_wf * Y_lo)
    (h_shell : Y_lo ≤ K2 * E_lo)
    (h_ball : E_lo ≤ E_max) :
    S_wf_lo ≤ G_wf * K2 * E_max := by
  have hY : Y_lo ≤ K2 * E_max := low_mode_enstrophy_energy_cap Y_lo K2 E_lo E_max h_shell h_ball
  have hmul : G_wf * Y_lo ≤ G_wf * (K2 * E_max) := Nat.mul_le_mul_left G_wf hY
  rw [← Nat.mul_assoc] at hmul
  exact Nat.le_trans h_res hmul

/-- Theorem 3: Shell-split full budget with a constant energy-ball additive floor.
    Eliminates all `Y`-proportional weak-floor growth without needing `Y_hi / Y ≥ a / b`. -/
theorem shell_split_full_budget_energy_floor
    (S_mid S_core S_wf S_wf_lo S_wf_hi G_wf Y_lo Y_hi K2 E_lo E_max P_hi P nu_used nu_spare nu : Nat)
    (h_split : S_wf = S_wf_lo + S_wf_hi)
    (h_wf_hi : S_wf_hi ≤ G_wf * Y_hi)
    (h_rate : G_wf ≤ nu_spare * K2)
    (h_rayleigh : K2 * Y_hi ≤ P_hi)
    (h_P_hi : P_hi ≤ P)
    (h_mid_core : S_mid + S_core ≤ nu_used * P)
    (h_nu : nu_used + nu_spare ≤ nu)
    (h_wf_lo : S_wf_lo ≤ G_wf * Y_lo)
    (h_shell : Y_lo ≤ K2 * E_lo)
    (h_ball : E_lo ≤ E_max) :
    S_mid + S_core + S_wf ≤ nu * P + G_wf * K2 * E_max := by
  have h_lo : S_wf_lo ≤ G_wf * K2 * E_max :=
    low_mode_residual_energy_ball_bound S_wf_lo G_wf Y_lo K2 E_lo E_max h_wf_lo h_shell h_ball
  have h_hi1 : G_wf * Y_hi ≤ (nu_spare * K2) * Y_hi :=
    Nat.mul_le_mul_right Y_hi h_rate
  have h_hi2 : (nu_spare * K2) * Y_hi = nu_spare * (K2 * Y_hi) :=
    Nat.mul_assoc nu_spare K2 Y_hi
  have h_hi3 : nu_spare * (K2 * Y_hi) ≤ nu_spare * P :=
    Nat.mul_le_mul_left nu_spare (Nat.le_trans h_rayleigh h_P_hi)
  have h_hi : S_wf_hi ≤ nu_spare * P :=
    Nat.le_trans h_wf_hi (Nat.le_trans h_hi1 (by rw [h_hi2]; exact h_hi3))
  have h_visc : S_mid + S_core + S_wf_hi ≤ nu * P := by
    have h1 : (S_mid + S_core) + S_wf_hi ≤ nu_used * P + nu_spare * P :=
      Nat.add_le_add h_mid_core h_hi
    have h2 : nu_used * P + nu_spare * P = (nu_used + nu_spare) * P :=
      (Nat.add_mul nu_used nu_spare P).symm
    have h3 : (nu_used + nu_spare) * P ≤ nu * P :=
      Nat.mul_le_mul_right P h_nu
    exact Nat.le_trans h1 (by rw [h2]; exact h3)
  rw [h_split]
  have h_rearr : S_mid + S_core + (S_wf_lo + S_wf_hi) = (S_mid + S_core + S_wf_hi) + S_wf_lo := by
    omega
  rw [h_rearr]
  exact Nat.add_le_add h_visc h_lo

/-- Theorem 4: Calm-step excess contraction above the augmented equilibrium `Y_eq_tot = Y_eq + F_lo`. -/
theorem augmented_floor_calm_contraction
    (Y Y_next Y_eq F_lo p q R : Nat)
    (hq : 0 < q)
    (hpq : p ≤ q)
    (h_contract : q * excess Y_next (Y_eq + F_lo) ≤ p * excess Y (Y_eq + F_lo))
    (h_bound : excess Y (Y_eq + F_lo) ≤ R) :
    excess Y_next (Y_eq + F_lo) ≤ R ∧ Y_next ≤ (Y_eq + F_lo) + R := by
  have h1 : q * excess Y_next (Y_eq + F_lo) ≤ q * R :=
    Nat.le_trans h_contract (Nat.le_trans (Nat.mul_le_mul_right _ hpq) (Nat.mul_le_mul_left q h_bound))
  have h_ex : excess Y_next (Y_eq + F_lo) ≤ R :=
    Nat.le_of_mul_le_mul_left h1 hq
  refine ⟨h_ex, ?_⟩
  unfold excess at h_ex
  omega

/-- Theorem 5: Coupled burst-calm shell energy-ball invariance above `Y_eq_tot = Y_eq + F_lo`.
    A burst step amplifies `Y` by at most `M ≥ 1`, and the subsequent calm step contracts excess
    back into the radius-`R` ball around `Y_eq_tot`. -/
theorem burst_calm_shell_energy_ball_invariance
    (Y Y_mid Y_next Y_eq F_lo M p q R : Nat)
    (hq : 0 < q)
    (hM : 1 ≤ M)
    (h_init : Y ≤ (Y_eq + F_lo) + R)
    (h_burst : Y_mid ≤ M * Y)
    (h_calm : q * excess Y_next (Y_eq + F_lo) ≤ p * excess Y_mid (Y_eq + F_lo))
    (h_balance : p * (M * R + (M - 1) * (Y_eq + F_lo)) ≤ q * R) :
    Y_next ≤ (Y_eq + F_lo) + R := by
  let Y_eq_tot := Y_eq + F_lo
  have h_mid_bound : Y_mid ≤ M * (Y_eq_tot + R) :=
    Nat.le_trans h_burst (Nat.mul_le_mul_left M h_init)
  have h_ex_mid : excess Y_mid Y_eq_tot ≤ M * R + (M - 1) * Y_eq_tot := by
    unfold excess
    have h_split : M * (Y_eq_tot + R) = M * R + (M - 1) * Y_eq_tot + Y_eq_tot := by
      have hM1 : M = (M - 1) + 1 := (Nat.sub_add_cancel hM).symm
      calc
        M * (Y_eq_tot + R) = M * Y_eq_tot + M * R := Nat.mul_add M Y_eq_tot R
        _ = ((M - 1) + 1) * Y_eq_tot + M * R := by rw [← hM1]
        _ = (M - 1) * Y_eq_tot + 1 * Y_eq_tot + M * R := by rw [Nat.add_mul]
        _ = M * R + (M - 1) * Y_eq_tot + Y_eq_tot := by omega
    omega
  have h_q_ex : q * excess Y_next Y_eq_tot ≤ q * R :=
    Nat.le_trans h_calm (Nat.le_trans (Nat.mul_le_mul_left p h_ex_mid) h_balance)
  have h_ex_next : excess Y_next Y_eq_tot ≤ R :=
    Nat.le_of_mul_le_mul_left h_q_ex hq
  unfold excess at h_ex_next
  omega

/-- Theorem 6: Concrete `decide`-certified witness for the low-mode energy-ball cap,
    residual energy-ball bound, and tight augmented-floor burst-calm saturation. -/
theorem low_mode_energy_closure_witness_certified :
    let K2 := 64
    let E_max := 3
    let G_wf := 1
    let Y_lo := 150
    let S_wf_lo := 150
    let Y_eq := 10
    let F_lo := 5
    let Y_eq_tot := Y_eq + F_lo
    let M := 2
    let p := 2
    let q := 5
    let R := 30
    Y_lo ≤ K2 * E_max ∧
    K2 * E_max = 192 ∧
    S_wf_lo ≤ G_wf * K2 * E_max ∧
    Y_eq_tot = 15 ∧
    p * (M * R + (M - 1) * Y_eq_tot) = 150 ∧
    q * R = 150 ∧
    p * (M * R + (M - 1) * Y_eq_tot) ≤ q * R := by
  decide

#print axioms NSForcedT3.StageAB22.low_mode_enstrophy_energy_cap
#print axioms NSForcedT3.StageAB22.low_mode_residual_energy_ball_bound
#print axioms NSForcedT3.StageAB22.shell_split_full_budget_energy_floor
#print axioms NSForcedT3.StageAB22.augmented_floor_calm_contraction
#print axioms NSForcedT3.StageAB22.burst_calm_shell_energy_ball_invariance
#print axioms NSForcedT3.StageAB22.low_mode_energy_closure_witness_certified

end NSForcedT3.StageAB22
