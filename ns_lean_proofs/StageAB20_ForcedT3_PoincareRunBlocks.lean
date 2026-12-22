/-!
# Stage AB-20: Forced T^3 Poincare Spare Margin & Multi-Step Burst-Calm Run Blocks

Scope: Forced 3D incompressible Navier-Stokes on the periodic 3-torus `T^3 = (R/2πZ)^3`.
Pure Lean 4 Core (`Init` only: `Nat` and `Bool`, zero Mathlib, zero `sorry`,
zero `admit`, zero `native_decide`, zero `bv_decide`, standard axioms only).

Honesty Note:
This file proves discrete algebraic/inductive bounds for Poincare spare-margin
weak-floor absorption and multi-step `(B, L)` burst-calm run absorbing balls.
It does NOT prove global regularity for arbitrary large smooth data on forced `T^3`
and does NOT solve the Clay Millennium Problem for 3D Navier-Stokes on free `R^3` (`f ≡ 0`).
-/

namespace NSForcedT3.StageAB20

/-- Excess of observable `Y` above equilibrium floor `Y_eq` (truncated in `Nat`). -/
def excess (Y Y_eq : Nat) : Nat := Y - Y_eq

private theorem one_le_pow_nat (a : Nat) (ha : 1 ≤ a) : ∀ n : Nat, 1 ≤ a ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    have ih := one_le_pow_nat a ha n
    have hmul : 1 * 1 ≤ a ^ n * a := Nat.mul_le_mul ih ha
    simpa [Nat.pow_succ] using hmul

private theorem pow_succ_left (a n : Nat) : a ^ (n + 1) = a * a ^ n := by
  rw [Nat.pow_succ, Nat.mul_comm]

private theorem affine_excess_step (c Y0 Y1 Y_eq : Nat) (hc : 1 ≤ c) (h : Y1 ≤ c * Y0) :
    excess Y1 Y_eq ≤ c * excess Y0 Y_eq + (c - 1) * Y_eq := by
  unfold excess
  have hY0 : Y0 ≤ (Y0 - Y_eq) + Y_eq := by
    cases Nat.le_total Y_eq Y0 with
    | inl hle =>
      rw [Nat.sub_add_cancel hle]
      exact Nat.le_refl Y0
    | inr hle =>
      exact Nat.le_trans hle (Nat.le_add_left Y_eq (Y0 - Y_eq))
  have h1 : c * Y0 ≤ c * ((Y0 - Y_eq) + Y_eq) := Nat.mul_le_mul_left c hY0
  have h2 : c * ((Y0 - Y_eq) + Y_eq) = c * (Y0 - Y_eq) + c * Y_eq := Nat.mul_add c (Y0 - Y_eq) Y_eq
  have h3 : c * Y_eq = (c - 1) * Y_eq + Y_eq := by
    have hc_eq : (c - 1) + 1 = c := Nat.sub_add_cancel hc
    calc
      c * Y_eq = ((c - 1) + 1) * Y_eq := by rw [hc_eq]
      _ = (c - 1) * Y_eq + 1 * Y_eq := Nat.add_mul (c - 1) 1 Y_eq
      _ = (c - 1) * Y_eq + Y_eq := by rw [Nat.one_mul]
  have h4 : Y1 ≤ (c * (Y0 - Y_eq) + (c - 1) * Y_eq) + Y_eq := by
    calc
      Y1 ≤ c * Y0 := h
      _ ≤ c * ((Y0 - Y_eq) + Y_eq) := h1
      _ = c * (Y0 - Y_eq) + c * Y_eq := h2
      _ = c * (Y0 - Y_eq) + ((c - 1) * Y_eq + Y_eq) := by rw [h3]
      _ = (c * (Y0 - Y_eq) + (c - 1) * Y_eq) + Y_eq := (Nat.add_assoc _ _ _).symm
  exact Nat.sub_le_of_le_add h4

/-- Theorem 1 (`poincare_spare_margin_absorbs_weak_floor`):
    Directly addresses `DEAD-END-X`. Under Poincare spectral gap `lam1 * Y ≤ P`,
    if the mid and core layers are absorbed by `nu_used * P`, spare viscosity
    satisfies `nu_used + nu_spare ≤ nu`, and the weak-floor gain meets the
    Poincare spare margin `G_wf ≤ nu_spare * lam1`, then all three hybrid layers
    are absorbed by `nu * P`. -/
theorem poincare_spare_margin_absorbs_weak_floor
    (S_mid S_core S_wf nu_used nu_spare nu lam1 G_wf Y P : Nat)
    (h_poincare : lam1 * Y ≤ P)
    (h_mid_core : S_mid + S_core ≤ nu_used * P)
    (h_nu : nu_used + nu_spare ≤ nu)
    (h_wf : S_wf ≤ G_wf * Y)
    (h_margin : G_wf ≤ nu_spare * lam1) :
    S_mid + S_core + S_wf ≤ nu * P := by
  have h_wf_abs : S_wf ≤ nu_spare * P := by
    calc
      S_wf ≤ G_wf * Y := h_wf
      _ ≤ (nu_spare * lam1) * Y := Nat.mul_le_mul_right Y h_margin
      _ = nu_spare * (lam1 * Y) := Nat.mul_assoc nu_spare lam1 Y
      _ ≤ nu_spare * P := Nat.mul_le_mul_left nu_spare h_poincare
  calc
    S_mid + S_core + S_wf ≤ nu_used * P + nu_spare * P := Nat.add_le_add h_mid_core h_wf_abs
    _ = (nu_used + nu_spare) * P := (Nat.add_mul nu_used nu_spare P).symm
    _ ≤ nu * P := Nat.mul_le_mul_right P h_nu

/-- Theorem 2 (`multi_step_burst_affine_kick`):
    Generalizes single-step `StageAB19.full_burst_to_affine_excess` to a
    consecutive `B`-step burst run. -/
theorem multi_step_burst_affine_kick
    (Y : Nat → Nat) (M B Y_eq : Nat)
    (hM : 1 ≤ M)
    (hburst : ∀ j, j < B → Y (j + 1) ≤ M * Y j) :
    Y B ≤ M ^ B * Y 0 ∧
      excess (Y B) Y_eq ≤ M ^ B * excess (Y 0) Y_eq + (M ^ B - 1) * Y_eq := by
  have hgrowth : ∀ k, k ≤ B → Y k ≤ M ^ k * Y 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.pow_zero, Nat.one_mul]
      exact Nat.le_refl (Y 0)
    | succ k ih =>
      intro hk
      have hlt : k < B := Nat.lt_of_succ_le hk
      have hle : k ≤ B := Nat.le_of_lt hlt
      calc
        Y (k + 1) ≤ M * Y k := hburst k hlt
        _ ≤ M * (M ^ k * Y 0) := Nat.mul_le_mul_left M (ih hle)
        _ = (M * M ^ k) * Y 0 := (Nat.mul_assoc M (M ^ k) (Y 0)).symm
        _ = M ^ (k + 1) * Y 0 := by rw [← pow_succ_left M k]
  have hB : Y B ≤ M ^ B * Y 0 := hgrowth B (Nat.le_refl B)
  have hpow : 1 ≤ M ^ B := one_le_pow_nat M hM B
  exact ⟨hB, affine_excess_step (M ^ B) (Y 0) (Y B) Y_eq hpow hB⟩

/-- Theorem 3 (`multi_step_calm_contraction`):
    For an `L`-step consecutive calm run with multiplicative contraction
    `q * E (j + 1) ≤ p * E j`, proves `q ^ L * E L ≤ p ^ L * E 0`. -/
theorem multi_step_calm_contraction
    (E : Nat → Nat) (p q L : Nat)
    (hcalm : ∀ j, j < L → q * E (j + 1) ≤ p * E j) :
    q ^ L * E L ≤ p ^ L * E 0 := by
  induction L with
  | zero =>
    rw [Nat.pow_zero, Nat.pow_zero, Nat.one_mul]
    exact Nat.le_refl (E 0)
  | succ L ih =>
    have hprev : ∀ j, j < L → q * E (j + 1) ≤ p * E j :=
      fun j hj => hcalm j (Nat.lt_trans hj (Nat.lt_succ_self L))
    have hih : q ^ L * E L ≤ p ^ L * E 0 := ih hprev
    have hstep : q * E (L + 1) ≤ p * E L := hcalm L (Nat.lt_succ_self L)
    calc
      q ^ (L + 1) * E (L + 1)
          = (q ^ L * q) * E (L + 1) := by rw [Nat.pow_succ]
      _ = q ^ L * (q * E (L + 1)) := Nat.mul_assoc (q ^ L) q (E (L + 1))
      _ ≤ q ^ L * (p * E L) := Nat.mul_le_mul_left (q ^ L) hstep
      _ = (q ^ L * p) * E L := (Nat.mul_assoc (q ^ L) p (E L)).symm
      _ = (p * q ^ L) * E L := by rw [Nat.mul_comm (q ^ L) p]
      _ = p * (q ^ L * E L) := Nat.mul_assoc p (q ^ L) (E L)
      _ ≤ p * (p ^ L * E 0) := Nat.mul_le_mul_left p hih
      _ = (p * p ^ L) * E 0 := (Nat.mul_assoc p (p ^ L) (E 0)).symm
      _ = p ^ (L + 1) * E 0 := by rw [← pow_succ_left p L]

/-- Theorem 4 (`burst_calm_run_absorbing_ball`):
    Combining a `B`-step burst run (`Y_mid ≤ M ^ B * Y`) with an `L`-step calm run
    (`q ^ L * excess Y_next Y_eq ≤ p ^ L * excess Y_mid Y_eq`), preserves the
    absorbing ball `Y_eq + R` under the affine run balance condition. -/
theorem burst_calm_run_absorbing_ball
    (Y Y_mid Y_next Y_eq R M B p q L : Nat)
    (hM : 1 ≤ M)
    (hq : 0 < q)
    (hball : Y ≤ Y_eq + R)
    (hbalance : p ^ L * (M ^ B * R + (M ^ B - 1) * Y_eq) ≤ q ^ L * R)
    (hburst : Y_mid ≤ M ^ B * Y)
    (hcalm : q ^ L * excess Y_next Y_eq ≤ p ^ L * excess Y_mid Y_eq) :
    Y_next ≤ Y_eq + R := by
  have hpowM : 1 ≤ M ^ B := one_le_pow_nat M hM B
  have hpowq : 0 < q ^ L := by
    have hq1 : 1 ≤ q := hq
    exact one_le_pow_nat q hq1 L
  have hexcessY : excess Y Y_eq ≤ R := by
    unfold excess
    have hball' : Y ≤ R + Y_eq := by rw [Nat.add_comm]; exact hball
    exact Nat.sub_le_of_le_add hball'
  have hmid : excess Y_mid Y_eq ≤ M ^ B * R + (M ^ B - 1) * Y_eq := by
    calc
      excess Y_mid Y_eq ≤ M ^ B * excess Y Y_eq + (M ^ B - 1) * Y_eq :=
        affine_excess_step (M ^ B) Y Y_mid Y_eq hpowM hburst
      _ ≤ M ^ B * R + (M ^ B - 1) * Y_eq :=
        Nat.add_le_add_right (Nat.mul_le_mul_left (M ^ B) hexcessY) _
  have hmul_next : q ^ L * excess Y_next Y_eq ≤ q ^ L * R := by
    calc
      q ^ L * excess Y_next Y_eq ≤ p ^ L * excess Y_mid Y_eq := hcalm
      _ ≤ p ^ L * (M ^ B * R + (M ^ B - 1) * Y_eq) := Nat.mul_le_mul_left (p ^ L) hmid
      _ ≤ q ^ L * R := hbalance
  have hexcess_next : excess Y_next Y_eq ≤ R :=
    Nat.le_of_mul_le_mul_left hmul_next hpowq
  have hsub : Y_next - Y_eq ≤ R := hexcess_next
  calc
    Y_next ≤ (Y_next - Y_eq) + Y_eq := by
      cases Nat.le_total Y_eq Y_next with
      | inl hle => rw [Nat.sub_add_cancel hle]; exact Nat.le_refl Y_next
      | inr hle => exact Nat.le_trans hle (Nat.le_add_left Y_eq (Y_next - Y_eq))
    _ ≤ R + Y_eq := Nat.add_le_add_right hsub Y_eq
    _ = Y_eq + R := Nat.add_comm R Y_eq

/-- Theorem 5 (`iterated_run_global_cap`):
    Induction over arbitrarily many `(B, L)` burst-calm episodes yields a
    uniform global cap `∀ k, Y k ≤ Y_eq + R`. -/
theorem iterated_run_global_cap
    (Y Y_mid : Nat → Nat) (Y_eq R M B p q L : Nat)
    (hM : 1 ≤ M)
    (hq : 0 < q)
    (h0 : Y 0 ≤ Y_eq + R)
    (hbalance : p ^ L * (M ^ B * R + (M ^ B - 1) * Y_eq) ≤ q ^ L * R)
    (hburst : ∀ k, Y_mid k ≤ M ^ B * Y k)
    (hcalm : ∀ k, q ^ L * excess (Y (k + 1)) Y_eq ≤ p ^ L * excess (Y_mid k) Y_eq) :
    ∀ k, Y k ≤ Y_eq + R := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    exact burst_calm_run_absorbing_ball
      (Y k) (Y_mid k) (Y (k + 1)) Y_eq R M B p q L
      hM hq ih hbalance (hburst k) (hcalm k)

/-- Theorem 6 (`poincare_run_block_witness_certified`):
    Concrete `decide`-certified witness exercising both Theorem 1
    (`nu_used=4, nu_spare=2, nu=6, lam1=3, G_wf=5 ≤ 6, Y=10, P=30,
      S_mid=80, S_core=40, S_wf=50 → 170 ≤ 180`) and Theorem 4
    (`B=2, M=2 → M^2=4, L=3, p=3, q=5 → p^3=27, q^3=125,
      Y_eq=10, R=50 → 27*(4*50 + 3*10) = 6210 ≤ 6250 = 125*50`). -/
theorem poincare_run_block_witness_certified :
    (3 * 10 ≤ 30 ∧
     80 + 40 ≤ 4 * 30 ∧
     4 + 2 ≤ 6 ∧
     50 ≤ 5 * 10 ∧
     5 ≤ 2 * 3 ∧
     80 + 40 + 50 ≤ 6 * 30) ∧
    (1 ≤ 2 ∧
     0 < 5 ∧
     3 ^ 3 * (2 ^ 2 * 50 + (2 ^ 2 - 1) * 10) ≤ 5 ^ 3 * 50 ∧
     2 ^ 2 = 4 ∧
     3 ^ 3 = 27 ∧
     5 ^ 3 = 125 ∧
     3 ^ 3 * (2 ^ 2 * 50 + (2 ^ 2 - 1) * 10) = 6210 ∧
     5 ^ 3 * 50 = 6250) := by
  decide

#print axioms NSForcedT3.StageAB20.poincare_spare_margin_absorbs_weak_floor
#print axioms NSForcedT3.StageAB20.multi_step_burst_affine_kick
#print axioms NSForcedT3.StageAB20.multi_step_calm_contraction
#print axioms NSForcedT3.StageAB20.burst_calm_run_absorbing_ball
#print axioms NSForcedT3.StageAB20.iterated_run_global_cap
#print axioms NSForcedT3.StageAB20.poincare_run_block_witness_certified

end NSForcedT3.StageAB20
