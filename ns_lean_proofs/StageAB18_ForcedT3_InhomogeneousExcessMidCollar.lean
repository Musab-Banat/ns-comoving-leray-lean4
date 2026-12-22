/-!
# Stage AB-18: Forced T^3 Inhomogeneous Excess Contraction & MidCollar I_dir Absorption

Scope: Forced 3D incompressible Navier-Stokes on the periodic 3-torus `T^3 = (R/2πZ)^3`.
Pure Lean 4 Core (`Init` only: `Nat` and `Bool`, zero Mathlib, zero `sorry`,
zero `admit`, zero `native_decide`, zero `bv_decide`, standard axioms only).

Honesty Note:
This file proves discrete algebraic/inductive bounds for inhomogeneous forced-attractor
excess contraction (`E_k = Y_k - Y_eq`) and 3-way hybrid `MidCollar` viscous absorption.
It does NOT prove global regularity for arbitrary large smooth data on forced `T^3`
and does NOT solve the Clay Millennium Problem for 3D Navier-Stokes on free `R^3` (`f ≡ 0`).
-/

namespace NSForcedT3
namespace StageAB18

/-- Excess above the persistent forcing equilibrium floor `Y_eq`. -/
def excess (Y Y_eq : Nat) : Nat := Y - Y_eq

/-- Number of burst steps in `[0, n)`. -/
def burstCount (isBurst : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => burstCount isBurst n + if isBurst n then 1 else 0

/-- Number of calm steps in `[0, n)`. -/
def calmCount (isBurst : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => calmCount isBurst n + if isBurst n then 0 else 1

/-- Theorem 1: A forced-attractor calm step `q * Y_next ≤ p * Y + (q - p) * Y_eq`
    with `p ≤ q` induces an exact homogeneous contraction on the truncated excess. -/
theorem inhomogeneous_calm_excess_contraction
    {p q Y Y_next Y_eq : Nat}
    (hpq : p ≤ q)
    (hcalm : q * Y_next ≤ p * Y + (q - p) * Y_eq) :
    q * excess Y_next Y_eq ≤ p * excess Y Y_eq := by
  unfold excess
  cases Nat.lt_or_ge Y_eq Y_next with
  | inr hle =>
    rw [Nat.sub_eq_zero_of_le hle, Nat.mul_zero]
    exact Nat.zero_le _
  | inl hgt =>
    rw [Nat.mul_sub_left_distrib]
    refine Nat.sub_le_iff_le_add.mpr ?_
    cases Nat.lt_or_ge Y_eq Y with
    | inr hY =>
      have h1 : p * Y + (q - p) * Y_eq ≤ p * Y_eq + (q - p) * Y_eq :=
        Nat.add_le_add_right (Nat.mul_le_mul_left p hY) _
      have h2 : p * Y_eq + (q - p) * Y_eq = q * Y_eq := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hpq]
      have h3 : q * Y_next ≤ q * Y_eq := Nat.le_trans hcalm (h2 ▸ h1)
      exact Nat.le_trans h3 (Nat.le_add_left _ _)
    | inl hY =>
      have hsub : p * Y_eq ≤ p * Y := Nat.mul_le_mul_left p (Nat.le_of_lt hY)
      have hdecomp : p * (Y - Y_eq) + q * Y_eq = p * Y + (q - p) * Y_eq := by
        have hqeq : q * Y_eq = p * Y_eq + (q - p) * Y_eq := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' hpq]
        rw [Nat.mul_sub_left_distrib, hqeq, ← Nat.add_assoc, Nat.sub_add_cancel hsub]
      rw [hdecomp]
      exact hcalm

/-- Theorem 2: An excess-relative burst step transfers directly to the excess coordinate. -/
theorem excess_burst_step
    {M Y Y_next Y_eq : Nat}
    (hburst : Y_next ≤ M * excess Y Y_eq + Y_eq) :
    excess Y_next Y_eq ≤ M * excess Y Y_eq := by
  unfold excess at *
  exact Nat.sub_le_of_le_add hburst

/-- Theorem 3: Interleaved multiplicative balance for any schedule of excess-burst
    steps and forced-attractor calm steps. -/
theorem inhomogeneous_burst_calm_balance
    {p q M Y_eq : Nat}
    {Y : Nat → Nat}
    {isBurst : Nat → Bool}
    (hpq : p ≤ q)
    (hburst : ∀ k, isBurst k = true → Y (k + 1) ≤ M * excess (Y k) Y_eq + Y_eq)
    (hcalm : ∀ k, isBurst k = false → q * Y (k + 1) ≤ p * Y k + (q - p) * Y_eq) :
    ∀ n,
      q ^ calmCount isBurst n * excess (Y n) Y_eq ≤
        M ^ burstCount isBurst n * p ^ calmCount isBurst n * excess (Y 0) Y_eq
  | 0 => by
    simp [burstCount, calmCount]
  | n + 1 => by
    have ih := inhomogeneous_burst_calm_balance hpq hburst hcalm n
    cases hb : isBurst n with
    | false =>
      have hstep : q * excess (Y (n + 1)) Y_eq ≤ p * excess (Y n) Y_eq :=
        inhomogeneous_calm_excess_contraction hpq (hcalm n hb)
      simp only [burstCount, calmCount, hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      calc
        q ^ (calmCount isBurst n + 1) * excess (Y (n + 1)) Y_eq
            = q ^ calmCount isBurst n * (q * excess (Y (n + 1)) Y_eq) := by
              rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ q ^ calmCount isBurst n * (p * excess (Y n) Y_eq) :=
              Nat.mul_le_mul_left _ hstep
        _ = p * (q ^ calmCount isBurst n * excess (Y n) Y_eq) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (q ^ calmCount isBurst n) p, Nat.mul_assoc]
        _ ≤ p * (M ^ burstCount isBurst n * p ^ calmCount isBurst n * excess (Y 0) Y_eq) :=
              Nat.mul_le_mul_left _ ih
        _ = M ^ burstCount isBurst n * p ^ (calmCount isBurst n + 1) * excess (Y 0) Y_eq := by
              rw [Nat.pow_succ]
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    | true =>
      have hstep : excess (Y (n + 1)) Y_eq ≤ M * excess (Y n) Y_eq :=
        excess_burst_step (hburst n hb)
      simp only [burstCount, calmCount, hb, ↓reduceIte, Nat.add_zero]
      calc
        q ^ calmCount isBurst n * excess (Y (n + 1)) Y_eq
            ≤ q ^ calmCount isBurst n * (M * excess (Y n) Y_eq) :=
              Nat.mul_le_mul_left _ hstep
        _ = M * (q ^ calmCount isBurst n * excess (Y n) Y_eq) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (q ^ calmCount isBurst n) M, Nat.mul_assoc]
        _ ≤ M * (M ^ burstCount isBurst n * p ^ calmCount isBurst n * excess (Y 0) Y_eq) :=
              Nat.mul_le_mul_left _ ih
        _ = M ^ (burstCount isBurst n + 1) * p ^ calmCount isBurst n * excess (Y 0) Y_eq := by
              rw [Nat.pow_succ]
              simp only [Nat.mul_assoc, Nat.mul_comm]

/-- Theorem 4: Global attractor ceiling with persistent forcing floor `Y_eq`
    (cures DEAD-END-S). -/
theorem inhomogeneous_attractor_ceiling
    {p q M Y_eq n : Nat}
    {Y : Nat → Nat}
    {isBurst : Nat → Bool}
    (hq : 0 < q)
    (hpq : p ≤ q)
    (hburst : ∀ k, isBurst k = true → Y (k + 1) ≤ M * excess (Y k) Y_eq + Y_eq)
    (hcalm : ∀ k, isBurst k = false → q * Y (k + 1) ≤ p * Y k + (q - p) * Y_eq)
    (hdom : M ^ burstCount isBurst n * p ^ calmCount isBurst n ≤ q ^ calmCount isBurst n) :
    Y n ≤ Y_eq + excess (Y 0) Y_eq := by
  have hbal := inhomogeneous_burst_calm_balance hpq hburst hcalm n
  have hmul :
      q ^ calmCount isBurst n * excess (Y n) Y_eq ≤
        q ^ calmCount isBurst n * excess (Y 0) Y_eq :=
    Nat.le_trans hbal (Nat.mul_le_mul_right _ hdom)
  have hpow : 0 < q ^ calmCount isBurst n := Nat.pow_pos hq
  have hex : excess (Y n) Y_eq ≤ excess (Y 0) Y_eq :=
    Nat.le_of_mul_le_mul_left hmul hpow
  unfold excess at hex
  rw [Nat.add_comm]
  exact Nat.sub_le_iff_le_add.mp hex

/-- Theorem 5: Under a 3-way hybrid decomposition, `S_mid` controlled by `I_dir_mid`
    together with `S_core` is completely absorbed by viscous dissipation `nu * P`
    (addresses DEAD-END-T). -/
theorem hybrid_midcollar_idir_absorption
    {q S_mid S_core c_mid I_dir_mid P nu_mid nu_core nu : Nat}
    (hq : 0 < q)
    (hmid : q * S_mid ≤ c_mid * I_dir_mid)
    (hdir : I_dir_mid ≤ P)
    (hcmid : c_mid ≤ nu_mid * q)
    (hcore : S_core ≤ nu_core * P)
    (hnu : nu_mid + nu_core ≤ nu) :
    S_mid + S_core ≤ nu * P := by
  have hqmid : q * S_mid ≤ q * (nu_mid * P) := by
    calc
      q * S_mid ≤ c_mid * I_dir_mid := hmid
      _ ≤ c_mid * P := Nat.mul_le_mul_left _ hdir
      _ ≤ (nu_mid * q) * P := Nat.mul_le_mul_right _ hcmid
      _ = q * (nu_mid * P) := by
          rw [Nat.mul_comm nu_mid q, Nat.mul_assoc]
  have hSmid : S_mid ≤ nu_mid * P := Nat.le_of_mul_le_mul_left hqmid hq
  calc
    S_mid + S_core ≤ nu_mid * P + nu_core * P := Nat.add_le_add hSmid hcore
    _ = (nu_mid + nu_core) * P := (Nat.add_mul nu_mid nu_core P).symm
    _ ≤ nu * P := Nat.mul_le_mul_right _ hnu

/-- Theorem 6: Concrete certified witness via `decide` exercising the forced-attractor
    calm step in excess coordinates and `MidCollar` `I_dir` viscous absorption. -/
theorem excess_midcollar_witness_certified :
    excess 28 20 = 8 ∧
    excess 26 20 = 6 ∧
    4 * 26 ≤ 3 * 28 + (4 - 3) * 20 ∧
    4 * excess 26 20 ≤ 3 * excess 28 20 ∧
    10 * 12 ≤ 3 * 40 ∧
    (40 : Nat) ≤ 100 ∧
    3 ≤ 1 * 10 ∧
    100 ≤ 1 * 100 ∧
    1 + 1 ≤ 2 ∧
    12 + 100 ≤ 2 * 100 := by
  decide

#print axioms inhomogeneous_calm_excess_contraction
#print axioms excess_burst_step
#print axioms inhomogeneous_burst_calm_balance
#print axioms inhomogeneous_attractor_ceiling
#print axioms hybrid_midcollar_idir_absorption
#print axioms excess_midcollar_witness_certified

end StageAB18
end NSForcedT3
