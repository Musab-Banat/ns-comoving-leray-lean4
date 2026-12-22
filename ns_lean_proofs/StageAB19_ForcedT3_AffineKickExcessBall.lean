/-!
# Stage AB-19: Forced T^3 Affine Floor-Kick Absorption & Absorbing Excess-Ball Invariance

Scope: Forced 3D incompressible Navier-Stokes on the periodic 3-torus `T^3 = (R/2πZ)^3`.
Pure Lean 4 Core (`Init` only: `Nat` and `Bool`, zero Mathlib, zero `sorry`,
zero `admit`, zero `native_decide`, zero `bv_decide`, standard axioms only).

Honesty Note:
This file proves discrete algebraic/inductive invariance bounds for absorbing
excess balls under repeated affine floor-kick bursts (`K = (M - 1) * Y_eq`) and
three-way hybrid palinstrophy budget separation. It does NOT prove global
regularity for arbitrary large smooth data on forced `T^3` and does NOT solve
the Clay Millennium Problem for 3D Navier-Stokes on free `R^3` (`f ≡ 0`).
-/

namespace NSForcedT3
namespace StageAB19

/-- Excess enstrophy above the forced equilibrium floor `Y_eq` (truncated in `Nat`). -/
def excess (Y Y_eq : Nat) : Nat := Y - Y_eq

private theorem le_sub_add (a b : Nat) : a ≤ (a - b) + b := by
  cases Nat.le_total b a with
  | inl hle => exact Nat.le_of_eq (Nat.sub_add_cancel hle).symm
  | inr hge =>
    calc a ≤ b := hge
      _ = 0 + b := (Nat.zero_add b).symm
      _ ≤ (a - b) + b := Nat.add_le_add_right (Nat.zero_le _) b

/-- **Theorem 1 (`full_burst_to_affine_excess`)**:
Translating a full-enstrophy burst `Y_next ≤ M * Y` (`1 ≤ M`) into excess
coordinates `excess Y Y_eq = Y - Y_eq` introduces an additive floor kick
`(M - 1) * Y_eq`. -/
theorem full_burst_to_affine_excess
    {M Y Y_next Y_eq : Nat}
    (hM : 1 ≤ M)
    (hburst : Y_next ≤ M * Y) :
    excess Y_next Y_eq ≤ M * excess Y Y_eq + (M - 1) * Y_eq := by
  unfold excess
  have hY : Y ≤ (Y - Y_eq) + Y_eq := le_sub_add Y Y_eq
  have hMY : M * Y ≤ M * ((Y - Y_eq) + Y_eq) := Nat.mul_le_mul_left M hY
  have hkick : M * Y_eq = (M - 1) * Y_eq + Y_eq := by
    calc M * Y_eq
        = ((M - 1) + 1) * Y_eq := by rw [Nat.sub_add_cancel hM]
      _ = (M - 1) * Y_eq + 1 * Y_eq := Nat.add_mul (M - 1) 1 Y_eq
      _ = (M - 1) * Y_eq + Y_eq := by rw [Nat.one_mul]
  have hbound : Y_next ≤ (M * (Y - Y_eq) + (M - 1) * Y_eq) + Y_eq := by
    calc Y_next
        ≤ M * Y := hburst
      _ ≤ M * ((Y - Y_eq) + Y_eq) := hMY
      _ = M * (Y - Y_eq) + M * Y_eq := Nat.mul_add M (Y - Y_eq) Y_eq
      _ = M * (Y - Y_eq) + ((M - 1) * Y_eq + Y_eq) := by rw [hkick]
      _ = (M * (Y - Y_eq) + (M - 1) * Y_eq) + Y_eq := (Nat.add_assoc _ _ _).symm
  exact Nat.sub_le_of_le_add hbound

/-- **Theorem 2 (`affine_burst_calm_block_invariance`)**:
If a burst step adds an affine floor kick `E_mid ≤ M * E + K` and a calm block
contracts by `p / q` (`q * E_next ≤ p * E_mid`, `0 < q`), then any radius `B`
satisfying `p * (M * B + K) ≤ q * B` is forward-invariant. -/
theorem affine_burst_calm_block_invariance
    {p q M K E E_mid E_next B : Nat}
    (hq : 0 < q)
    (hburst : E_mid ≤ M * E + K)
    (hcalm : q * E_next ≤ p * E_mid)
    (habs : p * (M * B + K) ≤ q * B)
    (hE : E ≤ B) :
    E_next ≤ B := by
  have hME : M * E + K ≤ M * B + K :=
    Nat.add_le_add_right (Nat.mul_le_mul_left M hE) K
  have hchain : q * E_next ≤ q * B := by
    calc q * E_next
        ≤ p * E_mid := hcalm
      _ ≤ p * (M * E + K) := Nat.mul_le_mul_left p hburst
      _ ≤ p * (M * B + K) := Nat.mul_le_mul_left p hME
      _ ≤ q * B := habs
  exact Nat.le_of_mul_le_mul_left hchain hq

/-- **Theorem 3 (`iterated_affine_block_attractor_cap`)**:
Induction over `m : Nat` burst-calm blocks with persistent affine floor kick
`K`: if `E 0 ≤ B`, `0 < q`, `p * (M * B + K) ≤ q * B`, and each block satisfies
`q * E (m + 1) ≤ p * (M * E m + K)`, then `∀ m, E m ≤ B`. -/
theorem iterated_affine_block_attractor_cap
    {p q M K B : Nat}
    (E : Nat → Nat)
    (hq : 0 < q)
    (h0 : E 0 ≤ B)
    (habs : p * (M * B + K) ≤ q * B)
    (hstep : ∀ m, q * E (m + 1) ≤ p * (M * E m + K)) :
    ∀ m, E m ≤ B := by
  intro m
  induction m with
  | zero => exact h0
  | succ m ih =>
    exact affine_burst_calm_block_invariance hq (Nat.le_refl (M * E m + K)) (hstep m) habs ih

/-- **Theorem 4 (`full_burst_kick_ball_radius_bound`)**:
Specialization of `iterated_affine_block_attractor_cap` with
`K = (M - 1) * Y_eq`, directly curing `DEAD-END-U`: under repeated
full-enstrophy bursts `Y_mid k ≤ M * Y k` followed by forced-attractor calm
contractions `q * excess (Y (k + 1)) Y_eq ≤ p * excess (Y_mid k) Y_eq`, the
full enstrophy stays uniformly inside `Y_eq + B` for all `k`. -/
theorem full_burst_kick_ball_radius_bound
    {p q M Y_eq B : Nat}
    (Y Y_mid : Nat → Nat)
    (hM : 1 ≤ M)
    (hq : 0 < q)
    (h0 : Y 0 ≤ Y_eq + B)
    (habs : p * (M * B + (M - 1) * Y_eq) ≤ q * B)
    (hburst : ∀ k, Y_mid k ≤ M * Y k)
    (hcalm : ∀ k, q * excess (Y (k + 1)) Y_eq ≤ p * excess (Y_mid k) Y_eq) :
    ∀ k, Y k ≤ Y_eq + B := by
  have hE0 : excess (Y 0) Y_eq ≤ B := by
    unfold excess
    exact Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact h0)
  have hstep : ∀ k,
      q * excess (Y (k + 1)) Y_eq ≤ p * (M * excess (Y k) Y_eq + (M - 1) * Y_eq) := by
    intro k
    have hk := full_burst_to_affine_excess (Y_eq := Y_eq) hM (hburst k)
    exact Nat.le_trans (hcalm k) (Nat.mul_le_mul_left p hk)
  have hEcap : ∀ k, excess (Y k) Y_eq ≤ B :=
    iterated_affine_block_attractor_cap (fun k => excess (Y k) Y_eq) hq hE0 habs hstep
  intro k
  have hk := hEcap k
  unfold excess at hk
  calc Y k
      ≤ (Y k - Y_eq) + Y_eq := le_sub_add (Y k) Y_eq
    _ ≤ B + Y_eq := Nat.add_le_add_right hk Y_eq
    _ = Y_eq + B := Nat.add_comm B Y_eq

/-- **Theorem 5 (`three_way_hybrid_full_budget`)**:
Extends the mid-collar + core palinstrophy absorption budget to include the weak
floor term `S_wf ≤ G_wf * Y`, leaving only the linear-in-`Y` residual
`G_wf * Y`. -/
theorem three_way_hybrid_full_budget
    {S_mid S_core S_wf nu_mid nu_core nu P G_wf Y : Nat}
    (habs : S_mid + S_core ≤ (nu_mid + nu_core) * P)
    (hwf : S_wf ≤ G_wf * Y)
    (hnu : nu_mid + nu_core ≤ nu) :
    S_mid + S_core + S_wf ≤ nu * P + G_wf * Y := by
  have hmidcore : S_mid + S_core ≤ nu * P :=
    Nat.le_trans habs (Nat.mul_le_mul_right P hnu)
  exact Nat.add_le_add hmidcore hwf

/-- **Theorem 6 (`affine_kick_attractor_witness_certified`)**:
Concrete `decide`-certified witness with `M = 2, Y_eq = 10, K = 10, p = 2,
q = 5, B = 20` (exact tight saturation `2 * (2 * 20 + 10) = 100 = 5 * 20`),
numeric check of `full_burst_to_affine_excess` at `Y = 25, Y_next = 50`, and
numeric check of `three_way_hybrid_full_budget`. -/
theorem affine_kick_attractor_witness_certified :
    2 * (2 * 20 + (2 - 1) * 10) ≤ 5 * 20 ∧
    2 * (2 * 20 + (2 - 1) * 10) = 5 * 20 ∧
    excess (2 * 25) 10 ≤ 2 * excess 25 10 + (2 - 1) * 10 ∧
    excess (2 * 25) 10 = 40 ∧
    (30 + 20 ≤ (3 + 2) * 10 ∧ 12 ≤ 4 * 3 ∧ 3 + 2 ≤ 6 ∧ 30 + 20 + 12 ≤ 6 * 10 + 4 * 3) := by
  decide

#print axioms full_burst_to_affine_excess
#print axioms affine_burst_calm_block_invariance
#print axioms iterated_affine_block_attractor_cap
#print axioms full_burst_kick_ball_radius_bound
#print axioms three_way_hybrid_full_budget
#print axioms affine_kick_attractor_witness_certified

end StageAB19
end NSForcedT3
