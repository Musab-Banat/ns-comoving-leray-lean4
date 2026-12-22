/-
Stage AB-23: Dyadic Shell & Mid-Band Energy-Enstrophy Tightening
Forced 3D Navier-Stokes on T^3 = (R / 2pi Z)^3
Branch: neon/forced-t3-stage-ab | Directory: ns_lean_proofs/
Toolchain: Lean 4 Core (Init only: Nat and Bool, ZERO Mathlib)

Honesty note:
لم أثبت المسألة.
This file formalizes pure algebraic two-shell and three-band dyadic
refinements of the low-mode enstrophy energy-ball cap, fractional ring
energy-drop tightening curing the loose K^2 inflation of DEAD-END-AC,
three-band viscous absorption isolating the constant floor to |k| < K_0,
and exact non-negative savings over Stage AB-22's single-shell ceiling.
These Forced T^3 Stage AB results do NOT prove global regularity for arbitrary
large smooth initial data on T^3 and do NOT solve the Clay Millennium Problem
for free 3D Navier-Stokes on R^3 (f === 0).
-/

namespace NSForcedT3.StageAB23

/-- Theorem 1 (`two_shell_low_mode_enstrophy_refinement`):
Splitting the low-mode ball `|k| < K` into an inner core `|k| < K_0` (`K02 = K_0^2`)
and an intermediate ring `K_0 ≤ |k| < K` (`K2 = K^2`) refines the single-shell cap
`Y_lo ≤ K2 * E_max` to `Y_lo ≤ K02 * E_core + K2 * E_ring ≤ K2 * E_max`. -/
theorem two_shell_low_mode_enstrophy_refinement
    (Y_lo Y_core Y_ring K02 K2 E_core E_ring E_max : Nat)
    (hY : Y_lo = Y_core + Y_ring)
    (hCore : Y_core ≤ K02 * E_core)
    (hRing : Y_ring ≤ K2 * E_ring)
    (hE : E_core + E_ring ≤ E_max)
    (hK : K02 ≤ K2) :
    Y_lo ≤ K02 * E_core + K2 * E_ring ∧
    K02 * E_core + K2 * E_ring ≤ K2 * E_max := by
  constructor
  · rw [hY]
    exact Nat.add_le_add hCore hRing
  · have h1 : K02 * E_core ≤ K2 * E_core := Nat.mul_le_mul_right E_core hK
    have h2 : K02 * E_core + K2 * E_ring ≤ K2 * E_core + K2 * E_ring :=
      Nat.add_le_add_right h1 (K2 * E_ring)
    have h3 : K2 * E_core + K2 * E_ring = K2 * (E_core + E_ring) :=
      (Nat.mul_add K2 E_core E_ring).symm
    have h4 : K2 * (E_core + E_ring) ≤ K2 * E_max := Nat.mul_le_mul_left K2 hE
    rw [h3] at h2
    exact Nat.le_trans h2 h4

/-- Theorem 2 (`dyadic_energy_drop_enstrophy_cap`):
If the intermediate ring carries at most a rational fraction `a / b` of the energy ball
(`b * E_ring ≤ a * E_max`), the low-mode enstrophy cap drops from `K^2 * E_max` to
`(K_0^2 + (a/b) * K^2) * E_max`. -/
theorem dyadic_energy_drop_enstrophy_cap
    (Y_lo Y_core Y_ring K02 K2 E_core E_ring E_max a b : Nat)
    (hY : Y_lo = Y_core + Y_ring)
    (hCore : Y_core ≤ K02 * E_core)
    (hRing : Y_ring ≤ K2 * E_ring)
    (hEcore : E_core ≤ E_max)
    (hEring : b * E_ring ≤ a * E_max) :
    b * Y_lo ≤ (b * K02 + a * K2) * E_max := by
  have h1 : b * Y_lo = b * Y_core + b * Y_ring := by
    rw [hY, Nat.mul_add]
  have hCoreBound : b * Y_core ≤ b * K02 * E_max := by
    calc b * Y_core
        ≤ b * (K02 * E_core) := Nat.mul_le_mul_left b hCore
      _ ≤ b * (K02 * E_max) := Nat.mul_le_mul_left b (Nat.mul_le_mul_left K02 hEcore)
      _ = b * K02 * E_max := (Nat.mul_assoc b K02 E_max).symm
  have hRingBound : b * Y_ring ≤ a * K2 * E_max := by
    calc b * Y_ring
        ≤ b * (K2 * E_ring) := Nat.mul_le_mul_left b hRing
      _ = K2 * (b * E_ring) := by
            rw [← Nat.mul_assoc b K2 E_ring, Nat.mul_comm b K2, Nat.mul_assoc K2 b E_ring]
      _ ≤ K2 * (a * E_max) := Nat.mul_le_mul_left K2 hEring
      _ = a * K2 * E_max := by
            rw [← Nat.mul_assoc K2 a E_max, Nat.mul_comm K2 a]
  calc b * Y_lo
      = b * Y_core + b * Y_ring := h1
    _ ≤ b * K02 * E_max + a * K2 * E_max := Nat.add_le_add hCoreBound hRingBound
    _ = (b * K02 + a * K2) * E_max := (Nat.add_mul (b * K02) (a * K2) E_max).symm

/-- Theorem 3 (`dyadic_low_mode_residual_tight_bound`):
Combining `S_wf_lo ≤ G_wf * Y_lo` with Theorem 2 yields the tightened
low-mode weak-floor residual bound `b * S_wf_lo ≤ G_wf * (b * K02 + a * K2) * E_max`. -/
theorem dyadic_low_mode_residual_tight_bound
    (S_wf_lo G_wf Y_lo Y_core Y_ring K02 K2 E_core E_ring E_max a b : Nat)
    (hSwf : S_wf_lo ≤ G_wf * Y_lo)
    (hY : Y_lo = Y_core + Y_ring)
    (hCore : Y_core ≤ K02 * E_core)
    (hRing : Y_ring ≤ K2 * E_ring)
    (hEcore : E_core ≤ E_max)
    (hEring : b * E_ring ≤ a * E_max) :
    b * S_wf_lo ≤ G_wf * (b * K02 + a * K2) * E_max := by
  have hCap : b * Y_lo ≤ (b * K02 + a * K2) * E_max :=
    dyadic_energy_drop_enstrophy_cap Y_lo Y_core Y_ring K02 K2 E_core E_ring E_max a b
      hY hCore hRing hEcore hEring
  calc b * S_wf_lo
      ≤ b * (G_wf * Y_lo) := Nat.mul_le_mul_left b hSwf
    _ = G_wf * (b * Y_lo) := by
          rw [← Nat.mul_assoc b G_wf Y_lo, Nat.mul_comm b G_wf, Nat.mul_assoc G_wf b Y_lo]
    _ ≤ G_wf * ((b * K02 + a * K2) * E_max) := Nat.mul_le_mul_left G_wf hCap
    _ = G_wf * (b * K02 + a * K2) * E_max := (Nat.mul_assoc G_wf (b * K02 + a * K2) E_max).symm

/-- Theorem 4 (`three_band_viscous_core_floor`):
Absorbs BOTH the intermediate ring `K_0 ≤ |k| < K` and the high tail `|k| ≥ K`
into `nu_spare * P`, confining the constant energy-ball floor solely to the
inner core `|k| < K_0`:
`S_mid + S_core + S_wf ≤ nu * P + G_wf * K02 * E_max`. -/
theorem three_band_viscous_core_floor
    (S_mid S_core S_wf S_wf_core S_wf_ring S_wf_hi
     G_wf Y_core Y_ring Y_hi K02 K2 E_core E_max
     nu nu_used nu_spare P P_ring P_hi : Nat)
    (hSwf : S_wf = S_wf_core + S_wf_ring + S_wf_hi)
    (hSwfCore : S_wf_core ≤ G_wf * Y_core)
    (hYcore : Y_core ≤ K02 * E_core)
    (hEcore : E_core ≤ E_max)
    (hSwfRing : S_wf_ring ≤ G_wf * Y_ring)
    (hGRing : G_wf ≤ nu_spare * K02)
    (hPRing : K02 * Y_ring ≤ P_ring)
    (hSwfHi : S_wf_hi ≤ G_wf * Y_hi)
    (hGHi : G_wf ≤ nu_spare * K2)
    (hPHi : K2 * Y_hi ≤ P_hi)
    (hP : P_ring + P_hi ≤ P)
    (hMain : S_mid + S_core ≤ nu_used * P)
    (hNu : nu_used + nu_spare ≤ nu) :
    S_mid + S_core + S_wf ≤ nu * P + G_wf * K02 * E_max := by
  have hCoreFloor : S_wf_core ≤ G_wf * K02 * E_max := by
    calc S_wf_core
        ≤ G_wf * Y_core := hSwfCore
      _ ≤ G_wf * (K02 * E_core) := Nat.mul_le_mul_left G_wf hYcore
      _ ≤ G_wf * (K02 * E_max) := Nat.mul_le_mul_left G_wf (Nat.mul_le_mul_left K02 hEcore)
      _ = G_wf * K02 * E_max := (Nat.mul_assoc G_wf K02 E_max).symm
  have hRingVisc : S_wf_ring ≤ nu_spare * P_ring := by
    calc S_wf_ring
        ≤ G_wf * Y_ring := hSwfRing
      _ ≤ (nu_spare * K02) * Y_ring := Nat.mul_le_mul_right Y_ring hGRing
      _ = nu_spare * (K02 * Y_ring) := Nat.mul_assoc nu_spare K02 Y_ring
      _ ≤ nu_spare * P_ring := Nat.mul_le_mul_left nu_spare hPRing
  have hHiVisc : S_wf_hi ≤ nu_spare * P_hi := by
    calc S_wf_hi
        ≤ G_wf * Y_hi := hSwfHi
      _ ≤ (nu_spare * K2) * Y_hi := Nat.mul_le_mul_right Y_hi hGHi
      _ = nu_spare * (K2 * Y_hi) := Nat.mul_assoc nu_spare K2 Y_hi
      _ ≤ nu_spare * P_hi := Nat.mul_le_mul_left nu_spare hPHi
  have hNonCore : S_wf_ring + S_wf_hi ≤ nu_spare * P := by
    calc S_wf_ring + S_wf_hi
        ≤ nu_spare * P_ring + nu_spare * P_hi := Nat.add_le_add hRingVisc hHiVisc
      _ = nu_spare * (P_ring + P_hi) := (Nat.mul_add nu_spare P_ring P_hi).symm
      _ ≤ nu_spare * P := Nat.mul_le_mul_left nu_spare hP
  calc S_mid + S_core + S_wf
      = (S_mid + S_core) + (S_wf_core + (S_wf_ring + S_wf_hi)) := by
          rw [hSwf, Nat.add_assoc S_wf_core S_wf_ring S_wf_hi]
    _ = ((S_mid + S_core) + (S_wf_ring + S_wf_hi)) + S_wf_core := by
          rw [Nat.add_comm S_wf_core (S_wf_ring + S_wf_hi), ← Nat.add_assoc]
    _ ≤ (nu_used * P + nu_spare * P) + G_wf * K02 * E_max :=
          Nat.add_le_add (Nat.add_le_add hMain hNonCore) hCoreFloor
    _ = (nu_used + nu_spare) * P + G_wf * K02 * E_max := by
          rw [← Nat.add_mul]
    _ ≤ nu * P + G_wf * K02 * E_max :=
          Nat.add_le_add_right (Nat.mul_le_mul_right P hNu) (G_wf * K02 * E_max)

/-- Theorem 5 (`strict_savings_over_single_shell`):
Quantifies the exact non-negative savings `(K2 - K02) * E_core` achieved by
the two-shell split over Stage AB-22's single-shell ceiling `K2 * E_max`. -/
theorem strict_savings_over_single_shell
    (K02 K2 E_core E_ring E_max : Nat)
    (hK : K02 ≤ K2)
    (hE : E_core + E_ring ≤ E_max) :
    (K02 * E_core + K2 * E_ring) + (K2 - K02) * E_core ≤ K2 * E_max := by
  have hCombine : K02 * E_core + (K2 - K02) * E_core = K2 * E_core := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hK]
  calc (K02 * E_core + K2 * E_ring) + (K2 - K02) * E_core
      = (K02 * E_core + (K2 - K02) * E_core) + K2 * E_ring := by
          rw [Nat.add_assoc, Nat.add_comm (K2 * E_ring) ((K2 - K02) * E_core), ← Nat.add_assoc]
    _ = K2 * E_core + K2 * E_ring := by rw [hCombine]
    _ = K2 * (E_core + E_ring) := (Nat.mul_add K2 E_core E_ring).symm
    _ ≤ K2 * E_max := Nat.mul_le_mul_left K2 hE

/-- Theorem 6 (`dyadic_shell_tightening_witness_certified`):
Concrete `decide`-certified witness with `K02 = 16` (`K_0 = 4`), `K2 = 100` (`K = 10`),
`a = 1`, `b = 10` (`E_ring ≤ 0.1 * E_max`), `E_max = 3`, verifying
`10 * 78 ≤ (10 * 16 + 1 * 100) * 3 = 780 < 3000 = 10 * 100 * 3`. -/
theorem dyadic_shell_tightening_witness_certified :
    10 * 78 ≤ (10 * 16 + 1 * 100) * 3 ∧
    (10 * 16 + 1 * 100) * 3 = 780 ∧
    780 < 3000 ∧
    3000 = 10 * 100 * 3 := by
  decide

#print axioms two_shell_low_mode_enstrophy_refinement
#print axioms dyadic_energy_drop_enstrophy_cap
#print axioms dyadic_low_mode_residual_tight_bound
#print axioms three_band_viscous_core_floor
#print axioms strict_savings_over_single_shell
#print axioms dyadic_shell_tightening_witness_certified

end NSForcedT3.StageAB23
