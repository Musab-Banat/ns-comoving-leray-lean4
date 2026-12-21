/-!
# Stage AB (R2 - Audited): Algebraic Riccati Barrier for Forced 3D Navier-Stokes on T^3

honesty_note:
This file formalizes ONLY the algebraic Riccati trapping barrier inequality
associated with the small-data / large-viscosity enstrophy estimate on the forced
periodic 3-torus T^3 (Stage AB, branch `neon/forced-t3-stage-ab`).
It does NOT prove global regularity for arbitrary large smooth data on T^3,
and it does NOT solve the Clay Millennium Problem on free R^3 (f ≡ 0).
-/

namespace NSForcedT3.StageAB

def honesty_note : String :=
  "Stage AB (Forced T^3): Proves only the algebraic Riccati trapping barrier for small data/forcing on T^3. Does NOT solve the Clay Millennium Problem on free R^3 (f == 0)."

theorem riccati_barrier_trapping
    (nu K Y F : Nat)
    (h_small_enstrophy : 2 * K * (Y * Y) ≤ nu * nu * nu * nu)
    (h_small_forcing   : 4 * F ≤ nu * nu * Y) :
    2 * K * (Y * Y * Y) + 4 * (nu * nu) * F ≤ 2 * (nu * nu * nu * nu) * Y := by
  have h1 : 2 * K * (Y * Y) * Y ≤ (nu * nu * nu * nu) * Y :=
    Nat.mul_le_mul_right Y h_small_enstrophy
  have h2 : (nu * nu) * (4 * F) ≤ (nu * nu) * (nu * nu * Y) :=
    Nat.mul_le_mul_left (nu * nu) h_small_forcing
  have h1' : 2 * K * (Y * Y * Y) ≤ (nu * nu * nu * nu) * Y := by
    rw [Nat.mul_assoc] at h1
    exact h1
  have h2' : 4 * (nu * nu) * F ≤ (nu * nu * nu * nu) * Y := by
    have hL : (nu * nu) * (4 * F) = 4 * (nu * nu) * F := by
      rw [← Nat.mul_assoc, Nat.mul_comm (nu * nu) 4]
    have hR : (nu * nu) * (nu * nu * Y) = (nu * nu * nu * nu) * Y := by
      simp only [Nat.mul_assoc]
    rw [hL, hR] at h2
    exact h2
  have hsum : 2 * K * (Y * Y * Y) + 4 * (nu * nu) * F ≤
      (nu * nu * nu * nu) * Y + (nu * nu * nu * nu) * Y :=
    Nat.add_le_add h1' h2'
  have hRHS : (nu * nu * nu * nu) * Y + (nu * nu * nu * nu) * Y =
      2 * (nu * nu * nu * nu) * Y := by
    rw [← Nat.two_mul, ← Nat.mul_assoc]
  rw [hRHS] at hsum
  exact hsum

theorem energy_absorbing_ball_step
    (nu E F : Nat)
    (h_ball : F ≤ nu * nu * E) :
    2 * F ≤ 2 * (nu * nu * E) :=
  Nat.mul_le_mul_left 2 h_ball

#print axioms riccati_barrier_trapping
#print axioms energy_absorbing_ball_step

end NSForcedT3.StageAB
