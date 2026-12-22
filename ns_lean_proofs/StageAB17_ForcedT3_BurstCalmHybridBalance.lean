/-!
# Stage AB-17: Forced T^3 Burst-Calm Multiplicative Balance & Hybrid Threshold Bounds

Scope: Forced 3D incompressible Navier-Stokes on the periodic 3-torus `T^3 = (R/2πZ)^3`.
Pure Lean 4 Core (`Init` only: `Nat` and `Bool`, zero Mathlib, zero `sorry`,
zero `admit`, zero `native_decide`, zero `bv_decide`, standard axioms only).

Honesty Note:
This file proves discrete division-free multiplicative balance inequalities for
interleaved burst/calm enstrophy schedules and hybrid `min`/`max` RMS-L^∞ threshold
bounds. It does NOT prove global regularity for arbitrary large smooth data on forced
`T^3` and does NOT solve the Clay Millennium Problem for 3D Navier-Stokes on free
`R^3` (`f ≡ 0`).
-/

namespace NSForcedT3.StageAB17

/-- Number of burst steps among `0, 1, ..., n - 1`. -/
def burstCount (isBurst : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => burstCount isBurst n + (if isBurst n then 1 else 0)

/-- Number of calm steps among `0, 1, ..., n - 1`. -/
def calmCount (isBurst : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => calmCount isBurst n + (if isBurst n then 0 else 1)

/-- Theorem 1: Division-free burst-calm multiplicative balance along any interleaved schedule.
Burst steps amplify by at most `M`; calm steps contract by `p / q` (`q * Y (k + 1) ≤ p * Y k`). -/
theorem burst_calm_multiplicative_balance
    (isBurst : Nat → Bool) (Y : Nat → Nat) (M p q : Nat)
    (hBurst : ∀ k, isBurst k = true → Y (k + 1) ≤ M * Y k)
    (hCalm : ∀ k, isBurst k = false → q * Y (k + 1) ≤ p * Y k) :
    ∀ n,
      q ^ calmCount isBurst n * Y n ≤
        M ^ burstCount isBurst n * p ^ calmCount isBurst n * Y 0 := by
  intro n
  induction n with
  | zero =>
    simp [burstCount, calmCount]
  | succ k ih =>
    cases h : isBurst k with
    | true =>
      have hk : Y (k + 1) ≤ M * Y k := hBurst k h
      simp only [burstCount, calmCount, h, ite_true, Nat.add_zero]
      calc
        q ^ calmCount isBurst k * Y (k + 1)
            ≤ q ^ calmCount isBurst k * (M * Y k) := Nat.mul_le_mul_left _ hk
        _ = M * (q ^ calmCount isBurst k * Y k) := by
              rw [Nat.mul_left_comm]
        _ ≤ M * (M ^ burstCount isBurst k * p ^ calmCount isBurst k * Y 0) :=
              Nat.mul_le_mul_left M ih
        _ = M ^ (burstCount isBurst k + 1) * p ^ calmCount isBurst k * Y 0 := by
              rw [Nat.pow_succ]
              simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    | false =>
      have hk : q * Y (k + 1) ≤ p * Y k := hCalm k h
      simp only [burstCount, calmCount, h, Bool.false_eq_true, ite_false, Nat.add_zero]
      calc
        q ^ (calmCount isBurst k + 1) * Y (k + 1)
            = q ^ calmCount isBurst k * (q * Y (k + 1)) := by
                rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ q ^ calmCount isBurst k * (p * Y k) := Nat.mul_le_mul_left _ hk
        _ = p * (q ^ calmCount isBurst k * Y k) := by
              rw [Nat.mul_left_comm]
        _ ≤ p * (M ^ burstCount isBurst k * p ^ calmCount isBurst k * Y 0) :=
              Nat.mul_le_mul_left p ih
        _ = M ^ burstCount isBurst k * p ^ (calmCount isBurst k + 1) * Y 0 := by
              rw [Nat.pow_succ]
              simp [Nat.mul_left_comm, Nat.mul_comm]

/-- Theorem 2: If `0 < q` and calm contraction offsets burst amplification at step `n`,
then `Y n ≤ Y 0`. -/
theorem burst_calm_net_contraction_global
    (isBurst : Nat → Bool) (Y : Nat → Nat) (M p q n : Nat)
    (hq : 0 < q)
    (hBurst : ∀ k, isBurst k = true → Y (k + 1) ≤ M * Y k)
    (hCalm : ∀ k, isBurst k = false → q * Y (k + 1) ≤ p * Y k)
    (hNet : M ^ burstCount isBurst n * p ^ calmCount isBurst n ≤ q ^ calmCount isBurst n) :
    Y n ≤ Y 0 := by
  have hBal := burst_calm_multiplicative_balance isBurst Y M p q hBurst hCalm n
  have hQpow : 0 < q ^ calmCount isBurst n := Nat.pow_pos hq
  have hLe : q ^ calmCount isBurst n * Y n ≤ q ^ calmCount isBurst n * Y 0 :=
    Nat.le_trans hBal (Nat.mul_le_mul_right (Y 0) hNet)
  exact Nat.le_of_mul_le_mul_left hLe hQpow

/-- Theorem 3: Uniform non-growth across arbitrarily many intermittent burst-calm blocks. -/
theorem periodic_block_contraction (M p q B L : Nat)
    (hBlock : M ^ B * p ^ L ≤ q ^ L) :
    ∀ m, M ^ (m * B) * p ^ (m * L) ≤ q ^ (m * L) := by
  intro m
  induction m with
  | zero =>
    simp
  | succ k ih =>
    have hMul :
        (M ^ (k * B) * p ^ (k * L)) * (M ^ B * p ^ L) ≤ q ^ (k * L) * q ^ L :=
      Nat.mul_le_mul ih hBlock
    calc
      M ^ ((k + 1) * B) * p ^ ((k + 1) * L)
          = M ^ (k * B + B) * p ^ (k * L + L) := by
              rw [Nat.succ_mul, Nat.succ_mul]
      _ = (M ^ (k * B) * M ^ B) * (p ^ (k * L) * p ^ L) := by
            rw [Nat.pow_add, Nat.pow_add]
      _ = (M ^ (k * B) * p ^ (k * L)) * (M ^ B * p ^ L) := by
            simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ q ^ (k * L) * q ^ L := hMul
      _ = q ^ (k * L + L) := by
            rw [Nat.pow_add]
      _ = q ^ ((k + 1) * L) := by
            rw [Nat.succ_mul]

/-- Theorem 4: Hybrid weak-floor threshold `min (α_sq * Y) (β_sq * W_inf_sq)` enforces both
the RMS ceiling and the `L^∞` ceiling simultaneously. -/
theorem hybrid_weak_floor_min_ceiling
    (q S_wf c_wf α_sq β_sq Y W_inf_sq Y_wf : Nat)
    (hWf : q * S_wf ≤ c_wf * Nat.min (α_sq * Y) (β_sq * W_inf_sq) * Y_wf)
    (hY : Y_wf ≤ Y) :
    q * S_wf ≤ c_wf * α_sq * Y * Y ∧
      q * S_wf ≤ c_wf * β_sq * W_inf_sq * Y := by
  constructor
  · have hMin : Nat.min (α_sq * Y) (β_sq * W_inf_sq) ≤ α_sq * Y :=
      Nat.min_le_left _ _
    have h1 : c_wf * Nat.min (α_sq * Y) (β_sq * W_inf_sq) ≤ c_wf * (α_sq * Y) :=
      Nat.mul_le_mul_left c_wf hMin
    have h2 : c_wf * Nat.min (α_sq * Y) (β_sq * W_inf_sq) * Y_wf ≤ c_wf * (α_sq * Y) * Y :=
      Nat.mul_le_mul h1 hY
    have h3 : q * S_wf ≤ c_wf * (α_sq * Y) * Y := Nat.le_trans hWf h2
    rw [← Nat.mul_assoc] at h3
    exact h3
  · have hMin : Nat.min (α_sq * Y) (β_sq * W_inf_sq) ≤ β_sq * W_inf_sq :=
      Nat.min_le_right _ _
    have h1 : c_wf * Nat.min (α_sq * Y) (β_sq * W_inf_sq) ≤ c_wf * (β_sq * W_inf_sq) :=
      Nat.mul_le_mul_left c_wf hMin
    have h2 :
        c_wf * Nat.min (α_sq * Y) (β_sq * W_inf_sq) * Y_wf ≤ c_wf * (β_sq * W_inf_sq) * Y :=
      Nat.mul_le_mul h1 hY
    have h3 : q * S_wf ≤ c_wf * (β_sq * W_inf_sq) * Y := Nat.le_trans hWf h2
    rw [← Nat.mul_assoc] at h3
    exact h3

/-- Theorem 5: Markov active-volume ceiling is preserved under the hybrid max active threshold
`max (c_sq * Y) (γ_sq * W_inf_sq)`. -/
theorem hybrid_active_volume_markov
    (c_sq γ_sq Y W_inf_sq vol_act int_sq_act vol_tot : Nat)
    (hY : 0 < Y)
    (hMarkov : Nat.max (c_sq * Y) (γ_sq * W_inf_sq) * vol_act ≤ int_sq_act)
    (hTot : int_sq_act ≤ Y * vol_tot) :
    c_sq * vol_act ≤ vol_tot := by
  have hMax : c_sq * Y ≤ Nat.max (c_sq * Y) (γ_sq * W_inf_sq) :=
    Nat.le_max_left _ _
  have h1 : c_sq * Y * vol_act ≤ Y * vol_tot :=
    Nat.le_trans (Nat.mul_le_mul_right vol_act hMax) (Nat.le_trans hMarkov hTot)
  have h2 : Y * (c_sq * vol_act) ≤ Y * vol_tot := by
    have heq : c_sq * Y * vol_act = Y * (c_sq * vol_act) := by
      simp [Nat.mul_left_comm, Nat.mul_comm]
    rw [← heq]
    exact h1
  exact Nat.le_of_mul_le_mul_left h2 hY

/-- Theorem 6: Certified witness for burst-calm contraction (`M=2, p=3, q=4, B=1, L=3`,
both single block and `m=2` blocks) and hybrid `Nat.min` regime switching. -/
theorem burst_calm_hybrid_witness_certified :
    2 ^ 1 * 3 ^ 3 = 54 ∧
      4 ^ 3 = 64 ∧
      2 ^ 1 * 3 ^ 3 ≤ 4 ^ 3 ∧
      2 ^ (2 * 1) * 3 ^ (2 * 3) = 2916 ∧
      4 ^ (2 * 3) = 4096 ∧
      2 ^ (2 * 1) * 3 ^ (2 * 3) ≤ 4 ^ (2 * 3) ∧
      Nat.min 16 36 = 16 ∧
      Nat.min 16 9 = 9 := by
  decide

#print axioms burst_calm_multiplicative_balance
#print axioms burst_calm_net_contraction_global
#print axioms periodic_block_contraction
#print axioms hybrid_weak_floor_min_ceiling
#print axioms hybrid_active_volume_markov
#print axioms burst_calm_hybrid_witness_certified

end NSForcedT3.StageAB17
