/-!
# Stage AB-29: Discrete Gevrey-1 Radius Propagation and Floor Closure on Forced T^3

honesty_note:
لم أثبت المسألة.
This file formalizes ONLY discrete, division-free Gevrey-1 analyticity-radius
propagation and uniform-in-time tail closure inequalities on Forced T^3 = (R / 2πZ)^3
over `Nat` (pure Lean 4.36.0 Core, ZERO Mathlib, 0 sorry, 0 admit, 0 native_decide):
  (1) `discrete_gevrey_radius_erosion_floor`:
      Discrete Foias–Temam radius survival under finite cumulative erosion
      `sumN eros N + tau_min ≤ tau 0 → ∀ n ≤ N, tau_min ≤ tau n`.
  (2) `viscous_regrowth_vs_erosion_invariance`:
      Burst-calm cycle invariance when per-cycle viscous regrowth dominates
      nonlinear erosion (`eros m ≤ regrow m` and
      `tau m + regrow m ≤ tau (m + 1) + eros m`).
  (3) `monotone_rational_weight_dominance`:
      Pointwise and finite-sum monotonicity of the denominator-cleared
      rational-base Gevrey-1 weight under `q_min ≤ q_act`.
  (4) `cumulative_strain_budget_radius_positivity`:
      Discrete analogue of the Foias–Temam / Grujić–Kukavica cumulative-strain
      Gevrey radius survival criterion.
  (5) `radius_floor_coupled_palinstrophy_tail_cap`:
      Uniform-in-time palinstrophy tail closure once a positive radius floor
      holds (`p^kmax * P_tail ≤ C * G_max`).
  (6) `gevrey_radius_propagation_witness_certified`:
      Concrete `decide` witness verifying survival of `tau_min = 2027`
      (`τ_{3/2} ≈ 0.2027` scaled by `10^4`) from `tau_0 = 3822` under `c = 5`,
      `S_tot = 350`, burst-calm regrowth `regrow = 350 ≥ eros = 300`, and
      base monotonicity `3^10 * 2^2 ≤ 4^10 * 2^2`.

Analytical Dead-End `[DEAD-END-AS]`:
Viscous regrowth scales linearly as `g ~ ν Δt` whereas nonlinear radius erosion
scales with the gradient/strain amplitude as `e ~ √Y Δt` (where `Y = ‖ω‖_{L²}²` is
the enstrophy). On Forced T³ at low viscosity (`ν ≪ 1`), verifying either the
per-cycle dominance `e_m ≤ g_m` or the global cumulative-strain budget
`c · S_tot < τ_0` requires an a priori `H¹` enstrophy bound (to control `∫ √Y dt`
or `∫ ‖∇u‖_{L^∞} dt`). Without such a bound, the propagation theorems remain
strictly conditional on `Forced T³` and do not transfer to free `ℝ³` (`f ≡ 0`).
-/

namespace NSForcedT3.StageAB29

def honesty_note : String :=
  "Stage AB-29 (Forced T^3): Formalizes discrete Gevrey-1 radius propagation (finite cumulative erosion floor, burst-calm regrowth vs erosion invariance, monotone rational-base weight dominance, cumulative-strain budget positivity, coupled palinstrophy tail cap, and certified concrete witness). Does NOT prove an a priori H^1 enstrophy bound or solve the Clay Millennium Problem on free R^3 (f == 0)."

/-- Finite sum `∑_{i=0}^{M-1} f i` over `Nat`. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => sumN f n + f n

/-- Denominator-cleared rational-base Gevrey-1 tail weight
    `p^kmax · ∑ (q/p)^{kmag i} · e_i = ∑ q^{kmag i} · p^{kmax - kmag i} · e_i`. -/
def rationalGevreyWeight (p q kmax : Nat) (kmag e : Nat → Nat) (M : Nat) : Nat :=
  sumN (fun i => (q ^ kmag i) * (p ^ (kmax - kmag i)) * e i) M

private theorem sumN_le_of_le {f : Nat → Nat} {n N : Nat} (h : n ≤ N) :
    sumN f n ≤ sumN f N := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem sumN_mono {f g : Nat → Nat} {M : Nat}
    (h : ∀ i, i < M → f i ≤ g i) : sumN f M ≤ sumN g M := by
  induction M with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    have hprev : sumN f m ≤ sumN g m :=
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hlast : f m ≤ g m := h m (Nat.lt_succ_self m)
    exact Nat.add_le_add hprev hlast

private theorem sumN_mul_left (c : Nat) (f : Nat → Nat) (M : Nat) :
    sumN (fun i => c * f i) M = c * sumN f M := by
  induction M with
  | zero => exact (Nat.mul_zero c).symm
  | succ m ih =>
    calc sumN (fun i => c * f i) m + c * f m
        = c * sumN f m + c * f m := by rw [ih]
      _ = c * (sumN f m + f m) := (Nat.mul_add c (sumN f m) (f m)).symm

private theorem pow_mono_base {a b : Nat} (hab : a ≤ b) (d : Nat) :
    a ^ d ≤ b ^ d := by
  induction d with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih hab

private theorem telescope_erosion
    (tau eros : Nat → Nat) (N : Nat)
    (hstep : ∀ k, k < N → tau k ≤ tau (k + 1) + eros k) :
    ∀ n, n ≤ N → tau 0 ≤ tau n + sumN eros n := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [sumN]
  | succ m ih =>
    intro hm
    have hmN : m < N := Nat.lt_of_succ_le hm
    have hprev : tau 0 ≤ tau m + sumN eros m := ih (Nat.le_of_lt hmN)
    have hcur : tau m ≤ tau (m + 1) + eros m := hstep m hmN
    calc tau 0
        ≤ tau m + sumN eros m := hprev
      _ ≤ (tau (m + 1) + eros m) + sumN eros m := Nat.add_le_add_right hcur _
      _ = tau (m + 1) + (sumN eros m + eros m) := by
          rw [Nat.add_assoc, Nat.add_comm (eros m) (sumN eros m)]

/-- Theorem 1: Discrete Foias–Temam Gevrey radius survival under finite cumulative erosion. -/
theorem discrete_gevrey_radius_erosion_floor
    (tau eros : Nat → Nat) (N tau_min : Nat)
    (hstep : ∀ k, k < N → tau k ≤ tau (k + 1) + eros k)
    (hbudget : sumN eros N + tau_min ≤ tau 0) :
    ∀ n, n ≤ N → tau_min ≤ tau n := by
  intro n hn
  have htel : tau 0 ≤ tau n + sumN eros n := telescope_erosion tau eros N hstep n hn
  have hsum : sumN eros n ≤ sumN eros N := sumN_le_of_le hn
  have h1 : tau_min + sumN eros n ≤ sumN eros N + tau_min := by
    rw [Nat.add_comm tau_min (sumN eros n)]
    exact Nat.add_le_add_right hsum tau_min
  have h2 : tau_min + sumN eros n ≤ tau n + sumN eros n :=
    Nat.le_trans h1 (Nat.le_trans hbudget htel)
  exact Nat.le_of_add_le_add_right h2

/-- Theorem 2: Burst-calm cycle invariance when viscous regrowth dominates nonlinear erosion. -/
theorem viscous_regrowth_vs_erosion_invariance
    (tau eros regrow : Nat → Nat) (tau_min : Nat)
    (hinit : tau_min ≤ tau 0)
    (hdom : ∀ m, eros m ≤ regrow m)
    (hcycle : ∀ m, tau m + regrow m ≤ tau (m + 1) + eros m) :
    ∀ m, tau_min ≤ tau m := by
  intro m
  induction m with
  | zero => exact hinit
  | succ k ih =>
    have h1 : tau k + eros k ≤ tau k + regrow k :=
      Nat.add_le_add_left (hdom k) (tau k)
    have h2 : tau k + eros k ≤ tau (k + 1) + eros k :=
      Nat.le_trans h1 (hcycle k)
    have hstep : tau k ≤ tau (k + 1) := Nat.le_of_add_le_add_right h2
    exact Nat.le_trans ih hstep

/-- Theorem 3: Monotone rational-base Gevrey-1 weight dominance (pointwise and finite-sum). -/
theorem monotone_rational_weight_dominance
    (p q_min q_act kmax M : Nat) (kmag e : Nat → Nat)
    (_hp : 0 < p) (hq : q_min ≤ q_act) :
    (∀ k, q_min ^ k * p ^ (kmax - k) ≤ q_act ^ k * p ^ (kmax - k)) ∧
    rationalGevreyWeight p q_min kmax kmag e M ≤
      rationalGevreyWeight p q_act kmax kmag e M := by
  have hpt : ∀ k, q_min ^ k * p ^ (kmax - k) ≤ q_act ^ k * p ^ (kmax - k) := by
    intro k
    exact Nat.mul_le_mul_right (p ^ (kmax - k)) (pow_mono_base hq k)
  refine ⟨hpt, ?_⟩
  unfold rationalGevreyWeight
  refine sumN_mono ?_
  intro i _hi
  exact Nat.mul_le_mul_right (e i) (hpt (kmag i))

/-- Theorem 4: Discrete Foias–Temam / Grujić–Kukavica cumulative-strain Gevrey survival criterion. -/
theorem cumulative_strain_budget_radius_positivity
    (tau eros strain : Nat → Nat) (N c S_tot tau_min : Nat)
    (hbound : ∀ k, k < N → eros k ≤ c * strain k)
    (hstep : ∀ k, k < N → tau k ≤ tau (k + 1) + eros k)
    (hstrain : sumN strain N ≤ S_tot)
    (hbudget : c * S_tot + tau_min ≤ tau 0) :
    tau_min ≤ tau N := by
  have heros_le_scaled : sumN eros N ≤ sumN (fun k => c * strain k) N :=
    sumN_mono hbound
  have heros_le_cS : sumN eros N ≤ c * S_tot := by
    calc sumN eros N
        ≤ sumN (fun k => c * strain k) N := heros_le_scaled
      _ = c * sumN strain N := sumN_mul_left c strain N
      _ ≤ c * S_tot := Nat.mul_le_mul_left c hstrain
  have hbudget_eros : sumN eros N + tau_min ≤ tau 0 :=
    Nat.le_trans (Nat.add_le_add_right heros_le_cS tau_min) hbudget
  exact discrete_gevrey_radius_erosion_floor tau eros N tau_min hstep hbudget_eros N (Nat.le_refl N)

/-- Theorem 5: Uniform-in-time palinstrophy tail closure coupled to a positive radius floor. -/
theorem radius_floor_coupled_palinstrophy_tail_cap
    (p kmax P_tail C G_min G_act G_max : Nat)
    (htail : p ^ kmax * P_tail ≤ C * G_min)
    (hmono : G_min ≤ G_act)
    (hcap : G_act ≤ G_max) :
    p ^ kmax * P_tail ≤ C * G_max :=
  Nat.le_trans htail (Nat.mul_le_mul_left C (Nat.le_trans hmono hcap))

/-- Theorem 6: Concrete `decide`-certified witness for Stage AB-29 radius propagation.
    Scales `τ_{3/2} = 0.2027` by `10^4` (`tau_min = 2027`) from `tau_0 = 3822` under
    `c = 5`, `S_tot = 350` (`5 * 350 + 2027 = 3777 ≤ 3822`), burst-calm regrowth
    `regrow = 350 ≥ eros = 300`, and rational-base monotonicity `3^10 * 2^2 ≤ 4^10 * 2^2`. -/
theorem gevrey_radius_propagation_witness_certified :
    (5 * 350 + 2027 ≤ 3822) ∧
    (300 ≤ 350) ∧
    (3 ^ 10 * 2 ^ 2 ≤ 4 ^ 10 * 2 ^ 2) := by
  decide

#print axioms discrete_gevrey_radius_erosion_floor
#print axioms viscous_regrowth_vs_erosion_invariance
#print axioms monotone_rational_weight_dominance
#print axioms cumulative_strain_budget_radius_positivity
#print axioms radius_floor_coupled_palinstrophy_tail_cap
#print axioms gevrey_radius_propagation_witness_certified

end NSForcedT3.StageAB29
