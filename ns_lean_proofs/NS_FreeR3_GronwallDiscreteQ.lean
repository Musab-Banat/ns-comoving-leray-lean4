/-
  NS_FreeR3_GronwallDiscreteQ.lean
  Genuine Structural-Induction Discrete Gronwall Inequalities over Q (Rat)
  for 3D Navier-Stokes Weak-Strong Uniqueness & Viscous Energy Decay.
  Pure Lean 4.36.0 Core, Zero Mathlib, Zero Boolean/Flag Scaffolds.

  Honesty Note:
    لم أثبت المسألة.
    This file proves exact structural-induction discrete Gronwall bounds over Q
    (homogeneous growth, zero-initial-difference uniqueness closure, viscous decay,
    and inhomogeneous forcing/source accumulation) for rational trajectories E : Nat -> Rat.
    It does NOT solve the Clay Millennium large-data regularity problem on free R^3 (f == 0).
-/

namespace NS.GronwallQ

/-- Exact rational integer power r^n by structural recursion on n : Nat. -/
def ratPow (r : Rat) : Nat → Rat
  | 0     => 1
  | n + 1 => r * ratPow r n

/-- Geometric partial sum G(a, n) = sum_{j=0}^{n-1} a^j by structural recursion on n : Nat. -/
def geomSum (a : Rat) : Nat → Rat
  | 0     => 0
  | n + 1 => 1 + a * geomSum a n

/-- Theorem #456: Non-negativity of r^n for r >= 0 (structural induction on n). -/
theorem ratPow_nonneg (r : Rat) (hr : 0 ≤ r) : ∀ n : Nat, 0 ≤ ratPow r n
  | 0 => by
      dsimp only [ratPow]
      grind
  | n + 1 => by
      dsimp only [ratPow]
      exact Rat.mul_nonneg hr (ratPow_nonneg r hr n)

/-- Theorem #457: Monotonicity of r^n in the base for 0 <= r <= s (structural induction on n). -/
theorem ratPow_mono (r s : Rat) (hr : 0 ≤ r) (hrs : r ≤ s) :
    ∀ n : Nat, ratPow r n ≤ ratPow s n
  | 0 => by
      dsimp only [ratPow]
      exact Rat.le_refl
  | n + 1 => by
      dsimp only [ratPow]
      have hs : 0 ≤ s := Rat.le_trans hr hrs
      have ih : ratPow r n ≤ ratPow s n := ratPow_mono r s hr hrs n
      have hrn : 0 ≤ ratPow r n := ratPow_nonneg r hr n
      have h1 : r * ratPow r n ≤ s * ratPow r n :=
        Rat.mul_le_mul_of_nonneg_right hrs hrn
      have h2 : s * ratPow r n ≤ s * ratPow s n :=
        Rat.mul_le_mul_of_nonneg_left ih hs
      exact Rat.le_trans h1 h2

/-- Theorem #458: Exact identity 1^n = 1 for all n : Nat (structural induction on n). -/
theorem ratPow_one : ∀ n : Nat, ratPow 1 n = 1
  | 0 => rfl
  | n + 1 => by
      dsimp only [ratPow]
      rw [ratPow_one n]
      grind

/-- Theorem #459: Growth lower bound 1 <= r^n for all r >= 1 and n : Nat. -/
theorem ratPow_ge_one (r : Rat) (hr : 1 ≤ r) (n : Nat) : 1 ≤ ratPow r n := by
  have h01 : (0 : Rat) ≤ 1 := by grind
  have hm := ratPow_mono 1 r h01 hr n
  rw [ratPow_one n] at hm
  exact hm

/-- Theorem #460: Homogeneous Discrete Gronwall Lemma over Q (structural induction on n).
    If a >= 0 and E(k+1) <= a * E(k) for all k, then E(n) <= a^n * E(0) for all n : Nat. -/
theorem discrete_gronwall_homog (E : Nat → Rat) (a : Rat)
    (ha : 0 ≤ a) (hstep : ∀ k : Nat, E (k + 1) ≤ a * E k) :
    ∀ n : Nat, E n ≤ ratPow a n * E 0
  | 0 => by
      dsimp only [ratPow]
      grind
  | n + 1 => by
      dsimp only [ratPow]
      have ih : E n ≤ ratPow a n * E 0 := discrete_gronwall_homog E a ha hstep n
      have h1 : E (n + 1) ≤ a * E n := hstep n
      have h2 : a * E n ≤ a * (ratPow a n * E 0) :=
        Rat.mul_le_mul_of_nonneg_left ih ha
      have h3 : a * (ratPow a n * E 0) = (a * ratPow a n) * E 0 := by grind
      rw [← h3]
      exact Rat.le_trans h1 h2

/-- Theorem #461: Weak-Strong Uniqueness Closure over Q.
    If E(k) >= 0, E(k+1) <= a * E(k) with a >= 0, and E(0) = 0, then E(n) = 0 for ALL n : Nat. -/
theorem discrete_gronwall_zero_init (E : Nat → Rat) (a : Rat)
    (ha : 0 ≤ a) (hnn : ∀ k : Nat, 0 ≤ E k)
    (hstep : ∀ k : Nat, E (k + 1) ≤ a * E k) (h0 : E 0 = 0) (n : Nat) :
    E n = 0 := by
  have hup : E n ≤ ratPow a n * E 0 := discrete_gronwall_homog E a ha hstep n
  rw [h0] at hup
  have hlo : 0 ≤ E n := hnn n
  grind

/-- Theorem #462: Monotone Viscous Energy Decay over Q.
    If 0 <= d <= 1, E(0) >= 0, and E(k+1) <= d * E(k), then E(n) <= E(0) for all n : Nat. -/
theorem discrete_gronwall_viscous_decay (E : Nat → Rat) (d : Rat)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hE0 : 0 ≤ E 0)
    (hstep : ∀ k : Nat, E (k + 1) ≤ d * E k) (n : Nat) :
    E n ≤ E 0 := by
  have hg : E n ≤ ratPow d n * E 0 := discrete_gronwall_homog E d hd0 hstep n
  have hpow : ratPow d n ≤ 1 := by
    have hm := ratPow_mono d 1 hd0 hd1 n
    rw [ratPow_one n] at hm
    exact hm
  have hmul : ratPow d n * E 0 ≤ 1 * E 0 :=
    Rat.mul_le_mul_of_nonneg_right hpow hE0
  have h1 : 1 * E 0 = E 0 := by grind
  rw [h1] at hmul
  exact Rat.le_trans hg hmul

/-- Theorem #463: Non-negativity of the geometric accumulation sum geomSum a n for a >= 0. -/
theorem geomSum_nonneg (a : Rat) (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ geomSum a n
  | 0 => by
      dsimp only [geomSum]
      exact Rat.le_refl
  | n + 1 => by
      dsimp only [geomSum]
      have ih : 0 ≤ geomSum a n := geomSum_nonneg a ha n
      have hmul : 0 ≤ a * geomSum a n := Rat.mul_nonneg ha ih
      grind

/-- Theorem #464: Inhomogeneous Discrete Gronwall Lemma over Q (structural induction on n).
    If a >= 0 and E(k+1) <= a * E(k) + F for all k, then E(n) <= a^n * E(0) + geomSum(a, n) * F. -/
theorem discrete_gronwall_inhomog (E : Nat → Rat) (a F : Rat)
    (ha : 0 ≤ a) (hstep : ∀ k : Nat, E (k + 1) ≤ a * E k + F) :
    ∀ n : Nat, E n ≤ ratPow a n * E 0 + geomSum a n * F
  | 0 => by
      dsimp only [ratPow, geomSum]
      grind
  | n + 1 => by
      dsimp only [ratPow, geomSum]
      have ih : E n ≤ ratPow a n * E 0 + geomSum a n * F :=
        discrete_gronwall_inhomog E a F ha hstep n
      have h1 : E (n + 1) ≤ a * E n + F := hstep n
      have h2 : a * E n ≤ a * (ratPow a n * E 0 + geomSum a n * F) :=
        Rat.mul_le_mul_of_nonneg_left ih ha
      grind

/-- Theorem #465: Concrete non-vacuous Q witness for viscous decay (1/2)^3 = 1/8 and geomSum(3/2, 2) = 5/2. -/
theorem gronwall_witness_certified :
    ratPow (1 / 2 : Rat) 3 = (1 / 8 : Rat) ∧
    geomSum (3 / 2 : Rat) 2 = (5 / 2 : Rat) := by
  dsimp only [ratPow, geomSum]
  refine ⟨by grind, by grind⟩

#print axioms NS.GronwallQ.ratPow_nonneg
#print axioms NS.GronwallQ.ratPow_mono
#print axioms NS.GronwallQ.ratPow_one
#print axioms NS.GronwallQ.ratPow_ge_one
#print axioms NS.GronwallQ.discrete_gronwall_homog
#print axioms NS.GronwallQ.discrete_gronwall_zero_init
#print axioms NS.GronwallQ.discrete_gronwall_viscous_decay
#print axioms NS.GronwallQ.geomSum_nonneg
#print axioms NS.GronwallQ.discrete_gronwall_inhomog
#print axioms NS.GronwallQ.gronwall_witness_certified

end NS.GronwallQ
