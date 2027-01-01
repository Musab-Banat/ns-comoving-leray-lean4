/-!
# Stage AB-28: Adaptive Rational-Base Gevrey-1 Closure on Forced T^3

honesty_note:
لم أثبت المسألة.
This file formalizes ONLY division-free adaptive rational-base Gevrey-1 exponential
tail bounds on the discrete periodic Fourier lattice Z^3 of Forced T^3 = (R / 2πZ)^3
with weight w(k) = (q/p)^k (denominator-cleared in Nat, Gevrey radius τ = ln(q/p)/2):
  (1) General parametric step-dominance theorem (`parametric_step_dominance`) certifying
      `p^k * k^4 ≤ C * q^k` for all `k : Nat` from a finite base check up to `k0` and
      the step condition `p * (k+1)^4 ≤ q * k^4` for `k ≥ k0`,
  (2) Sharp base-3/2 quartic bound (`2^k * k^4 ≤ 174 * 3^k`, τ = ln(3/2)/2 ≈ 0.2027),
  (3) Sharp base-5/4 quartic bound (`4^k * k^4 ≤ 1892 * 5^k`, τ = ln(5/4)/2 ≈ 0.1116),
  (4) Adaptive rational-base tail palinstrophy cap
      `p^kmax * P_tail ≤ C * G_tail_rational`,
  (5) Denominator-cleared exponential tail energy decay
      `q^K_cut * p^(kmax - K_cut) * E_tail ≤ G_tail_rational`,
  (6) Coupled Stage AB-26 viscous tail closure
      `p^kmax * S_tail ≤ nu_tail * C * G_tail_rational`, and
  (7) Certified concrete witness (`decide`) confirming sharpness of `C_32 = 174` at
      `k = 10`, sharpness of `C_54 = 1892` at `k = 18`, and tail closure at `K_cut = 10`.

Analytical Dead-End `[DEAD-END-AR]`:
As `q/p → 1^+` (τ → 0^+), the optimal prefactor blows up as
`C_{q/p} ~ (4 / (e · ln(q/p)))^4 ~ τ^{-4}`. Thus shrinking the rational base to track
a smaller measured `τ_eff(ν)` (e.g. `τ_eff = 0.2845 < ln(2)/2 = 0.3466` at `ν = 0.01`)
inflates the closure prefactor quartically and still cannot prove `inf_t τ(t) > 0`
globally without an a priori H^1 enstrophy bound. Does NOT solve the Clay Millennium
Problem on free R^3 (f ≡ 0).
-/

namespace NSForcedT3.StageAB28

def honesty_note : String :=
  "Stage AB-28 (Forced T^3): Formalizes adaptive rational-base Gevrey-1 closure (parametric step dominance, sharp 3/2 C=174 and 5/4 C=1892 quartic bounds, denominator-cleared tail palinstrophy cap, exponential energy decay, and coupled AB-26 viscous tail closure). Does NOT prove uniform-in-time tau(t) > 0 or solve the Clay Millennium Problem on free R^3 (f == 0)."

/-- Finite sum `∑_{i=0}^{M-1} f i` over `Nat`. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0     => 0
  | M + 1 => sumN f M + f M

/-- Tail kinetic energy on `M` discrete Fourier modes. -/
def tailEnergy (e : Nat → Nat) (M : Nat) : Nat :=
  sumN e M

/-- Tail palinstrophy `∑ |k_i|^4 e_i` on `M` discrete Fourier modes. -/
def tailPalinstrophy (ksq e : Nat → Nat) (M : Nat) : Nat :=
  sumN (fun i => ksq i * (ksq i * e i)) M

/-- Denominator-cleared rational-base Gevrey-1 tail weight
    `p^kmax · ∑ (q/p)^{kmag i} · e_i = ∑ q^{kmag i} · p^{kmax - kmag i} · e_i`. -/
def rationalGevreyWeight (p q kmax : Nat) (kmag e : Nat → Nat) (M : Nat) : Nat :=
  sumN (fun i => (q ^ kmag i) * (p ^ (kmax - kmag i)) * e i) M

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
    c * sumN f M = sumN (fun i => c * f i) M := by
  induction M with
  | zero => exact Nat.mul_zero c
  | succ m ih =>
    calc c * (sumN f m + f m)
        = c * sumN f m + c * f m := Nat.mul_add c (sumN f m) (f m)
      _ = sumN (fun i => c * f i) m + c * f m := by rw [ih]

private theorem pow_mono_base {p q : Nat} (hpq : p ≤ q) (d : Nat) :
    p ^ d ≤ q ^ d := by
  induction d with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih hpq

private theorem sq_succ_eq (k : Nat) :
    (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
  calc (k + 1) * (k + 1)
      = k * (k + 1) + 1 * (k + 1) := Nat.add_mul k 1 (k + 1)
    _ = (k * k + k * 1) + (k + 1) := by rw [Nat.mul_add, Nat.one_mul]
    _ = (k * k + k) + (k + 1) := by rw [Nat.mul_one]
    _ = k * k + (k + (k + 1)) := Nat.add_assoc (k * k) k (k + 1)
    _ = k * k + ((k + k) + 1) := by rw [← Nat.add_assoc k k 1]
    _ = (k * k + (k + k)) + 1 := (Nat.add_assoc (k * k) (k + k) 1).symm
    _ = k * k + 2 * k + 1 := by rw [← Nat.two_mul k]

private theorem cube_succ_eq (k : Nat) :
    (k + 1) * (k + 1) * (k + 1) =
      k * k * k + 3 * (k * k) + 3 * k + 1 := by
  calc (k + 1) * (k + 1) * (k + 1)
      = (k * k + 2 * k + 1) * (k + 1) := by rw [sq_succ_eq]
    _ = (k * k + 2 * k + 1) * k + (k * k + 2 * k + 1) * 1 :=
        Nat.mul_add _ k 1
    _ = (k * k * k + (2 * k) * k + 1 * k) + (k * k + 2 * k + 1) := by
        rw [Nat.mul_one, Nat.add_mul, Nat.add_mul]
    _ = (k * k * k + 2 * (k * k) + k) + (k * k + 2 * k + 1) := by
        rw [Nat.one_mul, Nat.mul_assoc 2 k k]
    _ = k * k * k + (2 * (k * k) + k * k) + (k + 2 * k) + 1 := by
        ac_rfl
    _ = k * k * k + 3 * (k * k) + 3 * k + 1 := by
        have h21 : 2 * (k * k) + k * k = 3 * (k * k) :=
          (Nat.succ_mul 2 (k * k)).symm
        have h12 : k + 2 * k = 3 * k := by
          rw [Nat.add_comm k (2 * k)]
          exact (Nat.succ_mul 2 k).symm
        rw [h21, h12]

private theorem quartic_succ_eq (k : Nat) :
    (k + 1) * (k + 1) * (k + 1) * (k + 1) =
      k * k * k * k + (4 * (k * k * k) + 6 * (k * k) + 4 * k + 1) := by
  calc (k + 1) * (k + 1) * (k + 1) * (k + 1)
      = (k * k * k + 3 * (k * k) + 3 * k + 1) * (k + 1) := by
          rw [cube_succ_eq]
    _ = (k * k * k + 3 * (k * k) + 3 * k + 1) * k +
        (k * k * k + 3 * (k * k) + 3 * k + 1) * 1 :=
        Nat.mul_add _ k 1
    _ = (k * k * k * k + 3 * (k * k * k) + 3 * (k * k) + k) +
        (k * k * k + 3 * (k * k) + 3 * k + 1) := by
        rw [Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.add_mul,
            Nat.one_mul, Nat.mul_assoc 3 (k * k) k, Nat.mul_assoc 3 k k]
    _ = k * k * k * k +
        ((3 * (k * k * k) + k * k * k) +
         (3 * (k * k) + 3 * (k * k)) +
         (k + 3 * k) + 1) := by
        ac_rfl
    _ = k * k * k * k + (4 * (k * k * k) + 6 * (k * k) + 4 * k + 1) := by
        have h31 : 3 * (k * k * k) + k * k * k = 4 * (k * k * k) :=
          (Nat.succ_mul 3 (k * k * k)).symm
        have h33 : 3 * (k * k) + 3 * (k * k) = 6 * (k * k) := by
          rw [← Nat.add_mul 3 3 (k * k)]
        have h13 : k + 3 * k = 4 * k := by
          rw [Nat.add_comm k (3 * k)]
          exact (Nat.succ_mul 3 k).symm
        rw [h31, h33, h13]

/-- 1. General parametric rational-base quartic dominance theorem:
    for ANY `p, q, C, k0 : Nat`, if `p^k * k^4 ≤ C * q^k` holds for `k ≤ k0`
    and `p * (k+1)^4 ≤ q * k^4` holds for all `k ≥ k0`, then
    `p^k * k^4 ≤ C * q^k` for all `k : Nat`. -/
theorem parametric_step_dominance (p q C k0 : Nat)
    (hbase : ∀ k : Nat, k ≤ k0 → p ^ k * (k * k * k * k) ≤ C * q ^ k)
    (hstep : ∀ k : Nat, k0 ≤ k →
      p * ((k + 1) * (k + 1) * (k + 1) * (k + 1)) ≤ q * (k * k * k * k)) :
    ∀ k : Nat, p ^ k * (k * k * k * k) ≤ C * q ^ k := by
  have hind : ∀ n : Nat,
      p ^ (n + k0) * ((n + k0) * (n + k0) * (n + k0) * (n + k0)) ≤ C * q ^ (n + k0) := by
    intro n
    induction n with
    | zero =>
      simpa [Nat.zero_add] using hbase k0 (Nat.le_refl k0)
    | succ n ih =>
      have hk : k0 ≤ n + k0 := Nat.le_add_left k0 n
      have hst :
          p * (((n + k0) + 1) * ((n + k0) + 1) * ((n + k0) + 1) * ((n + k0) + 1)) ≤
            q * ((n + k0) * (n + k0) * (n + k0) * (n + k0)) :=
        hstep (n + k0) hk
      have hadd : n + 1 + k0 = (n + k0) + 1 := Nat.add_right_comm n 1 k0
      rw [hadd]
      calc p ^ ((n + k0) + 1) *
            (((n + k0) + 1) * ((n + k0) + 1) * ((n + k0) + 1) * ((n + k0) + 1))
          = (p ^ (n + k0) * p) *
            (((n + k0) + 1) * ((n + k0) + 1) * ((n + k0) + 1) * ((n + k0) + 1)) := by
              rw [Nat.pow_succ]
        _ = p ^ (n + k0) *
            (p * (((n + k0) + 1) * ((n + k0) + 1) * ((n + k0) + 1) * ((n + k0) + 1))) :=
              Nat.mul_assoc _ _ _
        _ ≤ p ^ (n + k0) * (q * ((n + k0) * (n + k0) * (n + k0) * (n + k0))) :=
              Nat.mul_le_mul_left (p ^ (n + k0)) hst
        _ = q * (p ^ (n + k0) * ((n + k0) * (n + k0) * (n + k0) * (n + k0))) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (p ^ (n + k0)) q, Nat.mul_assoc]
        _ ≤ q * (C * q ^ (n + k0)) :=
              Nat.mul_le_mul_left q ih
        _ = C * (q ^ (n + k0) * q) := by
              rw [← Nat.mul_assoc, Nat.mul_comm q C, Nat.mul_assoc, Nat.mul_comm q (q ^ (n + k0))]
        _ = C * q ^ ((n + k0) + 1) := by
              rw [← Nat.pow_succ]
  intro k
  by_cases h : k ≤ k0
  · exact hbase k h
  · have hge : k0 ≤ k := Nat.le_of_not_ge h
    have hsplit : (k - k0) + k0 = k := Nat.sub_add_cancel hge
    rw [← hsplit]
    exact hind (k - k0)

private theorem step_3_2 {k : Nat} (hk : 10 ≤ k) :
    2 * ((k + 1) * (k + 1) * (k + 1) * (k + 1)) ≤ 3 * (k * k * k * k) := by
  have h1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 10) hk
  have h2 : 2 ≤ k := Nat.le_trans (by decide : 2 ≤ 10) hk
  have h7 : 7 ≤ k := Nat.le_trans (by decide : 7 ≤ 10) hk
  have h8 : 8 ≤ k := Nat.le_trans (by decide : 8 ≤ 10) hk
  have h_8k : 8 * k ≤ k * k := Nat.mul_le_mul_right k h8
  have h_2_le_k2 : 2 ≤ k * k := by
    calc 2 = 2 * 1 := (Nat.mul_one 2).symm
      _ ≤ k * k := Nat.mul_le_mul h2 h1
  have h_14k2_le_2k3 : 14 * (k * k) ≤ 2 * (k * k * k) := by
    calc 14 * (k * k)
        = 2 * (7 * (k * k)) := by rw [← Nat.mul_assoc 2 7 (k * k)]
      _ ≤ 2 * (k * (k * k)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (k * k) h7)
      _ = 2 * (k * k * k) := by rw [← Nat.mul_assoc k k k]
  have h_tail :
      2 * (4 * (k * k * k) + 6 * (k * k) + 4 * k + 1) ≤ k * k * k * k := by
    calc 2 * (4 * (k * k * k) + 6 * (k * k) + 4 * k + 1)
        = 8 * (k * k * k) + (12 * (k * k) + (8 * k + 2)) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
            rw [← Nat.mul_assoc 2 4 (k * k * k), ← Nat.mul_assoc 2 6 (k * k),
                ← Nat.mul_assoc 2 4 k, Nat.add_assoc, Nat.add_assoc]
      _ ≤ 8 * (k * k * k) + (12 * (k * k) + (k * k + k * k)) :=
            Nat.add_le_add (Nat.le_refl _)
              (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add h_8k h_2_le_k2))
      _ = 8 * (k * k * k) + 14 * (k * k) := by
            rw [← Nat.two_mul (k * k), ← Nat.add_mul 12 2 (k * k)]
      _ ≤ 8 * (k * k * k) + 2 * (k * k * k) :=
            Nat.add_le_add (Nat.le_refl _) h_14k2_le_2k3
      _ = 10 * (k * k * k) := by rw [← Nat.add_mul 8 2 (k * k * k)]
      _ ≤ k * (k * k * k) := Nat.mul_le_mul_right (k * k * k) hk
      _ = k * k * k * k := by
            rw [← Nat.mul_assoc k (k * k) k, ← Nat.mul_assoc k k k]
  calc 2 * ((k + 1) * (k + 1) * (k + 1) * (k + 1))
      = 2 * (k * k * k * k + (4 * (k * k * k) + 6 * (k * k) + 4 * k + 1)) := by
          rw [quartic_succ_eq]
    _ = 2 * (k * k * k * k) + 2 * (4 * (k * k * k) + 6 * (k * k) + 4 * k + 1) :=
          Nat.mul_add 2 _ _
    _ ≤ 2 * (k * k * k * k) + k * k * k * k :=
          Nat.add_le_add (Nat.le_refl _) h_tail
    _ = 3 * (k * k * k * k) := (Nat.succ_mul 2 (k * k * k * k)).symm

/-- 2. Sharp adaptive base-3/2 quartic-to-exponential bound (τ = ln(3/2)/2 ≈ 0.2027):
    `2^k · k^4 ≤ 174 · 3^k` for all `k : Nat`. Sharpness attained at `k = 10`. -/
theorem adaptive_base_3_2_quartic_bound (k : Nat) :
    2 ^ k * (k * k * k * k) ≤ 174 * 3 ^ k := by
  refine parametric_step_dominance 2 3 174 10 ?_ (fun m hm => step_3_2 hm) k
  intro m hm
  match m with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | 10 => decide
  | n + 11 =>
    have : False := Nat.not_succ_le_self 10 (Nat.le_trans (Nat.le_add_left 11 n) hm)
    exact this.elim

private theorem step_5_4 {k : Nat} (hk : 18 ≤ k) :
    4 * ((k + 1) * (k + 1) * (k + 1) * (k + 1)) ≤ 5 * (k * k * k * k) := by
  have h1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 18) hk
  have h4 : 4 ≤ k := Nat.le_trans (by decide : 4 ≤ 18) hk
  have h13 : 13 ≤ k := Nat.le_trans (by decide : 13 ≤ 18) hk
  have h16 : 16 ≤ k := Nat.le_trans (by decide : 16 ≤ 18) hk
  have h_16k : 16 * k ≤ k * k := Nat.mul_le_mul_right k h16
  have h_4_le_k2 : 4 ≤ k * k := by
    calc 4 = 4 * 1 := (Nat.mul_one 4).symm
      _ ≤ k * k := Nat.mul_le_mul h4 h1
  have h_26k2_le_2k3 : 26 * (k * k) ≤ 2 * (k * k * k) := by
    calc 26 * (k * k)
        = 2 * (13 * (k * k)) := by rw [← Nat.mul_assoc 2 13 (k * k)]
      _ ≤ 2 * (k * (k * k)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (k * k) h13)
      _ = 2 * (k * k * k) := by rw [← Nat.mul_assoc k k k]
  have h_tail :
      4 * (4 * (k * k * k) + 6 * (k * k) + 4 * k + 1) ≤ k * k * k * k := by
    calc 4 * (4 * (k * k * k) + 6 * (k * k) + 4 * k + 1)
        = 16 * (k * k * k) + (24 * (k * k) + (16 * k + 4)) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
            rw [← Nat.mul_assoc 4 4 (k * k * k), ← Nat.mul_assoc 4 6 (k * k),
                ← Nat.mul_assoc 4 4 k, Nat.add_assoc, Nat.add_assoc]
      _ ≤ 16 * (k * k * k) + (24 * (k * k) + (k * k + k * k)) :=
            Nat.add_le_add (Nat.le_refl _)
              (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add h_16k h_4_le_k2))
      _ = 16 * (k * k * k) + 26 * (k * k) := by
            rw [← Nat.two_mul (k * k), ← Nat.add_mul 24 2 (k * k)]
      _ ≤ 16 * (k * k * k) + 2 * (k * k * k) :=
            Nat.add_le_add (Nat.le_refl _) h_26k2_le_2k3
      _ = 18 * (k * k * k) := by rw [← Nat.add_mul 16 2 (k * k * k)]
      _ ≤ k * (k * k * k) := Nat.mul_le_mul_right (k * k * k) hk
      _ = k * k * k * k := by
            rw [← Nat.mul_assoc k (k * k) k, ← Nat.mul_assoc k k k]
  calc 4 * ((k + 1) * (k + 1) * (k + 1) * (k + 1))
      = 4 * (k * k * k * k + (4 * (k * k * k) + 6 * (k * k) + 4 * k + 1)) := by
          rw [quartic_succ_eq]
    _ = 4 * (k * k * k * k) + 4 * (4 * (k * k * k) + 6 * (k * k) + 4 * k + 1) :=
          Nat.mul_add 4 _ _
    _ ≤ 4 * (k * k * k * k) + k * k * k * k :=
          Nat.add_le_add (Nat.le_refl _) h_tail
    _ = 5 * (k * k * k * k) := (Nat.succ_mul 4 (k * k * k * k)).symm

/-- 3. Sharp adaptive base-5/4 quartic-to-exponential bound (τ = ln(5/4)/2 ≈ 0.1116):
    `4^k · k^4 ≤ 1892 · 5^k` for all `k : Nat`. Sharpness attained at `k = 18`. -/
theorem adaptive_base_5_4_quartic_bound (k : Nat) :
    4 ^ k * (k * k * k * k) ≤ 1892 * 5 ^ k := by
  refine parametric_step_dominance 4 5 1892 18 ?_ (fun m hm => step_5_4 hm) k
  intro m hm
  match m with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | 10 => decide
  | 11 => decide
  | 12 => decide
  | 13 => decide
  | 14 => decide
  | 15 => decide
  | 16 => decide
  | 17 => decide
  | 18 => decide
  | n + 19 =>
    have : False := Nat.not_succ_le_self 18 (Nat.le_trans (Nat.le_add_left 19 n) hm)
    exact this.elim

/-- 4. Adaptive rational-base Gevrey-1 tail palinstrophy cap (denominator-cleared):
    `p^kmax · P_tail ≤ C · G_tail_rational`. -/
theorem adaptive_gevrey_tail_palinstrophy_cap
    (p q C kmax : Nat) (ksq kmag e : Nat → Nat) (M : Nat)
    (hdom : ∀ k : Nat, p ^ k * (k * k * k * k) ≤ C * q ^ k)
    (hksq : ∀ i : Nat, i < M → ksq i ≤ kmag i * kmag i)
    (hmax : ∀ i : Nat, i < M → kmag i ≤ kmax) :
    p ^ kmax * tailPalinstrophy ksq e M ≤ C * rationalGevreyWeight p q kmax kmag e M := by
  unfold tailPalinstrophy rationalGevreyWeight
  rw [sumN_mul_left, sumN_mul_left]
  refine sumN_mono (fun i hi => ?_)
  have hk_le : kmag i ≤ kmax := hmax i hi
  have hpow : p ^ kmax = p ^ (kmax - kmag i) * p ^ kmag i := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hk_le]
  have hq4 : ksq i * ksq i ≤ kmag i * kmag i * kmag i * kmag i := by
    calc ksq i * ksq i
        ≤ (kmag i * kmag i) * (kmag i * kmag i) := Nat.mul_le_mul (hksq i hi) (hksq i hi)
      _ = kmag i * kmag i * kmag i * kmag i := by
            rw [← Nat.mul_assoc (kmag i * kmag i) (kmag i) (kmag i)]
  calc p ^ kmax * (ksq i * (ksq i * e i))
      = (p ^ (kmax - kmag i) * p ^ kmag i) * ((ksq i * ksq i) * e i) := by
          rw [hpow, ← Nat.mul_assoc (ksq i) (ksq i) (e i)]
    _ ≤ (p ^ (kmax - kmag i) * p ^ kmag i) *
        ((kmag i * kmag i * kmag i * kmag i) * e i) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (e i) hq4)
    _ = p ^ (kmax - kmag i) *
        ((p ^ kmag i * (kmag i * kmag i * kmag i * kmag i)) * e i) := by
          ac_rfl
    _ ≤ p ^ (kmax - kmag i) * ((C * q ^ kmag i) * e i) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (e i) (hdom (kmag i)))
    _ = C * (q ^ kmag i * p ^ (kmax - kmag i) * e i) := by
          ac_rfl

/-- 5. Denominator-cleared exponential tail energy decay for modes `K_cut ≤ kmag i ≤ kmax`:
    `q^K_cut · p^(kmax - K_cut) · E_tail ≤ G_tail_rational`. -/
theorem adaptive_gevrey_tail_energy_decay
    (p q K_cut kmax : Nat) (kmag e : Nat → Nat) (M : Nat)
    (hpq : p ≤ q)
    (hcut : ∀ i : Nat, i < M → K_cut ≤ kmag i)
    (hmax : ∀ i : Nat, i < M → kmag i ≤ kmax) :
    q ^ K_cut * p ^ (kmax - K_cut) * tailEnergy e M ≤
      rationalGevreyWeight p q kmax kmag e M := by
  unfold tailEnergy rationalGevreyWeight
  rw [sumN_mul_left]
  refine sumN_mono (fun i hi => ?_)
  have hc : K_cut ≤ kmag i := hcut i hi
  have hm : kmag i ≤ kmax := hmax i hi
  have hd_eq : kmax - K_cut = (kmag i - K_cut) + (kmax - kmag i) := by
    omega
  have hk_eq : kmag i = K_cut + (kmag i - K_cut) := (Nat.add_sub_cancel' hc).symm
  have hfactor : q ^ K_cut * p ^ (kmax - K_cut) ≤ q ^ kmag i * p ^ (kmax - kmag i) := by
    calc q ^ K_cut * p ^ (kmax - K_cut)
        = q ^ K_cut * (p ^ (kmag i - K_cut) * p ^ (kmax - kmag i)) := by
            rw [hd_eq, Nat.pow_add]
      _ ≤ q ^ K_cut * (q ^ (kmag i - K_cut) * p ^ (kmax - kmag i)) :=
            Nat.mul_le_mul_left _
              (Nat.mul_le_mul_right _ (pow_mono_base hpq (kmag i - K_cut)))
      _ = (q ^ K_cut * q ^ (kmag i - K_cut)) * p ^ (kmax - kmag i) :=
            (Nat.mul_assoc _ _ _).symm
      _ = q ^ kmag i * p ^ (kmax - kmag i) := by
            rw [← Nat.pow_add, ← hk_eq]
  exact Nat.mul_le_mul_right (e i) hfactor

/-- 6. Coupled Stage AB-26 viscous tail closure with adaptive rational Gevrey-1 cap:
    `S_tail ≤ C_t · Y_tail`, `C_t ≤ nu_tail · K_cut^2`, `K_cut^2 · Y_tail ≤ P_tail`,
    and `p^kmax · P_tail ≤ C · G_tail_scaled` imply
    `p^kmax · S_tail ≤ nu_tail · C · G_tail_scaled`. -/
theorem adaptive_gevrey_viscous_tail_closure
    (p kmax C S_tail C_t Y_tail nu_tail K_cut P_tail G_tail_scaled : Nat)
    (hS : S_tail ≤ C_t * Y_tail)
    (hC : C_t ≤ nu_tail * (K_cut * K_cut))
    (hPoinc : K_cut * K_cut * Y_tail ≤ P_tail)
    (hGev : p ^ kmax * P_tail ≤ C * G_tail_scaled) :
    p ^ kmax * S_tail ≤ nu_tail * C * G_tail_scaled := by
  have hS_nuP : S_tail ≤ nu_tail * P_tail := by
    calc S_tail
        ≤ C_t * Y_tail := hS
      _ ≤ (nu_tail * (K_cut * K_cut)) * Y_tail := Nat.mul_le_mul_right Y_tail hC
      _ = nu_tail * (K_cut * K_cut * Y_tail) := Nat.mul_assoc _ _ _
      _ ≤ nu_tail * P_tail := Nat.mul_le_mul_left nu_tail hPoinc
  calc p ^ kmax * S_tail
      ≤ p ^ kmax * (nu_tail * P_tail) := Nat.mul_le_mul_left (p ^ kmax) hS_nuP
    _ = nu_tail * (p ^ kmax * P_tail) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (p ^ kmax) nu_tail, Nat.mul_assoc]
    _ ≤ nu_tail * (C * G_tail_scaled) := Nat.mul_le_mul_left nu_tail hGev
    _ = nu_tail * C * G_tail_scaled := (Nat.mul_assoc _ _ _).symm

/-- 7. Certified concrete witness via `decide`:
    - Sharpness of `C_32 = 174` at `k = 10` (base `3/2`),
    - Sharpness of `C_54 = 1892` at `k = 18` (base `5/4`),
    - Adaptive tail palinstrophy cap, energy decay, and viscous closure at `K_cut = 10`. -/
theorem adaptive_gevrey_witness_certified :
    let k10 : Nat := 10
    let k18 : Nat := 18
    let p32 : Nat := 2
    let q32 : Nat := 3
    let C32 : Nat := 174
    let p54 : Nat := 4
    let q54 : Nat := 5
    let C54 : Nat := 1892
    let ksq : Nat → Nat := fun _ => 100
    let kmag : Nat → Nat := fun _ => 10
    let e : Nat → Nat := fun _ => 1
    let M : Nat := 1
    let P_tail : Nat := tailPalinstrophy ksq e M
    let E_tail : Nat := tailEnergy e M
    let G_tail : Nat := rationalGevreyWeight p32 q32 k10 kmag e M
    (p32 ^ k10 * (k10 * k10 * k10 * k10) ≤ C32 * q32 ^ k10) ∧
    (173 * q32 ^ k10 < p32 ^ k10 * (k10 * k10 * k10 * k10)) ∧
    (p54 ^ k18 * (k18 * k18 * k18 * k18) ≤ C54 * q54 ^ k18) ∧
    (1891 * q54 ^ k18 < p54 ^ k18 * (k18 * k18 * k18 * k18)) ∧
    (p32 ^ k10 * P_tail ≤ C32 * G_tail) ∧
    (q32 ^ k10 * p32 ^ (k10 - k10) * E_tail ≤ G_tail) ∧
    (p32 ^ k10 * 10000 ≤ 1 * C32 * G_tail) := by
  decide

#print axioms parametric_step_dominance
#print axioms adaptive_base_3_2_quartic_bound
#print axioms adaptive_base_5_4_quartic_bound
#print axioms adaptive_gevrey_tail_palinstrophy_cap
#print axioms adaptive_gevrey_tail_energy_decay
#print axioms adaptive_gevrey_viscous_tail_closure
#print axioms adaptive_gevrey_witness_certified

end NSForcedT3.StageAB28
