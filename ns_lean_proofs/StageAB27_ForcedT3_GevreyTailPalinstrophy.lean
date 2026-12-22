/-!
# Stage AB-27: Discrete Gevrey-1 Exponential Tail Palinstrophy Closure on Forced T^3

honesty_note:
لم أثبت المسألة.
This file formalizes ONLY division-free discrete Gevrey-1 exponential tail bounds
on the periodic Fourier lattice Z^3 of Forced T^3 = (R / 2πZ)^3 with weight w(k) = 2^k
(corresponding to Gevrey radius τ = ln(2)/2 ≈ 0.3466):
  (1) Universal quartic-to-exponential domination `k^4 ≤ 21 * 2^k` for all `k : Nat`,
  (2) Gevrey-1 tail palinstrophy cap `P_tail ≤ 21 * G_tail`,
  (3) Exponential tail energy decay `2^{K_cut} * E_tail ≤ G_tail`,
  (4) Coupled Stage AB-26 enstrophy closure eliminating the free `P_tail` parameter,
  (5) Viscous tail dominance from the Gevrey-1 bound `S_tail ≤ 21 * nu_tail * G_tail`, and
  (6) A certified concrete witness (`k = 6, 8, 10`) via `decide`.
It does NOT prove a uniform-in-time positive Gevrey radius `τ(t) > 0` without an a priori
H^1 enstrophy bound, and it does NOT solve the Clay Millennium Problem on free R^3 (f ≡ 0).
-/

namespace NSForcedT3.StageAB27

def honesty_note : String :=
  "Stage AB-27 (Forced T^3): Formalizes discrete Gevrey-1 exponential tail palinstrophy closure (k^4 <= 21*2^k, P_tail <= 21*G_tail) and couples it with Stage AB-26 on Forced T^3. Does NOT solve the Clay Millennium Problem on free R^3 (f == 0)."

def sumN (f : Nat → Nat) : Nat → Nat
  | 0     => 0
  | M + 1 => sumN f M + f M

def tailEnergy (e : Nat → Nat) (M : Nat) : Nat :=
  sumN e M

def tailPalinstrophy (ksq e : Nat → Nat) (M : Nat) : Nat :=
  sumN (fun i => ksq i * (ksq i * e i)) M

def gevreyTailWeight (kmag e : Nat → Nat) (M : Nat) : Nat :=
  sumN (fun i => (2 ^ kmag i) * e i) M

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

private theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl (2 ^ a)
  | @step m _ ih =>
    rw [Nat.pow_succ]
    calc 2 ^ a
        ≤ 2 ^ m := ih
      _ ≤ 2 ^ m + 2 ^ m := Nat.le_add_right (2 ^ m) (2 ^ m)
      _ = 2 ^ m * 2 := (Nat.mul_two (2 ^ m)).symm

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

private theorem quartic_step_bound {k : Nat} (hk : 6 ≤ k) :
    (k + 1) * (k + 1) * (k + 1) * (k + 1) ≤ 2 * (k * k * k * k) := by
  have h1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 6) hk
  have h2 : 2 ≤ k := Nat.le_trans (by decide : 2 ≤ 6) hk
  have h4 : 4 ≤ k := Nat.le_trans (by decide : 4 ≤ 6) hk
  have h_6k2 : 6 * (k * k) ≤ k * k * k := by
    calc 6 * (k * k)
        ≤ k * (k * k) := Nat.mul_le_mul_right (k * k) hk
      _ = k * k * k := (Nat.mul_assoc k k k).symm
  have h_4k : 4 * k ≤ k * k := Nat.mul_le_mul_right k h4
  have h_k_le_k2 : k ≤ k * k := by
    calc k = 1 * k := (Nat.one_mul k).symm
      _ ≤ k * k := Nat.mul_le_mul_right k h1
  have h_2k2 : 2 * (k * k) ≤ k * k * k := by
    calc 2 * (k * k)
        ≤ k * (k * k) := Nat.mul_le_mul_right (k * k) h2
      _ = k * k * k := (Nat.mul_assoc k k k).symm
  have h_tail :
      4 * (k * k * k) + 6 * (k * k) + 4 * k + 1 ≤ k * k * k * k := by
    calc 4 * (k * k * k) + 6 * (k * k) + 4 * k + 1
        ≤ 4 * (k * k * k) + (k * k * k) + (k * k) + k :=
          Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add (Nat.le_refl _) h_6k2)
              h_4k)
            h1
      _ ≤ 4 * (k * k * k) + (k * k * k) + (k * k) + (k * k) :=
          Nat.add_le_add (Nat.le_refl _) h_k_le_k2
      _ = (4 * (k * k * k) + k * k * k) + (k * k + k * k) := by
          rw [Nat.add_assoc]
      _ = 5 * (k * k * k) + 2 * (k * k) := by
          rw [(Nat.succ_mul 4 (k * k * k)).symm, ← Nat.two_mul (k * k)]
      _ ≤ 5 * (k * k * k) + (k * k * k) :=
          Nat.add_le_add (Nat.le_refl _) h_2k2
      _ = 6 * (k * k * k) := (Nat.succ_mul 5 (k * k * k)).symm
      _ ≤ k * (k * k * k) := Nat.mul_le_mul_right (k * k * k) hk
      _ = k * k * k * k := by
          rw [← Nat.mul_assoc k (k * k) k, ← Nat.mul_assoc k k k]
  calc (k + 1) * (k + 1) * (k + 1) * (k + 1)
      = k * k * k * k + (4 * (k * k * k) + 6 * (k * k) + 4 * k + 1) :=
        quartic_succ_eq k
    _ ≤ k * k * k * k + k * k * k * k :=
        Nat.add_le_add (Nat.le_refl _) h_tail
    _ = 2 * (k * k * k * k) := (Nat.two_mul _).symm

private theorem quartic_le_21_mul_pow2_add6 (n : Nat) :
    (n + 6) * (n + 6) * (n + 6) * (n + 6) ≤ 21 * 2 ^ (n + 6) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep :
        ((n + 6) + 1) * ((n + 6) + 1) * ((n + 6) + 1) * ((n + 6) + 1) ≤
          2 * ((n + 6) * (n + 6) * (n + 6) * (n + 6)) :=
      quartic_step_bound (Nat.le_add_left 6 n)
    calc (n + 1 + 6) * (n + 1 + 6) * (n + 1 + 6) * (n + 1 + 6)
        = ((n + 6) + 1) * ((n + 6) + 1) * ((n + 6) + 1) * ((n + 6) + 1) := by
            rw [Nat.add_right_comm n 1 6]
      _ ≤ 2 * ((n + 6) * (n + 6) * (n + 6) * (n + 6)) := hstep
      _ ≤ 2 * (21 * 2 ^ (n + 6)) := Nat.mul_le_mul_left 2 ih
      _ = 21 * (2 ^ (n + 6) * 2) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 21, Nat.mul_assoc,
                Nat.mul_comm 2 (2 ^ (n + 6))]
      _ = 21 * 2 ^ ((n + 6) + 1) := by rw [← Nat.pow_succ]
      _ = 21 * 2 ^ (n + 1 + 6) := by rw [Nat.add_right_comm n 1 6]

/-- 1. Universal quartic-to-exponential Gevrey-1 domination:
       k^4 ≤ 21 · 2^k for all k : Nat. -/
theorem quartic_le_21_mul_pow2 (k : Nat) :
    k * k * k * k ≤ 21 * 2 ^ k := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | n + 6 => exact quartic_le_21_mul_pow2_add6 n

/-- 2. Gevrey-1 tail palinstrophy cap: P_tail ≤ 21 · G_tail. -/
theorem gevrey_tail_palinstrophy_cap
    (ksq kmag e : Nat → Nat) (M : Nat)
    (h : ∀ i, i < M → ksq i ≤ kmag i * kmag i) :
    tailPalinstrophy ksq e M ≤ 21 * gevreyTailWeight kmag e M := by
  unfold tailPalinstrophy gevreyTailWeight
  rw [sumN_mul_left]
  refine sumN_mono (fun i hi => ?_)
  calc ksq i * (ksq i * e i)
      = (ksq i * ksq i) * e i := (Nat.mul_assoc _ _ _).symm
    _ ≤ ((kmag i * kmag i) * (kmag i * kmag i)) * e i :=
        Nat.mul_le_mul_right (e i) (Nat.mul_le_mul (h i hi) (h i hi))
    _ = (kmag i * kmag i * kmag i * kmag i) * e i := by
        rw [← Nat.mul_assoc (kmag i * kmag i) (kmag i) (kmag i)]
    _ ≤ (21 * 2 ^ kmag i) * e i :=
        Nat.mul_le_mul_right (e i) (quartic_le_21_mul_pow2 (kmag i))
    _ = 21 * ((2 ^ kmag i) * e i) := Nat.mul_assoc _ _ _

/-- 3. Exponential O(2^{-K_cut}) tail energy decay: 2^{K_cut} · E_tail ≤ G_tail. -/
theorem gevrey_tail_exponential_energy_decay
    (kmag e : Nat → Nat) (M K_cut : Nat)
    (hcut : ∀ i, i < M → K_cut ≤ kmag i) :
    (2 ^ K_cut) * tailEnergy e M ≤ gevreyTailWeight kmag e M := by
  unfold tailEnergy gevreyTailWeight
  rw [sumN_mul_left]
  refine sumN_mono (fun i hi => ?_)
  exact Nat.mul_le_mul_right (e i) (pow2_mono (hcut i hi))

/-- 4. Coupled Stage AB-26 enstrophy closure eliminating the free P_tail parameter. -/
theorem gevrey_coupled_stage26_enstrophy_closure
    (K_cut Y_res Y_tail B_res P_tail G_tail : Nat)
    (h_poinc : K_cut * K_cut * Y_tail ≤ P_tail)
    (h_gev : P_tail ≤ 21 * G_tail)
    (h_res : Y_res ≤ B_res) :
    K_cut * K_cut * Y_tail ≤ 21 * G_tail ∧
    K_cut * K_cut * (Y_res + Y_tail) ≤ K_cut * K_cut * B_res + 21 * G_tail := by
  have h_tail : K_cut * K_cut * Y_tail ≤ 21 * G_tail :=
    Nat.le_trans h_poinc h_gev
  have h_tot :
      K_cut * K_cut * (Y_res + Y_tail) ≤ K_cut * K_cut * B_res + 21 * G_tail := by
    calc K_cut * K_cut * (Y_res + Y_tail)
        = K_cut * K_cut * Y_res + K_cut * K_cut * Y_tail :=
          Nat.mul_add (K_cut * K_cut) Y_res Y_tail
      _ ≤ K_cut * K_cut * B_res + 21 * G_tail :=
          Nat.add_le_add (Nat.mul_le_mul_left (K_cut * K_cut) h_res) h_tail
  exact ⟨h_tail, h_tot⟩

/-- 5. Viscous tail dominance from Gevrey-1 palinstrophy bound. -/
theorem gevrey_viscous_tail_dominance
    (S_tail C_t Y_tail nu_tail K_cut P_tail G_tail : Nat)
    (h_st : S_tail ≤ C_t * Y_tail)
    (h_ct : C_t ≤ nu_tail * (K_cut * K_cut))
    (h_poinc : K_cut * K_cut * Y_tail ≤ P_tail)
    (h_gev : P_tail ≤ 21 * G_tail) :
    S_tail ≤ nu_tail * P_tail ∧ S_tail ≤ 21 * nu_tail * G_tail := by
  have h_p : S_tail ≤ nu_tail * P_tail := by
    calc S_tail
        ≤ C_t * Y_tail := h_st
      _ ≤ (nu_tail * (K_cut * K_cut)) * Y_tail :=
          Nat.mul_le_mul_right Y_tail h_ct
      _ = nu_tail * (K_cut * K_cut * Y_tail) := Nat.mul_assoc _ _ _
      _ ≤ nu_tail * P_tail := Nat.mul_le_mul_left nu_tail h_poinc
  have h_g : S_tail ≤ 21 * nu_tail * G_tail := by
    calc S_tail
        ≤ nu_tail * P_tail := h_p
      _ ≤ nu_tail * (21 * G_tail) := Nat.mul_le_mul_left nu_tail h_gev
      _ = (nu_tail * 21) * G_tail := (Nat.mul_assoc _ _ _).symm
      _ = (21 * nu_tail) * G_tail := by rw [Nat.mul_comm nu_tail 21]
  exact ⟨h_p, h_g⟩

/-- 6. Certified concrete witness via `decide` verifying k = 6, 8, 10 and all closure bounds. -/
theorem gevrey_tail_closure_witness_certified :
    (6 * 6 * 6 * 6 = 1296 ∧ 21 * 2 ^ 6 = 1344 ∧ 6 * 6 * 6 * 6 ≤ 21 * 2 ^ 6) ∧
    (8 * 8 * 8 * 8 = 4096 ∧ 21 * 2 ^ 8 = 5376 ∧ 8 * 8 * 8 * 8 ≤ 21 * 2 ^ 8) ∧
    (10 * 10 * 10 * 10 = 10000 ∧ 21 * 2 ^ 10 = 21504 ∧ 10 * 10 * 10 * 10 ≤ 21 * 2 ^ 10) ∧
    (14096 ≤ 21 * 1280) ∧
    ((2 ^ 8) * 2 ≤ 1280) ∧
    (8 * 8 * 164 ≤ 14096) ∧
    (8 * 8 * 164 ≤ 21 * 1280) ∧
    (8 * 8 * (7 + 164) ≤ 8 * 8 * 10 + 21 * 1280) ∧
    (10496 ≤ 1 * 14096 ∧ 10496 ≤ 21 * 1 * 1280) := by
  decide

#print axioms quartic_le_21_mul_pow2
#print axioms gevrey_tail_palinstrophy_cap
#print axioms gevrey_tail_exponential_energy_decay
#print axioms gevrey_coupled_stage26_enstrophy_closure
#print axioms gevrey_viscous_tail_dominance
#print axioms gevrey_tail_closure_witness_certified

end NSForcedT3.StageAB27
