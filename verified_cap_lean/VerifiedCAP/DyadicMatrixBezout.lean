/-
  VerifiedCAP/DyadicMatrixBezout.lean
  ===================================
  Pure Lean 4.36.0 Core (zero Mathlib4 dependencies, zero custom axioms, 100% sorry-free):
  Archimedean Dyadic Matrix-Bezout Inversion, Schur & Cholesky L² Resolvent Bounds,
  and Exact Kronecker-Packed Matrix Multiplication Certificates.

  Transfers the O(r³) Matrix-Bezout certificate architecture of `bsd-higher-rank-lean4`
  from finite fields `ℤ/pℤ` to normed Euclidean operators `A : Fin n → Fin n → Int` over ℝⁿ:
    1. `matVec_assoc` — Exact associativity `U · (A · x) = (U · A) · x`.
    2. `cauchy_schwarz_fin_sq` — Lagrange-identity Cauchy–Schwarz `(∑ r_j x_j)² ≤ (∑ r_j²)(∑ x_j²)`.
    3. `frobenius_matrix_l2_sq_bound` — Frobenius operator bound `‖R v‖₂² ≤ ‖R‖_F² · ‖v‖₂²`.
    4. `schur_matrix_l2_sq_bound` — Schur row/column ℓ₁ bound `‖B v‖₂² ≤ ‖B‖_∞ · ‖B‖₁ · ‖v‖₂²`.
    5. `cholesky_spectral_l2_sq_bound` — Sharp Cholesky certificate `μ² I - UᵀU - CᵀC = Δ ⇒ ‖U v‖₂² ≤ (μ²+δ)‖v‖₂²`.
    6. `dyadic_bezout_l2_resolvent_and_injective` — If `scale · I - U · A = R` with `‖R‖ < scale`,
       then `(scale - rBound)² ‖x‖₂² ≤ uBoundSq · ‖A x‖₂²` and `ker(A) = {0}`.
    7. `kronecker_packed_middle_coeff_eq_dotNat` — Base-`B` Kronecker packing theorem:
       `((packFwd B u * packRev B a) / B^(m-1)) % B = dotNat u a`.
    8. `valid_kronecker_bezout_cert_sound` — Soundness of chunked, zero-`maxRecDepth`
       `KroneckerBezoutCert` certificates verified inside Lean's kernel via `by decide`.
-/

namespace VerifiedCAP

private theorem ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl
private theorem ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl
private theorem getD_eq_getElem {α : Type} : (l : List α) → (i : Nat) → (d : α) → (hi : i < l.length) →
    l.getD i d = l[i]
  | [], _, _, hi => by cases hi
  | x :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, d, hi => getD_eq_getElem xs i d (Nat.lt_of_succ_lt_succ hi)

/-! ## Part 1: Finite Sums, Norms & Matrix Algebra over `Int` / `Nat` -/

def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f =>
      f ⟨0, Nat.zero_lt_succ n⟩ +
      finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

def finSumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f =>
      f ⟨0, Nat.zero_lt_succ n⟩ +
      finSumNat n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

def l1Norm (n : Nat) (x : Fin n → Int) : Nat :=
  finSumNat n (fun i => (x i).natAbs)

def linfNorm : (n : Nat) → (Fin n → Int) → Nat
  | 0, _ => 0
  | n + 1, x =>
      max (x ⟨0, Nat.zero_lt_succ n⟩).natAbs
        (linfNorm n (fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

def l2Sq (n : Nat) (x : Fin n → Int) : Nat :=
  finSumNat n (fun i => (x i).natAbs * (x i).natAbs)

def vecDot (n : Nat) (x y : Fin n → Int) : Int :=
  finSum n (fun i => x i * y i)

def l2SqInt (n : Nat) (x : Fin n → Int) : Int :=
  finSum n (fun i => x i * x i)

def matVec (n : Nat) (A : Fin n → Fin n → Int) (x : Fin n → Int) (i : Fin n) : Int :=
  finSum n (fun j => A i j * x j)

def matMul (n : Nat) (U A : Fin n → Fin n → Int) (i k : Fin n) : Int :=
  finSum n (fun j => U i j * A j k)

def rowSumAbs (n : Nat) (B : Fin n → Fin n → Int) (i : Fin n) : Nat :=
  finSumNat n (fun j => (B i j).natAbs)

def colSumAbs (n : Nat) (B : Fin n → Fin n → Int) (j : Fin n) : Nat :=
  finSumNat n (fun i => (B i j).natAbs)

def rowAbsInt (n : Nat) (B : Fin n → Fin n → Int) (i : Fin n) : Int :=
  finSum n (fun j => Int.ofNat (B i j).natAbs)

def colAbsInt (n : Nat) (B : Fin n → Fin n → Int) (j : Fin n) : Int :=
  finSum n (fun i => Int.ofNat (B i j).natAbs)

def frobSq (n : Nat) (B : Fin n → Fin n → Int) : Nat :=
  finSumNat n (fun i => finSumNat n (fun j => (B i j).natAbs * (B i j).natAbs))

theorem finSum_zero : (n : Nat) → finSum n (fun _ => (0 : Int)) = 0
  | 0 => rfl
  | k + 1 => by simp only [finSum]; rw [finSum_zero k]; rfl

theorem finSum_add : (n : Nat) → (f g : Fin n → Int) →
    finSum n (fun i => f i + g i) = finSum n f + finSum n g
  | 0, _, _ => by simp [finSum]
  | n + 1, f, g => by
      simp only [finSum]
      have ih := finSum_add n
        (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      rw [ih]; grind

theorem finSum_sub : (n : Nat) → (f g : Fin n → Int) →
    finSum n (fun i => f i - g i) = finSum n f - finSum n g
  | 0, _, _ => by simp [finSum]
  | n + 1, f, g => by
      simp only [finSum]
      have ih := finSum_sub n
        (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      rw [ih]; grind

theorem finSum_mul_left : (n : Nat) → (a : Int) → (f : Fin n → Int) →
    finSum n (fun i => a * f i) = a * finSum n f
  | 0, _, _ => by simp [finSum]
  | n + 1, a, f => by
      simp only [finSum]
      have ih := finSum_mul_left n a (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      rw [ih]; grind

theorem finSum_mul_right : (n : Nat) → (f : Fin n → Int) → (b : Int) →
    finSum n (fun i => f i * b) = finSum n f * b
  | 0, _, _ => by simp [finSum]
  | n + 1, f, b => by
      simp only [finSum]
      have ih := finSum_mul_right n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) b
      rw [ih]; grind

theorem finSum_comm : (m n : Nat) → (F : Fin m → Fin n → Int) →
    finSum m (fun i => finSum n (fun j => F i j)) =
    finSum n (fun j => finSum m (fun i => F i j))
  | 0, n, _ => by simp only [finSum]; exact (finSum_zero n).symm
  | m + 1, n, F => by
      simp only [finSum]
      have ih := finSum_comm m n (fun i j => F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j)
      rw [ih, ← finSum_add]

theorem finSum_le : (n : Nat) → (f g : Fin n → Int) →
    (∀ i : Fin n, f i ≤ g i) → finSum n f ≤ finSum n g
  | 0, _, _, _ => by simp [finSum]
  | n + 1, f, g, hfg => by
      simp only [finSum]
      have h0 := hfg ⟨0, Nat.zero_lt_succ n⟩
      have htail := finSum_le n
        (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => hfg ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      omega

theorem finSum_nonneg : (n : Nat) → (f : Fin n → Int) →
    (∀ i : Fin n, 0 ≤ f i) → 0 ≤ finSum n f
  | n, f, hf => by
      have h := finSum_le n (fun _ => 0) f hf
      rwa [finSum_zero] at h

theorem finSum_eq_zero_of_nonneg : (n : Nat) → (f : Fin n → Int) →
    (∀ i : Fin n, 0 ≤ f i) → finSum n f = 0 → ∀ i : Fin n, f i = 0
  | 0, _, _, _, i => nomatch i
  | n + 1, f, hf, hsum, ⟨0, _⟩ => by
      simp only [finSum] at hsum
      have h0 := hf ⟨0, Nat.zero_lt_succ n⟩
      have htail := finSum_nonneg n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => hf ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      omega
  | n + 1, f, hf, hsum, ⟨k + 1, hk⟩ => by
      simp only [finSum] at hsum
      have h0 := hf ⟨0, Nat.zero_lt_succ n⟩
      have htail_nn := finSum_nonneg n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => hf ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      have htail_zero : finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = 0 := by omega
      exact finSum_eq_zero_of_nonneg n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => hf ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) htail_zero ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem finSum_delta_mul : (n : Nat) → (c : Fin n → Int) → (i : Fin n) →
    finSum n (fun j => (if i = j then (1 : Int) else 0) * c j) = c i
  | 0, _, i => nomatch i
  | n + 1, c, ⟨0, _⟩ => by
      simp only [finSum, ↓reduceIte, Int.one_mul]
      have hz : finSum n (fun j : Fin n =>
          (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
            then (1 : Int) else 0) * c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = 0 := by
        have hf : (fun j : Fin n =>
            (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
              then (1 : Int) else 0) * c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = fun _ => 0 := by
          funext j
          have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
            intro h; cases h
          simp
        rw [hf, finSum_zero]
      rw [hz, Int.add_zero]
  | n + 1, c, ⟨k + 1, hk⟩ => by
      simp only [finSum]
      have hne : (⟨k + 1, hk⟩ : Fin (n + 1)) ≠ ⟨0, Nat.zero_lt_succ n⟩ := by
        intro h; cases h
      simp only [hne, ↓reduceIte, Int.zero_mul, Int.zero_add]
      have hshift : (fun j : Fin n =>
          (if (⟨k + 1, hk⟩ : Fin (n + 1)) = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
            then (1 : Int) else 0) * c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
          (fun j : Fin n =>
            (if (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin n) = j then (1 : Int) else 0) *
            c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
        funext j
        by_cases he : k = j.val
        · have h1 : (⟨k + 1, hk⟩ : Fin (n + 1)) = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := Fin.ext (by simp [he])
          have h2 : (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin n) = j := Fin.ext he
          simp [h1, h2]
        · have h1 : (⟨k + 1, hk⟩ : Fin (n + 1)) ≠ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
            intro h; exact he (Nat.succ.inj (Fin.val_eq_of_eq h))
          have h2 : (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin n) ≠ j := by
            intro h; exact he (Fin.val_eq_of_eq h)
          simp [h1, h2]
      rw [hshift]
      exact finSum_delta_mul n (fun j => c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem finSumNat_le : (n : Nat) → (f g : Fin n → Nat) →
    (∀ i : Fin n, f i ≤ g i) → finSumNat n f ≤ finSumNat n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, hfg => by
      simp only [finSumNat]
      exact Nat.add_le_add (hfg ⟨0, Nat.zero_lt_succ n⟩)
        (finSumNat_le n _ _ (fun i => hfg ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

theorem finSumNat_mul_right : (n : Nat) → (f : Fin n → Nat) → (c : Nat) →
    finSumNat n (fun i => f i * c) = finSumNat n f * c
  | 0, _, _ => by simp [finSumNat]
  | n + 1, f, c => by
      simp only [finSumNat]
      rw [finSumNat_mul_right n _ c, Nat.add_mul]

theorem intOfNat_finSumNat : (n : Nat) → (f : Fin n → Nat) →
    Int.ofNat (finSumNat n f) = finSum n (fun i => Int.ofNat (f i))
  | 0, _ => rfl
  | n + 1, f => by
      simp only [finSumNat, finSum]
      have ih := intOfNat_finSumNat n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      rw [ofNat_add, ih]

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have heq : a * a = (-a) * (-a) := by grind
    rw [heq]; exact Int.mul_nonneg hn hn

theorem int_abs_sq_eq (a : Int) : Int.ofNat (a.natAbs * a.natAbs) = a * a := by
  have hm : Int.ofNat (a.natAbs * a.natAbs) = Int.ofNat (a * a).natAbs := by
    rw [Int.natAbs_mul]
  rw [hm]
  have hnn := int_sq_nonneg a
  cases hp : a * a with
  | ofNat m => rfl
  | negSucc m => rw [hp] at hnn; exact absurd hnn (by omega)

theorem int_abs_nonneg_eq (a : Int) (h : 0 ≤ a) : Int.ofNat a.natAbs = a := by
  cases a with
  | ofNat n => rfl
  | negSucc n => omega

theorem int_abs_neg_eq (a : Int) (h : a ≤ 0) : Int.ofNat a.natAbs = -a := by
  cases a with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ m => exact False.elim (by cases h)
  | negSucc n => rfl

theorem l2Sq_ofNat (n : Nat) (x : Fin n → Int) :
    Int.ofNat (l2Sq n x) = l2SqInt n x := by
  unfold l2Sq l2SqInt
  rw [intOfNat_finSumNat]
  congr 1; funext i; exact int_abs_sq_eq (x i)

theorem l2SqInt_nonneg (n : Nat) (x : Fin n → Int) : 0 ≤ l2SqInt n x :=
  finSum_nonneg n (fun i => x i * x i) (fun i => int_sq_nonneg (x i))

theorem l2Sq_eq_zero_iff_zero (n : Nat) (x : Fin n → Int) :
    l2Sq n x = 0 ↔ ∀ i : Fin n, x i = 0 := by
  constructor
  · intro hz i
    have hzi : l2SqInt n x = 0 := by rw [← l2Sq_ofNat n x, hz]; rfl
    have hsq0 : x i * x i = 0 :=
      finSum_eq_zero_of_nonneg n (fun j => x j * x j) (fun j => int_sq_nonneg (x j)) hzi i
    rcases Int.mul_eq_zero.mp hsq0 with h | h <;> exact h
  · intro hx
    have hz : l2SqInt n x = 0 := by
      unfold l2SqInt
      have hfn : (fun i : Fin n => x i * x i) = fun _ => 0 := by
        funext i; rw [hx i]; rfl
      rw [hfn, finSum_zero]
    rw [← l2Sq_ofNat n x] at hz
    exact Int.ofNat.inj hz

/-- **Theorem 1 (`matVec_assoc`):** Exact matrix-vector associativity `U · (A · x) = (U · A) · x`. -/
theorem matVec_assoc (n : Nat) (U A : Fin n → Fin n → Int) (x : Fin n → Int) (i : Fin n) :
    matVec n U (matVec n A x) i = matVec n (matMul n U A) x i := by
  unfold matVec matMul
  have h1 : (fun j => U i j * finSum n (fun k => A j k * x k)) =
            (fun j => finSum n (fun k => U i j * (A j k * x k))) := by
    funext j; rw [finSum_mul_left]
  rw [h1, finSum_comm]
  have h2 : (fun k => finSum n (fun j => U i j * (A j k * x k))) =
            (fun k => finSum n (fun j => U i j * A j k) * x k) := by
    funext k
    rw [← finSum_mul_right]
    have h3 : (fun j => U i j * (A j k * x k)) = (fun j => (U i j * A j k) * x k) := by
      funext j; grind
    rw [h3]
  rw [h2]

/-- **Theorem 2 (`cauchy_schwarz_fin_sq`):**
    Lagrange-identity Cauchy–Schwarz over integers:
    `(∑ r_j x_j)² ≤ (∑ r_j²) · (∑ x_j²)`. -/
theorem cauchy_schwarz_fin_sq (n : Nat) (r x : Fin n → Int) :
    (finSum n (fun j => r j * x j)).natAbs ^ 2 ≤
    (finSumNat n (fun j => (r j).natAbs ^ 2)) * l2Sq n x := by
  let Sr := finSum n (fun j => r j * r j)
  let Sx := l2SqInt n x
  let D := finSum n (fun j => r j * x j)
  have hlagrange : finSum n (fun j => finSum n (fun k =>
      (r j * x k - r k * x j) * (r j * x k - r k * x j))) =
      2 * (Sr * Sx - D * D) := by
    have h1 : (fun j => finSum n (fun k =>
        (r j * x k - r k * x j) * (r j * x k - r k * x j))) =
        (fun j => (r j * r j) * Sx + Sr * (x j * x j) - 2 * ((r j * x j) * D)) := by
      funext j
      have hinner : (fun k => (r j * x k - r k * x j) * (r j * x k - r k * x j)) =
          (fun k => ((r j * r j) * (x k * x k) + (r k * r k) * (x j * x j)) -
            (2 * (r j * x j)) * (r k * x k)) := by
        funext k; grind
      rw [hinner, finSum_sub, finSum_add, finSum_mul_left, finSum_mul_right, finSum_mul_left]
      dsimp only [Sr, Sx, D, l2SqInt]
      grind
    rw [h1, finSum_sub, finSum_add, finSum_mul_right, finSum_mul_left, finSum_mul_left, finSum_mul_right]
    dsimp only [Sr, Sx, D, l2SqInt]
    grind
  have hnn : 0 ≤ finSum n (fun j => finSum n (fun k =>
      (r j * x k - r k * x j) * (r j * x k - r k * x j))) := by
    apply finSum_nonneg; intro j
    apply finSum_nonneg; intro k
    exact int_sq_nonneg _
  have hineq : D * D ≤ Sr * Sx := by omega
  have hL : Int.ofNat ((finSum n (fun j => r j * x j)).natAbs ^ 2) = D * D := by
    rw [Nat.pow_two]; exact int_abs_sq_eq D
  have hSrNat : Int.ofNat (finSumNat n (fun j => (r j).natAbs ^ 2)) = Sr := by
    rw [intOfNat_finSumNat]
    congr 1; funext j; rw [Nat.pow_two]; exact int_abs_sq_eq (r j)
  have hR : Int.ofNat ((finSumNat n (fun j => (r j).natAbs ^ 2)) * l2Sq n x) = Sr * Sx := by
    rw [ofNat_mul, hSrNat, l2Sq_ofNat]
  rw [← hL, ← hR] at hineq
  exact Int.ofNat_le.mp hineq

/-- **Theorem 3 (`frobenius_matrix_l2_sq_bound`):**
    Frobenius operator L² bound: `‖R v‖₂² ≤ ‖R‖_F² · ‖v‖₂²`. -/
theorem frobenius_matrix_l2_sq_bound (n : Nat) (R : Fin n → Fin n → Int) (v : Fin n → Int) :
    l2Sq n (matVec n R v) ≤ frobSq n R * l2Sq n v := by
  unfold l2Sq frobSq
  calc finSumNat n (fun i => (matVec n R v i).natAbs * (matVec n R v i).natAbs)
      ≤ finSumNat n (fun i => (finSumNat n (fun j => (R i j).natAbs * (R i j).natAbs)) * l2Sq n v) := by
          apply finSumNat_le; intro i
          have hcs := cauchy_schwarz_fin_sq n (fun j => R i j) v
          simp only [Nat.pow_two] at hcs
          exact hcs
    _ = finSumNat n (fun i => finSumNat n (fun j => (R i j).natAbs * (R i j).natAbs)) * l2Sq n v :=
          finSumNat_mul_right n _ _

theorem two_mul_entry_le_abs_sq_sum (e a b : Int) :
    2 * (e * (a * b)) ≤ Int.ofNat e.natAbs * (a * a + b * b) := by
  have hdiff_nn : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  have hdiff_eq : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by grind
  have hsum_nn : 0 ≤ (a + b) * (a + b) := int_sq_nonneg (a + b)
  have hsum_eq : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by grind
  have hab1 : 2 * (a * b) ≤ a * a + b * b := by omega
  have hab2 : -(2 * (a * b)) ≤ a * a + b * b := by omega
  by_cases he : 0 ≤ e
  · rw [int_abs_nonneg_eq e he]
    have hmul := Int.mul_le_mul_of_nonneg_left hab1 he
    have hre : 2 * (e * (a * b)) = e * (2 * (a * b)) := by grind
    omega
  · have hle : e ≤ 0 := by omega
    rw [int_abs_neg_eq e hle]
    have hnn : 0 ≤ -e := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hab2 hnn
    have hre : 2 * (e * (a * b)) = (-e) * (-(2 * (a * b))) := by grind
    omega

theorem rowAbsInt_ofNat (n : Nat) (B : Fin n → Fin n → Int) (i : Fin n) :
    Int.ofNat (rowSumAbs n B i) = rowAbsInt n B i :=
  intOfNat_finSumNat n (fun j => (B i j).natAbs)

theorem colAbsInt_ofNat (n : Nat) (B : Fin n → Fin n → Int) (j : Fin n) :
    Int.ofNat (colSumAbs n B j) = colAbsInt n B j :=
  intOfNat_finSumNat n (fun i => (B i j).natAbs)

/-- **Theorem 4 (`schur_matrix_l2_sq_bound`):**
    Schur test over integers: `‖B‖_∞ ≤ bInf` and `‖B‖₁ ≤ bOne` imply `‖B v‖₂² ≤ bInf · bOne · ‖v‖₂²`. -/
theorem schur_matrix_l2_sq_bound (n : Nat) (B : Fin n → Fin n → Int) (bInf bOne : Nat)
    (hrow : ∀ i : Fin n, rowSumAbs n B i ≤ bInf)
    (hcol : ∀ j : Fin n, colSumAbs n B j ≤ bOne)
    (v : Fin n → Int) :
    l2Sq n (matVec n B v) ≤ bInf * bOne * l2Sq n v := by
  have hlhs : 2 * l2SqInt n (matVec n B v) =
      finSum n (fun i => finSum n (fun j => finSum n (fun k =>
        2 * ((B i j * B i k) * (v j * v k))))) := by
    unfold l2SqInt matVec
    rw [← finSum_mul_left]
    congr 1; funext i
    have hdot : finSum n (fun j => B i j * v j) * finSum n (fun k => B i k * v k) =
        finSum n (fun j => finSum n (fun k => (B i j * B i k) * (v j * v k))) := by
      rw [← finSum_mul_right]
      congr 1; funext j
      rw [← finSum_mul_left]
      congr 1; funext k; grind
    rw [hdot, ← finSum_mul_left]
    congr 1; funext j
    rw [← finSum_mul_left]
  have hpt : finSum n (fun i => finSum n (fun j => finSum n (fun k =>
      2 * ((B i j * B i k) * (v j * v k))))) ≤
      finSum n (fun i => finSum n (fun j => finSum n (fun k =>
        (Int.ofNat (B i j).natAbs * Int.ofNat (B i k).natAbs) * (v j * v j + v k * v k)))) := by
    apply finSum_le; intro i
    apply finSum_le; intro j
    apply finSum_le; intro k
    have h2 := two_mul_entry_le_abs_sq_sum (B i j * B i k) (v j) (v k)
    have hm : Int.ofNat (B i j * B i k).natAbs =
        Int.ofNat (B i j).natAbs * Int.ofNat (B i k).natAbs := by
      rw [Int.natAbs_mul]; push_cast; rfl
    rwa [hm] at h2
  have hsplit : finSum n (fun i => finSum n (fun j => finSum n (fun k =>
      (Int.ofNat (B i j).natAbs * Int.ofNat (B i k).natAbs) * (v j * v j + v k * v k)))) =
      2 * finSum n (fun i => rowAbsInt n B i * finSum n (fun k => Int.ofNat (B i k).natAbs * (v k * v k))) := by
    have hinner : ∀ i : Fin n, finSum n (fun j => finSum n (fun k =>
        (Int.ofNat (B i j).natAbs * Int.ofNat (B i k).natAbs) * (v j * v j + v k * v k))) =
        2 * (rowAbsInt n B i * finSum n (fun k => Int.ofNat (B i k).natAbs * (v k * v k))) := by
      intro i
      have hdecomp : (fun j => finSum n (fun k =>
          (Int.ofNat (B i j).natAbs * Int.ofNat (B i k).natAbs) * (v j * v j + v k * v k))) =
          (fun j => (Int.ofNat (B i j).natAbs * (v j * v j)) * rowAbsInt n B i +
                    Int.ofNat (B i j).natAbs * finSum n (fun k => Int.ofNat (B i k).natAbs * (v k * v k))) := by
        funext j
        have hjk : (fun k => (Int.ofNat (B i j).natAbs * Int.ofNat (B i k).natAbs) * (v j * v j + v k * v k)) =
            (fun k => Int.ofNat (B i k).natAbs * (Int.ofNat (B i j).natAbs * (v j * v j)) +
                      Int.ofNat (B i j).natAbs * (Int.ofNat (B i k).natAbs * (v k * v k))) := by
          funext k; grind
        rw [hjk, finSum_add, finSum_mul_right, finSum_mul_left]
        dsimp only [rowAbsInt]; grind
      rw [hdecomp, finSum_add, finSum_mul_right, finSum_mul_right]
      dsimp only [rowAbsInt]
      grind
    have hfun : (fun i => finSum n (fun j => finSum n (fun k =>
        (Int.ofNat (B i j).natAbs * Int.ofNat (B i k).natAbs) * (v j * v j + v k * v k)))) =
        (fun i => 2 * (rowAbsInt n B i * finSum n (fun k => Int.ofNat (B i k).natAbs * (v k * v k)))) :=
      funext hinner
    rw [hfun, finSum_mul_left]
  have hrowBound : finSum n (fun i => rowAbsInt n B i * finSum n (fun k => Int.ofNat (B i k).natAbs * (v k * v k))) ≤
      Int.ofNat bInf * finSum n (fun i => finSum n (fun k => Int.ofNat (B i k).natAbs * (v k * v k))) := by
    rw [← finSum_mul_left]
    apply finSum_le; intro i
    have hk_nn : 0 ≤ finSum n (fun k => Int.ofNat (B i k).natAbs * (v k * v k)) := by
      apply finSum_nonneg; intro k
      exact Int.mul_nonneg (Int.natCast_nonneg _) (int_sq_nonneg _)
    have hr : rowAbsInt n B i ≤ Int.ofNat bInf := by
      rw [← rowAbsInt_ofNat]; exact Int.ofNat_le.mpr (hrow i)
    exact Int.mul_le_mul_of_nonneg_right hr hk_nn
  have hcolBound : finSum n (fun i => finSum n (fun k => Int.ofNat (B i k).natAbs * (v k * v k))) ≤
      Int.ofNat bOne * l2SqInt n v := by
    rw [finSum_comm]
    have hre : (fun k => finSum n (fun i => Int.ofNat (B i k).natAbs * (v k * v k))) =
        (fun k => colAbsInt n B k * (v k * v k)) := by
      funext k; unfold colAbsInt; rw [finSum_mul_right]
    rw [hre]
    have hrhs : Int.ofNat bOne * l2SqInt n v = finSum n (fun k => Int.ofNat bOne * (v k * v k)) := by
      unfold l2SqInt; rw [finSum_mul_left]
    rw [hrhs]
    apply finSum_le; intro k
    have hc : colAbsInt n B k ≤ Int.ofNat bOne := by
      rw [← colAbsInt_ofNat]; exact Int.ofNat_le.mpr (hcol k)
    exact Int.mul_le_mul_of_nonneg_right hc (int_sq_nonneg _)
  have hmulI : Int.ofNat bInf * finSum n (fun i => finSum n (fun k => Int.ofNat (B i k).natAbs * (v k * v k))) ≤
      Int.ofNat bInf * (Int.ofNat bOne * l2SqInt n v) :=
    Int.mul_le_mul_of_nonneg_left hcolBound (Int.natCast_nonneg _)
  have hcomb : l2SqInt n (matVec n B v) ≤ (Int.ofNat bInf * Int.ofNat bOne) * l2SqInt n v := by
    have hassoc : Int.ofNat bInf * (Int.ofNat bOne * l2SqInt n v) =
        (Int.ofNat bInf * Int.ofNat bOne) * l2SqInt n v := by grind
    omega
  rw [← l2Sq_ofNat n (matVec n B v), ← l2Sq_ofNat n v, ← ofNat_mul, ← ofNat_mul] at hcomb
  exact Int.ofNat_le.mp hcomb

theorem quadForm_abs_bound_symm (n : Nat) (Δ : Fin n → Fin n → Int) (bound : Int)
    (hsym : ∀ i j : Fin n, Δ i j = Δ j i)
    (hrow : ∀ i : Fin n, rowAbsInt n Δ i ≤ bound)
    (v : Fin n → Int) :
    -vecDot n v (matVec n Δ v) ≤ bound * l2SqInt n v := by
  have hlhs : 2 * (-vecDot n v (matVec n Δ v)) =
      finSum n (fun i => finSum n (fun j => 2 * ((-Δ i j) * (v i * v j)))) := by
    unfold vecDot matVec
    have hm : 2 * (-finSum n (fun i => v i * finSum n (fun j => Δ i j * v j))) =
        finSum n (fun i => (-2 * v i) * finSum n (fun j => Δ i j * v j)) := by
      have hneg : 2 * (-finSum n (fun i => v i * finSum n (fun j => Δ i j * v j))) =
          (-2) * finSum n (fun i => v i * finSum n (fun j => Δ i j * v j)) := by omega
      rw [hneg, ← finSum_mul_left]
      congr 1; funext i; grind
    rw [hm]
    congr 1; funext i
    rw [← finSum_mul_left]
    congr 1; funext j; grind
  have hpt : finSum n (fun i => finSum n (fun j => 2 * ((-Δ i j) * (v i * v j)))) ≤
      finSum n (fun i => finSum n (fun j => Int.ofNat (Δ i j).natAbs * (v i * v i + v j * v j))) := by
    apply finSum_le; intro i
    apply finSum_le; intro j
    have h2 := two_mul_entry_le_abs_sq_sum (-Δ i j) (v i) (v j)
    rwa [Int.natAbs_neg] at h2
  have hsplit : finSum n (fun i => finSum n (fun j => Int.ofNat (Δ i j).natAbs * (v i * v i + v j * v j))) =
      2 * finSum n (fun i => rowAbsInt n Δ i * (v i * v i)) := by
    have hdecomp : (fun i => finSum n (fun j => Int.ofNat (Δ i j).natAbs * (v i * v i + v j * v j))) =
        (fun i => finSum n (fun j => Int.ofNat (Δ i j).natAbs * (v i * v i)) +
                   finSum n (fun j => Int.ofNat (Δ i j).natAbs * (v j * v j))) := by
      funext i; rw [← finSum_add]; congr 1; funext j; grind
    rw [hdecomp, finSum_add]
    have h1 : finSum n (fun i => finSum n (fun j => Int.ofNat (Δ i j).natAbs * (v i * v i))) =
        finSum n (fun i => rowAbsInt n Δ i * (v i * v i)) := by
      congr 1; funext i; unfold rowAbsInt; rw [finSum_mul_right]
    have h2 : finSum n (fun i => finSum n (fun j => Int.ofNat (Δ i j).natAbs * (v j * v j))) =
        finSum n (fun j => rowAbsInt n Δ j * (v j * v j)) := by
      rw [finSum_comm]
      congr 1; funext j
      unfold rowAbsInt
      have hsym_col : (fun i => Int.ofNat (Δ i j).natAbs * (v j * v j)) =
          (fun i => Int.ofNat (Δ j i).natAbs * (v j * v j)) := by
        funext i; rw [hsym i j]
      rw [hsym_col, finSum_mul_right]
    rw [h1, h2]; grind
  have hb : finSum n (fun i => rowAbsInt n Δ i * (v i * v i)) ≤ bound * l2SqInt n v := by
    unfold l2SqInt; rw [← finSum_mul_left]
    apply finSum_le; intro i
    exact Int.mul_le_mul_of_nonneg_right (hrow i) (int_sq_nonneg _)
  omega

/-- **Theorem 5 (`cholesky_spectral_l2_sq_bound`):**
    Integer Cholesky residual certificate `μ² I - Uᵀ U - Cᵀ C = Δ`:
    if `Δ` is symmetric with `‖Δ‖_∞ ≤ deltaInf`, then `‖U v‖₂² ≤ (μ² + deltaInf) · ‖v‖₂²`. -/
theorem cholesky_spectral_l2_sq_bound (n : Nat) (U C : Fin n → Fin n → Int) (mu deltaInf : Nat)
    (hsym : ∀ i j : Fin n,
      ((if i = j then Int.ofNat (mu * mu) else 0) - finSum n (fun k => U k i * U k j + C k i * C k j)) =
      ((if j = i then Int.ofNat (mu * mu) else 0) - finSum n (fun k => U k j * U k i + C k j * C k i)))
    (hrow : ∀ i : Fin n,
      rowAbsInt n (fun a b =>
        (if a = b then Int.ofNat (mu * mu) else 0) - finSum n (fun k => U k a * U k b + C k a * C k b)) i ≤
      Int.ofNat deltaInf)
    (v : Fin n → Int) :
    l2Sq n (matVec n U v) ≤ (mu * mu + deltaInf) * l2Sq n v := by
  let Δ : Fin n → Fin n → Int := fun a b =>
    (if a = b then Int.ofNat (mu * mu) else 0) - finSum n (fun k => U k a * U k b + C k a * C k b)
  have hgram (M : Fin n → Fin n → Int) :
      l2SqInt n (matVec n M v) =
      finSum n (fun i => v i * finSum n (fun j => finSum n (fun k => M k i * M k j) * v j)) := by
    unfold l2SqInt matVec
    have h1 : finSum n (fun k => finSum n (fun i => M k i * v i) * finSum n (fun j => M k j * v j)) =
        finSum n (fun k => finSum n (fun i => finSum n (fun j => v i * ((M k i * M k j) * v j)))) := by
      congr 1; funext k
      rw [← finSum_mul_right]
      congr 1; funext i
      rw [← finSum_mul_left]
      congr 1; funext j; grind
    rw [h1, finSum_comm]
    congr 1; funext i
    rw [finSum_comm]
    have h2 : (fun j => finSum n (fun k => v i * ((M k i * M k j) * v j))) =
        (fun j => v i * (finSum n (fun k => M k i * M k j) * v j)) := by
      funext j
      rw [← finSum_mul_right, ← finSum_mul_left]
    rw [h2, finSum_mul_left]
  have hdiag : Int.ofNat (mu * mu) * l2SqInt n v =
      finSum n (fun i => v i * finSum n (fun j => (if i = j then Int.ofNat (mu * mu) else 0) * v j)) := by
    unfold l2SqInt
    rw [← finSum_mul_left]
    congr 1; funext i
    have hif : (fun j : Fin n => (if i = j then Int.ofNat (mu * mu) else 0) * v j) =
        (fun j : Fin n => (if i = j then (1 : Int) else 0) * (Int.ofNat (mu * mu) * v j)) := by
      funext j; by_cases he : i = j <;> simp [he]
    rw [hif, finSum_delta_mul n (fun j => Int.ofNat (mu * mu) * v j) i]
    grind
  have hid : l2SqInt n (matVec n U v) + l2SqInt n (matVec n C v) =
      Int.ofNat (mu * mu) * l2SqInt n v - vecDot n v (matVec n Δ v) := by
    rw [hgram U, hgram C, hdiag]
    unfold vecDot matVec
    rw [← finSum_sub, ← finSum_add]
    congr 1; funext i
    have hsub : v i * finSum n (fun j => (if i = j then Int.ofNat (mu * mu) else 0) * v j) -
        v i * finSum n (fun j => Δ i j * v j) =
        v i * finSum n (fun j => ((if i = j then Int.ofNat (mu * mu) else 0) - Δ i j) * v j) := by
      rw [← Int.mul_sub, ← finSum_sub]
      congr 1; congr 1; funext j; grind
    rw [hsub]
    have hadd : v i * finSum n (fun j => finSum n (fun k => U k i * U k j) * v j) +
        v i * finSum n (fun j => finSum n (fun k => C k i * C k j) * v j) =
        v i * finSum n (fun j => finSum n (fun k => U k i * U k j + C k i * C k j) * v j) := by
      rw [← Int.mul_add, ← finSum_add]
      congr 1; congr 1; funext j
      rw [← Int.add_mul, ← finSum_add]
    rw [hadd]
    congr 1; congr 1; funext j
    dsimp only [Δ]; grind
  have hc_nn : 0 ≤ l2SqInt n (matVec n C v) := l2SqInt_nonneg n _
  have hqd := quadForm_abs_bound_symm n Δ (Int.ofNat deltaInf) hsym hrow v
  have hres : l2SqInt n (matVec n U v) ≤ Int.ofNat (mu * mu + deltaInf) * l2SqInt n v := by
    rw [ofNat_add]
    have hmul : (Int.ofNat (mu * mu) + Int.ofNat deltaInf) * l2SqInt n v =
        Int.ofNat (mu * mu) * l2SqInt n v + Int.ofNat deltaInf * l2SqInt n v := by grind
    omega
  rw [← l2Sq_ofNat n (matVec n U v), ← l2Sq_ofNat n v, ← ofNat_mul] at hres
  exact Int.ofNat_le.mp hres

/-- **Theorem 6 (`dyadic_bezout_l2_resolvent_and_injective`):**
    If `R = scale · I - U · A` satisfies `‖R v‖₂² ≤ rBound² · ‖v‖₂²` and
    `‖U v‖₂² ≤ uBoundSq · ‖v‖₂²` with `rBound < scale`, then for EVERY `x`:
      `(scale - rBound)² · ‖x‖₂² ≤ uBoundSq · ‖A x‖₂²`  and  `A x = 0 ⇒ x = 0`. -/
theorem dyadic_bezout_l2_resolvent_and_injective
    (n scale rBound uBoundSq : Nat)
    (U A : Fin n → Fin n → Int)
    (hrLt : rBound < scale)
    (hR : ∀ v : Fin n → Int,
      l2Sq n (matVec n (fun i j => (if i = j then Int.ofNat scale else 0) - matMul n U A i j) v) ≤
      rBound * rBound * l2Sq n v)
    (hU : ∀ v : Fin n → Int, l2Sq n (matVec n U v) ≤ uBoundSq * l2Sq n v) :
    ∀ x : Fin n → Int,
      (scale - rBound) * (scale - rBound) * l2Sq n x ≤ uBoundSq * l2Sq n (matVec n A x) ∧
      (matVec n A x = (fun _ => 0) → ∀ i : Fin n, x i = 0) := by
  intro x
  let R : Fin n → Fin n → Int := fun i j =>
    (if i = j then Int.ofNat scale else 0) - matMul n U A i j
  let p := matVec n U (matVec n A x)
  let q := matVec n R x
  have hsplit : ∀ i : Fin n, p i + q i = Int.ofNat scale * x i := by
    intro i
    dsimp only [p, q]
    rw [matVec_assoc]
    unfold matVec
    rw [← finSum_add]
    have hfun : (fun j => matMul n U A i j * x j + R i j * x j) =
        (fun j => (if i = j then (1 : Int) else 0) * (Int.ofNat scale * x j)) := by
      funext j
      dsimp only [R]
      by_cases he : i = j <;> simp [he] <;> grind
    rw [hfun, finSum_delta_mul n (fun j => Int.ofNat scale * x j) i]
  have hqBound : l2SqInt n q ≤ Int.ofNat (rBound * rBound) * l2SqInt n x := by
    have hNat : Int.ofNat (l2Sq n q) ≤ Int.ofNat (rBound * rBound * l2Sq n x) := Int.ofNat_le.mpr (hR x)
    rw [ofNat_mul, l2Sq_ofNat, l2Sq_ofNat] at hNat
    exact hNat
  have hpBound : l2SqInt n p ≤ Int.ofNat uBoundSq * l2SqInt n (matVec n A x) := by
    have hNat : Int.ofNat (l2Sq n p) ≤ Int.ofNat (uBoundSq * l2Sq n (matVec n A x)) := Int.ofNat_le.mpr (hU (matVec n A x))
    rw [ofNat_mul, l2Sq_ofNat, l2Sq_ofNat] at hNat
    exact hNat
  have hsumScale : l2SqInt n (fun i => p i + q i) =
      Int.ofNat scale * Int.ofNat scale * l2SqInt n x := by
    unfold l2SqInt
    have hfun : (fun i => (p i + q i) * (p i + q i)) =
        (fun i => (Int.ofNat scale * Int.ofNat scale) * (x i * x i)) := by
      funext i; rw [hsplit i]; grind
    rw [hfun, finSum_mul_left]
  have hmain : (scale - rBound) * (scale - rBound) * l2Sq n x ≤
      uBoundSq * l2Sq n (matVec n A x) := by
    cases Nat.eq_zero_or_pos rBound with
    | inl hr0 =>
        subst hr0
        simp only [Nat.sub_zero]
        have hq0 : l2SqInt n q ≤ 0 := by simpa using hqBound
        have hqnn := l2SqInt_nonneg n q
        have hqeq : l2SqInt n q = 0 := by omega
        have hqpt : ∀ i : Fin n, q i = 0 := (l2Sq_eq_zero_iff_zero n q).mp (by
          have hNat : Int.ofNat (l2Sq n q) = 0 := by rw [l2Sq_ofNat]; exact hqeq
          exact Int.ofNat.inj hNat)
        have hpeq : l2SqInt n p = Int.ofNat (scale * scale) * l2SqInt n x := by
          unfold l2SqInt
          have hfn : (fun i => p i * p i) = (fun i => Int.ofNat (scale * scale) * (x i * x i)) := by
            funext i
            have hpq := hsplit i
            rw [hqpt i, Int.add_zero] at hpq
            rw [hpq, ofNat_mul]; grind
          rw [hfn, finSum_mul_left]
        have hineq : Int.ofNat (scale * scale) * l2SqInt n x ≤
            Int.ofNat uBoundSq * l2SqInt n (matVec n A x) := by
          omega
        rw [← l2Sq_ofNat n x, ← l2Sq_ofNat n (matVec n A x), ← ofNat_mul, ← ofNat_mul] at hineq
        exact Int.ofNat_le.mp hineq
    | inr hrPos =>
        let d := scale - rBound
        have hsd : Int.ofNat scale = Int.ofNat rBound + Int.ofNat d := by
          rw [← ofNat_add]; congr 1; dsimp only [d]; omega
        have hpt : ∀ i : Fin n,
            Int.ofNat rBound * Int.ofNat d * ((p i + q i) * (p i + q i)) ≤
            Int.ofNat scale * (Int.ofNat rBound * (p i * p i) + Int.ofNat d * (q i * q i)) := by
          intro i
          have hsq : 0 ≤ (Int.ofNat rBound * p i - Int.ofNat d * q i) *
              (Int.ofNat rBound * p i - Int.ofNat d * q i) := int_sq_nonneg _
          have hid : Int.ofNat scale * (Int.ofNat rBound * (p i * p i) + Int.ofNat d * (q i * q i)) -
              Int.ofNat rBound * Int.ofNat d * ((p i + q i) * (p i + q i)) =
              (Int.ofNat rBound * p i - Int.ofNat d * q i) *
              (Int.ofNat rBound * p i - Int.ofNat d * q i) := by
            rw [hsd]; grind
          omega
        have hsumI : Int.ofNat rBound * Int.ofNat d * l2SqInt n (fun i => p i + q i) ≤
            Int.ofNat scale * (Int.ofNat rBound * l2SqInt n p + Int.ofNat d * l2SqInt n q) := by
          unfold l2SqInt
          rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left, ← finSum_add, ← finSum_mul_left]
          apply finSum_le; intro i
          exact hpt i
        rw [hsumScale] at hsumI
        have hRHS : Int.ofNat scale * (Int.ofNat rBound * l2SqInt n p + Int.ofNat d * l2SqInt n q) ≤
            Int.ofNat scale * (Int.ofNat rBound * (Int.ofNat uBoundSq * l2SqInt n (matVec n A x)) +
              Int.ofNat d * (Int.ofNat (rBound * rBound) * l2SqInt n x)) := by
          apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
          apply Int.add_le_add
          · exact Int.mul_le_mul_of_nonneg_left hpBound (Int.natCast_nonneg _)
          · exact Int.mul_le_mul_of_nonneg_left hqBound (Int.natCast_nonneg _)
        have hdiffI : (Int.ofNat scale * Int.ofNat rBound) * (Int.ofNat (d * d) * l2SqInt n x) ≤
            (Int.ofNat scale * Int.ofNat rBound) * (Int.ofNat uBoundSq * l2SqInt n (matVec n A x)) := by
          have hl1 : Int.ofNat rBound * Int.ofNat d * (Int.ofNat scale * Int.ofNat scale * l2SqInt n x) -
              Int.ofNat scale * (Int.ofNat d * (Int.ofNat (rBound * rBound) * l2SqInt n x)) =
              (Int.ofNat scale * Int.ofNat rBound) * (Int.ofNat (d * d) * l2SqInt n x) := by
            rw [ofNat_mul, ofNat_mul, hsd]; grind
          have hl2 : Int.ofNat scale * (Int.ofNat rBound * (Int.ofNat uBoundSq * l2SqInt n (matVec n A x))) =
              (Int.ofNat scale * Int.ofNat rBound) * (Int.ofNat uBoundSq * l2SqInt n (matVec n A x)) := by
            grind
          have hdist : Int.ofNat scale * (Int.ofNat rBound * (Int.ofNat uBoundSq * l2SqInt n (matVec n A x)) +
              Int.ofNat d * (Int.ofNat (rBound * rBound) * l2SqInt n x)) =
              Int.ofNat scale * (Int.ofNat rBound * (Int.ofNat uBoundSq * l2SqInt n (matVec n A x))) +
              Int.ofNat scale * (Int.ofNat d * (Int.ofNat (rBound * rBound) * l2SqInt n x)) := by
            grind
          omega
        have hsrPos : 0 < Int.ofNat scale * Int.ofNat rBound := by
          have hsPos : 0 < scale := Nat.lt_trans hrPos hrLt
          have hNatPos : Int.ofNat 0 < Int.ofNat (scale * rBound) := Int.ofNat_lt.mpr (Nat.mul_pos hsPos hrPos)
          rw [ofNat_mul] at hNatPos
          exact hNatPos
        have hcancel := Int.le_of_mul_le_mul_left hdiffI hsrPos
        rw [← l2Sq_ofNat n x, ← l2Sq_ofNat n (matVec n A x), ← ofNat_mul, ← ofNat_mul] at hcancel
        exact Int.ofNat_le.mp hcancel
  refine ⟨hmain, ?_⟩
  intro hAxZero
  have hAxL2 : l2Sq n (matVec n A x) = 0 := (l2Sq_eq_zero_iff_zero n (matVec n A x)).mpr (fun i => by
    rw [hAxZero])
  rw [hAxL2, Nat.mul_zero] at hmain
  have hdPos : 0 < scale - rBound := Nat.sub_pos_of_lt hrLt
  have hddPos : 0 < (scale - rBound) * (scale - rBound) := Nat.mul_pos hdPos hdPos
  have hx0 : l2Sq n x = 0 := by
    cases Nat.eq_zero_or_pos (l2Sq n x) with
    | inl h => exact h
    | inr hpos =>
        have hprod := Nat.mul_pos hddPos hpos
        omega
  exact (l2Sq_eq_zero_iff_zero n x).mp hx0

/-! ## Part 2: Base-`B` Kronecker Packing & Polynomial Identity -/

def evalPoly (B : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + B * evalPoly B xs

def packFwd (B : Nat) (xs : List Nat) : Nat :=
  evalPoly B xs

def packRev (B : Nat) (xs : List Nat) : Nat :=
  evalPoly B xs.reverse

def unpackFwd (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | m + 1, P => (P % B) :: unpackFwd B m (P / B)

def dotNat : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotNat xs ys

def polyAdd : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (c : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (c * x) :: polyScale c xs

def polyMul : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, q => polyAdd (polyScale x q) (0 :: polyMul xs q)

theorem evalPoly_polyAdd (B : Nat) : (p q : List Nat) →
    evalPoly B (polyAdd p q) = evalPoly B p + evalPoly B q
  | [], [] => rfl
  | [], y :: ys => by simp [polyAdd, evalPoly]
  | x :: xs, [] => by simp [polyAdd, evalPoly]
  | x :: xs, y :: ys => by
      simp only [polyAdd, evalPoly]
      rw [evalPoly_polyAdd B xs ys, Nat.mul_add]
      omega

theorem evalPoly_polyScale (B c : Nat) : (p : List Nat) →
    evalPoly B (polyScale c p) = c * evalPoly B p
  | [] => by simp [polyScale, evalPoly]
  | x :: xs => by
      simp only [polyScale, evalPoly]
      rw [evalPoly_polyScale B c xs, Nat.mul_add, Nat.mul_left_comm B c]

theorem evalPoly_polyMul (B : Nat) : (p q : List Nat) →
    evalPoly B (polyMul p q) = evalPoly B p * evalPoly B q
  | [], _ => by simp [polyMul, evalPoly]
  | x :: xs, q => by
      simp only [polyMul, evalPoly_polyAdd, evalPoly_polyScale, evalPoly]
      rw [evalPoly_polyMul B xs q, Nat.zero_add, Nat.add_mul, Nat.mul_assoc]

theorem getD_polyAdd : (p q : List Nat) → (t : Nat) →
    (polyAdd p q).getD t 0 = p.getD t 0 + q.getD t 0
  | [], [], _ => by simp [polyAdd]
  | [], y :: ys, 0 => by simp [polyAdd]
  | [], y :: ys, t + 1 => by simp [polyAdd]
  | x :: xs, [], 0 => by simp [polyAdd]
  | x :: xs, [], t + 1 => by simp [polyAdd]
  | x :: xs, y :: ys, 0 => by simp [polyAdd]
  | x :: xs, y :: ys, t + 1 => by simp [polyAdd]; exact getD_polyAdd xs ys t

theorem getD_polyScale (c : Nat) : (p : List Nat) → (t : Nat) →
    (polyScale c p).getD t 0 = c * p.getD t 0
  | [], _ => by simp [polyScale]
  | x :: xs, 0 => by simp [polyScale]
  | x :: xs, t + 1 => by simp [polyScale]; exact getD_polyScale c xs t

theorem getD_append_left {α : Type} (dflt : α) :
    (a b : List α) → (i : Nat) → i < a.length → (a ++ b).getD i dflt = a.getD i dflt
  | [], _, _, hi => by simp at hi
  | x :: xs, b, 0, _ => by simp
  | x :: xs, b, i + 1, hi => by
      simp only [List.cons_append, List.getD_cons_succ]
      exact getD_append_left dflt xs b i (Nat.lt_of_succ_lt_succ hi)

theorem getD_append_right {α : Type} (dflt : α) :
    (a b : List α) → (i : Nat) → a.length ≤ i → (a ++ b).getD i dflt = b.getD (i - a.length) dflt
  | [], b, i, _ => by simp
  | x :: xs, b, 0, hi => by simp at hi
  | x :: xs, b, i + 1, hi => by
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact getD_append_right dflt xs b i (Nat.le_of_succ_le_succ hi)

theorem getD_polyMul_append_right : (p q1 q2 : List Nat) → (t : Nat) → t < q1.length →
    (polyMul p (q1 ++ q2)).getD t 0 = (polyMul p q1).getD t 0
  | [], _, _, _, _ => by simp [polyMul]
  | x :: xs, q1, q2, 0, ht => by
      simp only [polyMul, getD_polyAdd, getD_polyScale, List.getD_cons_zero]
      rw [getD_append_left 0 q1 q2 0 ht]
  | x :: xs, q1, q2, t + 1, ht => by
      simp only [polyMul, getD_polyAdd, getD_polyScale, List.getD_cons_succ]
      rw [getD_append_left 0 q1 q2 (t + 1) ht]
      rw [getD_polyMul_append_right xs q1 q2 t (Nat.lt_of_succ_lt ht)]

theorem getD_polyMul_rev_middle : (u a : List Nat) → u.length = a.length → 1 ≤ u.length →
    (polyMul u a.reverse).getD (u.length - 1) 0 = dotNat u a
  | [], _, _, hu => by simp at hu
  | u0 :: us, [], heq, _ => by simp at heq
  | [u0], [a0], _, _ => by simp [polyMul, polyAdd, polyScale, dotNat]
  | u0 :: u1 :: us', a0 :: a1 :: as', heq, _ => by
      let us := u1 :: us'
      let as := a1 :: as'
      have hlen : us.length = as.length := by
        dsimp only [us, as]; simp only [List.length_cons] at heq ⊢; omega
      have hus1 : 1 ≤ us.length := by simp [us]
      have hrevLen : as.reverse.length = as.length := List.length_reverse
      have hfirst : (as.reverse ++ [a0]).getD (us'.length + 1) 0 = a0 := by
        have hidx : us'.length + 1 = as.length := by dsimp only [us] at hlen; simpa using hlen
        rw [hidx, getD_append_right 0 as.reverse [a0] as.length (by omega), hrevLen, Nat.sub_self]
        rfl
      have hrest : (polyMul us (as.reverse ++ [a0])).getD us'.length 0 = dotNat us as := by
        have hlt2 : us'.length < as.reverse.length := by
          rw [hrevLen]; dsimp only [us] at hlen; simp only [List.length_cons] at hlen; omega
        rw [getD_polyMul_append_right us as.reverse [a0] us'.length hlt2]
        have husIdx : us'.length = us.length - 1 := by simp [us]
        rw [husIdx]
        exact getD_polyMul_rev_middle us as hlen hus1
      have hhead : (polyMul (u0 :: us) (as.reverse ++ [a0])).getD (us'.length + 1) 0 =
          u0 * (as.reverse ++ [a0]).getD (us'.length + 1) 0 +
          (polyMul us (as.reverse ++ [a0])).getD us'.length 0 := by
        show (polyAdd (polyScale u0 (as.reverse ++ [a0])) (0 :: polyMul us (as.reverse ++ [a0]))).getD (us'.length + 1) 0 = _
        rw [getD_polyAdd, getD_polyScale, List.getD_cons_succ]
      rw [show (u0 :: u1 :: us').length - 1 = us'.length + 1 from rfl]
      rw [show (a0 :: a1 :: as').reverse = as.reverse ++ [a0] from List.reverse_cons]
      rw [hhead, hfirst, hrest]
      rfl

private theorem getD_zero_lt_of_mem (K : Nat) (hK : 1 ≤ K) :
    (q : List Nat) → (∀ y ∈ q, y < K) → (t : Nat) → q.getD t 0 < K
  | [], _, _ => by simp; omega
  | q0 :: _, hq, 0 => hq q0 (by simp)
  | _ :: qs, hq, t + 1 => getD_zero_lt_of_mem K hK qs (fun z hz => hq z (by simp [hz])) t

theorem polyMul_getD_lt (K : Nat) (hK : 1 ≤ K) :
    (p q : List Nat) → (∀ x ∈ p, x < K) → (∀ y ∈ q, y < K) →
    (t : Nat) → (polyMul p q).getD t 0 < max 1 p.length * (K * K)
  | [], _, _, _, _ => by simp [polyMul]; exact Nat.mul_pos hK hK
  | x :: xs, q, hp, hq, t => by
      have hx : x < K := hp x (by simp)
      have hxs : ∀ z ∈ xs, z < K := fun z hz => hp z (by simp [hz])
      have hscale : (polyScale x q).getD t 0 < K * K := by
        rw [getD_polyScale]
        have hy : q.getD t 0 < K := getD_zero_lt_of_mem K hK q hq t
        calc x * q.getD t 0 ≤ (K - 1) * (K - 1) :=
              Nat.mul_le_mul (Nat.le_pred_of_lt hx) (Nat.le_pred_of_lt hy)
          _ < K * K := by
              have hk1 : (K - 1) ≤ K := Nat.sub_le K 1
              calc (K - 1) * (K - 1) ≤ (K - 1) * K := Nat.mul_le_mul_left _ hk1
                _ < K * K := (Nat.mul_lt_mul_right hK).mpr (by omega)
      simp only [polyMul, getD_polyAdd]
      cases xs with
      | nil =>
          simp only [polyMul, List.length_singleton, Nat.max_eq_right (Nat.le_refl 1), Nat.one_mul]
          cases t <;> simp <;> exact hscale
      | cons x1 xs' =>
          have ih := polyMul_getD_lt K hK (x1 :: xs') q hxs hq
          simp only [List.length_cons] at ih ⊢
          have htail : (0 :: polyMul (x1 :: xs') q).getD t 0 < (x1 :: xs').length * (K * K) := by
            cases t with
            | zero => simp only [List.getD_cons_zero]; exact Nat.mul_pos (by simp) (Nat.mul_pos hK hK)
            | succ k =>
                simp only [List.getD_cons_succ]
                have hk := ih k
                have hm : max 1 (xs'.length + 1) = (x1 :: xs').length := by
                  simp [Nat.max_eq_right]
                rwa [hm] at hk
          have hm2 : max 1 (xs'.length + 1 + 1) = 1 + (x1 :: xs').length := by
            simp [Nat.max_eq_right]; omega
          rw [hm2, Nat.add_mul, Nat.one_mul]
          exact Nat.add_lt_add hscale htail

theorem evalPoly_coeff (B : Nat) (hB : 0 < B) : (idx : Nat) → (p : List Nat) →
    (∀ d ∈ p, d < B) → (evalPoly B p / B ^ idx) % B = p.getD idx 0
  | 0, [], _ => by simp [evalPoly, Nat.zero_mod]
  | 0, x :: xs, hb => by
      have hx : x < B := hb x (by simp)
      simp only [evalPoly, Nat.pow_zero, Nat.div_one, List.getD_cons_zero]
      rw [Nat.add_comm x (B * evalPoly B xs), Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt hx
  | idx + 1, [], _ => by simp [evalPoly, Nat.zero_div, Nat.zero_mod]
  | idx + 1, x :: xs, hb => by
      have hx : x < B := hb x (by simp)
      simp only [evalPoly, Nat.pow_succ, List.getD_cons_succ]
      rw [Nat.mul_comm (B ^ idx) B, ← Nat.div_div_eq_div_mul]
      have hdiv1 : (x + B * evalPoly B xs) / B = evalPoly B xs := by
        rw [Nat.add_comm x (B * evalPoly B xs), Nat.mul_add_div hB (evalPoly B xs) x, Nat.div_eq_of_lt hx, Nat.add_zero]
      rw [hdiv1]
      exact evalPoly_coeff B hB idx xs (fun z hz => hb z (by simp [hz]))

private theorem mem_exists_getD : (l : List Nat) → {c : Nat} → c ∈ l → ∃ t, l.getD t 0 = c
  | [], _, h => by cases h
  | _ :: _, _, .head _ => ⟨0, rfl⟩
  | _ :: xs, _, .tail _ h => let ⟨t, ht⟩ := mem_exists_getD xs h; ⟨t + 1, ht⟩

/-- **Theorem 7 (`kronecker_packed_middle_coeff_eq_dotNat`):**
    Exact base-`B` Kronecker product identity: when `u.length = m ≥ 1`, `a.length = m`,
    all entries `< K`, and `m * K * K ≤ B`, the `(m - 1)`-th radix-`B` digit of
    `packFwd B u * packRev B a` equals `dotNat u a`. -/
theorem kronecker_packed_middle_coeff_eq_dotNat (B m K : Nat) (u a : List Nat)
    (hm : 1 ≤ m) (hK : 1 ≤ K)
    (huLen : u.length = m) (haLen : a.length = m)
    (huBound : ∀ x ∈ u, x < K) (haBound : ∀ y ∈ a, y < K)
    (hBase : m * K * K ≤ B) :
    ((packFwd B u * packRev B a) / (B ^ (m - 1))) % B = dotNat u a := by
  have haRevBound : ∀ y ∈ a.reverse, y < K := fun y hy => haBound y (List.mem_reverse.mp hy)
  have hProdBound : ∀ c ∈ polyMul u a.reverse, c < B := by
    intro c hc
    obtain ⟨t, ht'⟩ := mem_exists_getD (polyMul u a.reverse) hc
    have hlt := polyMul_getD_lt K hK u a.reverse huBound haRevBound t
    have hmEq : max 1 u.length = m := by rw [huLen]; exact Nat.max_eq_right hm
    rw [hmEq, ht'] at hlt
    have hle : m * (K * K) ≤ B := by
      have hmAssoc : m * (K * K) = m * K * K := (Nat.mul_assoc m K K).symm
      rw [hmAssoc]; exact hBase
    omega
  have hB : 0 < B := by
    have hpos := Nat.mul_pos (Nat.mul_pos hm hK) hK
    omega
  unfold packFwd packRev
  rw [← evalPoly_polyMul B u a.reverse]
  rw [evalPoly_coeff B hB (m - 1) (polyMul u a.reverse) hProdBound]
  have heqLen : u.length = a.length := by rw [huLen, haLen]
  have hu1 : 1 ≤ u.length := by rw [huLen]; exact hm
  rw [← huLen]
  exact getD_polyMul_rev_middle u a heqLen hu1

theorem packFwd_unpackFwd (B : Nat) (hB : 0 < B) : (m P : Nat) →
    P < B ^ m → packFwd B (unpackFwd B m P) = P
  | 0, P, hP => by simp [Nat.pow_zero] at hP; simp [packFwd, evalPoly, unpackFwd, hP]
  | m + 1, P, hP => by
      simp only [unpackFwd, packFwd, evalPoly]
      have hdivLt : P / B < B ^ m := by
        rw [Nat.pow_succ] at hP
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm B (B ^ m)])
      have ih := packFwd_unpackFwd B hB m (P / B) hdivLt
      simp only [packFwd] at ih
      rw [ih, Nat.add_comm (P % B), Nat.div_add_mod]

theorem unpackFwd_length (B : Nat) : (m P : Nat) → (unpackFwd B m P).length = m
  | 0, _ => rfl
  | m + 1, P => by simp [unpackFwd, unpackFwd_length B m (P / B)]

/-! ## Part 3: Chunked Kronecker & Cholesky Validators (`16–128+` DOFs) -/

def flattenNatChunks : List (List Nat) → List Nat
  | [] => []
  | c :: cs => c ++ flattenNatChunks cs

def natChunksLen : List (List Nat) → Nat
  | [] => 0
  | c :: cs => c.length + natChunksLen cs

theorem flattenNatChunks_length : (cs : List (List Nat)) →
    (flattenNatChunks cs).length = natChunksLen cs
  | [] => rfl
  | c :: cs => by simp [flattenNatChunks, natChunksLen, List.length_append, flattenNatChunks_length cs]

def natPow : Nat → Nat → Nat
  | _, 0 => 1
  | b, e + 1 => b * natPow b e

theorem natPow_eq_pow (b : Nat) : (e : Nat) → natPow b e = b ^ e
  | 0 => rfl
  | e + 1 => by simp [natPow, natPow_eq_pow b e, Nat.pow_succ, Nat.mul_comm]

def absDiffCentered (d M : Nat) : Nat :=
  if M ≤ d then d - M else M - d

def foldSumUnpack (B : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, P => (P % B) + foldSumUnpack B m (P / B)

def foldAbsUnpack (B M : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, P => absDiffCentered (P % B) M + foldAbsUnpack B M m (P / B)

def scanPackedRow (B M : Nat) : Nat → Nat → Nat × Nat × Nat × Bool
  | 0, P => (P, 0, 0, true)
  | m + 1, P =>
      let d := P % B
      let res := scanPackedRow B M m (P / B)
      (res.1, d + res.2.1, absDiffCentered d M + res.2.2.1, decide (d < 2 * M) && res.2.2.2)

theorem scanPackedRow_correct (B M : Nat) (hB : 0 < B) :
    (m P : Nat) →
    let res := scanPackedRow B M m P
    (res.1 = 0 → P < B ^ m) ∧
    (res.2.2.2 = true → ∀ d ∈ unpackFwd B m P, d < 2 * M)
  | 0, P => by
      simp only [scanPackedRow, unpackFwd, Nat.pow_zero]
      constructor
      · intro h; omega
      · intro _ d hd; cases hd
  | m + 1, P => by
      simp only [scanPackedRow, unpackFwd, Bool.and_eq_true, decide_eq_true_eq]
      have ih := scanPackedRow_correct B M hB m (P / B)
      constructor
      · intro hrem
        have hdiv : P / B < B ^ m := ih.1 hrem
        have hmod : P % B < B := Nat.mod_lt P hB
        have hdecomp : P = B * (P / B) + P % B := (Nat.div_add_mod P B).symm
        have hstep : B * (P / B) + P % B < B * (B ^ m) := by
          have : B * (P / B) + B ≤ B * B ^ m := by
            have := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hdiv)
            rwa [Nat.mul_succ] at this
          omega
        rw [Nat.pow_succ, Nat.mul_comm (B ^ m) B]
        omega
      · intro ⟨hd0, hrest⟩ d hd
        cases hd with
        | head => exact hd0
        | tail _ hmem => exact ih.2 hrest d hmem

theorem scanPackedRow_sums (B M : Nat) : (m P : Nat) →
    (scanPackedRow B M m P).2.1 = foldSumUnpack B m P ∧
    (scanPackedRow B M m P).2.2.1 = foldAbsUnpack B M m P
  | 0, _ => ⟨rfl, rfl⟩
  | m + 1, P => by
      simp only [scanPackedRow, foldSumUnpack, foldAbsUnpack]
      have ih := scanPackedRow_sums B M m (P / B)
      exact ⟨by rw [ih.1], by rw [ih.2]⟩

def zipAddNat : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zipAddNat xs ys

def rowAbsList (B M : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | m + 1, P => absDiffCentered (P % B) M :: rowAbsList B M m (P / B)

def colAbsChunk (B M n : Nat) : List Nat → List Nat
  | [] => []
  | P :: Ps => zipAddNat (rowAbsList B M n P) (colAbsChunk B M n Ps)

def colAbsChunks (B M n : Nat) : List (List Nat) → List Nat
  | [] => []
  | c :: cs => zipAddNat (colAbsChunk B M n c) (colAbsChunks B M n cs)

def checkPackedChunkRows (B M n rowLim : Nat) : List Nat → Bool
  | [] => true
  | P :: Ps =>
      let res := scanPackedRow B M n P
      (res.1 == 0) && res.2.2.2 && decide (res.2.2.1 ≤ rowLim) &&
      checkPackedChunkRows B M n rowLim Ps

def checkPackedChunks (B M n rowLim : Nat) : List (List Nat) → Bool
  | [] => true
  | c :: cs => checkPackedChunkRows B M n rowLim c && checkPackedChunks B M n rowLim cs

structure KroneckerBezoutCert where
  label         : String
  n             : Nat
  slotBitsW     : Nat
  scaleBitsS    : Nat
  offsetM       : Nat
  uPackedChunks : List (List Nat)
  aPackedChunks : List (List Nat)
  uInf          : Nat
  uOne          : Nat
  rFrobBound    : Nat

def KroneckerBezoutCert.baseB (C : KroneckerBezoutCert) : Nat :=
  2 ^ C.slotBitsW

def KroneckerBezoutCert.scale (C : KroneckerBezoutCert) : Nat :=
  2 ^ C.scaleBitsS

def KroneckerBezoutCert.matU (C : KroneckerBezoutCert) (i k : Fin C.n) : Int :=
  let P := (flattenNatChunks C.uPackedChunks).getD i.val 0
  let d := (unpackFwd C.baseB C.n P).getD k.val 0
  Int.ofNat d - Int.ofNat C.offsetM

def KroneckerBezoutCert.matA (C : KroneckerBezoutCert) (k j : Fin C.n) : Int :=
  let Q := (flattenNatChunks C.aPackedChunks).getD j.val 0
  let d := (unpackFwd C.baseB C.n Q).reverse.getD k.val 0
  Int.ofNat d - Int.ofNat C.offsetM

def KroneckerBezoutCert.checkMeta (C : KroneckerBezoutCert) : Bool :=
  let B := C.baseB
  let M := C.offsetM
  let colU := colAbsChunks B M C.n C.uPackedChunks
  decide (1 ≤ C.n) &&
  decide (C.slotBitsW ≤ 128) &&
  decide (C.scaleBitsS ≤ 128) &&
  decide (1 ≤ M) &&
  decide (C.n * (2 * M) * (2 * M) ≤ B) &&
  decide (natChunksLen C.uPackedChunks == C.n) &&
  decide (natChunksLen C.aPackedChunks == C.n) &&
  checkPackedChunks B M C.n C.uInf C.uPackedChunks &&
  checkPackedChunks B M C.n (C.n * (2 * M)) C.aPackedChunks &&
  decide (colU.length == C.n) &&
  colU.all (fun s => decide (s ≤ C.uOne)) &&
  decide (C.rFrobBound < C.scale)

def absDiffNat (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

def rowFrobSqChunk (divK B sc nM2 M n uP uSum i : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | j, aP :: aPs =>
      let aSum := foldSumUnpack B n aP
      let kdot := ((uP * aP) / divK) % B
      let pos := kdot + nM2
      let neg := M * (uSum + aSum)
      let r := if i == j then absDiffNat (sc + neg) pos else absDiffNat pos neg
      r * r + rowFrobSqChunk divK B sc nM2 M n uP uSum i (j + 1) aPs

def rowFrobSqAllChunks (divK B sc nM2 M n uP uSum i : Nat) : Nat → List (List Nat) → Nat
  | _, [] => 0
  | jBase, ac :: acs =>
      rowFrobSqChunk divK B sc nM2 M n uP uSum i jBase ac +
      rowFrobSqAllChunks divK B sc nM2 M n uP uSum i (jBase + ac.length) acs

def batchFrobSqRows (divK B sc nM2 M n : Nat) (aChunks : List (List Nat)) :
    Nat → List Nat → Nat
  | _, [] => 0
  | i, uP :: uPs =>
      let uSum := foldSumUnpack B n uP
      rowFrobSqAllChunks divK B sc nM2 M n uP uSum i 0 aChunks +
      batchFrobSqRows divK B sc nM2 M n aChunks (i + 1) uPs

def totalFrobSqGo (divK B sc nM2 M n : Nat) (aChunks : List (List Nat)) :
    Nat → List (List Nat) → Nat
  | _, [] => 0
  | iBase, uc :: ucs =>
      batchFrobSqRows divK B sc nM2 M n aChunks iBase uc +
      totalFrobSqGo divK B sc nM2 M n aChunks (iBase + uc.length) ucs

def totalFrobSqChunks (C : KroneckerBezoutCert) : Nat :=
  let B := C.baseB
  let divK := natPow B (C.n - 1)
  totalFrobSqGo divK B C.scale (C.n * C.offsetM * C.offsetM) C.offsetM C.n
    C.aPackedChunks 0 C.uPackedChunks

theorem absDiffCentered_eq_abs (d M : Nat) :
    (Int.ofNat d - Int.ofNat M).natAbs = absDiffCentered d M := by
  unfold absDiffCentered
  by_cases h : M ≤ d <;> simp [h] <;> omega

theorem int_ofNat_sub_abs (a b : Nat) :
    (Int.ofNat a - Int.ofNat b).natAbs = absDiffNat a b := by
  unfold absDiffNat
  by_cases h : a ≤ b <;> simp [h] <;> omega

theorem foldSumUnpack_eq (B : Nat) : (m P : Nat) →
    foldSumUnpack B m P = finSumNat m (fun k : Fin m => (unpackFwd B m P).getD k.val 0)
  | 0, _ => rfl
  | m + 1, P => by
      simp only [foldSumUnpack, unpackFwd, finSumNat, List.getD_cons_zero]
      rw [foldSumUnpack_eq B m (P / B)]
      rfl

theorem foldAbsUnpack_eq (B M : Nat) : (m P : Nat) →
    foldAbsUnpack B M m P =
    finSumNat m (fun k : Fin m => absDiffCentered ((unpackFwd B m P).getD k.val 0) M)
  | 0, _ => rfl
  | m + 1, P => by
      simp only [foldAbsUnpack, unpackFwd, finSumNat, List.getD_cons_zero]
      rw [foldAbsUnpack_eq B M m (P / B)]
      rfl

theorem zipAddNat_getD : (xs ys : List Nat) → (k : Nat) →
    (zipAddNat xs ys).getD k 0 = xs.getD k 0 + ys.getD k 0
  | [], [], _ => by simp [zipAddNat]
  | [], y :: ys, 0 => by simp [zipAddNat]
  | [], y :: ys, k + 1 => by simp [zipAddNat]
  | x :: xs, [], 0 => by simp [zipAddNat]
  | x :: xs, [], k + 1 => by simp [zipAddNat]
  | x :: xs, y :: ys, 0 => by simp [zipAddNat]
  | x :: xs, y :: ys, k + 1 => by simp [zipAddNat]; exact zipAddNat_getD xs ys k

theorem rowAbsList_getD (B M : Nat) : (m P k : Nat) → k < m →
    (rowAbsList B M m P).getD k 0 = absDiffCentered ((unpackFwd B m P).getD k 0) M
  | 0, _, _, hk => by simp at hk
  | m + 1, P, 0, _ => by simp [rowAbsList, unpackFwd]
  | m + 1, P, k + 1, hk => by
      simp only [rowAbsList, unpackFwd, List.getD_cons_succ]
      exact rowAbsList_getD B M m (P / B) k (Nat.lt_of_succ_lt_succ hk)

def flatColAbsSum (B M n : Nat) (k : Nat) : List Nat → Nat
  | [] => 0
  | P :: Ps => absDiffCentered ((unpackFwd B n P).getD k 0) M + flatColAbsSum B M n k Ps

theorem flatColAbsSum_append (B M n k : Nat) : (xs ys : List Nat) →
    flatColAbsSum B M n k (xs ++ ys) = flatColAbsSum B M n k xs + flatColAbsSum B M n k ys
  | [], _ => by simp [flatColAbsSum]
  | P :: Ps, ys => by simp [flatColAbsSum, flatColAbsSum_append B M n k Ps ys, Nat.add_assoc]

theorem colAbsChunk_eq_flat (B M n k : Nat) (hk : k < n) : (cs : List Nat) →
    (colAbsChunk B M n cs).getD k 0 = flatColAbsSum B M n k cs
  | [] => by simp [colAbsChunk, flatColAbsSum]
  | P :: Ps => by
      simp only [colAbsChunk, zipAddNat_getD, flatColAbsSum]
      rw [rowAbsList_getD B M n P k hk, colAbsChunk_eq_flat B M n k hk Ps]

theorem colAbsChunks_eq_flat (B M n k : Nat) (hk : k < n) : (chunks : List (List Nat)) →
    (colAbsChunks B M n chunks).getD k 0 = flatColAbsSum B M n k (flattenNatChunks chunks)
  | [] => by simp [colAbsChunks, flattenNatChunks, flatColAbsSum]
  | c :: cs => by
      simp only [colAbsChunks, zipAddNat_getD, flattenNatChunks, flatColAbsSum_append]
      rw [colAbsChunk_eq_flat B M n k hk c, colAbsChunks_eq_flat B M n k hk cs]

theorem list_all_getD {α : Type} (p : α → Bool) (xs : List α) (dflt : α)
    (hall : xs.all p = true) (idx : Nat) (hidx : idx < xs.length) :
    p (xs.getD idx dflt) = true := by
  induction xs generalizing idx with
  | nil => simp at hidx
  | cons x rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      cases idx with
      | zero => simpa using hall.1
      | succ k => exact ih hall.2 k (Nat.lt_of_succ_lt_succ hidx)

theorem getD_mem_of_lt {α : Type} (dflt : α) (xs : List α) (i : Nat) (hi : i < xs.length) :
    xs.getD i dflt ∈ xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
      cases i with
      | zero => simp
      | succ k => exact List.mem_cons_of_mem x (ih k (Nat.lt_of_succ_lt_succ hi))

theorem checkPackedChunkRows_mem (B M n rowLim : Nat) (cs : List Nat) (P : Nat)
    (hchk : checkPackedChunkRows B M n rowLim cs = true) (hmem : P ∈ cs) :
    let res := scanPackedRow B M n P
    res.1 = 0 ∧ res.2.2.2 = true ∧ res.2.2.1 ≤ rowLim := by
  induction cs with
  | nil => cases hmem
  | cons x xs ih =>
      simp only [checkPackedChunkRows, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      cases hmem with
      | head => exact ⟨hchk.1.1.1, hchk.1.1.2, hchk.1.2⟩
      | tail _ htl => exact ih hchk.2 htl

theorem checkPackedChunks_mem (B M n rowLim : Nat) (chunks : List (List Nat)) (P : Nat)
    (hchk : checkPackedChunks B M n rowLim chunks = true)
    (hmem : P ∈ flattenNatChunks chunks) :
    let res := scanPackedRow B M n P
    res.1 = 0 ∧ res.2.2.2 = true ∧ res.2.2.1 ≤ rowLim := by
  induction chunks with
  | nil => cases hmem
  | cons c cs ih =>
      simp only [checkPackedChunks, Bool.and_eq_true] at hchk
      simp only [flattenNatChunks, List.mem_append] at hmem
      cases hmem with
      | inl hc => exact checkPackedChunkRows_mem B M n rowLim c P hchk.1 hc
      | inr hcs => exact ih hchk.2 hcs

def flatNatSumIdx (f : Nat → Nat → Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | i, x :: xs => f i x + flatNatSumIdx f (i + 1) xs

theorem flatNatSumIdx_append (f : Nat → Nat → Nat) : (i : Nat) → (xs ys : List Nat) →
    flatNatSumIdx f i (xs ++ ys) = flatNatSumIdx f i xs + flatNatSumIdx f (i + xs.length) ys
  | i, [], ys => by simp [flatNatSumIdx]
  | i, x :: xs, ys => by
      simp only [List.cons_append, List.length_cons, flatNatSumIdx]
      rw [flatNatSumIdx_append f (i + 1) xs ys]
      have heq : i + (xs.length + 1) = i + 1 + xs.length := by omega
      rw [heq]; omega

theorem flatNatSumIdx_eq_finSumNat (f : Nat → Nat → Nat) (xs : List Nat) :
    (m shift : Nat) → xs.length = m →
    flatNatSumIdx f shift xs =
    finSumNat m (fun k : Fin m => f (shift + k.val) (xs.getD k.val 0))
  | 0, shift, hlen => by
      cases xs with
      | nil => simp [flatNatSumIdx, finSumNat]
      | cons => simp at hlen
  | m + 1, shift, hlen => by
      cases xs with
      | nil => simp at hlen
      | cons x rest =>
          simp only [List.length_cons] at hlen
          simp only [flatNatSumIdx, finSumNat, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
          have ih := flatNatSumIdx_eq_finSumNat f rest m (shift + 1) (by omega)
          rw [ih]
          congr 1; congr 1; funext k
          have heq : shift + 1 + k.val = shift + (k.val + 1) := by omega
          rw [heq]

private theorem flatColAbsSum_eq_flatIdx (B M n k : Nat) : (s : Nat) → (xs : List Nat) →
    flatColAbsSum B M n k xs =
    flatNatSumIdx (fun _ P => absDiffCentered ((unpackFwd B n P).getD k 0) M) s xs
  | _, [] => rfl
  | s, P :: Ps => by
      simp only [flatColAbsSum, flatNatSumIdx]
      rw [flatColAbsSum_eq_flatIdx B M n k (s + 1) Ps]

theorem flatColAbsSum_eq_finSumNat (B M n : Nat) (k : Nat) (xs : List Nat) (hlen : xs.length = n) :
    flatColAbsSum B M n k xs =
    finSumNat n (fun i : Fin n => absDiffCentered ((unpackFwd B n (xs.getD i.val 0)).getD k 0) M) := by
  rw [flatColAbsSum_eq_flatIdx B M n k 0 xs, flatNatSumIdx_eq_finSumNat _ xs n 0 hlen]

private theorem finSumNat_getD_eq_sum : (l : List Nat) →
    finSumNat l.length (fun k : Fin l.length => l.getD k.val 0) = l.sum
  | [] => rfl
  | x :: rest => by
      simp only [List.length_cons, finSumNat, List.getD_cons_zero, List.getD_cons_succ, List.sum_cons]
      rw [finSumNat_getD_eq_sum rest]

theorem list_sum_reverse_eq (n : Nat) (xs : List Nat) (h : xs.length = n) :
    finSumNat n (fun k : Fin n => xs.reverse.getD k.val 0) =
    finSumNat n (fun k : Fin n => xs.getD k.val 0) := by
  subst h
  have h1 : finSumNat xs.length (fun k : Fin xs.length => xs.reverse.getD k.val 0) = xs.reverse.sum := by
    have hr := finSumNat_getD_eq_sum xs.reverse
    have heq : xs.reverse.length = xs.length := List.length_reverse
    revert hr
    rw [heq]; intro hr; exact hr
  rw [h1, finSumNat_getD_eq_sum xs, List.sum_reverse]

theorem dotNat_eq_finSumNat (n : Nat) (u a : List Nat) (hu : u.length = n) (ha : a.length = n) :
    dotNat u a = finSumNat n (fun k : Fin n => u.getD k.val 0 * a.getD k.val 0) := by
  induction n generalizing u a with
  | zero =>
      cases u <;> cases a <;> simp at hu ha <;> rfl
  | succ m ih =>
      cases u with
      | nil => simp at hu
      | cons u0 us =>
          cases a with
          | nil => simp at ha
          | cons a0 as =>
              simp only [List.length_cons] at hu ha
              simp only [dotNat, finSumNat, List.getD_cons_zero, List.getD_cons_succ]
              rw [ih us as (by omega) (by omega)]

private theorem finSum_const_ofNat (c : Nat) : (n : Nat) →
    finSum n (fun _ : Fin n => Int.ofNat c) = Int.ofNat (n * c)
  | 0 => by simp [finSum]
  | m + 1 => by
      simp only [finSum, finSum_const_ofNat c m, Nat.succ_mul, ofNat_add]
      omega

theorem int_centered_dot_identity (n M : Nat) (u a : List Nat)
    (hu : u.length = n) (ha : a.length = n) :
    finSum n (fun k : Fin n =>
      (Int.ofNat (u.getD k.val 0) - Int.ofNat M) *
      (Int.ofNat (a.getD k.val 0) - Int.ofNat M)) =
    Int.ofNat (dotNat u a + n * M * M) -
    Int.ofNat (M * (finSumNat n (fun k : Fin n => u.getD k.val 0) +
                    finSumNat n (fun k : Fin n => a.getD k.val 0))) := by
  have hfn : (fun k : Fin n =>
      (Int.ofNat (u.getD k.val 0) - Int.ofNat M) *
      (Int.ofNat (a.getD k.val 0) - Int.ofNat M)) =
      (fun k : Fin n =>
        (Int.ofNat (u.getD k.val 0 * a.getD k.val 0) + Int.ofNat (M * M)) -
        Int.ofNat M * (Int.ofNat (u.getD k.val 0) + Int.ofNat (a.getD k.val 0))) := by
    funext k; push_cast; grind
  rw [hfn, finSum_sub, finSum_add, ← intOfNat_finSumNat]
  have hlin : finSum n (fun k : Fin n => Int.ofNat M * (Int.ofNat (u.getD k.val 0) + Int.ofNat (a.getD k.val 0))) =
      Int.ofNat M * (Int.ofNat (finSumNat n fun k : Fin n => u.getD k.val 0) +
                     Int.ofNat (finSumNat n fun k : Fin n => a.getD k.val 0)) := by
    rw [finSum_mul_left, finSum_add, ← intOfNat_finSumNat, ← intOfNat_finSumNat]
  rw [finSum_const_ofNat (M * M) n, hlin, dotNat_eq_finSumNat n u a hu ha]
  simp only [Int.ofNat_eq_natCast]
  grind

theorem nat_abs_residual_eq (sc pos neg : Nat) (isDiag : Bool) :
    (if isDiag then Int.ofNat sc - (Int.ofNat pos - Int.ofNat neg)
               else -(Int.ofNat pos - Int.ofNat neg)).natAbs =
    if isDiag then absDiffNat (sc + neg) pos else absDiffNat pos neg := by
  cases isDiag with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : -(Int.ofNat pos - Int.ofNat neg) = Int.ofNat neg - Int.ofNat pos := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [h1, int_ofNat_sub_abs]
      unfold absDiffNat
      by_cases ha : neg ≤ pos <;> by_cases hb : pos ≤ neg <;> simp [ha, hb] <;> omega
  | true =>
      simp only [↓reduceIte]
      have h1 : Int.ofNat sc - (Int.ofNat pos - Int.ofNat neg) =
          Int.ofNat (sc + neg) - Int.ofNat pos := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [h1, int_ofNat_sub_abs]

theorem rowFrobSqChunk_eq_flat (divK B sc nM2 M n uP uSum i : Nat) :
    (j : Nat) → (ac : List Nat) →
    rowFrobSqChunk divK B sc nM2 M n uP uSum i j ac =
    flatNatSumIdx (fun jIdx aP =>
      let aSum := foldSumUnpack B n aP
      let kdot := ((uP * aP) / divK) % B
      let pos := kdot + nM2
      let neg := M * (uSum + aSum)
      let r := if i == jIdx then absDiffNat (sc + neg) pos else absDiffNat pos neg
      r * r) j ac
  | _, [] => rfl
  | j, aP :: aPs => by
      simp only [rowFrobSqChunk, flatNatSumIdx]
      rw [rowFrobSqChunk_eq_flat divK B sc nM2 M n uP uSum i (j + 1) aPs]

theorem rowFrobSqAllChunks_eq_flat (divK B sc nM2 M n uP uSum i : Nat) :
    (jBase : Nat) → (acs : List (List Nat)) →
    rowFrobSqAllChunks divK B sc nM2 M n uP uSum i jBase acs =
    flatNatSumIdx (fun jIdx aP =>
      let aSum := foldSumUnpack B n aP
      let kdot := ((uP * aP) / divK) % B
      let pos := kdot + nM2
      let neg := M * (uSum + aSum)
      let r := if i == jIdx then absDiffNat (sc + neg) pos else absDiffNat pos neg
      r * r) jBase (flattenNatChunks acs)
  | _, [] => rfl
  | jBase, ac :: acs => by
      simp only [rowFrobSqAllChunks, flattenNatChunks, flatNatSumIdx_append]
      rw [rowFrobSqChunk_eq_flat, rowFrobSqAllChunks_eq_flat divK B sc nM2 M n uP uSum i (jBase + ac.length) acs]

theorem batchFrobSqRows_eq_flat (divK B sc nM2 M n : Nat) (aChunks : List (List Nat)) :
    (i : Nat) → (uc : List Nat) →
    batchFrobSqRows divK B sc nM2 M n aChunks i uc =
    flatNatSumIdx (fun iIdx uP =>
      let uSum := foldSumUnpack B n uP
      rowFrobSqAllChunks divK B sc nM2 M n uP uSum iIdx 0 aChunks) i uc
  | _, [] => rfl
  | i, uP :: uPs => by
      simp only [batchFrobSqRows, flatNatSumIdx]
      rw [batchFrobSqRows_eq_flat divK B sc nM2 M n aChunks (i + 1) uPs]

theorem totalFrobSqGo_eq_flat (divK B sc nM2 M n : Nat) (aChunks : List (List Nat)) :
    (iBase : Nat) → (ucs : List (List Nat)) →
    totalFrobSqGo divK B sc nM2 M n aChunks iBase ucs =
    flatNatSumIdx (fun iIdx uP =>
      let uSum := foldSumUnpack B n uP
      rowFrobSqAllChunks divK B sc nM2 M n uP uSum iIdx 0 aChunks) iBase (flattenNatChunks ucs)
  | _, [] => rfl
  | iBase, uc :: ucs => by
      simp only [totalFrobSqGo, flattenNatChunks, flatNatSumIdx_append]
      rw [batchFrobSqRows_eq_flat, totalFrobSqGo_eq_flat divK B sc nM2 M n aChunks (iBase + uc.length) ucs]

/-- **Theorem 8 (`valid_kronecker_bezout_cert_sound`):**
    Soundness of chunked `KroneckerBezoutCert`: when metadata/norm checks pass and
    `totalFrobSqChunks C ≤ C.rFrobBound * C.rFrobBound`, the unpacked matrix `C.matA`
    satisfies the quantitative L² resolvent bound and injectivity `(ker A = {0})`. -/
theorem valid_kronecker_bezout_cert_sound (C : KroneckerBezoutCert)
    (hMeta : C.checkMeta = true)
    (hFrob : totalFrobSqChunks C ≤ C.rFrobBound * C.rFrobBound) :
    ∀ x : Fin C.n → Int,
      (C.scale - C.rFrobBound) * (C.scale - C.rFrobBound) * l2Sq C.n x ≤
      (C.uInf * C.uOne) * l2Sq C.n (matVec C.n C.matA x) ∧
      (matVec C.n C.matA x = (fun _ => 0) → ∀ i : Fin C.n, x i = 0) := by
  unfold KroneckerBezoutCert.checkMeta at hMeta
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMeta
  rcases hMeta with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, _⟩, _⟩, hM1⟩, hBase⟩, huLen⟩, haLen⟩, huChk⟩, haChk⟩, hcolLen⟩, hcolAll⟩, hrLt⟩
  have hUflatLen : (flattenNatChunks C.uPackedChunks).length = C.n := by
    rw [flattenNatChunks_length]; exact huLen
  have hAflatLen : (flattenNatChunks C.aPackedChunks).length = C.n := by
    rw [flattenNatChunks_length]; exact haLen
  have hBpos : 0 < C.baseB := by
    have hKpos : 0 < C.n * (2 * C.offsetM) * (2 * C.offsetM) :=
      Nat.mul_pos (Nat.mul_pos hn1 (by omega)) (by omega)
    omega
  have hUrow : ∀ i : Fin C.n, rowSumAbs C.n C.matU i ≤ C.uInf := by
    intro i
    let P := (flattenNatChunks C.uPackedChunks).getD i.val 0
    have hmem : P ∈ flattenNatChunks C.uPackedChunks :=
      getD_mem_of_lt 0 _ i.val (by rw [hUflatLen]; exact i.isLt)
    have hPchk := checkPackedChunks_mem C.baseB C.offsetM C.n C.uInf C.uPackedChunks P huChk hmem
    have hrowEq : rowSumAbs C.n C.matU i = foldAbsUnpack C.baseB C.offsetM C.n P := by
      unfold rowSumAbs KroneckerBezoutCert.matU
      rw [foldAbsUnpack_eq]
      congr 1; funext k; exact absDiffCentered_eq_abs _ _
    rw [hrowEq, ← (scanPackedRow_sums C.baseB C.offsetM C.n P).2]
    exact hPchk.2.2
  have hUcol : ∀ k : Fin C.n, colSumAbs C.n C.matU k ≤ C.uOne := by
    intro k
    have hcolEq : colSumAbs C.n C.matU k = (colAbsChunks C.baseB C.offsetM C.n C.uPackedChunks).getD k.val 0 := by
      rw [colAbsChunks_eq_flat C.baseB C.offsetM C.n k.val k.isLt]
      rw [flatColAbsSum_eq_finSumNat C.baseB C.offsetM C.n k.val _ hUflatLen]
      unfold colSumAbs KroneckerBezoutCert.matU
      congr 1; funext i; exact absDiffCentered_eq_abs _ _
    rw [hcolEq]
    have hkAll := list_all_getD (fun s => decide (s ≤ C.uOne))
      (colAbsChunks C.baseB C.offsetM C.n C.uPackedChunks) 0 hcolAll k.val (by rw [hcolLen]; exact k.isLt)
    simpa [decide_eq_true_eq] using hkAll
  have hUSq : ∀ v : Fin C.n → Int, l2Sq C.n (matVec C.n C.matU v) ≤ (C.uInf * C.uOne) * l2Sq C.n v :=
    fun v => schur_matrix_l2_sq_bound C.n C.matU C.uInf C.uOne hUrow hUcol v
  let R : Fin C.n → Fin C.n → Int := fun i j =>
    (if i = j then Int.ofNat C.scale else 0) - matMul C.n C.matU C.matA i j
  have hFrobEq : frobSq C.n R = totalFrobSqChunks C := by
    unfold totalFrobSqChunks
    rw [totalFrobSqGo_eq_flat, natPow_eq_pow]
    rw [flatNatSumIdx_eq_finSumNat _ _ C.n 0 hUflatLen]
    unfold frobSq
    congr 1; funext i
    simp only [Nat.zero_add]
    rw [rowFrobSqAllChunks_eq_flat, flatNatSumIdx_eq_finSumNat _ _ C.n 0 hAflatLen]
    congr 1; funext j
    simp only [Nat.zero_add]
    let P := (flattenNatChunks C.uPackedChunks).getD i.val 0
    let Q := (flattenNatChunks C.aPackedChunks).getD j.val 0
    have hPmem : P ∈ flattenNatChunks C.uPackedChunks := getD_mem_of_lt 0 _ i.val (by rw [hUflatLen]; exact i.isLt)
    have hQmem : Q ∈ flattenNatChunks C.aPackedChunks := getD_mem_of_lt 0 _ j.val (by rw [hAflatLen]; exact j.isLt)
    have hPchk := checkPackedChunks_mem C.baseB C.offsetM C.n C.uInf C.uPackedChunks P huChk hPmem
    have hQchk := checkPackedChunks_mem C.baseB C.offsetM C.n (C.n * (2 * C.offsetM)) C.aPackedChunks Q haChk hQmem
    have hPscan := scanPackedRow_correct C.baseB C.offsetM hBpos C.n P
    have hQscan := scanPackedRow_correct C.baseB C.offsetM hBpos C.n Q
    have hPlt : P < C.baseB ^ C.n := hPscan.1 hPchk.1
    have hQlt : Q < C.baseB ^ C.n := hQscan.1 hQchk.1
    let u := unpackFwd C.baseB C.n P
    let qUnp := unpackFwd C.baseB C.n Q
    let a := qUnp.reverse
    have huBd : ∀ d ∈ u, d < 2 * C.offsetM := hPscan.2 hPchk.2.1
    have hqBd : ∀ d ∈ qUnp, d < 2 * C.offsetM := hQscan.2 hQchk.2.1
    have haBd : ∀ d ∈ a, d < 2 * C.offsetM := fun d hd => hqBd d (List.mem_reverse.mp hd)
    have huLn : u.length = C.n := unpackFwd_length C.baseB C.n P
    have haLn : a.length = C.n := by rw [List.length_reverse, unpackFwd_length]
    have hPpack : packFwd C.baseB u = P := packFwd_unpackFwd C.baseB hBpos C.n P hPlt
    have hQpack : packRev C.baseB a = Q := by
      unfold packRev
      have hrr : a.reverse = qUnp := List.reverse_reverse qUnp
      rw [hrr]
      exact packFwd_unpackFwd C.baseB hBpos C.n Q hQlt
    have hkron := kronecker_packed_middle_coeff_eq_dotNat C.baseB C.n (2 * C.offsetM) u a
      hn1 (by omega) huLn haLn huBd haBd hBase
    rw [hPpack, hQpack] at hkron
    have hMulEq : matMul C.n C.matU C.matA i j =
        Int.ofNat (((P * Q) / C.baseB ^ (C.n - 1)) % C.baseB + C.n * C.offsetM * C.offsetM) -
        Int.ofNat (C.offsetM * (foldSumUnpack C.baseB C.n P + foldSumUnpack C.baseB C.n Q)) := by
      unfold matMul KroneckerBezoutCert.matU KroneckerBezoutCert.matA
      rw [int_centered_dot_identity C.n C.offsetM u a huLn haLn, hkron]
      have hus : finSumNat C.n (fun k : Fin C.n => u.getD k.val 0) = foldSumUnpack C.baseB C.n P :=
        (foldSumUnpack_eq C.baseB C.n P).symm
      have has : finSumNat C.n (fun k : Fin C.n => a.getD k.val 0) = foldSumUnpack C.baseB C.n Q := by
        rw [list_sum_reverse_eq C.n qUnp (unpackFwd_length C.baseB C.n Q)]
        exact (foldSumUnpack_eq C.baseB C.n Q).symm
      rw [hus, has]
    have hRabs : (R i j).natAbs =
        if i.val == j.val then
          absDiffNat (C.scale + C.offsetM * (foldSumUnpack C.baseB C.n P + foldSumUnpack C.baseB C.n Q))
                     (((P * Q) / C.baseB ^ (C.n - 1)) % C.baseB + C.n * C.offsetM * C.offsetM)
        else
          absDiffNat (((P * Q) / C.baseB ^ (C.n - 1)) % C.baseB + C.n * C.offsetM * C.offsetM)
                     (C.offsetM * (foldSumUnpack C.baseB C.n P + foldSumUnpack C.baseB C.n Q)) := by
      have hdiag : (i = j) ↔ ((i.val == j.val) = true) := by
        constructor
        · intro h; subst h; simp
        · intro h; exact Fin.ext (beq_iff_eq.mp h)
      have hnr := nat_abs_residual_eq C.scale
        (((P * Q) / C.baseB ^ (C.n - 1)) % C.baseB + C.n * C.offsetM * C.offsetM)
        (C.offsetM * (foldSumUnpack C.baseB C.n P + foldSumUnpack C.baseB C.n Q))
        (i.val == j.val)
      cases hbij : (i.val == j.val) with
      | true =>
          have hij : i = j := hdiag.mpr hbij
          have hRi : R i j = Int.ofNat C.scale - matMul C.n C.matU C.matA i j := by
            simp [R, hij]
          rw [hRi, hMulEq]; simpa [hbij] using hnr
      | false =>
          have hne : i ≠ j := fun h => by have := hdiag.mp h; simp [hbij] at this
          have hRi : R i j = -matMul C.n C.matU C.matA i j := by
            simp [R, hne]
          rw [hRi, hMulEq]; simpa [hbij] using hnr
    rw [hRabs]
  have hRSq : ∀ v : Fin C.n → Int, l2Sq C.n (matVec C.n R v) ≤ (C.rFrobBound * C.rFrobBound) * l2Sq C.n v := by
    intro v
    have hf := frobenius_matrix_l2_sq_bound C.n R v
    have hle : frobSq C.n R ≤ C.rFrobBound * C.rFrobBound := by rw [hFrobEq]; exact hFrob
    exact Nat.le_trans hf (Nat.mul_le_mul_right _ hle)
  exact dyadic_bezout_l2_resolvent_and_injective C.n C.scale C.rFrobBound (C.uInf * C.uOne)
    C.matU C.matA hrLt hRSq hUSq

/-! ## Part 4: Sharp Cholesky Spectral-Norm Certificate Struct & Soundness -/

def allFinBoolAux : (n k : Nat) → (Fin n → Bool) → Bool
  | _, 0, _ => true
  | n, k + 1, f =>
      if h : k < n then f ⟨k, h⟩ && allFinBoolAux n k f else false

def allFinBool (n : Nat) (f : Fin n → Bool) : Bool :=
  allFinBoolAux n n f

theorem allFinBoolAux_iff (n k : Nat) (hk : k ≤ n) (f : Fin n → Bool) :
    allFinBoolAux n k f = true ↔ ∀ i : Fin n, i.val < k → f i = true := by
  induction k with
  | zero =>
      simp only [allFinBoolAux]
      constructor
      · intro _ i hi; omega
      · intro _; trivial
  | succ m ih =>
      simp only [allFinBoolAux]
      have hlt : m < n := by omega
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true]
      rw [ih (by omega)]
      constructor
      · intro ⟨hm, hrest⟩ i hi
        by_cases he : i.val = m
        · have heq : i = ⟨m, hlt⟩ := Fin.ext he
          rwa [heq]
        · exact hrest i (by omega)
      · intro h
        exact ⟨h ⟨m, hlt⟩ (Nat.lt_succ_self m), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem allFinBool_iff (n : Nat) (f : Fin n → Bool) :
    allFinBool n f = true ↔ ∀ i : Fin n, f i = true := by
  unfold allFinBool
  rw [allFinBoolAux_iff n n (Nat.le_refl n) f]
  exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩

def matFromRows (n : Nat) (rows : List (List Int)) (i j : Fin n) : Int :=
  (rows.getD i.val []).getD j.val 0

structure CholeskySpectralCert where
  n        : Nat
  mu       : Nat
  deltaInf : Nat
  uRows    : List (List Int)
  cRows    : List (List Int)

def CholeskySpectralCert.isValid (C : CholeskySpectralCert) : Bool :=
  let U := matFromRows C.n C.uRows
  let L := matFromRows C.n C.cRows
  let Δ (a b : Fin C.n) : Int :=
    (if a = b then Int.ofNat (C.mu * C.mu) else 0) - finSum C.n (fun k => U k a * U k b + L k a * L k b)
  decide (C.uRows.length == C.n) &&
  decide (C.cRows.length == C.n) &&
  allFinBool C.n (fun i =>
    allFinBool C.n (fun j => decide (Δ i j == Δ j i)) &&
    decide (rowAbsInt C.n Δ i ≤ Int.ofNat C.deltaInf))

theorem valid_cholesky_cert_sound (C : CholeskySpectralCert) (hv : C.isValid = true) :
    ∀ v : Fin C.n → Int,
      l2Sq C.n (matVec C.n (matFromRows C.n C.uRows) v) ≤ (C.mu * C.mu + C.deltaInf) * l2Sq C.n v := by
  unfold CholeskySpectralCert.isValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, allFinBool_iff] at hv
  rcases hv with ⟨⟨_, _⟩, hall⟩
  exact cholesky_spectral_l2_sq_bound C.n (matFromRows C.n C.uRows) (matFromRows C.n C.cRows) C.mu C.deltaInf
    (fun i j => ((hall i).1 j)) (fun i => (hall i).2)

end VerifiedCAP
