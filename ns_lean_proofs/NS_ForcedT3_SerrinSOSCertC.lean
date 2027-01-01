import NS_ForcedT3_SerrinSOSCertC_Shell123

namespace M6Part38ConcreteShell123PlusTailCoercivity

open NS.SerrinSOSCertC
open NS.SerrinSOSCertC.M6Part23FourierEnergyBridge
open M6Part26O24ConcreteLatticeAction
open M6Part27O24ConcreteProjectorAverage
open M6Part28O24ConcreteParsevalAndA2
open M6Part29O24ConcreteShells123
open M6Part36O24ConcreteABCProductionShell123
open M6Part37O24AffineBlockStrainCoercivityShell123

-- -----------------------------------------------------------------------------
-- 1. Core Definitions: Cross-Shell Coupling & Certified Threshold ν_all = 69/100
-- -----------------------------------------------------------------------------

/-- Exact cross-shell ABC strain bilinear form from `low` to `high`:
    `∑_{k ∈ low} ∑_{p ∈ shell1Modes, k-p ∈ high} Re⟨u(k), S_ABC(p) v(k-p)⟩`. -/
def abcStrainCross (low high : List KVec) (u v : KVec → C3) : Rat :=
  low.foldr (fun k acc =>
    shell1Modes.foldr (fun p acc2 =>
      if kSub k p ∈ high then
        c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v (kSub k p))) + acc2
      else acc2)
    acc)
  0

/-- Certified all-cutoff concrete viscosity threshold `ν_all = 69/100`
    (`Re_all = 100/69 ≈ 1.449275`), valid for `shell123Modes ++ tailModes`
    for ANY finite `Nodup` higher-shell tail with `∀ k ∈ tailModes, 4 ≤ kNormSq k`. -/
abbrev nuCertAll : Rat := 69 / 100

/-- Number of `shell1Modes` neighbors `k - p` of `k` belonging to `modes`. -/
def tailDeg (modes : List KVec) (k : KVec) : Nat :=
  (shell1Modes.filter (fun p => decide (kSub k p ∈ modes))).length

-- -----------------------------------------------------------------------------
-- 2. Private Elementary Helpers (Pure Lean 4.36.0 Core)
-- -----------------------------------------------------------------------------

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by grind
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hnx hnx
    grind

private theorem rat_mul_le_of_nonneg_left {a b c : Rat} (ha : 0 ≤ a) (hbc : b ≤ c) :
    a * b ≤ a * c := by
  have h : 0 ≤ a * (c - b) := Rat.mul_nonneg ha (by grind)
  grind

private theorem rat_mul_pos_core {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hle : 0 ≤ a * b := Rat.mul_nonneg (Rat.le_of_lt ha) (Rat.le_of_lt hb)
  by_cases hz : a * b = 0
  · have : a = 0 ∨ b = 0 := by
      rw [Rat.mul_eq_zero] at hz
      exact hz
    grind
  · grind

private theorem foldr_add_zero {α : Type} (l : List α) (f : α → Rat) (acc : Rat) :
    l.foldr (fun x a => f x + a) acc = l.foldr (fun x a => f x + a) 0 + acc := by
  induction l with
  | nil => simp only [List.foldr_nil]; grind
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [ih]
    grind

private theorem foldr_add_append {α : Type} (l₁ l₂ : List α) (f : α → Rat) :
    (l₁ ++ l₂).foldr (fun x a => f x + a) 0 =
      l₁.foldr (fun x a => f x + a) 0 + l₂.foldr (fun x a => f x + a) 0 := by
  induction l₁ with
  | nil => simp only [List.nil_append, List.foldr_nil]; grind
  | cons x xs ih =>
    simp only [List.cons_append, List.foldr_cons]
    rw [ih]
    grind

private theorem foldr_add_congr {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldr (fun x a => f x + a) 0 = l.foldr (fun x a => g x + a) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem foldr_add_le {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    l.foldr (fun x a => f x + a) 0 ≤ l.foldr (fun x a => g x + a) 0 := by
  induction l with
  | nil => simp only [List.foldr_nil]; grind
  | cons x xs ih =>
    simp only [List.foldr_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    grind

private theorem foldr_add_nonneg {α : Type} (l : List α) (f : α → Rat)
    (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ l.foldr (fun x a => f x + a) 0 := by
  induction l with
  | nil => simp only [List.foldr_nil]; grind
  | cons x xs ih =>
    simp only [List.foldr_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    grind

private theorem foldr_add_neg {α : Type} (l : List α) (f : α → Rat) :
    l.foldr (fun x a => -f x + a) 0 = -l.foldr (fun x a => f x + a) 0 := by
  induction l with
  | nil => simp only [List.foldr_nil]; grind
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [ih]
    grind

private theorem foldr_add_add {α : Type} (l : List α) (f g : α → Rat) :
    l.foldr (fun x a => (f x + g x) + a) 0 =
      l.foldr (fun x a => f x + a) 0 + l.foldr (fun x a => g x + a) 0 := by
  induction l with
  | nil => simp only [List.foldr_nil]; grind
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [ih]
    grind

private theorem foldr_add_const_mul {α : Type} (l : List α) (c : Rat) (f : α → Rat) :
    l.foldr (fun x a => c * f x + a) 0 = c * l.foldr (fun x a => f x + a) 0 := by
  induction l with
  | nil => simp only [List.foldr_nil]; grind
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [ih]
    grind

private theorem foldr_add_eq_zero_of_all_zero {α : Type} (l : List α) (f : α → Rat)
    (h : ∀ x ∈ l, f x = 0) :
    l.foldr (fun x a => f x + a) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    grind

private theorem foldr_add_ite_eq_single {α : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (y : α) (f : α → Rat) :
    l.foldr (fun x a => (if x = y then f x else 0) + a) 0 =
      if y ∈ l then f y else 0 := by
  induction l with
  | nil => simp only [List.foldr_nil, List.not_mem_nil, ↓reduceIte]
  | cons x xs ih =>
    have hxnd : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hxsnd : xs.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.foldr_cons]
    rw [ih hxsnd]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, hxnd, List.mem_cons_self]
      grind
    · simp only [hxy, ↓reduceIte, List.mem_cons]
      grind

private theorem foldr_add_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Rat) :
    l₁.foldr (fun x a => l₂.foldr (fun y b => f x y + b) 0 + a) 0 =
      l₂.foldr (fun y b => l₁.foldr (fun x a => f x y + a) 0 + b) 0 := by
  induction l₁ with
  | nil =>
    simp only [List.foldr_nil]
    symm
    exact foldr_add_eq_zero_of_all_zero l₂ (fun _ => 0) (fun _ _ => rfl)
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [ih, ← foldr_add_add]

private theorem foldr_add_ite_eq_indicator {α : Type} (l : List α) (P : α → Prop) [DecidablePred P]
    (f : α → Rat) :
    l.foldr (fun x a => (if P x then f x else 0) + a) 0 =
      (l.filter (fun x => decide (P x))).foldr (fun x a => f x + a) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, List.filter_cons]
    by_cases h : P x
    · simp only [h, decide_true, ↓reduceIte, List.foldr_cons]
      rw [ih]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      grind

private theorem foldr_add_const_eq_length {α : Type} (l : List α) (c : Rat) :
    l.foldr (fun _ a => c + a) 0 = (l.length : Rat) * c := by
  induction l with
  | nil => simp only [List.foldr_nil, List.length_nil]; grind
  | cons _ xs ih =>
    simp only [List.foldr_cons, List.length_cons]
    rw [ih]
    grind

private theorem foldr_add_indicator_const {α : Type} (l : List α) (P : α → Prop) [DecidablePred P]
    (c : Rat) :
    l.foldr (fun x a => (if P x then c else 0) + a) 0 =
      ((l.filter (fun x => decide (P x))).length : Rat) * c := by
  rw [foldr_add_ite_eq_indicator, foldr_add_const_eq_length]

private theorem foldr_add_reweight_swap
    (l₁ l₂ : List KVec) (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (g : KVec → Rat) :
    l₁.foldr (fun k acc =>
      shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ l₂ then g (kSub k p) + acc2 else acc2) acc) 0 =
    l₂.foldr (fun k' acc =>
      shell1Modes.foldr (fun p' acc2 =>
        if kSub k' p' ∈ l₁ then g k' + acc2 else acc2) acc) 0 := by
  have step_in (l : List KVec) (f : KVec → KVec → Rat) :
      l.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          if kSub k p ∈ l₂ then f k p + acc2 else acc2) acc) 0 =
      l.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ l₂ then f k p else 0) + acc2) 0 + acc) 0 := by
    induction l with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.foldr_cons]
      have hinner : ∀ acc,
          shell1Modes.foldr (fun p acc2 =>
            if kSub k p ∈ l₂ then f k p + acc2 else acc2) acc =
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ l₂ then f k p else 0) + acc2) 0 + acc := by
        intro acc
        have heq : ∀ (ps : List KVec),
            ps.foldr (fun p acc2 =>
              if kSub k p ∈ l₂ then f k p + acc2 else acc2) acc =
            ps.foldr (fun p acc2 =>
              (if kSub k p ∈ l₂ then f k p else 0) + acc2) acc := by
          intro ps
          induction ps with
          | nil => rfl
          | cons p ps ihp =>
            simp only [List.foldr_cons]
            rw [ihp]
            by_cases hm : kSub k p ∈ l₂
            · simp only [hm, ↓reduceIte]
            · simp only [hm, ↓reduceIte]; grind
        rw [heq, foldr_add_zero]
      rw [hinner, ih]
  rw [step_in]
  have hterm (k : KVec) (p : KVec) :
      (if kSub k p ∈ l₂ then g (kSub k p) else 0) =
        l₂.foldr (fun k' acc => (if k' = kSub k p then g k' else 0) + acc) 0 := by
    symm
    exact foldr_add_ite_eq_single l₂ hnd₂ (kSub k p) g
  have hswap1 :
      l₁.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ l₂ then g (kSub k p) else 0) + acc2) 0 + acc) 0 =
      shell1Modes.foldr (fun p acc2 =>
        l₂.foldr (fun k' acc3 =>
          l₁.foldr (fun k acc4 =>
            (if k' = kSub k p then g k' else 0) + acc4) 0 + acc3) 0 + acc2) 0 := by
    rw [foldr_add_comm l₁ shell1Modes]
    apply foldr_add_congr
    intro p _
    have hinner :
        l₁.foldr (fun k acc => (if kSub k p ∈ l₂ then g (kSub k p) else 0) + acc) 0 =
        l₁.foldr (fun k acc =>
          l₂.foldr (fun k' acc3 => (if k' = kSub k p then g k' else 0) + acc3) 0 + acc) 0 := by
      apply foldr_add_congr
      intro k _
      exact hterm k p
    rw [hinner, foldr_add_comm l₁ l₂]
  rw [hswap1]
  have hflip (p : KVec) (k' k : KVec) :
      (k' = kSub k p) ↔ (k = kSub k' (kNeg p)) := by
    rcases p with ⟨p1, p2, p3⟩
    rcases k' with ⟨a1, a2, a3⟩
    rcases k with ⟨b1, b2, b3⟩
    simp only [kSub, kNeg]
    grind
  have hstep2 :
      shell1Modes.foldr (fun p acc2 =>
        l₂.foldr (fun k' acc3 =>
          l₁.foldr (fun k acc4 =>
            (if k' = kSub k p then g k' else 0) + acc4) 0 + acc3) 0 + acc2) 0 =
      l₂.foldr (fun k' acc3 =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k' (kNeg p) ∈ l₁ then g k' else 0) + acc2) 0 + acc3) 0 := by
    rw [foldr_add_comm shell1Modes l₂]
    apply foldr_add_congr
    intro k' _
    apply foldr_add_congr
    intro p _
    have hc :
        l₁.foldr (fun k acc4 => (if k' = kSub k p then g k' else 0) + acc4) 0 =
        l₁.foldr (fun k acc4 => (if k = kSub k' (kNeg p) then g k' else 0) + acc4) 0 := by
      apply foldr_add_congr
      intro k _
      by_cases h : k' = kSub k p
      · have h' : k = kSub k' (kNeg p) := (hflip p k' k).mp h
        have hi1 : (if k' = kSub k p then g k' else 0) = g k' := by simp [h]
        have hi2 : (if k = kSub k' (kNeg p) then g k' else 0) = g k' := by simp [h']
        rw [hi1, hi2]
      · have h' : k ≠ kSub k' (kNeg p) := fun hc' => h ((hflip p k' k).mpr hc')
        have hi1 : (if k' = kSub k p then g k' else 0) = 0 := by simp [h]
        have hi2 : (if k = kSub k' (kNeg p) then g k' else 0) = 0 := by simp [h']
        rw [hi1, hi2]
    rw [hc, foldr_add_ite_eq_single l₁ hnd₁ (kSub k' (kNeg p)) (fun _ => g k')]
  rw [hstep2]
  have hneg_shell1 (k' : KVec) :
      shell1Modes.foldr (fun p acc2 =>
        (if kSub k' (kNeg p) ∈ l₁ then g k' else 0) + acc2) 0 =
      shell1Modes.foldr (fun p' acc2 =>
        (if kSub k' p' ∈ l₁ then g k' else 0) + acc2) 0 := by
    dsimp only [shell1Modes, List.foldr_cons, List.foldr_nil, kNeg]
    change
      (if kSub k' (-1, 0, 0) ∈ l₁ then g k' else 0) +
      ((if kSub k' (1, 0, 0) ∈ l₁ then g k' else 0) +
       ((if kSub k' (0, -1, 0) ∈ l₁ then g k' else 0) +
        ((if kSub k' (0, 1, 0) ∈ l₁ then g k' else 0) +
         ((if kSub k' (0, 0, -1) ∈ l₁ then g k' else 0) +
          ((if kSub k' (0, 0, 1) ∈ l₁ then g k' else 0) + 0))))) =
      (if kSub k' (1, 0, 0) ∈ l₁ then g k' else 0) +
      ((if kSub k' (-1, 0, 0) ∈ l₁ then g k' else 0) +
       ((if kSub k' (0, 1, 0) ∈ l₁ then g k' else 0) +
        ((if kSub k' (0, -1, 0) ∈ l₁ then g k' else 0) +
         ((if kSub k' (0, 0, 1) ∈ l₁ then g k' else 0) +
          ((if kSub k' (0, 0, -1) ∈ l₁ then g k' else 0) + 0)))))
    grind
  have hfinal :
      l₂.foldr (fun k' acc3 =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k' (kNeg p) ∈ l₁ then g k' else 0) + acc2) 0 + acc3) 0 =
      l₂.foldr (fun k' acc3 =>
        shell1Modes.foldr (fun p' acc2 =>
          (if kSub k' p' ∈ l₁ then g k' else 0) + acc2) 0 + acc3) 0 := by
    apply foldr_add_congr
    intro k' _
    exact hneg_shell1 k'
  rw [hfinal]
  symm
  have hstep_r (l : List KVec) :
      l.foldr (fun k' acc =>
        shell1Modes.foldr (fun p' acc2 =>
          if kSub k' p' ∈ l₁ then g k' + acc2 else acc2) acc) 0 =
      l.foldr (fun k' acc =>
        shell1Modes.foldr (fun p' acc2 =>
          (if kSub k' p' ∈ l₁ then g k' else 0) + acc2) 0 + acc) 0 := by
    induction l with
    | nil => rfl
    | cons k' ks ih =>
      simp only [List.foldr_cons]
      have hinner : ∀ acc,
          shell1Modes.foldr (fun p' acc2 =>
            if kSub k' p' ∈ l₁ then g k' + acc2 else acc2) acc =
          shell1Modes.foldr (fun p' acc2 =>
            (if kSub k' p' ∈ l₁ then g k' else 0) + acc2) 0 + acc := by
        intro acc
        have heq : ∀ (ps : List KVec),
            ps.foldr (fun p' acc2 =>
              if kSub k' p' ∈ l₁ then g k' + acc2 else acc2) acc =
            ps.foldr (fun p' acc2 =>
              (if kSub k' p' ∈ l₁ then g k' else 0) + acc2) acc := by
          intro ps
          induction ps with
          | nil => rfl
          | cons p ps ihp =>
            simp only [List.foldr_cons]
            rw [ihp]
            by_cases hm : kSub k' p ∈ l₁
            · simp only [hm, ↓reduceIte]
            · simp only [hm, ↓reduceIte]; grind
        rw [heq, foldr_add_zero]
      rw [hinner, ih]
  exact hstep_r l₂

private theorem strain_foldr_split_inner (l : List KVec) (P : KVec → Prop) [DecidablePred P]
    (f : KVec → KVec → Rat) :
    l.foldr (fun k acc =>
      shell1Modes.foldr (fun p acc2 =>
        if P (kSub k p) then f k p + acc2 else acc2) acc) 0 =
    l.foldr (fun k acc =>
      shell1Modes.foldr (fun p acc2 =>
        (if P (kSub k p) then f k p else 0) + acc2) 0 + acc) 0 := by
  induction l with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldr_cons]
    have hinner : ∀ acc,
        shell1Modes.foldr (fun p acc2 =>
          if P (kSub k p) then f k p + acc2 else acc2) acc =
        shell1Modes.foldr (fun p acc2 =>
          (if P (kSub k p) then f k p else 0) + acc2) 0 + acc := by
      intro acc
      have heq : ∀ (ps : List KVec),
          ps.foldr (fun p acc2 =>
            if P (kSub k p) then f k p + acc2 else acc2) acc =
          ps.foldr (fun p acc2 =>
            (if P (kSub k p) then f k p else 0) + acc2) acc := by
        intro ps
        induction ps with
        | nil => rfl
        | cons p ps ihp =>
          simp only [List.foldr_cons]
          rw [ihp]
          by_cases hm : P (kSub k p)
          · simp only [hm, ↓reduceIte]
          · simp only [hm, ↓reduceIte]; grind
      rw [heq, foldr_add_zero]
    rw [hinner, ih]

private theorem c3NormSq_eq_c3RealInner (a : C3) :
    c3NormSq a =
      a.x.re * a.x.re + a.x.im * a.x.im +
      a.y.re * a.y.re + a.y.im * a.y.im +
      a.z.re * a.z.re + a.z.im * a.z.im := by
  simp only [c3NormSq, C3.normSq, CRat.normSq]
  grind

private theorem c3NormSq_nonneg (a : C3) : 0 ≤ c3NormSq a := by
  rw [c3NormSq_eq_c3RealInner]
  have h1 := rat_sq_nonneg a.x.re
  have h2 := rat_sq_nonneg a.x.im
  have h3 := rat_sq_nonneg a.y.re
  have h4 := rat_sq_nonneg a.y.im
  have h5 := rat_sq_nonneg a.z.re
  have h6 := rat_sq_nonneg a.z.im
  grind

private theorem c3NormSq_pos_of_ne_zero (a : C3) (ha : a ≠ c3Zero) : 0 < c3NormSq a := by
  have hge := c3NormSq_nonneg a
  by_cases hpos : 0 < c3NormSq a
  · exact hpos
  · have hz : c3NormSq a = 0 := by grind
    rw [c3NormSq_eq_c3RealInner] at hz
    have h1 := rat_sq_nonneg a.x.re
    have h2 := rat_sq_nonneg a.x.im
    have h3 := rat_sq_nonneg a.y.re
    have h4 := rat_sq_nonneg a.y.im
    have h5 := rat_sq_nonneg a.z.re
    have h6 := rat_sq_nonneg a.z.im
    have hsq_zero : ∀ t : Rat, t * t = 0 → t = 0 := by
      intro t ht
      rw [Rat.mul_eq_zero] at ht
      grind
    have hxre : a.x.re = 0 := hsq_zero _ (by grind)
    have hxim : a.x.im = 0 := hsq_zero _ (by grind)
    have hyre : a.y.re = 0 := hsq_zero _ (by grind)
    have hyim : a.y.im = 0 := hsq_zero _ (by grind)
    have hzre : a.z.re = 0 := hsq_zero _ (by grind)
    have hzim : a.z.im = 0 := hsq_zero _ (by grind)
    exfalso
    apply ha
    cases a with | mk x y z =>
    cases x with | mk xr xi =>
    cases y with | mk yr yi =>
    cases z with | mk zr zi =>
    simp only [c3Zero, CRat.zero] at hxre hxim hyre hyim hzre hzim ⊢
    grind

private theorem c3RealInner_young (a w : C3) (t s : Rat) (ht : 0 < t)
    (hts : 1 ≤ 4 * t * s) :
    -t * c3NormSq a - s * c3NormSq w ≤ c3RealInner a w ∧
      c3RealInner a w ≤ t * c3NormSq a + s * c3NormSq w := by
  have hcomp (x y : Rat) :
      -t * (x * x) - s * (y * y) ≤ x * y ∧
      x * y ≤ t * (x * x) + s * (y * y) := by
    have h4t : 0 < 4 * t := rat_mul_pos_core (by decide) ht
    have hgap : 0 ≤ 4 * t * s - 1 := by grind
    have hysq : 0 ≤ y * y := rat_sq_nonneg y
    have hrem : 0 ≤ (4 * t * s - 1) * (y * y) := Rat.mul_nonneg hgap hysq
    constructor
    · have hsq := rat_sq_nonneg (2 * t * x + y)
      have hmul : 0 ≤ (4 * t) * (t * (x * x) + x * y + s * (y * y)) := by grind
      by_cases hneg : 0 ≤ t * (x * x) + x * y + s * (y * y)
      · grind
      · have : (4 * t) * (-(t * (x * x) + x * y + s * (y * y))) > 0 :=
          rat_mul_pos_core h4t (by grind)
        grind
    · have hsq := rat_sq_nonneg (2 * t * x - y)
      have hmul : 0 ≤ (4 * t) * (t * (x * x) - x * y + s * (y * y)) := by grind
      by_cases hneg : 0 ≤ t * (x * x) - x * y + s * (y * y)
      · grind
      · have : (4 * t) * (-(t * (x * x) - x * y + s * (y * y))) > 0 :=
          rat_mul_pos_core h4t (by grind)
        grind
  rw [c3RealInner, c3NormSq_eq_c3RealInner, c3NormSq_eq_c3RealInner]
  have h1 := hcomp a.x.re w.x.re
  have h2 := hcomp a.x.im w.x.im
  have h3 := hcomp a.y.re w.y.re
  have h4 := hcomp a.y.im w.y.im
  have h5 := hcomp a.z.re w.z.re
  have h6 := hcomp a.z.im w.z.im
  exact ⟨by grind, by grind⟩

/-- Exact operator-norm bound `‖S_ABC(p) b‖² ≤ (1/8) ‖b‖²` for every `p ∈ shell1Modes`.
    The slack `‖b‖² - 8‖S_ABC(p) b‖²` is an exact sum of two squares in `ℚ`. -/
private theorem strainABCHat_normSq_le (p : KVec) (hp : p ∈ shell1Modes) (b : C3) :
    8 * c3NormSq (cMatMulC3 (strainABCHat p) b) ≤ c3NormSq b := by
  simp only [shell1Modes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [c3NormSq_eq_c3RealInner, cMatMulC3, strainABCHat, CRat.add, CRat.mul]
    have s1 := rat_sq_nonneg (b.y.re + b.z.im)
    have s2 := rat_sq_nonneg (b.y.im - b.z.re)
    grind
  · simp only [c3NormSq_eq_c3RealInner, cMatMulC3, strainABCHat, CRat.add, CRat.mul]
    have s1 := rat_sq_nonneg (b.y.re - b.z.im)
    have s2 := rat_sq_nonneg (b.y.im + b.z.re)
    grind
  · simp only [c3NormSq_eq_c3RealInner, cMatMulC3, strainABCHat, CRat.add, CRat.mul]
    have s1 := rat_sq_nonneg (b.x.re - b.z.im)
    have s2 := rat_sq_nonneg (b.x.im + b.z.re)
    grind
  · simp only [c3NormSq_eq_c3RealInner, cMatMulC3, strainABCHat, CRat.add, CRat.mul]
    have s1 := rat_sq_nonneg (b.x.re + b.z.im)
    have s2 := rat_sq_nonneg (b.x.im - b.z.re)
    grind
  · simp only [c3NormSq_eq_c3RealInner, cMatMulC3, strainABCHat, CRat.add, CRat.mul]
    have s1 := rat_sq_nonneg (b.x.re + b.y.im)
    have s2 := rat_sq_nonneg (b.x.im - b.y.re)
    grind
  · simp only [c3NormSq_eq_c3RealInner, cMatMulC3, strainABCHat, CRat.add, CRat.mul]
    have s1 := rat_sq_nonneg (b.x.re - b.y.im)
    have s2 := rat_sq_nonneg (b.x.im + b.y.re)
    grind

/-- Exact Hermitian symmetry of `S_ABC`:
    `Re⟨a, S_ABC(p) b⟩ = Re⟨b, S_ABC(-p) a⟩` for all `p ∈ shell1Modes` and `a, b ∈ C3`. -/
private theorem strainABCHat_hermitian_symm (p : KVec) (hp : p ∈ shell1Modes) (a b : C3) :
    c3RealInner a (cMatMulC3 (strainABCHat p) b) =
      c3RealInner b (cMatMulC3 (strainABCHat (kNeg p)) a) := by
  simp only [shell1Modes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [c3RealInner, cMatMulC3, strainABCHat, kNeg, CRat.add, CRat.mul]
    grind

/-- Single-edge symmetric rational bound:
    `|Re⟨a, S_ABC(p) b⟩| ≤ (17/96) (‖a‖² + ‖b‖²)` for every `p ∈ shell1Modes`. -/
private theorem strain_edge_bound_17_96 (p : KVec) (hp : p ∈ shell1Modes) (a b : C3) :
    -(17 / 96 : Rat) * (c3NormSq a + c3NormSq b) ≤
      c3RealInner a (cMatMulC3 (strainABCHat p) b) ∧
    c3RealInner a (cMatMulC3 (strainABCHat p) b) ≤
      (17 / 96 : Rat) * (c3NormSq a + c3NormSq b) := by
  have hy := c3RealInner_young a (cMatMulC3 (strainABCHat p) b) (17 / 96) (17 / 12) (by grind) (by grind)
  have hop := strainABCHat_normSq_le p hp b
  grind

/-- Single-edge asymmetric Young bound for cross-shell `(2 ↔ 5)` and `(3 ↔ 6)` edges:
    `2 |Re⟨a, S_ABC(p) b⟩| ≤ (77/1000) ‖a‖² + (5/3) ‖b‖²`
    since `(77/1000) * (5/3) = 77/600 ≥ 75/600 = 1/8`. -/
private theorem strain_cross_edge_young (p : KVec) (hp : p ∈ shell1Modes) (a b : C3) :
    2 * c3RealInner a (cMatMulC3 (strainABCHat p) b) ≤
      (77 / 1000 : Rat) * c3NormSq a + (5 / 3 : Rat) * c3NormSq b := by
  have hy := (c3RealInner_young a (cMatMulC3 (strainABCHat p) b) (77 / 2000) (20 / 3) (by grind) (by grind)).2
  have hop := strainABCHat_normSq_le p hp b
  grind

private theorem strain_cross_symm (low high : List KVec) (hndL : low.Nodup) (hndH : high.Nodup)
    (u v : KVec → C3) :
    abcStrainCross low high u v = abcStrainCross high low v u := by
  have hswap := strain_foldr_split_inner low (fun k' => k' ∈ high)
    (fun k p => c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v (kSub k p))))
  have hswapR := strain_foldr_split_inner high (fun k' => k' ∈ low)
    (fun k p => c3RealInner (v k) (cMatMulC3 (strainABCHat p) (u (kSub k p))))
  change low.foldr (fun k acc =>
      shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ high then
          c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v (kSub k p))) + acc2
        else acc2) acc) 0 =
    high.foldr (fun k acc =>
      shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ low then
          c3RealInner (v k) (cMatMulC3 (strainABCHat p) (u (kSub k p))) + acc2
        else acc2) acc) 0
  rw [hswap, hswapR]
  let F : KVec → KVec → KVec → Rat := fun k p k' =>
    c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v k'))
  have hterm (k p : KVec) :
      (if kSub k p ∈ high then F k p (kSub k p) else 0) =
        high.foldr (fun k' acc => (if k' = kSub k p then F k p k' else 0) + acc) 0 := by
    symm
    exact foldr_add_ite_eq_single high hndH (kSub k p) (F k p)
  have hlhs :
      low.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ high then F k p (kSub k p) else 0) + acc2) 0 + acc) 0 =
      high.foldr (fun k' acc3 =>
        shell1Modes.foldr (fun p acc2 =>
          low.foldr (fun k acc4 =>
            (if k' = kSub k p then F k p k' else 0) + acc4) 0 + acc2) 0 + acc3) 0 := by
    rw [foldr_add_comm low shell1Modes]
    have h1 :
        shell1Modes.foldr (fun p acc2 =>
          low.foldr (fun k acc => (if kSub k p ∈ high then F k p (kSub k p) else 0) + acc) 0 + acc2) 0 =
        shell1Modes.foldr (fun p acc2 =>
          high.foldr (fun k' acc3 =>
            low.foldr (fun k acc4 =>
              (if k' = kSub k p then F k p k' else 0) + acc4) 0 + acc3) 0 + acc2) 0 := by
      apply foldr_add_congr
      intro p _
      have hi :
          low.foldr (fun k acc => (if kSub k p ∈ high then F k p (kSub k p) else 0) + acc) 0 =
          low.foldr (fun k acc =>
            high.foldr (fun k' acc3 => (if k' = kSub k p then F k p k' else 0) + acc3) 0 + acc) 0 := by
        apply foldr_add_congr
        intro k _
        exact hterm k p
      rw [hi, foldr_add_comm low high]
    rw [h1, foldr_add_comm shell1Modes high]
  change low.foldr (fun k acc =>
      shell1Modes.foldr (fun p acc2 =>
        (if kSub k p ∈ high then F k p (kSub k p) else 0) + acc2) 0 + acc) 0 = _
  rw [hlhs]
  apply foldr_add_congr
  intro k' _
  have hflip (p k : KVec) : (k' = kSub k p) ↔ (k = kSub k' (kNeg p)) := by
    rcases p with ⟨p1, p2, p3⟩
    rcases k' with ⟨a1, a2, a3⟩
    rcases k with ⟨b1, b2, b3⟩
    simp only [kSub, kNeg]
    grind
  have hstep :
      shell1Modes.foldr (fun p acc2 =>
        low.foldr (fun k acc4 =>
          (if k' = kSub k p then F k p k' else 0) + acc4) 0 + acc2) 0 =
      shell1Modes.foldr (fun p acc2 =>
        (if kSub k' (kNeg p) ∈ low then
          c3RealInner (v k') (cMatMulC3 (strainABCHat (kNeg p)) (u (kSub k' (kNeg p))))
        else 0) + acc2) 0 := by
    apply foldr_add_congr
    intro p hp
    have hc :
        low.foldr (fun k acc4 => (if k' = kSub k p then F k p k' else 0) + acc4) 0 =
        low.foldr (fun k acc4 =>
          (if k = kSub k' (kNeg p) then
            c3RealInner (v k') (cMatMulC3 (strainABCHat (kNeg p)) (u k))
          else 0) + acc4) 0 := by
      apply foldr_add_congr
      intro k _
      by_cases h : k' = kSub k p
      · have h' : k = kSub k' (kNeg p) := (hflip p k).mp h
        have hi1 : (if k' = kSub k p then F k p k' else 0) = F k p k' := by simp [h]
        have hi2 : (if k = kSub k' (kNeg p) then
            c3RealInner (v k') (cMatMulC3 (strainABCHat (kNeg p)) (u k)) else 0) =
            c3RealInner (v k') (cMatMulC3 (strainABCHat (kNeg p)) (u k)) := by simp [h']
        rw [hi1, hi2]
        exact strainABCHat_hermitian_symm p hp (u k) (v k')
      · have h' : k ≠ kSub k' (kNeg p) := fun hc' => h ((hflip p k).mpr hc')
        have hi1 : (if k' = kSub k p then F k p k' else 0) = 0 := by simp [h]
        have hi2 : (if k = kSub k' (kNeg p) then
            c3RealInner (v k') (cMatMulC3 (strainABCHat (kNeg p)) (u k)) else 0) = 0 := by simp [h']
        rw [hi1, hi2]
    rw [hc, foldr_add_ite_eq_single low hndL (kSub k' (kNeg p))
      (fun k => c3RealInner (v k') (cMatMulC3 (strainABCHat (kNeg p)) (u k)))]
  rw [hstep]
  simp only [shell1Modes, List.foldr_cons, List.foldr_nil, kNeg]
  grind

private theorem abcStrainQuad_append_split (low high : List KVec)
    (hndL : low.Nodup) (hndH : high.Nodup)
    (hdisj : ∀ k ∈ low, k ∉ high)
    (u : KVec → C3) :
    abcStrainQuad (low ++ high) u =
      abcStrainQuad low u + abcStrainQuad high u + 2 * abcStrainCross low high u u := by
  let f : KVec → KVec → Rat := fun k p =>
    c3RealInner (u k) (cMatMulC3 (strainABCHat p) (u (kSub k p)))
  have hmem_split (k' : KVec) (x : Rat) :
      (if k' ∈ low ++ high then x else 0) =
        (if k' ∈ low then x else 0) + (if k' ∈ high then x else 0) := by
    simp only [List.mem_append]
    by_cases h1 : k' ∈ low
    · have h2 : k' ∉ high := hdisj k' h1
      simp only [h1, h2, true_or, ↓reduceIte]; grind
    · by_cases h2 : k' ∈ high
      · simp only [h1, h2, or_true, ↓reduceIte]; grind
      · simp only [h1, h2, or_self, ↓reduceIte]; grind
  have h1 : abcStrainQuad (low ++ high) u =
      (low ++ high).foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ low ++ high then f k p else 0) + acc2) 0 + acc) 0 :=
    strain_foldr_split_inner (low ++ high) (fun k' => k' ∈ low ++ high) f
  have h2 : abcStrainQuad low u =
      low.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ low then f k p else 0) + acc2) 0 + acc) 0 :=
    strain_foldr_split_inner low (fun k' => k' ∈ low) f
  have h3 : abcStrainQuad high u =
      high.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ high then f k p else 0) + acc2) 0 + acc) 0 :=
    strain_foldr_split_inner high (fun k' => k' ∈ high) f
  have h4 : abcStrainCross low high u u =
      low.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ high then f k p else 0) + acc2) 0 + acc) 0 :=
    strain_foldr_split_inner low (fun k' => k' ∈ high) f
  have h5 : abcStrainCross high low u u =
      high.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ low then f k p else 0) + acc2) 0 + acc) 0 :=
    strain_foldr_split_inner high (fun k' => k' ∈ low) f
  have hsym : abcStrainCross low high u u = abcStrainCross high low u u :=
    strain_cross_symm low high hndL hndH u u
  rw [h1, h2, h3, h4, foldr_add_append]
  have hlow_part :
      low.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ low ++ high then f k p else 0) + acc2) 0 + acc) 0 =
      low.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ low then f k p else 0) + acc2) 0 + acc) 0 +
      low.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ high then f k p else 0) + acc2) 0 + acc) 0 := by
    rw [← foldr_add_add]
    apply foldr_add_congr
    intro k _
    rw [← foldr_add_add]
    apply foldr_add_congr
    intro p _
    exact hmem_split (kSub k p) (f k p)
  have hhigh_part :
      high.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ low ++ high then f k p else 0) + acc2) 0 + acc) 0 =
      high.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ low then f k p else 0) + acc2) 0 + acc) 0 +
      high.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ high then f k p else 0) + acc2) 0 + acc) 0 := by
    rw [← foldr_add_add]
    apply foldr_add_congr
    intro k _
    rw [← foldr_add_add]
    apply foldr_add_congr
    intro p _
    exact hmem_split (kSub k p) (f k p)
  rw [hlow_part, hhigh_part]
  rw [← h4, ← h5, ← hsym]
  grind

private theorem shell123Modes_nodup : shell123Modes.Nodup := by decide

private theorem shell123Modes_normSq_le_3 : ∀ k ∈ shell123Modes, kNormSq k ≤ 3 := by decide

private theorem shell123Modes_disj_tail (tailModes : List KVec)
    (htail : ∀ k ∈ tailModes, 4 ≤ kNormSq k) :
    ∀ k ∈ shell123Modes, k ∉ tailModes := by
  intro k hk hmem
  have h1 := shell123Modes_normSq_le_3 k hk
  have h2 := htail k hmem
  grind

private theorem tailDeg_le_6 (modes : List KVec) (k : KVec) : tailDeg modes k ≤ 6 := by
  have h1 : (shell1Modes.filter (fun p => decide (kSub k p ∈ modes))).length ≤ shell1Modes.length :=
    List.length_filter_le _ _
  have h2 : shell1Modes.length = 6 := by decide
  simp only [tailDeg]
  grind

private theorem tailDeg_le_5_of_has_low_neighbor (tailModes : List KVec)
    (htail : ∀ k ∈ tailModes, 4 ≤ kNormSq k)
    (k : KVec) (hnb : ∃ p ∈ shell1Modes, kSub k p ∈ shell123Modes) :
    tailDeg tailModes k ≤ 5 := by
  rcases hnb with ⟨p0, hp0, hlow⟩
  have hnot : kSub k p0 ∉ tailModes :=
    shell123Modes_disj_tail tailModes htail (kSub k p0) hlow
  have hlen : ∀ (ps : List KVec), p0 ∈ ps →
      (ps.filter (fun p => decide (kSub k p ∈ tailModes))).length + 1 ≤ ps.length := by
    intro ps hp
    induction ps with
    | nil => cases hp
    | cons p ps ih =>
      simp only [List.filter_cons, List.length_cons]
      by_cases heq : p = p0
      · subst heq
        simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
        have := List.length_filter_le (fun p => decide (kSub k p ∈ tailModes)) ps
        grind
      · have hp' : p0 ∈ ps := by
          cases hp with
          | head => exact absurd rfl heq
          | tail _ h => exact h
        have hih := ih hp'
        by_cases hm : kSub k p ∈ tailModes
        · simp only [hm, decide_true, ↓reduceIte, List.length_cons]; grind
        · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]; grind
  have h := hlen shell1Modes hp0
  have h6 : shell1Modes.length = 6 := by decide
  simp only [tailDeg]
  grind

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by grind
    have h := Int.mul_nonneg hnx hnx
    grind

private theorem int_abs_le_2_of_sq_le_6 (x : Int) (h : x * x ≤ 6) : -2 ≤ x ∧ x ≤ 2 := by
  constructor
  · by_cases hlt : x ≤ -3
    · have h1 : 3 ≤ -x := by grind
      have h2 : (9 : Int) ≤ (-x) * (-x) := Int.mul_le_mul h1 h1 (by decide) (by grind)
      grind
    · grind
  · by_cases hgt : 3 ≤ x
    · have h2 : (9 : Int) ≤ x * x := Int.mul_le_mul hgt hgt (by decide) (by grind)
      grind
    · grind

private theorem boundary56_has_shell123_neighbor (k : KVec)
    (h : kNormSq k = 5 ∨ kNormSq k = 6) :
    ∃ p ∈ shell1Modes, kSub k p ∈ shell123Modes := by
  have hsq : k.1 * k.1 + k.2.1 * k.2.1 + k.2.2 * k.2.2 = 5 ∨
             k.1 * k.1 + k.2.1 * k.2.1 + k.2.2 * k.2.2 = 6 := h
  have s1 := int_sq_nonneg k.1
  have s2 := int_sq_nonneg k.2.1
  have s3 := int_sq_nonneg k.2.2
  have b1 := int_abs_le_2_of_sq_le_6 k.1 (by grind)
  have b2 := int_abs_le_2_of_sq_le_6 k.2.1 (by grind)
  have b3 := int_abs_le_2_of_sq_le_6 k.2.2 (by grind)
  have hfin : ∀ a ∈ ([-2, -1, 0, 1, 2] : List Int),
              ∀ b ∈ ([-2, -1, 0, 1, 2] : List Int),
              ∀ c ∈ ([-2, -1, 0, 1, 2] : List Int),
              kNormSq (a, b, c) = 5 ∨ kNormSq (a, b, c) = 6 →
              ∃ p ∈ shell1Modes, kSub (a, b, c) p ∈ shell123Modes := by decide
  have hm1 : k.1 ∈ ([-2, -1, 0, 1, 2] : List Int) := by simp; grind
  have hm2 : k.2.1 ∈ ([-2, -1, 0, 1, 2] : List Int) := by simp; grind
  have hm3 : k.2.2 ∈ ([-2, -1, 0, 1, 2] : List Int) := by simp; grind
  exact hfin k.1 hm1 k.2.1 hm2 k.2.2 hm3 h

private theorem abcStrainQuad_tail_deg_bound (tailModes : List KVec) (hnd : tailModes.Nodup)
    (u : KVec → C3) :
    -(17 / 48 : Rat) * tailModes.foldr (fun k acc => (tailDeg tailModes k : Rat) * c3NormSq (u k) + acc) 0 ≤
      abcStrainQuad tailModes u ∧
    abcStrainQuad tailModes u ≤
      (17 / 48 : Rat) * tailModes.foldr (fun k acc => (tailDeg tailModes k : Rat) * c3NormSq (u k) + acc) 0 := by
  let f : KVec → KVec → Rat := fun k p =>
    c3RealInner (u k) (cMatMulC3 (strainABCHat p) (u (kSub k p)))
  let g : KVec → KVec → Rat := fun k p =>
    (17 / 96 : Rat) * (c3NormSq (u k) + c3NormSq (u (kSub k p)))
  have hsplit : abcStrainQuad tailModes u =
      tailModes.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ tailModes then f k p else 0) + acc2) 0 + acc) 0 :=
    strain_foldr_split_inner tailModes (fun k' => k' ∈ tailModes) f
  have hsum_deg_left :
      tailModes.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ tailModes then c3NormSq (u k) else 0) + acc2) 0 + acc) 0 =
      tailModes.foldr (fun k acc => (tailDeg tailModes k : Rat) * c3NormSq (u k) + acc) 0 := by
    apply foldr_add_congr
    intro k _
    exact foldr_add_indicator_const shell1Modes (fun p => kSub k p ∈ tailModes) (c3NormSq (u k))
  have hsum_deg_right :
      tailModes.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ tailModes then c3NormSq (u (kSub k p)) else 0) + acc2) 0 + acc) 0 =
      tailModes.foldr (fun k acc => (tailDeg tailModes k : Rat) * c3NormSq (u k) + acc) 0 := by
    rw [← strain_foldr_split_inner tailModes (fun k' => k' ∈ tailModes) (fun k p => c3NormSq (u (kSub k p)))]
    rw [foldr_add_reweight_swap tailModes tailModes hnd hnd (fun k => c3NormSq (u k))]
    rw [strain_foldr_split_inner tailModes (fun k' => k' ∈ tailModes) (fun k _ => c3NormSq (u k))]
    exact hsum_deg_left
  have hbound_sum :
      tailModes.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ tailModes then g k p else 0) + acc2) 0 + acc) 0 =
      (17 / 48 : Rat) * tailModes.foldr (fun k acc => (tailDeg tailModes k : Rat) * c3NormSq (u k) + acc) 0 := by
    have heq1 :
        tailModes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes then g k p else 0) + acc2) 0 + acc) 0 =
        (17 / 96 : Rat) *
          (tailModes.foldr (fun k acc =>
            shell1Modes.foldr (fun p acc2 =>
              (if kSub k p ∈ tailModes then c3NormSq (u k) else 0) + acc2) 0 + acc) 0 +
           tailModes.foldr (fun k acc =>
            shell1Modes.foldr (fun p acc2 =>
              (if kSub k p ∈ tailModes then c3NormSq (u (kSub k p)) else 0) + acc2) 0 + acc) 0) := by
      rw [← foldr_add_add, ← foldr_add_const_mul]
      apply foldr_add_congr
      intro k _
      rw [← foldr_add_add, ← foldr_add_const_mul]
      apply foldr_add_congr
      intro p _
      by_cases hm : kSub k p ∈ tailModes
      · simp only [hm, ↓reduceIte, g]
      · simp only [hm, ↓reduceIte]; grind
    rw [heq1, hsum_deg_left, hsum_deg_right]
    grind
  rw [hsplit]
  constructor
  · have hle :
        tailModes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            -(if kSub k p ∈ tailModes then g k p else 0) + acc2) 0 + acc) 0 ≤
        tailModes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes then f k p else 0) + acc2) 0 + acc) 0 := by
      apply foldr_add_le
      intro k _
      apply foldr_add_le
      intro p hp
      by_cases hm : kSub k p ∈ tailModes
      · simp only [hm, ↓reduceIte, f, g]
        have hb := (strain_edge_bound_17_96 p hp (u k) (u (kSub k p))).1
        grind
      · simp only [hm, ↓reduceIte]; grind
    have hneg :
        tailModes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            -(if kSub k p ∈ tailModes then g k p else 0) + acc2) 0 + acc) 0 =
        -tailModes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes then g k p else 0) + acc2) 0 + acc) 0 := by
      have hi : ∀ k,
          shell1Modes.foldr (fun p acc2 =>
            -(if kSub k p ∈ tailModes then g k p else 0) + acc2) 0 =
          -shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes then g k p else 0) + acc2) 0 := fun k =>
        foldr_add_neg shell1Modes _
      have h0 :
          tailModes.foldr (fun k acc =>
            shell1Modes.foldr (fun p acc2 =>
              -(if kSub k p ∈ tailModes then g k p else 0) + acc2) 0 + acc) 0 =
          tailModes.foldr (fun k acc =>
            -shell1Modes.foldr (fun p acc2 =>
              (if kSub k p ∈ tailModes then g k p else 0) + acc2) 0 + acc) 0 :=
        foldr_add_congr tailModes _ _ (fun k _ => hi k)
      rw [h0, foldr_add_neg]
    rw [hneg, hbound_sum] at hle
    grind
  · have hle :
        tailModes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes then f k p else 0) + acc2) 0 + acc) 0 ≤
        tailModes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes then g k p else 0) + acc2) 0 + acc) 0 := by
      apply foldr_add_le
      intro k _
      apply foldr_add_le
      intro p hp
      by_cases hm : kSub k p ∈ tailModes
      · simp only [hm, ↓reduceIte, f, g]
        exact (strain_edge_bound_17_96 p hp (u k) (u (kSub k p))).2
      · simp only [hm, ↓reduceIte]; grind
    rw [hbound_sum] at hle
    exact hle

private theorem int_cast_le_rat {a b : Int} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  change Rat.ofInt a ≤ Rat.ofInt b
  change (Rat.blt (Rat.ofInt b) (Rat.ofInt a)) = false
  simp only [Rat.blt, Rat.ofInt_num, Rat.ofInt_den, Int.natCast_one, Int.mul_one]
  by_cases h1 : b < 0
  · simp only [h1]; grind
  · simp only [h1]; grind

private theorem int_cast_lt_rat {a b : Int} (h : a < b) : (a : Rat) < (b : Rat) := by
  change Rat.ofInt a < Rat.ofInt b
  change (Rat.blt (Rat.ofInt a) (Rat.ofInt b)) = true
  simp only [Rat.blt, Rat.ofInt_num, Rat.ofInt_den, Int.natCast_one, Int.mul_one]
  by_cases h1 : a < 0
  · simp only [h1]; grind
  · simp only [h1]; grind

private theorem nat_cast_le_rat {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) :=
  int_cast_le_rat (by grind : (a : Int) ≤ (b : Int))

private theorem nat_cast_le_int_cast_rat {a : Nat} {b : Int} (h : (a : Int) ≤ b) :
    (a : Rat) ≤ (b : Rat) :=
  int_cast_le_rat h

private theorem modeDiss_eq_foldr_normSq (modes : List KVec) (u : KVec → C3) :
    modeDiss modes u = modes.foldr (fun k acc => (kNormSq k : Rat) * c3NormSq (u k) + acc) 0 := by
  simp only [modeDiss, modeDissInner]
  apply foldr_add_congr
  intro k _
  have h : c3RealInner (u k) (u k) = c3NormSq (u k) := by
    rw [c3RealInner, c3NormSq_eq_c3RealInner]
  rw [h]

private theorem modeDiss_nonneg (modes : List KVec) (hpos : ∀ k ∈ modes, 0 ≤ kNormSq k)
    (u : KVec → C3) : 0 ≤ modeDiss modes u := by
  rw [modeDiss_eq_foldr_normSq]
  apply foldr_add_nonneg
  intro k hk
  exact Rat.mul_nonneg (int_cast_le_rat (hpos k hk)) (c3NormSq_nonneg (u k))

private theorem modeDiss_pos_of_exists_ne_zero (modes : List KVec)
    (hpos : ∀ k ∈ modes, 0 < kNormSq k) (u : KVec → C3)
    (hex : ∃ k ∈ modes, u k ≠ c3Zero) :
    0 < modeDiss modes u := by
  rw [modeDiss_eq_foldr_normSq]
  induction modes with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons k ks ih =>
    simp only [List.foldr_cons]
    have hkp : 0 < (kNormSq k : Rat) := int_cast_lt_rat (hpos k (by simp))
    have hrest_nn : 0 ≤ ks.foldr (fun k acc => (kNormSq k : Rat) * c3NormSq (u k) + acc) 0 :=
      foldr_add_nonneg ks _ (fun q hq =>
        Rat.mul_nonneg (int_cast_le_rat (by have := hpos q (by simp [hq]); grind)) (c3NormSq_nonneg (u q)))
    rcases hex with ⟨q, hq, hqne⟩
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hqks
    · have hcpos := rat_mul_pos_core hkp (c3NormSq_pos_of_ne_zero (u q) hqne)
      grind
    · have hhead_nn := Rat.mul_nonneg (Rat.le_of_lt hkp) (c3NormSq_nonneg (u k))
      have htail_pos := ih (fun q' hq' => hpos q' (by simp [hq'])) ⟨q, hqks, hqne⟩
      grind

-- -----------------------------------------------------------------------------
-- 3. Public Theorem 1: Exact Wavevector Parity & Boundary-Shell Selection
--    + Exact Divergence-Free (1 ↔ 4) Vanishing
-- -----------------------------------------------------------------------------

/-- (1) Exact wavevector selection rule for coupling between `shell123Modes` (`|k|² ∈ {1,2,3}`)
    and any tail mode `k' = k - p` with `p ∈ shell1Modes` and `|k'|² ≥ 4`:
    - Only `(1, 4)`, `(2, 5)`, and `(3, 6)` can occur (in particular `|k'|² ≤ 6`, so zero
      coupling for `|k'|² ≥ 7`, and zero `(3↔4), (3↔5), (2↔4), (2↔6), (1↔5), (1↔6)` coupling).
    - Moreover, for divergence-free fields `u`, every `(1 ↔ 4)` coupling term vanishes
      **identically**: `Re⟨u(k), S_ABC(p) u(k-p)⟩ = 0`. -/
theorem abc_strain_cross_shell123_tail_selection :
    (∀ k ∈ shell123Modes, ∀ p ∈ shell1Modes,
      4 ≤ kNormSq (kSub k p) →
        ((kNormSq k = 1 ∧ kNormSq (kSub k p) = 4) ∨
         (kNormSq k = 2 ∧ kNormSq (kSub k p) = 5) ∨
         (kNormSq k = 3 ∧ kNormSq (kSub k p) = 6))) ∧
    (∀ k ∈ shell123Modes, ∀ p ∈ shell1Modes,
      kNormSq k = 1 → 4 ≤ kNormSq (kSub k p) →
      ∀ u : KVec → C3,
        kDotC3 k (u k) = CRat.zero →
        kDotC3 (kSub k p) (u (kSub k p)) = CRat.zero →
        c3RealInner (u k) (cMatMulC3 (strainABCHat p) (u (kSub k p))) = 0) := by
  constructor
  · decide
  · intro k hk p hp hk1 hk'4 u hdk hdk'
    have hcase :
        (k = (1, 0, 0) ∧ p = (-1, 0, 0)) ∨
        (k = (-1, 0, 0) ∧ p = (1, 0, 0)) ∨
        (k = (0, 1, 0) ∧ p = (0, -1, 0)) ∨
        (k = (0, -1, 0) ∧ p = (0, 1, 0)) ∨
        (k = (0, 0, 1) ∧ p = (0, 0, -1)) ∨
        (k = (0, 0, -1) ∧ p = (0, 0, 1)) := by
      have hfin : ∀ k ∈ shell123Modes, ∀ p ∈ shell1Modes,
          kNormSq k = 1 → 4 ≤ kNormSq (kSub k p) →
          (k = (1, 0, 0) ∧ p = (-1, 0, 0)) ∨
          (k = (-1, 0, 0) ∧ p = (1, 0, 0)) ∨
          (k = (0, 1, 0) ∧ p = (0, -1, 0)) ∨
          (k = (0, -1, 0) ∧ p = (0, 1, 0)) ∨
          (k = (0, 0, 1) ∧ p = (0, 0, -1)) ∨
          (k = (0, 0, -1) ∧ p = (0, 0, 1)) := by decide
      exact hfin k hk p hp hk1 hk'4
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [kDotC3, CRat.add, CRat.zero, CRat.mk.injEq,
        c3RealInner, cMatMulC3, strainABCHat, kSub, CRat.mul] at hdk hdk' ⊢
      grind

-- -----------------------------------------------------------------------------
-- 4. Public Theorem 2: Arbitrary Finite High-Shell Tail Pointwise Bound
-- -----------------------------------------------------------------------------

/-- (2) Exact concrete high-shell tail bound for ANY finite `Nodup` list `tailModes`
    with `∀ k ∈ tailModes, 4 ≤ kNormSq k` (zero truncation limit):
    `|abcStrainQuad tailModes u| ≤ (17 / 32) * modeDiss tailModes u`
    (where `17/32 = 0.53125` upper-bounds the exact operator-norm bound `3√2/8 ≈ 0.53033`). -/
theorem abc_strain_tail_mode_pointwise_bound
    (tailModes : List KVec) (hnd : tailModes.Nodup)
    (htail : ∀ k ∈ tailModes, 4 ≤ kNormSq k)
    (u : KVec → C3) :
    -(17 / 32 : Rat) * modeDiss tailModes u ≤ abcStrainQuad tailModes u ∧
    abcStrainQuad tailModes u ≤ (17 / 32 : Rat) * modeDiss tailModes u := by
  have hdeg := abcStrainQuad_tail_deg_bound tailModes hnd u
  have hle_diss :
      (17 / 48 : Rat) * tailModes.foldr (fun k acc => (tailDeg tailModes k : Rat) * c3NormSq (u k) + acc) 0 ≤
      (17 / 32 : Rat) * modeDiss tailModes u := by
    rw [modeDiss_eq_foldr_normSq, ← foldr_add_const_mul, ← foldr_add_const_mul]
    apply foldr_add_le
    intro k hk
    have hd6 : (tailDeg tailModes k : Rat) ≤ 6 := nat_cast_le_rat (tailDeg_le_6 tailModes k)
    have hk4 : (4 : Rat) ≤ (kNormSq k : Rat) := int_cast_le_rat (htail k hk)
    have hcoeff : (17 / 48 : Rat) * (tailDeg tailModes k : Rat) ≤ (17 / 32 : Rat) * (kNormSq k : Rat) := by
      grind
    have hnn := c3NormSq_nonneg (u k)
    have ht : 0 ≤ ((17 / 32 : Rat) * (kNormSq k : Rat) - (17 / 48 : Rat) * (tailDeg tailModes k : Rat)) * c3NormSq (u k) :=
      Rat.mul_nonneg (by grind) hnn
    grind
  exact ⟨by grind, by grind⟩

-- -----------------------------------------------------------------------------
-- 5. Public Theorem 3: Combined Shell 1–3 + Arbitrary Finite Tail Coercivity
-- -----------------------------------------------------------------------------

/-- (3) Concrete all-cutoff Fourier Serrin coercivity on `shell123Modes ++ tailModes`
    for ANY finite `Nodup` list `tailModes` with `∀ k ∈ tailModes, 4 ≤ kNormSq k`
    at `ν_all = 69/100` (`Re_all = 100/69 ≈ 1.449275`):
    - Exact dissipation additivity `D(shell123 ++ tail) = D(shell123) + D(tail)`.
    - Exact strain decomposition `S(shell123 ++ tail) = S(shell123) + S(tail) + 2 * B_cross(shell123, tail)`.
    - Margin coercivity `(nu - 69/100) * D(u) ≤ nu * D(u) - S(u)`.
    - Nonnegativity `0 ≤ nu * D(u) - S(u)` and strict positivity whenever `u ≠ 0` on `shell123Modes ++ tailModes`. -/
theorem abc_strain_shell123_tail_split_coercivity
    (tailModes : List KVec) (hnd : tailModes.Nodup)
    (htail : ∀ k ∈ tailModes, 4 ≤ kNormSq k)
    (nu : Rat) (hnu : nuCertAll ≤ nu)
    (u : KVec → C3)
    (hReal : ∀ q, u (kNeg q) = (u q).conj)
    (hDiv : ∀ q ∈ shell123Modes ++ tailModes, kDotC3 q (u q) = CRat.zero) :
    modeDiss (shell123Modes ++ tailModes) u =
      modeDiss shell123Modes u + modeDiss tailModes u ∧
    abcStrainQuad (shell123Modes ++ tailModes) u =
      abcStrainQuad shell123Modes u + abcStrainQuad tailModes u +
        2 * abcStrainCross shell123Modes tailModes u u ∧
    (nu - nuCertAll) * modeDiss (shell123Modes ++ tailModes) u ≤
      nu * modeDiss (shell123Modes ++ tailModes) u -
        abcStrainQuad (shell123Modes ++ tailModes) u ∧
    0 ≤ nu * modeDiss (shell123Modes ++ tailModes) u -
        abcStrainQuad (shell123Modes ++ tailModes) u ∧
    ((∃ k ∈ shell123Modes ++ tailModes, u k ≠ c3Zero) →
      0 < nu * modeDiss (shell123Modes ++ tailModes) u -
          abcStrainQuad (shell123Modes ++ tailModes) u) := by
  have hdisj : ∀ k ∈ shell123Modes, k ∉ tailModes := shell123Modes_disj_tail tailModes htail
  have hD_add : modeDiss (shell123Modes ++ tailModes) u =
      modeDiss shell123Modes u + modeDiss tailModes u := by
    rw [modeDiss_eq_foldr_normSq, modeDiss_eq_foldr_normSq, modeDiss_eq_foldr_normSq]
    exact foldr_add_append shell123Modes tailModes (fun k => (kNormSq k : Rat) * c3NormSq (u k))
  have hS_add : abcStrainQuad (shell123Modes ++ tailModes) u =
      abcStrainQuad shell123Modes u + abcStrainQuad tailModes u +
        2 * abcStrainCross shell123Modes tailModes u u :=
    abcStrainQuad_append_split shell123Modes tailModes shell123Modes_nodup hnd hdisj u
  have hDivLow : ∀ q ∈ shell123Modes, kDotC3 q (u q) = CRat.zero :=
    fun q hq => hDiv q (List.mem_append_left tailModes hq)
  have hDivHigh : ∀ q ∈ tailModes, kDotC3 q (u q) = CRat.zero :=
    fun q hq => hDiv q (List.mem_append_right shell123Modes hq)
  -- Part XXXVII certified 52D bound on shell123Modes at ν₀ = 613/1000
  have h52 := (abc_o24_shell123_concrete_52d_serrin_positivity_nu_613_1000
    u nuCert52 (by grind) hReal hDivLow).2.1
  -- Cross-term bound: 2 * B_cross(shell123, tail) ≤ (77/1000) * D_low + (5/3) * ∑_{k' ∈ tail, kSq ∈ {5,6}} ‖u(k')‖²
  have hcross_bound :
      2 * abcStrainCross shell123Modes tailModes u u ≤
        (77 / 1000 : Rat) * modeDiss shell123Modes u +
        (5 / 3 : Rat) * tailModes.foldr (fun k' acc =>
          (if kNormSq k' = 5 ∨ kNormSq k' = 6 then c3NormSq (u k') else 0) + acc) 0 := by
    let f : KVec → KVec → Rat := fun k p =>
      c3RealInner (u k) (cMatMulC3 (strainABCHat p) (u (kSub k p)))
    have hsplit : abcStrainCross shell123Modes tailModes u u =
        shell123Modes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes then f k p else 0) + acc2) 0 + acc) 0 :=
      strain_foldr_split_inner shell123Modes (fun k' => k' ∈ tailModes) f
    have hedge :
        2 * abcStrainCross shell123Modes tailModes u u ≤
        shell123Modes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3) then
              (77 / 1000 : Rat) * c3NormSq (u k) + (5 / 3 : Rat) * c3NormSq (u (kSub k p))
            else 0) + acc2) 0 + acc) 0 := by
      rw [hsplit, ← foldr_add_const_mul]
      apply foldr_add_le
      intro k hk
      rw [← foldr_add_const_mul]
      apply foldr_add_le
      intro p hp
      by_cases hm : kSub k p ∈ tailModes
      · have hsel := abc_strain_cross_shell123_tail_selection.1 k hk p hp (htail (kSub k p) hm)
        rcases hsel with ⟨hk1, _⟩ | ⟨hk2, _⟩ | ⟨hk3, _⟩
        · have hz := abc_strain_cross_shell123_tail_selection.2 k hk p hp hk1 (htail (kSub k p) hm)
            u (hDivLow k hk) (hDivHigh (kSub k p) hm)
          have hno : ¬(kNormSq k = 2 ∨ kNormSq k = 3) := by grind
          simp only [hm, hno, and_false, ↓reduceIte, f, hz]
          grind
        · have hy := strain_cross_edge_young p hp (u k) (u (kSub k p))
          simp only [hm, hk2, true_or, and_self, ↓reduceIte, f]
          exact hy
        · have hy := strain_cross_edge_young p hp (u k) (u (kSub k p))
          simp only [hm, hk3, or_true, and_self, ↓reduceIte, f]
          exact hy
      · simp only [hm, false_and, ↓reduceIte]; grind
    have hlow_sum :
        shell123Modes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3) then
              (77 / 1000 : Rat) * c3NormSq (u k) else 0) + acc2) 0 + acc) 0 ≤
        (77 / 1000 : Rat) * modeDiss shell123Modes u := by
      rw [modeDiss_eq_foldr_normSq, ← foldr_add_const_mul]
      apply foldr_add_le
      intro k hk
      by_cases h23 : kNormSq k = 2 ∨ kNormSq k = 3
      · have hdeg_le :
            (shell1Modes.filter (fun p => decide (4 ≤ kNormSq (kSub k p)))).length ≤ kNormSq k := by
          have hfin : ∀ k ∈ shell123Modes,
              kNormSq k = 2 ∨ kNormSq k = 3 →
              (shell1Modes.filter (fun p => decide (4 ≤ kNormSq (kSub k p)))).length ≤ kNormSq k := by
            decide
          exact hfin k hk h23
        have hflt_le :
            (shell1Modes.filter (fun p => decide (kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3)))).length ≤
            (shell1Modes.filter (fun p => decide (4 ≤ kNormSq (kSub k p)))).length := by
          have hmono : ∀ (ps : List KVec),
              (ps.filter (fun p => decide (kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3)))).length ≤
              (ps.filter (fun p => decide (4 ≤ kNormSq (kSub k p)))).length := by
            intro ps
            induction ps with
            | nil => simp only [List.filter_nil, List.length_nil]; grind
            | cons p ps ih =>
              simp only [List.filter_cons]
              by_cases hc : kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3)
              · have h4 : 4 ≤ kNormSq (kSub k p) := htail (kSub k p) hc.1
                simp only [hc, h4, decide_true, ↓reduceIte, List.length_cons]
                grind
              · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
                by_cases h4 : 4 ≤ kNormSq (kSub k p)
                · simp only [h4, decide_true, ↓reduceIte, List.length_cons]; grind
                · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]; grind
          exact hmono shell1Modes
        have hcnt :
            ((shell1Modes.filter (fun p => decide (kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3)))).length : Rat) ≤
            (kNormSq k : Rat) :=
          nat_cast_le_int_cast_rat (by grind)
        rw [foldr_add_indicator_const shell1Modes]
        have hnn := c3NormSq_nonneg (u k)
        have hdiff : 0 ≤ (kNormSq k : Rat) -
            ((shell1Modes.filter (fun p => decide (kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3)))).length : Rat) :=
          by grind
        have hmul := Rat.mul_nonneg (show 0 ≤ (77 / 1000 : Rat) by grind) (Rat.mul_nonneg hdiff hnn)
        grind
      · have hz := foldr_add_eq_zero_of_all_zero shell1Modes
          (fun p => if kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3) then (77 / 1000 : Rat) * c3NormSq (u k) else 0)
          (fun p _ => by simp only [h23, and_false, ↓reduceIte])
        rw [hz]
        have hkpos : 0 ≤ (kNormSq k : Rat) := by
          have hfin : ∀ k ∈ shell123Modes, 0 ≤ kNormSq k := by decide
          exact int_cast_le_rat (hfin k hk)
        have := Rat.mul_nonneg (show 0 ≤ (77 / 1000 : Rat) by grind)
          (Rat.mul_nonneg hkpos (c3NormSq_nonneg (u k)))
        grind
    have hhigh_sum :
        shell123Modes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3) then
              (5 / 3 : Rat) * c3NormSq (u (kSub k p)) else 0) + acc2) 0 + acc) 0 ≤
        (5 / 3 : Rat) * tailModes.foldr (fun k' acc =>
          (if kNormSq k' = 5 ∨ kNormSq k' = 6 then c3NormSq (u k') else 0) + acc) 0 := by
      let w : KVec → Rat := fun k' =>
        if kNormSq k' = 5 ∨ kNormSq k' = 6 then c3NormSq (u k') else 0
      have hle_w :
          shell123Modes.foldr (fun k acc =>
            shell1Modes.foldr (fun p acc2 =>
              (if kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3) then
                (5 / 3 : Rat) * c3NormSq (u (kSub k p)) else 0) + acc2) 0 + acc) 0 ≤
          (5 / 3 : Rat) * shell123Modes.foldr (fun k acc =>
            shell1Modes.foldr (fun p acc2 =>
              (if kSub k p ∈ tailModes then w (kSub k p) else 0) + acc2) 0 + acc) 0 := by
        rw [← foldr_add_const_mul]
        apply foldr_add_le
        intro k hk
        rw [← foldr_add_const_mul]
        apply foldr_add_le
        intro p hp
        by_cases hm : kSub k p ∈ tailModes
        · have hsel := abc_strain_cross_shell123_tail_selection.1 k hk p hp (htail (kSub k p) hm)
          rcases hsel with ⟨hk1, _⟩ | ⟨hk2, hk'5⟩ | ⟨hk3, hk'6⟩
          · have hno : ¬(kNormSq k = 2 ∨ kNormSq k = 3) := by grind
            simp only [hm, hno, and_false, ↓reduceIte, w]
            by_cases h56 : kNormSq (kSub k p) = 5 ∨ kNormSq (kSub k p) = 6
            · simp only [h56, ↓reduceIte]
              exact Rat.mul_nonneg (by grind) (c3NormSq_nonneg _)
            · simp only [h56, ↓reduceIte]; grind
          · simp only [hm, hk2, hk'5, true_or, and_self, ↓reduceIte, w]; grind
          · simp only [hm, hk3, hk'6, or_true, and_self, ↓reduceIte, w]; grind
        · simp only [hm, false_and, ↓reduceIte]; grind
      have hswap :=
        foldr_add_reweight_swap shell123Modes tailModes shell123Modes_nodup hnd w
      have hlhs_eq :
          shell123Modes.foldr (fun k acc =>
            shell1Modes.foldr (fun p acc2 =>
              (if kSub k p ∈ tailModes then w (kSub k p) else 0) + acc2) 0 + acc) 0 =
          tailModes.foldr (fun k' acc => (tailDeg shell123Modes k' : Rat) * w k' + acc) 0 := by
        rw [← strain_foldr_split_inner shell123Modes (fun k' => k' ∈ tailModes) (fun k p => w (kSub k p))]
        rw [hswap]
        rw [strain_foldr_split_inner tailModes (fun k' => k' ∈ shell123Modes) (fun k' _ => w k')]
        apply foldr_add_congr
        intro k' _
        exact foldr_add_indicator_const shell1Modes (fun p' => kSub k' p' ∈ shell123Modes) (w k')
      have hdeg1 : ∀ k' : KVec, kNormSq k' = 5 ∨ kNormSq k' = 6 →
          tailDeg shell123Modes k' ≤ 1 := by
        intro k' h56
        have hs : k'.1 * k'.1 + k'.2.1 * k'.2.1 + k'.2.2 * k'.2.2 = 5 ∨
                  k'.1 * k'.1 + k'.2.1 * k'.2.1 + k'.2.2 * k'.2.2 = 6 := h56
        have s1 := int_sq_nonneg k'.1
        have s2 := int_sq_nonneg k'.2.1
        have s3 := int_sq_nonneg k'.2.2
        have b1 := int_abs_le_2_of_sq_le_6 k'.1 (by grind)
        have b2 := int_abs_le_2_of_sq_le_6 k'.2.1 (by grind)
        have b3 := int_abs_le_2_of_sq_le_6 k'.2.2 (by grind)
        have hfin : ∀ a ∈ ([-2, -1, 0, 1, 2] : List Int),
                    ∀ b ∈ ([-2, -1, 0, 1, 2] : List Int),
                    ∀ c ∈ ([-2, -1, 0, 1, 2] : List Int),
                    kNormSq (a, b, c) = 5 ∨ kNormSq (a, b, c) = 6 →
                    (shell1Modes.filter (fun p => decide (kSub (a, b, c) p ∈ shell123Modes))).length ≤ 1 := by
          decide
        have hm1 : k'.1 ∈ ([-2, -1, 0, 1, 2] : List Int) := by simp; grind
        have hm2 : k'.2.1 ∈ ([-2, -1, 0, 1, 2] : List Int) := by simp; grind
        have hm3 : k'.2.2 ∈ ([-2, -1, 0, 1, 2] : List Int) := by simp; grind
        exact hfin k'.1 hm1 k'.2.1 hm2 k'.2.2 hm3 h56
      have hdeg_sum_le :
          tailModes.foldr (fun k' acc => (tailDeg shell123Modes k' : Rat) * w k' + acc) 0 ≤
          tailModes.foldr (fun k' acc => w k' + acc) 0 := by
        apply foldr_add_le
        intro k' _
        by_cases h56 : kNormSq k' = 5 ∨ kNormSq k' = 6
        · have hd : (tailDeg shell123Modes k' : Rat) ≤ 1 := nat_cast_le_rat (hdeg1 k' h56)
          have hnn : 0 ≤ w k' := by simp only [w, h56, ↓reduceIte]; exact c3NormSq_nonneg _
          have ht : 0 ≤ (1 - (tailDeg shell123Modes k' : Rat)) * w k' :=
            Rat.mul_nonneg (by grind) hnn
          grind
        · simp only [w, h56, ↓reduceIte]; grind
      have h53_le := rat_mul_le_of_nonneg_left (show 0 ≤ (5 / 3 : Rat) by grind) hdeg_sum_le
      rw [hlhs_eq] at hle_w
      grind
    have hsplit_rhs :
        shell123Modes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3) then
              (77 / 1000 : Rat) * c3NormSq (u k) + (5 / 3 : Rat) * c3NormSq (u (kSub k p))
            else 0) + acc2) 0 + acc) 0 =
        shell123Modes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3) then
              (77 / 1000 : Rat) * c3NormSq (u k) else 0) + acc2) 0 + acc) 0 +
        shell123Modes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3) then
              (5 / 3 : Rat) * c3NormSq (u (kSub k p)) else 0) + acc2) 0 + acc) 0 := by
      rw [← foldr_add_add]
      apply foldr_add_congr
      intro k _
      rw [← foldr_add_add]
      apply foldr_add_congr
      intro p _
      by_cases hc : kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3)
      · simp only [hc, and_self, ↓reduceIte]
      · simp only [hc, ↓reduceIte]; grind
    grind
  -- Tail degree bound combined with cross-term high part:
  -- S_tail + (5/3) * ∑_{k' ∈ tail, kSq ∈ {5,6}} ‖u(k')‖² ≤ (69/100) * D_tail
  have htail_deg := (abcStrainQuad_tail_deg_bound tailModes hnd u).2
  have htail_total :
      (17 / 48 : Rat) * tailModes.foldr (fun k acc => (tailDeg tailModes k : Rat) * c3NormSq (u k) + acc) 0 +
      (5 / 3 : Rat) * tailModes.foldr (fun k' acc =>
        (if kNormSq k' = 5 ∨ kNormSq k' = 6 then c3NormSq (u k') else 0) + acc) 0 ≤
      nuCertAll * modeDiss tailModes u := by
    rw [modeDiss_eq_foldr_normSq, ← foldr_add_const_mul, ← foldr_add_const_mul, ← foldr_add_add,
      ← foldr_add_const_mul]
    apply foldr_add_le
    intro k hk
    have hk4 := htail k hk
    have hnn := c3NormSq_nonneg (u k)
    by_cases h56 : kNormSq k = 5 ∨ kNormSq k = 6
    · have hnb := boundary56_has_shell123_neighbor k h56
      have hd5 : (tailDeg tailModes k : Rat) ≤ 5 :=
        nat_cast_le_rat (tailDeg_le_5_of_has_low_neighbor tailModes htail k hnb)
      have hk5 : (5 : Rat) ≤ (kNormSq k : Rat) :=
        int_cast_le_rat (by rcases h56 with h5 | h6 <;> grind)
      have hcoef : (17 / 48 : Rat) * (tailDeg tailModes k : Rat) + (5 / 3 : Rat) ≤
          nuCertAll * (kNormSq k : Rat) := by
        simp only [nuCertAll]; grind
      have hdiff := Rat.mul_nonneg (show 0 ≤ nuCertAll * (kNormSq k : Rat) -
          ((17 / 48 : Rat) * (tailDeg tailModes k : Rat) + (5 / 3 : Rat)) by grind) hnn
      simp only [h56, ↓reduceIte]; grind
    · have hd6 : (tailDeg tailModes k : Rat) ≤ 6 :=
        nat_cast_le_rat (tailDeg_le_6 tailModes k)
      have hk4r : (4 : Rat) ≤ (kNormSq k : Rat) := int_cast_le_rat hk4
      have hcoef : (17 / 48 : Rat) * (tailDeg tailModes k : Rat) ≤
          nuCertAll * (kNormSq k : Rat) := by
        simp only [nuCertAll]; grind
      have hdiff := Rat.mul_nonneg (show 0 ≤ nuCertAll * (kNormSq k : Rat) -
          (17 / 48 : Rat) * (tailDeg tailModes k : Rat) by grind) hnn
      simp only [h56, ↓reduceIte]; grind
  -- Combine low + cross + tail at ν_all = 69/100
  have hbase : nuCertAll * modeDiss (shell123Modes ++ tailModes) u -
      abcStrainQuad (shell123Modes ++ tailModes) u ≥ 0 := by
    rw [hD_add, hS_add]
    have hnu_eq : nuCertAll = nuCert52 + (77 / 1000 : Rat) := by grind
    grind
  have hmargin : (nu - nuCertAll) * modeDiss (shell123Modes ++ tailModes) u ≤
      nu * modeDiss (shell123Modes ++ tailModes) u -
        abcStrainQuad (shell123Modes ++ tailModes) u := by
    grind
  have hall_pos : ∀ k ∈ shell123Modes ++ tailModes, 0 < kNormSq k := by
    intro k hk
    simp only [List.mem_append] at hk
    rcases hk with h1 | h2
    · have hfin : ∀ q ∈ shell123Modes, 0 < kNormSq q := by decide
      exact hfin k h1
    · have := htail k h2; grind
  have hD_nn : 0 ≤ modeDiss (shell123Modes ++ tailModes) u :=
    modeDiss_nonneg _ (fun k hk => by have := hall_pos k hk; grind) u
  have hnonneg : 0 ≤ nu * modeDiss (shell123Modes ++ tailModes) u -
      abcStrainQuad (shell123Modes ++ tailModes) u := by
    have := Rat.mul_nonneg (show 0 ≤ nu - nuCertAll by grind) hD_nn
    grind
  refine ⟨hD_add, hS_add, hmargin, hnonneg, ?_⟩
  intro hex
  have hD_pos : 0 < modeDiss (shell123Modes ++ tailModes) u :=
    modeDiss_pos_of_exists_ne_zero _ hall_pos u hex
  by_cases hgt : nuCertAll < nu
  · have := rat_mul_pos_core (show 0 < nu - nuCertAll by grind) hD_pos
    grind
  · have hnu_eq : nu = nuCertAll := by grind
    rw [hnu_eq, hD_add, hS_add]
    by_cases hexT : ∃ k ∈ tailModes, u k ≠ c3Zero
    · have htail_strict :
          (17 / 48 : Rat) * tailModes.foldr (fun k acc => (tailDeg tailModes k : Rat) * c3NormSq (u k) + acc) 0 +
          (5 / 3 : Rat) * tailModes.foldr (fun k' acc =>
            (if kNormSq k' = 5 ∨ kNormSq k' = 6 then c3NormSq (u k') else 0) + acc) 0 <
          nuCertAll * modeDiss tailModes u := by
        rw [modeDiss_eq_foldr_normSq, ← foldr_add_const_mul, ← foldr_add_const_mul, ← foldr_add_add,
          ← foldr_add_const_mul]
        rcases hexT with ⟨q, hq, hqne⟩
        have hnode_lt : ∀ k ∈ tailModes,
            (17 / 48 : Rat) * ((tailDeg tailModes k : Rat) * c3NormSq (u k)) +
            (5 / 3 : Rat) * (if kNormSq k = 5 ∨ kNormSq k = 6 then c3NormSq (u k) else 0) ≤
            nuCertAll * ((kNormSq k : Rat) * c3NormSq (u k)) := by
          intro k hk
          have hk4 := htail k hk
          have hnn := c3NormSq_nonneg (u k)
          by_cases h56 : kNormSq k = 5 ∨ kNormSq k = 6
          · have hnb := boundary56_has_shell123_neighbor k h56
            have hd5 : (tailDeg tailModes k : Rat) ≤ 5 :=
              nat_cast_le_rat (tailDeg_le_5_of_has_low_neighbor tailModes htail k hnb)
            have hk5 : (5 : Rat) ≤ (kNormSq k : Rat) :=
              int_cast_le_rat (by rcases h56 with h5 | h6 <;> grind)
            have hdiff := Rat.mul_nonneg (show 0 ≤ nuCertAll * (kNormSq k : Rat) -
                ((17 / 48 : Rat) * (tailDeg tailModes k : Rat) + (5 / 3 : Rat)) by
                simp only [nuCertAll]; grind) hnn
            simp only [h56, ↓reduceIte]; grind
          · have hd6 : (tailDeg tailModes k : Rat) ≤ 6 :=
              nat_cast_le_rat (tailDeg_le_6 tailModes k)
            have hk4r : (4 : Rat) ≤ (kNormSq k : Rat) := int_cast_le_rat hk4
            have hdiff := Rat.mul_nonneg (show 0 ≤ nuCertAll * (kNormSq k : Rat) -
                (17 / 48 : Rat) * (tailDeg tailModes k : Rat) by
                simp only [nuCertAll]; grind) hnn
            simp only [h56, ↓reduceIte]; grind
        have hnode_strict :
            (17 / 48 : Rat) * ((tailDeg tailModes q : Rat) * c3NormSq (u q)) +
            (5 / 3 : Rat) * (if kNormSq q = 5 ∨ kNormSq q = 6 then c3NormSq (u q) else 0) <
            nuCertAll * ((kNormSq q : Rat) * c3NormSq (u q)) := by
          have hq4 := htail q hq
          have hqpos := c3NormSq_pos_of_ne_zero (u q) hqne
          by_cases h56 : kNormSq q = 5 ∨ kNormSq q = 6
          · have hnb := boundary56_has_shell123_neighbor q h56
            have hd5 : (tailDeg tailModes q : Rat) ≤ 5 :=
              nat_cast_le_rat (tailDeg_le_5_of_has_low_neighbor tailModes htail q hnb)
            have hk5 : (5 : Rat) ≤ (kNormSq q : Rat) :=
              int_cast_le_rat (by rcases h56 with h5 | h6 <;> grind)
            have hgap : (0 : Rat) < nuCertAll * (kNormSq q : Rat) -
                ((17 / 48 : Rat) * (tailDeg tailModes q : Rat) + (5 / 3 : Rat)) := by
              simp only [nuCertAll]; grind
            have hm := rat_mul_pos_core hgap hqpos
            simp only [h56, ↓reduceIte]; grind
          · have hd6 : (tailDeg tailModes q : Rat) ≤ 6 :=
              nat_cast_le_rat (tailDeg_le_6 tailModes q)
            have hk4r : (4 : Rat) ≤ (kNormSq q : Rat) := int_cast_le_rat hq4
            have hgap : (0 : Rat) < nuCertAll * (kNormSq q : Rat) -
                (17 / 48 : Rat) * (tailDeg tailModes q : Rat) := by
              simp only [nuCertAll]; grind
            have hm := rat_mul_pos_core hgap hqpos
            simp only [h56, ↓reduceIte]; grind
        have hstrict_fold : ∀ (l : List KVec) (f g : KVec → Rat),
            (∀ x ∈ l, f x ≤ g x) → (∃ y ∈ l, f y < g y) →
            l.foldr (fun x a => f x + a) 0 < l.foldr (fun x a => g x + a) 0 := by
          intro l f g hle hex'
          induction l with
          | nil => rcases hex' with ⟨_, h, _⟩; cases h
          | cons x xs ih =>
            simp only [List.foldr_cons]
            rcases hex' with ⟨y, hy, hlt⟩
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hyxs
            · have hr := foldr_add_le xs f g (fun z hz => hle z (by simp [hz]))
              grind
            · have hx := hle x (by simp)
              have hr := ih (fun z hz => hle z (by simp [hz])) ⟨y, hyxs, hlt⟩
              grind
        exact hstrict_fold tailModes _ _ hnode_lt ⟨q, hq, hnode_strict⟩
      have hnu_eq' : nuCertAll = nuCert52 + (77 / 1000 : Rat) := by grind
      grind
    · have hexL : ∃ k ∈ shell123Modes, u k ≠ c3Zero := by
        rcases hex with ⟨k, hk, hkne⟩
        simp only [List.mem_append] at hk
        rcases hk with h1 | h2
        · exact ⟨k, h1, hkne⟩
        · exfalso; exact hexT ⟨k, h2, hkne⟩
      have h52_pos := (abc_o24_shell123_concrete_52d_serrin_positivity_nu_613_1000
        u nuCert52 (by grind) hReal hDivLow).2.2 hexL
      have hnu_eq' : nuCertAll = nuCert52 + (77 / 1000 : Rat) := by grind
      grind

end M6Part38ConcreteShell123PlusTailCoercivity

-- =============================================================================
-- Axiom Verification (All Public Theorems of Part XXXVIII)
-- =============================================================================
#print axioms M6Part38ConcreteShell123PlusTailCoercivity.abc_strain_cross_shell123_tail_selection
#print axioms M6Part38ConcreteShell123PlusTailCoercivity.abc_strain_tail_mode_pointwise_bound
#print axioms M6Part38ConcreteShell123PlusTailCoercivity.abc_strain_shell123_tail_split_coercivity

-- =============================================================================
-- Part XXXIX: Concrete Shell 1–3 + Arbitrary Finite Higher-Shell Tail
--             All-Cutoff ABC Serrin Coercivity at ν_all = 333/500
--             (Re ≤ 500/333 ≈ 1.501502, headline Re = 3/2 = 1.500000)
-- =============================================================================

namespace M6Part39ConcreteAllCutoffRe3Over2

open NS.SerrinSOSCertC
open NS.SerrinSOSCertC.M6Part23FourierEnergyBridge
open M6Part26O24ConcreteLatticeAction
open M6Part27O24ConcreteProjectorAverage
open M6Part28O24ConcreteParsevalAndA2
open M6Part29O24ConcreteShells123
open M6Part36O24ConcreteABCProductionShell123
open M6Part37O24AffineBlockStrainCoercivityShell123
open M6Part38ConcreteShell123PlusTailCoercivity

-- -----------------------------------------------------------------------------
-- 1. Core Definitions: Vertex Weight & Certified Threshold ν_all = 333/500
-- -----------------------------------------------------------------------------

/-- Exact pure-rational vertex weight on `tailModes` (`|k|² ≥ 4`):
    `4 ↦ 9/2`, `5 ↦ 11/4`, `6 ↦ 4`, `n ↦ n` for all other `n`. -/
def tailWeight (k : KVec) : Rat :=
  if kNormSq k = 4 then (9 / 2 : Rat)
  else if kNormSq k = 5 then (11 / 4 : Rat)
  else if kNormSq k = 6 then (4 : Rat)
  else (kNormSq k : Rat)

/-- Certified all-cutoff concrete viscosity threshold `ν_all = 333/500`
    (`Re_all = 500/333 ≈ 1.501502`), strictly below `ν = 2/3` (`Re = 3/2`). -/
abbrev nuCertAll39 : Rat := 333 / 500

-- -----------------------------------------------------------------------------
-- 2. Private Elementary Helpers (Pure Lean 4.36.0 Core)
-- -----------------------------------------------------------------------------

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by grind
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hnx hnx
    grind

private theorem rat_mul_le_of_nonneg_left {a b c : Rat} (ha : 0 ≤ a) (hbc : b ≤ c) :
    a * b ≤ a * c := by
  have h : 0 ≤ a * (c - b) := Rat.mul_nonneg ha (by grind)
  grind

private theorem rat_mul_pos_core {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hle : 0 ≤ a * b := Rat.mul_nonneg (Rat.le_of_lt ha) (Rat.le_of_lt hb)
  by_cases hz : a * b = 0
  · rw [Rat.mul_eq_zero] at hz
    grind
  · grind

private theorem rat_div_pos_core {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hbinv : 0 < b⁻¹ := by
    by_cases hle : b⁻¹ ≤ 0
    · have hm : b * b⁻¹ ≤ 0 := by
        have := Rat.mul_nonneg (Rat.le_of_lt hb) (show 0 ≤ -b⁻¹ by grind)
        grind
      have hne : b ≠ 0 := by grind
      have h1 : b * b⁻¹ = 1 := Rat.mul_inv_cancel b hne
      grind
    · grind
  rw [Rat.div_def]
  exact rat_mul_pos_core ha hbinv

private theorem int_cast_le_rat {a b : Int} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  change Rat.ofInt a ≤ Rat.ofInt b
  change (Rat.blt (Rat.ofInt b) (Rat.ofInt a)) = false
  simp only [Rat.blt, Rat.ofInt_num, Rat.ofInt_den, Int.natCast_one, Int.mul_one]
  by_cases h1 : b < 0
  · simp only [h1]; grind
  · simp only [h1]; grind

private theorem int_cast_lt_rat {a b : Int} (h : a < b) : (a : Rat) < (b : Rat) := by
  change Rat.ofInt a < Rat.ofInt b
  change (Rat.blt (Rat.ofInt a) (Rat.ofInt b)) = true
  simp only [Rat.blt, Rat.ofInt_num, Rat.ofInt_den, Int.natCast_one, Int.mul_one]
  by_cases h1 : a < 0
  · simp only [h1]; grind
  · simp only [h1]; grind

private theorem nat_cast_le_int_cast_rat {a : Nat} {b : Int} (h : (a : Int) ≤ b) :
    (a : Rat) ≤ (b : Rat) :=
  int_cast_le_rat h

private theorem foldr_add_zero {α : Type} (l : List α) (f : α → Rat) (acc : Rat) :
    l.foldr (fun x a => f x + a) acc = l.foldr (fun x a => f x + a) 0 + acc := by
  induction l with
  | nil => simp only [List.foldr_nil]; grind
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [ih]
    grind

private theorem foldr_add_append {α : Type} (l₁ l₂ : List α) (f : α → Rat) :
    (l₁ ++ l₂).foldr (fun x a => f x + a) 0 =
      l₁.foldr (fun x a => f x + a) 0 + l₂.foldr (fun x a => f x + a) 0 := by
  induction l₁ with
  | nil => simp only [List.nil_append, List.foldr_nil]; grind
  | cons x xs ih =>
    simp only [List.cons_append, List.foldr_cons]
    rw [ih]
    grind

private theorem foldr_add_congr {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldr (fun x a => f x + a) 0 = l.foldr (fun x a => g x + a) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem foldr_add_le {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    l.foldr (fun x a => f x + a) 0 ≤ l.foldr (fun x a => g x + a) 0 := by
  induction l with
  | nil => simp only [List.foldr_nil]; grind
  | cons x xs ih =>
    simp only [List.foldr_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    grind

private theorem foldr_add_nonneg {α : Type} (l : List α) (f : α → Rat)
    (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ l.foldr (fun x a => f x + a) 0 := by
  induction l with
  | nil => simp only [List.foldr_nil]; grind
  | cons x xs ih =>
    simp only [List.foldr_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    grind

private theorem foldr_add_add {α : Type} (l : List α) (f g : α → Rat) :
    l.foldr (fun x a => (f x + g x) + a) 0 =
      l.foldr (fun x a => f x + a) 0 + l.foldr (fun x a => g x + a) 0 := by
  induction l with
  | nil => simp only [List.foldr_nil]; grind
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [ih]
    grind

private theorem foldr_add_const_mul {α : Type} (l : List α) (c : Rat) (f : α → Rat) :
    l.foldr (fun x a => c * f x + a) 0 = c * l.foldr (fun x a => f x + a) 0 := by
  induction l with
  | nil => simp only [List.foldr_nil]; grind
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [ih]
    grind

private theorem foldr_add_eq_zero_of_all_zero {α : Type} (l : List α) (f : α → Rat)
    (h : ∀ x ∈ l, f x = 0) :
    l.foldr (fun x a => f x + a) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    grind

private theorem foldr_add_ite_eq_single {α : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (y : α) (f : α → Rat) :
    l.foldr (fun x a => (if x = y then f x else 0) + a) 0 =
      if y ∈ l then f y else 0 := by
  induction l with
  | nil => simp only [List.foldr_nil, List.not_mem_nil, ↓reduceIte]
  | cons x xs ih =>
    have hxnd : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hxsnd : xs.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.foldr_cons]
    rw [ih hxsnd]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, hxnd, List.mem_cons_self]
      grind
    · simp only [hxy, ↓reduceIte, List.mem_cons]
      grind

private theorem foldr_add_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Rat) :
    l₁.foldr (fun x a => l₂.foldr (fun y b => f x y + b) 0 + a) 0 =
      l₂.foldr (fun y b => l₁.foldr (fun x a => f x y + a) 0 + b) 0 := by
  induction l₁ with
  | nil =>
    simp only [List.foldr_nil]
    symm
    exact foldr_add_eq_zero_of_all_zero l₂ (fun _ => 0) (fun _ _ => rfl)
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rw [ih, ← foldr_add_add]

private theorem foldr_add_ite_eq_indicator {α : Type} (l : List α) (P : α → Prop) [DecidablePred P]
    (f : α → Rat) :
    l.foldr (fun x a => (if P x then f x else 0) + a) 0 =
      (l.filter (fun x => decide (P x))).foldr (fun x a => f x + a) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, List.filter_cons]
    by_cases h : P x
    · simp only [h, decide_true, ↓reduceIte, List.foldr_cons]
      rw [ih]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      grind

private theorem foldr_add_const_eq_length {α : Type} (l : List α) (c : Rat) :
    l.foldr (fun _ a => c + a) 0 = (l.length : Rat) * c := by
  induction l with
  | nil => simp only [List.foldr_nil, List.length_nil]; grind
  | cons _ xs ih =>
    simp only [List.foldr_cons, List.length_cons]
    rw [ih]
    grind

private theorem foldr_add_indicator_const {α : Type} (l : List α) (P : α → Prop) [DecidablePred P]
    (c : Rat) :
    l.foldr (fun x a => (if P x then c else 0) + a) 0 =
      ((l.filter (fun x => decide (P x))).length : Rat) * c := by
  rw [foldr_add_ite_eq_indicator, foldr_add_const_eq_length]

private theorem strain_foldr_split_inner (l : List KVec) (P : KVec → Prop) [DecidablePred P]
    (f : KVec → KVec → Rat) :
    l.foldr (fun k acc =>
      shell1Modes.foldr (fun p acc2 =>
        if P (kSub k p) then f k p + acc2 else acc2) acc) 0 =
    l.foldr (fun k acc =>
      shell1Modes.foldr (fun p acc2 =>
        (if P (kSub k p) then f k p else 0) + acc2) 0 + acc) 0 := by
  induction l with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldr_cons]
    have hinner : ∀ acc,
        shell1Modes.foldr (fun p acc2 =>
          if P (kSub k p) then f k p + acc2 else acc2) acc =
        shell1Modes.foldr (fun p acc2 =>
          (if P (kSub k p) then f k p else 0) + acc2) 0 + acc := by
      intro acc
      have heq : ∀ (ps : List KVec),
          ps.foldr (fun p acc2 =>
            if P (kSub k p) then f k p + acc2 else acc2) acc =
          ps.foldr (fun p acc2 =>
            (if P (kSub k p) then f k p else 0) + acc2) acc := by
        intro ps
        induction ps with
        | nil => rfl
        | cons p ps ihp =>
          simp only [List.foldr_cons]
          rw [ihp]
          by_cases hm : P (kSub k p)
          · simp only [hm, ↓reduceIte]
          · simp only [hm, ↓reduceIte]; grind
      rw [heq, foldr_add_zero]
    rw [hinner, ih]

/-- General edge reweighting swap:
    `∑_{k ∈ l₁} ∑_{p ∈ shell1, k-p ∈ l₂} g k (k-p) = ∑_{k' ∈ l₂} ∑_{p' ∈ shell1, k'-p' ∈ l₁} g (k'-p') k'`. -/
private theorem foldr_edge_swap
    (l₁ l₂ : List KVec) (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (g : KVec → KVec → Rat) :
    l₁.foldr (fun k acc =>
      shell1Modes.foldr (fun p acc2 =>
        (if kSub k p ∈ l₂ then g k (kSub k p) else 0) + acc2) 0 + acc) 0 =
    l₂.foldr (fun k' acc =>
      shell1Modes.foldr (fun p' acc2 =>
        (if kSub k' p' ∈ l₁ then g (kSub k' p') k' else 0) + acc2) 0 + acc) 0 := by
  have hterm (k p : KVec) :
      (if kSub k p ∈ l₂ then g k (kSub k p) else 0) =
        l₂.foldr (fun k' acc => (if k' = kSub k p then g k k' else 0) + acc) 0 := by
    symm
    exact foldr_add_ite_eq_single l₂ hnd₂ (kSub k p) (fun k' => g k k')
  have hswap1 :
      l₁.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ l₂ then g k (kSub k p) else 0) + acc2) 0 + acc) 0 =
      shell1Modes.foldr (fun p acc2 =>
        l₂.foldr (fun k' acc3 =>
          l₁.foldr (fun k acc4 =>
            (if k' = kSub k p then g k k' else 0) + acc4) 0 + acc3) 0 + acc2) 0 := by
    rw [foldr_add_comm l₁ shell1Modes]
    apply foldr_add_congr
    intro p _
    have hinner :
        l₁.foldr (fun k acc => (if kSub k p ∈ l₂ then g k (kSub k p) else 0) + acc) 0 =
        l₁.foldr (fun k acc =>
          l₂.foldr (fun k' acc3 => (if k' = kSub k p then g k k' else 0) + acc3) 0 + acc) 0 := by
      apply foldr_add_congr
      intro k _
      exact hterm k p
    rw [hinner, foldr_add_comm l₁ l₂]
  rw [hswap1]
  have hflip (p k' k : KVec) :
      (k' = kSub k p) ↔ (k = kSub k' (kNeg p)) := by
    rcases p with ⟨p1, p2, p3⟩
    rcases k' with ⟨a1, a2, a3⟩
    rcases k with ⟨b1, b2, b3⟩
    simp only [kSub, kNeg]
    grind
  have hstep2 :
      shell1Modes.foldr (fun p acc2 =>
        l₂.foldr (fun k' acc3 =>
          l₁.foldr (fun k acc4 =>
            (if k' = kSub k p then g k k' else 0) + acc4) 0 + acc3) 0 + acc2) 0 =
      l₂.foldr (fun k' acc3 =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k' (kNeg p) ∈ l₁ then g (kSub k' (kNeg p)) k' else 0) + acc2) 0 + acc3) 0 := by
    rw [foldr_add_comm shell1Modes l₂]
    apply foldr_add_congr
    intro k' _
    apply foldr_add_congr
    intro p _
    have hc :
        l₁.foldr (fun k acc4 => (if k' = kSub k p then g k k' else 0) + acc4) 0 =
        l₁.foldr (fun k acc4 => (if k = kSub k' (kNeg p) then g k k' else 0) + acc4) 0 := by
      apply foldr_add_congr
      intro k _
      by_cases h : k' = kSub k p
      · have h' : k = kSub k' (kNeg p) := (hflip p k' k).mp h
        have hi1 : (if k' = kSub k p then g k k' else 0) = g k k' := by simp [h]
        have hi2 : (if k = kSub k' (kNeg p) then g k k' else 0) = g k k' := by simp [h']
        rw [hi1, hi2]
      · have h' : k ≠ kSub k' (kNeg p) := fun hc' => h ((hflip p k' k).mpr hc')
        have hi1 : (if k' = kSub k p then g k k' else 0) = 0 := by simp [h]
        have hi2 : (if k = kSub k' (kNeg p) then g k k' else 0) = 0 := by simp [h']
        rw [hi1, hi2]
    rw [hc, foldr_add_ite_eq_single l₁ hnd₁ (kSub k' (kNeg p)) (fun k => g k k')]
  rw [hstep2]
  apply foldr_add_congr
  intro k' _
  dsimp only [shell1Modes, List.foldr_cons, List.foldr_nil, kNeg]
  grind

private theorem c3NormSq_eq_c3RealInner (a : C3) :
    c3NormSq a =
      a.x.re * a.x.re + a.x.im * a.x.im +
      a.y.re * a.y.re + a.y.im * a.y.im +
      a.z.re * a.z.re + a.z.im * a.z.im := by
  simp only [c3NormSq, C3.normSq, CRat.normSq]
  grind

private theorem c3NormSq_nonneg (a : C3) : 0 ≤ c3NormSq a := by
  rw [c3NormSq_eq_c3RealInner]
  have h1 := rat_sq_nonneg a.x.re
  have h2 := rat_sq_nonneg a.x.im
  have h3 := rat_sq_nonneg a.y.re
  have h4 := rat_sq_nonneg a.y.im
  have h5 := rat_sq_nonneg a.z.re
  have h6 := rat_sq_nonneg a.z.im
  grind

private theorem c3NormSq_pos_of_ne_zero (a : C3) (ha : a ≠ c3Zero) : 0 < c3NormSq a := by
  have hge := c3NormSq_nonneg a
  by_cases hpos : 0 < c3NormSq a
  · exact hpos
  · have hz : c3NormSq a = 0 := by grind
    rw [c3NormSq_eq_c3RealInner] at hz
    have h1 := rat_sq_nonneg a.x.re
    have h2 := rat_sq_nonneg a.x.im
    have h3 := rat_sq_nonneg a.y.re
    have h4 := rat_sq_nonneg a.y.im
    have h5 := rat_sq_nonneg a.z.re
    have h6 := rat_sq_nonneg a.z.im
    have hsq_zero : ∀ t : Rat, t * t = 0 → t = 0 := by
      intro t ht
      rw [Rat.mul_eq_zero] at ht
      grind
    have hxre : a.x.re = 0 := hsq_zero _ (by grind)
    have hxim : a.x.im = 0 := hsq_zero _ (by grind)
    have hyre : a.y.re = 0 := hsq_zero _ (by grind)
    have hyim : a.y.im = 0 := hsq_zero _ (by grind)
    have hzre : a.z.re = 0 := hsq_zero _ (by grind)
    have hzim : a.z.im = 0 := hsq_zero _ (by grind)
    exfalso
    apply ha
    cases a with | mk x y z =>
    cases x with | mk xr xi =>
    cases y with | mk yr yi =>
    cases z with | mk zr zi =>
    simp only [c3Zero, CRat.zero] at hxre hxim hyre hyim hzre hzim ⊢
    grind

private theorem c3RealInner_young (a w : C3) (t s : Rat) (ht : 0 < t)
    (hts : 1 ≤ 4 * t * s) :
    c3RealInner a w ≤ t * c3NormSq a + s * c3NormSq w := by
  have hcomp (x y : Rat) : x * y ≤ t * (x * x) + s * (y * y) := by
    have h4t : 0 < 4 * t := rat_mul_pos_core (by decide) ht
    have hgap : 0 ≤ 4 * t * s - 1 := by grind
    have hysq : 0 ≤ y * y := rat_sq_nonneg y
    have hrem : 0 ≤ (4 * t * s - 1) * (y * y) := Rat.mul_nonneg hgap hysq
    have hsq := rat_sq_nonneg (2 * t * x - y)
    have hmul : 0 ≤ (4 * t) * (t * (x * x) - x * y + s * (y * y)) := by grind
    by_cases hneg : 0 ≤ t * (x * x) - x * y + s * (y * y)
    · grind
    · have : (4 * t) * (-(t * (x * x) - x * y + s * (y * y))) > 0 :=
        rat_mul_pos_core h4t (by grind)
      grind
  rw [c3RealInner, c3NormSq_eq_c3RealInner, c3NormSq_eq_c3RealInner]
  have h1 := hcomp a.x.re w.x.re
  have h2 := hcomp a.x.im w.x.im
  have h3 := hcomp a.y.re w.y.re
  have h4 := hcomp a.y.im w.y.im
  have h5 := hcomp a.z.re w.z.re
  have h6 := hcomp a.z.im w.z.im
  grind

private theorem strainABCHat_normSq_le (p : KVec) (hp : p ∈ shell1Modes) (b : C3) :
    8 * c3NormSq (cMatMulC3 (strainABCHat p) b) ≤ c3NormSq b := by
  simp only [shell1Modes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [c3NormSq_eq_c3RealInner, cMatMulC3, strainABCHat, CRat.add, CRat.mul]
    have s1 := rat_sq_nonneg (b.y.re + b.z.im)
    have s2 := rat_sq_nonneg (b.y.im - b.z.re)
    grind
  · simp only [c3NormSq_eq_c3RealInner, cMatMulC3, strainABCHat, CRat.add, CRat.mul]
    have s1 := rat_sq_nonneg (b.y.re - b.z.im)
    have s2 := rat_sq_nonneg (b.y.im + b.z.re)
    grind
  · simp only [c3NormSq_eq_c3RealInner, cMatMulC3, strainABCHat, CRat.add, CRat.mul]
    have s1 := rat_sq_nonneg (b.x.re - b.z.im)
    have s2 := rat_sq_nonneg (b.x.im + b.z.re)
    grind
  · simp only [c3NormSq_eq_c3RealInner, cMatMulC3, strainABCHat, CRat.add, CRat.mul]
    have s1 := rat_sq_nonneg (b.x.re + b.z.im)
    have s2 := rat_sq_nonneg (b.x.im - b.z.re)
    grind
  · simp only [c3NormSq_eq_c3RealInner, cMatMulC3, strainABCHat, CRat.add, CRat.mul]
    have s1 := rat_sq_nonneg (b.x.re + b.y.im)
    have s2 := rat_sq_nonneg (b.x.im - b.y.re)
    grind
  · simp only [c3NormSq_eq_c3RealInner, cMatMulC3, strainABCHat, CRat.add, CRat.mul]
    have s1 := rat_sq_nonneg (b.x.re - b.y.im)
    have s2 := rat_sq_nonneg (b.x.im + b.y.re)
    grind

private theorem strainABCHat_hermitian_symm (p : KVec) (hp : p ∈ shell1Modes) (a b : C3) :
    c3RealInner a (cMatMulC3 (strainABCHat p) b) =
      c3RealInner b (cMatMulC3 (strainABCHat (kNeg p)) a) := by
  simp only [shell1Modes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [c3RealInner, cMatMulC3, strainABCHat, kNeg, CRat.add, CRat.mul]
    grind

private theorem modeDiss_eq_foldr_normSq (modes : List KVec) (u : KVec → C3) :
    modeDiss modes u = modes.foldr (fun k acc => (kNormSq k : Rat) * c3NormSq (u k) + acc) 0 := by
  simp only [modeDiss, modeDissInner]
  apply foldr_add_congr
  intro k _
  have h : c3RealInner (u k) (u k) = c3NormSq (u k) := by
    rw [c3RealInner, c3NormSq_eq_c3RealInner]
  rw [h]

private theorem modeDiss_nonneg (modes : List KVec) (hpos : ∀ k ∈ modes, 0 ≤ kNormSq k)
    (u : KVec → C3) : 0 ≤ modeDiss modes u := by
  rw [modeDiss_eq_foldr_normSq]
  apply foldr_add_nonneg
  intro k hk
  exact Rat.mul_nonneg (int_cast_le_rat (hpos k hk)) (c3NormSq_nonneg (u k))

private theorem modeDiss_pos_of_exists_ne_zero (modes : List KVec)
    (hpos : ∀ k ∈ modes, 0 < kNormSq k) (u : KVec → C3)
    (hex : ∃ k ∈ modes, u k ≠ c3Zero) :
    0 < modeDiss modes u := by
  rw [modeDiss_eq_foldr_normSq]
  induction modes with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons k ks ih =>
    simp only [List.foldr_cons]
    have hkp : 0 < (kNormSq k : Rat) := int_cast_lt_rat (hpos k (by simp))
    have hrest_nn : 0 ≤ ks.foldr (fun k acc => (kNormSq k : Rat) * c3NormSq (u k) + acc) 0 :=
      foldr_add_nonneg ks _ (fun q hq =>
        Rat.mul_nonneg (int_cast_le_rat (by have := hpos q (by simp [hq]); grind)) (c3NormSq_nonneg (u q)))
    rcases hex with ⟨q, hq, hqne⟩
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hqks
    · have hcpos := rat_mul_pos_core hkp (c3NormSq_pos_of_ne_zero (u q) hqne)
      grind
    · have hhead_nn := Rat.mul_nonneg (Rat.le_of_lt hkp) (c3NormSq_nonneg (u k))
      have htail_pos := ih (fun q' hq' => hpos q' (by simp [hq'])) ⟨q, hqks, hqne⟩
      grind

private theorem strain_cross_symm (low high : List KVec) (hndL : low.Nodup) (hndH : high.Nodup)
    (u v : KVec → C3) :
    abcStrainCross low high u v = abcStrainCross high low v u := by
  let f : KVec → KVec → Rat := fun k p =>
    c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v (kSub k p)))
  have hswapL := strain_foldr_split_inner low (fun k' => k' ∈ high) f
  have hswapR := strain_foldr_split_inner high (fun k' => k' ∈ low)
    (fun k p => c3RealInner (v k) (cMatMulC3 (strainABCHat p) (u (kSub k p))))
  change low.foldr (fun k acc =>
      shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ high then f k p + acc2 else acc2) acc) 0 =
    high.foldr (fun k acc =>
      shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ low then
          c3RealInner (v k) (cMatMulC3 (strainABCHat p) (u (kSub k p))) + acc2
        else acc2) acc) 0
  rw [hswapL, hswapR]
  let F : KVec → KVec → KVec → Rat := fun k p k' =>
    c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v k'))
  have hterm (k p : KVec) :
      (if kSub k p ∈ high then F k p (kSub k p) else 0) =
        high.foldr (fun k' acc => (if k' = kSub k p then F k p k' else 0) + acc) 0 := by
    symm
    exact foldr_add_ite_eq_single high hndH (kSub k p) (F k p)
  have hlhs :
      low.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ high then F k p (kSub k p) else 0) + acc2) 0 + acc) 0 =
      high.foldr (fun k' acc3 =>
        shell1Modes.foldr (fun p acc2 =>
          low.foldr (fun k acc4 =>
            (if k' = kSub k p then F k p k' else 0) + acc4) 0 + acc2) 0 + acc3) 0 := by
    rw [foldr_add_comm low shell1Modes]
    have h1 :
        shell1Modes.foldr (fun p acc2 =>
          low.foldr (fun k acc => (if kSub k p ∈ high then F k p (kSub k p) else 0) + acc) 0 + acc2) 0 =
        shell1Modes.foldr (fun p acc2 =>
          high.foldr (fun k' acc3 =>
            low.foldr (fun k acc4 =>
              (if k' = kSub k p then F k p k' else 0) + acc4) 0 + acc3) 0 + acc2) 0 := by
      apply foldr_add_congr
      intro p _
      have hi :
          low.foldr (fun k acc => (if kSub k p ∈ high then F k p (kSub k p) else 0) + acc) 0 =
          low.foldr (fun k acc =>
            high.foldr (fun k' acc3 => (if k' = kSub k p then F k p k' else 0) + acc3) 0 + acc) 0 := by
        apply foldr_add_congr
        intro k _
        exact hterm k p
      rw [hi, foldr_add_comm low high]
    rw [h1, foldr_add_comm shell1Modes high]
  change low.foldr (fun k acc =>
      shell1Modes.foldr (fun p acc2 =>
        (if kSub k p ∈ high then F k p (kSub k p) else 0) + acc2) 0 + acc) 0 = _
  rw [hlhs]
  apply foldr_add_congr
  intro k' _
  have hflip (p k : KVec) : (k' = kSub k p) ↔ (k = kSub k' (kNeg p)) := by
    rcases p with ⟨p1, p2, p3⟩
    rcases k' with ⟨a1, a2, a3⟩
    rcases k with ⟨b1, b2, b3⟩
    simp only [kSub, kNeg]
    grind
  have hstep :
      shell1Modes.foldr (fun p acc2 =>
        low.foldr (fun k acc4 =>
          (if k' = kSub k p then F k p k' else 0) + acc4) 0 + acc2) 0 =
      shell1Modes.foldr (fun p acc2 =>
        (if kSub k' (kNeg p) ∈ low then
          c3RealInner (v k') (cMatMulC3 (strainABCHat (kNeg p)) (u (kSub k' (kNeg p))))
        else 0) + acc2) 0 := by
    apply foldr_add_congr
    intro p hp
    have hc :
        low.foldr (fun k acc4 => (if k' = kSub k p then F k p k' else 0) + acc4) 0 =
        low.foldr (fun k acc4 =>
          (if k = kSub k' (kNeg p) then
            c3RealInner (v k') (cMatMulC3 (strainABCHat (kNeg p)) (u k))
          else 0) + acc4) 0 := by
      apply foldr_add_congr
      intro k _
      by_cases h : k' = kSub k p
      · have h' : k = kSub k' (kNeg p) := (hflip p k).mp h
        have hi1 : (if k' = kSub k p then F k p k' else 0) = F k p k' := by simp [h]
        have hi2 : (if k = kSub k' (kNeg p) then
            c3RealInner (v k') (cMatMulC3 (strainABCHat (kNeg p)) (u k)) else 0) =
            c3RealInner (v k') (cMatMulC3 (strainABCHat (kNeg p)) (u k)) := by simp [h']
        rw [hi1, hi2]
        exact strainABCHat_hermitian_symm p hp (u k) (v k')
      · have h' : k ≠ kSub k' (kNeg p) := fun hc' => h ((hflip p k).mpr hc')
        have hi1 : (if k' = kSub k p then F k p k' else 0) = 0 := by simp [h]
        have hi2 : (if k = kSub k' (kNeg p) then
            c3RealInner (v k') (cMatMulC3 (strainABCHat (kNeg p)) (u k)) else 0) = 0 := by simp [h']
        rw [hi1, hi2]
    rw [hc, foldr_add_ite_eq_single low hndL (kSub k' (kNeg p))
      (fun k => c3RealInner (v k') (cMatMulC3 (strainABCHat (kNeg p)) (u k)))]
  rw [hstep]
  simp only [shell1Modes, List.foldr_cons, List.foldr_nil, kNeg]
  grind

private theorem abcStrainQuad_append_split (low high : List KVec)
    (hndL : low.Nodup) (hndH : high.Nodup)
    (hdisj : ∀ k ∈ low, k ∉ high)
    (u : KVec → C3) :
    abcStrainQuad (low ++ high) u =
      abcStrainQuad low u + abcStrainQuad high u + 2 * abcStrainCross low high u u := by
  let f : KVec → KVec → Rat := fun k p =>
    c3RealInner (u k) (cMatMulC3 (strainABCHat p) (u (kSub k p)))
  have hmem_split (k' : KVec) (x : Rat) :
      (if k' ∈ low ++ high then x else 0) =
        (if k' ∈ low then x else 0) + (if k' ∈ high then x else 0) := by
    simp only [List.mem_append]
    by_cases h1 : k' ∈ low
    · have h2 : k' ∉ high := hdisj k' h1
      simp only [h1, h2, true_or, ↓reduceIte]; grind
    · by_cases h2 : k' ∈ high
      · simp only [h1, h2, or_true, ↓reduceIte]; grind
      · simp only [h1, h2, or_self, ↓reduceIte]; grind
  have h1 := strain_foldr_split_inner (low ++ high) (fun k' => k' ∈ low ++ high) f
  have h2 := strain_foldr_split_inner low (fun k' => k' ∈ low) f
  have h3 := strain_foldr_split_inner high (fun k' => k' ∈ high) f
  have h4 := strain_foldr_split_inner low (fun k' => k' ∈ high) f
  have h5 := strain_foldr_split_inner high (fun k' => k' ∈ low) f
  have hsym := strain_cross_symm low high hndL hndH u u
  change (low ++ high).foldr (fun k acc =>
      shell1Modes.foldr (fun p acc2 => if kSub k p ∈ low ++ high then f k p + acc2 else acc2) acc) 0 = _
  rw [h1, foldr_add_append]
  have hlow_part :
      low.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ low ++ high then f k p else 0) + acc2) 0 + acc) 0 =
      low.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ low then f k p else 0) + acc2) 0 + acc) 0 +
      low.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ high then f k p else 0) + acc2) 0 + acc) 0 := by
    rw [← foldr_add_add]
    apply foldr_add_congr
    intro k _
    rw [← foldr_add_add]
    apply foldr_add_congr
    intro p _
    exact hmem_split (kSub k p) (f k p)
  have hhigh_part :
      high.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ low ++ high then f k p else 0) + acc2) 0 + acc) 0 =
      high.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ low then f k p else 0) + acc2) 0 + acc) 0 +
      high.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ high then f k p else 0) + acc2) 0 + acc) 0 := by
    rw [← foldr_add_add]
    apply foldr_add_congr
    intro k _
    rw [← foldr_add_add]
    apply foldr_add_congr
    intro p _
    exact hmem_split (kSub k p) (f k p)
  rw [hlow_part, hhigh_part]
  change _ =
    low.foldr (fun k acc =>
      shell1Modes.foldr (fun p acc2 => if kSub k p ∈ low then f k p + acc2 else acc2) acc) 0 +
    high.foldr (fun k acc =>
      shell1Modes.foldr (fun p acc2 => if kSub k p ∈ high then f k p + acc2 else acc2) acc) 0 +
    2 * abcStrainCross low high u u
  rw [← h2, ← h3, ← h4, ← h5]
  have hsym_eq :
      high.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 => if kSub k p ∈ low then f k p + acc2 else acc2) acc) 0 =
      low.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 => if kSub k p ∈ high then f k p + acc2 else acc2) acc) 0 :=
    hsym.symm
  have h4_eq :
      abcStrainCross low high u u =
      low.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 => if kSub k p ∈ high then f k p + acc2 else acc2) acc) 0 := rfl
  rw [hsym_eq, h4_eq]
  grind

private theorem shell123Modes_nodup : shell123Modes.Nodup := by decide
private theorem shell123Modes_normSq_le_3 : ∀ k ∈ shell123Modes, kNormSq k ≤ 3 := by decide

private theorem shell123Modes_disj_tail (tailModes : List KVec)
    (htail : ∀ k ∈ tailModes, 4 ≤ kNormSq k) :
    ∀ k ∈ shell123Modes, k ∉ tailModes := by
  intro k hk hmem
  have h1 := shell123Modes_normSq_le_3 k hk
  have h2 := htail k hmem
  grind

private theorem tailWeight_pos (k : KVec) (hk : 4 ≤ kNormSq k) : 0 < tailWeight k := by
  simp only [tailWeight]
  by_cases h4 : kNormSq k = 4
  · simp only [h4, ↓reduceIte]; grind
  · by_cases h5 : kNormSq k = 5
    · simp only [h5, ↓reduceIte]; grind
    · by_cases h6 : kNormSq k = 6
      · simp only [h6, ↓reduceIte]; grind
      · simp only [h4, h5, h6, ↓reduceIte]
        exact int_cast_lt_rat (by grind)

private theorem tailWeight_eq_normSq_of_ge_8 (k : KVec) (hk : 8 ≤ kNormSq k) :
    tailWeight k = (kNormSq k : Rat) := by
  simp only [tailWeight]
  have h4 : kNormSq k ≠ 4 := by grind
  have h5 : kNormSq k ≠ 5 := by grind
  have h6 : kNormSq k ≠ 6 := by grind
  simp only [h4, h5, h6, ↓reduceIte]

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by grind
    have h := Int.mul_nonneg hnx hnx
    grind

private theorem int_abs_le_2_of_sq_le_7 (x : Int) (h : x * x ≤ 7) : -2 ≤ x ∧ x ≤ 2 := by
  constructor
  · by_cases hlt : x ≤ -3
    · have h1 : 3 ≤ -x := by grind
      have h2 : (9 : Int) ≤ (-x) * (-x) := Int.mul_le_mul h1 h1 (by decide) (by grind)
      grind
    · grind
  · by_cases hgt : 3 ≤ x
    · have h2 : (9 : Int) ≤ x * x := Int.mul_le_mul hgt hgt (by decide) (by grind)
      grind
    · grind

private theorem int_abs_le_3_of_sq_le_11 (x : Int) (h : x * x ≤ 11) : -3 ≤ x ∧ x ≤ 3 := by
  constructor
  · by_cases hlt : x ≤ -4
    · have h1 : 4 ≤ -x := by grind
      have h2 : (16 : Int) ≤ (-x) * (-x) := Int.mul_le_mul h1 h1 (by decide) (by grind)
      grind
    · grind
  · by_cases hgt : 4 ≤ x
    · have h2 : (16 : Int) ≤ x * x := Int.mul_le_mul hgt hgt (by decide) (by grind)
      grind
    · grind

private theorem no_kVec_normSq_7 (q : KVec) : kNormSq q ≠ 7 := by
  intro h7
  have hsq : q.1 * q.1 + q.2.1 * q.2.1 + q.2.2 * q.2.2 = 7 := h7
  have s1 := int_sq_nonneg q.1
  have s2 := int_sq_nonneg q.2.1
  have s3 := int_sq_nonneg q.2.2
  have b1 := int_abs_le_2_of_sq_le_7 q.1 (by grind)
  have b2 := int_abs_le_2_of_sq_le_7 q.2.1 (by grind)
  have b3 := int_abs_le_2_of_sq_le_7 q.2.2 (by grind)
  have hfin : ∀ a ∈ ([-2, -1, 0, 1, 2] : List Int),
              ∀ b ∈ ([-2, -1, 0, 1, 2] : List Int),
              ∀ c ∈ ([-2, -1, 0, 1, 2] : List Int),
              kNormSq (a, b, c) ≠ 7 := by decide
  have hm1 : q.1 ∈ ([-2, -1, 0, 1, 2] : List Int) := by simp; grind
  have hm2 : q.2.1 ∈ ([-2, -1, 0, 1, 2] : List Int) := by simp; grind
  have hm3 : q.2.2 ∈ ([-2, -1, 0, 1, 2] : List Int) := by simp; grind
  exact hfin q.1 hm1 q.2.1 hm2 q.2.2 hm3 h7

private theorem kNormSq_sub_ge_8_of_ge_12 (q p : KVec)
    (hq : 12 ≤ kNormSq q) (hp : p ∈ shell1Modes) :
    8 ≤ kNormSq (kSub q p) := by
  by_cases h8 : 8 ≤ kNormSq (kSub q p)
  · exact h8
  · exfalso
    have hne7 : kNormSq (kSub q p) ≠ 7 := no_kVec_normSq_7 (kSub q p)
    have hle6 : kNormSq (kSub q p) ≤ 6 := by grind
    let r := kSub q p
    have hr : r.1 * r.1 + r.2.1 * r.2.1 + r.2.2 * r.2.2 ≤ 6 := hle6
    have s1 := int_sq_nonneg r.1
    have s2 := int_sq_nonneg r.2.1
    have s3 := int_sq_nonneg r.2.2
    have b1 := int_abs_le_2_of_sq_le_7 r.1 (by grind)
    have b2 := int_abs_le_2_of_sq_le_7 r.2.1 (by grind)
    have b3 := int_abs_le_2_of_sq_le_7 r.2.2 (by grind)
    simp only [shell1Modes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [r, kSub, kNormSq] at hr b1 b2 b3 hq
      grind

/-- Vertex-weighted edge Young inequality for `p ∈ shell1Modes`, `|k|² ≥ 4`, `|k-p|² ≥ 4`:
    `Re⟨a, S_ABC(p) b⟩ ≤ (17/96) * (w(k)/w(k-p)) * ‖a‖² + (17/96) * (w(k-p)/w(k)) * ‖b‖²`
    since `4 * (17/96) * (17/12) = 289/288 ≥ 1`. -/
private theorem strain_weighted_edge_young (p : KVec) (hp : p ∈ shell1Modes)
    (k : KVec) (hk : 4 ≤ kNormSq k) (hkp : 4 ≤ kNormSq (kSub k p)) (a b : C3) :
    c3RealInner a (cMatMulC3 (strainABCHat p) b) ≤
      (17 / 96 : Rat) * (tailWeight k / tailWeight (kSub k p)) * c3NormSq a +
      (17 / 96 : Rat) * (tailWeight (kSub k p) / tailWeight k) * c3NormSq b := by
  have hwk : 0 < tailWeight k := tailWeight_pos k hk
  have hwkp : 0 < tailWeight (kSub k p) := tailWeight_pos (kSub k p) hkp
  have hne1 : tailWeight k ≠ 0 := by grind
  have hne2 : tailWeight (kSub k p) ≠ 0 := by grind
  let t : Rat := (17 / 96 : Rat) * (tailWeight k / tailWeight (kSub k p))
  let s : Rat := (17 / 12 : Rat) * (tailWeight (kSub k p) / tailWeight k)
  have ht : 0 < t := rat_mul_pos_core (by grind) (rat_div_pos_core hwk hwkp)
  have hprod : (tailWeight k / tailWeight (kSub k p)) * (tailWeight (kSub k p) / tailWeight k) = 1 := by
    rw [Rat.div_def, Rat.div_def]
    calc
      tailWeight k * (tailWeight (kSub k p))⁻¹ * (tailWeight (kSub k p) * (tailWeight k)⁻¹)
          = (tailWeight k * (tailWeight k)⁻¹) * (tailWeight (kSub k p) * (tailWeight (kSub k p))⁻¹) := by grind
      _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ hne1, Rat.mul_inv_cancel _ hne2]
      _ = 1 := by grind
  have hts : 1 ≤ 4 * t * s := by
    have heq : 4 * t * s = (289 / 288 : Rat) *
        ((tailWeight k / tailWeight (kSub k p)) * (tailWeight (kSub k p) / tailWeight k)) := by
      simp only [t, s]; grind
    rw [heq, hprod]
    grind
  have hy := c3RealInner_young a (cMatMulC3 (strainABCHat p) b) t s ht hts
  have hop := strainABCHat_normSq_le p hp b
  have hs_nn : 0 ≤ (17 / 96 : Rat) * (tailWeight (kSub k p) / tailWeight k) :=
    Rat.mul_nonneg (by grind) (Rat.le_of_lt (rat_div_pos_core hwkp hwk))
  have hs_le : s * c3NormSq (cMatMulC3 (strainABCHat p) b) ≤
      (17 / 96 : Rat) * (tailWeight (kSub k p) / tailWeight k) * c3NormSq b := by
    have hmul := rat_mul_le_of_nonneg_left hs_nn hop
    simp only [s]; grind
  grind

/-- Tight asymmetric cross-shell Young bound for `(2 ↔ 5)` and `(3 ↔ 6)` edges:
    `2 * Re⟨a, S_ABC(p) b⟩ ≤ (53/1000) * ‖a‖² + (12/5) * ‖b‖²`
    since `(53/1000) * (12/5) = 159/1250 ≥ 1/8`. -/
private theorem strain_cross_edge_young_39 (p : KVec) (hp : p ∈ shell1Modes) (a b : C3) :
    2 * c3RealInner a (cMatMulC3 (strainABCHat p) b) ≤
      (53 / 1000 : Rat) * c3NormSq a + (12 / 5 : Rat) * c3NormSq b := by
  have hy := c3RealInner_young a (cMatMulC3 (strainABCHat p) b) (53 / 2000) (48 / 5)
    (by grind) (by grind)
  have hop := strainABCHat_normSq_le p hp b
  grind

private def tailNeighborInvSum (q : KVec) : Rat :=
  shell1Modes.foldr (fun p s =>
    (if 4 ≤ kNormSq (kSub q p) then (1 : Rat) / tailWeight (kSub q p) else 0) + s) 0

private def tailPointwiseCoeff (q : KVec) : Rat :=
  (17 / 48 : Rat) * tailWeight q * tailNeighborInvSum q +
    (if kNormSq q = 5 ∨ kNormSq q = 6 then (12 / 5 : Rat) else 0)

private def intAbs (x : Int) : Int := if 0 ≤ x then x else -x

private theorem intAbs_sq (x : Int) : intAbs x * intAbs x = x * x := by
  simp only [intAbs]
  by_cases h : 0 ≤ x
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; grind

private theorem tailNeighborInvSum_term_eq (u v : KVec) (h : kNormSq u = kNormSq v) :
    (if 4 ≤ kNormSq u then (1 : Rat) / tailWeight u else 0) =
    (if 4 ≤ kNormSq v then (1 : Rat) / tailWeight v else 0) := by
  simp only [tailWeight, h]

private theorem tailNeighborInvSum_swap12 (a b c : Int) :
    tailNeighborInvSum (a, b, c) = tailNeighborInvSum (b, a, c) := by
  simp only [tailNeighborInvSum, shell1Modes, List.foldr_cons, List.foldr_nil]
  have e1 := tailNeighborInvSum_term_eq (kSub (a, b, c) (1, 0, 0)) (kSub (b, a, c) (0, 1, 0)) (by simp only [kSub, kNormSq]; grind)
  have e2 := tailNeighborInvSum_term_eq (kSub (a, b, c) (-1, 0, 0)) (kSub (b, a, c) (0, -1, 0)) (by simp only [kSub, kNormSq]; grind)
  have e3 := tailNeighborInvSum_term_eq (kSub (a, b, c) (0, 1, 0)) (kSub (b, a, c) (1, 0, 0)) (by simp only [kSub, kNormSq]; grind)
  have e4 := tailNeighborInvSum_term_eq (kSub (a, b, c) (0, -1, 0)) (kSub (b, a, c) (-1, 0, 0)) (by simp only [kSub, kNormSq]; grind)
  have e5 := tailNeighborInvSum_term_eq (kSub (a, b, c) (0, 0, 1)) (kSub (b, a, c) (0, 0, 1)) (by simp only [kSub, kNormSq]; grind)
  have e6 := tailNeighborInvSum_term_eq (kSub (a, b, c) (0, 0, -1)) (kSub (b, a, c) (0, 0, -1)) (by simp only [kSub, kNormSq]; grind)
  rw [e1, e2, e3, e4, e5, e6]
  grind

private theorem tailNeighborInvSum_swap23 (a b c : Int) :
    tailNeighborInvSum (a, b, c) = tailNeighborInvSum (a, c, b) := by
  simp only [tailNeighborInvSum, shell1Modes, List.foldr_cons, List.foldr_nil]
  have e1 := tailNeighborInvSum_term_eq (kSub (a, b, c) (1, 0, 0)) (kSub (a, c, b) (1, 0, 0)) (by simp only [kSub, kNormSq]; grind)
  have e2 := tailNeighborInvSum_term_eq (kSub (a, b, c) (-1, 0, 0)) (kSub (a, c, b) (-1, 0, 0)) (by simp only [kSub, kNormSq]; grind)
  have e3 := tailNeighborInvSum_term_eq (kSub (a, b, c) (0, 1, 0)) (kSub (a, c, b) (0, 0, 1)) (by simp only [kSub, kNormSq]; grind)
  have e4 := tailNeighborInvSum_term_eq (kSub (a, b, c) (0, -1, 0)) (kSub (a, c, b) (0, 0, -1)) (by simp only [kSub, kNormSq]; grind)
  have e5 := tailNeighborInvSum_term_eq (kSub (a, b, c) (0, 0, 1)) (kSub (a, c, b) (0, 1, 0)) (by simp only [kSub, kNormSq]; grind)
  have e6 := tailNeighborInvSum_term_eq (kSub (a, b, c) (0, 0, -1)) (kSub (a, c, b) (0, -1, 0)) (by simp only [kSub, kNormSq]; grind)
  rw [e1, e2, e3, e4, e5, e6]
  grind

private theorem tailPointwiseCoeff_swap12 (a b c : Int) :
    tailPointwiseCoeff (a, b, c) = tailPointwiseCoeff (b, a, c) := by
  have hns : kNormSq (a, b, c) = kNormSq (b, a, c) := by simp only [kNormSq]; grind
  simp only [tailPointwiseCoeff, tailWeight, tailNeighborInvSum_swap12, hns]

private theorem tailPointwiseCoeff_swap23 (a b c : Int) :
    tailPointwiseCoeff (a, b, c) = tailPointwiseCoeff (a, c, b) := by
  have hns : kNormSq (a, b, c) = kNormSq (a, c, b) := by simp only [kNormSq]; grind
  simp only [tailPointwiseCoeff, tailWeight, tailNeighborInvSum_swap23, hns]

private theorem tailNeighborInvSum_abs_eq (q : KVec) :
    tailNeighborInvSum q = tailNeighborInvSum (intAbs q.1, intAbs q.2.1, intAbs q.2.2) := by
  rcases q with ⟨x, y, z⟩
  have hflipX : ∀ (a b c : Int),
      tailNeighborInvSum (-a, b, c) = tailNeighborInvSum (a, b, c) := by
    intro a b c
    simp only [tailNeighborInvSum, shell1Modes, List.foldr_cons, List.foldr_nil]
    have e1 := tailNeighborInvSum_term_eq (kSub (-a, b, c) (1, 0, 0)) (kSub (a, b, c) (-1, 0, 0)) (by simp only [kSub, kNormSq]; grind)
    have e2 := tailNeighborInvSum_term_eq (kSub (-a, b, c) (-1, 0, 0)) (kSub (a, b, c) (1, 0, 0)) (by simp only [kSub, kNormSq]; grind)
    have e3 := tailNeighborInvSum_term_eq (kSub (-a, b, c) (0, 1, 0)) (kSub (a, b, c) (0, 1, 0)) (by simp only [kSub, kNormSq]; grind)
    have e4 := tailNeighborInvSum_term_eq (kSub (-a, b, c) (0, -1, 0)) (kSub (a, b, c) (0, -1, 0)) (by simp only [kSub, kNormSq]; grind)
    have e5 := tailNeighborInvSum_term_eq (kSub (-a, b, c) (0, 0, 1)) (kSub (a, b, c) (0, 0, 1)) (by simp only [kSub, kNormSq]; grind)
    have e6 := tailNeighborInvSum_term_eq (kSub (-a, b, c) (0, 0, -1)) (kSub (a, b, c) (0, 0, -1)) (by simp only [kSub, kNormSq]; grind)
    rw [e1, e2, e3, e4, e5, e6]
    grind
  have hflipY : ∀ (a b c : Int),
      tailNeighborInvSum (a, -b, c) = tailNeighborInvSum (a, b, c) := by
    intro a b c
    simp only [tailNeighborInvSum, shell1Modes, List.foldr_cons, List.foldr_nil]
    have e1 := tailNeighborInvSum_term_eq (kSub (a, -b, c) (1, 0, 0)) (kSub (a, b, c) (1, 0, 0)) (by simp only [kSub, kNormSq]; grind)
    have e2 := tailNeighborInvSum_term_eq (kSub (a, -b, c) (-1, 0, 0)) (kSub (a, b, c) (-1, 0, 0)) (by simp only [kSub, kNormSq]; grind)
    have e3 := tailNeighborInvSum_term_eq (kSub (a, -b, c) (0, 1, 0)) (kSub (a, b, c) (0, -1, 0)) (by simp only [kSub, kNormSq]; grind)
    have e4 := tailNeighborInvSum_term_eq (kSub (a, -b, c) (0, -1, 0)) (kSub (a, b, c) (0, 1, 0)) (by simp only [kSub, kNormSq]; grind)
    have e5 := tailNeighborInvSum_term_eq (kSub (a, -b, c) (0, 0, 1)) (kSub (a, b, c) (0, 0, 1)) (by simp only [kSub, kNormSq]; grind)
    have e6 := tailNeighborInvSum_term_eq (kSub (a, -b, c) (0, 0, -1)) (kSub (a, b, c) (0, 0, -1)) (by simp only [kSub, kNormSq]; grind)
    rw [e1, e2, e3, e4, e5, e6]
    grind
  have hflipZ : ∀ (a b c : Int),
      tailNeighborInvSum (a, b, -c) = tailNeighborInvSum (a, b, c) := by
    intro a b c
    simp only [tailNeighborInvSum, shell1Modes, List.foldr_cons, List.foldr_nil]
    have e1 := tailNeighborInvSum_term_eq (kSub (a, b, -c) (1, 0, 0)) (kSub (a, b, c) (1, 0, 0)) (by simp only [kSub, kNormSq]; grind)
    have e2 := tailNeighborInvSum_term_eq (kSub (a, b, -c) (-1, 0, 0)) (kSub (a, b, c) (-1, 0, 0)) (by simp only [kSub, kNormSq]; grind)
    have e3 := tailNeighborInvSum_term_eq (kSub (a, b, -c) (0, 1, 0)) (kSub (a, b, c) (0, 1, 0)) (by simp only [kSub, kNormSq]; grind)
    have e4 := tailNeighborInvSum_term_eq (kSub (a, b, -c) (0, -1, 0)) (kSub (a, b, c) (0, -1, 0)) (by simp only [kSub, kNormSq]; grind)
    have e5 := tailNeighborInvSum_term_eq (kSub (a, b, -c) (0, 0, 1)) (kSub (a, b, c) (0, 0, -1)) (by simp only [kSub, kNormSq]; grind)
    have e6 := tailNeighborInvSum_term_eq (kSub (a, b, -c) (0, 0, -1)) (kSub (a, b, c) (0, 0, 1)) (by simp only [kSub, kNormSq]; grind)
    rw [e1, e2, e3, e4, e5, e6]
    grind
  have hx_eq : tailNeighborInvSum (x, y, z) = tailNeighborInvSum (intAbs x, y, z) := by
    simp only [intAbs]
    by_cases hx : 0 ≤ x
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
      exact (hflipX x y z).symm
  have hy_eq : tailNeighborInvSum (intAbs x, y, z) = tailNeighborInvSum (intAbs x, intAbs y, z) := by
    simp only [intAbs]
    by_cases hy : 0 ≤ y
    · simp only [hy, ↓reduceIte]
    · simp only [hy, ↓reduceIte]
      exact (hflipY (if 0 ≤ x then x else -x) y z).symm
  have hz_eq : tailNeighborInvSum (intAbs x, intAbs y, z) =
      tailNeighborInvSum (intAbs x, intAbs y, intAbs z) := by
    simp only [intAbs]
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte]
    · simp only [hz, ↓reduceIte]
      exact (hflipZ (if 0 ≤ x then x else -x) (if 0 ≤ y then y else -y) z).symm
  rw [hx_eq, hy_eq, hz_eq]

private theorem tailPointwiseCoeff_le_sorted_4_11 (a b c : Int)
    (ha : 0 ≤ a ∧ a ≤ 3) (hb : 0 ≤ b ∧ b ≤ 3) (hc : 0 ≤ c ∧ c ≤ 3)
    (hord : c ≤ b ∧ b ≤ a) (hlo : 4 ≤ kNormSq (a, b, c)) (hhi : kNormSq (a, b, c) ≤ 11) :
    tailPointwiseCoeff (a, b, c) ≤ nuCertAll39 * (kNormSq (a, b, c) : Rat) := by
  have hcases :
      (a, b, c) = (2, 0, 0) ∨
      (a, b, c) = (2, 1, 0) ∨
      (a, b, c) = (2, 1, 1) ∨
      (a, b, c) = (2, 2, 0) ∨
      (a, b, c) = (2, 2, 1) ∨
      (a, b, c) = (3, 0, 0) ∨
      (a, b, c) = (3, 1, 0) ∨
      (a, b, c) = (3, 1, 1) := by
    have hfin : ∀ a ∈ ([0, 1, 2, 3] : List Int),
                ∀ b ∈ ([0, 1, 2, 3] : List Int),
                ∀ c ∈ ([0, 1, 2, 3] : List Int),
                c ≤ b → b ≤ a → 4 ≤ kNormSq (a, b, c) → kNormSq (a, b, c) ≤ 11 →
                (a, b, c) = (2, 0, 0) ∨ (a, b, c) = (2, 1, 0) ∨
                (a, b, c) = (2, 1, 1) ∨ (a, b, c) = (2, 2, 0) ∨
                (a, b, c) = (2, 2, 1) ∨ (a, b, c) = (3, 0, 0) ∨
                (a, b, c) = (3, 1, 0) ∨ (a, b, c) = (3, 1, 1) := by decide
    exact hfin a (by simp; grind) b (by simp; grind) c (by simp; grind) hord.1 hord.2 hlo hhi
  rcases hcases with heq | heq | heq | heq | heq | heq | heq | heq <;>
  · rw [heq]
    simp only [tailPointwiseCoeff, tailNeighborInvSum, tailWeight, shell1Modes,
      List.foldr_cons, List.foldr_nil, kSub, kNormSq, nuCertAll39]
    grind

private theorem tailPointwiseCoeff_le_fin_4_11 (a b c : Int)
    (ha : 0 ≤ a ∧ a ≤ 3) (hb : 0 ≤ b ∧ b ≤ 3) (hc : 0 ≤ c ∧ c ≤ 3)
    (hlo : 4 ≤ kNormSq (a, b, c)) (hhi : kNormSq (a, b, c) ≤ 11) :
    tailPointwiseCoeff (a, b, c) ≤ nuCertAll39 * (kNormSq (a, b, c) : Rat) := by
  have hns_s12 : ∀ (x y z : Int), kNormSq (x, y, z) = kNormSq (y, x, z) := by
    intro x y z; simp only [kNormSq]; grind
  have hns_s23 : ∀ (x y z : Int), kNormSq (x, y, z) = kNormSq (x, z, y) := by
    intro x y z; simp only [kNormSq]; grind
  by_cases h1 : b ≤ a
  · by_cases h2 : c ≤ b
    · exact tailPointwiseCoeff_le_sorted_4_11 a b c ha hb hc ⟨h2, h1⟩ hlo hhi
    · by_cases h3 : c ≤ a
      · rw [tailPointwiseCoeff_swap23, hns_s23]
        exact tailPointwiseCoeff_le_sorted_4_11 a c b ha hc hb ⟨by grind, h3⟩
          (by rw [← hns_s23]; exact hlo) (by rw [← hns_s23]; exact hhi)
      · rw [tailPointwiseCoeff_swap23, tailPointwiseCoeff_swap12, hns_s23, hns_s12]
        exact tailPointwiseCoeff_le_sorted_4_11 c a b hc ha hb ⟨h1, by grind⟩
          (by rw [← hns_s12, ← hns_s23]; exact hlo) (by rw [← hns_s12, ← hns_s23]; exact hhi)
  · by_cases h2 : c ≤ a
    · rw [tailPointwiseCoeff_swap12, hns_s12]
      exact tailPointwiseCoeff_le_sorted_4_11 b a c hb ha hc ⟨h2, by grind⟩
        (by rw [← hns_s12]; exact hlo) (by rw [← hns_s12]; exact hhi)
    · by_cases h3 : c ≤ b
      · rw [tailPointwiseCoeff_swap12, tailPointwiseCoeff_swap23, hns_s12, hns_s23]
        exact tailPointwiseCoeff_le_sorted_4_11 b c a hb hc ha ⟨by grind, h3⟩
          (by rw [← hns_s23, ← hns_s12]; exact hlo) (by rw [← hns_s23, ← hns_s12]; exact hhi)
      · rw [tailPointwiseCoeff_swap12, tailPointwiseCoeff_swap23, tailPointwiseCoeff_swap12,
          hns_s12, hns_s23, hns_s12]
        exact tailPointwiseCoeff_le_sorted_4_11 c b a hc hb ha ⟨by grind, by grind⟩
          (by rw [← hns_s12, ← hns_s23, ← hns_s12]; exact hlo)
          (by rw [← hns_s12, ← hns_s23, ← hns_s12]; exact hhi)

private theorem tailPointwiseCoeff_le_nu333_over_500 (q : KVec) (hq : 4 ≤ kNormSq q) :
    tailPointwiseCoeff q ≤ nuCertAll39 * (kNormSq q : Rat) := by
  by_cases h12 : 12 ≤ kNormSq q
  · have hno56 : ¬(kNormSq q = 5 ∨ kNormSq q = 6) := by grind
    have hwq : tailWeight q = (kNormSq q : Rat) := tailWeight_eq_normSq_of_ge_8 q (by grind)
    have hsum_le : tailNeighborInvSum q ≤ (6 / 8 : Rat) := by
      have hterm_le : ∀ p ∈ shell1Modes,
          (if 4 ≤ kNormSq (kSub q p) then (1 : Rat) / tailWeight (kSub q p) else 0) ≤ (1 / 8 : Rat) := by
        intro p hp
        have h8 := kNormSq_sub_ge_8_of_ge_12 q p h12 hp
        have h4 : 4 ≤ kNormSq (kSub q p) := by grind
        have hw := tailWeight_eq_normSq_of_ge_8 (kSub q p) h8
        simp only [h4, ↓reduceIte, hw]
        have h8r : (8 : Rat) ≤ (kNormSq (kSub q p) : Rat) := int_cast_le_rat h8
        have hpos : 0 < (kNormSq (kSub q p) : Rat) := by grind
        have hinv_nn : 0 ≤ ((kNormSq (kSub q p) : Rat))⁻¹ :=
          Rat.le_of_lt (by simpa [Rat.div_def] using rat_div_pos_core (by decide : (0 : Rat) < 1) hpos)
        have hmul : 0 ≤ ((kNormSq (kSub q p) : Rat) - 8) * ((kNormSq (kSub q p) : Rat))⁻¹ :=
          Rat.mul_nonneg (by grind) hinv_nn
        rw [Rat.div_def]
        have hcancel : (kNormSq (kSub q p) : Rat) * ((kNormSq (kSub q p) : Rat))⁻¹ = 1 :=
          Rat.mul_inv_cancel _ (by grind)
        grind
      have hle := foldr_add_le shell1Modes _ (fun _ => (1 / 8 : Rat)) hterm_le
      have hconst : shell1Modes.foldr (fun _ s => (1 / 8 : Rat) + s) 0 = (6 / 8 : Rat) := by
        simp only [shell1Modes, List.foldr_cons, List.foldr_nil]
        grind
      rw [hconst] at hle
      exact hle
    have hq_nn : 0 ≤ (17 / 48 : Rat) * (kNormSq q : Rat) :=
      Rat.mul_nonneg (by grind) (int_cast_le_rat (by grind))
    have hmul := rat_mul_le_of_nonneg_left hq_nn hsum_le
    simp only [tailPointwiseCoeff, hno56, ↓reduceIte, hwq, nuCertAll39]
    have hq_r : (12 : Rat) ≤ (kNormSq q : Rat) := int_cast_le_rat h12
    have hgap := Rat.mul_nonneg (show 0 ≤ (333 / 500 : Rat) - (17 / 64 : Rat) by grind)
      (show 0 ≤ (kNormSq q : Rat) by grind)
    grind
  · have hle11 : kNormSq q ≤ 11 := by grind
    have hsq : q.1 * q.1 + q.2.1 * q.2.1 + q.2.2 * q.2.2 ≤ 11 := hle11
    have s1 := int_sq_nonneg q.1
    have s2 := int_sq_nonneg q.2.1
    have s3 := int_sq_nonneg q.2.2
    have b1 := int_abs_le_3_of_sq_le_11 q.1 (by grind)
    have b2 := int_abs_le_3_of_sq_le_11 q.2.1 (by grind)
    have b3 := int_abs_le_3_of_sq_le_11 q.2.2 (by grind)
    have hns_abs : kNormSq (intAbs q.1, intAbs q.2.1, intAbs q.2.2) = kNormSq q := by
      simp only [kNormSq, intAbs_sq]
    have hcoeff_abs : tailPointwiseCoeff q =
        tailPointwiseCoeff (intAbs q.1, intAbs q.2.1, intAbs q.2.2) := by
      simp only [tailPointwiseCoeff, tailWeight, hns_abs]
      rw [tailNeighborInvSum_abs_eq q]
    rw [hcoeff_abs, ← hns_abs]
    have ha : 0 ≤ intAbs q.1 ∧ intAbs q.1 ≤ 3 := by simp only [intAbs]; grind
    have hb : 0 ≤ intAbs q.2.1 ∧ intAbs q.2.1 ≤ 3 := by simp only [intAbs]; grind
    have hc : 0 ≤ intAbs q.2.2 ∧ intAbs q.2.2 ≤ 3 := by simp only [intAbs]; grind
    exact tailPointwiseCoeff_le_fin_4_11 (intAbs q.1) (intAbs q.2.1) (intAbs q.2.2) ha hb hc
      (by rw [hns_abs]; exact hq) (by rw [hns_abs]; exact hle11)

private theorem abcStrainQuad_weighted_tail_upper (tailModes : List KVec) (hnd : tailModes.Nodup)
    (htail : ∀ k ∈ tailModes, 4 ≤ kNormSq k) (u : KVec → C3) :
    abcStrainQuad tailModes u ≤
      tailModes.foldr (fun k acc =>
        (17 / 48 : Rat) * tailWeight k * tailNeighborInvSum k * c3NormSq (u k) + acc) 0 := by
  let f : KVec → KVec → Rat := fun k p =>
    c3RealInner (u k) (cMatMulC3 (strainABCHat p) (u (kSub k p)))
  let gL : KVec → KVec → Rat := fun k k' =>
    (17 / 96 : Rat) * (tailWeight k / tailWeight k') * c3NormSq (u k)
  let gR : KVec → KVec → Rat := fun k k' =>
    (17 / 96 : Rat) * (tailWeight k' / tailWeight k) * c3NormSq (u k')
  have hsplit := strain_foldr_split_inner tailModes (fun k' => k' ∈ tailModes) f
  have hstep1 :
      abcStrainQuad tailModes u ≤
        tailModes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes then gL k (kSub k p) else 0) + acc2) 0 + acc) 0 +
        tailModes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes then gR k (kSub k p) else 0) + acc2) 0 + acc) 0 := by
    rw [← foldr_add_add]
    change tailModes.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 => if kSub k p ∈ tailModes then f k p + acc2 else acc2) acc) 0 ≤ _
    rw [hsplit]
    apply foldr_add_le
    intro k hk
    rw [← foldr_add_add]
    apply foldr_add_le
    intro p hp
    by_cases hm : kSub k p ∈ tailModes
    · simp only [hm, ↓reduceIte, f, gL, gR]
      exact strain_weighted_edge_young p hp k (htail k hk) (htail (kSub k p) hm) (u k) (u (kSub k p))
    · simp only [hm, ↓reduceIte]; grind
  have hswapR :
      tailModes.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ tailModes then gR k (kSub k p) else 0) + acc2) 0 + acc) 0 =
      tailModes.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ tailModes then gL k (kSub k p) else 0) + acc2) 0 + acc) 0 := by
    exact foldr_edge_swap tailModes tailModes hnd hnd gR
  rw [hswapR] at hstep1
  have hdouble :
      tailModes.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ tailModes then gL k (kSub k p) else 0) + acc2) 0 + acc) 0 +
      tailModes.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ tailModes then gL k (kSub k p) else 0) + acc2) 0 + acc) 0 ≤
      tailModes.foldr (fun k acc =>
        (17 / 48 : Rat) * tailWeight k * tailNeighborInvSum k * c3NormSq (u k) + acc) 0 := by
    rw [← foldr_add_add]
    apply foldr_add_le
    intro k hk
    have hpull :
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ tailModes then gL k (kSub k p) else 0) + acc2) 0 =
        ((17 / 96 : Rat) * tailWeight k * c3NormSq (u k)) *
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes then (1 : Rat) / tailWeight (kSub k p) else 0) + acc2) 0 := by
      rw [← foldr_add_const_mul]
      apply foldr_add_congr
      intro p _
      by_cases hm : kSub k p ∈ tailModes
      · simp only [hm, ↓reduceIte, gL, Rat.div_def]; grind
      · simp only [hm, ↓reduceIte]; grind
    have hmono :
        shell1Modes.foldr (fun p acc2 =>
          (if kSub k p ∈ tailModes then (1 : Rat) / tailWeight (kSub k p) else 0) + acc2) 0 ≤
        tailNeighborInvSum k := by
      apply foldr_add_le
      intro p _
      by_cases hm : kSub k p ∈ tailModes
      · have h4 : 4 ≤ kNormSq (kSub k p) := htail (kSub k p) hm
        simp only [hm, h4, ↓reduceIte]
        grind
      · by_cases h4 : 4 ≤ kNormSq (kSub k p)
        · simp only [hm, h4, ↓reduceIte]
          exact Rat.le_of_lt (rat_div_pos_core (by decide) (tailWeight_pos (kSub k p) h4))
        · simp only [hm, h4, ↓reduceIte]; grind
    have hcoeff_nn : 0 ≤ (17 / 96 : Rat) * tailWeight k * c3NormSq (u k) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) (Rat.le_of_lt (tailWeight_pos k (htail k hk))))
        (c3NormSq_nonneg (u k))
    have hmul := rat_mul_le_of_nonneg_left hcoeff_nn hmono
    rw [hpull]
    grind
  grind

-- -----------------------------------------------------------------------------
-- 3. Public Theorem 1: Vertex-Weighted Tail + Boundary (5,6) Reserve Bound
-- -----------------------------------------------------------------------------

/-- (1) Pure-rational vertex-weighted tail bound plus `(5,6)` cross-shell reserve
    for ANY finite `Nodup` list `tailModes` with `∀ k ∈ tailModes, 4 ≤ kNormSq k`:
    `abcStrainQuad tailModes u + (12/5) * ∑_{q ∈ tailModes, |q|² ∈ {5,6}} ‖u(q)‖² ≤ (333/500) * modeDiss tailModes u`. -/
theorem abc_strain_weighted_tail_pointwise_bound
    (tailModes : List KVec) (hnd : tailModes.Nodup)
    (htail : ∀ k ∈ tailModes, 4 ≤ kNormSq k)
    (u : KVec → C3) :
    abcStrainQuad tailModes u +
      (12 / 5 : Rat) * tailModes.foldr (fun q acc =>
        (if kNormSq q = 5 ∨ kNormSq q = 6 then c3NormSq (u q) else 0) + acc) 0 ≤
    nuCertAll39 * modeDiss tailModes u := by
  have hupper := abcStrainQuad_weighted_tail_upper tailModes hnd htail u
  have hpt :
      tailModes.foldr (fun k acc =>
        (17 / 48 : Rat) * tailWeight k * tailNeighborInvSum k * c3NormSq (u k) + acc) 0 +
      (12 / 5 : Rat) * tailModes.foldr (fun q acc =>
        (if kNormSq q = 5 ∨ kNormSq q = 6 then c3NormSq (u q) else 0) + acc) 0 ≤
      nuCertAll39 * modeDiss tailModes u := by
    rw [modeDiss_eq_foldr_normSq, ← foldr_add_const_mul, ← foldr_add_const_mul, ← foldr_add_add]
    apply foldr_add_le
    intro q hq
    have hcoeff := tailPointwiseCoeff_le_nu333_over_500 q (htail q hq)
    have hnn := c3NormSq_nonneg (u q)
    have hmul := Rat.mul_nonneg (show 0 ≤ nuCertAll39 * (kNormSq q : Rat) - tailPointwiseCoeff q by grind) hnn
    by_cases h56 : kNormSq q = 5 ∨ kNormSq q = 6
    · simp only [tailPointwiseCoeff, h56, ↓reduceIte] at hmul ⊢
      grind
    · simp only [tailPointwiseCoeff, h56, ↓reduceIte] at hmul ⊢
      grind
  grind

-- -----------------------------------------------------------------------------
-- 4. Public Theorem 2: All-Cutoff Coercivity at ν_all = 333/500 (Re ≤ 500/333)
-- -----------------------------------------------------------------------------

/-- (2) Concrete all-cutoff Fourier Serrin coercivity on `shell123Modes ++ tailModes`
    for ANY finite `Nodup` list `tailModes` with `∀ k ∈ tailModes, 4 ≤ kNormSq k`
    at `ν_all = 333/500` (`Re_all = 500/333 ≈ 1.501502`):
    - Margin coercivity `(ν - 333/500) * D(u) ≤ ν * D(u) - S(u)`
    - Nonnegativity `0 ≤ ν * D(u) - S(u)`
    - Strict positivity whenever `ν > 333/500` and `∃ k ∈ shell123Modes ++ tailModes, u k ≠ 0`. -/
theorem abc_strain_shell123_tail_coercivity_nu333_over_500
    (tailModes : List KVec) (hnd : tailModes.Nodup)
    (htail : ∀ k ∈ tailModes, 4 ≤ kNormSq k)
    (nu : Rat) (hnu : nuCertAll39 ≤ nu)
    (u : KVec → C3)
    (hReal : ∀ q, u (kNeg q) = (u q).conj)
    (hDiv : ∀ q ∈ shell123Modes ++ tailModes, kDotC3 q (u q) = CRat.zero) :
    (nu - nuCertAll39) * modeDiss (shell123Modes ++ tailModes) u ≤
      nu * modeDiss (shell123Modes ++ tailModes) u -
        abcStrainQuad (shell123Modes ++ tailModes) u ∧
    0 ≤ nu * modeDiss (shell123Modes ++ tailModes) u -
        abcStrainQuad (shell123Modes ++ tailModes) u ∧
    (nuCertAll39 < nu →
      (∃ k ∈ shell123Modes ++ tailModes, u k ≠ c3Zero) →
      0 < nu * modeDiss (shell123Modes ++ tailModes) u -
          abcStrainQuad (shell123Modes ++ tailModes) u) := by
  have hdisj : ∀ k ∈ shell123Modes, k ∉ tailModes := shell123Modes_disj_tail tailModes htail
  have hD_add : modeDiss (shell123Modes ++ tailModes) u =
      modeDiss shell123Modes u + modeDiss tailModes u := by
    rw [modeDiss_eq_foldr_normSq, modeDiss_eq_foldr_normSq, modeDiss_eq_foldr_normSq]
    exact foldr_add_append shell123Modes tailModes (fun k => (kNormSq k : Rat) * c3NormSq (u k))
  have hS_add : abcStrainQuad (shell123Modes ++ tailModes) u =
      abcStrainQuad shell123Modes u + abcStrainQuad tailModes u +
        2 * abcStrainCross shell123Modes tailModes u u :=
    abcStrainQuad_append_split shell123Modes tailModes shell123Modes_nodup hnd hdisj u
  have hDivLow : ∀ q ∈ shell123Modes, kDotC3 q (u q) = CRat.zero :=
    fun q hq => hDiv q (List.mem_append_left tailModes hq)
  have hDivHigh : ∀ q ∈ tailModes, kDotC3 q (u q) = CRat.zero :=
    fun q hq => hDiv q (List.mem_append_right shell123Modes hq)
  -- Part XXXVII certified 52D bound on shell123Modes at ν₀ = 613/1000
  have h52 := (abc_o24_shell123_concrete_52d_serrin_positivity_nu_613_1000
    u nuCert52 (by grind) hReal hDivLow).2.1
  -- Tight cross-term bound:
  -- 2 * B_cross(shell123, tail) ≤ (53/1000) * D_low + (12/5) * ∑_{k' ∈ tail, kSq ∈ {5,6}} ‖u(k')‖²
  have hcross_bound :
      2 * abcStrainCross shell123Modes tailModes u u ≤
        (53 / 1000 : Rat) * modeDiss shell123Modes u +
        (12 / 5 : Rat) * tailModes.foldr (fun k' acc =>
          (if kNormSq k' = 5 ∨ kNormSq k' = 6 then c3NormSq (u k') else 0) + acc) 0 := by
    let f : KVec → KVec → Rat := fun k p =>
      c3RealInner (u k) (cMatMulC3 (strainABCHat p) (u (kSub k p)))
    have hsplit : abcStrainCross shell123Modes tailModes u u =
        shell123Modes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes then f k p else 0) + acc2) 0 + acc) 0 :=
      strain_foldr_split_inner shell123Modes (fun k' => k' ∈ tailModes) f
    have hedge :
        2 * abcStrainCross shell123Modes tailModes u u ≤
        shell123Modes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3) then
              (53 / 1000 : Rat) * c3NormSq (u k) + (12 / 5 : Rat) * c3NormSq (u (kSub k p))
            else 0) + acc2) 0 + acc) 0 := by
      rw [hsplit, ← foldr_add_const_mul]
      apply foldr_add_le
      intro k hk
      rw [← foldr_add_const_mul]
      apply foldr_add_le
      intro p hp
      by_cases hm : kSub k p ∈ tailModes
      · have hsel := abc_strain_cross_shell123_tail_selection.1 k hk p hp (htail (kSub k p) hm)
        rcases hsel with ⟨hk1, _⟩ | ⟨hk2, _⟩ | ⟨hk3, _⟩
        · have hz := abc_strain_cross_shell123_tail_selection.2 k hk p hp hk1 (htail (kSub k p) hm)
            u (hDivLow k hk) (hDivHigh (kSub k p) hm)
          have hno : ¬(kNormSq k = 2 ∨ kNormSq k = 3) := by grind
          simp only [hm, hno, and_false, ↓reduceIte, f, hz]
          grind
        · have hy := strain_cross_edge_young_39 p hp (u k) (u (kSub k p))
          simp only [hm, hk2, true_or, and_self, ↓reduceIte, f]
          exact hy
        · have hy := strain_cross_edge_young_39 p hp (u k) (u (kSub k p))
          simp only [hm, hk3, or_true, and_self, ↓reduceIte, f]
          exact hy
      · simp only [hm, false_and, ↓reduceIte]; grind
    have hlow_sum :
        shell123Modes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3) then
              (53 / 1000 : Rat) * c3NormSq (u k) else 0) + acc2) 0 + acc) 0 ≤
        (53 / 1000 : Rat) * modeDiss shell123Modes u := by
      rw [modeDiss_eq_foldr_normSq, ← foldr_add_const_mul]
      apply foldr_add_le
      intro k hk
      by_cases h23 : kNormSq k = 2 ∨ kNormSq k = 3
      · have hdeg_le :
            (shell1Modes.filter (fun p => decide (4 ≤ kNormSq (kSub k p)))).length ≤ kNormSq k := by
          have hfin : ∀ k ∈ shell123Modes,
              kNormSq k = 2 ∨ kNormSq k = 3 →
              (shell1Modes.filter (fun p => decide (4 ≤ kNormSq (kSub k p)))).length ≤ kNormSq k := by
            decide
          exact hfin k hk h23
        have hflt_le :
            (shell1Modes.filter (fun p => decide (kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3)))).length ≤
            (shell1Modes.filter (fun p => decide (4 ≤ kNormSq (kSub k p)))).length := by
          have hmono : ∀ (ps : List KVec),
              (ps.filter (fun p => decide (kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3)))).length ≤
              (ps.filter (fun p => decide (4 ≤ kNormSq (kSub k p)))).length := by
            intro ps
            induction ps with
            | nil => simp only [List.filter_nil, List.length_nil]; grind
            | cons p ps ih =>
              simp only [List.filter_cons]
              by_cases hc : kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3)
              · have h4 : 4 ≤ kNormSq (kSub k p) := htail (kSub k p) hc.1
                simp only [hc, h4, decide_true, ↓reduceIte, List.length_cons]
                grind
              · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
                by_cases h4 : 4 ≤ kNormSq (kSub k p)
                · simp only [h4, decide_true, ↓reduceIte, List.length_cons]; grind
                · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]; grind
          exact hmono shell1Modes
        have hcnt :
            ((shell1Modes.filter (fun p => decide (kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3)))).length : Rat) ≤
            (kNormSq k : Rat) :=
          nat_cast_le_int_cast_rat (by grind)
        rw [foldr_add_indicator_const shell1Modes]
        have hnn := c3NormSq_nonneg (u k)
        have hdiff : 0 ≤ (kNormSq k : Rat) -
            ((shell1Modes.filter (fun p => decide (kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3)))).length : Rat) :=
          by grind
        have hmul := Rat.mul_nonneg (show 0 ≤ (53 / 1000 : Rat) by grind) (Rat.mul_nonneg hdiff hnn)
        grind
      · have hz := foldr_add_eq_zero_of_all_zero shell1Modes
          (fun p => if kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3) then (53 / 1000 : Rat) * c3NormSq (u k) else 0)
          (fun p _ => by simp only [h23, and_false, ↓reduceIte])
        rw [hz]
        have hkpos : 0 ≤ (kNormSq k : Rat) := by
          have hfin : ∀ k ∈ shell123Modes, 0 ≤ kNormSq k := by decide
          exact int_cast_le_rat (hfin k hk)
        have := Rat.mul_nonneg (show 0 ≤ (53 / 1000 : Rat) by grind)
          (Rat.mul_nonneg hkpos (c3NormSq_nonneg (u k)))
        grind
    have hhigh_sum :
        shell123Modes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3) then
              (12 / 5 : Rat) * c3NormSq (u (kSub k p)) else 0) + acc2) 0 + acc) 0 ≤
        (12 / 5 : Rat) * tailModes.foldr (fun k' acc =>
          (if kNormSq k' = 5 ∨ kNormSq k' = 6 then c3NormSq (u k') else 0) + acc) 0 := by
      let w : KVec → Rat := fun k' =>
        if kNormSq k' = 5 ∨ kNormSq k' = 6 then c3NormSq (u k') else 0
      have hle_w :
          shell123Modes.foldr (fun k acc =>
            shell1Modes.foldr (fun p acc2 =>
              (if kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3) then
                (12 / 5 : Rat) * c3NormSq (u (kSub k p)) else 0) + acc2) 0 + acc) 0 ≤
          (12 / 5 : Rat) * shell123Modes.foldr (fun k acc =>
            shell1Modes.foldr (fun p acc2 =>
              (if kSub k p ∈ tailModes then w (kSub k p) else 0) + acc2) 0 + acc) 0 := by
        rw [← foldr_add_const_mul]
        apply foldr_add_le
        intro k hk
        rw [← foldr_add_const_mul]
        apply foldr_add_le
        intro p hp
        by_cases hm : kSub k p ∈ tailModes
        · have hsel := abc_strain_cross_shell123_tail_selection.1 k hk p hp (htail (kSub k p) hm)
          rcases hsel with ⟨hk1, _⟩ | ⟨hk2, hk'5⟩ | ⟨hk3, hk'6⟩
          · have hno : ¬(kNormSq k = 2 ∨ kNormSq k = 3) := by grind
            simp only [hm, hno, and_false, ↓reduceIte, w]
            by_cases h56 : kNormSq (kSub k p) = 5 ∨ kNormSq (kSub k p) = 6
            · simp only [h56, ↓reduceIte]
              exact Rat.mul_nonneg (by grind) (c3NormSq_nonneg _)
            · simp only [h56, ↓reduceIte]; grind
          · simp only [hm, hk2, hk'5, true_or, and_self, ↓reduceIte, w]; grind
          · simp only [hm, hk3, hk'6, or_true, and_self, ↓reduceIte, w]; grind
        · simp only [hm, false_and, ↓reduceIte]; grind
      have hswap := foldr_edge_swap shell123Modes tailModes shell123Modes_nodup hnd (fun _ k' => w k')
      have hlhs_eq :
          shell123Modes.foldr (fun k acc =>
            shell1Modes.foldr (fun p acc2 =>
              (if kSub k p ∈ tailModes then w (kSub k p) else 0) + acc2) 0 + acc) 0 =
          tailModes.foldr (fun k' acc => (tailDeg shell123Modes k' : Rat) * w k' + acc) 0 := by
        rw [hswap]
        apply foldr_add_congr
        intro k' _
        exact foldr_add_indicator_const shell1Modes (fun p' => kSub k' p' ∈ shell123Modes) (w k')
      have hdeg1 : ∀ k' : KVec, kNormSq k' = 5 ∨ kNormSq k' = 6 →
          tailDeg shell123Modes k' ≤ 1 := by
        intro k' h56
        have hs : k'.1 * k'.1 + k'.2.1 * k'.2.1 + k'.2.2 * k'.2.2 = 5 ∨
                  k'.1 * k'.1 + k'.2.1 * k'.2.1 + k'.2.2 * k'.2.2 = 6 := h56
        have s1 := int_sq_nonneg k'.1
        have s2 := int_sq_nonneg k'.2.1
        have s3 := int_sq_nonneg k'.2.2
        have b1 := int_abs_le_2_of_sq_le_7 k'.1 (by grind)
        have b2 := int_abs_le_2_of_sq_le_7 k'.2.1 (by grind)
        have b3 := int_abs_le_2_of_sq_le_7 k'.2.2 (by grind)
        have hfin : ∀ a ∈ ([-2, -1, 0, 1, 2] : List Int),
                    ∀ b ∈ ([-2, -1, 0, 1, 2] : List Int),
                    ∀ c ∈ ([-2, -1, 0, 1, 2] : List Int),
                    kNormSq (a, b, c) = 5 ∨ kNormSq (a, b, c) = 6 →
                    (shell1Modes.filter (fun p => decide (kSub (a, b, c) p ∈ shell123Modes))).length ≤ 1 := by
          decide
        have hm1 : k'.1 ∈ ([-2, -1, 0, 1, 2] : List Int) := by simp; grind
        have hm2 : k'.2.1 ∈ ([-2, -1, 0, 1, 2] : List Int) := by simp; grind
        have hm3 : k'.2.2 ∈ ([-2, -1, 0, 1, 2] : List Int) := by simp; grind
        exact hfin k'.1 hm1 k'.2.1 hm2 k'.2.2 hm3 h56
      have hdeg_sum_le :
          tailModes.foldr (fun k' acc => (tailDeg shell123Modes k' : Rat) * w k' + acc) 0 ≤
          tailModes.foldr (fun k' acc => w k' + acc) 0 := by
        apply foldr_add_le
        intro k' _
        by_cases h56 : kNormSq k' = 5 ∨ kNormSq k' = 6
        · have hd : (tailDeg shell123Modes k' : Rat) ≤ 1 :=
            nat_cast_le_int_cast_rat (by have := hdeg1 k' h56; grind)
          have hnn : 0 ≤ w k' := by simp only [w, h56, ↓reduceIte]; exact c3NormSq_nonneg _
          have ht : 0 ≤ (1 - (tailDeg shell123Modes k' : Rat)) * w k' :=
            Rat.mul_nonneg (by grind) hnn
          grind
        · simp only [w, h56, ↓reduceIte]; grind
      have h125_le := rat_mul_le_of_nonneg_left (show 0 ≤ (12 / 5 : Rat) by grind) hdeg_sum_le
      rw [hlhs_eq] at hle_w
      grind
    have hsplit_rhs :
        shell123Modes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3) then
              (53 / 1000 : Rat) * c3NormSq (u k) + (12 / 5 : Rat) * c3NormSq (u (kSub k p))
            else 0) + acc2) 0 + acc) 0 =
        shell123Modes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3) then
              (53 / 1000 : Rat) * c3NormSq (u k) else 0) + acc2) 0 + acc) 0 +
        shell123Modes.foldr (fun k acc =>
          shell1Modes.foldr (fun p acc2 =>
            (if kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3) then
              (12 / 5 : Rat) * c3NormSq (u (kSub k p)) else 0) + acc2) 0 + acc) 0 := by
      rw [← foldr_add_add]
      apply foldr_add_congr
      intro k _
      rw [← foldr_add_add]
      apply foldr_add_congr
      intro p _
      by_cases hc : kSub k p ∈ tailModes ∧ (kNormSq k = 2 ∨ kNormSq k = 3)
      · simp only [hc, and_self, ↓reduceIte]
      · simp only [hc, ↓reduceIte]; grind
    grind
  -- Combine low (613/1000) + cross (53/1000 + 12/5 reserve) + weighted tail ≤ 333/500
  have htail_bound := abc_strain_weighted_tail_pointwise_bound tailModes hnd htail u
  have hbase : 0 ≤ nuCertAll39 * modeDiss (shell123Modes ++ tailModes) u -
      abcStrainQuad (shell123Modes ++ tailModes) u := by
    rw [hD_add, hS_add]
    have hnu_eq : nuCertAll39 = nuCert52 + (53 / 1000 : Rat) := by grind
    grind
  have hmargin : (nu - nuCertAll39) * modeDiss (shell123Modes ++ tailModes) u ≤
      nu * modeDiss (shell123Modes ++ tailModes) u -
        abcStrainQuad (shell123Modes ++ tailModes) u := by
    grind
  have hall_pos : ∀ k ∈ shell123Modes ++ tailModes, 0 < kNormSq k := by
    intro k hk
    simp only [List.mem_append] at hk
    rcases hk with h1 | h2
    · have hfin : ∀ q ∈ shell123Modes, 0 < kNormSq q := by decide
      exact hfin k h1
    · have := htail k h2; grind
  have hD_nn : 0 ≤ modeDiss (shell123Modes ++ tailModes) u :=
    modeDiss_nonneg _ (fun k hk => by have := hall_pos k hk; grind) u
  have hnonneg : 0 ≤ nu * modeDiss (shell123Modes ++ tailModes) u -
      abcStrainQuad (shell123Modes ++ tailModes) u := by
    have := Rat.mul_nonneg (show 0 ≤ nu - nuCertAll39 by grind) hD_nn
    grind
  refine ⟨hmargin, hnonneg, ?_⟩
  intro hgt hex
  have hD_pos : 0 < modeDiss (shell123Modes ++ tailModes) u :=
    modeDiss_pos_of_exists_ne_zero _ hall_pos u hex
  have hpos := rat_mul_pos_core (show 0 < nu - nuCertAll39 by grind) hD_pos
  grind

-- -----------------------------------------------------------------------------
-- 5. Public Theorem 3: Headline Corollary at ν = 2/3 (Re = 3/2 = 1.500000 EXACT)
-- -----------------------------------------------------------------------------

/-- (3) Headline all-cutoff Fourier Serrin coercivity at **`ν = 2/3`** (`Re = 3/2 = 1.500000` EXACT)
    for ANY finite `Nodup` list `tailModes` with `∀ k ∈ tailModes, 4 ≤ kNormSq k`:
    - Explicit spectral margin `(1/1500) * D(u) ≤ (2/3) * D(u) - S(u)`
    - Nonnegativity `0 ≤ (2/3) * D(u) - S(u)`
    - Strict positivity whenever `∃ k ∈ shell123Modes ++ tailModes, u k ≠ 0`. -/
theorem abc_strain_shell123_tail_coercivity_re_3_over_2
    (tailModes : List KVec) (hnd : tailModes.Nodup)
    (htail : ∀ k ∈ tailModes, 4 ≤ kNormSq k)
    (u : KVec → C3)
    (hReal : ∀ q, u (kNeg q) = (u q).conj)
    (hDiv : ∀ q ∈ shell123Modes ++ tailModes, kDotC3 q (u q) = CRat.zero) :
    (1 / 1500 : Rat) * modeDiss (shell123Modes ++ tailModes) u ≤
      (2 / 3 : Rat) * modeDiss (shell123Modes ++ tailModes) u -
        abcStrainQuad (shell123Modes ++ tailModes) u ∧
    0 ≤ (2 / 3 : Rat) * modeDiss (shell123Modes ++ tailModes) u -
        abcStrainQuad (shell123Modes ++ tailModes) u ∧
    ((∃ k ∈ shell123Modes ++ tailModes, u k ≠ c3Zero) →
      0 < (2 / 3 : Rat) * modeDiss (shell123Modes ++ tailModes) u -
          abcStrainQuad (shell123Modes ++ tailModes) u) := by
  have h := abc_strain_shell123_tail_coercivity_nu333_over_500
    tailModes hnd htail (2 / 3 : Rat) (by simp only [nuCertAll39]; grind) u hReal hDiv
  have hgap : (2 / 3 : Rat) - nuCertAll39 = (1 / 1500 : Rat) := by
    simp only [nuCertAll39]; grind
  refine ⟨by rw [← hgap]; exact h.1, h.2.1, h.2.2 (by simp only [nuCertAll39]; grind)⟩

end M6Part39ConcreteAllCutoffRe3Over2

-- =============================================================================
-- Axiom Verification (All Public Theorems of Part XXXIX)
-- =============================================================================
#print axioms M6Part39ConcreteAllCutoffRe3Over2.abc_strain_weighted_tail_pointwise_bound
#print axioms M6Part39ConcreteAllCutoffRe3Over2.abc_strain_shell123_tail_coercivity_nu333_over_500
#print axioms M6Part39ConcreteAllCutoffRe3Over2.abc_strain_shell123_tail_coercivity_re_3_over_2
