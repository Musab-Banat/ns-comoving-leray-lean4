import NS_ForcedT3_SerrinSOSCertC_O24Bases

namespace M6Part36O24ConcreteABCProductionShell123

open NS.SerrinSOSCertC
open NS.SerrinSOSCertC.M6Part17O24CharAndGramAudit
open NS.SerrinSOSCertC.M6Part18AffineO24Invariance
open NS.SerrinSOSCertC.M6Part23FourierEnergyBridge
open M6Part24O24EndToEndClosure
open M6Part25O24ParsevalProjection
open M6Part26O24ConcreteLatticeAction
open M6Part27O24ConcreteProjectorAverage
open M6Part28O24ConcreteParsevalAndA2
open M6Part29O24ConcreteShells123
open M6Part30O24ConcreteA2BasisExtraction
open M6Part31O24ConcreteA2Shell2Completeness
open M6Part32O24ConcreteA1BasisAndCompleteness
open M6Part33O24ConcreteEIrrepShell123
open M6Part34O24ConcreteT1IrrepShell123
open M6Part35O24ConcreteT2IrrepShell123

private theorem orth_entries (R : Mat3) (horth : matMul (matTranspose R) R = idMat3) :
    R.1.1 * R.1.1 + R.2.1.1 * R.2.1.1 + R.2.2.1 * R.2.2.1 = 1 ∧
    R.1.2.1 * R.1.2.1 + R.2.1.2.1 * R.2.1.2.1 + R.2.2.2.1 * R.2.2.2.1 = 1 ∧
    R.1.2.2 * R.1.2.2 + R.2.1.2.2 * R.2.1.2.2 + R.2.2.2.2 * R.2.2.2.2 = 1 ∧
    R.1.1 * R.1.2.1 + R.2.1.1 * R.2.1.2.1 + R.2.2.1 * R.2.2.2.1 = 0 ∧
    R.1.1 * R.1.2.2 + R.2.1.1 * R.2.1.2.2 + R.2.2.1 * R.2.2.2.2 = 0 ∧
    R.1.2.1 * R.1.2.2 + R.2.1.2.1 * R.2.1.2.2 + R.2.2.2.1 * R.2.2.2.2 = 0 := by
  simp only [matMul, matTranspose, idMat3, dot3, Prod.mk.injEq] at horth
  exact ⟨horth.1.1, horth.2.1.2.1, horth.2.2.2.2,
         horth.1.2.1, horth.1.2.2, horth.2.1.2.2⟩


private theorem matMulVec_transpose_cancel (R : Mat3) (k : KVec)
    (horth : matMul (matTranspose R) R = idMat3) :
    matMulVec (matTranspose R) (matMulVec R k) = k := by
  obtain ⟨h00, h11, h22, h01, h02, h12⟩ := orth_entries R horth
  rcases k with ⟨k1, k2, k3⟩
  simp only [matMulVec, matTranspose, dot3, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · have h :
        R.1.1 * (R.1.1 * k1 + R.1.2.1 * k2 + R.1.2.2 * k3) +
        R.2.1.1 * (R.2.1.1 * k1 + R.2.1.2.1 * k2 + R.2.1.2.2 * k3) +
        R.2.2.1 * (R.2.2.1 * k1 + R.2.2.2.1 * k2 + R.2.2.2.2 * k3) =
        (R.1.1 * R.1.1 + R.2.1.1 * R.2.1.1 + R.2.2.1 * R.2.2.1) * k1 +
        (R.1.1 * R.1.2.1 + R.2.1.1 * R.2.1.2.1 + R.2.2.1 * R.2.2.2.1) * k2 +
        (R.1.1 * R.1.2.2 + R.2.1.1 * R.2.1.2.2 + R.2.2.1 * R.2.2.2.2) * k3 := by grind
    rw [h, h00, h01, h02]; grind
  · have h :
        R.1.2.1 * (R.1.1 * k1 + R.1.2.1 * k2 + R.1.2.2 * k3) +
        R.2.1.2.1 * (R.2.1.1 * k1 + R.2.1.2.1 * k2 + R.2.1.2.2 * k3) +
        R.2.2.2.1 * (R.2.2.1 * k1 + R.2.2.2.1 * k2 + R.2.2.2.2 * k3) =
        (R.1.1 * R.1.2.1 + R.2.1.1 * R.2.1.2.1 + R.2.2.1 * R.2.2.2.1) * k1 +
        (R.1.2.1 * R.1.2.1 + R.2.1.2.1 * R.2.1.2.1 + R.2.2.2.1 * R.2.2.2.1) * k2 +
        (R.1.2.1 * R.1.2.2 + R.2.1.2.1 * R.2.1.2.2 + R.2.2.2.1 * R.2.2.2.2) * k3 := by grind
    rw [h, h01, h11, h12]; grind
  · have h :
        R.1.2.2 * (R.1.1 * k1 + R.1.2.1 * k2 + R.1.2.2 * k3) +
        R.2.1.2.2 * (R.2.1.1 * k1 + R.2.1.2.1 * k2 + R.2.1.2.2 * k3) +
        R.2.2.2.2 * (R.2.2.1 * k1 + R.2.2.2.1 * k2 + R.2.2.2.2 * k3) =
        (R.1.1 * R.1.2.2 + R.2.1.1 * R.2.1.2.2 + R.2.2.1 * R.2.2.2.2) * k1 +
        (R.1.2.1 * R.1.2.2 + R.2.1.2.1 * R.2.1.2.2 + R.2.2.2.1 * R.2.2.2.2) * k2 +
        (R.1.2.2 * R.1.2.2 + R.2.1.2.2 * R.2.1.2.2 + R.2.2.2.2 * R.2.2.2.2) * k3 := by grind
    rw [h, h02, h12, h22]; grind



-- -----------------------------------------------------------------------------
-- 1. Core Definitions: KVec subtraction, CRat phase, S_ABC, affine O24 action
-- -----------------------------------------------------------------------------

/-- Wavevector subtraction `k - p` in `ℤ³`. -/
def kSub (k p : KVec) : KVec :=
  (k.1 - p.1, k.2.1 - p.2.1, k.2.2 - p.2.2)

/-- Exact integer-indexed unit phase `i^(m mod 4) ∈ {1, i, -1, -i}` in `CRat`. -/
def powI (m : Int) : CRat :=
  match m % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩

/-- Componentwise multiplication of `C3` by a complex-rational scalar `c : CRat`. -/
def c3MulCRat (c : CRat) (w : C3) : C3 :=
  ⟨CRat.mul c w.x, CRat.mul c w.y, CRat.mul c w.z⟩

/-- `3×3` matrix of complex-rational entries. -/
abbrev CMat3 := (CRat × CRat × CRat) × (CRat × CRat × CRat) × (CRat × CRat × CRat)

/-- Apply a `3×3` `CRat` matrix to a `C3` vector. -/
def cMatMulC3 (M : CMat3) (w : C3) : C3 :=
  ⟨CRat.add (CRat.add (CRat.mul M.1.1 w.x) (CRat.mul M.1.2.1 w.y)) (CRat.mul M.1.2.2 w.z),
   CRat.add (CRat.add (CRat.mul M.2.1.1 w.x) (CRat.mul M.2.1.2.1 w.y)) (CRat.mul M.2.1.2.2 w.z),
   CRat.add (CRat.add (CRat.mul M.2.2.1 w.x) (CRat.mul M.2.2.2.1 w.y)) (CRat.mul M.2.2.2.2 w.z)⟩

/-- Exact phase shift `a_g ∈ (ℤ/4ℤ)³` paired with `o24Mat g` in Part XVIII's `o24ShiftList`. -/
def o24Shift (g : Fin 24) : Vec3 :=
  (o24ShiftList.getD g.val (idMat3, (0, 0, 0))).2

/-- Exact Fourier coefficients of `u_ABC(x) = (sin z + cos y, sin x + cos z, sin y + cos x)`
    on `shell1Modes = {±e₁, ±e₂, ±e₃}`. -/
def uABCHat (p : KVec) : C3 :=
  let z : CRat := ⟨0, 0⟩
  let h : CRat := ⟨1/2, 0⟩
  let ih : CRat := ⟨0, 1/2⟩
  let mih : CRat := ⟨0, -1/2⟩
  match p with
  | (1, 0, 0)  => ⟨z, mih, h⟩
  | (-1, 0, 0) => ⟨z, ih, h⟩
  | (0, 1, 0)  => ⟨h, z, mih⟩
  | (0, -1, 0) => ⟨h, z, ih⟩
  | (0, 0, 1)  => ⟨mih, h, z⟩
  | (0, 0, -1) => ⟨ih, h, z⟩
  | _          => ⟨z, z, z⟩

/-- Exact Fourier symmetric strain tensor `S_ABC(p) = (i/2)(u_ABC(p) pᵀ + p u_ABC(p)ᵀ)`
    on `shell1Modes`. -/
def strainABCHat (p : KVec) : CMat3 :=
  let z : CRat := ⟨0, 0⟩
  let q : CRat := ⟨1/4, 0⟩
  let iq : CRat := ⟨0, 1/4⟩
  let miq : CRat := ⟨0, -1/4⟩
  match p with
  | (1, 0, 0)  => ((z, q, iq),   (q, z, z),    (iq, z, z))
  | (-1, 0, 0) => ((z, q, miq),  (q, z, z),    (miq, z, z))
  | (0, 1, 0)  => ((z, iq, z),   (iq, z, q),   (z, q, z))
  | (0, -1, 0) => ((z, miq, z),  (miq, z, q),  (z, q, z))
  | (0, 0, 1)  => ((z, z, q),    (z, z, iq),   (q, iq, z))
  | (0, 0, -1) => ((z, z, q),    (z, z, miq),  (q, miq, z))
  | _          => ((z, z, z),    (z, z, z),    (z, z, z))

/-- Concrete Fourier ABC symmetric strain bilinear form over `modes`:
    `⟨u, S_ABC v⟩ = Re ∑_{k ∈ modes} ∑_{p ∈ shell1Modes, k-p ∈ modes} ⟨u(k), S_ABC(p) v(k-p)⟩`. -/
def abcStrainBilin (modes : List KVec) (u v : KVec → C3) : Rat :=
  modes.foldr (fun k acc =>
    shell1Modes.foldr (fun p acc2 =>
      if kSub k p ∈ modes then
        c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v (kSub k p))) + acc2
      else acc2)
    acc)
  0

/-- Concrete ABC symmetric strain quadratic production form `⟨u, S_ABC u⟩`. -/
def abcStrainQuad (modes : List KVec) (u : KVec → C3) : Rat :=
  abcStrainBilin modes u u

/-- Exact affine `O24` action on Fourier velocity fields preserving `u_ABC` and `S_ABC`:
    `(g ·_aff v)(k) = i^{-(k · a_g)} R_g v(R_g⁻¹ k)`. -/
def affineActField (g : Fin 24) (v : KVec → C3) : KVec → C3 :=
  fun k => c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actField g v k)

/-- Exact affine `O24` isotypic character projector on Fourier velocity fields:
    `(P_ρ^aff v)(k) = (d_ρ / 24) ∑_{g ∈ O24} χ_ρ(classOf24 g) (g ·_aff v)(k)`. -/
def affineProjField (ρ : Fin 5) (v : KVec → C3) (k : KVec) : C3 :=
  c3Scale ((o24DimFin ρ : Rat) / 24)
    (sumFin24 (fun g => c3Scale (o24Char ρ (classOf24 g)) (affineActField g v k)))

/-- Helper sum over `Fin 5` in `Rat`. -/
def sumFin5Rat (f : Fin 5 → Rat) : Rat :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩

-- -----------------------------------------------------------------------------
-- 2. Private algebraic & kernel-fast integer helpers
-- -----------------------------------------------------------------------------

private abbrev CInt32 := Int × Int
private abbrev C3I := (Int × Int) × (Int × Int) × (Int × Int)
private abbrev CMat3I := (CInt32 × CInt32 × CInt32) × (CInt32 × CInt32 × CInt32) × (CInt32 × CInt32 × CInt32)

private def ciAdd (a b : CInt32) : CInt32 := (a.1 + b.1, a.2 + b.2)
private def ciMul (a b : CInt32) : CInt32 := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def powIInt (m : Int) : CInt32 :=
  match m % 4 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

private def strainABCInt (p : KVec) : CMat3I :=
  let z : CInt32 := (0, 0)
  let q : CInt32 := (1, 0)
  let iq : CInt32 := (0, 1)
  let miq : CInt32 := (0, -1)
  match p with
  | (1, 0, 0)  => ((z, q, iq),   (q, z, z),    (iq, z, z))
  | (-1, 0, 0) => ((z, q, miq),  (q, z, z),    (miq, z, z))
  | (0, 1, 0)  => ((z, iq, z),   (iq, z, q),   (z, q, z))
  | (0, -1, 0) => ((z, miq, z),  (miq, z, q),  (z, q, z))
  | (0, 0, 1)  => ((z, z, q),    (z, z, iq),   (q, iq, z))
  | (0, 0, -1) => ((z, z, q),    (z, z, miq),  (q, miq, z))
  | _          => ((z, z, z),    (z, z, z),    (z, z, z))

private def cMatMulC3I (M : CMat3I) (w : C3I) : C3I :=
  (ciAdd (ciAdd (ciMul M.1.1 w.1) (ciMul M.1.2.1 w.2.1)) (ciMul M.1.2.2 w.2.2),
   ciAdd (ciAdd (ciMul M.2.1.1 w.1) (ciMul M.2.1.2.1 w.2.1)) (ciMul M.2.1.2.2 w.2.2),
   ciAdd (ciAdd (ciMul M.2.2.1 w.1) (ciMul M.2.2.2.1 w.2.1)) (ciMul M.2.2.2.2 w.2.2))

private def matMulC3I (R : Mat3) (w : C3I) : C3I :=
  ((R.1.1 * w.1.1 + R.1.2.1 * w.2.1.1 + R.1.2.2 * w.2.2.1,
    R.1.1 * w.1.2 + R.1.2.1 * w.2.1.2 + R.1.2.2 * w.2.2.2),
   (R.2.1.1 * w.1.1 + R.2.1.2.1 * w.2.1.1 + R.2.1.2.2 * w.2.2.1,
    R.2.1.1 * w.1.2 + R.2.1.2.1 * w.2.1.2 + R.2.1.2.2 * w.2.2.2),
   (R.2.2.1 * w.1.1 + R.2.2.2.1 * w.2.1.1 + R.2.2.2.2 * w.2.2.1,
    R.2.2.1 * w.1.2 + R.2.2.2.1 * w.2.1.2 + R.2.2.2.2 * w.2.2.2))

private def c3IMul (c : CInt32) (w : C3I) : C3I :=
  (ciMul c w.1, ciMul c w.2.1, ciMul c w.2.2)

private def c3IInner (a b : C3I) : Int :=
  a.1.1 * b.1.1 + a.1.2 * b.1.2 +
  a.2.1.1 * b.2.1.1 + a.2.1.2 * b.2.1.2 +
  a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.2.2

private def eBasisInt (i : Fin 8) (k : KVec) : C3I :=
  match i.val with
  | 0 => let v := e2aInt k; ((v.1, 0), (v.2.1, 0), (v.2.2, 0))
  | 1 => let v := e2bInt k; ((v.1, 0), (v.2.1, 0), (v.2.2, 0))
  | 2 => let v := o2aInt k; ((0, v.1), (0, v.2.1), (0, v.2.2))
  | 3 => let v := o2bInt k; ((0, v.1), (0, v.2.1), (0, v.2.2))
  | 4 => let v := e3aInt k; ((v.1, 0), (v.2.1, 0), (v.2.2, 0))
  | 5 => let v := e3bInt k; ((v.1, 0), (v.2.1, 0), (v.2.2, 0))
  | 6 => let v := o3aInt k; ((0, v.1), (0, v.2.1), (0, v.2.2))
  | _ => let v := o3bInt k; ((0, v.1), (0, v.2.1), (0, v.2.2))

private def eBasisAt (i : Fin 8) : KVec → C3 :=
  match i.val with
  | 0 => eBasisE2a
  | 1 => eBasisE2b
  | 2 => eBasisO2a
  | 3 => eBasisO2b
  | 4 => eBasisE3a
  | 5 => eBasisE3b
  | 6 => eBasisO3a
  | _ => eBasisO3b

private def chiInt (ρ : Fin 5) (c : Fin 5) : Int :=
  o24ChiClass (irrepOfFin ρ) c.val

private def o24DimInt (ρ : Fin 5) : Int :=
  (o24DimFin ρ : Int)

private theorem mem_allFin24_p36 (g : Fin 24) : g ∈ allFin24 := by
  simp [allFin24]

private theorem allFin24_nodup : allFin24.Nodup := by
  decide

private theorem o24Mat_inv_eq_tr (g : Fin 24) :
    o24Mat (inv24 g) = matTranspose (o24Mat g) := by
  revert g; decide

private theorem o24Mat_orth_l (g : Fin 24) :
    matMul (matTranspose (o24Mat g)) (o24Mat g) = idMat3 := by
  revert g; decide

private theorem o24Mat_mul24_p36 (g h : Fin 24) :
    o24Mat (mul24 g h) = matMul (o24Mat g) (o24Mat h) := by
  revert g h; decide

private theorem inv24_mul24_p36 (g h : Fin 24) :
    inv24 (mul24 g h) = mul24 (inv24 h) (inv24 g) := by
  revert g h; decide

private theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hnx : 0 ≤ -x := by grind
    have hsq : (-x) * (-x) = x * x := by grind
    rw [← hsq]
    exact Rat.mul_nonneg hnx hnx

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ a b, f a = f b → a = b) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih hnd'⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    exact hnot (hinj b a hfb ▸ hb)

private theorem perm_of_nodup_len_sub {α : Type} [DecidableEq α]
    (l₁ l₂ : List α) (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hlen : l₁.length = l₂.length) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    List.Perm l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons _ _ => cases hlen
  | cons a as ih =>
    have ha_mem : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hperm_l₂ : l₂.Perm (a :: l₂.erase a) := List.perm_cons_erase ha_mem
    have hnd_a_as : a ∉ as ∧ as.Nodup := List.nodup_cons.mp hnd₁
    have hnd_erase : (l₂.erase a).Nodup :=
      (List.nodup_cons.mp (hperm_l₂.nodup_iff.mp hnd₂)).2
    have hlen_erase : as.length = (l₂.erase a).length := by
      have h1 : l₂.length = (a :: l₂.erase a).length := hperm_l₂.length_eq
      simp only [List.length_cons] at hlen h1
      exact Nat.succ.inj (hlen.trans h1)
    have hsub_erase : ∀ x ∈ as, x ∈ l₂.erase a := by
      intro x hx
      have hx_ne : x ≠ a := fun h => hnd_a_as.1 (h ▸ hx)
      have hx_l₂ : x ∈ l₂ := hsub x (List.mem_cons_of_mem a hx)
      exact (List.mem_erase_of_ne hx_ne).mpr hx_l₂
    exact (List.Perm.cons a (ih (l₂.erase a) hnd_a_as.2 hnd_erase hlen_erase hsub_erase)).trans
      hperm_l₂.symm

private theorem strainABCHat_symm_herm (p : KVec) (hp : p ∈ shell1Modes) (a b : C3) :
    c3RealInner a (cMatMulC3 (strainABCHat p) b) =
    c3RealInner b (cMatMulC3 (strainABCHat (kNeg p)) a) := by
  cases a with | mk ax ay az =>
  cases b with | mk bx by_ bz =>
  cases ax; cases ay; cases az; cases bx; cases by_; cases bz
  simp only [shell1Modes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [kNeg, strainABCHat, cMatMulC3, c3RealInner, CRat.mul, CRat.add]
    grind

private theorem shell123_parity_check :
    shell123Modes.all (fun k =>
      shell1Modes.all (fun p =>
        if shell123Modes.contains (kSub k p) then
          (shell1Modes.contains k && shell2Modes.contains (kSub k p)) ||
          (shell2Modes.contains k && shell1Modes.contains (kSub k p)) ||
          (shell2Modes.contains k && shell3Modes.contains (kSub k p)) ||
          (shell3Modes.contains k && shell2Modes.contains (kSub k p))
        else true)) = true := by
  decide

private theorem c3RealInner_c3MulCRat_powI (m : Int) (a b : C3) :
    c3RealInner (c3MulCRat (powI m) a) (c3MulCRat (powI m) b) = c3RealInner a b := by
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hm with h | h | h | h <;>
  · simp only [powI, h, c3MulCRat, c3RealInner, CRat.mul]
    grind

private theorem c3MulCRat_powI_mul (m n : Int) (w : C3) :
    c3MulCRat (powI m) (c3MulCRat (powI n) w) = c3MulCRat (powI (m + n)) w := by
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  have hn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have hmn : (m + n) % 4 = (m % 4 + n % 4) % 4 := by omega
  rcases hm with h1 | h1 | h1 | h1 <;> rcases hn with h2 | h2 | h2 | h2 <;>
  · simp only [powI, hmn, h1, h2, c3MulCRat, CRat.mul]
    congr 1 <;> congr 1 <;> grind

private theorem c3MulCRat_powI_zero (w : C3) :
    c3MulCRat (powI 0) w = w := by
  cases w with | mk x y z =>
  cases x; cases y; cases z
  simp only [powI, c3MulCRat, CRat.mul]
  congr 1 <;> congr 1 <;> grind

private theorem c3MulCRat_actC3_comm (c : CRat) (g : Fin 24) (w : C3) :
    c3MulCRat c (actC3 g w) = actC3 g (c3MulCRat c w) := by
  simp only [c3MulCRat, actC3, matMulC3, CRat.mul]
  congr 1 <;> congr 1 <;> grind

private theorem c3MulCRat_cMatMulC3_comm (c : CRat) (M : CMat3) (w : C3) :
    cMatMulC3 M (c3MulCRat c w) = c3MulCRat c (cMatMulC3 M w) := by
  simp only [cMatMulC3, c3MulCRat, CRat.mul, CRat.add]
  congr 1 <;> congr 1 <;> grind

private theorem c3RealInner_actC3_isometry (g : Fin 24) (a b : C3) :
    c3RealInner (actC3 g a) (actC3 g b) = c3RealInner a b := by
  have horth : matMul (matTranspose (o24Mat g)) (o24Mat g) = idMat3 := o24Mat_orth_l g
  simp only [matMul, matTranspose, idMat3, dot3, Prod.mk.injEq] at horth
  have h00q : ((o24Mat g).1.1 : Rat) * (o24Mat g).1.1 +
      ((o24Mat g).2.1.1 : Rat) * (o24Mat g).2.1.1 +
      ((o24Mat g).2.2.1 : Rat) * (o24Mat g).2.2.1 = 1 := by exact_mod_cast horth.1.1
  have h11q : ((o24Mat g).1.2.1 : Rat) * (o24Mat g).1.2.1 +
      ((o24Mat g).2.1.2.1 : Rat) * (o24Mat g).2.1.2.1 +
      ((o24Mat g).2.2.2.1 : Rat) * (o24Mat g).2.2.2.1 = 1 := by exact_mod_cast horth.2.1.2.1
  have h22q : ((o24Mat g).1.2.2 : Rat) * (o24Mat g).1.2.2 +
      ((o24Mat g).2.1.2.2 : Rat) * (o24Mat g).2.1.2.2 +
      ((o24Mat g).2.2.2.2 : Rat) * (o24Mat g).2.2.2.2 = 1 := by exact_mod_cast horth.2.2.2.2
  have h01q : ((o24Mat g).1.1 : Rat) * (o24Mat g).1.2.1 +
      ((o24Mat g).2.1.1 : Rat) * (o24Mat g).2.1.2.1 +
      ((o24Mat g).2.2.1 : Rat) * (o24Mat g).2.2.2.1 = 0 := by exact_mod_cast horth.1.2.1
  have h02q : ((o24Mat g).1.1 : Rat) * (o24Mat g).1.2.2 +
      ((o24Mat g).2.1.1 : Rat) * (o24Mat g).2.1.2.2 +
      ((o24Mat g).2.2.1 : Rat) * (o24Mat g).2.2.2.2 = 0 := by exact_mod_cast horth.1.2.2
  have h12q : ((o24Mat g).1.2.1 : Rat) * (o24Mat g).1.2.2 +
      ((o24Mat g).2.1.2.1 : Rat) * (o24Mat g).2.1.2.2 +
      ((o24Mat g).2.2.2.1 : Rat) * (o24Mat g).2.2.2.2 = 0 := by exact_mod_cast horth.2.1.2.2
  simp only [c3RealInner, actC3, matMulC3]
  have hcomb :
      (((o24Mat g).1.1 : Rat) * a.x.re + ((o24Mat g).1.2.1 : Rat) * a.y.re + ((o24Mat g).1.2.2 : Rat) * a.z.re) *
        (((o24Mat g).1.1 : Rat) * b.x.re + ((o24Mat g).1.2.1 : Rat) * b.y.re + ((o24Mat g).1.2.2 : Rat) * b.z.re) +
      (((o24Mat g).2.1.1 : Rat) * a.x.re + ((o24Mat g).2.1.2.1 : Rat) * a.y.re + ((o24Mat g).2.1.2.2 : Rat) * a.z.re) *
        (((o24Mat g).2.1.1 : Rat) * b.x.re + ((o24Mat g).2.1.2.1 : Rat) * b.y.re + ((o24Mat g).2.1.2.2 : Rat) * b.z.re) +
      (((o24Mat g).2.2.1 : Rat) * a.x.re + ((o24Mat g).2.2.2.1 : Rat) * a.y.re + ((o24Mat g).2.2.2.2 : Rat) * a.z.re) *
        (((o24Mat g).2.2.1 : Rat) * b.x.re + ((o24Mat g).2.2.2.1 : Rat) * b.y.re + ((o24Mat g).2.2.2.2 : Rat) * b.z.re) =
      (((o24Mat g).1.1 : Rat) * (o24Mat g).1.1 + ((o24Mat g).2.1.1 : Rat) * (o24Mat g).2.1.1 + ((o24Mat g).2.2.1 : Rat) * (o24Mat g).2.2.1) * (a.x.re * b.x.re) +
      (((o24Mat g).1.2.1 : Rat) * (o24Mat g).1.2.1 + ((o24Mat g).2.1.2.1 : Rat) * (o24Mat g).2.1.2.1 + ((o24Mat g).2.2.2.1 : Rat) * (o24Mat g).2.2.2.1) * (a.y.re * b.y.re) +
      (((o24Mat g).1.2.2 : Rat) * (o24Mat g).1.2.2 + ((o24Mat g).2.1.2.2 : Rat) * (o24Mat g).2.1.2.2 + ((o24Mat g).2.2.2.2 : Rat) * (o24Mat g).2.2.2.2) * (a.z.re * b.z.re) +
      (((o24Mat g).1.1 : Rat) * (o24Mat g).1.2.1 + ((o24Mat g).2.1.1 : Rat) * (o24Mat g).2.1.2.1 + ((o24Mat g).2.2.1 : Rat) * (o24Mat g).2.2.2.1) * (a.x.re * b.y.re + a.y.re * b.x.re) +
      (((o24Mat g).1.1 : Rat) * (o24Mat g).1.2.2 + ((o24Mat g).2.1.1 : Rat) * (o24Mat g).2.1.2.2 + ((o24Mat g).2.2.1 : Rat) * (o24Mat g).2.2.2.2) * (a.x.re * b.z.re + a.z.re * b.x.re) +
      (((o24Mat g).1.2.1 : Rat) * (o24Mat g).1.2.2 + ((o24Mat g).2.1.2.1 : Rat) * (o24Mat g).2.1.2.2 + ((o24Mat g).2.2.2.1 : Rat) * (o24Mat g).2.2.2.2) * (a.y.re * b.z.re + a.z.re * b.y.re) := by grind
  have hcomb_im :
      (((o24Mat g).1.1 : Rat) * a.x.im + ((o24Mat g).1.2.1 : Rat) * a.y.im + ((o24Mat g).1.2.2 : Rat) * a.z.im) *
        (((o24Mat g).1.1 : Rat) * b.x.im + ((o24Mat g).1.2.1 : Rat) * b.y.im + ((o24Mat g).1.2.2 : Rat) * b.z.im) +
      (((o24Mat g).2.1.1 : Rat) * a.x.im + ((o24Mat g).2.1.2.1 : Rat) * a.y.im + ((o24Mat g).2.1.2.2 : Rat) * a.z.im) *
        (((o24Mat g).2.1.1 : Rat) * b.x.im + ((o24Mat g).2.1.2.1 : Rat) * b.y.im + ((o24Mat g).2.1.2.2 : Rat) * b.z.im) +
      (((o24Mat g).2.2.1 : Rat) * a.x.im + ((o24Mat g).2.2.2.1 : Rat) * a.y.im + ((o24Mat g).2.2.2.2 : Rat) * a.z.im) *
        (((o24Mat g).2.2.1 : Rat) * b.x.im + ((o24Mat g).2.2.2.1 : Rat) * b.y.im + ((o24Mat g).2.2.2.2 : Rat) * b.z.im) =
      (((o24Mat g).1.1 : Rat) * (o24Mat g).1.1 + ((o24Mat g).2.1.1 : Rat) * (o24Mat g).2.1.1 + ((o24Mat g).2.2.1 : Rat) * (o24Mat g).2.2.1) * (a.x.im * b.x.im) +
      (((o24Mat g).1.2.1 : Rat) * (o24Mat g).1.2.1 + ((o24Mat g).2.1.2.1 : Rat) * (o24Mat g).2.1.2.1 + ((o24Mat g).2.2.2.1 : Rat) * (o24Mat g).2.2.2.1) * (a.y.im * b.y.im) +
      (((o24Mat g).1.2.2 : Rat) * (o24Mat g).1.2.2 + ((o24Mat g).2.1.2.2 : Rat) * (o24Mat g).2.1.2.2 + ((o24Mat g).2.2.2.2 : Rat) * (o24Mat g).2.2.2.2) * (a.z.im * b.z.im) +
      (((o24Mat g).1.1 : Rat) * (o24Mat g).1.2.1 + ((o24Mat g).2.1.1 : Rat) * (o24Mat g).2.1.2.1 + ((o24Mat g).2.2.1 : Rat) * (o24Mat g).2.2.2.1) * (a.x.im * b.y.im + a.y.im * b.x.im) +
      (((o24Mat g).1.1 : Rat) * (o24Mat g).1.2.2 + ((o24Mat g).2.1.1 : Rat) * (o24Mat g).2.1.2.2 + ((o24Mat g).2.2.1 : Rat) * (o24Mat g).2.2.2.2) * (a.x.im * b.z.im + a.z.im * b.x.im) +
      (((o24Mat g).1.2.1 : Rat) * (o24Mat g).1.2.2 + ((o24Mat g).2.1.2.1 : Rat) * (o24Mat g).2.1.2.2 + ((o24Mat g).2.2.2.1 : Rat) * (o24Mat g).2.2.2.2) * (a.y.im * b.z.im + a.z.im * b.y.im) := by grind
  have hre :
      (((o24Mat g).1.1 : Rat) * a.x.re + ((o24Mat g).1.2.1 : Rat) * a.y.re + ((o24Mat g).1.2.2 : Rat) * a.z.re) *
        (((o24Mat g).1.1 : Rat) * b.x.re + ((o24Mat g).1.2.1 : Rat) * b.y.re + ((o24Mat g).1.2.2 : Rat) * b.z.re) +
      (((o24Mat g).2.1.1 : Rat) * a.x.re + ((o24Mat g).2.1.2.1 : Rat) * a.y.re + ((o24Mat g).2.1.2.2 : Rat) * a.z.re) *
        (((o24Mat g).2.1.1 : Rat) * b.x.re + ((o24Mat g).2.1.2.1 : Rat) * b.y.re + ((o24Mat g).2.1.2.2 : Rat) * b.z.re) +
      (((o24Mat g).2.2.1 : Rat) * a.x.re + ((o24Mat g).2.2.2.1 : Rat) * a.y.re + ((o24Mat g).2.2.2.2 : Rat) * a.z.re) *
        (((o24Mat g).2.2.1 : Rat) * b.x.re + ((o24Mat g).2.2.2.1 : Rat) * b.y.re + ((o24Mat g).2.2.2.2 : Rat) * b.z.re) =
      a.x.re * b.x.re + a.y.re * b.y.re + a.z.re * b.z.re := by
    rw [hcomb, h00q, h11q, h22q, h01q, h02q, h12q]; grind
  have him :
      (((o24Mat g).1.1 : Rat) * a.x.im + ((o24Mat g).1.2.1 : Rat) * a.y.im + ((o24Mat g).1.2.2 : Rat) * a.z.im) *
        (((o24Mat g).1.1 : Rat) * b.x.im + ((o24Mat g).1.2.1 : Rat) * b.y.im + ((o24Mat g).1.2.2 : Rat) * b.z.im) +
      (((o24Mat g).2.1.1 : Rat) * a.x.im + ((o24Mat g).2.1.2.1 : Rat) * a.y.im + ((o24Mat g).2.1.2.2 : Rat) * a.z.im) *
        (((o24Mat g).2.1.1 : Rat) * b.x.im + ((o24Mat g).2.1.2.1 : Rat) * b.y.im + ((o24Mat g).2.1.2.2 : Rat) * b.z.im) +
      (((o24Mat g).2.2.1 : Rat) * a.x.im + ((o24Mat g).2.2.2.1 : Rat) * a.y.im + ((o24Mat g).2.2.2.2 : Rat) * a.z.im) *
        (((o24Mat g).2.2.1 : Rat) * b.x.im + ((o24Mat g).2.2.2.1 : Rat) * b.y.im + ((o24Mat g).2.2.2.2 : Rat) * b.z.im) =
      a.x.im * b.x.im + a.y.im * b.y.im + a.z.im * b.z.im := by
    rw [hcomb_im, h00q, h11q, h22q, h01q, h02q, h12q]; grind
  grind

private theorem mul_mod4_eq_zero (x d : Int) (hd : d % 4 = 0) : (x * d) % 4 = 0 := by
  have hq : d = 4 * (d / 4) := by omega
  rw [hq]
  have hr : x * (4 * (d / 4)) = 4 * (x * (d / 4)) := by grind
  rw [hr]; omega

private theorem affine_shift_cocycle (g h : Fin 24) (k : KVec) :
    (dot3 k (o24Shift g) + dot3 (actK (inv24 g) k) (o24Shift h)) % 4 =
    dot3 k (o24Shift (mul24 g h)) % 4 := by
  have hall : (allFin24.all fun a => allFin24.all fun b =>
      let sa := o24Shift a
      let sb := o24Shift b
      let sab := o24Shift (mul24 a b)
      let rab := matMulVec (o24Mat a) sb
      ((rab.1 + sa.1) % 4 == sab.1 % 4) &&
      ((rab.2.1 + sa.2.1) % 4 == sab.2.1 % 4) &&
      ((rab.2.2 + sa.2.2) % 4 == sab.2.2 % 4)) = true := by
    decide
  rw [List.all_eq_true] at hall
  have hg := List.all_eq_true.mp (hall g (mem_allFin24_p36 g)) h (mem_allFin24_p36 h)
  simp only [Bool.and_eq_true] at hg
  have h0 : ((matMulVec (o24Mat g) (o24Shift h)).1 + (o24Shift g).1) % 4 = (o24Shift (mul24 g h)).1 % 4 :=
    eq_of_beq hg.1.1
  have h1 : ((matMulVec (o24Mat g) (o24Shift h)).2.1 + (o24Shift g).2.1) % 4 = (o24Shift (mul24 g h)).2.1 % 4 :=
    eq_of_beq hg.1.2
  have h2 : ((matMulVec (o24Mat g) (o24Shift h)).2.2 + (o24Shift g).2.2) % 4 = (o24Shift (mul24 g h)).2.2 % 4 :=
    eq_of_beq hg.2
  have hdot : dot3 (actK (inv24 g) k) (o24Shift h) = dot3 k (matMulVec (o24Mat g) (o24Shift h)) := by
    have htr : o24Mat (inv24 g) = matTranspose (o24Mat g) := o24Mat_inv_eq_tr g
    simp only [actK, htr, dot3, matMulVec, matTranspose]
    grind
  rw [hdot]
  simp only [dot3]
  have hlin :
      k.1 * (o24Shift g).1 + k.2.1 * (o24Shift g).2.1 + k.2.2 * (o24Shift g).2.2 +
      (k.1 * (matMulVec (o24Mat g) (o24Shift h)).1 +
       k.2.1 * (matMulVec (o24Mat g) (o24Shift h)).2.1 +
       k.2.2 * (matMulVec (o24Mat g) (o24Shift h)).2.2) =
      k.1 * ((matMulVec (o24Mat g) (o24Shift h)).1 + (o24Shift g).1) +
      k.2.1 * ((matMulVec (o24Mat g) (o24Shift h)).2.1 + (o24Shift g).2.1) +
      k.2.2 * ((matMulVec (o24Mat g) (o24Shift h)).2.2 + (o24Shift g).2.2) := by grind
  rw [hlin]
  have hmod3 : ∀ (x y z a b c a' b' c' : Int),
      a % 4 = a' % 4 → b % 4 = b' % 4 → c % 4 = c' % 4 →
      (x * a + y * b + z * c) % 4 = (x * a' + y * b' + z * c') % 4 := by
    intro x y z a b c a' b' c' ha hb hc
    have h1' := mul_mod4_eq_zero x (a - a') (by omega)
    have h2' := mul_mod4_eq_zero y (b - b') (by omega)
    have h3' := mul_mod4_eq_zero z (c - c') (by omega)
    have hdiff : (x * a + y * b + z * c) - (x * a' + y * b' + z * c') =
        x * (a - a') + y * (b - b') + z * (c - c') := by grind
    omega
  exact hmod3 k.1 k.2.1 k.2.2 _ _ _ _ _ _ h0 h1 h2

private theorem strainABCHat_affine_equiv_int (g : Fin 24) (p : KVec) (hp : p ∈ shell1Modes) :
    let rp := actK g p
    let ph := powIInt (-(dot3 rp (o24Shift g)))
    let ex : C3I := ((1, 0), (0, 0), (0, 0))
    let ey : C3I := ((0, 0), (1, 0), (0, 0))
    let ez : C3I := ((0, 0), (0, 0), (1, 0))
    cMatMulC3I (strainABCInt rp) (matMulC3I (o24Mat g) ex) =
      c3IMul ph (matMulC3I (o24Mat g) (cMatMulC3I (strainABCInt p) ex)) ∧
    cMatMulC3I (strainABCInt rp) (matMulC3I (o24Mat g) ey) =
      c3IMul ph (matMulC3I (o24Mat g) (cMatMulC3I (strainABCInt p) ey)) ∧
    cMatMulC3I (strainABCInt rp) (matMulC3I (o24Mat g) ez) =
      c3IMul ph (matMulC3I (o24Mat g) (cMatMulC3I (strainABCInt p) ez)) := by
  have hcheck :
      (allFin24.all fun g' => shell1Modes.all fun p' =>
        let rp := actK g' p'
        let ph := powIInt (-(dot3 rp (o24Shift g')))
        let ex : C3I := ((1, 0), (0, 0), (0, 0))
        let ey : C3I := ((0, 0), (1, 0), (0, 0))
        let ez : C3I := ((0, 0), (0, 0), (1, 0))
        (cMatMulC3I (strainABCInt rp) (matMulC3I (o24Mat g') ex) ==
          c3IMul ph (matMulC3I (o24Mat g') (cMatMulC3I (strainABCInt p') ex))) &&
        (cMatMulC3I (strainABCInt rp) (matMulC3I (o24Mat g') ey) ==
          c3IMul ph (matMulC3I (o24Mat g') (cMatMulC3I (strainABCInt p') ey))) &&
        (cMatMulC3I (strainABCInt rp) (matMulC3I (o24Mat g') ez) ==
          c3IMul ph (matMulC3I (o24Mat g') (cMatMulC3I (strainABCInt p') ez)))) = true := by
    decide
  rw [List.all_eq_true] at hcheck
  have hgp := List.all_eq_true.mp (hcheck g (mem_allFin24_p36 g)) p hp
  simp only [Bool.and_eq_true] at hgp
  exact ⟨eq_of_beq hgp.1.1, eq_of_beq hgp.1.2, eq_of_beq hgp.2⟩

private def c3IToQ4 (v : C3I) : C3 :=
  ⟨⟨(v.1.1 : Rat) / 4, (v.1.2 : Rat) / 4⟩,
   ⟨(v.2.1.1 : Rat) / 4, (v.2.1.2 : Rat) / 4⟩,
   ⟨(v.2.2.1 : Rat) / 4, (v.2.2.2 : Rat) / 4⟩⟩

private theorem powI_eq_powIInt (m : Int) :
    powI m = ⟨((powIInt m).1 : Rat), ((powIInt m).2 : Rat)⟩ := by
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hm with h | h | h | h <;> simp [powI, powIInt, h]

private theorem strainABCHat_eq_quarter_int (p : KVec) (w : C3I) :
    cMatMulC3 (strainABCHat p) ⟨⟨(w.1.1 : Rat), (w.1.2 : Rat)⟩, ⟨(w.2.1.1 : Rat), (w.2.1.2 : Rat)⟩, ⟨(w.2.2.1 : Rat), (w.2.2.2 : Rat)⟩⟩ =
    c3IToQ4 (cMatMulC3I (strainABCInt p) w) := by
  by_cases h1 : p = (1, 0, 0)
  · subst h1; simp only [strainABCHat, strainABCInt, cMatMulC3, cMatMulC3I, c3IToQ4, ciAdd, ciMul, CRat.add, CRat.mul]; congr 1 <;> congr 1 <;> push_cast <;> grind
  by_cases h2 : p = (-1, 0, 0)
  · subst h2; simp only [strainABCHat, strainABCInt, cMatMulC3, cMatMulC3I, c3IToQ4, ciAdd, ciMul, CRat.add, CRat.mul]; congr 1 <;> congr 1 <;> push_cast <;> grind
  by_cases h3 : p = (0, 1, 0)
  · subst h3; simp only [strainABCHat, strainABCInt, cMatMulC3, cMatMulC3I, c3IToQ4, ciAdd, ciMul, CRat.add, CRat.mul]; congr 1 <;> congr 1 <;> push_cast <;> grind
  by_cases h4 : p = (0, -1, 0)
  · subst h4; simp only [strainABCHat, strainABCInt, cMatMulC3, cMatMulC3I, c3IToQ4, ciAdd, ciMul, CRat.add, CRat.mul]; congr 1 <;> congr 1 <;> push_cast <;> grind
  by_cases h5 : p = (0, 0, 1)
  · subst h5; simp only [strainABCHat, strainABCInt, cMatMulC3, cMatMulC3I, c3IToQ4, ciAdd, ciMul, CRat.add, CRat.mul]; congr 1 <;> congr 1 <;> push_cast <;> grind
  by_cases h6 : p = (0, 0, -1)
  · subst h6; simp only [strainABCHat, strainABCInt, cMatMulC3, cMatMulC3I, c3IToQ4, ciAdd, ciMul, CRat.add, CRat.mul]; congr 1 <;> congr 1 <;> push_cast <;> grind
  have hS1 : strainABCHat p = ((⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)) := by
    unfold strainABCHat; split <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 | exact absurd rfl h5 | exact absurd rfl h6
  have hS2 : strainABCInt p = (((0, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0))) := by
    unfold strainABCInt; split <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 | exact absurd rfl h5 | exact absurd rfl h6
  rw [hS1, hS2]
  simp [cMatMulC3, cMatMulC3I, c3IToQ4, ciAdd, ciMul, CRat.add, CRat.mul]; exact ⟨by grind, by grind⟩

private theorem c3IToQ4_scale_eq (r : Rat) (a b : Int) :
    r * ((a : Rat) / 4) - r * ((b : Rat) / 4) = ((r * (a : Rat)) - (r * (b : Rat))) / 4 := by
  grind

private theorem strainABCHat_affine_equiv (g : Fin 24) (p : KVec) (hp : p ∈ shell1Modes) (w : C3) :
    cMatMulC3 (strainABCHat (actK g p)) (actC3 g w) =
    c3MulCRat (powI (-(dot3 (actK g p) (o24Shift g))))
      (actC3 g (cMatMulC3 (strainABCHat p) w)) := by
  obtain ⟨hex, hey, hez⟩ := strainABCHat_affine_equiv_int g p hp
  have hbasis : ∀ (e : C3I),
      cMatMulC3I (strainABCInt (actK g p)) (matMulC3I (o24Mat g) e) =
      c3IMul (powIInt (-(dot3 (actK g p) (o24Shift g)))) (matMulC3I (o24Mat g) (cMatMulC3I (strainABCInt p) e)) →
      cMatMulC3 (strainABCHat (actK g p))
        (actC3 g ⟨⟨(e.1.1 : Rat), (e.1.2 : Rat)⟩, ⟨(e.2.1.1 : Rat), (e.2.1.2 : Rat)⟩, ⟨(e.2.2.1 : Rat), (e.2.2.2 : Rat)⟩⟩) =
      c3MulCRat (powI (-(dot3 (actK g p) (o24Shift g))))
        (actC3 g (cMatMulC3 (strainABCHat p)
          ⟨⟨(e.1.1 : Rat), (e.1.2 : Rat)⟩, ⟨(e.2.1.1 : Rat), (e.2.1.2 : Rat)⟩, ⟨(e.2.2.1 : Rat), (e.2.2.2 : Rat)⟩⟩)) := by
    intro e he
    let v : C3I := cMatMulC3I (strainABCInt p) e
    let ph : CInt32 := powIInt (-(dot3 (actK g p) (o24Shift g)))
    have hact_e : actC3 g ⟨⟨(e.1.1 : Rat), (e.1.2 : Rat)⟩, ⟨(e.2.1.1 : Rat), (e.2.1.2 : Rat)⟩, ⟨(e.2.2.1 : Rat), (e.2.2.2 : Rat)⟩⟩ =
        ⟨⟨((matMulC3I (o24Mat g) e).1.1 : Rat), ((matMulC3I (o24Mat g) e).1.2 : Rat)⟩,
         ⟨((matMulC3I (o24Mat g) e).2.1.1 : Rat), ((matMulC3I (o24Mat g) e).2.1.2 : Rat)⟩,
         ⟨((matMulC3I (o24Mat g) e).2.2.1 : Rat), ((matMulC3I (o24Mat g) e).2.2.2 : Rat)⟩⟩ := by
      simp only [actC3, matMulC3, matMulC3I]; congr 1 <;> congr 1 <;> push_cast <;> rfl
    have hact_v : actC3 g (c3IToQ4 v) = c3IToQ4 (matMulC3I (o24Mat g) v) := by
      simp only [actC3, matMulC3, matMulC3I, c3IToQ4]
      congr 1 <;> congr 1 <;> simp only [Rat.intCast_add, Rat.intCast_mul] <;> grind
    have hmul_ph : c3MulCRat ⟨(ph.1 : Rat), (ph.2 : Rat)⟩ (c3IToQ4 (matMulC3I (o24Mat g) v)) =
        c3IToQ4 (c3IMul ph (matMulC3I (o24Mat g) v)) := by
      simp only [c3MulCRat, c3IToQ4, c3IMul, ciMul, CRat.mul]
      congr 1 <;> congr 1 <;> simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul] <;> grind
    rw [hact_e, strainABCHat_eq_quarter_int, strainABCHat_eq_quarter_int, powI_eq_powIInt, he, hact_v, hmul_ph]
  have hx := hbasis ((1, 0), (0, 0), (0, 0)) hex
  have hy := hbasis ((0, 0), (1, 0), (0, 0)) hey
  have hz := hbasis ((0, 0), (0, 0), (1, 0)) hez
  cases w with | mk wx wy wz =>
  cases wx; cases wy; cases wz
  simp only [cMatMulC3, actC3, matMulC3, c3MulCRat, CRat.mul, CRat.add] at hx hy hz ⊢
  simp only [C3.mk.injEq, CRat.mk.injEq] at hx hy hz ⊢
  refine ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

private theorem abcStrainBilin_add_left (modes : List KVec) (u1 u2 v : KVec → C3) :
    abcStrainBilin modes (fun k => c3Add (u1 k) (u2 k)) v =
    abcStrainBilin modes u1 v + abcStrainBilin modes u2 v := by
  have hgen : ∀ (ls tgt : List KVec),
      ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (c3Add (u1 k) (u2 k)) (cMatMulC3 (strainABCHat p) (v (kSub k p))) + acc2
        else acc2) acc) 0 =
      ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (u1 k) (cMatMulC3 (strainABCHat p) (v (kSub k p))) + acc2
        else acc2) acc) 0 +
      ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (u2 k) (cMatMulC3 (strainABCHat p) (v (kSub k p))) + acc2
        else acc2) acc) 0 := by
    intro ls tgt
    induction ls with
    | nil => simp; grind
    | cons x xs ihx =>
      simp only [List.foldr_cons]
      rw [ihx]
      have hi : ∀ (ps : List KVec) (b1 b2 : Rat),
          ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (c3Add (u1 x) (u2 x)) (cMatMulC3 (strainABCHat p) (v (kSub x p))) + acc2
            else acc2) (b1 + b2) =
          ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (u1 x) (cMatMulC3 (strainABCHat p) (v (kSub x p))) + acc2
            else acc2) b1 +
          ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (u2 x) (cMatMulC3 (strainABCHat p) (v (kSub x p))) + acc2
            else acc2) b2 := by
        intro ps b1 b2
        induction ps with
        | nil => simp
        | cons p ps ihp =>
          simp only [List.foldr_cons]
          split
          · rw [ihp]; simp only [c3RealInner, c3Add, CRat.add]; grind
          · exact ihp
      exact hi shell1Modes _ _
  exact hgen modes modes

private theorem abcStrainBilin_add_right (modes : List KVec) (u v1 v2 : KVec → C3) :
    abcStrainBilin modes u (fun k => c3Add (v1 k) (v2 k)) =
    abcStrainBilin modes u v1 + abcStrainBilin modes u v2 := by
  have hgen : ∀ (ls tgt : List KVec),
      ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (u k) (cMatMulC3 (strainABCHat p) (c3Add (v1 (kSub k p)) (v2 (kSub k p)))) + acc2
        else acc2) acc) 0 =
      ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v1 (kSub k p))) + acc2
        else acc2) acc) 0 +
      ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v2 (kSub k p))) + acc2
        else acc2) acc) 0 := by
    intro ls tgt
    induction ls with
    | nil => simp; grind
    | cons x xs ihx =>
      simp only [List.foldr_cons]
      rw [ihx]
      have hi : ∀ (ps : List KVec) (b1 b2 : Rat),
          ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (u x) (cMatMulC3 (strainABCHat p) (c3Add (v1 (kSub x p)) (v2 (kSub x p)))) + acc2
            else acc2) (b1 + b2) =
          ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (u x) (cMatMulC3 (strainABCHat p) (v1 (kSub x p))) + acc2
            else acc2) b1 +
          ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (u x) (cMatMulC3 (strainABCHat p) (v2 (kSub x p))) + acc2
            else acc2) b2 := by
        intro ps b1 b2
        induction ps with
        | nil => simp
        | cons p ps ihp =>
          simp only [List.foldr_cons]
          split
          · rw [ihp]; simp only [c3RealInner, cMatMulC3, c3Add, CRat.mul, CRat.add]; grind
          · exact ihp
      exact hi shell1Modes _ _
  exact hgen modes modes

private theorem abcStrainBilin_scale_left (modes : List KVec) (a : Rat) (u v : KVec → C3) :
    abcStrainBilin modes (fun k => c3Scale a (u k)) v = a * abcStrainBilin modes u v := by
  have hgen : ∀ (ls tgt : List KVec),
      ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (c3Scale a (u k)) (cMatMulC3 (strainABCHat p) (v (kSub k p))) + acc2
        else acc2) acc) 0 =
      a * ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v (kSub k p))) + acc2
        else acc2) acc) 0 := by
    intro ls tgt
    induction ls with
    | nil => simp
    | cons x xs ihx =>
      simp only [List.foldr_cons]
      rw [ihx]
      have hi : ∀ (ps : List KVec) (b : Rat),
          ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (c3Scale a (u x)) (cMatMulC3 (strainABCHat p) (v (kSub x p))) + acc2
            else acc2) (a * b) =
          a * ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (u x) (cMatMulC3 (strainABCHat p) (v (kSub x p))) + acc2
            else acc2) b := by
        intro ps b
        induction ps with
        | nil => simp
        | cons p ps ihp =>
          simp only [List.foldr_cons]
          split
          · rw [ihp]; simp only [c3RealInner, c3Scale]; grind
          · exact ihp
      exact hi shell1Modes _
  exact hgen modes modes

private theorem abcStrainBilin_scale_right (modes : List KVec) (a : Rat) (u v : KVec → C3) :
    abcStrainBilin modes u (fun k => c3Scale a (v k)) = a * abcStrainBilin modes u v := by
  have hgen : ∀ (ls tgt : List KVec),
      ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (u k) (cMatMulC3 (strainABCHat p) (c3Scale a (v (kSub k p)))) + acc2
        else acc2) acc) 0 =
      a * ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v (kSub k p))) + acc2
        else acc2) acc) 0 := by
    intro ls tgt
    induction ls with
    | nil => simp
    | cons x xs ihx =>
      simp only [List.foldr_cons]
      rw [ihx]
      have hi : ∀ (ps : List KVec) (b : Rat),
          ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (u x) (cMatMulC3 (strainABCHat p) (c3Scale a (v (kSub x p)))) + acc2
            else acc2) (a * b) =
          a * ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (u x) (cMatMulC3 (strainABCHat p) (v (kSub x p))) + acc2
            else acc2) b := by
        intro ps b
        induction ps with
        | nil => simp
        | cons p ps ihp =>
          simp only [List.foldr_cons]
          split
          · rw [ihp]; simp only [c3RealInner, cMatMulC3, c3Scale, CRat.mul, CRat.add]; grind
          · exact ihp
      exact hi shell1Modes _
  exact hgen modes modes

private theorem abcStrainBilin_zero_left (modes : List KVec) (v : KVec → C3) :
    abcStrainBilin modes (fun _ => c3Zero) v = 0 := by
  have h := abcStrainBilin_scale_left modes 0 (fun _ => c3Zero) v
  have hz : (fun _ : KVec => c3Scale 0 c3Zero) = (fun _ => c3Zero) := by
    funext _; simp [c3Scale, c3Zero, CRat.zero]
  rw [hz] at h
  rw [h]; grind

private theorem abcStrainBilin_zero_right (modes : List KVec) (u : KVec → C3) :
    abcStrainBilin modes u (fun _ => c3Zero) = 0 := by
  have h := abcStrainBilin_scale_right modes 0 u (fun _ => c3Zero)
  have hz : (fun _ : KVec => c3Scale 0 c3Zero) = (fun _ => c3Zero) := by
    funext _; simp [c3Scale, c3Zero, CRat.zero]
  rw [hz] at h
  rw [h]; grind

private theorem abcStrainBilin_sumFin24_left (modes : List KVec) (f : Fin 24 → KVec → C3) (v : KVec → C3) :
    abcStrainBilin modes (fun k => sumFin24 (fun g => f g k)) v =
    sumFin24Rat (fun g => abcStrainBilin modes (f g) v) := by
  unfold sumFin24 sumFin24Rat
  have hgen : ∀ (gs : List (Fin 24)),
      abcStrainBilin modes (fun k => gs.foldr (fun g acc => c3Add (f g k) acc) c3Zero) v =
      gs.foldr (fun g acc => abcStrainBilin modes (f g) v + acc) 0 := by
    intro gs
    induction gs with
    | nil => exact abcStrainBilin_zero_left modes v
    | cons g gs ih =>
      simp only [List.foldr_cons]
      rw [abcStrainBilin_add_left, ih]
  exact hgen allFin24

private theorem abcStrainBilin_sumFin24_right (modes : List KVec) (u : KVec → C3) (f : Fin 24 → KVec → C3) :
    abcStrainBilin modes u (fun k => sumFin24 (fun g => f g k)) =
    sumFin24Rat (fun g => abcStrainBilin modes u (f g)) := by
  unfold sumFin24 sumFin24Rat
  have hgen : ∀ (gs : List (Fin 24)),
      abcStrainBilin modes u (fun k => gs.foldr (fun g acc => c3Add (f g k) acc) c3Zero) =
      gs.foldr (fun g acc => abcStrainBilin modes u (f g) + acc) 0 := by
    intro gs
    induction gs with
    | nil => exact abcStrainBilin_zero_right modes u
    | cons g gs ih =>
      simp only [List.foldr_cons]
      rw [abcStrainBilin_add_right, ih]
  exact hgen allFin24

private theorem foldr_add_perm_rat {α : Type} {l1 l2 : List α} (h : List.Perm l1 l2) (f : α → Rat) :
    l1.foldr (fun x acc => f x + acc) 0 = l2.foldr (fun x acc => f x + acc) 0 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons, ih]
  | swap x y _ => simp only [List.foldr_cons]; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem foldr_add_eq_sum_pairs {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Rat) :
    l1.foldr (fun x acc => l2.foldr (fun y acc2 => f x y + acc2) acc) 0 =
    (l1.flatMap (fun x => l2.map (fun y => (x, y)))).foldr (fun p acc => f p.1 p.2 + acc) 0 := by
  induction l1 with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.flatMap_cons, List.foldr_append]
    rw [ih]
    have hmap : ∀ (ys : List β) (b : Rat),
        ys.foldr (fun y acc2 => f x y + acc2) b =
        (ys.map (fun y => (x, y))).foldr (fun p acc => f p.1 p.2 + acc) b := by
      intro ys b
      induction ys with
      | nil => simp
      | cons y ys ihy => simp only [List.foldr_cons, List.map_cons, ihy]
    exact hmap l2 _

/-- Canonical list of all valid coupling pairs `(k, p) ∈ shell123Modes × shell1Modes`
    with `k - p ∈ shell123Modes`. -/
private def validPairs123 : List (KVec × KVec) :=
  (shell123Modes.flatMap (fun k => shell1Modes.map (fun p => (k, p)))).filter
    (fun kp => shell123Modes.contains (kSub kp.1 kp.2))

private theorem abcStrainBilin_eq_validPairs (u v : KVec → C3) :
    abcStrainBilin shell123Modes u v =
    validPairs123.foldr (fun kp acc =>
      c3RealInner (u kp.1) (cMatMulC3 (strainABCHat kp.2) (v (kSub kp.1 kp.2))) + acc) 0 := by
  unfold abcStrainBilin validPairs123
  have hlift : ∀ (ls ps : List KVec),
      ls.foldr (fun k acc => ps.foldr (fun p acc2 =>
        if kSub k p ∈ shell123Modes then c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v (kSub k p))) + acc2
        else acc2) acc) 0 =
      ls.foldr (fun k acc => ps.foldr (fun p acc2 =>
        (if kSub k p ∈ shell123Modes then c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v (kSub k p))) else 0) + acc2) acc) 0 := by
    intro ls ps
    induction ls with
    | nil => simp
    | cons k ls ih =>
      simp only [List.foldr_cons]
      rw [ih]
      have hi : ∀ (qs : List KVec) (b : Rat),
          qs.foldr (fun p acc2 =>
            if kSub k p ∈ shell123Modes then c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v (kSub k p))) + acc2
            else acc2) b =
          qs.foldr (fun p acc2 =>
            (if kSub k p ∈ shell123Modes then c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v (kSub k p))) else 0) + acc2) b := by
        intro qs b
        induction qs with
        | nil => simp
        | cons p qs ihq =>
          simp only [List.foldr_cons]
          by_cases hm : kSub k p ∈ shell123Modes <;> simp only [hm, ↓reduceIte, ihq] <;> grind
      exact hi ps _
  have hfilt : ∀ (l : List (KVec × KVec)),
      l.foldr (fun kp acc =>
        (if kSub kp.1 kp.2 ∈ shell123Modes then c3RealInner (u kp.1) (cMatMulC3 (strainABCHat kp.2) (v (kSub kp.1 kp.2))) else 0) + acc) 0 =
      (l.filter (fun kp => shell123Modes.contains (kSub kp.1 kp.2))).foldr (fun kp acc =>
        c3RealInner (u kp.1) (cMatMulC3 (strainABCHat kp.2) (v (kSub kp.1 kp.2))) + acc) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons kp l ih =>
      simp only [List.foldr_cons, List.filter_cons]
      by_cases hmem : kSub kp.1 kp.2 ∈ shell123Modes
      · have hcont : shell123Modes.contains (kSub kp.1 kp.2) = true := List.elem_eq_true_of_mem hmem
        simp only [hmem, hcont, ↓reduceIte, List.foldr_cons, ih]
      · have hcont : shell123Modes.contains (kSub kp.1 kp.2) = false := by
          cases hc : shell123Modes.contains (kSub kp.1 kp.2)
          · rfl
          · exact absurd (List.mem_of_elem_eq_true hc) hmem
        simp only [hmem, hcont, ↓reduceIte, Bool.false_eq_true, ih]; grind
  rw [hlift shell123Modes shell1Modes, foldr_add_eq_sum_pairs, hfilt]

private theorem validPairs_nodup : validPairs123.Nodup := by
  decide

private theorem validPairs_perm_swap :
    List.Perm validPairs123 (validPairs123.map (fun kp => (kSub kp.1 kp.2, kNeg kp.2))) := by
  have hnd2 : (validPairs123.map (fun kp => (kSub kp.1 kp.2, kNeg kp.2))).Nodup :=
    nodup_map_of_inj (fun a b hab => by simp only [kSub, kNeg, Prod.mk.injEq] at hab ⊢; grind) validPairs_nodup
  have hsub : validPairs123.all (fun kp =>
      (validPairs123.map (fun x => (kSub x.1 x.2, kNeg x.2))).contains kp) = true := by decide
  exact perm_of_nodup_len_sub validPairs123 _ validPairs_nodup hnd2 (by simp)
    (fun x hx => List.mem_of_elem_eq_true (List.all_eq_true.mp hsub x hx))

private theorem actK_inj (g : Fin 24) {a b : KVec} (h : actK g a = actK g b) : a = b := by
  have horth : matMul (matTranspose (o24Mat g)) (o24Mat g) = idMat3 := o24Mat_orth_l g
  have h1 : matMulVec (matTranspose (o24Mat g)) (actK g a) = a :=
    matMulVec_transpose_cancel (o24Mat g) a horth
  have h2 : matMulVec (matTranspose (o24Mat g)) (actK g b) = b :=
    matMulVec_transpose_cancel (o24Mat g) b horth
  rw [← h1, ← h2, h]

private theorem validPairs_mem_closed (g : Fin 24) :
    ∀ kp ∈ validPairs123, (actK g kp.1, actK g kp.2) ∈ validPairs123 := by
  have hsub : allFin24.all (fun g' =>
      validPairs123.all (fun kp =>
        validPairs123.contains (actK g' kp.1, actK g' kp.2))) = true := by decide
  intro kp hkp
  exact List.mem_of_elem_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp hsub g (mem_allFin24_p36 g)) kp hkp)

private theorem validPairs_perm_actK (g : Fin 24) :
    List.Perm (validPairs123.map (fun kp => (actK g kp.1, actK g kp.2))) validPairs123 := by
  have hnd2 : (validPairs123.map (fun kp => (actK g kp.1, actK g kp.2))).Nodup :=
    nodup_map_of_inj (fun a b hab => by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      simp only [Prod.mk.injEq] at hab ⊢
      exact ⟨actK_inj g hab.1, actK_inj g hab.2⟩) validPairs_nodup
  refine perm_of_nodup_len_sub _ validPairs123 hnd2 validPairs_nodup (by simp) ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨kp, hkp, rfl⟩
  exact validPairs_mem_closed g kp hkp

private theorem validPairs_mem_shell1 (kp : KVec × KVec) (hkp : kp ∈ validPairs123) :
    kp.2 ∈ shell1Modes := by
  have hall : validPairs123.all (fun x => shell1Modes.contains x.2) = true := by decide
  exact List.mem_of_elem_eq_true (List.all_eq_true.mp hall kp hkp)

private theorem validPairs_mem_shell123_left (kp : KVec × KVec) (hkp : kp ∈ validPairs123) :
    kp.1 ∈ shell123Modes := by
  have hall : validPairs123.all (fun x => shell123Modes.contains x.1) = true := by decide
  exact List.mem_of_elem_eq_true (List.all_eq_true.mp hall kp hkp)

private theorem validPairs_mem_shell123_sub (kp : KVec × KVec) (hkp : kp ∈ validPairs123) :
    kSub kp.1 kp.2 ∈ shell123Modes := by
  have hall : validPairs123.all (fun x => shell123Modes.contains (kSub x.1 x.2)) = true := by decide
  exact List.mem_of_elem_eq_true (List.all_eq_true.mp hall kp hkp)

private theorem abcStrainBilin_symm (u v : KVec → C3) :
    abcStrainBilin shell123Modes u v = abcStrainBilin shell123Modes v u := by
  rw [abcStrainBilin_eq_validPairs u v, abcStrainBilin_eq_validPairs v u]
  rw [foldr_add_perm_rat validPairs_perm_swap]
  have hmap : ∀ (l : List (KVec × KVec)),
      (∀ kp ∈ l, kp.2 ∈ shell1Modes) →
      (l.map (fun kp => (kSub kp.1 kp.2, kNeg kp.2))).foldr
        (fun kp acc => c3RealInner (u kp.1) (cMatMulC3 (strainABCHat kp.2) (v (kSub kp.1 kp.2))) + acc) 0 =
      l.foldr
        (fun kp acc => c3RealInner (v kp.1) (cMatMulC3 (strainABCHat kp.2) (u (kSub kp.1 kp.2))) + acc) 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons kp l ih =>
      simp only [List.map_cons, List.foldr_cons]
      have hp : kp.2 ∈ shell1Modes := hl kp (List.mem_cons_self ..)
      have hsub : kSub (kSub kp.1 kp.2) (kNeg kp.2) = kp.1 := by
        simp only [kSub, kNeg]; grind
      rw [hsub, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      have hneg_mem : kNeg kp.2 ∈ shell1Modes := by
        simp only [shell1Modes, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
        rcases hp with h | h | h | h | h | h <;> rw [h] <;> simp [kNeg]
      have hkneg : kNeg (kNeg kp.2) = kp.2 := by simp only [kNeg]; grind
      rw [strainABCHat_symm_herm (kNeg kp.2) hneg_mem, hkneg]
  exact hmap validPairs123 validPairs_mem_shell1

private theorem abcStrainBilin_affineActField_inv (g : Fin 24) (u v : KVec → C3) :
    abcStrainBilin shell123Modes (affineActField g u) (affineActField g v) =
    abcStrainBilin shell123Modes u v := by
  rw [abcStrainBilin_eq_validPairs (affineActField g u) (affineActField g v),
      abcStrainBilin_eq_validPairs u v]
  rw [foldr_add_perm_rat (validPairs_perm_actK g).symm]
  have hmap : ∀ (l : List (KVec × KVec)),
      (∀ kp ∈ l, kp.2 ∈ shell1Modes) →
      (l.map (fun kp => (actK g kp.1, actK g kp.2))).foldr
        (fun kp acc => c3RealInner (affineActField g u kp.1)
          (cMatMulC3 (strainABCHat kp.2) (affineActField g v (kSub kp.1 kp.2))) + acc) 0 =
      l.foldr
        (fun kp acc => c3RealInner (u kp.1)
          (cMatMulC3 (strainABCHat kp.2) (v (kSub kp.1 kp.2))) + acc) 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons kp l ih =>
      simp only [List.map_cons, List.foldr_cons]
      have hp : kp.2 ∈ shell1Modes := hl kp (List.mem_cons_self ..)
      rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      have hterm :
          c3RealInner (affineActField g u (actK g kp.1))
            (cMatMulC3 (strainABCHat (actK g kp.2)) (affineActField g v (kSub (actK g kp.1) (actK g kp.2)))) =
          c3RealInner (u kp.1) (cMatMulC3 (strainABCHat kp.2) (v (kSub kp.1 kp.2))) := by
        have hksub_lin : kSub (actK g kp.1) (actK g kp.2) = actK g (kSub kp.1 kp.2) := by
          simp only [kSub, actK, matMulVec, dot3]; grind
        have hinv : o24Mat (inv24 g) = matTranspose (o24Mat g) := o24Mat_inv_eq_tr g
        have horth : matMul (matTranspose (o24Mat g)) (o24Mat g) = idMat3 := o24Mat_orth_l g
        have hcancel1 : actK (inv24 g) (actK g kp.1) = kp.1 := by
          simpa [actK, hinv] using matMulVec_transpose_cancel (o24Mat g) kp.1 horth
        have hcancel2 : actK (inv24 g) (actK g (kSub kp.1 kp.2)) = kSub kp.1 kp.2 := by
          simpa [actK, hinv] using matMulVec_transpose_cancel (o24Mat g) (kSub kp.1 kp.2) horth
        have hdot_lin :
            -(dot3 (actK g (kSub kp.1 kp.2)) (o24Shift g)) +
            -(dot3 (actK g kp.2) (o24Shift g)) =
            -(dot3 (actK g kp.1) (o24Shift g)) := by
          rw [← hksub_lin]
          simp only [kSub, dot3]
          grind
        simp only [affineActField, actField, hksub_lin, hcancel1, hcancel2]
        rw [c3MulCRat_cMatMulC3_comm, strainABCHat_affine_equiv g kp.2 hp,
            c3MulCRat_powI_mul, hdot_lin,
            c3RealInner_c3MulCRat_powI,
            c3RealInner_actC3_isometry]
      rw [hterm]
  exact hmap validPairs123 validPairs_mem_shell1

/-- Exact integer Schur character convolution identity on `O24`:
    `d_ρ · ∑_{g ∈ O24} χ_ρ(g) χ_σ(g t) = if ρ = σ then 24 · χ_ρ(t) else 0`. -/
private theorem o24_schur_char_conv_int (ρ σ : Fin 5) (t : Fin 24) :
    o24DimInt ρ * allFin24.foldr (fun g acc => chiInt ρ (classOf24 g) * chiInt σ (classOf24 (mul24 g t)) + acc) 0 =
    if ρ = σ then 24 * chiInt ρ (classOf24 t) else 0 := by
  have hall : (List.finRange 5).all (fun r => (List.finRange 5).all fun s => allFin24.all fun t' =>
      (o24DimInt r * allFin24.foldr (fun g acc => chiInt r (classOf24 g) * chiInt s (classOf24 (mul24 g t')) + acc) 0) ==
      (if r == s then 24 * chiInt r (classOf24 t') else 0)) = true := by
    decide
  rw [List.all_eq_true] at hall
  have h1 := List.all_eq_true.mp (hall ρ (by simp)) σ (by simp)
  have h2 := eq_of_beq (List.all_eq_true.mp h1 t (mem_allFin24_p36 t))
  by_cases hrs : ρ = σ
  · subst hrs; simpa using h2
  · have hb : (ρ == σ) = false := by
      cases hc : (ρ == σ)
      · rfl
      · exact absurd (eq_of_beq hc) hrs
    simpa [hrs, hb] using h2

private theorem sumFin24Rat_perm_mul_left (g : Fin 24) (f : Fin 24 → Rat) :
    sumFin24Rat (fun h => f h) = sumFin24Rat (fun t => f (mul24 g t)) := by
  unfold sumFin24Rat
  have hinj : ∀ a b : Fin 24, mul24 g a = mul24 g b → a = b := by
    have hall : allFin24.all (fun g' => allFin24.all fun a => allFin24.all fun b =>
        !(mul24 g' a == mul24 g' b) || (a == b)) = true := by decide
    intro a b hab
    have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall g (mem_allFin24_p36 g)) a (mem_allFin24_p36 a)) b (mem_allFin24_p36 b)
    have hbeq : (mul24 g a == mul24 g b) = true := beq_iff_eq.mpr hab
    rw [hbeq] at h
    exact eq_of_beq (by simpa using h)
  have hnd2 : (allFin24.map (mul24 g)).Nodup := nodup_map_of_inj hinj allFin24_nodup
  have hperm : List.Perm (allFin24.map (mul24 g)) allFin24 :=
    perm_of_nodup_len_sub _ allFin24 hnd2 allFin24_nodup (by simp) (fun x _ => mem_allFin24_p36 x)
  rw [foldr_add_perm_rat hperm.symm f]
  have hmap : ∀ (l : List (Fin 24)),
      (l.map (mul24 g)).foldr (fun x acc => f x + acc) 0 =
      l.foldr (fun t acc => f (mul24 g t) + acc) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons t ts ih => simp only [List.map_cons, List.foldr_cons, ih]
  exact hmap allFin24

private theorem sumFin24Rat_swap (f : Fin 24 → Fin 24 → Rat) :
    sumFin24Rat (fun g => sumFin24Rat (fun h => f g h)) =
    sumFin24Rat (fun h => sumFin24Rat (fun g => f g h)) := by
  unfold sumFin24Rat
  have hgen : ∀ (l1 l2 : List (Fin 24)),
      l1.foldr (fun g acc => l2.foldr (fun h acc2 => f g h + acc2) 0 + acc) 0 =
      l2.foldr (fun h acc => l1.foldr (fun g acc2 => f g h + acc2) 0 + acc) 0 := by
    intro l1 l2
    induction l1 with
    | nil =>
      simp only [List.foldr_nil]
      induction l2 with
      | nil => rfl
      | cons h hs ih => simp only [List.foldr_cons]; rw [ih]; grind
    | cons g gs ih =>
      simp only [List.foldr_cons]
      rw [ih]
      clear ih
      induction l2 with
      | nil => simp; grind
      | cons h hs ih2 =>
        simp only [List.foldr_cons]
        rw [← ih2]
        grind
  exact hgen allFin24 allFin24

private theorem sumFin24Rat_mul_left (c : Rat) (f : Fin 24 → Rat) :
    sumFin24Rat (fun g => c * f g) = c * sumFin24Rat f := by
  unfold sumFin24Rat
  have hgen : ∀ (l : List (Fin 24)),
      l.foldr (fun g acc => c * f g + acc) 0 = c * l.foldr (fun g acc => f g + acc) 0 := by
    intro l; induction l with
    | nil => simp
    | cons g gs ih => simp only [List.foldr_cons, ih]; grind
  exact hgen allFin24

private theorem sumFin24Rat_mul_right (f : Fin 24 → Rat) (c : Rat) :
    sumFin24Rat (fun g => f g * c) = sumFin24Rat f * c := by
  unfold sumFin24Rat
  have hgen : ∀ (l : List (Fin 24)),
      l.foldr (fun g acc => f g * c + acc) 0 = l.foldr (fun g acc => f g + acc) 0 * c := by
    intro l; induction l with
    | nil => simp
    | cons g gs ih => simp only [List.foldr_cons, ih]; grind
  exact hgen allFin24

private theorem sumFin24Rat_zero : sumFin24Rat (fun _ => 0) = 0 := by
  unfold sumFin24Rat
  have hgen : ∀ (l : List (Fin 24)), l.foldr (fun _ acc => (0 : Rat) + acc) 0 = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.foldr_cons, ih]; grind
  exact hgen allFin24

private theorem affineActField_mul (g h : Fin 24) (v : KVec → C3) :
    affineActField g (affineActField h v) = affineActField (mul24 g h) v := by
  funext k
  simp only [affineActField, actField]
  have hact_k : actK (inv24 h) (actK (inv24 g) k) = actK (inv24 (mul24 g h)) k := by
    have hinv : inv24 (mul24 g h) = mul24 (inv24 h) (inv24 g) := inv24_mul24_p36 g h
    have hmul : o24Mat (mul24 (inv24 h) (inv24 g)) = matMul (o24Mat (inv24 h)) (o24Mat (inv24 g)) :=
      o24Mat_mul24_p36 (inv24 h) (inv24 g)
    rcases k with ⟨k1, k2, k3⟩
    simp only [actK, hinv, hmul, matMulVec, matMul, matTranspose, dot3, Prod.mk.injEq]
    refine ⟨by grind, by grind, by grind⟩
  have hact_c : actC3 g (actC3 h (v (actK (inv24 (mul24 g h)) k))) =
      actC3 (mul24 g h) (v (actK (inv24 (mul24 g h)) k)) := by
    have hmul : o24Mat (mul24 g h) = matMul (o24Mat g) (o24Mat h) := o24Mat_mul24_p36 g h
    simp only [actC3, hmul, matMulC3, matMul, matTranspose, dot3]
    congr 1 <;> congr 1 <;> push_cast <;> grind
  rw [← c3MulCRat_actC3_comm, c3MulCRat_powI_mul, hact_k, hact_c]
  have hcoc := affine_shift_cocycle g h k
  have hmod : (-(dot3 k (o24Shift g)) + -(dot3 (actK (inv24 g) k) (o24Shift h))) % 4 =
      (-(dot3 k (o24Shift (mul24 g h)))) % 4 := by omega
  simp only [powI, hmod]

private theorem affineActField_id (v : KVec → C3) :
    affineActField ⟨3, by decide⟩ v = v := by
  funext k
  have hsh : o24Shift ⟨3, by decide⟩ = (0, 0, 0) := by decide
  have hdot : dot3 k (0, 0, 0) = 0 := by simp [dot3]
  have hinv : inv24 ⟨3, by decide⟩ = ⟨3, by decide⟩ := by decide
  have hmat : o24Mat ⟨3, by decide⟩ = idMat3 := by decide
  simp only [affineActField, hsh, actField, hinv, hmat, actK, actC3, matMulVec, matMulC3, idMat3, dot3]
  have hk : (1 * k.1 + 0 * k.2.1 + 0 * k.2.2, 0 * k.1 + 1 * k.2.1 + 0 * k.2.2, 0 * k.1 + 0 * k.2.1 + 1 * k.2.2) = k := by
    rcases k with ⟨k1, k2, k3⟩; simp
  rw [hk]
  rw [show -(k.1 * 0 + k.2.1 * 0 + k.2.2 * 0) = (0 : Int) by omega, c3MulCRat_powI_zero]
  cases v k with | mk x y z =>
  cases x; cases y; cases z
  simp only [C3.mk.injEq, CRat.mk.injEq]
  exact ⟨⟨by push_cast; grind, by push_cast; grind⟩, ⟨by push_cast; grind, by push_cast; grind⟩, ⟨by push_cast; grind, by push_cast; grind⟩⟩

private theorem affineProjField_partition_of_unity (v : KVec → C3) (k : KVec) :
    c3Add (c3Add (c3Add (c3Add (affineProjField ⟨0, by decide⟩ v k)
                              (affineProjField ⟨1, by decide⟩ v k))
                        (affineProjField ⟨2, by decide⟩ v k))
                 (affineProjField ⟨3, by decide⟩ v k))
          (affineProjField ⟨4, by decide⟩ v k) = v k := by
  have hchar_pu_int : ∀ g : Fin 24,
      o24DimInt ⟨0, by decide⟩ * chiInt ⟨0, by decide⟩ (classOf24 g) +
      o24DimInt ⟨1, by decide⟩ * chiInt ⟨1, by decide⟩ (classOf24 g) +
      o24DimInt ⟨2, by decide⟩ * chiInt ⟨2, by decide⟩ (classOf24 g) +
      o24DimInt ⟨3, by decide⟩ * chiInt ⟨3, by decide⟩ (classOf24 g) +
      o24DimInt ⟨4, by decide⟩ * chiInt ⟨4, by decide⟩ (classOf24 g) =
      if g = ⟨3, by decide⟩ then 24 else 0 := by
    have hall : allFin24.all (fun g =>
        (o24DimInt ⟨0, by decide⟩ * chiInt ⟨0, by decide⟩ (classOf24 g) +
         o24DimInt ⟨1, by decide⟩ * chiInt ⟨1, by decide⟩ (classOf24 g) +
         o24DimInt ⟨2, by decide⟩ * chiInt ⟨2, by decide⟩ (classOf24 g) +
         o24DimInt ⟨3, by decide⟩ * chiInt ⟨3, by decide⟩ (classOf24 g) +
         o24DimInt ⟨4, by decide⟩ * chiInt ⟨4, by decide⟩ (classOf24 g)) ==
        (if g == ⟨3, by decide⟩ then 24 else 0)) = true := by decide
    intro g
    have hg := eq_of_beq (List.all_eq_true.mp hall g (mem_allFin24_p36 g))
    by_cases h3 : g = ⟨3, by decide⟩
    · subst h3; simpa using hg
    · have hb : (g == ⟨3, by decide⟩) = false := by
        cases hc : (g == ⟨3, by decide⟩)
        · rfl
        · exact absurd (eq_of_beq hc) h3
      simpa [h3, hb] using hg
  have hchar_pu : ∀ g : Fin 24,
      ((o24DimFin ⟨0, by decide⟩ : Rat) / 24) * o24Char ⟨0, by decide⟩ (classOf24 g) +
      ((o24DimFin ⟨1, by decide⟩ : Rat) / 24) * o24Char ⟨1, by decide⟩ (classOf24 g) +
      ((o24DimFin ⟨2, by decide⟩ : Rat) / 24) * o24Char ⟨2, by decide⟩ (classOf24 g) +
      ((o24DimFin ⟨3, by decide⟩ : Rat) / 24) * o24Char ⟨3, by decide⟩ (classOf24 g) +
      ((o24DimFin ⟨4, by decide⟩ : Rat) / 24) * o24Char ⟨4, by decide⟩ (classOf24 g) =
      if g = ⟨3, by decide⟩ then 1 else 0 := by
    intro g
    have hi : ((o24DimInt ⟨0, by decide⟩ * chiInt ⟨0, by decide⟩ (classOf24 g) +
                o24DimInt ⟨1, by decide⟩ * chiInt ⟨1, by decide⟩ (classOf24 g) +
                o24DimInt ⟨2, by decide⟩ * chiInt ⟨2, by decide⟩ (classOf24 g) +
                o24DimInt ⟨3, by decide⟩ * chiInt ⟨3, by decide⟩ (classOf24 g) +
                o24DimInt ⟨4, by decide⟩ * chiInt ⟨4, by decide⟩ (classOf24 g) : Int) : Rat) =
              if g = ⟨3, by decide⟩ then (24 : Rat) else 0 := by
      by_cases h3 : g = ⟨3, by decide⟩
      · have h := hchar_pu_int g; rw [ite_eq_left h3] at h; rw [ite_eq_left h3, h]; rfl
      · have h := hchar_pu_int g; rw [ite_eq_right h3] at h; rw [ite_eq_right h3, h]; rfl
    simp only [o24DimInt, chiInt, o24Char] at hi ⊢
    by_cases h3 : g = ⟨3, by decide⟩
    · simp only [h3, ↓reduceIte] at hi ⊢; push_cast at hi; grind
    · simp only [h3, ↓reduceIte] at hi ⊢; push_cast at hi; grind
  have hscale_add : ∀ (a b : Rat) (w : C3),
      c3Add (c3Scale a w) (c3Scale b w) = c3Scale (a + b) w := by
    intro a b w
    simp only [c3Add, c3Scale, CRat.add]
    exact congr (congr (congr rfl (by simp only [CRat.mk.injEq]; exact ⟨(Rat.add_mul ..).symm, (Rat.add_mul ..).symm⟩))
      (by simp only [CRat.mk.injEq]; exact ⟨(Rat.add_mul ..).symm, (Rat.add_mul ..).symm⟩))
      (by simp only [CRat.mk.injEq]; exact ⟨(Rat.add_mul ..).symm, (Rat.add_mul ..).symm⟩)
  have hscale_mul : ∀ (a b : Rat) (w : C3),
      c3Scale a (c3Scale b w) = c3Scale (a * b) w := by
    intro a b w
    simp only [c3Scale]
    exact congr (congr (congr rfl (by simp only [CRat.mk.injEq]; exact ⟨(Rat.mul_assoc ..).symm, (Rat.mul_assoc ..).symm⟩))
      (by simp only [CRat.mk.injEq]; exact ⟨(Rat.mul_assoc ..).symm, (Rat.mul_assoc ..).symm⟩))
      (by simp only [CRat.mk.injEq]; exact ⟨(Rat.mul_assoc ..).symm, (Rat.mul_assoc ..).symm⟩)
  have hscale_c3Add : ∀ (c : Rat) (a b : C3),
      c3Scale c (c3Add a b) = c3Add (c3Scale c a) (c3Scale c b) := by
    intro c a b
    simp only [c3Scale, c3Add, CRat.add]
    exact congr (congr (congr rfl (by simp only [CRat.mk.injEq]; exact ⟨Rat.mul_add .., Rat.mul_add ..⟩))
      (by simp only [CRat.mk.injEq]; exact ⟨Rat.mul_add .., Rat.mul_add ..⟩))
      (by simp only [CRat.mk.injEq]; exact ⟨Rat.mul_add .., Rat.mul_add ..⟩)
  have hpull : ∀ (ρ : Fin 5),
      affineProjField ρ v k =
      sumFin24 (fun g => c3Scale (((o24DimFin ρ : Rat) / 24) * o24Char ρ (classOf24 g)) (affineActField g v k)) := by
    intro ρ; unfold affineProjField sumFin24
    have hgen : ∀ (c : Rat) (gs : List (Fin 24)),
        c3Scale c (gs.foldr (fun g acc => c3Add (c3Scale (o24Char ρ (classOf24 g)) (affineActField g v k)) acc) c3Zero) =
        gs.foldr (fun g acc => c3Add (c3Scale (c * o24Char ρ (classOf24 g)) (affineActField g v k)) acc) c3Zero := by
      intro c gs; induction gs with
      | nil => simp [c3Scale, c3Zero, CRat.zero]
      | cons g gs ih =>
        simp only [List.foldr_cons, hscale_c3Add, ih, hscale_mul]
    exact hgen ((o24DimFin ρ : Rat) / 24) allFin24
  have hc3_interchange : ∀ (a b c d : C3),
      c3Add (c3Add a b) (c3Add c d) = c3Add (c3Add a c) (c3Add b d) := by
    intro a b c d
    simp only [c3Add, CRat.add]
    exact congr (congr (congr rfl (by simp only [CRat.mk.injEq]; exact ⟨by grind, by grind⟩))
      (by simp only [CRat.mk.injEq]; exact ⟨by grind, by grind⟩))
      (by simp only [CRat.mk.injEq]; exact ⟨by grind, by grind⟩)
  have hsum2_add : ∀ (l : List (Fin 24)) (f1 f2 : Fin 24 → C3),
      c3Add (l.foldr (fun g acc => c3Add (f1 g) acc) c3Zero)
            (l.foldr (fun g acc => c3Add (f2 g) acc) c3Zero) =
      l.foldr (fun g acc => c3Add (c3Add (f1 g) (f2 g)) acc) c3Zero := by
    intro l f1 f2; induction l with
    | nil =>
      simp only [List.foldr_nil, c3Add, c3Zero, CRat.add, CRat.zero]
      exact congr (congr (congr rfl (by simp only [CRat.mk.injEq]; exact ⟨by grind, by grind⟩))
        (by simp only [CRat.mk.injEq]; exact ⟨by grind, by grind⟩))
        (by simp only [CRat.mk.injEq]; exact ⟨by grind, by grind⟩)
    | cons g gs ih =>
      simp only [List.foldr_cons, ← ih]
      exact hc3_interchange ..
  have hsum5_add : ∀ (l : List (Fin 24)) (f : Fin 5 → Fin 24 → C3),
      c3Add (c3Add (c3Add (c3Add (l.foldr (fun g acc => c3Add (f ⟨0, by decide⟩ g) acc) c3Zero)
                                (l.foldr (fun g acc => c3Add (f ⟨1, by decide⟩ g) acc) c3Zero))
                          (l.foldr (fun g acc => c3Add (f ⟨2, by decide⟩ g) acc) c3Zero))
                   (l.foldr (fun g acc => c3Add (f ⟨3, by decide⟩ g) acc) c3Zero))
            (l.foldr (fun g acc => c3Add (f ⟨4, by decide⟩ g) acc) c3Zero) =
      l.foldr (fun g acc =>
        c3Add (c3Add (c3Add (c3Add (c3Add (f ⟨0, by decide⟩ g) (f ⟨1, by decide⟩ g))
                                   (f ⟨2, by decide⟩ g))
                            (f ⟨3, by decide⟩ g))
                     (f ⟨4, by decide⟩ g)) acc) c3Zero := by
    intro l f
    rw [hsum2_add, hsum2_add, hsum2_add, hsum2_add]
  simp only [hpull]; unfold sumFin24
  rw [hsum5_add allFin24 (fun ρ g => c3Scale (((o24DimFin ρ : Rat) / 24) * o24Char ρ (classOf24 g)) (affineActField g v k))]
  have hterm : ∀ g : Fin 24,
      c3Add (c3Add (c3Add (c3Add
        (c3Scale (((o24DimFin ⟨0, by decide⟩ : Rat) / 24) * o24Char ⟨0, by decide⟩ (classOf24 g)) (affineActField g v k))
        (c3Scale (((o24DimFin ⟨1, by decide⟩ : Rat) / 24) * o24Char ⟨1, by decide⟩ (classOf24 g)) (affineActField g v k)))
        (c3Scale (((o24DimFin ⟨2, by decide⟩ : Rat) / 24) * o24Char ⟨2, by decide⟩ (classOf24 g)) (affineActField g v k)))
        (c3Scale (((o24DimFin ⟨3, by decide⟩ : Rat) / 24) * o24Char ⟨3, by decide⟩ (classOf24 g)) (affineActField g v k)))
        (c3Scale (((o24DimFin ⟨4, by decide⟩ : Rat) / 24) * o24Char ⟨4, by decide⟩ (classOf24 g)) (affineActField g v k)) =
      if g = ⟨3, by decide⟩ then affineActField ⟨3, by decide⟩ v k else c3Zero := by
    intro g
    simp only [hscale_add, hchar_pu g]
    by_cases hg : g = ⟨3, by decide⟩
    · subst hg
      simp only [↓reduceIte, c3Scale]
      cases (affineActField ⟨3, by decide⟩ v k) with | mk x y z =>
      cases x; cases y; cases z; congr 1 <;> congr 1 <;> grind
    · simp only [hg, ↓reduceIte, c3Scale, c3Zero]; congr 1 <;> congr 1 <;> grind
  have hzero_l : ∀ w : C3, c3Add c3Zero w = w := fun w => by
    cases w with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Add, c3Zero, CRat.add, CRat.zero]
    exact congr (congr (congr rfl (by simp only [CRat.mk.injEq]; exact ⟨by grind, by grind⟩))
      (by simp only [CRat.mk.injEq]; exact ⟨by grind, by grind⟩))
      (by simp only [CRat.mk.injEq]; exact ⟨by grind, by grind⟩)
  have hzero_r : ∀ w : C3, c3Add w c3Zero = w := fun w => by
    cases w with | mk x y z =>
    cases x; cases y; cases z
    simp only [c3Add, c3Zero, CRat.add, CRat.zero]
    exact congr (congr (congr rfl (by simp only [CRat.mk.injEq]; exact ⟨by grind, by grind⟩))
      (by simp only [CRat.mk.injEq]; exact ⟨by grind, by grind⟩))
      (by simp only [CRat.mk.injEq]; exact ⟨by grind, by grind⟩)
  have hpick : allFin24.foldr (fun g acc =>
      c3Add (if g = ⟨3, by decide⟩ then affineActField ⟨3, by decide⟩ v k else c3Zero) acc) c3Zero =
      affineActField ⟨3, by decide⟩ v k := by
    have hgen : ∀ (l : List (Fin 24)), l.Nodup →
        l.foldr (fun g acc =>
          c3Add (if g = ⟨3, by decide⟩ then affineActField ⟨3, by decide⟩ v k else c3Zero) acc) c3Zero =
        if (⟨3, by decide⟩ : Fin 24) ∈ l then affineActField ⟨3, by decide⟩ v k else c3Zero := by
      intro l hnd; induction l with
      | nil => simp
      | cons g gs ih =>
        have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.foldr_cons, List.mem_cons, ih hnd']
        by_cases hg : g = ⟨3, by decide⟩
        · subst hg
          have hnot' : ¬(⟨3, by decide⟩ : Fin 24) ∈ gs := hnot
          rw [ite_eq_left rfl, ite_eq_right hnot', ite_eq_left (Or.inl rfl), hzero_r]
        · rw [ite_eq_right hg, hzero_l]
          by_cases hm : (⟨3, by decide⟩ : Fin 24) ∈ gs
          · rw [ite_eq_left hm, ite_eq_left (Or.inr hm)]
          · rw [ite_eq_right hm, ite_eq_right (fun h => h.elim (fun he => hg he.symm) hm)]
    rw [hgen allFin24 allFin24_nodup, ite_eq_left (mem_allFin24_p36 ⟨3, by decide⟩)]
  have hfold_eq : ∀ (l : List (Fin 24)) (f1 f2 : Fin 24 → C3),
      (∀ g, f1 g = f2 g) →
      l.foldr (fun g acc => c3Add (f1 g) acc) c3Zero = l.foldr (fun g acc => c3Add (f2 g) acc) c3Zero := by
    intro l f1 f2 hf; induction l with
    | nil => rfl
    | cons g gs ih => simp only [List.foldr_cons, hf g, ih]
  rw [hfold_eq allFin24 _ _ hterm, hpick, affineActField_id]

private theorem abcStrainBilin_affineProj_orth (ρ σ : Fin 5) (u v : KVec → C3) :
    abcStrainBilin shell123Modes (affineProjField ρ u) (affineProjField σ v) =
    if ρ = σ then
      ((o24DimFin ρ : Rat) / 24) * sumFin24Rat (fun t =>
        o24Char ρ (classOf24 t) * abcStrainBilin shell123Modes u (affineActField t v))
    else 0 := by
  unfold affineProjField
  rw [abcStrainBilin_scale_left, abcStrainBilin_scale_right,
      abcStrainBilin_sumFin24_left]
  simp only [abcStrainBilin_scale_left, abcStrainBilin_sumFin24_right, abcStrainBilin_scale_right]
  have hshift : ∀ g : Fin 24,
      sumFin24Rat (fun h => o24Char σ (classOf24 h) *
        abcStrainBilin shell123Modes (affineActField g u) (affineActField h v)) =
      sumFin24Rat (fun t => o24Char σ (classOf24 (mul24 g t)) *
        abcStrainBilin shell123Modes u (affineActField t v)) := by
    intro g
    rw [sumFin24Rat_perm_mul_left g]
    congr 1; funext t
    rw [← affineActField_mul g t v, abcStrainBilin_affineActField_inv g u (affineActField t v)]
  have hpull_g : ∀ g : Fin 24,
      sumFin24Rat (fun h => o24Char σ (classOf24 h) *
        (o24Char ρ (classOf24 g) * abcStrainBilin shell123Modes (affineActField g u) (affineActField h v))) =
      o24Char ρ (classOf24 g) *
        sumFin24Rat (fun h => o24Char σ (classOf24 h) *
          abcStrainBilin shell123Modes (affineActField g u) (affineActField h v)) := by
    intro g; rw [← sumFin24Rat_mul_left]; congr 1; funext h; grind
  have hrewrite :
      sumFin24Rat (fun g => sumFin24Rat (fun h => o24Char σ (classOf24 h) *
        (o24Char ρ (classOf24 g) * abcStrainBilin shell123Modes (affineActField g u) (affineActField h v)))) =
      sumFin24Rat (fun g => o24Char ρ (classOf24 g) *
        sumFin24Rat (fun t => o24Char σ (classOf24 (mul24 g t)) *
          abcStrainBilin shell123Modes u (affineActField t v))) := by
    congr 1; funext g; rw [hpull_g g, hshift g]
  rw [hrewrite]
  have hpull :
      sumFin24Rat (fun g => o24Char ρ (classOf24 g) *
        sumFin24Rat (fun t => o24Char σ (classOf24 (mul24 g t)) *
          abcStrainBilin shell123Modes u (affineActField t v))) =
      sumFin24Rat (fun t =>
        sumFin24Rat (fun g => o24Char ρ (classOf24 g) * o24Char σ (classOf24 (mul24 g t))) *
          abcStrainBilin shell123Modes u (affineActField t v)) := by
    have h1 : ∀ g : Fin 24,
        o24Char ρ (classOf24 g) * sumFin24Rat (fun t => o24Char σ (classOf24 (mul24 g t)) *
          abcStrainBilin shell123Modes u (affineActField t v)) =
        sumFin24Rat (fun t => (o24Char ρ (classOf24 g) * o24Char σ (classOf24 (mul24 g t))) *
          abcStrainBilin shell123Modes u (affineActField t v)) := by
      intro g; rw [← sumFin24Rat_mul_left]; congr 1; funext t; grind
    simp only [h1]
    rw [sumFin24Rat_swap]
    congr 1; funext t
    rw [sumFin24Rat_mul_right]
  rw [hpull]
  have hschur_rat : ∀ t : Fin 24,
      (o24DimFin ρ : Rat) * sumFin24Rat (fun g => o24Char ρ (classOf24 g) * o24Char σ (classOf24 (mul24 g t))) =
      if ρ = σ then 24 * o24Char ρ (classOf24 t) else 0 := by
    intro t
    have hi : ((o24DimInt ρ * allFin24.foldr (fun g acc => chiInt ρ (classOf24 g) * chiInt σ (classOf24 (mul24 g t)) + acc) 0 : Int) : Rat) =
              ((if ρ = σ then 24 * chiInt ρ (classOf24 t) else 0 : Int) : Rat) := by
      exact_mod_cast o24_schur_char_conv_int ρ σ t
    have hfold_cast : ∀ (l : List (Fin 24)),
        ((l.foldr (fun g acc => chiInt ρ (classOf24 g) * chiInt σ (classOf24 (mul24 g t)) + acc) 0 : Int) : Rat) =
        l.foldr (fun g acc => o24Char ρ (classOf24 g) * o24Char σ (classOf24 (mul24 g t)) + acc) 0 := by
      intro l; induction l with
      | nil => simp
      | cons g gs ih => simp only [List.foldr_cons, Rat.intCast_add, Rat.intCast_mul, ih]; rfl
    unfold sumFin24Rat
    rw [← hfold_cast allFin24]
    by_cases hrs : ρ = σ
    · simp only [hrs, ↓reduceIte, o24DimInt, chiInt, o24Char] at hi ⊢; push_cast at hi ⊢; exact hi
    · simp only [hrs, ↓reduceIte, o24DimInt] at hi ⊢; push_cast at hi ⊢; exact hi
  have hswap_dim :
      (o24DimFin ρ : Rat) / 24 * ((o24DimFin σ : Rat) / 24 *
        sumFin24Rat (fun t =>
          sumFin24Rat (fun g => o24Char ρ (classOf24 g) * o24Char σ (classOf24 (mul24 g t))) *
            abcStrainBilin shell123Modes u (affineActField t v))) =
      ((o24DimFin σ : Rat) / 24) * ((1 / 24) *
        sumFin24Rat (fun t =>
          ((o24DimFin ρ : Rat) * sumFin24Rat (fun g => o24Char ρ (classOf24 g) * o24Char σ (classOf24 (mul24 g t)))) *
            abcStrainBilin shell123Modes u (affineActField t v))) := by
    have h1 : ∀ t : Fin 24,
        ((o24DimFin ρ : Rat) * sumFin24Rat (fun g => o24Char ρ (classOf24 g) * o24Char σ (classOf24 (mul24 g t)))) *
          abcStrainBilin shell123Modes u (affineActField t v) =
        (o24DimFin ρ : Rat) * (sumFin24Rat (fun g => o24Char ρ (classOf24 g) * o24Char σ (classOf24 (mul24 g t))) *
          abcStrainBilin shell123Modes u (affineActField t v)) := fun _ => by grind
    simp only [h1, sumFin24Rat_mul_left]; grind
  rw [hswap_dim]
  simp only [hschur_rat]
  by_cases hrs : ρ = σ
  · subst hrs
    simp only [↓reduceIte]
    have h1 : ∀ t : Fin 24,
        24 * o24Char ρ (classOf24 t) * abcStrainBilin shell123Modes u (affineActField t v) =
        24 * (o24Char ρ (classOf24 t) * abcStrainBilin shell123Modes u (affineActField t v)) := fun _ => by grind
    simp only [h1, sumFin24Rat_mul_left]; grind
  · simp only [hrs, ↓reduceIte]
    have hz : ∀ t : Fin 24, (0 : Rat) * abcStrainBilin shell123Modes u (affineActField t v) = 0 := fun _ => by grind
    simp only [hz, sumFin24Rat_zero]; grind

private def eBasisStrainEntryInt (i j : Fin 8) : Int :=
  validPairs123.foldr (fun kp acc =>
    c3IInner (eBasisInt i kp.1) (cMatMulC3I (strainABCInt kp.2) (eBasisInt j (kSub kp.1 kp.2))) + acc) 0

private theorem int_foldr_add_eq_foldl {α : Type} (l : List α) (f : α → Int) (acc : Int) :
    l.foldr (fun x a => f x + a) acc = l.foldl (fun a x => a + f x) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, List.foldl_cons, ih]
    have hshift : ∀ (ys : List α) (b c : Int),
        c + ys.foldl (fun a y => a + f y) b = ys.foldl (fun a y => a + f y) (c + b) := by
      intro ys b c; induction ys generalizing b with
      | nil => rfl
      | cons y ys ihy =>
        simp only [List.foldl_cons, ihy]
        congr 1; omega
    rw [hshift xs acc (f x), Int.add_comm (f x) acc]

private def eBasisStrainEntryIntTR (i j : Fin 8) : Int :=
  validPairs123.foldl (fun acc kp =>
    acc + c3IInner (eBasisInt i kp.1) (cMatMulC3I (strainABCInt kp.2) (eBasisInt j (kSub kp.1 kp.2)))) 0

private theorem eBasisStrainEntryInt_eq_TR (i j : Fin 8) :
    eBasisStrainEntryInt i j = eBasisStrainEntryIntTR i j :=
  int_foldr_add_eq_foldl validPairs123
    (fun kp => c3IInner (eBasisInt i kp.1) (cMatMulC3I (strainABCInt kp.2) (eBasisInt j (kSub kp.1 kp.2)))) 0

set_option maxRecDepth 2000 in
private theorem eBasis_strain_int_tr_all_zero :
    ((List.finRange 8).all fun i => (List.finRange 8).all fun j => eBasisStrainEntryIntTR i j == 0) = true := by
  decide

private theorem eBasis_strain_int_all_zero :
    ∀ i j : Fin 8, eBasisStrainEntryInt i j = 0 := by
  intro i j
  rw [eBasisStrainEntryInt_eq_TR]
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp eBasis_strain_int_tr_all_zero i (by simp)) j (by simp))

private theorem eBasisAt_eq_int (i : Fin 8) (k : KVec) :
    eBasisAt i k =
    ⟨⟨((eBasisInt i k).1.1 : Rat), ((eBasisInt i k).1.2 : Rat)⟩,
     ⟨((eBasisInt i k).2.1.1 : Rat), ((eBasisInt i k).2.1.2 : Rat)⟩,
     ⟨((eBasisInt i k).2.2.1 : Rat), ((eBasisInt i k).2.2.2 : Rat)⟩⟩ := by
  match i with
  | ⟨0, _⟩ => simp [eBasisAt, eBasisInt, eBasisE2a, kVecToC3]
  | ⟨1, _⟩ => simp [eBasisAt, eBasisInt, eBasisE2b, kVecToC3]
  | ⟨2, _⟩ => simp [eBasisAt, eBasisInt, eBasisO2a, kVecToImagC3]
  | ⟨3, _⟩ => simp [eBasisAt, eBasisInt, eBasisO2b, kVecToImagC3]
  | ⟨4, _⟩ => simp [eBasisAt, eBasisInt, eBasisE3a, kVecToC3]
  | ⟨5, _⟩ => simp [eBasisAt, eBasisInt, eBasisE3b, kVecToC3]
  | ⟨6, _⟩ => simp [eBasisAt, eBasisInt, eBasisO3a, kVecToImagC3]
  | ⟨7, _⟩ => simp [eBasisAt, eBasisInt, eBasisO3b, kVecToImagC3]

private theorem eBasis_strain_matrix_all_zero :
    ∀ i j : Fin 8, abcStrainBilin shell123Modes (eBasisAt i) (eBasisAt j) = 0 := by
  intro i j
  rw [abcStrainBilin_eq_validPairs]
  have hcast : ∀ (l : List (KVec × KVec)),
      l.foldr (fun kp acc =>
        c3RealInner (eBasisAt i kp.1) (cMatMulC3 (strainABCHat kp.2) (eBasisAt j (kSub kp.1 kp.2))) + acc) 0 =
      ((l.foldr (fun kp acc =>
        c3IInner (eBasisInt i kp.1) (cMatMulC3I (strainABCInt kp.2) (eBasisInt j (kSub kp.1 kp.2))) + acc) 0 : Int) : Rat) / 4 := by
    intro l; induction l with
    | nil => simp; grind
    | cons kp l ih =>
      simp only [List.foldr_cons]
      rw [ih]
      simp only [eBasisAt_eq_int, strainABCHat_eq_quarter_int, c3IToQ4, c3RealInner, c3IInner, Rat.intCast_add]
      have hdiv4 : ∀ (a b c d e f g h j k m n s : Int),
          (a : Rat) * ((b : Rat) / 4) + (c : Rat) * ((d : Rat) / 4) +
          (e : Rat) * ((f : Rat) / 4) + (g : Rat) * ((h : Rat) / 4) +
          (j : Rat) * ((k : Rat) / 4) + (m : Rat) * ((n : Rat) / 4) + (s : Rat) / 4 =
          ((a * b + c * d + e * f + g * h + j * k + m * n : Int) : Rat) / 4 + (s : Rat) / 4 := by
        intro a b c d e f g h j k m n s
        simp only [Rat.intCast_add, Rat.intCast_mul]; grind
      rw [hdiv4]
      grind
  rw [hcast validPairs123]
  have h0 : validPairs123.foldr (fun kp acc =>
      c3IInner (eBasisInt i kp.1) (cMatMulC3I (strainABCInt kp.2) (eBasisInt j (kSub kp.1 kp.2))) + acc) 0 = 0 :=
    eBasis_strain_int_all_zero i j
  rw [h0]; simp; grind

private theorem eLinComb_eq_sum (u : KVec → C3) :
    eLinComb u =
    fun k =>
      c3Add
        (c3Add
          (c3Add (c3Scale (eCoordE2a u) (eBasisAt ⟨0, by decide⟩ k))
                 (c3Scale (eCoordE2b u) (eBasisAt ⟨1, by decide⟩ k)))
          (c3Add (c3Scale (eCoordO2a u) (eBasisAt ⟨2, by decide⟩ k))
                 (c3Scale (eCoordO2b u) (eBasisAt ⟨3, by decide⟩ k))))
        (c3Add
          (c3Add (c3Scale (eCoordE3a u) (eBasisAt ⟨4, by decide⟩ k))
                 (c3Scale (eCoordE3b u) (eBasisAt ⟨5, by decide⟩ k)))
          (c3Add (c3Scale (eCoordO3a u) (eBasisAt ⟨6, by decide⟩ k))
                 (c3Scale (eCoordO3b u) (eBasisAt ⟨7, by decide⟩ k)))) := rfl

private theorem abcStrainBilin_eLinComb_zero_right (v : KVec → C3) (u : KVec → C3)
    (hv : ∀ i : Fin 8, abcStrainBilin shell123Modes v (eBasisAt i) = 0) :
    abcStrainBilin shell123Modes v (eLinComb u) = 0 := by
  rw [eLinComb_eq_sum]
  simp only [abcStrainBilin_add_right, abcStrainBilin_scale_right, hv]
  grind

private theorem abcStrainQuad_eLinComb_zero (u : KVec → C3) :
    abcStrainQuad shell123Modes (eLinComb u) = 0 := by
  unfold abcStrainQuad
  have h1 : eLinComb u = fun k =>
      c3Add
        (c3Add
          (c3Add (c3Scale (eCoordE2a u) (eBasisAt ⟨0, by decide⟩ k))
                 (c3Scale (eCoordE2b u) (eBasisAt ⟨1, by decide⟩ k)))
          (c3Add (c3Scale (eCoordO2a u) (eBasisAt ⟨2, by decide⟩ k))
                 (c3Scale (eCoordO2b u) (eBasisAt ⟨3, by decide⟩ k))))
        (c3Add
          (c3Add (c3Scale (eCoordE3a u) (eBasisAt ⟨4, by decide⟩ k))
                 (c3Scale (eCoordE3b u) (eBasisAt ⟨5, by decide⟩ k)))
          (c3Add (c3Scale (eCoordO3a u) (eBasisAt ⟨6, by decide⟩ k))
                 (c3Scale (eCoordO3b u) (eBasisAt ⟨7, by decide⟩ k)))) := eLinComb_eq_sum u
  calc abcStrainBilin shell123Modes (eLinComb u) (eLinComb u)
      = abcStrainBilin shell123Modes
          (fun k =>
            c3Add
              (c3Add
                (c3Add (c3Scale (eCoordE2a u) (eBasisAt ⟨0, by decide⟩ k))
                       (c3Scale (eCoordE2b u) (eBasisAt ⟨1, by decide⟩ k)))
                (c3Add (c3Scale (eCoordO2a u) (eBasisAt ⟨2, by decide⟩ k))
                       (c3Scale (eCoordO2b u) (eBasisAt ⟨3, by decide⟩ k))))
              (c3Add
                (c3Add (c3Scale (eCoordE3a u) (eBasisAt ⟨4, by decide⟩ k))
                       (c3Scale (eCoordE3b u) (eBasisAt ⟨5, by decide⟩ k)))
                (c3Add (c3Scale (eCoordO3a u) (eBasisAt ⟨6, by decide⟩ k))
                       (c3Scale (eCoordO3b u) (eBasisAt ⟨7, by decide⟩ k)))))
          (eLinComb u) := by rw [← h1]
    _ = 0 := by
          simp only [abcStrainBilin_add_left, abcStrainBilin_scale_left,
                     abcStrainBilin_eLinComb_zero_right _ u (fun i => eBasis_strain_matrix_all_zero _ i)]
          grind

private theorem abcStrainQuad_shell2_only_zero (u : KVec → C3)
    (hsupp : ∀ k ∈ shell123Modes, k ∉ shell2Modes → u k = c3Zero) :
    abcStrainQuad shell123Modes u = 0 := by
  unfold abcStrainQuad
  rw [abcStrainBilin_eq_validPairs u u]
  have hzero_term : ∀ kp ∈ validPairs123,
      c3RealInner (u kp.1) (cMatMulC3 (strainABCHat kp.2) (u (kSub kp.1 kp.2))) = 0 := by
    intro kp hkp
    have hmem1 : kp.1 ∈ shell123Modes := validPairs_mem_shell123_left kp hkp
    have hmem2 : kp.2 ∈ shell1Modes := validPairs_mem_shell1 kp hkp
    have hmem_sub : kSub kp.1 kp.2 ∈ shell123Modes := validPairs_mem_shell123_sub kp hkp
    have hcheck := List.all_eq_true.mp (List.all_eq_true.mp shell123_parity_check kp.1 hmem1) kp.2 hmem2
    simp only [List.elem_eq_true_of_mem hmem_sub, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hcheck
    have hnot_both : ¬(kp.1 ∈ shell2Modes ∧ kSub kp.1 kp.2 ∈ shell2Modes) := by
      intro ⟨h1, h2⟩
      have hdisj12 : ∀ k, k ∈ shell1Modes → k ∉ shell2Modes := by decide
      have hdisj32 : ∀ k, k ∈ shell3Modes → k ∉ shell2Modes := by decide
      rcases hcheck with ((⟨ha, _⟩ | ⟨_, hb⟩) | ⟨_, hb⟩) | ⟨ha, _⟩
      · exact hdisj12 kp.1 (List.mem_of_elem_eq_true ha) h1
      · exact hdisj12 (kSub kp.1 kp.2) (List.mem_of_elem_eq_true hb) h2
      · exact hdisj32 (kSub kp.1 kp.2) (List.mem_of_elem_eq_true hb) h2
      · exact hdisj32 kp.1 (List.mem_of_elem_eq_true ha) h1
    by_cases h1 : kp.1 ∈ shell2Modes
    · have h2 : kSub kp.1 kp.2 ∉ shell2Modes := fun hb => hnot_both ⟨h1, hb⟩
      rw [hsupp (kSub kp.1 kp.2) hmem_sub h2]
      simp [c3Zero, cMatMulC3, c3RealInner, CRat.mul, CRat.add, CRat.zero]; grind
    · rw [hsupp kp.1 hmem1 h1]
      simp [c3Zero, c3RealInner, CRat.zero]; grind
  have hfold_zero : ∀ (l : List (KVec × KVec)),
      (∀ kp ∈ l, c3RealInner (u kp.1) (cMatMulC3 (strainABCHat kp.2) (u (kSub kp.1 kp.2))) = 0) →
      l.foldr (fun kp acc => c3RealInner (u kp.1) (cMatMulC3 (strainABCHat kp.2) (u (kSub kp.1 kp.2))) + acc) 0 = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons kp l ih =>
      simp only [List.foldr_cons, hl kp (List.mem_cons_self ..),
                 ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      grind
  exact hfold_zero validPairs123 hzero_term

-- -----------------------------------------------------------------------------
-- 3. Four Public Theorems
-- -----------------------------------------------------------------------------

/-- (1) Symmetry, bilinearity, shell-parity selection (`shell1 ↔ shell2` and
    `shell2 ↔ shell3` only, zero intra-shell and zero `shell1 ↔ shell3` coupling),
    and exact **affine `O24`-invariance** of `abcStrainBilin shell123Modes`. -/
theorem abc_o24_strain_symmetric_and_invariant_shell123
    (g : Fin 24) (a : Rat) (u u1 u2 v v1 v2 : KVec → C3) :
    -- 1. Symmetry
    abcStrainBilin shell123Modes u v = abcStrainBilin shell123Modes v u ∧
    -- 2. Bilinearity
    (abcStrainBilin shell123Modes (fun k => c3Add (u1 k) (u2 k)) v =
       abcStrainBilin shell123Modes u1 v + abcStrainBilin shell123Modes u2 v ∧
     abcStrainBilin shell123Modes u (fun k => c3Add (v1 k) (v2 k)) =
       abcStrainBilin shell123Modes u v1 + abcStrainBilin shell123Modes u v2 ∧
     abcStrainBilin shell123Modes (fun k => c3Scale a (u k)) v =
       a * abcStrainBilin shell123Modes u v ∧
     abcStrainBilin shell123Modes u (fun k => c3Scale a (v k)) =
       a * abcStrainBilin shell123Modes u v) ∧
    -- 3. Shell-parity selection rule (only shell1 <-> shell2 and shell2 <-> shell3)
    (∀ k ∈ shell123Modes, ∀ p ∈ shell1Modes, kSub k p ∈ shell123Modes →
      (k ∈ shell1Modes ∧ kSub k p ∈ shell2Modes) ∨
      (k ∈ shell2Modes ∧ kSub k p ∈ shell1Modes) ∨
      (k ∈ shell2Modes ∧ kSub k p ∈ shell3Modes) ∨
      (k ∈ shell3Modes ∧ kSub k p ∈ shell2Modes)) ∧
    -- 4. Exact affine O24 invariance (with shifts from Part XVIII o24ShiftList)
    abcStrainBilin shell123Modes (affineActField g u) (affineActField g v) =
      abcStrainBilin shell123Modes u v := by
  refine ⟨abcStrainBilin_symm u v,
          ⟨abcStrainBilin_add_left shell123Modes u1 u2 v,
           abcStrainBilin_add_right shell123Modes u v1 v2,
           abcStrainBilin_scale_left shell123Modes a u v,
           abcStrainBilin_scale_right shell123Modes a u v⟩,
          ?_,
          abcStrainBilin_affineActField_inv g u v⟩
  intro k hk p hp hsub
  have hc := List.all_eq_true.mp (List.all_eq_true.mp shell123_parity_check k hk) p hp
  simp only [List.elem_eq_true_of_mem hsub, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact Or.inl ⟨List.mem_of_elem_eq_true h1, List.mem_of_elem_eq_true h2⟩
  · exact Or.inr (Or.inl ⟨List.mem_of_elem_eq_true h1, List.mem_of_elem_eq_true h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨List.mem_of_elem_eq_true h1, List.mem_of_elem_eq_true h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨List.mem_of_elem_eq_true h1, List.mem_of_elem_eq_true h2⟩))

/-- (2) Exact **block-diagonality across all 5 affine `O24` irreps**
    (`A1, A2, E, T1, T2`) and exact additive splitting of `abcStrainQuad` on
    `shell123Modes`. -/
theorem abc_o24_strain_block_diagonal_across_irreps_shell123
    (u v : KVec → C3) :
    (∀ ρ σ : Fin 5, ρ ≠ σ →
      abcStrainBilin shell123Modes (affineProjField ρ u) (affineProjField σ v) = 0) ∧
    abcStrainQuad shell123Modes u =
      sumFin5Rat (fun ρ => abcStrainQuad shell123Modes (affineProjField ρ u)) := by
  have hdiag : ∀ ρ σ : Fin 5, ρ ≠ σ →
      abcStrainBilin shell123Modes (affineProjField ρ u) (affineProjField σ v) = 0 := by
    intro ρ σ hne
    rw [abcStrainBilin_affineProj_orth ρ σ u v]
    simp [hne]
  refine ⟨hdiag, ?_⟩
  have hpu : u = fun k =>
      c3Add (c3Add (c3Add (c3Add (affineProjField ⟨0, by decide⟩ u k)
                                (affineProjField ⟨1, by decide⟩ u k))
                          (affineProjField ⟨2, by decide⟩ u k))
                   (affineProjField ⟨3, by decide⟩ u k))
            (affineProjField ⟨4, by decide⟩ u k) := by
    funext k
    exact (affineProjField_partition_of_unity u k).symm
  unfold abcStrainQuad sumFin5Rat
  have hlhs : abcStrainBilin shell123Modes u u =
      abcStrainBilin shell123Modes
        (fun k =>
          c3Add (c3Add (c3Add (c3Add (affineProjField ⟨0, by decide⟩ u k)
                                    (affineProjField ⟨1, by decide⟩ u k))
                              (affineProjField ⟨2, by decide⟩ u k))
                       (affineProjField ⟨3, by decide⟩ u k))
                (affineProjField ⟨4, by decide⟩ u k))
        (fun k =>
          c3Add (c3Add (c3Add (c3Add (affineProjField ⟨0, by decide⟩ u k)
                                    (affineProjField ⟨1, by decide⟩ u k))
                              (affineProjField ⟨2, by decide⟩ u k))
                       (affineProjField ⟨3, by decide⟩ u k))
                (affineProjField ⟨4, by decide⟩ u k)) := by
    rw [← hpu]
  rw [hlhs]
  simp only [abcStrainBilin_add_left, abcStrainBilin_add_right]
  have hz : ∀ ρ σ : Fin 5, ρ ≠ σ →
      abcStrainBilin shell123Modes (affineProjField ρ u) (affineProjField σ u) = 0 := by
    intro ρ σ hne
    rw [abcStrainBilin_affineProj_orth ρ σ u u]
    simp [hne]
  simp only [hz ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide),
             hz ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide),
             hz ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide),
             hz ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide),
             hz ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide),
             hz ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide),
             hz ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide),
             hz ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide),
             hz ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide),
             hz ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide),
             hz ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide),
             hz ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide),
             hz ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide),
             hz ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide),
             hz ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide),
             hz ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide),
             hz ⟨4, by decide⟩ ⟨0, by decide⟩ (by decide),
             hz ⟨4, by decide⟩ ⟨1, by decide⟩ (by decide),
             hz ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide),
             hz ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide)]
  grind

/-- (3) Exact zero ABC production on Part XXXI's `A2(2D)` linear subspace
    (`projField 1 u`, supported solely on `shell2Modes`) AND exact zero ABC
    production on Part XXXIII's explicit `E(8D)` linear basis (`eLinComb u`,
    where all 64 = 8×8 matrix entries vanish identically despite 24 individual
    nonzero mode-pair contributions). -/
theorem abc_o24_shell123_a2_zero_production_and_e_exact_strain
    (u : KVec → C3)
    (hReal : ∀ q, u (kNeg q) = (u q).conj)
    (hDiv : ∀ q, kDotC3 q (u q) = CRat.zero) :
    -- 1. A2(2D) linear subspace (supported on shell2Modes) has identically zero ABC production
    abcStrainQuad shell123Modes (projField ⟨1, by decide⟩ u) = 0 ∧
    -- 2. All 64 (8×8) matrix entries of abcStrainBilin on Part XXXIII's E(8D) basis vanish
    (∀ i j : Fin 8, abcStrainBilin shell123Modes (eBasisAt i) (eBasisAt j) = 0) ∧
    -- 3. Hence E(8D) linear subspace has identically zero ABC production
    abcStrainQuad shell123Modes (eLinComb u) = 0 ∧
    -- 4. Non-negative Serrin functional on both A2(2D) and E(8D) for all ν ≥ 0
    (∀ nu : Rat, 0 ≤ nu →
      0 ≤ nu * modeDiss shell123Modes (projField ⟨1, by decide⟩ u) -
            abcStrainQuad shell123Modes (projField ⟨1, by decide⟩ u) ∧
      0 ≤ nu * modeDiss shell123Modes (eLinComb u) -
            abcStrainQuad shell123Modes (eLinComb u)) := by
  have ha2_eq := abc_o24_shell123_a2_real_solenoidal_2d_completeness u hReal hDiv
  have ha2_supp : ∀ k ∈ shell123Modes, k ∉ shell2Modes → projField ⟨1, by decide⟩ u k = c3Zero := by
    intro k hk hnot2
    rw [ha2_eq k hk]
    have hb1 : a2Basis k = c3Zero := by
      have : ∀ q ∈ shell123Modes, q ∉ shell2Modes → a2Basis q = c3Zero := by decide
      exact this k hk hnot2
    have hb2 : a2BasisOdd k = c3Zero := by
      have : ∀ q ∈ shell123Modes, q ∉ shell2Modes → a2BasisOdd q = c3Zero := by decide
      exact this k hk hnot2
    rw [hb1, hb2]
    simp [c3Scale, c3Add, c3Zero, CRat.add, CRat.zero]; grind
  have ha2_zero : abcStrainQuad shell123Modes (projField ⟨1, by decide⟩ u) = 0 :=
    abcStrainQuad_shell2_only_zero _ ha2_supp
  have he_zero : abcStrainQuad shell123Modes (eLinComb u) = 0 :=
    abcStrainQuad_eLinComb_zero u
  refine ⟨ha2_zero, eBasis_strain_matrix_all_zero, he_zero, ?_⟩
  intro nu hnu
  rw [ha2_zero, he_zero]
  have hd_nn : ∀ w : KVec → C3, 0 ≤ modeDiss shell123Modes w := by
    intro w
    unfold modeDiss modeDissInner
    have hgen : ∀ (ls : List KVec),
        0 ≤ ls.foldr (fun k acc => (kNormSq k : Rat) * c3RealInner (w k) (w k) + acc) 0 := by
      intro ls; induction ls with
      | nil => simp
      | cons k ks ih =>
        simp only [List.foldr_cons]
        have hk_int : (0 : Int) ≤ kNormSq k := by
          simp only [kNormSq]
          have hsq : ∀ a : Int, 0 ≤ a * a := fun a => by
            by_cases h : (0 : Int) ≤ a
            · exact Int.mul_nonneg h h
            · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
          have h1 : 0 ≤ k.1 * k.1 := hsq k.1
          have h2 : 0 ≤ k.2.1 * k.2.1 := hsq k.2.1
          have h3 : 0 ≤ k.2.2 * k.2.2 := hsq k.2.2
          omega
        have hk : (0 : Rat) ≤ (kNormSq k : Rat) := by exact_mod_cast hk_int
        have hcw : (0 : Rat) ≤ c3RealInner (w k) (w k) := by
          simp only [c3RealInner]
          have h1 : 0 ≤ (w k).x.re * (w k).x.re := rat_sq_nonneg _
          have h2 : 0 ≤ (w k).x.im * (w k).x.im := rat_sq_nonneg _
          have h3 : 0 ≤ (w k).y.re * (w k).y.re := rat_sq_nonneg _
          have h4 : 0 ≤ (w k).y.im * (w k).y.im := rat_sq_nonneg _
          have h5 : 0 ≤ (w k).z.re * (w k).z.re := rat_sq_nonneg _
          have h6 : 0 ≤ (w k).z.im * (w k).z.im := rat_sq_nonneg _
          exact Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg h1 h2) h3) h4) h5) h6
        exact Rat.add_nonneg (Rat.mul_nonneg hk hcw) ih
    exact hgen shell123Modes
  have hsub0 : ∀ x : Rat, x - 0 = x := fun x => by grind
  exact ⟨by rw [hsub0]; exact Rat.mul_nonneg hnu (hd_nn _),
         by rw [hsub0]; exact Rat.mul_nonneg hnu (hd_nn _)⟩

/-- (4) **End-to-end 52D Concrete Block-Diagonal Serrin Bridge (`Re < 1.616185`)**:
    combines the exact 5-irrep affine `O24` block-diagonal splitting of
    `abcStrainQuad shell123Modes`, exact vanishing on Part XXXI's `A2(2D)` and
    Part XXXIII's `E(8D)` subspaces, Part XXXV's `52D/52D` completeness &
    Parseval identities, and `ν > mu22` (`Re < 1.616185`) steady uniqueness and
    discrete Gronwall decay. -/
theorem abc_o24_shell123_concrete_52d_block_diagonal_serrin_end_to_end_Re_lt_1616185
    (g : Fin 24) (k : KVec) (w : C3)
    (ρ σ : Fin 5)
    (v : KVec → C3) (nu : Rat)
    (c : O24ProjectedCert shell123Modes v)
    (hnu : mu22 < nu)
    (hRealV : ∀ q, v (kNeg q) = (v q).conj)
    (hDivAll : ∀ q, kDotC3 q (v q) = CRat.zero)
    (hSteady : nu * fourierDiss shell123Modes v +
      (trilinearAdvection shell123Modes v v v).re -
      c.B_S.eval v v ≤ 0)
    (vseq : Nat → KVec → C3) (dt : Rat)
    (cseq : ∀ n, O24ProjectedCert shell123Modes (vseq n))
    (hdt : (0 : Rat) < dt)
    (hRealSeq : ∀ n q, vseq n (kNeg q) = (vseq n q).conj)
    (hDivSeq : ∀ n, ∀ q ∈ shell123Modes, kDotC3 q (vseq n q) = CRat.zero)
    (hbal : ∀ n : Nat,
      fourierEnergy shell123Modes (vseq (n + 1)) - fourierEnergy shell123Modes (vseq n) ≤
        -2 * dt * (nu * fourierDiss shell123Modes (vseq (n + 1)) +
          (trilinearAdvection shell123Modes (vseq (n + 1)) (vseq (n + 1)) (vseq (n + 1))).re -
          (cseq (n + 1)).B_S.eval (vseq (n + 1)) (vseq (n + 1)))) :
    let rate : Rat := 2 * (nu - mu22)
    -- 1. Concrete 5-irrep affine block-diagonal splitting of ABC Serrin production
    abcStrainQuad shell123Modes v =
      sumFin5Rat (fun r => abcStrainQuad shell123Modes (affineProjField r v)) ∧
    -- 2. Exact zero ABC production on linear A2(2D) and E(8D) subspaces
    (abcStrainQuad shell123Modes (projField ⟨1, by decide⟩ v) = 0 ∧
     abcStrainQuad shell123Modes (eLinComb v) = 0) ∧
    -- 3. Part XXXV 52D/52D completeness, uniqueness & Re < 1.616185 coercivity
    ((nu - mu22) * fourierEnergy shell123Modes v ≤
       nu * fourierDiss shell123Modes v - c.B_S.eval v v ∧
     trilinearAdvection shell123Modes v v v = CRat.zero ∧
     fourierDiss shell123Modes v = 0 ∧
     fourierEnergy shell123Modes v = 0) ∧
    -- 4. End-to-end discrete Gronwall decay
    ((0 : Rat) < rate ∧
     ∀ n : Nat, (1 + rate * dt) ^ n * fourierEnergy shell123Modes (vseq n) ≤
       fourierEnergy shell123Modes (vseq 0)) := by
  have hblk := abc_o24_strain_block_diagonal_across_irreps_shell123 v v
  have ha2e := abc_o24_shell123_a2_zero_production_and_e_exact_strain v hRealV hDivAll
  have h35 := abc_o24_shell123_full_52d_irrep_completeness_and_parseval_Re_lt_1616185
    g k w ρ σ v nu c hnu hRealV hDivAll hSteady
    vseq dt cseq hdt hRealSeq hDivSeq hbal
  exact ⟨hblk.2, ⟨ha2e.1, ha2e.2.2.1⟩, h35.2.2.1, h35.2.2.2⟩

end M6Part36O24ConcreteABCProductionShell123

-- Axiom audits for all 4 public theorems in Part XXXVI
#print axioms M6Part36O24ConcreteABCProductionShell123.abc_o24_strain_symmetric_and_invariant_shell123
#print axioms M6Part36O24ConcreteABCProductionShell123.abc_o24_strain_block_diagonal_across_irreps_shell123
#print axioms M6Part36O24ConcreteABCProductionShell123.abc_o24_shell123_a2_zero_production_and_e_exact_strain
#print axioms M6Part36O24ConcreteABCProductionShell123.abc_o24_shell123_concrete_52d_block_diagonal_serrin_end_to_end_Re_lt_1616185
-- =============================================================================
-- Part XXXVII: Exact Affine O24 Block Strain Bounds (A1=0, A2 Sharp √(3/8))
--              & Concrete 52D Serrin Positivity Certificate at ν₀ = 613/1000
-- =============================================================================

namespace M6Part37O24AffineBlockStrainCoercivityShell123

open NS.SerrinSOSCertC
open NS.SerrinSOSCertC.M6Part17O24CharAndGramAudit
open NS.SerrinSOSCertC.M6Part18AffineO24Invariance
open NS.SerrinSOSCertC.M6Part23FourierEnergyBridge
open M6Part24O24EndToEndClosure
open M6Part25O24ParsevalProjection
open M6Part26O24ConcreteLatticeAction
open M6Part27O24ConcreteProjectorAverage
open M6Part28O24ConcreteParsevalAndA2
open M6Part29O24ConcreteShells123
open M6Part30O24ConcreteA2BasisExtraction
open M6Part31O24ConcreteA2Shell2Completeness
open M6Part32O24ConcreteA1BasisAndCompleteness
open M6Part33O24ConcreteEIrrepShell123
open M6Part34O24ConcreteT1IrrepShell123
open M6Part35O24ConcreteT2IrrepShell123
open M6Part36O24ConcreteABCProductionShell123

-- -----------------------------------------------------------------------------
-- 1. Core Definitions: Affine A1(1D) & A2(3D) Bases, and Threshold ν₀ = 613/1000
-- -----------------------------------------------------------------------------

/-- Exact integer-entry basis vector of the affine `O24` `A1(1D)` subspace on
    `shell123Modes` (supported solely on `shell1Modes`, proportional to `-u_ABC`). -/
def a1AffBasis (k : KVec) : C3 :=
  match k with
  | (1, 0, 0)  => ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩⟩
  | (-1, 0, 0) => ⟨⟨0, 0⟩, ⟨0, -1⟩, ⟨-1, 0⟩⟩
  | (0, 1, 0)  => ⟨⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩
  | (0, -1, 0) => ⟨⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩⟩
  | (0, 0, 1)  => ⟨⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩
  | (0, 0, -1) => ⟨⟨0, -1⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩
  | _          => c3Zero

/-- Exact coordinate functional for `a1AffBasis` on `affineProjField 0 u`. -/
def a1AffCoeff (u : KVec → C3) : Rat :=
  -(affineProjField ⟨0, by decide⟩ u (1, 0, 0)).z.re

/-- First exact orthogonal basis vector of the affine `O24` `A2(3D)` subspace
    (supported on `shell1Modes`). -/
def a2AffBasis0 (k : KVec) : C3 :=
  match k with
  | (1, 0, 0)  => ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩
  | (-1, 0, 0) => ⟨⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩⟩
  | (0, 1, 0)  => ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩
  | (0, -1, 0) => ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩⟩
  | (0, 0, 1)  => ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
  | (0, 0, -1) => ⟨⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
  | _          => c3Zero

/-- Second exact orthogonal basis vector of the affine `O24` `A2(3D)` subspace
    (supported on `shell2Modes`, real). -/
def a2AffBasis1 (k : KVec) : C3 :=
  match k with
  | (1, 1, 0)   => ⟨⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
  | (1, -1, 0)  => ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
  | (-1, 1, 0)  => ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
  | (-1, -1, 0) => ⟨⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
  | (1, 0, 1)   => ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩
  | (1, 0, -1)  => ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩
  | (-1, 0, 1)  => ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩
  | (-1, 0, -1) => ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩
  | (0, 1, 1)   => ⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩⟩
  | (0, 1, -1)  => ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩
  | (0, -1, 1)  => ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩
  | (0, -1, -1) => ⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩⟩
  | _           => c3Zero

/-- Third exact orthogonal basis vector of the affine `O24` `A2(3D)` subspace
    (supported on `shell2Modes`, imaginary). -/
def a2AffBasis2 (k : KVec) : C3 :=
  match k with
  | (1, 1, 0)   => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩
  | (1, -1, 0)  => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩
  | (-1, 1, 0)  => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩⟩
  | (-1, -1, 0) => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩⟩
  | (1, 0, 1)   => ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩
  | (1, 0, -1)  => ⟨⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩⟩
  | (-1, 0, 1)  => ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩
  | (-1, 0, -1) => ⟨⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩⟩
  | (0, 1, 1)   => ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | (0, 1, -1)  => ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | (0, -1, 1)  => ⟨⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | (0, -1, -1) => ⟨⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | _           => c3Zero

/-- Exact coordinate functionals `(c₀, c₁, c₂)` for the affine `A2(3D)` basis. -/
def a2AffCoeff0 (u : KVec → C3) : Rat :=
  (affineProjField ⟨1, by decide⟩ u (1, 0, 0)).z.re

def a2AffCoeff1 (u : KVec → C3) : Rat :=
  (affineProjField ⟨1, by decide⟩ u (1, 1, 0)).y.re

def a2AffCoeff2 (u : KVec → C3) : Rat :=
  (affineProjField ⟨1, by decide⟩ u (1, 1, 0)).z.im

/-- Explicit threshold viscosity `ν₀ = 613/1000` (`Re₀ = 1000/613 ≈ 1.63132`),
    satisfying `8 * ν₀² = 3.006152 > 3` and `ν₀ < mu22 = 1000000/1616185`. -/
abbrev nuCert52 : Rat := 613 / 1000

-- -----------------------------------------------------------------------------
-- 2. Private Pure-Core Helpers (ZERO Mathlib tactics!)
-- -----------------------------------------------------------------------------

private theorem rat_sq_nn (x : Rat) : 0 ≤ x * x := by
  by_cases h : (0 : Rat) ≤ x
  · exact Rat.mul_nonneg h h
  · have h2 : (-x) * (-x) = x * x := by grind
    rw [← h2]
    exact Rat.mul_nonneg (by grind) (by grind)

private theorem rat_sq_eq_zero_iff (x : Rat) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    cases Rat.mul_eq_zero.mp h with
    | inl hx => exact hx
    | inr hx => exact hx
  · intro h; simp [h]

private theorem rat_mul_pos_core {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  exact Rat.mul_pos ha hb

private theorem rat_ne_of_gt_core {a b : Rat} (h : b < a) : a ≠ b := by
  intro heq; subst heq; exact absurd h (by grind)

private theorem rat_intCast_nonneg_core {n : Int} (h : 0 ≤ n) : (0 : Rat) ≤ (n : Rat) := by
  have := (Rat.intCast_le_intCast (a := 0) (b := n)).mpr h
  rw [Rat.intCast_zero] at this; exact this

private theorem rat_intCast_pos_core {n : Int} (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  have := (Rat.intCast_lt_intCast (a := 0) (b := n)).mpr h
  rw [Rat.intCast_zero] at this; exact this

private theorem c3_eq_of_parts (a b : C3)
    (hx1 : a.x.re = b.x.re) (hx2 : a.x.im = b.x.im)
    (hy1 : a.y.re = b.y.re) (hy2 : a.y.im = b.y.im)
    (hz1 : a.z.re = b.z.re) (hz2 : a.z.im = b.z.im) : a = b := by
  cases a with
  | mk ax ay az =>
    cases b with
    | mk bx by_ bz =>
      cases ax; cases ay; cases az; cases bx; cases by_; cases bz
      dsimp only at hx1 hx2 hy1 hy2 hz1 hz2
      subst hx1; subst hx2; subst hy1; subst hy2; subst hz1; subst hz2
      rfl

private theorem modeDiss_nonneg_p37 (modes : List KVec) (w : KVec → C3) :
    0 ≤ modeDiss modes w := by
  unfold modeDiss modeDissInner
  induction modes with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldr_cons]
    have hk_int : (0 : Int) ≤ kNormSq k := by
      simp only [kNormSq]
      have hsq : ∀ a : Int, 0 ≤ a * a := fun a => by
        by_cases h : (0 : Int) ≤ a
        · exact Int.mul_nonneg h h
        · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      have h1 := hsq k.1; have h2 := hsq k.2.1; have h3 := hsq k.2.2
      omega
    have hk : (0 : Rat) ≤ (kNormSq k : Rat) := rat_intCast_nonneg_core hk_int
    have hcw : (0 : Rat) ≤ c3RealInner (w k) (w k) := by
      simp only [c3RealInner]
      exact Rat.add_nonneg
        (Rat.add_nonneg
          (Rat.add_nonneg
            (Rat.add_nonneg (Rat.add_nonneg (rat_sq_nn _) (rat_sq_nn _)) (rat_sq_nn _))
            (rat_sq_nn _))
          (rat_sq_nn _))
        (rat_sq_nn _)
    exact Rat.add_nonneg (Rat.mul_nonneg hk hcw) ih

private theorem mem_allFin24_p37 (g : Fin 24) : g ∈ allFin24 := by
  simp [allFin24]

private theorem allFin24_nodup_p37 : allFin24.Nodup := by
  decide

private theorem perm_of_nodup_len_sub_p37 {α : Type} [DecidableEq α]
    (l₁ l₂ : List α) (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hlen : l₁.length = l₂.length) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    List.Perm l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons _ _ => cases hlen
  | cons a as ih =>
    have ha_mem : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hperm_l₂ : l₂.Perm (a :: l₂.erase a) := List.perm_cons_erase ha_mem
    have hnd_a_as : a ∉ as ∧ as.Nodup := List.nodup_cons.mp hnd₁
    have hnd_erase : (l₂.erase a).Nodup :=
      (List.nodup_cons.mp (hperm_l₂.nodup_iff.mp hnd₂)).2
    have hlen_erase : as.length = (l₂.erase a).length := by
      have h1 : l₂.length = (a :: l₂.erase a).length := hperm_l₂.length_eq
      simp only [List.length_cons] at hlen h1
      exact Nat.succ.inj (hlen.trans h1)
    have hsub_erase : ∀ x ∈ as, x ∈ l₂.erase a := by
      intro x hx
      have hx_ne : x ≠ a := fun h => hnd_a_as.1 (h ▸ hx)
      have hx_l₂ : x ∈ l₂ := hsub x (List.mem_cons_of_mem a hx)
      exact (List.mem_erase_of_ne hx_ne).mpr hx_l₂
    exact (List.Perm.cons a (ih (l₂.erase a) hnd_a_as.2 hnd_erase hlen_erase hsub_erase)).trans
      hperm_l₂.symm

-- -----------------------------------------------------------------------------
-- 2A. Integer arithmetic mirrors for A1(1D), A2(3D), and 52D basis checks
-- -----------------------------------------------------------------------------

private abbrev C3I := (Int × Int) × (Int × Int) × (Int × Int)
private abbrev CMat3I := ((Int × Int) × (Int × Int) × (Int × Int)) ×
                         ((Int × Int) × (Int × Int) × (Int × Int)) ×
                         ((Int × Int) × (Int × Int) × (Int × Int))

private def ciAdd (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)
private def ciMul (a b : Int × Int) : Int × Int := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def powIInt (m : Int) : Int × Int :=
  match m % 4 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

private def c3IMul (c : Int × Int) (w : C3I) : C3I :=
  (ciMul c w.1, ciMul c w.2.1, ciMul c w.2.2)

private def matMulC3I (R : Mat3) (w : C3I) : C3I :=
  ((R.1.1 * w.1.1 + R.1.2.1 * w.2.1.1 + R.1.2.2 * w.2.2.1,
    R.1.1 * w.1.2 + R.1.2.1 * w.2.1.2 + R.1.2.2 * w.2.2.2),
   (R.2.1.1 * w.1.1 + R.2.1.2.1 * w.2.1.1 + R.2.1.2.2 * w.2.2.1,
    R.2.1.1 * w.1.2 + R.2.1.2.1 * w.2.1.2 + R.2.1.2.2 * w.2.2.2),
   (R.2.2.1 * w.1.1 + R.2.2.2.1 * w.2.1.1 + R.2.2.2.2 * w.2.2.1,
    R.2.2.1 * w.1.2 + R.2.2.2.1 * w.2.1.2 + R.2.2.2.2 * w.2.2.2))

private def c3IRealInner (a b : C3I) : Int :=
  a.1.1 * b.1.1 + a.1.2 * b.1.2 +
  a.2.1.1 * b.2.1.1 + a.2.1.2 * b.2.1.2 +
  a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.2.2

private def strainABCInt (p : KVec) : CMat3I :=
  let z : Int × Int := (0, 0)
  let q : Int × Int := (1, 0)
  let iq : Int × Int := (0, 1)
  let miq : Int × Int := (0, -1)
  match p with
  | (1, 0, 0)  => ((z, q, iq),   (q, z, z),    (iq, z, z))
  | (-1, 0, 0) => ((z, q, miq),  (q, z, z),    (miq, z, z))
  | (0, 1, 0)  => ((z, iq, z),   (iq, z, q),   (z, q, z))
  | (0, -1, 0) => ((z, miq, z),  (miq, z, q),  (z, q, z))
  | (0, 0, 1)  => ((z, z, q),    (z, z, iq),   (q, iq, z))
  | (0, 0, -1) => ((z, z, q),    (z, z, miq),  (q, miq, z))
  | _          => ((z, z, z),    (z, z, z),    (z, z, z))

private def cMatMulC3I (M : CMat3I) (w : C3I) : C3I :=
  (ciAdd (ciAdd (ciMul M.1.1 w.1) (ciMul M.1.2.1 w.2.1)) (ciMul M.1.2.2 w.2.2),
   ciAdd (ciAdd (ciMul M.2.1.1 w.1) (ciMul M.2.1.2.1 w.2.1)) (ciMul M.2.1.2.2 w.2.2),
   ciAdd (ciAdd (ciMul M.2.2.1 w.1) (ciMul M.2.2.2.1 w.2.1)) (ciMul M.2.2.2.2 w.2.2))

private def c3IToC3 (w : C3I) : C3 :=
  ⟨⟨(w.1.1 : Rat), (w.1.2 : Rat)⟩,
   ⟨(w.2.1.1 : Rat), (w.2.1.2 : Rat)⟩,
   ⟨(w.2.2.1 : Rat), (w.2.2.2 : Rat)⟩⟩

private def c3IToQ4 (v : C3I) : C3 :=
  ⟨⟨(v.1.1 : Rat) / 4, (v.1.2 : Rat) / 4⟩,
   ⟨(v.2.1.1 : Rat) / 4, (v.2.1.2 : Rat) / 4⟩,
   ⟨(v.2.2.1 : Rat) / 4, (v.2.2.2 : Rat) / 4⟩⟩

private def a1AffBasisInt (k : KVec) : C3I :=
  match k with
  | (1, 0, 0)  => ((0, 0), (0, 1), (-1, 0))
  | (-1, 0, 0) => ((0, 0), (0, -1), (-1, 0))
  | (0, 1, 0)  => ((-1, 0), (0, 0), (0, 1))
  | (0, -1, 0) => ((-1, 0), (0, 0), (0, -1))
  | (0, 0, 1)  => ((0, 1), (-1, 0), (0, 0))
  | (0, 0, -1) => ((0, -1), (-1, 0), (0, 0))
  | _          => ((0, 0), (0, 0), (0, 0))

private def a2AffBasis0Int (k : KVec) : C3I :=
  match k with
  | (1, 0, 0)  => ((0, 0), (0, 1), (1, 0))
  | (-1, 0, 0) => ((0, 0), (0, -1), (1, 0))
  | (0, 1, 0)  => ((1, 0), (0, 0), (0, 1))
  | (0, -1, 0) => ((1, 0), (0, 0), (0, -1))
  | (0, 0, 1)  => ((0, 1), (1, 0), (0, 0))
  | (0, 0, -1) => ((0, -1), (1, 0), (0, 0))
  | _          => ((0, 0), (0, 0), (0, 0))

private def a2AffBasis1Int (k : KVec) : C3I :=
  match k with
  | (1, 1, 0)   => ((-1, 0), (1, 0), (0, 0))
  | (1, -1, 0)  => ((1, 0), (1, 0), (0, 0))
  | (-1, 1, 0)  => ((1, 0), (1, 0), (0, 0))
  | (-1, -1, 0) => ((-1, 0), (1, 0), (0, 0))
  | (1, 0, 1)   => ((1, 0), (0, 0), (-1, 0))
  | (1, 0, -1)  => ((1, 0), (0, 0), (1, 0))
  | (-1, 0, 1)  => ((1, 0), (0, 0), (1, 0))
  | (-1, 0, -1) => ((1, 0), (0, 0), (-1, 0))
  | (0, 1, 1)   => ((0, 0), (-1, 0), (1, 0))
  | (0, 1, -1)  => ((0, 0), (1, 0), (1, 0))
  | (0, -1, 1)  => ((0, 0), (1, 0), (1, 0))
  | (0, -1, -1) => ((0, 0), (-1, 0), (1, 0))
  | _           => ((0, 0), (0, 0), (0, 0))

private def a2AffBasis2Int (k : KVec) : C3I :=
  match k with
  | (1, 1, 0)   => ((0, 0), (0, 0), (0, 1))
  | (1, -1, 0)  => ((0, 0), (0, 0), (0, 1))
  | (-1, 1, 0)  => ((0, 0), (0, 0), (0, -1))
  | (-1, -1, 0) => ((0, 0), (0, 0), (0, -1))
  | (1, 0, 1)   => ((0, 0), (0, 1), (0, 0))
  | (1, 0, -1)  => ((0, 0), (0, -1), (0, 0))
  | (-1, 0, 1)  => ((0, 0), (0, 1), (0, 0))
  | (-1, 0, -1) => ((0, 0), (0, -1), (0, 0))
  | (0, 1, 1)   => ((0, 1), (0, 0), (0, 0))
  | (0, 1, -1)  => ((0, 1), (0, 0), (0, 0))
  | (0, -1, 1)  => ((0, -1), (0, 0), (0, 0))
  | (0, -1, -1) => ((0, -1), (0, 0), (0, 0))
  | _           => ((0, 0), (0, 0), (0, 0))

private theorem a1AffBasis_eq_int (k : KVec) : a1AffBasis k = c3IToC3 (a1AffBasisInt k) := by
  unfold a1AffBasis a1AffBasisInt
  split <;> simp [c3IToC3, c3Zero, CRat.zero]

private theorem a2AffBasis0_eq_int (k : KVec) : a2AffBasis0 k = c3IToC3 (a2AffBasis0Int k) := by
  unfold a2AffBasis0 a2AffBasis0Int
  split <;> simp [c3IToC3, c3Zero, CRat.zero]

private theorem a2AffBasis1_eq_int (k : KVec) : a2AffBasis1 k = c3IToC3 (a2AffBasis1Int k) := by
  unfold a2AffBasis1 a2AffBasis1Int
  split <;> simp [c3IToC3, c3Zero, CRat.zero]

private theorem a2AffBasis2_eq_int (k : KVec) : a2AffBasis2 k = c3IToC3 (a2AffBasis2Int k) := by
  unfold a2AffBasis2 a2AffBasis2Int
  split <;> simp [c3IToC3, c3Zero, CRat.zero]

private theorem powI_eq_powIInt_p37 (m : Int) :
    powI m = ⟨((powIInt m).1 : Rat), ((powIInt m).2 : Rat)⟩ := by
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hm with h | h | h | h <;> simp [powI, powIInt, h]

private theorem strainABCHat_eq_quarter_int_p37 (p : KVec) (w : C3I) :
    cMatMulC3 (strainABCHat p) (c3IToC3 w) = c3IToQ4 (cMatMulC3I (strainABCInt p) w) := by
  by_cases h1 : p = (1, 0, 0)
  · subst h1; simp only [strainABCHat, strainABCInt, cMatMulC3, cMatMulC3I, c3IToC3, c3IToQ4, ciAdd, ciMul, CRat.add, CRat.mul, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul]; congr 1 <;> congr 1 <;> grind
  by_cases h2 : p = (-1, 0, 0)
  · subst h2; simp only [strainABCHat, strainABCInt, cMatMulC3, cMatMulC3I, c3IToC3, c3IToQ4, ciAdd, ciMul, CRat.add, CRat.mul, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul]; congr 1 <;> congr 1 <;> grind
  by_cases h3 : p = (0, 1, 0)
  · subst h3; simp only [strainABCHat, strainABCInt, cMatMulC3, cMatMulC3I, c3IToC3, c3IToQ4, ciAdd, ciMul, CRat.add, CRat.mul, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul]; congr 1 <;> congr 1 <;> grind
  by_cases h4 : p = (0, -1, 0)
  · subst h4; simp only [strainABCHat, strainABCInt, cMatMulC3, cMatMulC3I, c3IToC3, c3IToQ4, ciAdd, ciMul, CRat.add, CRat.mul, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul]; congr 1 <;> congr 1 <;> grind
  by_cases h5 : p = (0, 0, 1)
  · subst h5; simp only [strainABCHat, strainABCInt, cMatMulC3, cMatMulC3I, c3IToC3, c3IToQ4, ciAdd, ciMul, CRat.add, CRat.mul, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul]; congr 1 <;> congr 1 <;> grind
  by_cases h6 : p = (0, 0, -1)
  · subst h6; simp only [strainABCHat, strainABCInt, cMatMulC3, cMatMulC3I, c3IToC3, c3IToQ4, ciAdd, ciMul, CRat.add, CRat.mul, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul]; congr 1 <;> congr 1 <;> grind
  have hS1 : strainABCHat p = ((⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)) := by
    unfold strainABCHat; split <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 | exact absurd rfl h5 | exact absurd rfl h6
  have hS2 : strainABCInt p = (((0, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0))) := by
    unfold strainABCInt; split <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 | exact absurd rfl h5 | exact absurd rfl h6
  rw [hS1, hS2]
  simp [cMatMulC3, cMatMulC3I, c3IToC3, c3IToQ4, ciAdd, ciMul, CRat.add, CRat.mul]; exact ⟨by grind, by grind⟩

private theorem a1AffBasis_inv_check :
    allFin24.all (fun g =>
      shell123Modes.all (fun k =>
        let rk := actK (inv24 g) k
        let lhs := c3IMul (powIInt (-(dot3 k (o24Shift g)))) (matMulC3I (o24Mat g) (a1AffBasisInt rk))
        lhs == a1AffBasisInt k)) = true := by
  decide

private theorem a2AffBasis_inv_check :
    allFin24.all (fun g =>
      let sg : Int := if o24Char ⟨1, by decide⟩ (classOf24 g) == 1 then 1 else -1
      shell123Modes.all (fun k =>
        let rk := actK (inv24 g) k
        let f := fun (b : KVec → C3I) =>
          let lhs := c3IMul (powIInt (-(dot3 k (o24Shift g)))) (matMulC3I (o24Mat g) (b rk))
          let rhs := c3IMul (sg, 0) (b k)
          lhs == rhs
        f a2AffBasis0Int && f a2AffBasis1Int && f a2AffBasis2Int)) = true := by
  decide

private def strainBilinInt (u v : KVec → C3I) : Int :=
  shell123Modes.foldl (fun acc k =>
    shell1Modes.foldl (fun acc2 p =>
      if kSub k p ∈ shell123Modes then
        acc2 + c3IRealInner (u k) (cMatMulC3I (strainABCInt p) (v (kSub k p)))
      else acc2) acc) 0

private def dissInnerInt (u v : KVec → C3I) : Int :=
  shell123Modes.foldl (fun acc k => acc + kNormSq k * c3IRealInner (u k) (v k)) 0

private theorem dissInner_eq_int (u v : KVec → C3I) :
    modeDissInner shell123Modes (fun k => c3IToC3 (u k)) (fun k => c3IToC3 (v k)) =
      (dissInnerInt u v : Rat) := by
  unfold modeDissInner dissInnerInt
  have hgen : ∀ (ls : List KVec) (acc : Int),
      ((ls.foldl (fun a k => a + kNormSq k * c3IRealInner (u k) (v k)) acc : Int) : Rat) =
      (acc : Rat) + ls.foldr (fun k a => (kNormSq k : Rat) * c3RealInner (c3IToC3 (u k)) (c3IToC3 (v k)) + a) 0 := by
    intro ls; induction ls with
    | nil => intro acc; simp; grind
    | cons k ks ih =>
      intro acc
      simp only [List.foldl_cons, List.foldr_cons]
      rw [ih (acc + kNormSq k * c3IRealInner (u k) (v k))]
      simp only [c3IRealInner, c3RealInner, c3IToC3, Rat.intCast_add, Rat.intCast_mul]
      grind
  rw [hgen shell123Modes 0]; simp only [Rat.intCast_zero]; grind

private theorem strainBilin_eq_int_div4 (u v : KVec → C3I) :
    abcStrainBilin shell123Modes (fun k => c3IToC3 (u k)) (fun k => c3IToC3 (v k)) =
      (strainBilinInt u v : Rat) / 4 := by
  unfold abcStrainBilin strainBilinInt
  have hinner : ∀ (k : KVec) (ps : List KVec) (acc : Int),
      ((ps.foldl (fun a p =>
        if kSub k p ∈ shell123Modes then
          a + c3IRealInner (u k) (cMatMulC3I (strainABCInt p) (v (kSub k p)))
        else a) acc : Int) : Rat) / 4 =
      (acc : Rat) / 4 + ps.foldr (fun p a =>
        if kSub k p ∈ shell123Modes then
          c3RealInner (c3IToC3 (u k)) (cMatMulC3 (strainABCHat p) (c3IToC3 (v (kSub k p)))) + a
        else a) 0 := by
    intro k ps; induction ps with
    | nil => intro acc; simp; grind
    | cons p ps ih =>
      intro acc
      simp only [List.foldl_cons, List.foldr_cons]
      by_cases hm : kSub k p ∈ shell123Modes
      · simp only [hm, ↓reduceIte]
        rw [ih (acc + c3IRealInner (u k) (cMatMulC3I (strainABCInt p) (v (kSub k p))))]
        rw [strainABCHat_eq_quarter_int_p37]
        simp only [c3IRealInner, c3RealInner, c3IToC3, c3IToQ4, Rat.intCast_add, Rat.intCast_mul]
        grind
      · simp only [hm, ↓reduceIte]; exact ih acc
  have hgen : ∀ (ls : List KVec) (acc : Int),
      ((ls.foldl (fun a k =>
        shell1Modes.foldl (fun a2 p =>
          if kSub k p ∈ shell123Modes then
            a2 + c3IRealInner (u k) (cMatMulC3I (strainABCInt p) (v (kSub k p)))
          else a2) a) acc : Int) : Rat) / 4 =
      (acc : Rat) / 4 + ls.foldr (fun k a =>
        shell1Modes.foldr (fun p a2 =>
          if kSub k p ∈ shell123Modes then
            c3RealInner (c3IToC3 (u k)) (cMatMulC3 (strainABCHat p) (c3IToC3 (v (kSub k p)))) + a2
          else a2) a) 0 := by
    intro ls; induction ls with
    | nil => intro acc; simp; grind
    | cons k ks ih =>
      intro acc
      simp only [List.foldl_cons, List.foldr_cons]
      rw [ih, hinner k shell1Modes acc]
      have hshift : ∀ (ps : List KVec) (b : Rat),
          ps.foldr (fun p a2 =>
            if kSub k p ∈ shell123Modes then
              c3RealInner (c3IToC3 (u k)) (cMatMulC3 (strainABCHat p) (c3IToC3 (v (kSub k p)))) + a2
            else a2) b =
          ps.foldr (fun p a2 =>
            if kSub k p ∈ shell123Modes then
              c3RealInner (c3IToC3 (u k)) (cMatMulC3 (strainABCHat p) (c3IToC3 (v (kSub k p)))) + a2
            else a2) 0 + b := by
        intro ps b; induction ps with
        | nil => simp; grind
        | cons p ps ihp =>
          simp only [List.foldr_cons]
          by_cases hm : kSub k p ∈ shell123Modes
          · simp only [hm, ↓reduceIte, ihp]; grind
          · simp only [hm, ↓reduceIte, ihp]
      rw [hshift shell1Modes _]; grind
  rw [hgen shell123Modes 0]; simp only [Rat.intCast_zero]; grind

private theorem a2_exact_gram_int :
    dissInnerInt a2AffBasis0Int a2AffBasis0Int = 12 ∧
    dissInnerInt a2AffBasis1Int a2AffBasis1Int = 48 ∧
    dissInnerInt a2AffBasis2Int a2AffBasis2Int = 24 ∧
    dissInnerInt a2AffBasis0Int a2AffBasis1Int = 0 ∧
    dissInnerInt a2AffBasis0Int a2AffBasis2Int = 0 ∧
    dissInnerInt a2AffBasis1Int a2AffBasis2Int = 0 ∧
    dissInnerInt a2AffBasis1Int a2AffBasis0Int = 0 ∧
    dissInnerInt a2AffBasis2Int a2AffBasis0Int = 0 ∧
    dissInnerInt a2AffBasis2Int a2AffBasis1Int = 0 := by
  decide

set_option maxRecDepth 2000 in
private theorem a2_exact_strain_00 : strainBilinInt a2AffBasis0Int a2AffBasis0Int = 0 := by decide
set_option maxRecDepth 2000 in
private theorem a2_exact_strain_11 : strainBilinInt a2AffBasis1Int a2AffBasis1Int = 0 := by decide
set_option maxRecDepth 2000 in
private theorem a2_exact_strain_22 : strainBilinInt a2AffBasis2Int a2AffBasis2Int = 0 := by decide
set_option maxRecDepth 2000 in
private theorem a2_exact_strain_01 : strainBilinInt a2AffBasis0Int a2AffBasis1Int = 48 := by decide
set_option maxRecDepth 2000 in
private theorem a2_exact_strain_10 : strainBilinInt a2AffBasis1Int a2AffBasis0Int = 48 := by decide
set_option maxRecDepth 2000 in
private theorem a2_exact_strain_02 : strainBilinInt a2AffBasis0Int a2AffBasis2Int = 24 := by decide
set_option maxRecDepth 2000 in
private theorem a2_exact_strain_20 : strainBilinInt a2AffBasis2Int a2AffBasis0Int = 24 := by decide
set_option maxRecDepth 2000 in
private theorem a2_exact_strain_12 : strainBilinInt a2AffBasis1Int a2AffBasis2Int = 0 := by decide
set_option maxRecDepth 2000 in
private theorem a2_exact_strain_21 : strainBilinInt a2AffBasis2Int a2AffBasis1Int = 0 := by decide

private theorem a2_exact_strain_int :
    strainBilinInt a2AffBasis0Int a2AffBasis0Int = 0 ∧
    strainBilinInt a2AffBasis1Int a2AffBasis1Int = 0 ∧
    strainBilinInt a2AffBasis2Int a2AffBasis2Int = 0 ∧
    strainBilinInt a2AffBasis0Int a2AffBasis1Int = 48 ∧
    strainBilinInt a2AffBasis1Int a2AffBasis0Int = 48 ∧
    strainBilinInt a2AffBasis0Int a2AffBasis2Int = 24 ∧
    strainBilinInt a2AffBasis2Int a2AffBasis0Int = 24 ∧
    strainBilinInt a2AffBasis1Int a2AffBasis2Int = 0 ∧
    strainBilinInt a2AffBasis2Int a2AffBasis1Int = 0 :=
  ⟨a2_exact_strain_00, a2_exact_strain_11, a2_exact_strain_22,
   a2_exact_strain_01, a2_exact_strain_10, a2_exact_strain_02,
   a2_exact_strain_20, a2_exact_strain_12, a2_exact_strain_21⟩

-- Bilinearity helpers for modeDissInner and abcStrainBilin
private theorem modeDissInner_add_left (modes : List KVec) (u1 u2 v : KVec → C3) :
    modeDissInner modes (fun k => c3Add (u1 k) (u2 k)) v =
      modeDissInner modes u1 v + modeDissInner modes u2 v := by
  unfold modeDissInner; induction modes with
  | nil => simp; grind
  | cons k ks ih =>
    simp only [List.foldr_cons]; rw [ih]
    simp only [c3RealInner, c3Add, CRat.add]; grind

private theorem modeDissInner_add_right (modes : List KVec) (u v1 v2 : KVec → C3) :
    modeDissInner modes u (fun k => c3Add (v1 k) (v2 k)) =
      modeDissInner modes u v1 + modeDissInner modes u v2 := by
  unfold modeDissInner; induction modes with
  | nil => simp; grind
  | cons k ks ih =>
    simp only [List.foldr_cons]; rw [ih]
    simp [c3RealInner, c3Add, CRat.add]; all_goals grind

private theorem modeDissInner_scale_left (modes : List KVec) (a : Rat) (u v : KVec → C3) :
    modeDissInner modes (fun k => c3Scale a (u k)) v = a * modeDissInner modes u v := by
  unfold modeDissInner; induction modes with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldr_cons]; rw [ih]
    simp only [c3RealInner, c3Scale]; grind

private theorem modeDissInner_scale_right (modes : List KVec) (a : Rat) (u v : KVec → C3) :
    modeDissInner modes u (fun k => c3Scale a (v k)) = a * modeDissInner modes u v := by
  unfold modeDissInner; induction modes with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldr_cons]; rw [ih]
    simp only [c3RealInner, c3Scale]; grind

private theorem modeDissInner_congr (modes : List KVec) (u1 u2 v1 v2 : KVec → C3)
    (hu : ∀ k ∈ modes, u1 k = u2 k) (hv : ∀ k ∈ modes, v1 k = v2 k) :
    modeDissInner modes u1 v1 = modeDissInner modes u2 v2 := by
  unfold modeDissInner; induction modes with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.foldr_cons]
    rw [hu k (by simp), hv k (by simp),
        ih (fun x hx => hu x (by simp [hx])) (fun x hx => hv x (by simp [hx]))]

private theorem abcStrainBilin_add_left_p37 (modes : List KVec) (u1 u2 v : KVec → C3) :
    abcStrainBilin modes (fun k => c3Add (u1 k) (u2 k)) v =
    abcStrainBilin modes u1 v + abcStrainBilin modes u2 v := by
  have hgen : ∀ (ls tgt : List KVec),
      ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (c3Add (u1 k) (u2 k)) (cMatMulC3 (strainABCHat p) (v (kSub k p))) + acc2
        else acc2) acc) 0 =
      ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (u1 k) (cMatMulC3 (strainABCHat p) (v (kSub k p))) + acc2
        else acc2) acc) 0 +
      ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (u2 k) (cMatMulC3 (strainABCHat p) (v (kSub k p))) + acc2
        else acc2) acc) 0 := by
    intro ls tgt; induction ls with
    | nil => simp; grind
    | cons x xs ihx =>
      simp only [List.foldr_cons]; rw [ihx]
      have hi : ∀ (ps : List KVec) (b1 b2 : Rat),
          ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (c3Add (u1 x) (u2 x)) (cMatMulC3 (strainABCHat p) (v (kSub x p))) + acc2
            else acc2) (b1 + b2) =
          ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (u1 x) (cMatMulC3 (strainABCHat p) (v (kSub x p))) + acc2
            else acc2) b1 +
          ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (u2 x) (cMatMulC3 (strainABCHat p) (v (kSub x p))) + acc2
            else acc2) b2 := by
        intro ps b1 b2; induction ps with
        | nil => rfl
        | cons p ps ihp =>
          simp only [List.foldr_cons]; split
          · rw [ihp]; simp only [c3RealInner, c3Add, CRat.add]; grind
          · exact ihp
      exact hi shell1Modes _ _
  exact hgen modes modes

private theorem abcStrainBilin_add_right_p37 (modes : List KVec) (u v1 v2 : KVec → C3) :
    abcStrainBilin modes u (fun k => c3Add (v1 k) (v2 k)) =
    abcStrainBilin modes u v1 + abcStrainBilin modes u v2 := by
  have hgen : ∀ (ls tgt : List KVec),
      ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (u k) (cMatMulC3 (strainABCHat p) (c3Add (v1 (kSub k p)) (v2 (kSub k p)))) + acc2
        else acc2) acc) 0 =
      ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v1 (kSub k p))) + acc2
        else acc2) acc) 0 +
      ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v2 (kSub k p))) + acc2
        else acc2) acc) 0 := by
    intro ls tgt; induction ls with
    | nil => simp; grind
    | cons x xs ihx =>
      simp only [List.foldr_cons]; rw [ihx]
      have hi : ∀ (ps : List KVec) (b1 b2 : Rat),
          ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (u x) (cMatMulC3 (strainABCHat p) (c3Add (v1 (kSub x p)) (v2 (kSub x p)))) + acc2
            else acc2) (b1 + b2) =
          ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (u x) (cMatMulC3 (strainABCHat p) (v1 (kSub x p))) + acc2
            else acc2) b1 +
          ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (u x) (cMatMulC3 (strainABCHat p) (v2 (kSub x p))) + acc2
            else acc2) b2 := by
        intro ps b1 b2; induction ps with
        | nil => simp
        | cons p ps ihp =>
          simp only [List.foldr_cons]; split
          · rw [ihp]; simp only [c3RealInner, cMatMulC3, c3Add, CRat.mul, CRat.add]; grind
          · exact ihp
      exact hi shell1Modes _ _
  exact hgen modes modes

private theorem abcStrainBilin_scale_left_p37 (modes : List KVec) (a : Rat) (u v : KVec → C3) :
    abcStrainBilin modes (fun k => c3Scale a (u k)) v = a * abcStrainBilin modes u v := by
  have hgen : ∀ (ls tgt : List KVec),
      ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (c3Scale a (u k)) (cMatMulC3 (strainABCHat p) (v (kSub k p))) + acc2
        else acc2) acc) 0 =
      a * ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v (kSub k p))) + acc2
        else acc2) acc) 0 := by
    intro ls tgt; induction ls with
    | nil => simp
    | cons x xs ihx =>
      simp only [List.foldr_cons]; rw [ihx]
      have hi : ∀ (ps : List KVec) (b : Rat),
          ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (c3Scale a (u x)) (cMatMulC3 (strainABCHat p) (v (kSub x p))) + acc2
            else acc2) (a * b) =
          a * ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (u x) (cMatMulC3 (strainABCHat p) (v (kSub x p))) + acc2
            else acc2) b := by
        intro ps b; induction ps with
        | nil => rfl
        | cons p ps ihp =>
          simp only [List.foldr_cons]; split
          · rw [ihp]; simp only [c3RealInner, c3Scale]; grind
          · exact ihp
      exact hi shell1Modes _
  exact hgen modes modes

private theorem abcStrainBilin_scale_right_p37 (modes : List KVec) (a : Rat) (u v : KVec → C3) :
    abcStrainBilin modes u (fun k => c3Scale a (v k)) = a * abcStrainBilin modes u v := by
  have hgen : ∀ (ls tgt : List KVec),
      ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (u k) (cMatMulC3 (strainABCHat p) (c3Scale a (v (kSub k p)))) + acc2
        else acc2) acc) 0 =
      a * ls.foldr (fun k acc => shell1Modes.foldr (fun p acc2 =>
        if kSub k p ∈ tgt then c3RealInner (u k) (cMatMulC3 (strainABCHat p) (v (kSub k p))) + acc2
        else acc2) acc) 0 := by
    intro ls tgt; induction ls with
    | nil => simp
    | cons x xs ihx =>
      simp only [List.foldr_cons]; rw [ihx]
      have hi : ∀ (ps : List KVec) (b : Rat),
          ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (u x) (cMatMulC3 (strainABCHat p) (c3Scale a (v (kSub x p)))) + acc2
            else acc2) (a * b) =
          a * ps.foldr (fun p acc2 =>
            if kSub x p ∈ tgt then c3RealInner (u x) (cMatMulC3 (strainABCHat p) (v (kSub x p))) + acc2
            else acc2) b := by
        intro ps b; induction ps with
        | nil => simp
        | cons p ps ihp =>
          simp only [List.foldr_cons]; split
          · rw [ihp]; simp only [c3RealInner, cMatMulC3, c3Scale, CRat.mul, CRat.add]; grind
          · exact ihp
      exact hi shell1Modes _
  exact hgen modes modes

private theorem abcStrainBilin_congr (modes : List KVec) (u1 u2 v1 v2 : KVec → C3)
    (hu : ∀ k ∈ modes, u1 k = u2 k) (hv : ∀ k ∈ modes, v1 k = v2 k) :
    abcStrainBilin modes u1 v1 = abcStrainBilin modes u2 v2 := by
  unfold abcStrainBilin
  have hgen : ∀ (ls : List KVec), (∀ x ∈ ls, x ∈ modes) →
      ls.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          if kSub k p ∈ modes then
            c3RealInner (u1 k) (cMatMulC3 (strainABCHat p) (v1 (kSub k p))) + acc2
          else acc2) acc) 0 =
      ls.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          if kSub k p ∈ modes then
            c3RealInner (u2 k) (cMatMulC3 (strainABCHat p) (v2 (kSub k p))) + acc2
          else acc2) acc) 0 := by
    intro ls hls; induction ls with
    | nil => rfl
    | cons x xs ihx =>
      simp only [List.foldr_cons]
      have hx : x ∈ modes := hls x (by simp)
      rw [ihx (fun y hy => hls y (by simp [hy]))]
      have hps : ∀ (ps : List KVec) (a : Rat),
          ps.foldr (fun p acc2 =>
            if kSub x p ∈ modes then
              c3RealInner (u1 x) (cMatMulC3 (strainABCHat p) (v1 (kSub x p))) + acc2
            else acc2) a =
          ps.foldr (fun p acc2 =>
            if kSub x p ∈ modes then
              c3RealInner (u2 x) (cMatMulC3 (strainABCHat p) (v2 (kSub x p))) + acc2
            else acc2) a := by
        intro ps a; induction ps with
        | nil => rfl
        | cons p ps' ihp =>
          simp only [List.foldr_cons, ihp]
          by_cases hs : kSub x p ∈ modes
          · simp only [hs, ↓reduceIte]; rw [hu x hx, hv (kSub x p) hs]
          · simp [hs]
      exact hps shell1Modes _
  exact hgen modes (fun _ hx => hx)

-- -----------------------------------------------------------------------------
-- 2B. Affine A1 & A2 Equivariance, Reality, Divergence-Free, Completeness
-- -----------------------------------------------------------------------------

private theorem o24Mat_inv_eq_tr_p37 (g : Fin 24) :
    o24Mat (inv24 g) = matTranspose (o24Mat g) := by
  revert g; decide

private theorem inv24_mul24_p37 (g h : Fin 24) :
    inv24 (mul24 g h) = mul24 (inv24 h) (inv24 g) := by
  revert g h; decide

private theorem affine_shift_cocycle_p37 (g h : Fin 24) (k : KVec) :
    (dot3 k (o24Shift g) + dot3 (actK (inv24 g) k) (o24Shift h)) % 4 =
    dot3 k (o24Shift (mul24 g h)) % 4 := by
  have hall : (allFin24.all fun a => allFin24.all fun b =>
      let sa := o24Shift a; let sb := o24Shift b; let sab := o24Shift (mul24 a b)
      let rab := matMulVec (o24Mat a) sb
      ((rab.1 + sa.1) % 4 == sab.1 % 4) &&
      ((rab.2.1 + sa.2.1) % 4 == sab.2.1 % 4) &&
      ((rab.2.2 + sa.2.2) % 4 == sab.2.2 % 4)) = true := by decide
  rw [List.all_eq_true] at hall
  have hg := List.all_eq_true.mp (hall g (mem_allFin24_p37 g)) h (mem_allFin24_p37 h)
  simp only [Bool.and_eq_true] at hg
  have h0 : ((matMulVec (o24Mat g) (o24Shift h)).1 + (o24Shift g).1) % 4 = (o24Shift (mul24 g h)).1 % 4 := eq_of_beq hg.1.1
  have h1 : ((matMulVec (o24Mat g) (o24Shift h)).2.1 + (o24Shift g).2.1) % 4 = (o24Shift (mul24 g h)).2.1 % 4 := eq_of_beq hg.1.2
  have h2 : ((matMulVec (o24Mat g) (o24Shift h)).2.2 + (o24Shift g).2.2) % 4 = (o24Shift (mul24 g h)).2.2 % 4 := eq_of_beq hg.2
  have hdot : dot3 (actK (inv24 g) k) (o24Shift h) = dot3 k (matMulVec (o24Mat g) (o24Shift h)) := by
    have htr := o24Mat_inv_eq_tr_p37 g
    simp only [actK, htr, dot3, matMulVec, matTranspose]; grind
  rw [hdot]
  have hm4 : ∀ (x d : Int), d % 4 = 0 → (x * d) % 4 = 0 := fun x d hd => by
    have hq : d = 4 * (d / 4) := by omega
    rw [hq, show x * (4 * (d / 4)) = 4 * (x * (d / 4)) from by grind]; omega
  have h1' := hm4 k.1 ((matMulVec (o24Mat g) (o24Shift h)).1 + (o24Shift g).1 - (o24Shift (mul24 g h)).1) (by omega)
  have h2' := hm4 k.2.1 ((matMulVec (o24Mat g) (o24Shift h)).2.1 + (o24Shift g).2.1 - (o24Shift (mul24 g h)).2.1) (by omega)
  have h3' := hm4 k.2.2 ((matMulVec (o24Mat g) (o24Shift h)).2.2 + (o24Shift g).2.2 - (o24Shift (mul24 g h)).2.2) (by omega)
  have hdiff : (dot3 k (o24Shift g) + dot3 k (matMulVec (o24Mat g) (o24Shift h))) - dot3 k (o24Shift (mul24 g h)) =
      k.1 * ((matMulVec (o24Mat g) (o24Shift h)).1 + (o24Shift g).1 - (o24Shift (mul24 g h)).1) +
      k.2.1 * ((matMulVec (o24Mat g) (o24Shift h)).2.1 + (o24Shift g).2.1 - (o24Shift (mul24 g h)).2.1) +
      k.2.2 * ((matMulVec (o24Mat g) (o24Shift h)).2.2 + (o24Shift g).2.2 - (o24Shift (mul24 g h)).2.2) := by
    simp only [dot3]; grind
  omega

private theorem crat_eq_of_parts (a b : CRat) (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; simp at hre him; rw [hre, him]

private theorem affineActField_mul_p37 (g h : Fin 24) (u : KVec → C3) (k : KVec) :
    affineActField g (affineActField h u) k = affineActField (mul24 g h) u k := by
  unfold affineActField actField
  have ho24_mul : ∀ a b : Fin 24, matMul (o24Mat a) (o24Mat b) = o24Mat (mul24 a b) := by decide
  have hmv_mul : ∀ (A B : Mat3) (v : Vec3), matMulVec A (matMulVec B v) = matMulVec (matMul A B) v := by
    rintro ⟨⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, ⟨a7, a8, a9⟩⟩
      ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩, ⟨b7, b8, b9⟩⟩ ⟨v1, v2, v3⟩
    simp only [matMul, matTranspose, matMulVec, dot3, Int.mul_add, Int.add_mul, Int.mul_assoc]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Int.add_assoc, Int.add_left_comm]
  have hmc_mul : ∀ (A B : Mat3) (w : C3), matMulC3 A (matMulC3 B w) = matMulC3 (matMul A B) w := by
    rintro ⟨⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, ⟨a7, a8, a9⟩⟩
      ⟨⟨b1, b2, b3⟩, ⟨b4, b5, b6⟩, ⟨b7, b8, b9⟩⟩ w
    simp only [matMul, matTranspose, matMulC3, dot3]
    apply c3_eq_of_parts <;> (
      simp only [Rat.intCast_add, Rat.intCast_mul, Rat.mul_add, Rat.add_mul, Rat.mul_assoc];
      simp only [Rat.add_assoc, Rat.add_left_comm])
  have hmul : actK (inv24 h) (actK (inv24 g) k) = actK (inv24 (mul24 g h)) k := by
    rw [inv24_mul24_p37]; simp only [actK]; rw [← ho24_mul (inv24 h) (inv24 g)]
    exact hmv_mul (o24Mat (inv24 h)) (o24Mat (inv24 g)) k
  have hc3_mul : ∀ w : C3, actC3 g (actC3 h w) = actC3 (mul24 g h) w := by
    intro w; simp only [actC3]; rw [← ho24_mul g h]
    exact hmc_mul (o24Mat g) (o24Mat h) w
  have hcomm : ∀ (c : CRat) (w : C3), actC3 g (c3MulCRat c w) = c3MulCRat c (actC3 g w) := by
    intro c w; simp only [actC3, matMulC3, c3MulCRat, CRat.mul]; congr 1 <;> congr 1 <;> grind
  have hcm : ∀ (c1 c2 : CRat) (w : C3), c3MulCRat c1 (c3MulCRat c2 w) = c3MulCRat (CRat.mul c1 c2) w := by
    intro c1 c2 w; simp only [c3MulCRat, CRat.mul]; apply c3_eq_of_parts; all_goals grind
  have hphase : CRat.mul (powI (-(dot3 k (o24Shift g))))
      (powI (-(dot3 (actK (inv24 g) k) (o24Shift h)))) =
      powI (-(dot3 k (o24Shift (mul24 g h)))) := by
    have hpm : ∀ m n : Int, CRat.mul (powI m) (powI n) = powI (m + n) := by
      intro m n; unfold powI
      have hmod : (m + n) % 4 = (m % 4 + n % 4) % 4 := by omega
      rw [hmod]
      have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      have hn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hm with h1 | h1 | h1 | h1 <;> rcases hn with h2 | h2 | h2 | h2 <;> simp [h1, h2, CRat.mul]; all_goals (constructor <;> grind)
    rw [hpm]; unfold powI
    have hc := affine_shift_cocycle_p37 g h k
    have : (-(dot3 k (o24Shift g)) + -(dot3 (actK (inv24 g) k) (o24Shift h))) % 4 =
        (-(dot3 k (o24Shift (mul24 g h)))) % 4 := by omega
    rw [this]
  rw [hcomm, hc3_mul, hmul, hcm, hphase]

private theorem affineActField_linear_sum (g : Fin 24) (k : KVec) (a : Rat) (f : Fin 24 → C3) :
    c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g (c3Scale a (sumFin24 f))) =
    c3Scale a (sumFin24 (fun h => c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g (f h)))) := by
  have hcomm : ∀ (r : Rat) (w : C3),
      c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g (c3Scale r w)) =
      c3Scale r (c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g w)) := by
    intro r w; simp only [c3MulCRat, actC3, matMulC3, c3Scale, CRat.mul]; apply c3_eq_of_parts; all_goals grind
  have hadd : ∀ (w1 w2 : C3),
      c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g (c3Add w1 w2)) =
      c3Add (c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g w1))
            (c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g w2)) := by
    intro w1 w2; simp only [c3MulCRat, actC3, matMulC3, c3Add, CRat.mul, CRat.add]; apply c3_eq_of_parts; all_goals grind
  rw [hcomm]; congr 1; unfold sumFin24
  induction allFin24 with
  | nil => simp only [List.foldr_nil, c3MulCRat, actC3, matMulC3, c3Zero, CRat.mul, CRat.zero]; apply c3_eq_of_parts; all_goals grind
  | cons h hs ih => simp only [List.foldr_cons]; rw [hadd, ih]

private theorem sumFin24_perm_mul_left (g : Fin 24) (f : Fin 24 → C3) :
    sumFin24 (fun h => f (mul24 g h)) = sumFin24 f := by
  unfold sumFin24
  have hnd : (allFin24.map (mul24 g)).Nodup := by
    have hinj : ∀ a b : Fin 24, mul24 g a = mul24 g b → a = b := by
      have : ∀ g0 a b : Fin 24, mul24 g0 a = mul24 g0 b → a = b := by decide
      exact this g
    have hmap_nd : ∀ (l : List (Fin 24)), l.Nodup → (l.map (mul24 g)).Nodup := by
      intro l hl; induction l with
      | nil => exact List.nodup_nil
      | cons x xs ihx =>
        have ⟨hxn, hxd⟩ := List.nodup_cons.mp hl
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ihx hxd⟩
        rcases List.mem_map.mp hm with ⟨y, hy, hye⟩
        exact hxn (hinj y x hye ▸ hy)
    exact hmap_nd allFin24 allFin24_nodup_p37
  have hperm : List.Perm (allFin24.map (mul24 g)) allFin24 :=
    perm_of_nodup_len_sub_p37 _ _ hnd allFin24_nodup_p37 (List.length_map (mul24 g))
      (fun x _ => mem_allFin24_p37 x)
  have hfold_perm : ∀ (l1 l2 : List (Fin 24)), List.Perm l1 l2 →
      l1.foldr (fun h acc => c3Add (f h) acc) c3Zero =
      l2.foldr (fun h acc => c3Add (f h) acc) c3Zero := by
    intro l1 l2 hp; induction hp with
    | nil => rfl
    | cons x _ ih => simp only [List.foldr_cons, ih]
    | swap x y _ => simp only [List.foldr_cons, c3Add, CRat.add]; congr 1 <;> congr 1 <;> grind
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have := hfold_perm (allFin24.map (mul24 g)) allFin24 hperm
  rw [List.foldr_map] at this
  exact this

private theorem affineActField_a1_fixed (u : KVec → C3) (g : Fin 24) (k : KVec) :
    affineActField g (affineProjField ⟨0, by decide⟩ u) k =
      affineProjField ⟨0, by decide⟩ u k := by
  unfold affineProjField
  have hstep : affineActField g (fun k0 => c3Scale ((o24DimFin ⟨0, by decide⟩ : Rat) / 24)
      (sumFin24 (fun h => c3Scale (o24Char ⟨0, by decide⟩ (classOf24 h)) (affineActField h u k0)))) k =
      c3Scale ((o24DimFin ⟨0, by decide⟩ : Rat) / 24)
        (sumFin24 (fun h => c3MulCRat (powI (-(dot3 k (o24Shift g))))
          (actC3 g (c3Scale (o24Char ⟨0, by decide⟩ (classOf24 h)) (affineActField h u (actK (inv24 g) k)))))) :=
    affineActField_linear_sum g k _ _
  rw [hstep]; congr 1
  have hch1 : ∀ h : Fin 24, o24Char ⟨0, by decide⟩ (classOf24 h) = 1 := by decide
  have hrew : ∀ h : Fin 24,
      c3MulCRat (powI (-(dot3 k (o24Shift g))))
        (actC3 g (c3Scale (o24Char ⟨0, by decide⟩ (classOf24 h)) (affineActField h u (actK (inv24 g) k)))) =
      c3Scale (o24Char ⟨0, by decide⟩ (classOf24 (mul24 g h))) (affineActField (mul24 g h) u k) := by
    intro h
    rw [hch1 h, hch1 (mul24 g h)]
    have h1 : ∀ w : C3, c3Scale 1 w = w := fun w => by
      simp only [c3Scale]; apply c3_eq_of_parts; all_goals grind
    rw [h1, h1]
    exact affineActField_mul_p37 g h u k
  rw [show (fun h => c3MulCRat (powI (-(dot3 k (o24Shift g))))
        (actC3 g (c3Scale (o24Char ⟨0, by decide⟩ (classOf24 h)) (affineActField h u (actK (inv24 g) k))))) =
      (fun h => c3Scale (o24Char ⟨0, by decide⟩ (classOf24 (mul24 g h))) (affineActField (mul24 g h) u k))
      from funext hrew]
  exact sumFin24_perm_mul_left g (fun h => c3Scale (o24Char ⟨0, by decide⟩ (classOf24 h)) (affineActField h u k))

private theorem affineActField_a2_equiv (u : KVec → C3) (g : Fin 24) (k : KVec) :
    affineActField g (affineProjField ⟨1, by decide⟩ u) k =
      c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (affineProjField ⟨1, by decide⟩ u k) := by
  unfold affineProjField
  have hstep : affineActField g (fun k0 => c3Scale ((o24DimFin ⟨1, by decide⟩ : Rat) / 24)
      (sumFin24 (fun h => c3Scale (o24Char ⟨1, by decide⟩ (classOf24 h)) (affineActField h u k0)))) k =
      c3Scale ((o24DimFin ⟨1, by decide⟩ : Rat) / 24)
        (sumFin24 (fun h => c3MulCRat (powI (-(dot3 k (o24Shift g))))
          (actC3 g (c3Scale (o24Char ⟨1, by decide⟩ (classOf24 h)) (affineActField h u (actK (inv24 g) k)))))) :=
    affineActField_linear_sum g k _ _
  rw [hstep]
  have hsc_comm : ∀ (a b : Rat) (w : C3), c3Scale a (c3Scale b w) = c3Scale b (c3Scale a w) := fun a b w => by
    simp only [c3Scale]; apply c3_eq_of_parts; all_goals grind
  rw [hsc_comm]; congr 1
  have hsc_sum : ∀ (a : Rat) (f : Fin 24 → C3), c3Scale a (sumFin24 f) = sumFin24 (fun h => c3Scale a (f h)) := by
    intro a f; unfold sumFin24; induction allFin24 with
    | nil => simp [c3Scale, c3Zero, CRat.zero]
    | cons h hs ih =>
      simp only [List.foldr_cons]
      rw [show ∀ w1 w2 : C3, c3Scale a (c3Add w1 w2) = c3Add (c3Scale a w1) (c3Scale a w2) from
        fun w1 w2 => by simp only [c3Scale, c3Add, CRat.add]; apply c3_eq_of_parts; all_goals grind, ih]
  rw [hsc_sum]
  have hrew : ∀ h : Fin 24,
      c3MulCRat (powI (-(dot3 k (o24Shift g))))
        (actC3 g (c3Scale (o24Char ⟨1, by decide⟩ (classOf24 h)) (affineActField h u (actK (inv24 g) k)))) =
      c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g))
        (c3Scale (o24Char ⟨1, by decide⟩ (classOf24 (mul24 g h))) (affineActField (mul24 g h) u k)) := by
    intro h
    have hcomm : ∀ (r : Rat) (w : C3),
        c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g (c3Scale r w)) =
        c3Scale r (c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g w)) := fun r w => by
      simp only [c3MulCRat, actC3, matMulC3, c3Scale, CRat.mul]; congr 1 <;> congr 1 <;> grind
    rw [hcomm, show c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g (affineActField h u (actK (inv24 g) k))) = affineActField g (affineActField h u) k from rfl, affineActField_mul_p37 g h u k]
    have hmul_ch : o24Char ⟨1, by decide⟩ (classOf24 h) =
        o24Char ⟨1, by decide⟩ (classOf24 g) * o24Char ⟨1, by decide⟩ (classOf24 (mul24 g h)) := by
      have hm : (allFin24.all fun a => allFin24.all fun b =>
          o24ChiClass (irrepOfFin ⟨1, by decide⟩) (classOf24 b).val ==
          o24ChiClass (irrepOfFin ⟨1, by decide⟩) (classOf24 a).val *
          o24ChiClass (irrepOfFin ⟨1, by decide⟩) (classOf24 (mul24 a b)).val) = true := by decide
      simp only [o24Char, ← Rat.intCast_mul]
      exact congrArg (fun z : Int => (z : Rat))
        (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hm g (mem_allFin24_p37 g)) h (mem_allFin24_p37 h)))
    rw [hmul_ch]
    simp only [c3Scale]; apply c3_eq_of_parts; all_goals grind
  rw [show (fun h => c3MulCRat (powI (-(dot3 k (o24Shift g))))
        (actC3 g (c3Scale (o24Char ⟨1, by decide⟩ (classOf24 h)) (affineActField h u (actK (inv24 g) k))))) =
      (fun h => c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g))
        (c3Scale (o24Char ⟨1, by decide⟩ (classOf24 (mul24 g h))) (affineActField (mul24 g h) u k)))
      from funext hrew]
  exact sumFin24_perm_mul_left g (fun h => c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g))
    (c3Scale (o24Char ⟨1, by decide⟩ (classOf24 h)) (affineActField h u k)))

private theorem affineActField_real (u : KVec → C3)
    (hReal : ∀ q, u (kNeg q) = (u q).conj) (g : Fin 24) (q : KVec) :
    affineActField g u (kNeg q) = (affineActField g u q).conj := by
  unfold affineActField actField
  have hkneg : actK (inv24 g) (kNeg q) = kNeg (actK (inv24 g) q) := by
    simp only [actK, kNeg, matMulVec, dot3]; grind
  rw [hkneg, hReal]
  have hact_conj : ∀ w : C3, actC3 g w.conj = (actC3 g w).conj := fun w => by
    simp only [actC3, matMulC3, C3.conj, CRat.conj]; apply c3_eq_of_parts; all_goals grind
  rw [hact_conj]
  have hdot_neg : dot3 (kNeg q) (o24Shift g) = -(dot3 q (o24Shift g)) := by simp only [dot3, kNeg]; grind
  rw [hdot_neg]
  have hneg_neg : - -(dot3 q (o24Shift g)) = dot3 q (o24Shift g) := by omega
  rw [hneg_neg]
  have hpow_conj : ∀ m : Int, powI m = (powI (-m)).conj := fun m => by
    unfold powI CRat.conj
    have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hm with h | h | h | h
    · have h2 : (-m) % 4 = 0 := by omega
      simp [h, h2]
    · have h2 : (-m) % 4 = 3 := by omega
      simp [h, h2]
    · have h2 : (-m) % 4 = 2 := by omega
      simp [h, h2]
    · have h2 : (-m) % 4 = 1 := by omega
      simp [h, h2]
  rw [hpow_conj (dot3 q (o24Shift g))]
  simp only [c3MulCRat, C3.conj, CRat.conj, CRat.mul]; congr 1 <;> congr 1 <;> grind

private theorem affineActField_div (u : KVec → C3)
    (hDiv : ∀ q ∈ shell123Modes, kDotC3 q (u q) = CRat.zero)
    (g : Fin 24) (q : KVec) (hq : q ∈ shell123Modes) :
    kDotC3 q (affineActField g u q) = CRat.zero := by
  unfold affineActField actField
  have hmem : actK (inv24 g) q ∈ shell123Modes := by
    have : (allFin24.all fun g0 => shell123Modes.all fun k0 => actK (inv24 g0) k0 ∈ shell123Modes) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp this g (mem_allFin24_p37 g)) q hq)
  have hd := hDiv (actK (inv24 g) q) hmem
  have hcomm : ∀ (c : CRat) (w : C3), kDotC3 q (c3MulCRat c w) = CRat.mul c (kDotC3 q w) := by
    intro c w; simp only [kDotC3, c3MulCRat, CRat.mul, CRat.add]; congr 1 <;> grind
  rw [hcomm]
  have hdot_rot : ∀ (w : C3), kDotC3 q (actC3 g w) = kDotC3 (actK (inv24 g) q) w := by
    intro w
    have hinv := o24Mat_inv_eq_tr_p37 g
    simp only [kDotC3, actC3, matMulC3, actK, hinv, matMulVec, matTranspose, dot3, CRat.add, CRat.mul,
      Rat.intCast_add, Rat.intCast_mul]
    apply crat_eq_of_parts <;> grind
  rw [hdot_rot, hd]; simp only [CRat.mul, CRat.zero]; apply crat_eq_of_parts <;> grind

private theorem affineProjField_real (ρ : Fin 5) (u : KVec → C3)
    (hReal : ∀ q, u (kNeg q) = (u q).conj) (q : KVec) :
    affineProjField ρ u (kNeg q) = (affineProjField ρ u q).conj := by
  unfold affineProjField
  have hsc : ∀ (a : Rat) (w : C3), c3Scale a w.conj = (c3Scale a w).conj := fun a w => by
    simp only [c3Scale, C3.conj, CRat.conj]; apply c3_eq_of_parts; all_goals grind
  have had : ∀ (w1 w2 : C3), c3Add w1.conj w2.conj = (c3Add w1 w2).conj := fun w1 w2 => by
    simp only [c3Add, C3.conj, CRat.conj, CRat.add]; apply c3_eq_of_parts; all_goals grind
  rw [← hsc]; congr 1; unfold sumFin24
  induction allFin24 with
  | nil => simp [c3Zero, C3.conj, CRat.conj, CRat.zero]
  | cons g gs ih =>
    simp only [List.foldr_cons]
    rw [affineActField_real u hReal g q, hsc, ih, had]

private theorem affineProjField_div (ρ : Fin 5) (u : KVec → C3)
    (hDiv : ∀ q ∈ shell123Modes, kDotC3 q (u q) = CRat.zero)
    (q : KVec) (hq : q ∈ shell123Modes) :
    kDotC3 q (affineProjField ρ u q) = CRat.zero := by
  unfold affineProjField
  have hsc : ∀ (a : Rat) (w : C3), kDotC3 q (c3Scale a w) = CRat.mul ⟨a, 0⟩ (kDotC3 q w) := fun a w => by
    simp only [kDotC3, c3Scale, CRat.mul, CRat.add]; apply crat_eq_of_parts <;> grind
  have had : ∀ (w1 w2 : C3), kDotC3 q (c3Add w1 w2) = CRat.add (kDotC3 q w1) (kDotC3 q w2) := fun w1 w2 => by
    simp only [kDotC3, c3Add, CRat.mul, CRat.add]; apply crat_eq_of_parts <;> grind
  rw [hsc]
  have hsum : kDotC3 q (sumFin24 (fun g => c3Scale (o24Char ρ (classOf24 g)) (affineActField g u q))) = CRat.zero := by
    unfold sumFin24; induction allFin24 with
    | nil => simp only [List.foldr_nil, kDotC3, c3Zero, CRat.mul, CRat.add, CRat.zero]; apply crat_eq_of_parts <;> grind
    | cons g gs ih =>
      simp only [List.foldr_cons]
      rw [had, hsc, affineActField_div u hDiv g q hq, ih]
      simp only [CRat.mul, CRat.add, CRat.zero]; apply crat_eq_of_parts <;> grind
  rw [hsum]; simp only [CRat.mul, CRat.zero]; apply crat_eq_of_parts <;> grind

private theorem powI_eval_0 : powI 0 = ⟨1, 0⟩ := by decide
private theorem powI_eval_m1 : powI (-1) = ⟨0, -1⟩ := by decide
private theorem powI_eval_m2 : powI (-2) = ⟨-1, 0⟩ := by decide
private theorem powI_eval_m4 : powI (-4) = ⟨1, 0⟩ := by decide
private theorem powI_eval_m6 : powI (-6) = ⟨-1, 0⟩ := by decide
private theorem o24_eval_0 : o24Mat ⟨0, by decide⟩ = ((-1, 0, 0), (0, -1, 0), (0, 0, 1)) ∧ o24Shift ⟨0, by decide⟩ = (0, 2, 2) ∧ inv24 ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
private theorem o24_eval_1 : o24Mat ⟨1, by decide⟩ = ((-1, 0, 0), (0, 1, 0), (0, 0, -1)) ∧ o24Shift ⟨1, by decide⟩ = (2, 2, 0) ∧ inv24 ⟨1, by decide⟩ = ⟨1, by decide⟩ := by decide
private theorem o24_eval_7 : o24Mat ⟨7, by decide⟩ = ((1, 0, 0), (0, 0, 1), (0, -1, 0)) ∧ o24Shift ⟨7, by decide⟩ = (1, 3, 1) ∧ inv24 ⟨7, by decide⟩ = ⟨6, by decide⟩ := by decide
private theorem o24_eval_8 : o24Mat ⟨8, by decide⟩ = ((0, -1, 0), (-1, 0, 0), (0, 0, -1)) ∧ o24Shift ⟨8, by decide⟩ = (3, 3, 3) ∧ inv24 ⟨8, by decide⟩ = ⟨8, by decide⟩ := by decide
private theorem o24_eval_11 : o24Mat ⟨11, by decide⟩ = ((0, 1, 0), (1, 0, 0), (0, 0, -1)) ∧ o24Shift ⟨11, by decide⟩ = (1, 3, 1) ∧ inv24 ⟨11, by decide⟩ = ⟨11, by decide⟩ := by decide
private theorem o24_eval_15 : o24Mat ⟨15, by decide⟩ = ((0, 1, 0), (0, 0, 1), (1, 0, 0)) ∧ o24Shift ⟨15, by decide⟩ = (0, 0, 0) ∧ inv24 ⟨15, by decide⟩ = ⟨19, by decide⟩ := by decide
private theorem o24_eval_19 : o24Mat ⟨19, by decide⟩ = ((0, 0, 1), (1, 0, 0), (0, 1, 0)) ∧ o24Shift ⟨19, by decide⟩ = (0, 0, 0) ∧ inv24 ⟨19, by decide⟩ = ⟨15, by decide⟩ := by decide

private theorem affine_a1_fixed_eq_scale (w : KVec → C3)
    (hFix : ∀ g : Fin 24, ∀ k : KVec, affineActField g w k = w k)
    (hReal : ∀ q, w (kNeg q) = (w q).conj)
    (hDiv : ∀ q ∈ shell123Modes, kDotC3 q (w q) = CRat.zero) :
    ∀ k ∈ shell123Modes, w k = c3Scale (-(w (1, 0, 0)).z.re) (a1AffBasis k) := by
  have hw100 : w (1, 0, 0) = c3Scale (-(w (1, 0, 0)).z.re) (a1AffBasis (1, 0, 0)) := by
    have hd := hDiv (1, 0, 0) (by decide)
    have h1 := hFix ⟨1, by decide⟩ (1, 0, 0)
    have h7 := hFix ⟨7, by decide⟩ (1, 0, 0)
    have hr : w (-1, 0, 0) = (w (1, 0, 0)).conj := hReal (1, 0, 0)
    have h1r : (-dot3 (1, 0, 0) (o24Shift ⟨1, by decide⟩)) = -2 := by decide
    have h7r : (-dot3 (1, 0, 0) (o24Shift ⟨7, by decide⟩)) = -1 := by decide
    have h1k : actK (inv24 ⟨1, by decide⟩) (1, 0, 0) = (-1, 0, 0) := by decide
    have h7k : actK (inv24 ⟨7, by decide⟩) (1, 0, 0) = (1, 0, 0) := by decide
    unfold affineActField actField at h1 h7
    rw [h1r, h1k, powI_eval_m2, hr] at h1
    rw [h7r, h7k, powI_eval_m1] at h7
    simp only [c3MulCRat, actC3, o24_eval_1.1, o24_eval_7.1, matMulC3, C3.conj, CRat.conj, CRat.mul] at h1 h7
    simp only [kDotC3, CRat.add, CRat.mul, CRat.zero] at hd
    have hx := congrArg (fun c : CRat => c.re) hd
    have hxi := congrArg (fun c : CRat => c.im) hd
    have a3 := congrArg (fun c : C3 => c.y.re) h1
    have a6 := congrArg (fun c : C3 => c.z.im) h1
    have b4 := congrArg (fun c : C3 => c.y.im) h7
    apply c3_eq_of_parts <;> (simp only [c3Scale, a1AffBasis, Rat.intCast_one, Rat.intCast_zero] at hx hxi a3 a6 b4 ⊢; grind)
  have hw110 : w (1, 1, 0) = c3Zero := by
    have hd := hDiv (1, 1, 0) (by decide)
    have ha := hFix ⟨0, by decide⟩ (1, 1, 0)
    have hb := hFix ⟨11, by decide⟩ (1, 1, 0)
    have hc := hFix ⟨8, by decide⟩ (1, 1, 0)
    have hr : w (-1, -1, 0) = (w (1, 1, 0)).conj := hReal (1, 1, 0)
    have har : (-dot3 (1, 1, 0) (o24Shift ⟨0, by decide⟩)) = -2 := by decide
    have hbr : (-dot3 (1, 1, 0) (o24Shift ⟨11, by decide⟩)) = -4 := by decide
    have hcr : (-dot3 (1, 1, 0) (o24Shift ⟨8, by decide⟩)) = -6 := by decide
    have hak : actK (inv24 ⟨0, by decide⟩) (1, 1, 0) = (-1, -1, 0) := by decide
    have hbk : actK (inv24 ⟨11, by decide⟩) (1, 1, 0) = (1, 1, 0) := by decide
    have hck : actK (inv24 ⟨8, by decide⟩) (1, 1, 0) = (-1, -1, 0) := by decide
    unfold affineActField actField at ha hb hc
    rw [har, hak, powI_eval_m2, hr] at ha
    rw [hbr, hbk, powI_eval_m4] at hb
    rw [hcr, hck, powI_eval_m6, hr] at hc
    simp only [c3MulCRat, actC3, o24_eval_0.1, o24_eval_11.1, o24_eval_8.1, matMulC3, C3.conj, CRat.conj, CRat.mul] at ha hb hc
    simp only [kDotC3, CRat.add, CRat.mul, CRat.zero] at hd
    have dr := congrArg CRat.re hd; have di := congrArg CRat.im hd
    have a1 := congrArg (fun c : C3 => c.x.re) ha; have a2 := congrArg (fun c : C3 => c.x.im) ha
    have a3 := congrArg (fun c : C3 => c.y.re) ha; have a4 := congrArg (fun c : C3 => c.y.im) ha
    have a5 := congrArg (fun c : C3 => c.z.re) ha; have a6 := congrArg (fun c : C3 => c.z.im) ha
    have b1 := congrArg (fun c : C3 => c.x.re) hb; have b2 := congrArg (fun c : C3 => c.x.im) hb
    have b3 := congrArg (fun c : C3 => c.y.re) hb; have b4 := congrArg (fun c : C3 => c.y.im) hb
    have b5 := congrArg (fun c : C3 => c.z.re) hb; have b6 := congrArg (fun c : C3 => c.z.im) hb
    have c1 := congrArg (fun c : C3 => c.x.re) hc; have c2 := congrArg (fun c : C3 => c.x.im) hc
    have c3 := congrArg (fun c : C3 => c.y.re) hc; have c4 := congrArg (fun c : C3 => c.y.im) hc
    have c5 := congrArg (fun c : C3 => c.z.re) hc; have c6 := congrArg (fun c : C3 => c.z.im) hc
    apply c3_eq_of_parts <;> (simp only [c3Zero, CRat.zero, Rat.intCast_one, Rat.intCast_zero] at * ; grind)
  have hw111 : w (1, 1, 1) = c3Zero := by
    have hd := hDiv (1, 1, 1) (by decide)
    have h15 := hFix ⟨15, by decide⟩ (1, 1, 1)
    have h19 := hFix ⟨19, by decide⟩ (1, 1, 1)
    have h15r : (-dot3 (1, 1, 1) (o24Shift ⟨15, by decide⟩)) = 0 := by decide
    have h19r : (-dot3 (1, 1, 1) (o24Shift ⟨19, by decide⟩)) = 0 := by decide
    have h15k : actK (inv24 ⟨15, by decide⟩) (1, 1, 1) = (1, 1, 1) := by decide
    have h19k : actK (inv24 ⟨19, by decide⟩) (1, 1, 1) = (1, 1, 1) := by decide
    unfold affineActField actField at h15 h19
    rw [h15r, h15k, powI_eval_0] at h15
    rw [h19r, h19k, powI_eval_0] at h19
    simp only [c3MulCRat, actC3, o24_eval_15.1, o24_eval_19.1, matMulC3, CRat.mul] at h15 h19
    simp only [kDotC3, CRat.add, CRat.mul, CRat.zero] at hd
    have dr := congrArg CRat.re hd; have di := congrArg CRat.im hd
    have a1 := congrArg (fun c : C3 => c.x.re) h15; have a2 := congrArg (fun c : C3 => c.x.im) h15
    have a3 := congrArg (fun c : C3 => c.y.re) h15; have a4 := congrArg (fun c : C3 => c.y.im) h15
    have a5 := congrArg (fun c : C3 => c.z.re) h15; have a6 := congrArg (fun c : C3 => c.z.im) h15
    have b1 := congrArg (fun c : C3 => c.x.re) h19; have b2 := congrArg (fun c : C3 => c.x.im) h19
    have b3 := congrArg (fun c : C3 => c.y.re) h19; have b4 := congrArg (fun c : C3 => c.y.im) h19
    have b5 := congrArg (fun c : C3 => c.z.re) h19; have b6 := congrArg (fun c : C3 => c.z.im) h19
    apply c3_eq_of_parts <;> (simp only [c3Zero, CRat.zero, Rat.intCast_one, Rat.intCast_zero] at * ; grind)
  have hlin_int : ∀ (g : Fin 24) (k : KVec) (b : KVec → C3I),
      c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g (c3IToC3 (b (actK (inv24 g) k)))) =
      c3IToC3 (c3IMul (powIInt (-(dot3 k (o24Shift g)))) (matMulC3I (o24Mat g) (b (actK (inv24 g) k)))) := by
    intro g k b; rw [powI_eq_powIInt_p37]
    simp only [c3MulCRat, actC3, matMulC3, c3IToC3, c3IMul, matMulC3I, ciMul, CRat.mul]
    apply c3_eq_of_parts <;> (simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul]; try grind)
  intro k hk
  simp only [shell123Modes, List.mem_append] at hk
  rcases hk with (hk1 | hk2) | hk3
  · have horb : ∃ g ∈ allFin24, actK (inv24 g) k = (1, 0, 0) := by
      have hall : (shell1Modes.all fun q => allFin24.any fun g => actK (inv24 g) q == (1, 0, 0)) = true := by decide
      have hany := List.any_eq_true.mp (List.all_eq_true.mp hall k hk1)
      rcases hany with ⟨g, hgmem, hgeq⟩
      exact ⟨g, hgmem, beq_iff_eq.mp hgeq⟩
    rcases horb with ⟨g, hgmem, hg⟩
    have hf := hFix g k
    have hc := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp a1AffBasis_inv_check g hgmem) k (by simp [shell123Modes, hk1]))
    have hbf : c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g (a1AffBasis (1, 0, 0))) = a1AffBasis k := by
      rw [← hg, a1AffBasis_eq_int, a1AffBasis_eq_int, hlin_int, hc]
    have hlhs : w k = c3Scale (-(w (1, 0, 0)).z.re) (a1AffBasis k) := by
      have hsc : c3MulCRat (powI (-(dot3 k (o24Shift g))))
          (actC3 g (c3Scale (-(w (1, 0, 0)).z.re) (a1AffBasis (1, 0, 0)))) =
          c3Scale (-(w (1, 0, 0)).z.re) (c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g (a1AffBasis (1, 0, 0)))) := by
        simp only [c3MulCRat, actC3, matMulC3, c3Scale, CRat.mul]; congr 1 <;> congr 1 <;> grind
      calc w k = affineActField g w k := hf.symm
        _ = c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g (w (1, 0, 0))) := by unfold affineActField actField; rw [hg]
        _ = c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g (c3Scale (-(w (1, 0, 0)).z.re) (a1AffBasis (1, 0, 0)))) := by
            exact congrArg (fun v => c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g v)) hw100
        _ = c3Scale (-(w (1, 0, 0)).z.re) (c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g (a1AffBasis (1, 0, 0)))) := hsc
        _ = c3Scale (-(w (1, 0, 0)).z.re) (a1AffBasis k) := by rw [hbf]
    exact hlhs
  · have horb : ∃ g ∈ allFin24, actK (inv24 g) k = (1, 1, 0) := by
      have hall : (shell2Modes.all fun q => allFin24.any fun g => actK (inv24 g) q == (1, 1, 0)) = true := by decide
      have hany := List.any_eq_true.mp (List.all_eq_true.mp hall k hk2)
      rcases hany with ⟨g, hgmem, hgeq⟩
      exact ⟨g, hgmem, beq_iff_eq.mp hgeq⟩
    rcases horb with ⟨g, _, hg⟩
    have hf := hFix g k; simp only [affineActField, actField, hg, hw110] at hf
    have hb : a1AffBasis k = c3Zero := by
      have : (shell2Modes.all fun q => a1AffBasis q == c3Zero) = true := by decide
      exact beq_iff_eq.mp (List.all_eq_true.mp this k hk2)
    rw [← hf, hb]; simp only [c3MulCRat, actC3, matMulC3, c3Scale, c3Zero, CRat.mul, CRat.zero]; apply c3_eq_of_parts; all_goals grind
  · have horb : ∃ g ∈ allFin24, actK (inv24 g) k = (1, 1, 1) := by
      have hall : (shell3Modes.all fun q => allFin24.any fun g => actK (inv24 g) q == (1, 1, 1)) = true := by decide
      have hany := List.any_eq_true.mp (List.all_eq_true.mp hall k hk3)
      rcases hany with ⟨g, hgmem, hgeq⟩
      exact ⟨g, hgmem, beq_iff_eq.mp hgeq⟩
    rcases horb with ⟨g, _, hg⟩
    have hf := hFix g k; simp only [affineActField, actField, hg, hw111] at hf
    have hb : a1AffBasis k = c3Zero := by
      have : (shell3Modes.all fun q => a1AffBasis q == c3Zero) = true := by decide
      exact beq_iff_eq.mp (List.all_eq_true.mp this k hk3)
    rw [← hf, hb]; simp only [c3MulCRat, actC3, matMulC3, c3Scale, c3Zero, CRat.mul, CRat.zero]; apply c3_eq_of_parts; all_goals grind

private theorem affine_a2_equiv_eq_lincomb (w : KVec → C3)
    (hEq : ∀ g : Fin 24, ∀ k : KVec,
      affineActField g w k = c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (w k))
    (hReal : ∀ q, w (kNeg q) = (w q).conj)
    (hDiv : ∀ q ∈ shell123Modes, kDotC3 q (w q) = CRat.zero) :
    ∀ k ∈ shell123Modes,
      w k = c3Add (c3Add (c3Scale (w (1, 0, 0)).z.re (a2AffBasis0 k))
                         (c3Scale (w (1, 1, 0)).y.re (a2AffBasis1 k)))
                  (c3Scale (w (1, 1, 0)).z.im (a2AffBasis2 k)) := by
  have hlin_int : ∀ (g : Fin 24) (k : KVec) (b : KVec → C3I),
      c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g (c3IToC3 (b (actK (inv24 g) k)))) =
      c3IToC3 (c3IMul (powIInt (-(dot3 k (o24Shift g)))) (matMulC3I (o24Mat g) (b (actK (inv24 g) k)))) := by
    intro g k b; rw [powI_eq_powIInt_p37]
    simp only [c3MulCRat, actC3, matMulC3, c3IToC3, c3IMul, matMulC3I, ciMul, CRat.mul]
    apply c3_eq_of_parts <;> (simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul]; try grind)
  have hsc_i : ∀ (s : Int) (v : C3I), c3IToC3 (c3IMul (s, 0) v) = c3Scale (s : Rat) (c3IToC3 v) := by
    intro s v; simp only [c3IToC3, c3IMul, c3Scale, ciMul, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul]
    apply c3_eq_of_parts; all_goals grind
  have hsg : ∀ g : Fin 24,
      ((if o24Char ⟨1, by decide⟩ (classOf24 g) == 1 then (1 : Int) else -1) : Rat) =
      o24Char ⟨1, by decide⟩ (classOf24 g) := by
    intro g
    have : (allFin24.all fun x =>
        (((if o24Char ⟨1, by decide⟩ (classOf24 x) == 1 then (1 : Int) else -1) : Rat) ==
        o24Char ⟨1, by decide⟩ (classOf24 x))) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp this g (mem_allFin24_p37 g))
  have hbasis_act : ∀ g : Fin 24, ∀ k ∈ shell123Modes,
      affineActField g a2AffBasis0 k = c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (a2AffBasis0 k) ∧
      affineActField g a2AffBasis1 k = c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (a2AffBasis1 k) ∧
      affineActField g a2AffBasis2 k = c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (a2AffBasis2 k) := by
    intro g k hk
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp a2AffBasis_inv_check g (mem_allFin24_p37 g)) k hk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    have hg' : ((if o24Char ⟨1, by decide⟩ (classOf24 g) = 1 then (1 : Int) else -1 : Int) : Rat) =
        o24Char ⟨1, by decide⟩ (classOf24 g) := by
      have h := hsg g
      by_cases h1 : o24Char ⟨1, by decide⟩ (classOf24 g) = 1
      · simp only [h1, ite_true, Rat.intCast_one]
      · simp only [h1, beq_iff_eq, ↓reduceIte] at h ⊢; exact h
    refine ⟨?_, ?_, ?_⟩
    · simp only [affineActField, actField, a2AffBasis0_eq_int]; rw [hlin_int, hchk.1.1, hsc_i, hg']
    · simp only [affineActField, actField, a2AffBasis1_eq_int]; rw [hlin_int, hchk.1.2, hsc_i, hg']
    · simp only [affineActField, actField, a2AffBasis2_eq_int]; rw [hlin_int, hchk.2, hsc_i, hg']
  have hw100 : w (1, 0, 0) = c3Scale (w (1, 0, 0)).z.re (a2AffBasis0 (1, 0, 0)) := by
    have hd := hDiv (1, 0, 0) (by decide)
    have h1 := hEq ⟨1, by decide⟩ (1, 0, 0)
    have h7 := hEq ⟨7, by decide⟩ (1, 0, 0)
    have hr : w (-1, 0, 0) = (w (1, 0, 0)).conj := hReal (1, 0, 0)
    have h1r : (-dot3 (1, 0, 0) (o24Shift ⟨1, by decide⟩)) = -2 := by decide
    have h7r : (-dot3 (1, 0, 0) (o24Shift ⟨7, by decide⟩)) = -1 := by decide
    have h1k : actK (inv24 ⟨1, by decide⟩) (1, 0, 0) = (-1, 0, 0) := by decide
    have h7k : actK (inv24 ⟨7, by decide⟩) (1, 0, 0) = (1, 0, 0) := by decide
    have h1c : o24Char ⟨1, by decide⟩ (classOf24 ⟨1, by decide⟩) = 1 := by decide
    have h7c : o24Char ⟨1, by decide⟩ (classOf24 ⟨7, by decide⟩) = -1 := by decide
    unfold affineActField actField at h1 h7
    rw [h1r, h1k, powI_eval_m2, hr, h1c] at h1
    rw [h7r, h7k, powI_eval_m1, h7c] at h7
    simp only [c3MulCRat, actC3, o24_eval_1.1, o24_eval_7.1, matMulC3, C3.conj, CRat.conj, CRat.mul, c3Scale] at h1 h7
    simp only [kDotC3, CRat.add, CRat.mul, CRat.zero] at hd
    have dr := congrArg CRat.re hd; have di := congrArg CRat.im hd
    have a3 := congrArg (fun c : C3 => c.y.re) h1
    have a6 := congrArg (fun c : C3 => c.z.im) h1
    have b4 := congrArg (fun c : C3 => c.y.im) h7
    apply c3_eq_of_parts <;> (simp only [c3Scale, a2AffBasis0, Rat.intCast_one, Rat.intCast_zero] at dr di a3 a6 b4 ⊢; grind)
  have hw110 : w (1, 1, 0) =
      c3Add (c3Scale (w (1, 1, 0)).y.re (a2AffBasis1 (1, 1, 0)))
            (c3Scale (w (1, 1, 0)).z.im (a2AffBasis2 (1, 1, 0))) := by
    have hd := hDiv (1, 1, 0) (by decide)
    have h0 := hEq ⟨0, by decide⟩ (1, 1, 0)
    have h11 := hEq ⟨11, by decide⟩ (1, 1, 0)
    have hr : w (-1, -1, 0) = (w (1, 1, 0)).conj := hReal (1, 1, 0)
    have h0r : (-dot3 (1, 1, 0) (o24Shift ⟨0, by decide⟩)) = -2 := by decide
    have h11r : (-dot3 (1, 1, 0) (o24Shift ⟨11, by decide⟩)) = -4 := by decide
    have h0k : actK (inv24 ⟨0, by decide⟩) (1, 1, 0) = (-1, -1, 0) := by decide
    have h11k : actK (inv24 ⟨11, by decide⟩) (1, 1, 0) = (1, 1, 0) := by decide
    have h0c : o24Char ⟨1, by decide⟩ (classOf24 ⟨0, by decide⟩) = 1 := by decide
    have h11c : o24Char ⟨1, by decide⟩ (classOf24 ⟨11, by decide⟩) = -1 := by decide
    unfold affineActField actField at h0 h11
    rw [h0r, h0k, powI_eval_m2, hr, h0c] at h0
    rw [h11r, h11k, powI_eval_m4, h11c] at h11
    simp only [c3MulCRat, actC3, o24_eval_0.1, o24_eval_11.1, matMulC3, C3.conj, CRat.conj, CRat.mul, c3Scale] at h0 h11
    simp only [kDotC3, CRat.add, CRat.mul, CRat.zero] at hd
    have dr := congrArg CRat.re hd; have di := congrArg CRat.im hd
    have a1 := congrArg (fun c : C3 => c.x.re) h0; have a2 := congrArg (fun c : C3 => c.x.im) h0
    have a3 := congrArg (fun c : C3 => c.y.re) h0; have a4 := congrArg (fun c : C3 => c.y.im) h0
    have a5 := congrArg (fun c : C3 => c.z.re) h0; have a6 := congrArg (fun c : C3 => c.z.im) h0
    have b1 := congrArg (fun c : C3 => c.x.re) h11; have b2 := congrArg (fun c : C3 => c.x.im) h11
    have b3 := congrArg (fun c : C3 => c.y.re) h11; have b4 := congrArg (fun c : C3 => c.y.im) h11
    have b5 := congrArg (fun c : C3 => c.z.re) h11; have b6 := congrArg (fun c : C3 => c.z.im) h11
    apply c3_eq_of_parts <;> (simp only [c3Add, c3Scale, a2AffBasis1, a2AffBasis2, CRat.add, Rat.intCast_one, Rat.intCast_zero] at *; grind)
  have hw111 : w (1, 1, 1) = c3Zero := by
    have hd := hDiv (1, 1, 1) (by decide)
    have h15 := hEq ⟨15, by decide⟩ (1, 1, 1)
    have h19 := hEq ⟨19, by decide⟩ (1, 1, 1)
    have h15r : (-dot3 (1, 1, 1) (o24Shift ⟨15, by decide⟩)) = 0 := by decide
    have h19r : (-dot3 (1, 1, 1) (o24Shift ⟨19, by decide⟩)) = 0 := by decide
    have h15k : actK (inv24 ⟨15, by decide⟩) (1, 1, 1) = (1, 1, 1) := by decide
    have h19k : actK (inv24 ⟨19, by decide⟩) (1, 1, 1) = (1, 1, 1) := by decide
    have h15c : o24Char ⟨1, by decide⟩ (classOf24 ⟨15, by decide⟩) = 1 := by decide
    have h19c : o24Char ⟨1, by decide⟩ (classOf24 ⟨19, by decide⟩) = 1 := by decide
    unfold affineActField actField at h15 h19
    rw [h15r, h15k, powI_eval_0, h15c] at h15
    rw [h19r, h19k, powI_eval_0, h19c] at h19
    simp only [c3MulCRat, actC3, o24_eval_15.1, o24_eval_19.1, matMulC3, CRat.mul, c3Scale] at h15 h19
    simp only [kDotC3, CRat.add, CRat.mul, CRat.zero] at hd
    have dr := congrArg CRat.re hd; have di := congrArg CRat.im hd
    have a1 := congrArg (fun c : C3 => c.x.re) h15; have a2 := congrArg (fun c : C3 => c.x.im) h15
    have a3 := congrArg (fun c : C3 => c.y.re) h15; have a4 := congrArg (fun c : C3 => c.y.im) h15
    have a5 := congrArg (fun c : C3 => c.z.re) h15; have a6 := congrArg (fun c : C3 => c.z.im) h15
    have b1 := congrArg (fun c : C3 => c.x.re) h19; have b2 := congrArg (fun c : C3 => c.x.im) h19
    have b3 := congrArg (fun c : C3 => c.y.re) h19; have b4 := congrArg (fun c : C3 => c.y.im) h19
    have b5 := congrArg (fun c : C3 => c.z.re) h19; have b6 := congrArg (fun c : C3 => c.z.im) h19
    apply c3_eq_of_parts <;> (simp only [c3Zero, CRat.zero, Rat.intCast_one, Rat.intCast_zero] at *; grind)
  have hsq_ch : ∀ g : Fin 24, o24Char ⟨1, by decide⟩ (classOf24 g) * o24Char ⟨1, by decide⟩ (classOf24 g) = 1 := by
    intro g
    have hm : (allFin24.all fun a =>
        o24ChiClass (irrepOfFin ⟨1, by decide⟩) (classOf24 a).val *
        o24ChiClass (irrepOfFin ⟨1, by decide⟩) (classOf24 a).val == 1) = true := by decide
    simp only [o24Char, ← Rat.intCast_mul]
    rw [beq_iff_eq.mp (List.all_eq_true.mp hm g (mem_allFin24_p37 g))]; rfl
  have hscale_cancel : ∀ (g : Fin 24) (v : C3),
      c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) v) = v := by
    intro g v; have hs := hsq_ch g
    simp only [c3Scale]; apply c3_eq_of_parts <;> (rw [show ∀ a b : Rat, a * (a * b) = (a * a) * b from fun _ _ => by grind, hs]; grind)
  have hsc_comm : ∀ (a b : Rat) (v : C3), c3Scale a (c3Scale b v) = c3Scale b (c3Scale a v) := fun a b v => by
    simp only [c3Scale]; apply c3_eq_of_parts; all_goals grind
  have hsc_add : ∀ (a : Rat) (v1 v2 : C3), c3Scale a (c3Add v1 v2) = c3Add (c3Scale a v1) (c3Scale a v2) := fun a v1 v2 => by
    simp only [c3Scale, c3Add, CRat.add]; apply c3_eq_of_parts; all_goals grind
  intro k hk
  simp only [shell123Modes, List.mem_append] at hk
  rcases hk with (hk1 | hk2) | hk3
  · have horb : ∃ g ∈ allFin24, actK (inv24 g) k = (1, 0, 0) := by
      have hall : (shell1Modes.all fun q => allFin24.any fun g => actK (inv24 g) q == (1, 0, 0)) = true := by decide
      have hany := List.any_eq_true.mp (List.all_eq_true.mp hall k hk1)
      rcases hany with ⟨g, hgmem, hgeq⟩
      exact ⟨g, hgmem, beq_iff_eq.mp hgeq⟩
    rcases horb with ⟨g, _, hg⟩
    have h1 : w k = c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (affineActField g w k) := by
      rw [hEq g k, hscale_cancel]
    have hb0 := (hbasis_act g k (by simp [shell123Modes, hk1])).1
    have hb1z : a2AffBasis1 k = c3Zero := by
      have : (shell1Modes.all fun q => a2AffBasis1 q == c3Zero) = true := by decide
      exact beq_iff_eq.mp (List.all_eq_true.mp this k hk1)
    have hb2z : a2AffBasis2 k = c3Zero := by
      have : (shell1Modes.all fun q => a2AffBasis2 q == c3Zero) = true := by decide
      exact beq_iff_eq.mp (List.all_eq_true.mp this k hk1)
    rw [hb1z, hb2z]
    have hcomm : c3MulCRat (powI (-(dot3 k (o24Shift g))))
        (actC3 g (c3Scale (w (1, 0, 0)).z.re (a2AffBasis0 (1, 0, 0)))) =
        c3Scale (w (1, 0, 0)).z.re (affineActField g a2AffBasis0 k) := by
      simp only [affineActField, actField, hg]
      simp only [c3MulCRat, actC3, matMulC3, c3Scale, CRat.mul]; congr 1 <;> congr 1 <;> grind
    have hwk : w k = c3Scale (w (1, 0, 0)).z.re (a2AffBasis0 k) := calc
      w k = c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (affineActField g w k) := h1
      _ = c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g (w (1, 0, 0)))) := by
          unfold affineActField actField; rw [hg]
      _ = c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g (c3Scale (w (1, 0, 0)).z.re (a2AffBasis0 (1, 0, 0))))) :=
          congrArg (fun v => c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g v))) hw100
      _ = c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (c3Scale (w (1, 0, 0)).z.re (affineActField g a2AffBasis0 k)) := by rw [hcomm]
      _ = c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (c3Scale (w (1, 0, 0)).z.re (c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (a2AffBasis0 k))) := by rw [hb0]
      _ = c3Scale (w (1, 0, 0)).z.re (a2AffBasis0 k) := by rw [hsc_comm, hscale_cancel]
    rw [hwk]
    simp only [c3Add, c3Scale, c3Zero, CRat.add, CRat.zero]
    apply c3_eq_of_parts <;> grind
  · have horb : ∃ g ∈ allFin24, actK (inv24 g) k = (1, 1, 0) := by
      have hall : (shell2Modes.all fun q => allFin24.any fun g => actK (inv24 g) q == (1, 1, 0)) = true := by decide
      have hany := List.any_eq_true.mp (List.all_eq_true.mp hall k hk2)
      rcases hany with ⟨g, hgmem, hgeq⟩
      exact ⟨g, hgmem, beq_iff_eq.mp hgeq⟩
    rcases horb with ⟨g, _, hg⟩
    have h1 : w k = c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (affineActField g w k) := by
      rw [hEq g k, hscale_cancel]
    have hb := hbasis_act g k (by simp [shell123Modes, hk2])
    have hb0z : a2AffBasis0 k = c3Zero := by
      have : (shell2Modes.all fun q => a2AffBasis0 q == c3Zero) = true := by decide
      exact beq_iff_eq.mp (List.all_eq_true.mp this k hk2)
    rw [hb0z]
    have hlin : c3MulCRat (powI (-(dot3 k (o24Shift g))))
        (actC3 g (c3Add (c3Scale (w (1, 1, 0)).y.re (a2AffBasis1 (1, 1, 0)))
                        (c3Scale (w (1, 1, 0)).z.im (a2AffBasis2 (1, 1, 0))))) =
        c3Add (c3Scale (w (1, 1, 0)).y.re (affineActField g a2AffBasis1 k))
              (c3Scale (w (1, 1, 0)).z.im (affineActField g a2AffBasis2 k)) := by
      simp only [affineActField, actField, hg]
      simp only [c3MulCRat, actC3, matMulC3, c3Add, c3Scale, CRat.mul, CRat.add]; congr 1 <;> congr 1 <;> grind
    have hwk : w k = c3Add (c3Scale (w (1, 1, 0)).y.re (a2AffBasis1 k))
                           (c3Scale (w (1, 1, 0)).z.im (a2AffBasis2 k)) := calc
      w k = c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (affineActField g w k) := h1
      _ = c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g (w (1, 1, 0)))) := by
          unfold affineActField actField; rw [hg]
      _ = c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g (c3Add (c3Scale (w (1, 1, 0)).y.re (a2AffBasis1 (1, 1, 0))) (c3Scale (w (1, 1, 0)).z.im (a2AffBasis2 (1, 1, 0)))))) :=
          congrArg (fun v => c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (c3MulCRat (powI (-(dot3 k (o24Shift g)))) (actC3 g v))) hw110
      _ = c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (c3Add (c3Scale (w (1, 1, 0)).y.re (affineActField g a2AffBasis1 k)) (c3Scale (w (1, 1, 0)).z.im (affineActField g a2AffBasis2 k))) := by rw [hlin]
      _ = c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (c3Add (c3Scale (w (1, 1, 0)).y.re (c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (a2AffBasis1 k))) (c3Scale (w (1, 1, 0)).z.im (c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (a2AffBasis2 k)))) := by rw [hb.2.1, hb.2.2]
      _ = c3Add (c3Scale (w (1, 1, 0)).y.re (a2AffBasis1 k)) (c3Scale (w (1, 1, 0)).z.im (a2AffBasis2 k)) := by
          rw [hsc_add, hsc_comm _ (w (1, 1, 0)).y.re, hsc_comm _ (w (1, 1, 0)).z.im, hscale_cancel, hscale_cancel]
    rw [hwk]
    simp only [c3Add, c3Scale, c3Zero, CRat.add, CRat.zero]
    apply c3_eq_of_parts <;> grind
  · have horb : ∃ g ∈ allFin24, actK (inv24 g) k = (1, 1, 1) := by
      have hall : (shell3Modes.all fun q => allFin24.any fun g => actK (inv24 g) q == (1, 1, 1)) = true := by decide
      have hany := List.any_eq_true.mp (List.all_eq_true.mp hall k hk3)
      rcases hany with ⟨g, hgmem, hgeq⟩
      exact ⟨g, hgmem, beq_iff_eq.mp hgeq⟩
    rcases horb with ⟨g, _, hg⟩
    have h1 : w k = c3Scale (o24Char ⟨1, by decide⟩ (classOf24 g)) (affineActField g w k) := by
      rw [hEq g k, hscale_cancel]
    have hb0z : a2AffBasis0 k = c3Zero := by
      have : (shell3Modes.all fun q => a2AffBasis0 q == c3Zero) = true := by decide
      exact beq_iff_eq.mp (List.all_eq_true.mp this k hk3)
    have hb1z : a2AffBasis1 k = c3Zero := by
      have : (shell3Modes.all fun q => a2AffBasis1 q == c3Zero) = true := by decide
      exact beq_iff_eq.mp (List.all_eq_true.mp this k hk3)
    have hb2z : a2AffBasis2 k = c3Zero := by
      have : (shell3Modes.all fun q => a2AffBasis2 q == c3Zero) = true := by decide
      exact beq_iff_eq.mp (List.all_eq_true.mp this k hk3)
    rw [hb0z, hb1z, hb2z, h1]
    simp only [affineActField, actField, hg, hw111]
    simp only [c3MulCRat, actC3, matMulC3, c3Add, c3Scale, c3Zero, CRat.mul, CRat.add, CRat.zero]
    apply c3_eq_of_parts <;> grind

private theorem abcStrainQuad_shell1_only_zero (u : KVec → C3)
    (hSupp : ∀ k ∈ shell123Modes, k ∉ shell1Modes → u k = c3Zero) :
    M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u = 0 := by
  unfold M6Part36O24ConcreteABCProductionShell123.abcStrainQuad abcStrainBilin
  have hgen : ∀ (ks : List KVec), (∀ k ∈ ks, k ∈ shell123Modes) →
      ks.foldr (fun k acc =>
        shell1Modes.foldr (fun p acc2 =>
          if kSub k p ∈ shell123Modes then
            c3RealInner (u k) (cMatMulC3 (strainABCHat p) (u (kSub k p))) + acc2
          else acc2) acc) 0 = 0 := by
    intro ks hks; induction ks with
    | nil => simp
    | cons k ks' ih =>
      simp only [List.foldr_cons]
      have hk := hks k (by simp)
      rw [ih (fun x hx => hks x (by simp [hx]))]
      have hinner : ∀ (ps : List KVec), (∀ p ∈ ps, p ∈ shell1Modes) →
          ps.foldr (fun p acc2 =>
            if kSub k p ∈ shell123Modes then
              c3RealInner (u k) (cMatMulC3 (strainABCHat p) (u (kSub k p))) + acc2
            else acc2) 0 = 0 := by
        intro ps hps; induction ps with
        | nil => simp
        | cons p ps' ihp =>
          simp only [List.foldr_cons]
          have hp := hps p (by simp)
          rw [ihp (fun x hx => hps x (by simp [hx]))]
          by_cases hsub : kSub k p ∈ shell123Modes
          · simp only [hsub, ↓reduceIte]
            by_cases hk1 : k ∈ shell1Modes
            · have hnot1 : kSub k p ∉ shell1Modes := by
                have : (shell1Modes.all fun q => shell1Modes.all fun r => decide (kSub q r ∉ shell1Modes)) = true := by decide
                exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp this k hk1) p hp)
              rw [hSupp (kSub k p) hsub hnot1]
              simp [cMatMulC3, c3RealInner, c3Zero, CRat.mul, CRat.add, CRat.zero]; grind
            · rw [hSupp k hk hk1]
              simp [c3RealInner, c3Zero, CRat.zero]; grind
          · simp [hsub]
      exact hinner shell1Modes (fun _ hp => hp)
  exact hgen shell123Modes (fun _ hk => hk)

-- -----------------------------------------------------------------------------
-- 2C. Chunked 52D Basis & Sparse Integer Cholesky-DD Certificate (Q = 1000)
-- -----------------------------------------------------------------------------

private def basis52Meta (i : Nat) : KVec × KVec × Bool :=
  match i with
  | 0 => ((1, 0, 0), (0, 1, 0), false)
  | 1 => ((1, 0, 0), (0, 1, 0), true)
  | 2 => ((1, 0, 0), (0, 0, 1), false)
  | 3 => ((1, 0, 0), (0, 0, 1), true)
  | 4 => ((0, 1, 0), (1, 0, 0), false)
  | 5 => ((0, 1, 0), (1, 0, 0), true)
  | 6 => ((0, 1, 0), (0, 0, 1), false)
  | 7 => ((0, 1, 0), (0, 0, 1), true)
  | 8 => ((0, 0, 1), (1, 0, 0), false)
  | 9 => ((0, 0, 1), (1, 0, 0), true)
  | 10 => ((0, 0, 1), (0, -1, 0), false)
  | 11 => ((0, 0, 1), (0, -1, 0), true)
  | 12 => ((1, 1, 0), (-1, 1, 0), false)
  | 13 => ((1, 1, 0), (-1, 1, 0), true)
  | 14 => ((1, 1, 0), (0, 0, 1), false)
  | 15 => ((1, 1, 0), (0, 0, 1), true)
  | 16 => ((1, -1, 0), (1, 1, 0), false)
  | 17 => ((1, -1, 0), (1, 1, 0), true)
  | 18 => ((1, -1, 0), (0, 0, 1), false)
  | 19 => ((1, -1, 0), (0, 0, 1), true)
  | 20 => ((1, 0, 1), (0, 1, 0), false)
  | 21 => ((1, 0, 1), (0, 1, 0), true)
  | 22 => ((1, 0, 1), (-1, 0, 1), false)
  | 23 => ((1, 0, 1), (-1, 0, 1), true)
  | 24 => ((1, 0, -1), (0, 1, 0), false)
  | 25 => ((1, 0, -1), (0, 1, 0), true)
  | 26 => ((1, 0, -1), (1, 0, 1), false)
  | 27 => ((1, 0, -1), (1, 0, 1), true)
  | 28 => ((0, 1, 1), (1, 0, 0), false)
  | 29 => ((0, 1, 1), (1, 0, 0), true)
  | 30 => ((0, 1, 1), (0, -1, 1), false)
  | 31 => ((0, 1, 1), (0, -1, 1), true)
  | 32 => ((0, 1, -1), (1, 0, 0), false)
  | 33 => ((0, 1, -1), (1, 0, 0), true)
  | 34 => ((0, 1, -1), (0, 1, 1), false)
  | 35 => ((0, 1, -1), (0, 1, 1), true)
  | 36 => ((1, 1, 1), (-1, 1, 0), false)
  | 37 => ((1, 1, 1), (-1, 1, 0), true)
  | 38 => ((1, 1, 1), (-1, -1, 2), false)
  | 39 => ((1, 1, 1), (-1, -1, 2), true)
  | 40 => ((1, 1, -1), (-1, 1, 0), false)
  | 41 => ((1, 1, -1), (-1, 1, 0), true)
  | 42 => ((1, 1, -1), (1, 1, 2), false)
  | 43 => ((1, 1, -1), (1, 1, 2), true)
  | 44 => ((1, -1, 1), (1, 1, 0), false)
  | 45 => ((1, -1, 1), (1, 1, 0), true)
  | 46 => ((1, -1, 1), (-1, 1, 2), false)
  | 47 => ((1, -1, 1), (-1, 1, 2), true)
  | 48 => ((1, -1, -1), (1, 1, 0), false)
  | 49 => ((1, -1, -1), (1, 1, 0), true)
  | 50 => ((1, -1, -1), (1, -1, 2), false)
  | _ => ((1, -1, -1), (1, -1, 2), true)

private def dEntry52 (i : Nat) : Int :=
  match i with
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 8
  | 13 => 8
  | 14 => 4
  | 15 => 4
  | 16 => 8
  | 17 => 8
  | 18 => 4
  | 19 => 4
  | 20 => 4
  | 21 => 4
  | 22 => 8
  | 23 => 8
  | 24 => 4
  | 25 => 4
  | 26 => 8
  | 27 => 8
  | 28 => 4
  | 29 => 4
  | 30 => 8
  | 31 => 8
  | 32 => 4
  | 33 => 4
  | 34 => 8
  | 35 => 8
  | 36 => 12
  | 37 => 12
  | 38 => 36
  | 39 => 36
  | 40 => 12
  | 41 => 12
  | 42 => 36
  | 43 => 36
  | 44 => 12
  | 45 => 12
  | 46 => 36
  | 47 => 36
  | 48 => 12
  | 49 => 12
  | 50 => 36
  | _ => 36

private def s4Row0 : List (Nat × Int) := [(13, -2), (14, 2), (17, -2), (18, 2), (23, 2), (27, -2)]
private def s4Row1 : List (Nat × Int) := [(12, 2), (15, 2), (16, 2), (19, 2), (22, -2), (26, 2)]
private def s4Row2 : List (Nat × Int) := [(12, 2), (16, 2), (21, 2), (22, -2), (25, -2), (26, 2)]
private def s4Row3 : List (Nat × Int) := [(13, 2), (17, 2), (20, -2), (23, -2), (24, 2), (27, 2)]
private def s4Row4 : List (Nat × Int) := [(12, 2), (15, 2), (16, 2), (19, 2), (30, 2), (34, 2)]
private def s4Row5 : List (Nat × Int) := [(13, 2), (14, -2), (17, -2), (18, 2), (31, 2), (35, 2)]
private def s4Row6 : List (Nat × Int) := [(13, -2), (17, 2), (28, 2), (31, -2), (32, 2), (35, -2)]
private def s4Row7 : List (Nat × Int) := [(12, 2), (16, 2), (29, 2), (30, 2), (33, 2), (34, 2)]
private def s4Row8 : List (Nat × Int) := [(20, 2), (23, 2), (24, 2), (27, 2), (31, -2), (35, 2)]
private def s4Row9 : List (Nat × Int) := [(21, 2), (22, -2), (25, -2), (26, 2), (30, 2), (34, 2)]
private def s4Row10 : List (Nat × Int) := [(22, 2), (26, -2), (29, -2), (30, -2), (33, -2), (34, -2)]
private def s4Row11 : List (Nat × Int) := [(23, 2), (27, 2), (28, 2), (31, -2), (32, -2), (35, 2)]
private def s4Row12 : List (Nat × Int) := [(1, 2), (2, 2), (4, 2), (7, 2), (38, -4), (39, 4), (42, -4), (43, -4)]
private def s4Row13 : List (Nat × Int) := [(0, -2), (3, 2), (5, 2), (6, -2), (38, -4), (39, -4), (42, 4), (43, -4)]
private def s4Row14 : List (Nat × Int) := [(0, 2), (5, -2), (36, -2), (37, 2), (38, -2), (39, -2), (40, -2), (41, -2), (42, 2), (43, -2)]
private def s4Row15 : List (Nat × Int) := [(1, 2), (4, 2), (36, -2), (37, -2), (38, 2), (39, -2), (40, 2), (41, -2), (42, 2), (43, 2)]
private def s4Row16 : List (Nat × Int) := [(1, 2), (2, 2), (4, 2), (7, 2), (46, 4), (47, 4), (50, 4), (51, -4)]
private def s4Row17 : List (Nat × Int) := [(0, -2), (3, 2), (5, -2), (6, 2), (46, -4), (47, 4), (50, 4), (51, 4)]
private def s4Row18 : List (Nat × Int) := [(0, 2), (5, 2), (44, 2), (45, 2), (46, -2), (47, 2), (48, 2), (49, -2), (50, 2), (51, 2)]
private def s4Row19 : List (Nat × Int) := [(1, 2), (4, 2), (44, -2), (45, 2), (46, -2), (47, -2), (48, 2), (49, 2), (50, -2), (51, 2)]
private def s4Row20 : List (Nat × Int) := [(3, -2), (8, 2), (37, -2), (38, 4), (39, -2), (45, -2), (46, 4), (47, 2)]
private def s4Row21 : List (Nat × Int) := [(2, 2), (9, 2), (36, 2), (38, 2), (39, 4), (44, 2), (46, -2), (47, 4)]
private def s4Row22 : List (Nat × Int) := [(1, -2), (2, -2), (9, -2), (10, 2), (36, 2), (37, -2), (38, -2), (39, 2), (44, 2), (45, 2), (46, 2), (47, 2)]
private def s4Row23 : List (Nat × Int) := [(0, 2), (3, -2), (8, 2), (11, 2), (36, 2), (37, 2), (38, -2), (39, -2), (44, -2), (45, 2), (46, -2), (47, 2)]
private def s4Row24 : List (Nat × Int) := [(3, 2), (8, 2), (41, -2), (42, 4), (43, 2), (49, -2), (50, 4), (51, -2)]
private def s4Row25 : List (Nat × Int) := [(2, -2), (9, -2), (40, 2), (42, -2), (43, 4), (48, 2), (50, 2), (51, 4)]
private def s4Row26 : List (Nat × Int) := [(1, 2), (2, 2), (9, 2), (10, -2), (40, 2), (41, 2), (42, 2), (43, 2), (48, 2), (49, -2), (50, -2), (51, 2)]
private def s4Row27 : List (Nat × Int) := [(0, -2), (3, 2), (8, 2), (11, 2), (40, -2), (41, 2), (42, -2), (43, 2), (48, 2), (49, 2), (50, -2), (51, -2)]
private def s4Row28 : List (Nat × Int) := [(6, 2), (11, 2), (36, 2), (38, -2), (39, 4), (48, 2), (50, -2), (51, 4)]
private def s4Row29 : List (Nat × Int) := [(7, 2), (10, -2), (37, 2), (38, -4), (39, -2), (49, -2), (50, 4), (51, 2)]
private def s4Row30 : List (Nat × Int) := [(4, 2), (7, 2), (9, 2), (10, -2), (36, 2), (37, -2), (38, 2), (39, -2), (48, -2), (49, 2), (50, -2), (51, 2)]
private def s4Row31 : List (Nat × Int) := [(5, 2), (6, -2), (8, -2), (11, -2), (36, 2), (37, 2), (38, 2), (39, 2), (48, 2), (49, 2), (50, 2), (51, 2)]
private def s4Row32 : List (Nat × Int) := [(6, 2), (11, -2), (40, 2), (42, 2), (43, 4), (44, 2), (46, 2), (47, 4)]
private def s4Row33 : List (Nat × Int) := [(7, 2), (10, -2), (41, 2), (42, -4), (43, 2), (45, -2), (46, 4), (47, -2)]
private def s4Row34 : List (Nat × Int) := [(4, 2), (7, 2), (9, 2), (10, -2), (40, -2), (41, -2), (42, 2), (43, 2), (44, 2), (45, 2), (46, -2), (47, -2)]
private def s4Row35 : List (Nat × Int) := [(5, 2), (6, -2), (8, 2), (11, 2), (40, 2), (41, -2), (42, -2), (43, 2), (44, 2), (45, -2), (46, -2), (47, 2)]
private def s4Row36 : List (Nat × Int) := [(14, -2), (15, -2), (21, 2), (22, 2), (23, 2), (28, 2), (30, 2), (31, 2)]
private def s4Row37 : List (Nat × Int) := [(14, 2), (15, -2), (20, -2), (22, -2), (23, 2), (29, 2), (30, -2), (31, 2)]
private def s4Row38 : List (Nat × Int) := [(12, -4), (13, -4), (14, -2), (15, 2), (20, 4), (21, 2), (22, -2), (23, -2), (28, -2), (29, -4), (30, 2), (31, 2)]
private def s4Row39 : List (Nat × Int) := [(12, 4), (13, -4), (14, -2), (15, -2), (20, -2), (21, 4), (22, 2), (23, -2), (28, 4), (29, -2), (30, -2), (31, 2)]
private def s4Row40 : List (Nat × Int) := [(14, -2), (15, 2), (25, 2), (26, 2), (27, -2), (32, 2), (34, -2), (35, 2)]
private def s4Row41 : List (Nat × Int) := [(14, -2), (15, -2), (24, -2), (26, 2), (27, 2), (33, 2), (34, -2), (35, -2)]
private def s4Row42 : List (Nat × Int) := [(12, -4), (13, 4), (14, 2), (15, 2), (24, 4), (25, -2), (26, 2), (27, -2), (32, 2), (33, -4), (34, 2), (35, -2)]
private def s4Row43 : List (Nat × Int) := [(12, -4), (13, -4), (14, -2), (15, 2), (24, 2), (25, 4), (26, 2), (27, 2), (32, 4), (33, 2), (34, 2), (35, 2)]
private def s4Row44 : List (Nat × Int) := [(18, 2), (19, -2), (21, 2), (22, 2), (23, -2), (32, 2), (34, 2), (35, 2)]
private def s4Row45 : List (Nat × Int) := [(18, 2), (19, 2), (20, -2), (22, 2), (23, 2), (33, -2), (34, 2), (35, -2)]
private def s4Row46 : List (Nat × Int) := [(16, 4), (17, -4), (18, -2), (19, -2), (20, 4), (21, -2), (22, 2), (23, -2), (32, 2), (33, 4), (34, -2), (35, -2)]
private def s4Row47 : List (Nat × Int) := [(16, 4), (17, 4), (18, 2), (19, -2), (20, 2), (21, 4), (22, 2), (23, 2), (32, 4), (33, -2), (34, -2), (35, 2)]
private def s4Row48 : List (Nat × Int) := [(18, 2), (19, 2), (25, 2), (26, 2), (27, 2), (28, 2), (30, -2), (31, 2)]
private def s4Row49 : List (Nat × Int) := [(18, -2), (19, 2), (24, -2), (26, -2), (27, 2), (29, -2), (30, 2), (31, 2)]
private def s4Row50 : List (Nat × Int) := [(16, 4), (17, 4), (18, 2), (19, -2), (24, 4), (25, 2), (26, -2), (27, -2), (28, -2), (29, 4), (30, -2), (31, 2)]
private def s4Row51 : List (Nat × Int) := [(16, -4), (17, 4), (18, 2), (19, 2), (24, -2), (25, 4), (26, 2), (27, -2), (28, 4), (29, 2), (30, 2), (31, 2)]
private def s4Row52 (i : Nat) : List (Nat × Int) :=
  match i with
  | 0 => s4Row0
  | 1 => s4Row1
  | 2 => s4Row2
  | 3 => s4Row3
  | 4 => s4Row4
  | 5 => s4Row5
  | 6 => s4Row6
  | 7 => s4Row7
  | 8 => s4Row8
  | 9 => s4Row9
  | 10 => s4Row10
  | 11 => s4Row11
  | 12 => s4Row12
  | 13 => s4Row13
  | 14 => s4Row14
  | 15 => s4Row15
  | 16 => s4Row16
  | 17 => s4Row17
  | 18 => s4Row18
  | 19 => s4Row19
  | 20 => s4Row20
  | 21 => s4Row21
  | 22 => s4Row22
  | 23 => s4Row23
  | 24 => s4Row24
  | 25 => s4Row25
  | 26 => s4Row26
  | 27 => s4Row27
  | 28 => s4Row28
  | 29 => s4Row29
  | 30 => s4Row30
  | 31 => s4Row31
  | 32 => s4Row32
  | 33 => s4Row33
  | 34 => s4Row34
  | 35 => s4Row35
  | 36 => s4Row36
  | 37 => s4Row37
  | 38 => s4Row38
  | 39 => s4Row39
  | 40 => s4Row40
  | 41 => s4Row41
  | 42 => s4Row42
  | 43 => s4Row43
  | 44 => s4Row44
  | 45 => s4Row45
  | 46 => s4Row46
  | 47 => s4Row47
  | 48 => s4Row48
  | 49 => s4Row49
  | 50 => s4Row50
  | _ => s4Row51

private def lRow0 : List (Nat × Int) := [(0, 70002)]
private def lRow1 : List (Nat × Int) := [(1, 70002)]
private def lRow2 : List (Nat × Int) := [(2, 70002)]
private def lRow3 : List (Nat × Int) := [(3, 70002)]
private def lRow4 : List (Nat × Int) := [(4, 70002)]
private def lRow5 : List (Nat × Int) := [(5, 70002)]
private def lRow6 : List (Nat × Int) := [(6, 70002)]
private def lRow7 : List (Nat × Int) := [(7, 70002)]
private def lRow8 : List (Nat × Int) := [(8, 70002)]
private def lRow9 : List (Nat × Int) := [(9, 70002)]
private def lRow10 : List (Nat × Int) := [(10, 70002)]
private def lRow11 : List (Nat × Int) := [(11, 70002)]
private def lRow12 : List (Nat × Int) := [(1, -28571), (2, -28571), (4, -28571), (7, -28571), (12, 127856)]
private def lRow13 : List (Nat × Int) := [(0, 28571), (3, -28571), (5, -28571), (6, 28571), (13, 127856)]
private def lRow14 : List (Nat × Int) := [(0, -28571), (5, 28571), (13, 12769), (14, 89491)]
private def lRow15 : List (Nat × Int) := [(1, -28571), (4, -28571), (12, -12769), (15, 89491)]
private def lRow16 : List (Nat × Int) := [(1, -28571), (2, -28571), (4, -28571), (7, -28571), (12, -25538), (15, -21887), (16, 123353)]
private def lRow17 : List (Nat × Int) := [(0, 28571), (3, -28571), (5, 28571), (6, -28571), (17, 127856)]
private def lRow18 : List (Nat × Int) := [(0, -28571), (5, -28571), (17, 12769), (18, 89491)]
private def lRow19 : List (Nat × Int) := [(1, -28571), (4, -28571), (12, -12769), (15, -20065), (16, -19439), (19, 85019)]
private def lRow20 : List (Nat × Int) := [(3, 28571), (8, -28571), (13, 6384), (14, -911), (17, 6384), (18, -911), (20, 89936)]
private def lRow21 : List (Nat × Int) := [(2, -28571), (9, -28571), (12, -6384), (15, -911), (16, -8101), (19, -3026), (21, 89751)]
private def lRow22 : List (Nat × Int) := [(1, 28571), (2, 28571), (9, 28571), (10, -28571), (12, 12769), (15, 10943), (16, 17820), (19, 18176), (21, 21431), (22, 122299)]
private def lRow23 : List (Nat × Int) := [(0, -28571), (3, 28571), (8, -28571), (11, -28571), (13, 12769), (14, -10943), (17, 12769), (18, -10943), (20, -20187), (23, 123992)]
private def lRow24 : List (Nat × Int) := [(3, -28571), (8, -28571), (13, -6384), (14, 911), (17, -6384), (18, 911), (20, 925), (23, 1626), (24, 89917)]
private def lRow25 : List (Nat × Int) := [(2, 28571), (9, 28571), (12, 6384), (15, 911), (16, 8101), (19, 3026), (21, 19487), (22, -19142), (25, 85494)]
private def lRow26 : List (Nat × Int) := [(1, -28571), (2, -28571), (9, -28571), (10, 28571), (12, -12769), (15, -10943), (16, -17820), (19, -18176), (21, -21431), (22, 38064), (25, 35905), (26, 110540)]
private def lRow27 : List (Nat × Int) := [(0, 28571), (3, -28571), (8, -28571), (11, -28571), (13, -12769), (14, 10943), (17, -12769), (18, 10943), (20, 2035), (23, 4893), (24, -20301), (27, 123860)]
private def lRow28 : List (Nat × Int) := [(6, -28571), (11, -28571), (13, 6384), (14, -911), (17, -6384), (18, 911), (23, -6583), (24, 119), (27, -6311), (28, 89472)]
private def lRow29 : List (Nat × Int) := [(7, -28571), (10, 28571), (12, -6384), (15, -911), (16, -8101), (19, -3026), (21, -1297), (22, 9280), (25, 3734), (26, -14676), (29, 87967)]
private def lRow30 : List (Nat × Int) := [(4, -28571), (7, -28571), (9, -28571), (10, 28571), (12, -12769), (15, -10943), (16, -17820), (19, -18176), (21, -12336), (22, 23121), (25, 20938), (26, -40343), (29, -32106), (30, 107856)]
private def lRow31 : List (Nat × Int) := [(5, -28571), (6, 28571), (8, 28571), (11, 28571), (13, -12769), (14, 10943), (17, 12769), (18, -10943), (20, 9076), (23, 14645), (24, 8720), (27, 13882), (28, 22337), (31, 121313)]
private def lRow32 : List (Nat × Int) := [(6, -28571), (11, 28571), (13, 6384), (14, -911), (17, -6384), (18, 911), (23, 6583), (24, -119), (27, 6311), (32, 89472)]
private def lRow33 : List (Nat × Int) := [(7, -28571), (10, 28571), (12, -6384), (15, -911), (16, -8101), (19, -3026), (21, -1297), (22, 9280), (25, 3734), (26, -14676), (29, -23487), (30, -33177), (33, 78012)]
private def lRow34 : List (Nat × Int) := [(4, -28571), (7, -28571), (9, -28571), (10, 28571), (12, -12769), (15, -10943), (16, -17820), (19, -18176), (21, -12336), (22, 23121), (25, 20938), (26, -40343), (29, -32106), (30, -73982), (33, -77332), (34, 13386)]
private def lRow35 : List (Nat × Int) := [(5, -28571), (6, 28571), (8, -28571), (11, -28571), (13, -12769), (14, 10943), (17, 12769), (18, -10943), (20, -9076), (23, -14645), (24, -8720), (27, -13882), (32, 22337), (35, 121313)]
private def lRow36 : List (Nat × Int) := [(14, 22349), (15, 22349), (16, 3965), (19, 6181), (20, 226), (21, -21491), (22, -16084), (23, -14121), (24, 27), (25, 465), (26, 5089), (27, -1416), (28, -23265), (29, 3018), (30, -10877), (31, -12371), (32, 1366), (33, -313), (34, -157), (35, -4115), (36, 163030)]
private def lRow37 : List (Nat × Int) := [(14, -22349), (15, 22349), (16, 3965), (19, 6181), (20, 22012), (21, 793), (22, 12718), (23, -14519), (24, 263), (25, 1834), (26, -953), (27, 2230), (28, -1139), (29, -23494), (30, 12166), (31, -14429), (32, 684), (33, -2754), (34, -52), (35, 2058), (36, -186), (37, 163029)]
private def lRow38 : List (Nat × Int) := [(12, 31285), (13, 31285), (14, 17885), (15, -17885), (16, 3304), (19, 1233), (20, -46516), (21, -19900), (22, 17510), (23, 6913), (24, 2394), (25, 5954), (26, -9243), (27, 2528), (28, 20987), (29, 43969), (30, -13455), (31, -16487), (32, -2734), (33, 5820), (34, 262), (35, -1), (37, 16381), (38, 281913)]
private def lRow39 : List (Nat × Int) := [(12, -31285), (13, 31285), (14, 17885), (15, 17885), (16, -3304), (19, -1233), (20, 20198), (21, -46951), (22, -5795), (23, 17775), (24, 1511), (25, 11907), (26, -13553), (27, 859), (28, -45390), (29, 17457), (30, 9588), (31, -10313), (32, -3417), (33, 3380), (34, 367), (35, 6173), (36, -16381), (37, -19), (38, -321), (39, 281913)]
private def lRow40 : List (Nat × Int) := [(14, 22349), (15, -22349), (16, -3965), (19, -6181), (20, 226), (21, -793), (22, 3635), (23, 2009), (24, -265), (25, -21566), (26, -16362), (27, 14046), (28, 1366), (29, -3018), (30, -7666), (31, -4115), (32, -23265), (33, -7573), (34, 1522), (35, -12371), (36, 750), (37, 6192), (38, -3929), (39, 443), (40, 162862)]
private def lRow41 : List (Nat × Int) := [(14, 22349), (15, 22349), (16, 3965), (19, 6181), (20, 226), (21, 793), (22, -3635), (23, 2009), (24, 21978), (25, -1827), (26, -12226), (27, -14603), (28, -684), (29, -758), (30, 391), (31, -2058), (32, 1139), (33, -26554), (34, 1313), (35, 14429), (36, -6191), (37, -757), (38, 448), (39, -3928), (40, 265), (41, 162862)]
private def lRow42 : List (Nat × Int) := [(12, 31285), (13, -31285), (14, -17885), (15, -17885), (16, 3304), (19, 1233), (20, 2040), (21, 2384), (22, -2748), (23, 1975), (24, -46583), (25, 19732), (26, -20515), (27, 6756), (28, 2734), (29, -1503), (30, -8447), (31, 1), (32, -20987), (33, 45534), (34, -1103), (35, 16487), (36, 6171), (37, 706), (38, -1727), (39, 7754), (40, -118), (41, 16828), (42, 281707)]
private def lRow43 : List (Nat × Int) := [(12, 31285), (13, 31285), (14, 17885), (15, -17885), (16, 3304), (19, 1233), (20, -2040), (21, 2384), (22, -2748), (23, -1975), (24, -20146), (25, -50448), (26, 2281), (27, -17693), (28, -3417), (29, 5279), (30, 15723), (31, 6173), (32, -45390), (33, -11408), (34, -1732), (35, -10313), (36, 698), (37, 6172), (38, -7756), (39, 1718), (40, -16828), (41, 145), (42, 181), (43, 281707)]
private def lRow44 : List (Nat × Int) := [(18, -22349), (19, 23524), (20, -226), (21, -21491), (22, -16084), (23, 14121), (24, -27), (25, 465), (26, 5089), (27, 1416), (28, 1366), (29, 3018), (30, 7666), (31, -4115), (32, -23265), (33, 7573), (34, -1522), (35, -12371), (36, -4002), (37, 1646), (38, -1784), (39, -5173), (40, -2245), (41, 1391), (42, -1751), (43, -4311), (44, 162792)]
private def lRow45 : List (Nat × Int) := [(18, -22349), (19, -23524), (20, 22012), (21, -793), (22, -12718), (23, -14519), (24, 263), (25, -1834), (26, 953), (27, 2230), (28, -684), (29, 758), (30, -391), (31, -2058), (32, 1139), (33, 26554), (34, -1313), (35, 14429), (36, -1650), (37, -2171), (38, 4257), (39, -1972), (40, 1850), (41, 3871), (42, -5050), (43, 1982), (44, 142), (45, 162792)]
private def lRow46 : List (Nat × Int) := [(16, -32427), (17, 31285), (18, 17885), (19, 16110), (20, -46516), (21, 19900), (22, -17510), (23, 6913), (24, 2394), (25, -5954), (26, 9243), (27, 2528), (28, 2734), (29, 1503), (30, 8447), (31, 1), (32, -20987), (33, -45534), (34, 1103), (35, 16487), (36, 2919), (37, 7146), (38, -4371), (39, 6371), (40, -3664), (41, -8232), (42, 6961), (43, -6753), (44, 70), (45, 17257), (46, 281338)]
private def lRow47 : List (Nat × Int) := [(16, -32427), (17, -31285), (18, -17885), (19, 16110), (20, -20198), (21, -46951), (22, -5795), (23, -17775), (24, -1511), (25, 11907), (26, -13553), (27, -859), (28, -3417), (29, -5279), (30, -15723), (31, 6173), (32, -45390), (33, 11408), (34, 1732), (35, -10313), (36, -8539), (37, 3243), (38, -6394), (39, -7253), (40, -7368), (41, 2467), (42, -6022), (43, -4578), (44, -17257), (45, -55), (46, 417), (47, 281338)]
private def lRow48 : List (Nat × Int) := [(18, -22349), (19, -23524), (20, -226), (21, -793), (22, 3635), (23, -2009), (24, 265), (25, -21566), (26, -16362), (27, -14046), (28, -23265), (29, -3018), (30, 10877), (31, -12371), (32, 1366), (33, 313), (34, 157), (35, -4115), (36, -2169), (37, -1653), (38, 1977), (39, -4254), (40, -3874), (41, -1844), (42, 1979), (43, -5052), (44, 450), (45, -6137), (46, 3869), (47, 189), (48, 162630)]
private def lRow49 : List (Nat × Int) := [(18, 22349), (19, -23524), (20, 226), (21, -793), (22, 3635), (23, 2009), (24, 21978), (25, 1827), (26, 12226), (27, -14603), (28, -1139), (29, 23494), (30, -12166), (31, -14429), (32, 684), (33, 2754), (34, 52), (35, 2058), (36, -1650), (37, 4000), (38, -5171), (39, -1789), (40, 1387), (41, -2247), (42, 4312), (43, 1748), (44, 6136), (45, -456), (46, 194), (47, 3869), (48, -185), (49, 162630)]
private def lRow50 : List (Nat × Int) := [(16, -32427), (17, -31285), (18, -17885), (19, 16110), (20, 2040), (21, -2384), (22, 2748), (23, 1975), (24, -46583), (25, -19732), (26, 20515), (27, 6756), (28, 20987), (29, -43969), (30, 13455), (31, -16487), (32, -2734), (33, -5820), (34, -262), (35, -1), (36, 3252), (37, -8536), (38, 7246), (39, 6403), (40, -2455), (41, 7372), (42, -4582), (43, -6019), (44, -6037), (45, 296), (46, -1403), (47, -7578), (49, 17685), (50, 281141)]
private def lRow51 : List (Nat × Int) := [(16, 32427), (17, -31285), (18, -17885), (19, -16110), (20, 2040), (21, 2384), (22, -2748), (23, 1975), (24, 20146), (25, -50448), (26, 2281), (27, 17693), (28, -45390), (29, -17457), (30, -9588), (31, -10313), (32, -3417), (33, -3380), (34, -367), (35, 6173), (36, -7142), (37, -2927), (38, 6376), (39, -4364), (40, -8238), (41, -3650), (42, 6748), (43, -6966), (44, 290), (45, -6037), (46, 7581), (47, 1392), (48, -17685), (49, -20), (50, -320), (51, 281141)]
private def lRow52 (i : Nat) : List (Nat × Int) :=
  match i with
  | 0 => lRow0
  | 1 => lRow1
  | 2 => lRow2
  | 3 => lRow3
  | 4 => lRow4
  | 5 => lRow5
  | 6 => lRow6
  | 7 => lRow7
  | 8 => lRow8
  | 9 => lRow9
  | 10 => lRow10
  | 11 => lRow11
  | 12 => lRow12
  | 13 => lRow13
  | 14 => lRow14
  | 15 => lRow15
  | 16 => lRow16
  | 17 => lRow17
  | 18 => lRow18
  | 19 => lRow19
  | 20 => lRow20
  | 21 => lRow21
  | 22 => lRow22
  | 23 => lRow23
  | 24 => lRow24
  | 25 => lRow25
  | 26 => lRow26
  | 27 => lRow27
  | 28 => lRow28
  | 29 => lRow29
  | 30 => lRow30
  | 31 => lRow31
  | 32 => lRow32
  | 33 => lRow33
  | 34 => lRow34
  | 35 => lRow35
  | 36 => lRow36
  | 37 => lRow37
  | 38 => lRow38
  | 39 => lRow39
  | 40 => lRow40
  | 41 => lRow41
  | 42 => lRow42
  | 43 => lRow43
  | 44 => lRow44
  | 45 => lRow45
  | 46 => lRow46
  | 47 => lRow47
  | 48 => lRow48
  | 49 => lRow49
  | 50 => lRow50
  | _ => lRow51

/-- Scaling denominator `Q = 1000` for the integer Cholesky-DD certificate. -/
private def qScale52 : Int := 1000

private def sparseGet (row : List (Nat × Int)) (j : Nat) : Int :=
  row.foldl (fun acc p => if p.1 == j then p.2 else acc) 0

private def sparseDot (r1 r2 : List (Nat × Int)) : Int :=
  r1.foldl (fun acc p =>
    let v2 := sparseGet r2 p.1
    if v2 == 0 then acc else acc + p.2 * v2) 0

private def s4Entry52 (i j : Nat) : Int :=
  sparseGet (s4Row52 i) j

private def rEntry52 (i j : Nat) : Int :=
  let m := (if i == j then 2452 * dEntry52 i else 0) - 1000 * s4Entry52 i j
  qScale52 * qScale52 * m - sparseDot (lRow52 i) (lRow52 j)

private def rowOffDiagAbsSum (i : Nat) : Int :=
  (List.range 52).foldl (fun acc j =>
    if j == i then acc else acc + Int.natAbs (rEntry52 i j)) 0

private def basis52Int (i : Nat) (k : KVec) : C3I :=
  let (k0, b, isIm) := basis52Meta i
  if k == k0 then
    if isIm then ((0, b.1), (0, b.2.1), (0, b.2.2))
    else ((b.1, 0), (b.2.1, 0), (b.2.2, 0))
  else if k == kNeg k0 then
    if isIm then ((0, -b.1), (0, -b.2.1), (0, -b.2.2))
    else ((b.1, 0), (b.2.1, 0), (b.2.2, 0))
  else ((0, 0), (0, 0), (0, 0))

private def basisAt52 (i : Nat) (k : KVec) : C3 :=
  if i < 52 then c3IToC3 (basis52Int i k) else c3Zero

private def basis52StrainPairInt (i j : Nat) : Int :=
  let (ki, _, _) := basis52Meta i
  let (kj, _, _) := basis52Meta j
  [ki, kNeg ki].foldl (fun acc k =>
    shell1Modes.foldl (fun acc2 p =>
      let kp := kSub k p
      if kp == kj || kp == kNeg kj then
        acc2 + c3IRealInner (basis52Int i k) (cMatMulC3I (strainABCInt p) (basis52Int j kp))
      else acc2) acc) 0

private def basis52DissPairInt (i j : Nat) : Int :=
  let (ki, _, _) := basis52Meta i
  let (kj, _, _) := basis52Meta j
  if ki == kj then
    2 * kNormSq ki * c3IRealInner (basis52Int i ki) (basis52Int j ki)
  else 0

-- Chunked kernel `decide` certificates (each chunk is 13 rows, blazing fast!)
private theorem cert52_dd_r0 : (List.range' 0 4).all (fun i => rowOffDiagAbsSum i < rEntry52 i i) = true := by decide
private theorem cert52_dd_r1 : (List.range' 4 4).all (fun i => rowOffDiagAbsSum i < rEntry52 i i) = true := by decide
private theorem cert52_dd_r2 : (List.range' 8 5).all (fun i => rowOffDiagAbsSum i < rEntry52 i i) = true := by decide
private theorem cert52_dd_chunk0 : (List.range' 0 13).all (fun i => rowOffDiagAbsSum i < rEntry52 i i) = true := by
  rw [show List.range' 0 13 = List.range' 0 4 ++ List.range' 4 4 ++ List.range' 8 5 from rfl,
      List.all_append, List.all_append, cert52_dd_r0, cert52_dd_r1, cert52_dd_r2]; rfl

private theorem cert52_dd_r3 : (List.range' 13 4).all (fun i => rowOffDiagAbsSum i < rEntry52 i i) = true := by decide
private theorem cert52_dd_r4 : (List.range' 17 4).all (fun i => rowOffDiagAbsSum i < rEntry52 i i) = true := by decide
private theorem cert52_dd_r5 : (List.range' 21 5).all (fun i => rowOffDiagAbsSum i < rEntry52 i i) = true := by decide
private theorem cert52_dd_chunk1 : (List.range' 13 13).all (fun i => rowOffDiagAbsSum i < rEntry52 i i) = true := by
  rw [show List.range' 13 13 = List.range' 13 4 ++ List.range' 17 4 ++ List.range' 21 5 from rfl,
      List.all_append, List.all_append, cert52_dd_r3, cert52_dd_r4, cert52_dd_r5]; rfl

private theorem cert52_dd_r6 : (List.range' 26 4).all (fun i => rowOffDiagAbsSum i < rEntry52 i i) = true := by decide
private theorem cert52_dd_r7 : (List.range' 30 4).all (fun i => rowOffDiagAbsSum i < rEntry52 i i) = true := by decide
private theorem cert52_dd_r8 : (List.range' 34 5).all (fun i => rowOffDiagAbsSum i < rEntry52 i i) = true := by decide
private theorem cert52_dd_chunk2 : (List.range' 26 13).all (fun i => rowOffDiagAbsSum i < rEntry52 i i) = true := by
  rw [show List.range' 26 13 = List.range' 26 4 ++ List.range' 30 4 ++ List.range' 34 5 from rfl,
      List.all_append, List.all_append, cert52_dd_r6, cert52_dd_r7, cert52_dd_r8]; rfl

private theorem cert52_dd_r9 : (List.range' 39 4).all (fun i => rowOffDiagAbsSum i < rEntry52 i i) = true := by decide
private theorem cert52_dd_r10 : (List.range' 43 4).all (fun i => rowOffDiagAbsSum i < rEntry52 i i) = true := by decide
private theorem cert52_dd_r11 : (List.range' 47 5).all (fun i => rowOffDiagAbsSum i < rEntry52 i i) = true := by decide
private theorem cert52_dd_chunk3 : (List.range' 39 13).all (fun i => rowOffDiagAbsSum i < rEntry52 i i) = true := by
  rw [show List.range' 39 13 = List.range' 39 4 ++ List.range' 43 4 ++ List.range' 47 5 from rfl,
      List.all_append, List.all_append, cert52_dd_r9, cert52_dd_r10, cert52_dd_r11]; rfl

private theorem s4_symm_chunk0 :
    (List.range' 0 13).all (fun i => (List.range 52).all (fun j => s4Entry52 i j == s4Entry52 j i)) = true := by
  decide

private theorem s4_symm_chunk1 :
    (List.range' 13 13).all (fun i => (List.range 52).all (fun j => s4Entry52 i j == s4Entry52 j i)) = true := by
  decide

private theorem s4_symm_chunk2 :
    (List.range' 26 13).all (fun i => (List.range 52).all (fun j => s4Entry52 i j == s4Entry52 j i)) = true := by
  decide

private theorem s4_symm_chunk3 :
    (List.range' 39 13).all (fun i => (List.range 52).all (fun j => s4Entry52 i j == s4Entry52 j i)) = true := by
  decide

private theorem basis52_s4_match_chunk0 :
    (List.range' 0 13).all (fun i => (List.range 52).all (fun j => basis52StrainPairInt i j == s4Entry52 i j)) = true := by
  decide

private theorem basis52_s4_match_chunk1 :
    (List.range' 13 13).all (fun i => (List.range 52).all (fun j => basis52StrainPairInt i j == s4Entry52 i j)) = true := by
  decide

private theorem basis52_s4_match_chunk2 :
    (List.range' 26 13).all (fun i => (List.range 52).all (fun j => basis52StrainPairInt i j == s4Entry52 i j)) = true := by
  decide

private theorem basis52_s4_match_chunk3 :
    (List.range' 39 13).all (fun i => (List.range 52).all (fun j => basis52StrainPairInt i j == s4Entry52 i j)) = true := by
  decide

private theorem basis52_diss_orth_chunk0 :
    (List.range' 0 13).all (fun i => (List.range 52).all (fun j =>
      basis52DissPairInt i j == if i == j then dEntry52 i else 0)) = true := by
  decide

private theorem basis52_diss_orth_chunk1 :
    (List.range' 13 13).all (fun i => (List.range 52).all (fun j =>
      basis52DissPairInt i j == if i == j then dEntry52 i else 0)) = true := by
  decide

private theorem basis52_diss_orth_chunk2 :
    (List.range' 26 13).all (fun i => (List.range 52).all (fun j =>
      basis52DissPairInt i j == if i == j then dEntry52 i else 0)) = true := by
  decide

private theorem basis52_diss_orth_chunk3 :
    (List.range' 39 13).all (fun i => (List.range 52).all (fun j =>
      basis52DissPairInt i j == if i == j then dEntry52 i else 0)) = true := by
  decide

private theorem mem_chunk_of_lt52 {i : Nat} (hi : i < 52) :
    i ∈ List.range' 0 13 ∨ i ∈ List.range' 13 13 ∨
    i ∈ List.range' 26 13 ∨ i ∈ List.range' 39 13 := by
  by_cases h1 : i < 13
  · left; simp only [List.mem_range']; exact ⟨i, h1, by omega⟩
  · by_cases h2 : i < 26
    · right; left; simp only [List.mem_range']; exact ⟨i - 13, by omega, by omega⟩
    · by_cases h3 : i < 39
      · right; right; left; simp only [List.mem_range']; exact ⟨i - 26, by omega, by omega⟩
      · right; right; right; simp only [List.mem_range']; exact ⟨i - 39, by omega, by omega⟩

private theorem cert52_dd_strict_pos {i : Nat} (hi : i < 52) :
    rowOffDiagAbsSum i < rEntry52 i i := by
  rcases mem_chunk_of_lt52 hi with h | h | h | h
  · exact of_decide_eq_true (List.all_eq_true.mp cert52_dd_chunk0 i h)
  · exact of_decide_eq_true (List.all_eq_true.mp cert52_dd_chunk1 i h)
  · exact of_decide_eq_true (List.all_eq_true.mp cert52_dd_chunk2 i h)
  · exact of_decide_eq_true (List.all_eq_true.mp cert52_dd_chunk3 i h)

private theorem s4_symm_52 {i j : Nat} (hi : i < 52) (hj : j < 52) :
    s4Entry52 i j = s4Entry52 j i := by
  have hj' := List.mem_range.mpr hj
  rcases mem_chunk_of_lt52 hi with h | h | h | h
  · exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp s4_symm_chunk0 i h) j hj')
  · exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp s4_symm_chunk1 i h) j hj')
  · exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp s4_symm_chunk2 i h) j hj')
  · exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp s4_symm_chunk3 i h) j hj')

private theorem basis52_s4_match {i j : Nat} (hi : i < 52) (hj : j < 52) :
    basis52StrainPairInt i j = s4Entry52 i j := by
  have hj' := List.mem_range.mpr hj
  rcases mem_chunk_of_lt52 hi with h | h | h | h
  · exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp basis52_s4_match_chunk0 i h) j hj')
  · exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp basis52_s4_match_chunk1 i h) j hj')
  · exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp basis52_s4_match_chunk2 i h) j hj')
  · exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp basis52_s4_match_chunk3 i h) j hj')

private theorem basis52_diss_orth {i j : Nat} (hi : i < 52) (hj : j < 52) :
    basis52DissPairInt i j = if i == j then dEntry52 i else 0 := by
  have hj' := List.mem_range.mpr hj
  rcases mem_chunk_of_lt52 hi with h | h | h | h
  · exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp basis52_diss_orth_chunk0 i h) j hj')
  · exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp basis52_diss_orth_chunk1 i h) j hj')
  · exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp basis52_diss_orth_chunk2 i h) j hj')
  · exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp basis52_diss_orth_chunk3 i h) j hj')

-- Exact algebraic identity: sparseDot equals full 0..51 dot product (no 52x52 decide needed!)
private theorem lRow52_sorted_lt52 {i : Nat} (hi : i < 52) :
    ((lRow52 i).map Prod.fst).Nodup ∧ ∀ p ∈ lRow52 i, p.1 < 52 := by
  have hchk : (List.range 52).all (fun a =>
    let keys := (lRow52 a).map Prod.fst
    decide keys.Nodup && keys.all (fun k => decide (k < 52))) = true := by decide
  have hc := List.all_eq_true.mp hchk i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  exact ⟨hc.1, fun p hp => hc.2 p.1 (List.mem_map_of_mem hp)⟩

private theorem sparseGet_mem_nodup (row : List (Nat × Int)) (hnd : (row.map Prod.fst).Nodup)
    {p : Nat × Int} (hp : p ∈ row) : sparseGet row p.1 = p.2 := by
  unfold sparseGet
  have hnot : ∀ (l : List (Nat × Int)) (acc : Int), p.1 ∉ l.map Prod.fst →
      l.foldl (fun a q => if q.1 == p.1 then q.2 else a) acc = acc := by
    intro l; induction l with
    | nil => intro acc _; rfl
    | cons q qs ih =>
      intro acc hnin
      simp only [List.map_cons, List.mem_cons, not_or] at hnin
      have hne : (q.1 == p.1) = false := beq_false_of_ne (Ne.symm hnin.1)
      simp only [List.foldl_cons, hne]
      exact ih acc hnin.2
  induction row generalizing p with
  | nil => cases hp
  | cons q qs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at hp
    simp only [List.foldl_cons]
    rcases hp with rfl | hmem
    · simp only [beq_self_eq_true, ↓reduceIte]
      exact hnot qs p.2 hnd.1
    · have hne : (q.1 == p.1) = false :=
        beq_false_of_ne (fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hmem))
      have hfold_init : ∀ (l : List (Nat × Int)) (acc : Int),
          p.1 ∈ l.map Prod.fst →
          l.foldl (fun a r => if r.1 == p.1 then r.2 else a) acc =
          l.foldl (fun a r => if r.1 == p.1 then r.2 else a) 0 := by
        intro l; induction l with
        | nil => intro _ hm; cases hm
        | cons r rs ihr =>
          intro acc hm
          simp only [List.foldl_cons]
          by_cases hr : (r.1 == p.1) = true
          · simp only [hr, ↓reduceIte]
          · simp only [hr, Bool.false_eq_true, ↓reduceIte]
            simp only [List.map_cons, List.mem_cons] at hm
            exact ihr acc (hm.resolve_left (fun heq => hr (by simp [heq])))
      have hstep : qs.foldl (fun a r => if r.1 == p.1 then r.2 else a) (if q.1 == p.1 then q.2 else 0) =
          qs.foldl (fun a r => if r.1 == p.1 then r.2 else a) 0 := by
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [hstep]
      exact ih hnd.2 hmem hnot

private theorem sparseGet_not_mem (row : List (Nat × Int)) {k : Nat} (hk : k ∉ row.map Prod.fst) :
    sparseGet row k = 0 := by
  unfold sparseGet
  have hgen : ∀ (l : List (Nat × Int)) (acc : Int), k ∉ l.map Prod.fst →
      l.foldl (fun a p => if p.1 == k then p.2 else a) acc = acc := by
    intro l; induction l with
    | nil => intro acc _; rfl
    | cons p ps ih =>
      intro acc hnin
      simp only [List.map_cons, List.mem_cons, not_or] at hnin
      have hne : (p.1 == k) = false := beq_false_of_ne (Ne.symm hnin.1)
      simp only [List.foldl_cons, hne]
      exact ih acc hnin.2
  exact hgen row 0 hk

private def sumNat (n : Nat) (f : Nat → Rat) : Rat :=
  (List.range n).foldr (fun i acc => f i + acc) 0

private theorem int_foldl_eq_sumNat (n : Nat) (f : Nat → Int) :
    (((List.range n).foldl (fun acc k => acc + f k) 0 : Int) : Rat) = sumNat n (fun k => (f k : Rat)) := by
  unfold sumNat
  have hgen : ∀ (l : List Nat) (acc : Int),
      ((l.foldl (fun a k => a + f k) acc : Int) : Rat) =
      (acc : Rat) + l.foldr (fun k a => (f k : Rat) + a) 0 := by
    intro l; induction l with
    | nil => intro acc; simp; grind
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons, List.foldr_cons]
      rw [ih (acc + f x), Rat.intCast_add]; grind
  have := hgen (List.range n) 0
  simp only [Rat.intCast_zero] at this
  rw [this]; grind


private theorem sumNat_congr (n : Nat) (f g : Nat → Rat) (h : ∀ i < n, f i = g i) :
    sumNat n f = sumNat n g := by
  unfold sumNat
  have hgen : ∀ l : List Nat, (∀ i ∈ l, f i = g i) →
      l.foldr (fun i acc => f i + acc) 0 = l.foldr (fun i acc => g i + acc) 0 := by
    intro l hl; induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.foldr_cons]
      rw [hl a (by simp), ih (fun x hx => hl x (by simp [hx]))]
  exact hgen (List.range n) (fun i hi => h i (List.mem_range.mp hi))

private theorem sumNat_add (n : Nat) (f g : Nat → Rat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  unfold sumNat
  have hgen : ∀ l : List Nat,
      l.foldr (fun i acc => (f i + g i) + acc) 0 =
      l.foldr (fun i acc => f i + acc) 0 + l.foldr (fun i acc => g i + acc) 0 := by
    intro l; induction l with
    | nil => simp; grind
    | cons a as ih => simp only [List.foldr_cons]; rw [ih]; grind
  exact hgen (List.range n)

private theorem sumNat_sub (n : Nat) (f g : Nat → Rat) :
    sumNat n (fun i => f i - g i) = sumNat n f - sumNat n g := by
  unfold sumNat
  have hgen : ∀ l : List Nat,
      l.foldr (fun i acc => (f i - g i) + acc) 0 =
      l.foldr (fun i acc => f i + acc) 0 - l.foldr (fun i acc => g i + acc) 0 := by
    intro l; induction l with
    | nil => simp; grind
    | cons a as ih => simp only [List.foldr_cons]; rw [ih]; grind
  exact hgen (List.range n)

private theorem sumNat_mul_left (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  unfold sumNat
  have hgen : ∀ l : List Nat,
      l.foldr (fun i acc => c * f i + acc) 0 = c * l.foldr (fun i acc => f i + acc) 0 := by
    intro l; induction l with
    | nil => simp
    | cons a as ih => simp only [List.foldr_cons]; rw [ih]; grind
  exact hgen (List.range n)

private theorem sumNat_mul_right (n : Nat) (f : Nat → Rat) (c : Rat) :
    sumNat n (fun i => f i * c) = sumNat n f * c := by
  unfold sumNat
  have hgen : ∀ l : List Nat,
      l.foldr (fun i acc => f i * c + acc) 0 = l.foldr (fun i acc => f i + acc) 0 * c := by
    intro l; induction l with
    | nil => simp
    | cons a as ih => simp only [List.foldr_cons]; rw [ih]; grind
  exact hgen (List.range n)

private theorem nodup_filter_p37 {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    simp only [List.nodup_cons] at h
    simp only [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩
    · exact ih h.2

private theorem nodup_len_le_of_subset_p37 {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l2, hnd, hsub => by
    simp only [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ l2.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun heq => by subst heq; exact hnd.1 hx)).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have ih := nodup_len_le_of_subset_p37 as (l2.erase a) hnd.2 hsub'
    have hle : (l2.erase a).length + 1 = l2.length := by
      have hpos : l2.length ≠ 0 := fun h => by
        cases l2 with | nil => cases ha | cons _ _ => simp at h
      rw [List.length_erase_of_mem ha]
      omega
    simp only [List.length_cons]
    omega

private theorem sumNat_swap (n m : Nat) (f : Nat → Nat → Rat) :
    sumNat n (fun i => sumNat m (fun j => f i j)) =
    sumNat m (fun j => sumNat n (fun i => f i j)) := by
  unfold sumNat
  have hgen : ∀ (l1 : List Nat),
      l1.foldr (fun i acc => (List.range m).foldr (fun j acc2 => f i j + acc2) 0 + acc) 0 =
      (List.range m).foldr (fun j acc => l1.foldr (fun i acc2 => f i j + acc2) 0 + acc) 0 := by
    intro l1; induction l1 with
    | nil =>
      simp only [List.foldr_nil]
      generalize List.range m = l2
      induction l2 with
      | nil => rfl
      | cons j js ihj => simp only [List.foldr_cons]; rw [← ihj]; grind
    | cons i is ih =>
      simp only [List.foldr_cons]; rw [ih]
      have hadd : ∀ l2 : List Nat,
          l2.foldr (fun j acc2 => f i j + acc2) 0 +
          l2.foldr (fun j acc => is.foldr (fun i2 acc2 => f i2 j + acc2) 0 + acc) 0 =
          l2.foldr (fun j acc => (f i j + is.foldr (fun i2 acc2 => f i2 j + acc2) 0) + acc) 0 := by
        intro l2; induction l2 with
        | nil => simp only [List.foldr_nil]; grind
        | cons j js ihj => simp only [List.foldr_cons]; rw [← ihj]; grind
      exact hadd (List.range m)
  exact hgen (List.range n)

private theorem sumNat_nonneg (n : Nat) (f : Nat → Rat) (hf : ∀ i < n, 0 ≤ f i) :
    0 ≤ sumNat n f := by
  unfold sumNat
  have hgen : ∀ l : List Nat, (∀ i ∈ l, 0 ≤ f i) → 0 ≤ l.foldr (fun i acc => f i + acc) 0 := by
    intro l hl; induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.foldr_cons]
      exact Rat.add_nonneg (hl a (by simp)) (ih (fun x hx => hl x (by simp [hx])))
  exact hgen (List.range n) (fun i hi => hf i (List.mem_range.mp hi))

private theorem sumNat_le_sumNat (n : Nat) (f g : Nat → Rat) (h : ∀ i < n, f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  unfold sumNat
  have hgen : ∀ l : List Nat, (∀ i ∈ l, f i ≤ g i) →
      l.foldr (fun i acc => f i + acc) 0 ≤ l.foldr (fun i acc => g i + acc) 0 := by
    intro l hl; induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.foldr_cons]
      have ha := hl a (by simp)
      have hs := ih (fun x hx => hl x (by simp [hx]))
      grind
  exact hgen (List.range n) (fun i hi => h i (List.mem_range.mp hi))

private theorem sumNat_eq_zero_imp (n : Nat) (f : Nat → Rat) (hf : ∀ i < n, 0 ≤ f i)
    (hz : sumNat n f = 0) : ∀ i < n, f i = 0 := by
  unfold sumNat at hz
  have hgen : ∀ l : List Nat, (∀ i ∈ l, 0 ≤ f i) →
      l.foldr (fun i acc => f i + acc) 0 = 0 → ∀ i ∈ l, f i = 0 := by
    intro l hl h0; induction l with
    | nil => intro _ hi; cases hi
    | cons a as ih =>
      simp only [List.foldr_cons] at h0
      have ha := hl a (by simp)
      have hrest : 0 ≤ as.foldr (fun i acc => f i + acc) 0 := by
        clear h0 ha ih
        induction as with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.foldr_cons]
          exact Rat.add_nonneg (hl b (by simp)) (ihb (fun x hx => hl x (by
            simp only [List.mem_cons] at hx ⊢
            rcases hx with rfl | hx'
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hx'))))
      have ha0 : f a = 0 := by grind
      have hrest0 : as.foldr (fun i acc => f i + acc) 0 = 0 := by grind
      intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi'
      · exact ha0
      · exact ih (fun x hx => hl x (by simp [hx])) hrest0 i hi'
  intro i hi
  exact hgen (List.range n) (fun x hx => hf x (List.mem_range.mp hx)) hz i (List.mem_range.mpr hi)

private theorem sumNat_ite_eq (n i : Nat) (hi : i < n) (c : Rat) :
    sumNat n (fun j => if j == i then c else 0) = c := by
  unfold sumNat
  have hgen : ∀ l : List Nat, l.Nodup →
      l.foldr (fun j acc => (if j == i then c else 0) + acc) 0 = if i ∈ l then c else 0 := by
    intro l hnd; induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.foldr_cons, ih hnd.2, List.mem_cons]
      by_cases ha : a == i
      · have heq : a = i := beq_iff_eq.mp ha; subst heq; simp only [beq_self_eq_true, ↓reduceIte, hnd.1, true_or]; grind
      · have hne : ¬(i = a) := fun h => by subst h; simp at ha
        simp only [ha, hne, Bool.false_eq_true, ↓reduceIte, false_or]; grind
  have := hgen (List.range n) List.nodup_range
  rw [this, ite_eq_left (List.mem_range.mpr hi)]

private theorem sparseDot_eq_sumNat {i j : Nat} (hi : i < 52) (_hj : j < 52) :
    (sparseDot (lRow52 i) (lRow52 j) : Rat) =
    sumNat 52 (fun k => (sparseGet (lRow52 i) k : Rat) * (sparseGet (lRow52 j) k : Rat)) := by
  have ⟨hnd_i, hlt_i⟩ := lRow52_sorted_lt52 hi
  have hdot_int : (sparseDot (lRow52 i) (lRow52 j) : Rat) =
      (((lRow52 i).foldl (fun acc p => acc + p.2 * sparseGet (lRow52 j) p.1) 0 : Int) : Rat) := by
    apply congrArg (fun z : Int => (z : Rat))
    unfold sparseDot
    have hgen : ∀ (l : List (Nat × Int)) (acc : Int),
        l.foldl (fun a p => let v2 := sparseGet (lRow52 j) p.1; if v2 == 0 then a else a + p.2 * v2) acc =
        l.foldl (fun a p => a + p.2 * sparseGet (lRow52 j) p.1) acc := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons p ps ih =>
        intro acc; simp only [List.foldl_cons]
        by_cases hv : (sparseGet (lRow52 j) p.1 == 0) = true
        · have heq : sparseGet (lRow52 j) p.1 = 0 := beq_iff_eq.mp hv
          change ps.foldl _ (if (sparseGet (lRow52 j) p.1 == 0) = true then acc else acc + p.2 * sparseGet (lRow52 j) p.1) = _
          simp only [heq, Int.mul_zero, Int.add_zero]
          exact ih acc
        · change ps.foldl _ (if (sparseGet (lRow52 j) p.1 == 0) = true then acc else acc + p.2 * sparseGet (lRow52 j) p.1) = _
          simp only [hv]
          exact ih (acc + p.2 * sparseGet (lRow52 j) p.1)
    exact hgen (lRow52 i) 0
  have hfold_rat : (((lRow52 i).foldl (fun acc p => acc + p.2 * sparseGet (lRow52 j) p.1) 0 : Int) : Rat) =
      ((lRow52 i).map Prod.fst).foldr (fun k acc => (sparseGet (lRow52 i) k : Rat) * (sparseGet (lRow52 j) k : Rat) + acc) 0 := by
    have hgen : ∀ (l : List (Nat × Int)) (acc : Int), (l.map Prod.fst).Nodup →
        (∀ p ∈ l, sparseGet (lRow52 i) p.1 = p.2) →
        ((l.foldl (fun a p => a + p.2 * sparseGet (lRow52 j) p.1) acc : Int) : Rat) =
        (acc : Rat) + (l.map Prod.fst).foldr (fun k a => (sparseGet (lRow52 i) k : Rat) * (sparseGet (lRow52 j) k : Rat) + a) 0 := by
      intro l; induction l with
      | nil => intro acc _ _; simp only [List.foldl_nil, List.map_nil, List.foldr_nil]; grind
      | cons p ps ih =>
        intro acc hnd hget
        simp only [List.map_cons, List.nodup_cons] at hnd
        simp only [List.foldl_cons, List.map_cons, List.foldr_cons]
        rw [ih _ hnd.2 (fun q hq => hget q (List.mem_cons_of_mem _ hq))]
        rw [hget p (List.mem_cons_self ..), Rat.intCast_add, Rat.intCast_mul]; grind
    have hres := hgen (lRow52 i) 0 hnd_i (fun p hp => sparseGet_mem_nodup (lRow52 i) hnd_i hp)
    rw [hres]; simp only [Rat.intCast_zero]; grind
  have hfilt : sumNat 52 (fun k => (sparseGet (lRow52 i) k : Rat) * (sparseGet (lRow52 j) k : Rat)) =
      ((List.range 52).filter (fun k => ((lRow52 i).map Prod.fst).contains k)).foldr
        (fun k a => (sparseGet (lRow52 i) k : Rat) * (sparseGet (lRow52 j) k : Rat) + a) 0 := by
    unfold sumNat
    have hgen : ∀ (l : List Nat),
        l.foldr (fun k a => (sparseGet (lRow52 i) k : Rat) * (sparseGet (lRow52 j) k : Rat) + a) 0 =
        (l.filter (fun k => ((lRow52 i).map Prod.fst).contains k)).foldr
          (fun k a => (sparseGet (lRow52 i) k : Rat) * (sparseGet (lRow52 j) k : Rat) + a) 0 := by
      intro l; induction l with
      | nil => rfl
      | cons k ks ih =>
        simp only [List.foldr_cons, List.filter_cons]
        by_cases hc : ((lRow52 i).map Prod.fst).contains k = true
        · simp only [hc, ↓reduceIte, List.foldr_cons, ih]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, ih]
          have hnin : k ∉ (lRow52 i).map Prod.fst := fun hm => hc (List.elem_eq_true_of_mem hm)
          rw [sparseGet_not_mem (lRow52 i) hnin]; simp only [Rat.intCast_zero]; grind
    exact hgen (List.range 52)
  have hperm : List.Perm ((lRow52 i).map Prod.fst)
      ((List.range 52).filter (fun k => ((lRow52 i).map Prod.fst).contains k)) := by
    have hnd_f : ((List.range 52).filter (fun k => ((lRow52 i).map Prod.fst).contains k)).Nodup :=
      nodup_filter_p37 _ List.nodup_range
    have hsub1 : ∀ k ∈ (lRow52 i).map Prod.fst,
        k ∈ (List.range 52).filter (fun k => ((lRow52 i).map Prod.fst).contains k) := by
      intro k hk
      rcases List.mem_map.mp hk with ⟨p, hp, rfl⟩
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (hlt_i p hp), List.elem_eq_true_of_mem hk⟩
    have hsub2 : ∀ k ∈ (List.range 52).filter (fun k => ((lRow52 i).map Prod.fst).contains k),
        k ∈ (lRow52 i).map Prod.fst := by
      intro k hk
      exact List.mem_of_elem_eq_true (List.mem_filter.mp hk).2
    have hlen : ((lRow52 i).map Prod.fst).length =
        ((List.range 52).filter (fun k => ((lRow52 i).map Prod.fst).contains k)).length := by
      have h1 := nodup_len_le_of_subset_p37 _ _ hnd_i hsub1
      have h2 := nodup_len_le_of_subset_p37 _ _ hnd_f hsub2
      omega
    exact perm_of_nodup_len_sub_p37 _ _ hnd_i hnd_f hlen hsub1
  have hfold_perm : ∀ (l1 l2 : List Nat), List.Perm l1 l2 →
      l1.foldr (fun k a => (sparseGet (lRow52 i) k : Rat) * (sparseGet (lRow52 j) k : Rat) + a) 0 =
      l2.foldr (fun k a => (sparseGet (lRow52 i) k : Rat) * (sparseGet (lRow52 j) k : Rat) + a) 0 := by
    intro l1 l2 hp; induction hp with
    | nil => rfl
    | cons _ _ ih => simp only [List.foldr_cons, ih]
    | swap _ _ _ => simp only [List.foldr_cons]; grind
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  rw [hdot_int, hfold_rat, hfold_perm _ _ hperm, ← hfilt]

private theorem rEntry52_symm {i j : Nat} (hi : i < 52) (hj : j < 52) :
    rEntry52 i j = rEntry52 j i := by
  have hdot_symm : sparseDot (lRow52 i) (lRow52 j) = sparseDot (lRow52 j) (lRow52 i) := by
    have hrat : (sparseDot (lRow52 i) (lRow52 j) : Rat) = (sparseDot (lRow52 j) (lRow52 i) : Rat) := by
      rw [sparseDot_eq_sumNat hi hj, sparseDot_eq_sumNat hj hi]
      apply sumNat_congr; intro k _; grind
    exact (Rat.intCast_inj).mp hrat
  unfold rEntry52
  rw [s4_symm_52 hi hj, hdot_symm]
  by_cases hij : i = j
  · subst hij; simp
  · have h1 : (i == j) = false := beq_false_of_ne hij
    have h2 : (j == i) = false := beq_false_of_ne (Ne.symm hij)
    simp [h1, h2]

/-- Sparse Cholesky `L Lᵀ` quadratic form equals a sum of squares. -/
private theorem cholesky_quad_nonneg (x : Nat → Rat) :
    0 ≤ sumNat 52 (fun i => sumNat 52 (fun j =>
      (sparseDot (lRow52 i) (lRow52 j) : Rat) * x i * x j)) := by
  have hswap :
      sumNat 52 (fun i => sumNat 52 (fun j =>
        (sparseDot (lRow52 i) (lRow52 j) : Rat) * x i * x j)) =
      sumNat 52 (fun k =>
        sumNat 52 (fun i => (sparseGet (lRow52 i) k : Rat) * x i) *
        sumNat 52 (fun j => (sparseGet (lRow52 j) k : Rat) * x j)) := by
    calc sumNat 52 (fun i => sumNat 52 (fun j =>
           (sparseDot (lRow52 i) (lRow52 j) : Rat) * x i * x j))
        = sumNat 52 (fun i => sumNat 52 (fun j =>
            sumNat 52 (fun k =>
              ((sparseGet (lRow52 i) k : Rat) * x i) *
              ((sparseGet (lRow52 j) k : Rat) * x j)))) := by
          apply sumNat_congr; intro i hi
          apply sumNat_congr; intro j hj
          rw [sparseDot_eq_sumNat hi hj, ← sumNat_mul_right, ← sumNat_mul_right]
          apply sumNat_congr; intro k _; grind
      _ = sumNat 52 (fun i => sumNat 52 (fun k =>
            sumNat 52 (fun j =>
              ((sparseGet (lRow52 i) k : Rat) * x i) *
              ((sparseGet (lRow52 j) k : Rat) * x j)))) := by
          apply sumNat_congr; intro i _; exact sumNat_swap 52 52 _
      _ = sumNat 52 (fun k => sumNat 52 (fun i =>
            sumNat 52 (fun j =>
              ((sparseGet (lRow52 i) k : Rat) * x i) *
              ((sparseGet (lRow52 j) k : Rat) * x j)))) := sumNat_swap 52 52 _
      _ = sumNat 52 (fun k =>
            sumNat 52 (fun i => (sparseGet (lRow52 i) k : Rat) * x i) *
            sumNat 52 (fun j => (sparseGet (lRow52 j) k : Rat) * x j)) := by
          apply sumNat_congr; intro k _
          calc sumNat 52 (fun i => sumNat 52 (fun j =>
                 ((sparseGet (lRow52 i) k : Rat) * x i) *
                 ((sparseGet (lRow52 j) k : Rat) * x j)))
              = sumNat 52 (fun i =>
                  ((sparseGet (lRow52 i) k : Rat) * x i) *
                  sumNat 52 (fun j => (sparseGet (lRow52 j) k : Rat) * x j)) := by
                apply sumNat_congr; intro i _; exact sumNat_mul_left 52 _ _
            _ = _ := sumNat_mul_right 52 _ _
  rw [hswap]
  exact sumNat_nonneg 52 _ (fun _ _ => rat_sq_nn _)

/-- Strictly diagonally dominant symmetric residual `R` yields `xᵀ R x ≥ ∑ margin_i x_i²`. -/
private theorem dd_quad_ge_margin (x : Nat → Rat) :
    sumNat 52 (fun i => ((rEntry52 i i - rowOffDiagAbsSum i : Int) : Rat) * (x i * x i)) ≤
    sumNat 52 (fun i => sumNat 52 (fun j => (rEntry52 i j : Rat) * x i * x j)) := by
  let absOff : Nat → Nat → Rat := fun i j =>
    if j == i then 0 else ((Int.natAbs (rEntry52 i j) : Int) : Rat)
  have hrow_abs : ∀ i, (rowOffDiagAbsSum i : Rat) = sumNat 52 (fun j => absOff i j) := by
    intro i; unfold rowOffDiagAbsSum
    have hgen : ∀ (l : List Nat) (acc : Int),
        ((l.foldl (fun a j => if j == i then a else a + Int.natAbs (rEntry52 i j)) acc : Int) : Rat) =
        (acc : Rat) + l.foldr (fun j a => absOff i j + a) 0 := by
      intro l; induction l with
      | nil => intro acc; simp only [List.foldl_nil, List.foldr_nil]; grind
      | cons j js ih =>
        intro acc; simp only [List.foldl_cons, List.foldr_cons]
        by_cases hj : (j == i) = true
        · simp only [hj, ↓reduceIte, absOff]; rw [ih acc]; grind
        · simp only [hj, Bool.false_eq_true, ↓reduceIte, absOff]; rw [ih (acc + Int.natAbs (rEntry52 i j)), Rat.intCast_add]; grind
    have := hgen (List.range 52) 0
    simp only [Rat.intCast_zero] at this
    unfold sumNat; rw [this]; grind
  have hpt : ∀ i < 52, ∀ j < 52,
      (if j == i then (rEntry52 i i : Rat) * (x i * x i)
       else -(absOff i j / 2) * (x i * x i + x j * x j)) ≤
      (rEntry52 i j : Rat) * x i * x j := by
    intro i _ j _
    by_cases hj : j == i
    · have heq : j = i := beq_iff_eq.mp hj
      simp only [heq]; grind
    · simp only [hj, absOff]
      let r := rEntry52 i j
      by_cases hr : (0 : Int) ≤ r
      · have habs : ((Int.natAbs r : Int) : Rat) = (r : Rat) := by
          rw [Int.natAbs_of_nonneg hr]
        rw [habs]
        have hmul := Rat.mul_nonneg (rat_intCast_nonneg_core hr) (rat_sq_nn (x i + x j))
        have hid : (r : Rat) * x i * x j - -((r : Rat) / 2) * (x i * x i + x j * x j) =
            ((r : Rat) * ((x i + x j) * (x i + x j))) / 2 := by grind
        grind
      · have hneg : r ≤ 0 := by omega
        have habs : ((Int.natAbs r : Int) : Rat) = -(r : Rat) := by
          have : (Int.natAbs r : Int) = -r := by omega
          rw [this, Rat.intCast_neg]
        rw [habs]
        have hmul := Rat.mul_nonneg (rat_intCast_nonneg_core (show 0 ≤ -r by omega)) (rat_sq_nn (x i - x j))
        rw [Rat.intCast_neg] at hmul
        have hid : (r : Rat) * x i * x j - -(-(r : Rat) / 2) * (x i * x i + x j * x j) =
            (-(r : Rat) * ((x i - x j) * (x i - x j))) / 2 := by grind
        grind
  have hstep1 := sumNat_le_sumNat 52 _ _ (fun i hi => sumNat_le_sumNat 52 _ _ (fun j hj => hpt i hi j hj))
  have hsplit :
      sumNat 52 (fun i => sumNat 52 (fun j =>
        if j == i then (rEntry52 i i : Rat) * (x i * x i)
        else -(absOff i j / 2) * (x i * x i + x j * x j))) =
      sumNat 52 (fun i => ((rEntry52 i i - rowOffDiagAbsSum i : Int) : Rat) * (x i * x i)) := by
    have ha :
        sumNat 52 (fun i => sumNat 52 (fun j =>
          if j == i then (rEntry52 i i : Rat) * (x i * x i)
          else -(absOff i j / 2) * (x i * x i + x j * x j))) =
        sumNat 52 (fun i => (rEntry52 i i : Rat) * (x i * x i)) -
        sumNat 52 (fun i => sumNat 52 (fun j => (absOff i j / 2) * (x i * x i))) -
        sumNat 52 (fun i => sumNat 52 (fun j => (absOff i j / 2) * (x j * x j))) := by
      calc _ = sumNat 52 (fun i => sumNat 52 (fun j =>
               (if j == i then (rEntry52 i i : Rat) * (x i * x i) else 0) -
               (absOff i j / 2) * (x i * x i) -
               (absOff i j / 2) * (x j * x j))) := by
            apply sumNat_congr; intro i _; apply sumNat_congr; intro j _
            by_cases hj : (j == i) = true
            · simp only [hj, ↓reduceIte, absOff]; grind
            · simp only [hj, Bool.false_eq_true, ↓reduceIte, absOff]; grind
        _ = sumNat 52 (fun i =>
              sumNat 52 (fun j => if j == i then (rEntry52 i i : Rat) * (x i * x i) else 0) -
              sumNat 52 (fun j => (absOff i j / 2) * (x i * x i)) -
              sumNat 52 (fun j => (absOff i j / 2) * (x j * x j))) := by
            apply sumNat_congr; intro i _; rw [sumNat_sub, sumNat_sub]
        _ = _ := by
            rw [sumNat_sub, sumNat_sub]
            congr 1; congr 1
            apply sumNat_congr; intro i hi; exact sumNat_ite_eq 52 i hi _
    have hsym_abs :
        sumNat 52 (fun i => sumNat 52 (fun j => (absOff i j / 2) * (x j * x j))) =
        sumNat 52 (fun i => sumNat 52 (fun j => (absOff i j / 2) * (x i * x i))) := by
      rw [sumNat_swap 52 52]
      apply sumNat_congr; intro j hj
      apply sumNat_congr; intro i hi
      have hs : absOff i j = absOff j i := by
        simp only [absOff]
        by_cases heq : j = i
        · subst heq; simp
        · have h1 : (j == i) = false := beq_false_of_ne heq
          have h2 : (i == j) = false := beq_false_of_ne (Ne.symm heq)
          simp [h1, h2, rEntry52_symm hi hj]
      rw [hs]
    rw [ha, hsym_abs]
    have hcomb :
        sumNat 52 (fun i => sumNat 52 (fun j => (absOff i j / 2) * (x i * x i))) +
        sumNat 52 (fun i => sumNat 52 (fun j => (absOff i j / 2) * (x i * x i))) =
        sumNat 52 (fun i => (rowOffDiagAbsSum i : Rat) * (x i * x i)) := by
      rw [← sumNat_add]
      apply sumNat_congr; intro i _
      rw [← sumNat_add, hrow_abs i, ← sumNat_mul_right]
      apply sumNat_congr; intro j _; grind
    have hsub_eq :
        sumNat 52 (fun i => (rEntry52 i i : Rat) * (x i * x i)) -
        sumNat 52 (fun i => (rowOffDiagAbsSum i : Rat) * (x i * x i)) =
        sumNat 52 (fun i => ((rEntry52 i i - rowOffDiagAbsSum i : Int) : Rat) * (x i * x i)) := by
      rw [← sumNat_sub]
      apply sumNat_congr; intro i _; rw [Rat.intCast_sub]; grind
    grind
  rw [← hsplit]; exact hstep1

/-- Explicit rational coordinate `x_i(u)` for the `i`-th real solenoidal basis vector. -/
private def coord52 (u : KVec → C3) (i : Nat) : Rat :=
  let (k0, b, isIm) := basis52Meta i
  let bn : Rat := (b.1 * b.1 + b.2.1 * b.2.1 + b.2.2 * b.2.2 : Int)
  let v := u k0
  let num := if isIm then
      (b.1 : Rat) * v.x.im + (b.2.1 : Rat) * v.y.im + (b.2.2 : Rat) * v.z.im
    else
      (b.1 : Rat) * v.x.re + (b.2.1 : Rat) * v.y.re + (b.2.2 : Rat) * v.z.re
  num / bn

/-- Orthogonal expansion in `ℝ³`: if `(k0, b1, b2)` is an orthogonal triple with
    nonzero determinant `det ≠ 0` and `k0 · r = 0`, then `r` equals its exact
    projection onto `span{b1, b2}`. -/
private theorem orth_exp_3d (k0 b1 b2 : KVec)
    (hd1 : dot3 k0 b1 = 0) (hd2 : dot3 k0 b2 = 0) (h12 : dot3 b1 b2 = 0)
    (hb1 : 0 < b1.1 * b1.1 + b1.2.1 * b1.2.1 + b1.2.2 * b1.2.2)
    (hb2 : 0 < b2.1 * b2.1 + b2.2.1 * b2.2.1 + b2.2.2 * b2.2.2)
    (hdet_int : k0.1 * (b1.2.1 * b2.2.2 - b1.2.2 * b2.2.1) -
                k0.2.1 * (b1.1 * b2.2.2 - b1.2.2 * b2.1) +
                k0.2.2 * (b1.1 * b2.2.1 - b1.2.1 * b2.1) ≠ 0)
    (r1 r2 r3 : Rat)
    (hr : (k0.1 : Rat) * r1 + (k0.2.1 : Rat) * r2 + (k0.2.2 : Rat) * r3 = 0) :
    let bn1 : Rat := ((b1.1 * b1.1 + b1.2.1 * b1.2.1 + b1.2.2 * b1.2.2 : Int) : Rat)
    let bn2 : Rat := ((b2.1 * b2.1 + b2.2.1 * b2.2.1 + b2.2.2 * b2.2.2 : Int) : Rat)
    let c1 := ((b1.1 : Rat) * r1 + (b1.2.1 : Rat) * r2 + (b1.2.2 : Rat) * r3) / bn1
    let c2 := ((b2.1 : Rat) * r1 + (b2.2.1 : Rat) * r2 + (b2.2.2 : Rat) * r3) / bn2
    r1 = c1 * (b1.1 : Rat) + c2 * (b2.1 : Rat) ∧
    r2 = c1 * (b1.2.1 : Rat) + c2 * (b2.2.1 : Rat) ∧
    r3 = c1 * (b1.2.2 : Rat) + c2 * (b2.2.2 : Rat) := by
  dsimp only
  let bn1 : Rat := ((b1.1 * b1.1 + b1.2.1 * b1.2.1 + b1.2.2 * b1.2.2 : Int) : Rat)
  let bn2 : Rat := ((b2.1 * b2.1 + b2.2.1 * b2.2.1 + b2.2.2 * b2.2.2 : Int) : Rat)
  have hbn1_ne : bn1 ≠ 0 := rat_ne_of_gt_core (rat_intCast_pos_core hb1)
  have hbn2_ne : bn2 ≠ 0 := rat_ne_of_gt_core (rat_intCast_pos_core hb2)
  have h1 : (k0.1 : Rat) * b1.1 + (k0.2.1 : Rat) * b1.2.1 + (k0.2.2 : Rat) * b1.2.2 = 0 := by
    have : (dot3 k0 b1 : Rat) = 0 := by rw [hd1]; simp
    simp only [dot3, Rat.intCast_add, Rat.intCast_mul] at this; exact this
  have h2 : (k0.1 : Rat) * b2.1 + (k0.2.1 : Rat) * b2.2.1 + (k0.2.2 : Rat) * b2.2.2 = 0 := by
    have : (dot3 k0 b2 : Rat) = 0 := by rw [hd2]; simp
    simp only [dot3, Rat.intCast_add, Rat.intCast_mul] at this; exact this
  have h3 : (b1.1 : Rat) * b2.1 + (b1.2.1 : Rat) * b2.2.1 + (b1.2.2 : Rat) * b2.2.2 = 0 := by
    have : (dot3 b1 b2 : Rat) = 0 := by rw [h12]; simp
    simp only [dot3, Rat.intCast_add, Rat.intCast_mul] at this; exact this
  let c1 := ((b1.1 : Rat) * r1 + (b1.2.1 : Rat) * r2 + (b1.2.2 : Rat) * r3) / bn1
  let c2 := ((b2.1 : Rat) * r1 + (b2.2.1 : Rat) * r2 + (b2.2.2 : Rat) * r3) / bn2
  let d1 := r1 - c1 * (b1.1 : Rat) - c2 * (b2.1 : Rat)
  let d2 := r2 - c1 * (b1.2.1 : Rat) + 0 - c2 * (b2.2.1 : Rat)
  let d3 := r3 - c1 * (b1.2.2 : Rat) - c2 * (b2.2.2 : Rat)
  have hbn1_eq : (b1.1 : Rat) * b1.1 + (b1.2.1 : Rat) * b1.2.1 + (b1.2.2 : Rat) * b1.2.2 = bn1 := by
    simp only [bn1, Rat.intCast_add, Rat.intCast_mul]
  have hbn2_eq : (b2.1 : Rat) * b2.1 + (b2.2.1 : Rat) * b2.2.1 + (b2.2.2 : Rat) * b2.2.2 = bn2 := by
    simp only [bn2, Rat.intCast_add, Rat.intCast_mul]
  have hc1_mul : c1 * bn1 = (b1.1 : Rat) * r1 + (b1.2.1 : Rat) * r2 + (b1.2.2 : Rat) * r3 :=
    Rat.div_mul_cancel hbn1_ne
  have hc2_mul : c2 * bn2 = (b2.1 : Rat) * r1 + (b2.2.1 : Rat) * r2 + (b2.2.2 : Rat) * r3 :=
    Rat.div_mul_cancel hbn2_ne
  have hdk : (k0.1 : Rat) * d1 + (k0.2.1 : Rat) * d2 + (k0.2.2 : Rat) * d3 = 0 := by grind
  have hdb1 : (b1.1 : Rat) * d1 + (b1.2.1 : Rat) * d2 + (b1.2.2 : Rat) * d3 = 0 := by grind
  have hdb2 : (b2.1 : Rat) * d1 + (b2.2.1 : Rat) * d2 + (b2.2.2 : Rat) * d3 = 0 := by grind
  let detR : Rat :=
    ((k0.1 * (b1.2.1 * b2.2.2 - b1.2.2 * b2.2.1) -
      k0.2.1 * (b1.1 * b2.2.2 - b1.2.2 * b2.1) +
      k0.2.2 * (b1.1 * b2.2.1 - b1.2.1 * b2.1) : Int) : Rat)
  have hdet_ne : detR ≠ 0 := by
    intro hz; apply hdet_int; exact (Rat.intCast_inj).mp (by change _ = ((0 : Int) : Rat); exact hz)
  have hdet_exp : detR =
      (k0.1 : Rat) * ((b1.2.1 : Rat) * b2.2.2 - (b1.2.2 : Rat) * b2.2.1) -
      (k0.2.1 : Rat) * ((b1.1 : Rat) * b2.2.2 - (b1.2.2 : Rat) * b2.1) +
      (k0.2.2 : Rat) * ((b1.1 : Rat) * b2.2.1 - (b1.2.1 : Rat) * b2.1) := by
    simp only [detR, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul]
  have hd1_m : d1 * detR = 0 := by
    rw [hdet_exp]
    have hlin : d1 * ((k0.1 : Rat) * ((b1.2.1 : Rat) * b2.2.2 - (b1.2.2 : Rat) * b2.2.1) -
        (k0.2.1 : Rat) * ((b1.1 : Rat) * b2.2.2 - (b1.2.2 : Rat) * b2.1) +
        (k0.2.2 : Rat) * ((b1.1 : Rat) * b2.2.1 - (b1.2.1 : Rat) * b2.1)) =
        ((b1.2.1 : Rat) * b2.2.2 - (b1.2.2 : Rat) * b2.2.1) * ((k0.1 : Rat) * d1 + (k0.2.1 : Rat) * d2 + (k0.2.2 : Rat) * d3) -
        ((k0.2.1 : Rat) * b2.2.2 - (k0.2.2 : Rat) * b2.2.1) * ((b1.1 : Rat) * d1 + (b1.2.1 : Rat) * d2 + (b1.2.2 : Rat) * d3) +
        ((k0.2.1 : Rat) * b1.2.2 - (k0.2.2 : Rat) * b1.2.1) * ((b2.1 : Rat) * d1 + (b2.2.1 : Rat) * d2 + (b2.2.2 : Rat) * d3) := by grind
    rw [hlin, hdk, hdb1, hdb2]; grind
  have hd2_m : d2 * detR = 0 := by
    rw [hdet_exp]
    have hlin : d2 * ((k0.1 : Rat) * ((b1.2.1 : Rat) * b2.2.2 - (b1.2.2 : Rat) * b2.2.1) -
        (k0.2.1 : Rat) * ((b1.1 : Rat) * b2.2.2 - (b1.2.2 : Rat) * b2.1) +
        (k0.2.2 : Rat) * ((b1.1 : Rat) * b2.2.1 - (b1.2.1 : Rat) * b2.1)) =
        -((b1.1 : Rat) * b2.2.2 - (b1.2.2 : Rat) * b2.1) * ((k0.1 : Rat) * d1 + (k0.2.1 : Rat) * d2 + (k0.2.2 : Rat) * d3) +
        ((k0.1 : Rat) * b2.2.2 - (k0.2.2 : Rat) * b2.1) * ((b1.1 : Rat) * d1 + (b1.2.1 : Rat) * d2 + (b1.2.2 : Rat) * d3) -
        ((k0.1 : Rat) * b1.2.2 - (k0.2.2 : Rat) * b1.1) * ((b2.1 : Rat) * d1 + (b2.2.1 : Rat) * d2 + (b2.2.2 : Rat) * d3) := by grind
    rw [hlin, hdk, hdb1, hdb2]; grind
  have hd3_m : d3 * detR = 0 := by
    rw [hdet_exp]
    have hlin : d3 * ((k0.1 : Rat) * ((b1.2.1 : Rat) * b2.2.2 - (b1.2.2 : Rat) * b2.2.1) -
        (k0.2.1 : Rat) * ((b1.1 : Rat) * b2.2.2 - (b1.2.2 : Rat) * b2.1) +
        (k0.2.2 : Rat) * ((b1.1 : Rat) * b2.2.1 - (b1.2.1 : Rat) * b2.1)) =
        ((b1.1 : Rat) * b2.2.1 - (b1.2.1 : Rat) * b2.1) * ((k0.1 : Rat) * d1 + (k0.2.1 : Rat) * d2 + (k0.2.2 : Rat) * d3) -
        ((k0.1 : Rat) * b2.2.1 - (k0.2.1 : Rat) * b2.1) * ((b1.1 : Rat) * d1 + (b1.2.1 : Rat) * d2 + (b1.2.2 : Rat) * d3) +
        ((k0.1 : Rat) * b1.2.1 - (k0.2.1 : Rat) * b1.1) * ((b2.1 : Rat) * d1 + (b2.2.1 : Rat) * d2 + (b2.2.2 : Rat) * d3) := by grind
    rw [hlin, hdk, hdb1, hdb2]; grind
  have hd1_0 : d1 = 0 := (Rat.mul_eq_zero.mp hd1_m).resolve_right hdet_ne
  have hd2_0 : d2 = 0 := (Rat.mul_eq_zero.mp hd2_m).resolve_right hdet_ne
  have hd3_0 : d3 = 0 := (Rat.mul_eq_zero.mp hd3_m).resolve_right hdet_ne
  exact ⟨by grind, by grind, by grind⟩

-- -----------------------------------------------------------------------------
-- 3. Four Public Theorems in Part XXXVII
-- -----------------------------------------------------------------------------

/-- (1) Exact affine `O24` `A1(1D)` basis, completeness, and identically zero
    ABC strain production on `affineProjField 0 u` for every real solenoidal
    field `u` on `shell123Modes`. -/
theorem abc_o24_shell123_affine_a1_zero_production
    (u : KVec → C3)
    (hReal : ∀ q, u (kNeg q) = (u q).conj)
    (hDiv : ∀ q ∈ shell123Modes, kDotC3 q (u q) = CRat.zero) :
    (∀ k ∈ shell123Modes,
      affineProjField ⟨0, by decide⟩ u k = c3Scale (a1AffCoeff u) (a1AffBasis k)) ∧
    M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes (affineProjField ⟨0, by decide⟩ u) = 0 := by
  have hcomp : ∀ k ∈ shell123Modes,
      affineProjField ⟨0, by decide⟩ u k = c3Scale (a1AffCoeff u) (a1AffBasis k) :=
    affine_a1_fixed_eq_scale (affineProjField ⟨0, by decide⟩ u)
      (affineActField_a1_fixed u)
      (affineProjField_real ⟨0, by decide⟩ u hReal)
      (affineProjField_div ⟨0, by decide⟩ u hDiv)
  refine ⟨hcomp, ?_⟩
  apply abcStrainQuad_shell1_only_zero
  intro k hk hnot1
  rw [hcomp k hk]
  have hb : a1AffBasis k = c3Zero := by
    have : ∀ q ∈ shell123Modes, q ∉ shell1Modes → a1AffBasis q = c3Zero := by decide
    exact this k hk hnot1
  rw [hb]; simp [c3Scale, c3Zero, CRat.zero]

/-- (2) Exact affine `O24` `A2(3D)` orthogonal basis, completeness, closed-form
    `modeDiss` & `abcStrainQuad`, sharp Serrin bound `8 * S² ≤ 3 * D²`
    (eigenvalues `[-√(3/8), 0, +√(3/8)]`), and non-negativity for all `ν ≥ 613/1000`. -/
theorem abc_o24_shell123_affine_a2_sharp_serrin_bound
    (u : KVec → C3)
    (hReal : ∀ q, u (kNeg q) = (u q).conj)
    (hDiv : ∀ q ∈ shell123Modes, kDotC3 q (u q) = CRat.zero) :
    let w := affineProjField ⟨1, by decide⟩ u
    let c0 := a2AffCoeff0 u
    let c1 := a2AffCoeff1 u
    let c2 := a2AffCoeff2 u
    -- 1. Completeness on shell123Modes
    (∀ k ∈ shell123Modes,
      w k = c3Add (c3Add (c3Scale c0 (a2AffBasis0 k))
                         (c3Scale c1 (a2AffBasis1 k)))
                  (c3Scale c2 (a2AffBasis2 k))) ∧
    -- 2. Exact closed-form dissipation and ABC production
    modeDiss shell123Modes w = 12 * (c0 * c0 + 4 * (c1 * c1) + 2 * (c2 * c2)) ∧
    M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes w = 12 * c0 * (2 * c1 + c2) ∧
    -- 3. Sharp threshold 8 * S^2 <= 3 * D^2
    8 * (M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes w * abcStrainQuad shell123Modes w) ≤
      3 * (modeDiss shell123Modes w * modeDiss shell123Modes w) ∧
    -- 4. Non-negativity for all ν ≥ 613/1000
    (∀ nu : Rat, nuCert52 ≤ nu →
      0 ≤ nu * modeDiss shell123Modes w - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes w) := by
  dsimp only
  have hcomp := affine_a2_equiv_eq_lincomb (affineProjField ⟨1, by decide⟩ u)
    (affineActField_a2_equiv u)
    (affineProjField_real ⟨1, by decide⟩ u hReal)
    (affineProjField_div ⟨1, by decide⟩ u hDiv)
  let c0 := a2AffCoeff0 u
  let c1 := a2AffCoeff1 u
  let c2 := a2AffCoeff2 u
  have hg := a2_exact_gram_int
  have hs := a2_exact_strain_int
  have hdiss : modeDiss shell123Modes (affineProjField ⟨1, by decide⟩ u) =
      12 * (c0 * c0 + 4 * (c1 * c1) + 2 * (c2 * c2)) := by
    unfold modeDiss
    rw [modeDissInner_congr shell123Modes _ _ _ _ hcomp hcomp]
    simp only [modeDissInner_add_left, modeDissInner_add_right,
               modeDissInner_scale_left, modeDissInner_scale_right,
               a2AffBasis0_eq_int, a2AffBasis1_eq_int, a2AffBasis2_eq_int,
               dissInner_eq_int, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1,
               hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2]
    simp only [show ((12 : Int) : Rat) = 12 from rfl, show ((48 : Int) : Rat) = 48 from rfl, show ((24 : Int) : Rat) = 24 from rfl, show ((0 : Int) : Rat) = 0 from rfl]
    change _ = 12 * ((affineProjField ⟨1, by decide⟩ u (1, 0, 0)).z.re * (affineProjField ⟨1, by decide⟩ u (1, 0, 0)).z.re +
                     4 * ((affineProjField ⟨1, by decide⟩ u (1, 1, 0)).y.re * (affineProjField ⟨1, by decide⟩ u (1, 1, 0)).y.re) +
                     2 * ((affineProjField ⟨1, by decide⟩ u (1, 1, 0)).z.im * (affineProjField ⟨1, by decide⟩ u (1, 1, 0)).z.im))
    grind
  have hprod : M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes (affineProjField ⟨1, by decide⟩ u) =
      12 * c0 * (2 * c1 + c2) := by
    unfold M6Part36O24ConcreteABCProductionShell123.abcStrainQuad
    rw [abcStrainBilin_congr shell123Modes _ _ _ _ hcomp hcomp]
    simp only [abcStrainBilin_add_left_p37, abcStrainBilin_add_right_p37,
               abcStrainBilin_scale_left_p37, abcStrainBilin_scale_right_p37,
               a2AffBasis0_eq_int, a2AffBasis1_eq_int, a2AffBasis2_eq_int,
               strainBilin_eq_int_div4, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
               hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2]
    simp only [show ((48 : Int) : Rat) = 48 from rfl, show ((24 : Int) : Rat) = 24 from rfl, show ((0 : Int) : Rat) = 0 from rfl]
    change _ = 12 * (affineProjField ⟨1, by decide⟩ u (1, 0, 0)).z.re *
      (2 * (affineProjField ⟨1, by decide⟩ u (1, 1, 0)).y.re + (affineProjField ⟨1, by decide⟩ u (1, 1, 0)).z.im)
    grind
  have hsharp : 8 * (M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes (affineProjField ⟨1, by decide⟩ u) *
                     M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes (affineProjField ⟨1, by decide⟩ u)) ≤
                3 * (modeDiss shell123Modes (affineProjField ⟨1, by decide⟩ u) *
                     modeDiss shell123Modes (affineProjField ⟨1, by decide⟩ u)) := by
    rw [hdiss, hprod]
    have hsq1 := rat_sq_nn (c0 * c0 - 4 * (c1 * c1) - 2 * (c2 * c2))
    have hsq2 := rat_sq_nn (c0 * (c1 - c2))
    have hid : 3 * ((12 * (c0 * c0 + 4 * (c1 * c1) + 2 * (c2 * c2))) *
                    (12 * (c0 * c0 + 4 * (c1 * c1) + 2 * (c2 * c2)))) -
               8 * ((12 * c0 * (2 * c1 + c2)) * (12 * c0 * (2 * c1 + c2))) =
               144 * (3 * ((c0 * c0 - 4 * (c1 * c1) - 2 * (c2 * c2)) *
                           (c0 * c0 - 4 * (c1 * c1) - 2 * (c2 * c2))) +
                      16 * ((c0 * (c1 - c2)) * (c0 * (c1 - c2)))) := by grind
    have hnn : 0 ≤ 144 * (3 * ((c0 * c0 - 4 * (c1 * c1) - 2 * (c2 * c2)) *
                               (c0 * c0 - 4 * (c1 * c1) - 2 * (c2 * c2))) +
                          16 * ((c0 * (c1 - c2)) * (c0 * (c1 - c2)))) :=
      Rat.mul_nonneg (by decide)
        (Rat.add_nonneg (Rat.mul_nonneg (by decide) hsq1) (Rat.mul_nonneg (by decide) hsq2))
    grind
  refine ⟨hcomp, hdiss, hprod, hsharp, ?_⟩
  intro nu hnu
  have hd_nn := modeDiss_nonneg_p37 shell123Modes (affineProjField ⟨1, by decide⟩ u)
  have hnu_pos : 0 ≤ nu := by unfold nuCert52 at hnu; grind
  have hnu_diff : 0 ≤ nu - 613 / 1000 := by unfold nuCert52 at hnu; grind
  have hnu_sum : 0 ≤ nu + 613 / 1000 := by unfold nuCert52 at hnu; grind
  have hnu_sq_ge : (613 / 1000 : Rat) * (613 / 1000) ≤ nu * nu := by
    have hm := Rat.mul_nonneg hnu_diff hnu_sum
    have hid : nu * nu - (613 / 1000 : Rat) * (613 / 1000) = (nu - 613 / 1000) * (nu + 613 / 1000) := by grind
    grind
  have h3_le : (3 : Rat) ≤ 8 * ((613 / 1000) * (613 / 1000)) := by grind
  have h8nu : (3 : Rat) ≤ 8 * (nu * nu) := by grind
  let D := modeDiss shell123Modes (affineProjField ⟨1, by decide⟩ u)
  let S := M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes (affineProjField ⟨1, by decide⟩ u)
  have hnd : 0 ≤ nu * D := Rat.mul_nonneg hnu_pos hd_nn
  by_cases hs0 : S ≤ 0
  · grind
  · have hs_pos : 0 < S := by grind
    have hD2 : 0 ≤ D * D := rat_sq_nn D
    have hdiff_sq : 8 * ((nu * D) * (nu * D) - S * S) ≥ 0 := by
      have hm := Rat.mul_nonneg (show 0 ≤ 8 * (nu * nu) - 3 by grind) hD2
      grind
    have hfact : 0 ≤ (nu * D - S) * (nu * D + S) := by grind
    have hsum_pos : 0 < nu * D + S := by grind
    by_cases hneg : 0 ≤ nu * D - S
    · exact hneg
    · have : (nu * D - S) * (nu * D + S) < 0 := by
        have hm := rat_mul_pos_core (show 0 < S - nu * D by grind) hsum_pos
        grind
      grind

/-- (3) Concrete `52D` Serrin coercivity on `shell123Modes` at `ν₀ = 613/1000`
    (`Re₀ = 1000/613 ≈ 1.63132 > 1.616185`) via sparse integer Cholesky +
    strict diagonal dominance certificate (`Q = 1000`, `min_margin = 1,578,557 > 0`). -/
theorem abc_o24_shell123_concrete_52d_serrin_positivity_nu_613_1000
    (u : KVec → C3) (nu : Rat)
    (hnu : nuCert52 ≤ nu)
    (hReal : ∀ q, u (kNeg q) = (u q).conj)
    (hDiv : ∀ q ∈ shell123Modes, kDotC3 q (u q) = CRat.zero) :
    (nu - nuCert52) * modeDiss shell123Modes u ≤
      nu * modeDiss shell123Modes u - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u ∧
    0 ≤ nu * modeDiss shell123Modes u - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u ∧
    ((∃ k ∈ shell123Modes, u k ≠ c3Zero) →
      0 < nu * modeDiss shell123Modes u - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u) := by
  let x : Nat → Rat := coord52 u
  let uRec : KVec → C3 := fun k =>
    (List.range 52).foldr (fun i acc => c3Add (c3Scale (x i) (basisAt52 i k)) acc) c3Zero
  have hrec_eq : ∀ k ∈ shell123Modes, u k = uRec k := by
    have hpos : ∀ p ∈ List.range 13,
        let k0 := (basis52Meta (4 * p)).1
        let b1 := (basis52Meta (4 * p)).2.1
        let b2 := (basis52Meta (4 * p + 2)).2.1
        dot3 k0 b1 = 0 ∧ dot3 k0 b2 = 0 ∧ dot3 b1 b2 = 0 ∧
        0 < b1.1 * b1.1 + b1.2.1 * b1.2.1 + b1.2.2 * b1.2.2 ∧
        0 < b2.1 * b2.1 + b2.2.1 * b2.2.1 + b2.2.2 * b2.2.2 ∧
        k0.1 * (b1.2.1 * b2.2.2 - b1.2.2 * b2.2.1) -
          k0.2.1 * (b1.1 * b2.2.2 - b1.2.2 * b2.1) +
          k0.2.2 * (b1.1 * b2.2.1 - b1.2.1 * b2.1) ≠ 0 := by decide
    have hmem13 : ∀ q0 ∈ shell123Modes, ∃ p ∈ List.range 13,
        let k0 := (basis52Meta (4 * p)).1; q0 = k0 ∨ q0 = kNeg k0 := by decide
    have hk0_in : ∀ p0 ∈ List.range 13, (basis52Meta (4 * p0)).1 ∈ shell123Modes := by decide
    have hmeta4 : ∀ p0 ∈ List.range 13,
        let k_ := (basis52Meta (4 * p0)).1
        let b1_ := (basis52Meta (4 * p0)).2.1
        let b2_ := (basis52Meta (4 * p0 + 2)).2.1
        basis52Meta (4 * p0) = (k_, b1_, false) ∧
        basis52Meta (4 * p0 + 1) = (k_, b1_, true) ∧
        basis52Meta (4 * p0 + 2) = (k_, b2_, false) ∧
        basis52Meta (4 * p0 + 3) = (k_, b2_, true) := by decide
    have honly : ∀ p0 ∈ List.range 13, ∀ i0 ∈ List.range 52,
        i0 ≠ 4 * p0 → i0 ≠ 4 * p0 + 1 → i0 ≠ 4 * p0 + 2 → i0 ≠ 4 * p0 + 3 →
        basis52Int i0 (basis52Meta (4 * p0)).1 = ((0, 0), (0, 0), (0, 0)) := by decide
    have hflt_eq : ∀ p0 ∈ List.range 13,
        (List.range 52).filter (fun i => i == 4 * p0 || i == 4 * p0 + 1 || i == 4 * p0 + 2 || i == 4 * p0 + 3) =
        [4 * p0, 4 * p0 + 1, 4 * p0 + 2, 4 * p0 + 3] := by decide
    have hne_neg : ∀ j ∈ List.range 52, (basis52Meta j).1 ≠ kNeg (basis52Meta j).1 := by decide
    intro q hq
    rcases hmem13 q hq with ⟨p, hp, hqeq⟩
    have hpr := hpos p hp
    let k0 := (basis52Meta (4 * p)).1
    let b1 := (basis52Meta (4 * p)).2.1
    let b2 := (basis52Meta (4 * p + 2)).2.1
    have hd := hDiv k0 (hk0_in p hp)
    simp only [kDotC3, CRat.add, CRat.mul, CRat.zero] at hd
    have hre := orth_exp_3d k0 b1 b2 hpr.1 hpr.2.1 hpr.2.2.1 hpr.2.2.2.1 hpr.2.2.2.2.1 hpr.2.2.2.2.2
      (u k0).x.re (u k0).y.re (u k0).z.re (by have := congrArg CRat.re hd; simp at this; grind)
    have him := orth_exp_3d k0 b1 b2 hpr.1 hpr.2.1 hpr.2.2.1 hpr.2.2.2.1 hpr.2.2.2.2.1 hpr.2.2.2.2.2
      (u k0).x.im (u k0).y.im (u k0).z.im (by have := congrArg CRat.im hd; simp at this; grind)
    have hadd_zero : ∀ v : C3, c3Add c3Zero v = v := fun v => by
      simp only [c3Add, c3Zero, CRat.add, CRat.zero]; apply c3_eq_of_parts <;> grind
    have hfilt : ∀ (ls : List Nat),
        (∀ i ∈ ls, i ≠ 4 * p → i ≠ 4 * p + 1 → i ≠ 4 * p + 2 → i ≠ 4 * p + 3 →
          c3Scale (x i) (basisAt52 i k0) = c3Zero) →
        ls.foldr (fun i acc => c3Add (c3Scale (x i) (basisAt52 i k0)) acc) c3Zero =
        (ls.filter (fun i => i == 4 * p || i == 4 * p + 1 || i == 4 * p + 2 || i == 4 * p + 3)).foldr
          (fun i acc => c3Add (c3Scale (x i) (basisAt52 i k0)) acc) c3Zero := by
      intro ls hls; induction ls with
      | nil => rfl
      | cons a as ih =>
        simp only [List.foldr_cons, List.filter_cons]
        by_cases hf : (a == 4 * p || a == 4 * p + 1 || a == 4 * p + 2 || a == 4 * p + 3) = true
        · simp only [hf, ↓reduceIte, List.foldr_cons]
          rw [ih (fun y hy => hls y (by simp [hy]))]
        · simp only [hf, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hf
          rw [hls a (by simp) hf.1.1.1 hf.1.1.2 hf.1.2 hf.2, hadd_zero,
              ih (fun y hy => hls y (by simp [hy]))]
    have hscale_zero : ∀ r : Rat, c3Scale r c3Zero = c3Zero := fun r => by
      simp only [c3Scale, c3Zero, CRat.zero]
      apply c3_eq_of_parts <;> exact Rat.mul_zero r
    have hrec_k0 : uRec k0 =
        c3Add (c3Scale (x (4 * p)) (basisAt52 (4 * p) k0))
          (c3Add (c3Scale (x (4 * p + 1)) (basisAt52 (4 * p + 1) k0))
            (c3Add (c3Scale (x (4 * p + 2)) (basisAt52 (4 * p + 2) k0))
              (c3Add (c3Scale (x (4 * p + 3)) (basisAt52 (4 * p + 3) k0)) c3Zero))) := by
      have hzero_i : ∀ i ∈ List.range 52, i ≠ 4 * p → i ≠ 4 * p + 1 → i ≠ 4 * p + 2 → i ≠ 4 * p + 3 →
          c3Scale (x i) (basisAt52 i k0) = c3Zero := by
        intro i hi h0 h1 h2 h3
        have hlt : i < 52 := List.mem_range.mp hi
        have hz := honly p hp i hi h0 h1 h2 h3
        unfold basisAt52
        rw [ite_eq_left hlt, hz]
        change c3Scale (x i) c3Zero = c3Zero
        exact hscale_zero (x i)
      unfold uRec
      rw [hfilt (List.range 52) hzero_i, hflt_eq p hp]
      rfl
    have hk0_eq : u k0 = uRec k0 := by
      have hbasis_false : ∀ (i : Nat) (kk bb : KVec), i < 52 → basis52Meta i = (kk, bb, false) →
          basisAt52 i kk = c3IToC3 ((bb.1, 0), (bb.2.1, 0), (bb.2.2, 0)) := by
        intro i kk bb hi hm_eq; unfold basisAt52; rw [ite_eq_left hi]; unfold basis52Int; rw [hm_eq]
        simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      have hbasis_true : ∀ (i : Nat) (kk bb : KVec), i < 52 → basis52Meta i = (kk, bb, true) →
          basisAt52 i kk = c3IToC3 ((0, bb.1), (0, bb.2.1), (0, bb.2.2)) := by
        intro i kk bb hi hm_eq; unfold basisAt52; rw [ite_eq_left hi]; unfold basis52Int; rw [hm_eq]
        simp only [beq_self_eq_true, ↓reduceIte]
      have hcoord_false : ∀ (i : Nat) (kk bb : KVec), basis52Meta i = (kk, bb, false) →
          coord52 u i = ((bb.1 : Rat) * (u kk).x.re + (bb.2.1 : Rat) * (u kk).y.re + (bb.2.2 : Rat) * (u kk).z.re) /
            ((bb.1 * bb.1 + bb.2.1 * bb.2.1 + bb.2.2 * bb.2.2 : Int) : Rat) := by
        intro i kk bb hm_eq; unfold coord52; rw [hm_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hcoord_true : ∀ (i : Nat) (kk bb : KVec), basis52Meta i = (kk, bb, true) →
          coord52 u i = ((bb.1 : Rat) * (u kk).x.im + (bb.2.1 : Rat) * (u kk).y.im + (bb.2.2 : Rat) * (u kk).z.im) /
            ((bb.1 * bb.1 + bb.2.1 * bb.2.1 + bb.2.2 * bb.2.2 : Int) : Rat) := by
        intro i kk bb hm_eq; unfold coord52; rw [hm_eq]; simp only [↓reduceIte]
      rw [hrec_k0]
      have hm := hmeta4 p hp
      have hp_lt := List.mem_range.mp hp
      have hlt0 : 4 * p < 52 := by omega
      have hlt1 : 4 * p + 1 < 52 := by omega
      have hlt2 : 4 * p + 2 < 52 := by omega
      have hlt3 : 4 * p + 3 < 52 := by omega
      rw [hbasis_false (4 * p) k0 b1 hlt0 hm.1,
          hbasis_true (4 * p + 1) k0 b1 hlt1 hm.2.1,
          hbasis_false (4 * p + 2) k0 b2 hlt2 hm.2.2.1,
          hbasis_true (4 * p + 3) k0 b2 hlt3 hm.2.2.2]
      have hx0 : x (4 * p) = _ := hcoord_false (4 * p) k0 b1 hm.1
      have hx1 : x (4 * p + 1) = _ := hcoord_true (4 * p + 1) k0 b1 hm.2.1
      have hx2 : x (4 * p + 2) = _ := hcoord_false (4 * p + 2) k0 b2 hm.2.2.1
      have hx3 : x (4 * p + 3) = _ := hcoord_true (4 * p + 3) k0 b2 hm.2.2.2
      rw [hx0, hx1, hx2, hx3]
      simp only [c3IToC3, c3Add, c3Scale, c3Zero, CRat.add, CRat.zero,
        Rat.intCast_zero, Rat.mul_zero, Rat.add_zero, Rat.zero_add]
      apply c3_eq_of_parts
      · exact hre.1
      · exact him.1
      · exact hre.2.1
      · exact him.2.1
      · exact hre.2.2
      · exact him.2.2
    have hkNeg_inj : ∀ a b : KVec, kNeg a = kNeg b → a = b := by
      intro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h; simp only [kNeg, Prod.mk.injEq] at h ⊢; omega
    have hkNeg_invol : ∀ a : KVec, kNeg (kNeg a) = a := by
      intro ⟨a1, a2, a3⟩; simp only [kNeg, Int.neg_neg]
    rcases hqeq with rfl | rfl
    · exact hk0_eq
    · rw [hReal k0, hk0_eq]
      have hbi : ∀ i < 52, (basisAt52 i k0).conj = basisAt52 i (kNeg k0) := by
        intro i hi
        unfold basisAt52
        rw [ite_eq_left hi, ite_eq_left hi]
        unfold basis52Int
        have hnn : (basis52Meta i).1 ≠ kNeg (basis52Meta i).1 := hne_neg i (List.mem_range.mpr hi)
        rcases hm_i : basis52Meta i with ⟨kk, bb, im⟩
        rw [hm_i] at hnn
        by_cases h1 : k0 = kk
        · have hf1 : (kNeg kk == kk) = false := beq_false_of_ne (Ne.symm hnn)
          simp only [h1, beq_self_eq_true, ↓reduceIte, hf1, Bool.false_eq_true]
          cases im
          · simp only [Bool.false_eq_true, ↓reduceIte, c3IToC3, C3.conj, CRat.conj, Rat.intCast_zero, Rat.neg_zero]
          · simp only [↓reduceIte, c3IToC3, C3.conj, CRat.conj, Rat.intCast_neg, Rat.intCast_zero]
        · by_cases h2 : k0 = kNeg kk
          · have hf1 : (kNeg kk == kk) = false := beq_false_of_ne (Ne.symm hnn)
            simp only [h2, hkNeg_invol, hf1, ↓reduceIte, beq_self_eq_true, Bool.false_eq_true]
            cases im
            · simp only [Bool.false_eq_true, ↓reduceIte, c3IToC3, C3.conj, CRat.conj, Rat.intCast_zero, Rat.neg_zero]
            · simp only [↓reduceIte, c3IToC3, C3.conj, CRat.conj, Rat.intCast_neg, Rat.intCast_zero, Rat.neg_neg]
          · have hf1 : (k0 == kk) = false := beq_false_of_ne h1
            have hf2 : (k0 == kNeg kk) = false := beq_false_of_ne h2
            have hf3 : (kNeg k0 == kk) = false := beq_false_of_ne (fun h => h2 (by rw [← hkNeg_invol k0, h]))
            have hf4 : (kNeg k0 == kNeg kk) = false := beq_false_of_ne (fun h => h1 (hkNeg_inj k0 kk h))
            simp only [hf1, hf2, hf3, hf4, ↓reduceIte, Bool.false_eq_true, c3IToC3, C3.conj, CRat.conj, Rat.intCast_zero, Rat.neg_zero]
      have hgen : ∀ l : List Nat, (∀ i ∈ l, i < 52) →
          (l.foldr (fun i acc => c3Add (c3Scale (x i) (basisAt52 i k0)) acc) c3Zero).conj =
          l.foldr (fun i acc => c3Add (c3Scale (x i) (basisAt52 i (kNeg k0))) acc) c3Zero := by
        have hzc : c3Zero.conj = c3Zero := by
          simp only [c3Zero, C3.conj, CRat.conj, CRat.zero, Rat.neg_zero]
        have hsc : ∀ (a : Rat) (w : C3), (c3Scale a w).conj = c3Scale a w.conj := fun a w => by
          simp only [c3Scale, C3.conj, CRat.conj, Rat.mul_neg]
        have had : ∀ (w1 w2 : C3), (c3Add w1 w2).conj = c3Add w1.conj w2.conj := fun w1 w2 => by
          have hna : ∀ (p q : Rat), -(p + q) = -p + -q := fun p q => by grind
          simp only [c3Add, C3.conj, CRat.conj, CRat.add, hna]
        intro l hl; induction l with
        | nil => exact hzc
        | cons i is ih =>
          simp only [List.foldr_cons]
          rw [had, hsc, hbi i (hl i (by simp)), ih (fun j hj => hl j (by simp [hj]))]
      exact hgen (List.range 52) (fun i hi => List.mem_range.mp hi)
  -- Dissipation quadratic form
  have hmodeDiss_eq : modeDiss shell123Modes u =
      sumNat 52 (fun i => (dEntry52 i : Rat) * (x i * x i)) := by
    unfold modeDiss
    rw [modeDissInner_congr shell123Modes u uRec u uRec hrec_eq hrec_eq]
    have hfold_l : ∀ (l1 : List Nat),
        modeDissInner shell123Modes
          (fun k => l1.foldr (fun i acc => c3Add (c3Scale (x i) (basisAt52 i k)) acc) c3Zero)
          (fun k => l1.foldr (fun i acc => c3Add (c3Scale (x i) (basisAt52 i k)) acc) c3Zero) =
        l1.foldr (fun i acc => l1.foldr (fun j acc2 =>
          x i * x j * modeDissInner shell123Modes (basisAt52 i) (basisAt52 j) + acc2) acc) 0 := by
      have hgen : ∀ (l1 l2 : List Nat),
          modeDissInner shell123Modes
            (fun k => l1.foldr (fun i acc => c3Add (c3Scale (x i) (basisAt52 i k)) acc) c3Zero)
            (fun k => l2.foldr (fun j acc => c3Add (c3Scale (x j) (basisAt52 j k)) acc) c3Zero) =
          l1.foldr (fun i acc => l2.foldr (fun j acc2 =>
            x i * x j * modeDissInner shell123Modes (basisAt52 i) (basisAt52 j) + acc2) acc) 0 := by
        intro l1 l2; induction l1 with
        | nil =>
          unfold modeDissInner; simp only [List.foldr_nil, c3RealInner, c3Zero, CRat.zero, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
          have hfz : ∀ ls : List KVec, ls.foldr (fun _ acc => (0 : Rat) + acc) 0 = 0 := fun ls => by
            induction ls with | nil => rfl | cons _ _ ih => rw [List.foldr_cons, Rat.zero_add]; exact ih
          exact hfz shell123Modes
        | cons i is ihi =>
          simp only [List.foldr_cons, modeDissInner_add_left, modeDissInner_scale_left, ihi]
          clear ihi
          have hi_r : ∀ (ys : List Nat) (b : Rat),
              x i * modeDissInner shell123Modes (basisAt52 i)
                (fun k => ys.foldr (fun j acc => c3Add (c3Scale (x j) (basisAt52 j k)) acc) c3Zero) + b =
              ys.foldr (fun j acc2 =>
                x i * x j * modeDissInner shell123Modes (basisAt52 i) (basisAt52 j) + acc2) b := by
            intro ys; induction ys with
            | nil =>
              intro b; unfold modeDissInner; simp only [List.foldr_nil, c3RealInner, c3Zero, CRat.zero, Rat.mul_zero, Rat.add_zero]
              have hfz : ∀ ls : List KVec, ls.foldr (fun _ acc => (0 : Rat) + acc) 0 = 0 := fun ls => by
                induction ls with | nil => rfl | cons _ _ ih => rw [List.foldr_cons, Rat.zero_add]; exact ih
              rw [hfz shell123Modes, Rat.mul_zero, Rat.zero_add]
            | cons j js ihj =>
              intro b; simp only [List.foldr_cons, modeDissInner_add_right, modeDissInner_scale_right]
              rw [show x i * (x j * modeDissInner shell123Modes (basisAt52 i) (basisAt52 j) +
                    modeDissInner shell123Modes (basisAt52 i)
                      (fun k => js.foldr (fun j acc => c3Add (c3Scale (x j) (basisAt52 j k)) acc) c3Zero)) + b =
                  x i * x j * modeDissInner shell123Modes (basisAt52 i) (basisAt52 j) +
                    (x i * modeDissInner shell123Modes (basisAt52 i)
                      (fun k => js.foldr (fun j acc => c3Add (c3Scale (x j) (basisAt52 j k)) acc) c3Zero) + b)
                  from by grind, ihj b]
          exact hi_r l2 _
      intro l1; exact hgen l1 l1
    rw [hfold_l (List.range 52)]
    have hsum_eq :
        (List.range 52).foldr (fun i acc => (List.range 52).foldr (fun j acc2 =>
          x i * x j * modeDissInner shell123Modes (basisAt52 i) (basisAt52 j) + acc2) acc) 0 =
        sumNat 52 (fun i => sumNat 52 (fun j =>
          x i * x j * modeDissInner shell123Modes (basisAt52 i) (basisAt52 j))) := by
      unfold sumNat
      have hgen : ∀ (l1 : List Nat),
          l1.foldr (fun i acc => (List.range 52).foldr (fun j acc2 =>
            x i * x j * modeDissInner shell123Modes (basisAt52 i) (basisAt52 j) + acc2) acc) 0 =
          l1.foldr (fun i acc => (List.range 52).foldr (fun j acc2 =>
            x i * x j * modeDissInner shell123Modes (basisAt52 i) (basisAt52 j) + acc2) 0 + acc) 0 := by
        intro l1; induction l1 with
        | nil => rfl
        | cons i is ih =>
          simp only [List.foldr_cons]; rw [ih]
          have hsh : ∀ (ys : List Nat) (b : Rat),
              ys.foldr (fun j acc2 => x i * x j * modeDissInner shell123Modes (basisAt52 i) (basisAt52 j) + acc2) b =
              ys.foldr (fun j acc2 => x i * x j * modeDissInner shell123Modes (basisAt52 i) (basisAt52 j) + acc2) 0 + b := by
            intro ys b; induction ys with
            | nil => simp only [List.foldr_nil, Rat.zero_add]
            | cons j js ihj => simp only [List.foldr_cons, ihj]; grind
          exact hsh (List.range 52) _
      exact hgen (List.range 52)
    rw [hsum_eq]
    have hdiag_d : ∀ i < 52, ∀ j < 52,
        modeDissInner shell123Modes (basisAt52 i) (basisAt52 j) =
        if j == i then (dEntry52 i : Rat) else 0 := by
      intro i hi j hj
      have hsupp : ∀ (a : Nat), a < 52 → ∀ (b : Nat), b < 52 →
          dissInnerInt (basis52Int a) (basis52Int b) = basis52DissPairInt a b := by
        intro a ha b hb
        have hmeta_mem : ∀ p ∈ List.range 52,
            (basis52Meta p).1 ∈ shell123Modes ∧
            kNeg (basis52Meta p).1 ∈ shell123Modes ∧
            (basis52Meta p).1 ≠ kNeg (basis52Meta p).1 := by decide
        have hpair_disj : ∀ p ∈ List.range 52, ∀ q ∈ List.range 52,
            (basis52Meta p).1 ≠ (basis52Meta q).1 →
            (basis52Meta p).1 ≠ kNeg (basis52Meta q).1 := by decide
        have ⟨hki_in, hnki_in, hki_ne⟩ := hmeta_mem a (List.mem_range.mpr ha)
        let ki := (basis52Meta a).1
        let kj := (basis52Meta b).1
        have hzero_out : ∀ k : KVec, k ≠ ki → k ≠ kNeg ki → basis52Int a k = ((0, 0), (0, 0), (0, 0)) := by
          intro k h1 h2; unfold basis52Int
          have h1' : (k == (basis52Meta a).1) = false := beq_false_of_ne h1
          have h2' : (k == kNeg (basis52Meta a).1) = false := beq_false_of_ne h2
          simp only [h1', h2', Bool.false_eq_true, ↓reduceIte]
        have hfold_filt : ∀ (ls : List KVec) (acc : Int),
            ls.foldl (fun s k => s + kNormSq k * c3IRealInner (basis52Int a k) (basis52Int b k)) acc =
            (ls.filter (fun k => k == ki || k == kNeg ki)).foldl
              (fun s k => s + kNormSq k * c3IRealInner (basis52Int a k) (basis52Int b k)) acc := by
          intro ls; induction ls with
          | nil => intro acc; rfl
          | cons k ks ih =>
            intro acc; simp only [List.foldl_cons, List.filter_cons]
            by_cases hf : (k == ki || k == kNeg ki) = true
            · simp only [hf, ↓reduceIte, List.foldl_cons]; exact ih _
            · simp only [hf, Bool.false_eq_true, ↓reduceIte]
              simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hf
              rw [hzero_out k hf.1 hf.2]; simp [c3IRealInner]; exact ih acc
        have hflt_perm : List.Perm (shell123Modes.filter (fun k => k == ki || k == kNeg ki)) [ki, kNeg ki] := by
          have hnd1 : (shell123Modes.filter (fun k => k == ki || k == kNeg ki)).Nodup :=
            nodup_filter_p37 _ (by decide)
          have hnd2 : ([ki, kNeg ki] : List KVec).Nodup := List.nodup_cons.mpr ⟨by simp only [List.mem_singleton]; exact hki_ne, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
          have hsub : ∀ k ∈ shell123Modes.filter (fun k => k == ki || k == kNeg ki), k ∈ [ki, kNeg ki] := by
            intro k hk
            have hf := (List.mem_filter.mp hk).2
            simp only [Bool.or_eq_true, beq_iff_eq] at hf
            simp [hf]
          have hsub2 : ∀ k ∈ ([ki, kNeg ki] : List KVec), k ∈ shell123Modes.filter (fun k => k == ki || k == kNeg ki) := by
            intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl
            · exact List.mem_filter.mpr ⟨hki_in, by simp⟩
            · exact List.mem_filter.mpr ⟨hnki_in, by simp⟩
          have hlen : (shell123Modes.filter (fun k => k == ki || k == kNeg ki)).length = ([ki, kNeg ki] : List KVec).length := by
            have h1 := nodup_len_le_of_subset_p37 _ _ hnd1 hsub
            have h2 := nodup_len_le_of_subset_p37 _ _ hnd2 hsub2
            omega
          exact perm_of_nodup_len_sub_p37 _ _ hnd1 hnd2 hlen hsub
        have hfold_perm : ∀ (l1 l2 : List KVec), List.Perm l1 l2 →
            ∀ acc : Int,
              l1.foldl (fun s k => s + kNormSq k * c3IRealInner (basis52Int a k) (basis52Int b k)) acc =
              l2.foldl (fun s k => s + kNormSq k * c3IRealInner (basis52Int a k) (basis52Int b k)) acc := by
          intro l1 l2 hp; induction hp with
          | nil => intro _; rfl
          | cons _ _ ih => intro acc; simp only [List.foldl_cons]; exact ih _
          | swap _ _ _ => intro acc; simp only [List.foldl_cons]; congr 1; omega
          | trans _ _ ih1 ih2 => intro acc; exact (ih1 acc).trans (ih2 acc)
        unfold dissInnerInt basis52DissPairInt
        rw [hfold_filt shell123Modes 0, hfold_perm _ _ hflt_perm 0]
        simp only [List.foldl_cons, List.foldl_nil]
        have hnorm_neg : kNormSq (kNeg ki) = kNormSq ki := by simp [kNormSq, kNeg]; grind
        by_cases heq : ki = kj
        · have hbe : (ki == kj) = true := beq_iff_eq.mpr heq
          rw [show (ki == kj) = true from hbe]; simp only [↓reduceIte]
          have hinner_neg : c3IRealInner (basis52Int a (kNeg ki)) (basis52Int b (kNeg ki)) =
              c3IRealInner (basis52Int a ki) (basis52Int b ki) := by
            unfold basis52Int
            have hb1 : (basis52Meta b).1 = ki := heq.symm
            simp only [hb1, beq_self_eq_true, ↓reduceIte]
            cases (basis52Meta a).2.2 <;> cases (basis52Meta b).2.2 <;> (simp only [c3IRealInner, Bool.false_eq_true, ↓reduceIte]; grind)
          rw [hnorm_neg, hinner_neg]; grind
        · have hne_neg_kj : ki ≠ kNeg kj := hpair_disj a (List.mem_range.mpr ha) b (List.mem_range.mpr hb) heq
          have hne_neg_neg : kNeg ki ≠ kj := fun h => hne_neg_kj (by
            have : ∀ p q : KVec, kNeg p = q → p = kNeg q := fun ⟨a1,a2,a3⟩ ⟨b1,b2,b3⟩ h' => by simp only [kNeg, Prod.mk.injEq] at h' ⊢; omega
            exact this ki kj h)
          have hne_neg_neg2 : kNeg ki ≠ kNeg kj := fun h => heq (by
            have : ∀ p q : KVec, kNeg p = kNeg q → p = q := fun ⟨a1,a2,a3⟩ ⟨b1,b2,b3⟩ h' => by simp only [kNeg, Prod.mk.injEq] at h' ⊢; omega
            exact this ki kj h)
          have hz1 : basis52Int b ki = ((0, 0), (0, 0), (0, 0)) := by
            unfold basis52Int
            have hb1 : (ki == (basis52Meta b).1) = false := beq_false_of_ne heq
            have hb2 : (ki == kNeg (basis52Meta b).1) = false := beq_false_of_ne hne_neg_kj
            simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
          have hz2 : basis52Int b (kNeg ki) = ((0, 0), (0, 0), (0, 0)) := by
            unfold basis52Int
            have hb1 : (kNeg ki == (basis52Meta b).1) = false := beq_false_of_ne hne_neg_neg
            have hb2 : (kNeg ki == kNeg (basis52Meta b).1) = false := beq_false_of_ne hne_neg_neg2
            simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
          rw [hz1, hz2]; simp [c3IRealInner]
      have hbi_eq : basisAt52 i = fun k => c3IToC3 (basis52Int i k) := by funext k; unfold basisAt52; exact ite_eq_left hi
      have hbj_eq : basisAt52 j = fun k => c3IToC3 (basis52Int j k) := by funext k; unfold basisAt52; exact ite_eq_left hj
      rw [hbi_eq, hbj_eq, dissInner_eq_int, hsupp i hi j hj, basis52_diss_orth hi hj]
      by_cases hij : i = j
      · subst hij; simp
      · have h1 : (i == j) = false := beq_false_of_ne hij
        have h2 : (j == i) = false := beq_false_of_ne (Ne.symm hij)
        simp [h1, h2]
    apply sumNat_congr; intro i hi
    calc sumNat 52 (fun j => x i * x j * modeDissInner shell123Modes (basisAt52 i) (basisAt52 j))
        = sumNat 52 (fun j => if j == i then (dEntry52 i : Rat) * (x i * x i) else 0) := by
          apply sumNat_congr; intro j hj
          rw [hdiag_d i hi j hj]
          by_cases hij : j == i
          · have heq := beq_iff_eq.mp hij; subst heq; simp only [beq_self_eq_true, ↓reduceIte]; grind
          · simp [hij]
      _ = (dEntry52 i : Rat) * (x i * x i) := sumNat_ite_eq 52 i hi _
  -- ABC strain quadratic form
  have habc_eq : 4 * M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u =
      sumNat 52 (fun i => sumNat 52 (fun j => (s4Entry52 i j : Rat) * x i * x j)) := by
    unfold M6Part36O24ConcreteABCProductionShell123.abcStrainQuad
    rw [abcStrainBilin_congr shell123Modes u uRec u uRec hrec_eq hrec_eq]
    have hfold_s : ∀ (l1 l2 : List Nat),
        abcStrainBilin shell123Modes
          (fun k => l1.foldr (fun i acc => c3Add (c3Scale (x i) (basisAt52 i k)) acc) c3Zero)
          (fun k => l2.foldr (fun j acc => c3Add (c3Scale (x j) (basisAt52 j k)) acc) c3Zero) =
        l1.foldr (fun i acc => l2.foldr (fun j acc2 =>
          x i * x j * abcStrainBilin shell123Modes (basisAt52 i) (basisAt52 j) + acc2) acc) 0 := by
      intro l1 l2; induction l1 with
      | nil =>
        have hz := abcStrainBilin_scale_left_p37 shell123Modes 0 (fun _ => c3Zero)
          (fun k => l2.foldr (fun j acc => c3Add (c3Scale (x j) (basisAt52 j k)) acc) c3Zero)
        have hcz : (fun _ : KVec => c3Scale 0 c3Zero) = (fun _ => c3Zero) := by
          funext _; simp [c3Scale, c3Zero, CRat.zero]
        rw [hcz] at hz; simp only [List.foldr_nil]; rw [hz]; grind
      | cons i is ihi =>
        simp only [List.foldr_cons, abcStrainBilin_add_left_p37, abcStrainBilin_scale_left_p37, ihi]
        clear ihi
        have hi_r : ∀ (ys : List Nat) (b : Rat),
            x i * abcStrainBilin shell123Modes (basisAt52 i)
              (fun k => ys.foldr (fun j acc => c3Add (c3Scale (x j) (basisAt52 j k)) acc) c3Zero) + b =
            ys.foldr (fun j acc2 =>
              x i * x j * abcStrainBilin shell123Modes (basisAt52 i) (basisAt52 j) + acc2) b := by
          intro ys; induction ys with
          | nil =>
            intro b
            have hz := abcStrainBilin_scale_right_p37 shell123Modes 0 (basisAt52 i) (fun _ => c3Zero)
            have hcz : (fun _ : KVec => c3Scale 0 c3Zero) = (fun _ => c3Zero) := by
              funext _; simp [c3Scale, c3Zero, CRat.zero]
            rw [hcz] at hz; simp only [List.foldr_nil]; rw [hz]; grind
          | cons j js ihj =>
            intro b; simp only [List.foldr_cons, abcStrainBilin_add_right_p37, abcStrainBilin_scale_right_p37]
            rw [show x i * (x j * abcStrainBilin shell123Modes (basisAt52 i) (basisAt52 j) +
                  abcStrainBilin shell123Modes (basisAt52 i)
                    (fun k => js.foldr (fun j acc => c3Add (c3Scale (x j) (basisAt52 j k)) acc) c3Zero)) + b =
                x i * x j * abcStrainBilin shell123Modes (basisAt52 i) (basisAt52 j) +
                  (x i * abcStrainBilin shell123Modes (basisAt52 i)
                    (fun k => js.foldr (fun j acc => c3Add (c3Scale (x j) (basisAt52 j k)) acc) c3Zero) + b)
                from by grind, ihj b]
        exact hi_r l2 _
    rw [hfold_s (List.range 52) (List.range 52)]
    have hsum_eq :
        (List.range 52).foldr (fun i acc => (List.range 52).foldr (fun j acc2 =>
          x i * x j * abcStrainBilin shell123Modes (basisAt52 i) (basisAt52 j) + acc2) acc) 0 =
        sumNat 52 (fun i => sumNat 52 (fun j =>
          x i * x j * abcStrainBilin shell123Modes (basisAt52 i) (basisAt52 j))) := by
      unfold sumNat
      have hgen : ∀ (l1 : List Nat),
          l1.foldr (fun i acc => (List.range 52).foldr (fun j acc2 =>
            x i * x j * abcStrainBilin shell123Modes (basisAt52 i) (basisAt52 j) + acc2) acc) 0 =
          l1.foldr (fun i acc => (List.range 52).foldr (fun j acc2 =>
            x i * x j * abcStrainBilin shell123Modes (basisAt52 i) (basisAt52 j) + acc2) 0 + acc) 0 := by
        intro l1; induction l1 with
        | nil => rfl
        | cons i is ih =>
          simp only [List.foldr_cons]; rw [ih]
          have hsh : ∀ (ys : List Nat) (b : Rat),
              ys.foldr (fun j acc2 => x i * x j * abcStrainBilin shell123Modes (basisAt52 i) (basisAt52 j) + acc2) b =
              ys.foldr (fun j acc2 => x i * x j * abcStrainBilin shell123Modes (basisAt52 i) (basisAt52 j) + acc2) 0 + b := by
            intro ys b; induction ys with
            | nil => simp only [List.foldr_nil, Rat.zero_add]
            | cons j js ihj => simp only [List.foldr_cons, ihj]; grind
          exact hsh (List.range 52) _
      exact hgen (List.range 52)
    rw [hsum_eq, ← sumNat_mul_left]
    have hstrain_match : ∀ i < 52, ∀ j < 52,
        4 * abcStrainBilin shell123Modes (basisAt52 i) (basisAt52 j) = (s4Entry52 i j : Rat) := by
      intro i hi j hj
      have hpair : strainBilinInt (basis52Int i) (basis52Int j) = basis52StrainPairInt i j := by
        have hmeta_mem : ∀ p ∈ List.range 52,
            (basis52Meta p).1 ∈ shell123Modes ∧
            kNeg (basis52Meta p).1 ∈ shell123Modes ∧
            (basis52Meta p).1 ≠ kNeg (basis52Meta p).1 := by decide
        have ⟨hki_in, hnki_in, hki_ne⟩ := hmeta_mem i (List.mem_range.mpr hi)
        have ⟨hkj_in, hnkj_in, _⟩ := hmeta_mem j (List.mem_range.mpr hj)
        let ki := (basis52Meta i).1
        let kj := (basis52Meta j).1
        have hzi : ∀ k : KVec, k ≠ ki → k ≠ kNeg ki → basis52Int i k = ((0, 0), (0, 0), (0, 0)) := by
          intro k h1 h2; unfold basis52Int
          have h1' : (k == (basis52Meta i).1) = false := beq_false_of_ne h1
          have h2' : (k == kNeg (basis52Meta i).1) = false := beq_false_of_ne h2
          simp only [h1', h2', Bool.false_eq_true, ↓reduceIte]
        have hzj : ∀ k : KVec, k ≠ kj → k ≠ kNeg kj → basis52Int j k = ((0, 0), (0, 0), (0, 0)) := by
          intro k h1 h2; unfold basis52Int
          have h1' : (k == (basis52Meta j).1) = false := beq_false_of_ne h1
          have h2' : (k == kNeg (basis52Meta j).1) = false := beq_false_of_ne h2
          simp only [h1', h2', Bool.false_eq_true, ↓reduceIte]
        have hinner_eq : ∀ (k : KVec) (ps : List KVec) (acc : Int),
            ps.foldl (fun a2 p =>
              if kSub k p ∈ shell123Modes then
                a2 + c3IRealInner (basis52Int i k) (cMatMulC3I (strainABCInt p) (basis52Int j (kSub k p)))
              else a2) acc =
            ps.foldl (fun a2 p =>
              if kSub k p == kj || kSub k p == kNeg kj then
                a2 + c3IRealInner (basis52Int i k) (cMatMulC3I (strainABCInt p) (basis52Int j (kSub k p)))
              else a2) acc := by
          intro k ps; induction ps with
          | nil => intro _; rfl
          | cons p ps ih =>
            intro acc; simp only [List.foldl_cons]
            by_cases h1 : (kSub k p == kj || kSub k p == kNeg kj) = true
            · have hm : kSub k p ∈ shell123Modes := by
                simp only [Bool.or_eq_true, beq_iff_eq] at h1
                rcases h1 with h | h <;> rw [h]
                · exact hkj_in
                · exact hnkj_in
              simp only [hm, h1, ↓reduceIte]; exact ih _
            · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h1
              simp only [show (kSub k p == kj || kSub k p == kNeg kj) = false from by
                simp [beq_false_of_ne h1.1, beq_false_of_ne h1.2]]
              by_cases hm : kSub k p ∈ shell123Modes
              · simp only [hm, ↓reduceIte, hzj (kSub k p) h1.1 h1.2]
                have hzero_mat : ∀ M : CMat3I, cMatMulC3I M ((0, 0), (0, 0), (0, 0)) = ((0, 0), (0, 0), (0, 0)) := fun M => by simp [cMatMulC3I, ciAdd, ciMul]
                rw [hzero_mat]; simp only [c3IRealInner, Int.mul_zero, Int.add_zero]; exact ih acc
              · simp only [hm, ↓reduceIte]; exact ih acc
        have hfold_filt : ∀ (ls : List KVec) (acc : Int),
            ls.foldl (fun a k =>
              shell1Modes.foldl (fun a2 p =>
                if kSub k p == kj || kSub k p == kNeg kj then
                  a2 + c3IRealInner (basis52Int i k) (cMatMulC3I (strainABCInt p) (basis52Int j (kSub k p)))
                else a2) a) acc =
            (ls.filter (fun k => k == ki || k == kNeg ki)).foldl (fun a k =>
              shell1Modes.foldl (fun a2 p =>
                if kSub k p == kj || kSub k p == kNeg kj then
                  a2 + c3IRealInner (basis52Int i k) (cMatMulC3I (strainABCInt p) (basis52Int j (kSub k p)))
                else a2) a) acc := by
          intro ls; induction ls with
          | nil => intro _; rfl
          | cons k ks ih =>
            intro acc; simp only [List.foldl_cons, List.filter_cons]
            by_cases hf : (k == ki || k == kNeg ki) = true
            · simp only [hf, ↓reduceIte, List.foldl_cons]; exact ih _
            · simp only [hf, Bool.false_eq_true, ↓reduceIte]
              simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hf
              have hzero_p : ∀ (ps : List KVec) (a : Int),
                  ps.foldl (fun a2 p =>
                    if kSub k p == kj || kSub k p == kNeg kj then
                      a2 + c3IRealInner (basis52Int i k) (cMatMulC3I (strainABCInt p) (basis52Int j (kSub k p)))
                    else a2) a = a := by
                intro ps; induction ps with
                | nil => intro _; rfl
                | cons p ps ihp =>
                  intro a; simp only [List.foldl_cons]
                  have hstep0 : (if (kSub k p == kj || kSub k p == kNeg kj) = true then
                      a + c3IRealInner (basis52Int i k) (cMatMulC3I (strainABCInt p) (basis52Int j (kSub k p)))
                    else a) = a := by
                    rw [hzi k hf.1 hf.2]
                    by_cases hc : (kSub k p == kj || kSub k p == kNeg kj) = true
                    · simp only [hc, ↓reduceIte, c3IRealInner, Int.zero_mul, Int.add_zero]
                    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
                  rw [hstep0]; exact ihp a
              rw [hzero_p]; exact ih acc
        have hflt_perm : List.Perm (shell123Modes.filter (fun k => k == ki || k == kNeg ki)) [ki, kNeg ki] := by
          have hnd1 : (shell123Modes.filter (fun k => k == ki || k == kNeg ki)).Nodup :=
            nodup_filter_p37 _ (by decide)
          have hnd2 : ([ki, kNeg ki] : List KVec).Nodup := List.nodup_cons.mpr ⟨by simp only [List.mem_singleton]; exact hki_ne, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
          have hsub : ∀ k ∈ shell123Modes.filter (fun k => k == ki || k == kNeg ki), k ∈ [ki, kNeg ki] := by
            intro k hk; have hf := (List.mem_filter.mp hk).2
            simp only [Bool.or_eq_true, beq_iff_eq] at hf; simp [hf]
          have hsub2 : ∀ k ∈ ([ki, kNeg ki] : List KVec), k ∈ shell123Modes.filter (fun k => k == ki || k == kNeg ki) := by
            intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl
            · exact List.mem_filter.mpr ⟨hki_in, by simp⟩
            · exact List.mem_filter.mpr ⟨hnki_in, by simp⟩
          have hlen : (shell123Modes.filter (fun k => k == ki || k == kNeg ki)).length = ([ki, kNeg ki] : List KVec).length := by
            have h1 := nodup_len_le_of_subset_p37 _ _ hnd1 hsub
            have h2 := nodup_len_le_of_subset_p37 _ _ hnd2 hsub2
            omega
          exact perm_of_nodup_len_sub_p37 _ _ hnd1 hnd2 hlen hsub
        have hstep_add : ∀ (k : KVec) (ps : List KVec) (a : Int),
            ps.foldl (fun a2 p =>
              if kSub k p == kj || kSub k p == kNeg kj then
                a2 + c3IRealInner (basis52Int i k) (cMatMulC3I (strainABCInt p) (basis52Int j (kSub k p)))
              else a2) a =
            a + ps.foldl (fun a2 p =>
              if kSub k p == kj || kSub k p == kNeg kj then
                a2 + c3IRealInner (basis52Int i k) (cMatMulC3I (strainABCInt p) (basis52Int j (kSub k p)))
              else a2) 0 := by
          intro k ps; induction ps with
          | nil => intro a; simp
          | cons p ps ih =>
            intro a; simp only [List.foldl_cons]
            by_cases hc : kSub k p == kj || kSub k p == kNeg kj
            · simp only [hc, ↓reduceIte]; rw [ih, ih (0 + _)]; omega
            · simp only [hc]; exact ih a
        have hfold_perm : ∀ (l1 l2 : List KVec), List.Perm l1 l2 → ∀ acc : Int,
            l1.foldl (fun a k =>
              shell1Modes.foldl (fun a2 p =>
                if kSub k p == kj || kSub k p == kNeg kj then
                  a2 + c3IRealInner (basis52Int i k) (cMatMulC3I (strainABCInt p) (basis52Int j (kSub k p)))
                else a2) a) acc =
            l2.foldl (fun a k =>
              shell1Modes.foldl (fun a2 p =>
                if kSub k p == kj || kSub k p == kNeg kj then
                  a2 + c3IRealInner (basis52Int i k) (cMatMulC3I (strainABCInt p) (basis52Int j (kSub k p)))
                else a2) a) acc := by
          intro l1 l2 hp; induction hp with
          | nil => intro _; rfl
          | cons _ _ ih => intro acc; simp only [List.foldl_cons]; exact ih _
          | swap x y _ =>
            intro acc; simp only [List.foldl_cons]
            rw [hstep_add x shell1Modes acc, hstep_add y shell1Modes (acc + _), hstep_add y shell1Modes acc, hstep_add x shell1Modes (acc + _)]; congr 1; omega
          | trans _ _ ih1 ih2 => intro acc; exact (ih1 acc).trans (ih2 acc)
        unfold strainBilinInt basis52StrainPairInt
        have hrep : ∀ (ls : List KVec) (acc : Int),
            ls.foldl (fun a k =>
              shell1Modes.foldl (fun a2 p =>
                if kSub k p ∈ shell123Modes then
                  a2 + c3IRealInner (basis52Int i k) (cMatMulC3I (strainABCInt p) (basis52Int j (kSub k p)))
                else a2) a) acc =
            ls.foldl (fun a k =>
              shell1Modes.foldl (fun a2 p =>
                if kSub k p == kj || kSub k p == kNeg kj then
                  a2 + c3IRealInner (basis52Int i k) (cMatMulC3I (strainABCInt p) (basis52Int j (kSub k p)))
                else a2) a) acc := by
          intro ls; induction ls with
          | nil => intro _; rfl
          | cons k ks ih => intro acc; simp only [List.foldl_cons]; rw [hinner_eq k shell1Modes acc]; exact ih _
        rw [hrep shell123Modes 0, hfold_filt shell123Modes 0, hfold_perm _ _ hflt_perm 0]
      have hbi_eq : basisAt52 i = fun k => c3IToC3 (basis52Int i k) := by funext k; unfold basisAt52; exact ite_eq_left hi
      have hbj_eq : basisAt52 j = fun k => c3IToC3 (basis52Int j k) := by funext k; unfold basisAt52; exact ite_eq_left hj
      rw [hbi_eq, hbj_eq, strainBilin_eq_int_div4, hpair, basis52_s4_match hi hj]; grind
    apply sumNat_congr; intro i hi
    rw [← sumNat_mul_left]
    apply sumNat_congr; intro j hj
    have := hstrain_match i hi j hj; grind
  -- Combine Cholesky + DD certificate: Q² * 4000 * (ν₀ D - S) = xᵀ L Lᵀ x + xᵀ R x
  have hM_decomp :
      (qScale52 * qScale52 : Rat) * (4000 * (nuCert52 * modeDiss shell123Modes u - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u)) =
      sumNat 52 (fun i => sumNat 52 (fun j =>
        (sparseDot (lRow52 i) (lRow52 j) : Rat) * x i * x j)) +
      sumNat 52 (fun i => sumNat 52 (fun j => (rEntry52 i j : Rat) * x i * x j)) := by
    have hrhs :
        sumNat 52 (fun i => sumNat 52 (fun j =>
          (sparseDot (lRow52 i) (lRow52 j) : Rat) * x i * x j)) +
        sumNat 52 (fun i => sumNat 52 (fun j => (rEntry52 i j : Rat) * x i * x j)) =
        (qScale52 * qScale52 : Rat) *
          (2452 * sumNat 52 (fun i => (dEntry52 i : Rat) * (x i * x i)) -
           1000 * sumNat 52 (fun i => sumNat 52 (fun j => (s4Entry52 i j : Rat) * x i * x j))) := by
      rw [← sumNat_add]
      have h1 : ∀ i < 52,
          sumNat 52 (fun j => (sparseDot (lRow52 i) (lRow52 j) : Rat) * x i * x j) +
          sumNat 52 (fun j => (rEntry52 i j : Rat) * x i * x j) =
          (qScale52 * qScale52 : Rat) * (2452 * (dEntry52 i : Rat) * (x i * x i)) -
          (qScale52 * qScale52 : Rat) * (1000 * sumNat 52 (fun j => (s4Entry52 i j : Rat) * x i * x j)) := by
        intro i hi
        rw [← sumNat_add]
        calc sumNat 52 (fun j =>
               (sparseDot (lRow52 i) (lRow52 j) : Rat) * x i * x j +
               (rEntry52 i j : Rat) * x i * x j)
            = sumNat 52 (fun j =>
                (if j == i then (qScale52 * qScale52 : Rat) * (2452 * (dEntry52 i : Rat) * (x i * x i)) else 0) -
                (qScale52 * qScale52 : Rat) * (1000 * ((s4Entry52 i j : Rat) * x i * x j))) := by
              apply sumNat_congr; intro j _
              simp only [rEntry52, Rat.intCast_sub, Rat.intCast_mul]
              by_cases hij : j == i
              · have heq := beq_iff_eq.mp hij; subst heq; simp only [beq_self_eq_true, ↓reduceIte]; grind
              · have hne : (i == j) = false := beq_false_of_ne (Ne.symm (fun h => hij (by simp [h])))
                simp only [hij, hne]; grind
          _ = sumNat 52 (fun j => if j == i then (qScale52 * qScale52 : Rat) * (2452 * (dEntry52 i : Rat) * (x i * x i)) else 0) -
              sumNat 52 (fun j => (qScale52 * qScale52 : Rat) * (1000 * ((s4Entry52 i j : Rat) * x i * x j))) :=
            sumNat_sub 52 _ _
          _ = _ := by
              rw [sumNat_ite_eq 52 i hi _, sumNat_mul_left, sumNat_mul_left]
      calc _ = sumNat 52 (fun i =>
                (qScale52 * qScale52 : Rat) * (2452 * (dEntry52 i : Rat) * (x i * x i)) -
                (qScale52 * qScale52 : Rat) * (1000 * sumNat 52 (fun j => (s4Entry52 i j : Rat) * x i * x j))) :=
            sumNat_congr 52 _ _ h1
        _ = _ := by
            have hms : ∀ a b c : Rat, a * (b - c) = a * b - a * c := fun _ _ _ => by grind
            rw [sumNat_sub, sumNat_mul_left, sumNat_mul_left, ← hms]
            congr 1
            have hml : sumNat 52 (fun i => 2452 * (dEntry52 i : Rat) * (x i * x i)) =
                sumNat 52 (fun i => 2452 * ((dEntry52 i : Rat) * (x i * x i))) :=
              sumNat_congr 52 _ _ (fun i _ => Rat.mul_assoc _ _ _)
            have hmr : sumNat 52 (fun i => 1000 * sumNat 52 (fun j => (s4Entry52 i j : Rat) * x i * x j)) =
                1000 * sumNat 52 (fun i => sumNat 52 (fun j => (s4Entry52 i j : Rat) * x i * x j)) :=
              sumNat_mul_left 52 1000 _
            rw [hml, sumNat_mul_left 52 2452 _, hmr]
    rw [hrhs, ← hmodeDiss_eq, ← habc_eq]
    unfold nuCert52
    have hmul_sub : (4000 : Rat) * (((613 : Rat) / 1000) * modeDiss shell123Modes u - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u) =
        2452 * modeDiss shell123Modes u - 1000 * (4 * M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u) := by grind
    rw [hmul_sub]
  have hmargin_pos : ∀ i < 52, (0 : Rat) < ((rEntry52 i i - rowOffDiagAbsSum i : Int) : Rat) := fun i hi =>
    rat_intCast_pos_core (show (0 : Int) < rEntry52 i i - rowOffDiagAbsSum i by
      have := cert52_dd_strict_pos hi; omega)
  have hchol := cholesky_quad_nonneg x
  have hdd := dd_quad_ge_margin x
  have hm_nn : 0 ≤ sumNat 52 (fun i => ((rEntry52 i i - rowOffDiagAbsSum i : Int) : Rat) * (x i * x i)) :=
    sumNat_nonneg 52 _ (fun i hi => Rat.mul_nonneg (Rat.le_of_lt (hmargin_pos i hi)) (rat_sq_nn _))
  have hscale_pos : (0 : Rat) < (qScale52 * qScale52 : Rat) * 4000 := by unfold qScale52; grind
  have hbase_nn : 0 ≤ nuCert52 * modeDiss shell123Modes u - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u := by
    have hprod_nn : 0 ≤ ((qScale52 * qScale52 : Rat) * 4000) *
        (nuCert52 * modeDiss shell123Modes u - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u) := by
      have : ((qScale52 * qScale52 : Rat) * 4000) *
          (nuCert52 * modeDiss shell123Modes u - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u) =
          (qScale52 * qScale52 : Rat) * (4000 * (nuCert52 * modeDiss shell123Modes u - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u)) := by grind
      rw [this, hM_decomp]; grind
    by_cases h : 0 ≤ nuCert52 * modeDiss shell123Modes u - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u
    · exact h
    · have : ((qScale52 * qScale52 : Rat) * 4000) *
          (nuCert52 * modeDiss shell123Modes u - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u) < 0 := by
        have hm := rat_mul_pos_core hscale_pos (show 0 < -(nuCert52 * modeDiss shell123Modes u - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u) by grind)
        grind
      grind
  have hd_nn := modeDiss_nonneg_p37 shell123Modes u
  have hcoerc : (nu - nuCert52) * modeDiss shell123Modes u ≤
      nu * modeDiss shell123Modes u - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u := by grind
  have hnn : 0 ≤ nu * modeDiss shell123Modes u - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u := by
    have := Rat.mul_nonneg (show 0 ≤ nu - nuCert52 by grind) hd_nn; grind
  refine ⟨hcoerc, hnn, ?_⟩
  intro ⟨k, hk, hne⟩
  by_cases hpos : 0 < nu * modeDiss shell123Modes u - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u
  · exact hpos
  · exfalso
    have hgap_nn := Rat.mul_nonneg (show 0 ≤ nu - nuCert52 by grind) hd_nn
    have hbase0 : nuCert52 * modeDiss shell123Modes u - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u ≤ 0 := by grind
    have hscaled_le : (qScale52 * qScale52 : Rat) * (4000 * (nuCert52 * modeDiss shell123Modes u - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u)) ≤ 0 := by
      have hm := Rat.mul_nonneg (Rat.le_of_lt hscale_pos) (show 0 ≤ -(nuCert52 * modeDiss shell123Modes u - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes u) by grind)
      grind
    rw [hM_decomp] at hscaled_le
    have hm_zero : sumNat 52 (fun i => ((rEntry52 i i - rowOffDiagAbsSum i : Int) : Rat) * (x i * x i)) = 0 := by grind
    have hxi_zero : ∀ i < 52, x i = 0 := by
      intro i hi
      have hterm := sumNat_eq_zero_imp 52 _
        (fun j hj => Rat.mul_nonneg (Rat.le_of_lt (hmargin_pos j hj)) (rat_sq_nn _)) hm_zero i hi
      have hsq0 : x i * x i = 0 := (Rat.mul_eq_zero.mp hterm).resolve_left (rat_ne_of_gt_core (hmargin_pos i hi))
      exact (rat_sq_eq_zero_iff (x i)).mp hsq0
    have huk_zero : u k = c3Zero := by
      rw [hrec_eq k hk]
      have hgen : ∀ l : List Nat, (∀ i ∈ l, i < 52) →
          l.foldr (fun i acc => c3Add (c3Scale (x i) (basisAt52 i k)) acc) c3Zero = c3Zero := by
        intro l hl; induction l with
        | nil => rfl
        | cons i is ih =>
          simp only [List.foldr_cons]
          rw [hxi_zero i (hl i (by simp)), ih (fun j hj => hl j (by simp [hj]))]
          simp only [c3Add, c3Scale, c3Zero, CRat.add, CRat.zero, Rat.zero_mul, Rat.add_zero]
      exact hgen (List.range 52) (fun i hi => List.mem_range.mp hi)
    exact hne huk_zero

/-- (4) **End-to-end Concrete 52D Serrin Coercivity Bridge (`Re < 1.616185`)**:
    unifies `A1(1D)` zero production, `A2(3D)` sharp bound `8 S² ≤ 3 D²`,
    concrete `52D` positivity at `ν₀ = 613/1000 < mu22 = 1000000/1616185`,
    Part XXXV `52D/52D` Parseval completeness, Part XXXVI affine 5-irrep
    block-diagonality, and `Re < 1.616185` steady uniqueness & exponential decay. -/
theorem abc_o24_shell123_concrete_52d_serrin_coercivity_end_to_end_Re_lt_1616185
    (g : Fin 24) (k : KVec) (w : C3)
    (ρ σ : Fin 5)
    (v : KVec → C3) (nu : Rat)
    (c : O24ProjectedCert shell123Modes v)
    (hnu : mu22 < nu)
    (hRealV : ∀ q, v (kNeg q) = (v q).conj)
    (hDivAll : ∀ q, kDotC3 q (v q) = CRat.zero)
    (hSteady : nu * fourierDiss shell123Modes v +
      (trilinearAdvection shell123Modes v v v).re -
      c.B_S.eval v v ≤ 0)
    (vseq : Nat → KVec → C3) (dt : Rat)
    (cseq : ∀ n, O24ProjectedCert shell123Modes (vseq n))
    (hdt : (0 : Rat) < dt)
    (hRealSeq : ∀ n q, vseq n (kNeg q) = (vseq n q).conj)
    (hDivSeq : ∀ n, ∀ q ∈ shell123Modes, kDotC3 q (vseq n q) = CRat.zero)
    (hbal : ∀ n : Nat,
      fourierEnergy shell123Modes (vseq (n + 1)) - fourierEnergy shell123Modes (vseq n) ≤
        -2 * dt * (nu * fourierDiss shell123Modes (vseq (n + 1)) +
          (trilinearAdvection shell123Modes (vseq (n + 1)) (vseq (n + 1)) (vseq (n + 1))).re -
          (cseq (n + 1)).B_S.eval (vseq (n + 1)) (vseq (n + 1)))) :
    let rate : Rat := 2 * (nu - mu22)
    -- 1. Affine A1(1D) zero production & A2(3D) sharp threshold 8 S^2 <= 3 D^2
    (M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes (affineProjField ⟨0, by decide⟩ v) = 0 ∧
     8 * (M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes (affineProjField ⟨1, by decide⟩ v) *
          M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes (affineProjField ⟨1, by decide⟩ v)) ≤
       3 * (modeDiss shell123Modes (affineProjField ⟨1, by decide⟩ v) *
            modeDiss shell123Modes (affineProjField ⟨1, by decide⟩ v))) ∧
    -- 2. Concrete 52D Serrin coercivity at ν > mu22 > 613/1000
    ((nu - nuCert52) * modeDiss shell123Modes v ≤
       nu * modeDiss shell123Modes v - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes v ∧
     0 ≤ nu * modeDiss shell123Modes v - M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes v) ∧
    -- 3. Part XXXVI affine 5-irrep block-diagonality
    M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes v =
      sumFin5Rat (fun r => M6Part36O24ConcreteABCProductionShell123.abcStrainQuad shell123Modes (affineProjField r v)) ∧
    -- 4. Part XXXV 52D/52D uniqueness & discrete Gronwall decay
    ((nu - mu22) * fourierEnergy shell123Modes v ≤
       nu * fourierDiss shell123Modes v - c.B_S.eval v v ∧
     fourierDiss shell123Modes v = 0 ∧
     fourierEnergy shell123Modes v = 0 ∧
     (0 : Rat) < rate ∧
     ∀ n : Nat, (1 + rate * dt) ^ n * fourierEnergy shell123Modes (vseq n) ≤
       fourierEnergy shell123Modes (vseq 0)) := by
  have hdiv : ∀ q ∈ shell123Modes, kDotC3 q (v q) = CRat.zero := fun q _ => hDivAll q
  have hnu_cert : nuCert52 ≤ nu := by
    have hlt : nuCert52 < mu22 := by unfold nuCert52 mu22; grind
    grind
  have ha1 := abc_o24_shell123_affine_a1_zero_production v hRealV hdiv
  have ha2 := abc_o24_shell123_affine_a2_sharp_serrin_bound v hRealV hdiv
  have h52 := abc_o24_shell123_concrete_52d_serrin_positivity_nu_613_1000 v nu hnu_cert hRealV hdiv
  have h36 := abc_o24_shell123_concrete_52d_block_diagonal_serrin_end_to_end_Re_lt_1616185
    g k w ρ σ v nu c hnu hRealV hDivAll hSteady
    vseq dt cseq hdt hRealSeq hDivSeq hbal
  exact ⟨⟨ha1.2, ha2.2.2.2.1⟩,
         ⟨h52.1, h52.2.1⟩,
         h36.1,
         ⟨h36.2.2.1.1, h36.2.2.1.2.2.1, h36.2.2.1.2.2.2, h36.2.2.2.1, h36.2.2.2.2⟩⟩

end M6Part37O24AffineBlockStrainCoercivityShell123

#print axioms M6Part37O24AffineBlockStrainCoercivityShell123.abc_o24_shell123_affine_a1_zero_production
#print axioms M6Part37O24AffineBlockStrainCoercivityShell123.abc_o24_shell123_affine_a2_sharp_serrin_bound
#print axioms M6Part37O24AffineBlockStrainCoercivityShell123.abc_o24_shell123_concrete_52d_serrin_positivity_nu_613_1000
#print axioms M6Part37O24AffineBlockStrainCoercivityShell123.abc_o24_shell123_concrete_52d_serrin_coercivity_end_to_end_Re_lt_1616185

-- =============================================================================
-- Part XXXVIII: Concrete Shell 1–3 + Arbitrary Finite Higher-Shell Tail
--               All-Cutoff ABC Serrin Coercivity at ν_all = 69/100
-- =============================================================================

