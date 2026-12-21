/-
  VerifiedCAP/KroneckerCholesky.lean
  ==================================
  Pure Lean 4.36.0 Core (zero Mathlib4 dependencies, zero custom axioms, zero sorry).

  Breakthrough reusable prover: Kronecker-packed Cholesky Spectral L^2 certification
  scaling sharp `||U||_2^2 <= mu^2 + delta_inf` proofs from d=16 to d=60, d=128+
  inside Lean 4's pure reduction kernel via chunked `by decide` GMP products.
-/
import VerifiedCAP.DyadicMatrixBezout

namespace VerifiedCAP

/-! ## Column-Major Matrix Unpacking & Fwd/Rev Consistency -/

def matFromPackedCols (B M n : Nat) (cols : List (List Nat)) (k j : Fin n) : Int :=
  let P := (flattenNatChunks cols).getD j.val 0
  Int.ofNat ((unpackFwd B n P).getD k.val 0) - Int.ofNat M

def checkFwdRevPair (B n : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | P :: Ps, Q :: Qs =>
      decide ((unpackFwd B n P).reverse == unpackFwd B n Q) && checkFwdRevPair B n Ps Qs
  | _, _ => false

theorem checkFwdRevPair_sound (B n : Nat) : (ps qs : List Nat) →
    checkFwdRevPair B n ps qs = true →
    ps.length = qs.length ∧
    ∀ j : Nat, j < ps.length →
      (unpackFwd B n (ps.getD j 0)).reverse = unpackFwd B n (qs.getD j 0)
  | [], [], _ => ⟨rfl, fun _ h => by simp at h⟩
  | _ :: _, [], h => by simp [checkFwdRevPair] at h
  | [], _ :: _, h => by simp [checkFwdRevPair] at h
  | P :: Ps, Q :: Qs, h => by
      simp only [checkFwdRevPair, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have ih := checkFwdRevPair_sound B n Ps Qs h.2
      refine ⟨by simp [ih.1], ?_⟩
      intro j hj
      cases j with
      | zero => simpa using h.1
      | succ j' => exact ih.2 j' (Nat.lt_of_succ_lt_succ hj)

/-! ## Chunked Kronecker Cholesky Row-Absolute-Error Accumulator (Zero Inner-Loop Divisions!) -/

def rowCholAbsChunk (divK B mu2 twoNM2 M uRevP uSum cRevP cSum i : Nat) :
    Nat → List Nat → List Nat → List Nat → List Nat → Nat
  | _, [], [], [], [] => 0
  | j, uFwdP :: uFs, uFSum :: uSs, cFwdP :: cFs, cFSum :: cSs =>
      let kdotU := ((uFwdP * uRevP) / divK) % B
      let kdotC := ((cFwdP * cRevP) / divK) % B
      let pos := kdotU + kdotC + twoNM2
      let neg := M * (uSum + uFSum + cSum + cFSum)
      let r := if i == j then absDiffNat (mu2 + neg) pos else absDiffNat pos neg
      r + rowCholAbsChunk divK B mu2 twoNM2 M uRevP uSum cRevP cSum i (j + 1) uFs uSs cFs cSs
  | _, _, _, _, _ => 0

def rowCholAbsAllChunks (divK B mu2 twoNM2 M uRevP uSum cRevP cSum i : Nat) :
    Nat → List (List Nat) → List (List Nat) → List (List Nat) → List (List Nat) → Nat
  | _, [], [], [], [] => 0
  | jBase, ufc :: ufcs, usc :: uscs, cfc :: cfcs, csc :: cscs =>
      rowCholAbsChunk divK B mu2 twoNM2 M uRevP uSum cRevP cSum i jBase ufc usc cfc csc +
      rowCholAbsAllChunks divK B mu2 twoNM2 M uRevP uSum cRevP cSum i (jBase + ufc.length) ufcs uscs cfcs cscs
  | _, _, _, _, _ => 0

def rowCholAbsFlat (divK B mu2 twoNM2 M uRevP uSum cRevP cSum i : Nat) :
    Nat → List Nat → List Nat → List Nat → List Nat → Nat
  | _, [], [], [], [] => 0
  | j, uFwdP :: uFs, uFSum :: uSs, cFwdP :: cFs, cFSum :: cSs =>
      let kdotU := ((uFwdP * uRevP) / divK) % B
      let kdotC := ((cFwdP * cRevP) / divK) % B
      let pos := kdotU + kdotC + twoNM2
      let neg := M * (uSum + uFSum + cSum + cFSum)
      let r := if i == j then absDiffNat (mu2 + neg) pos else absDiffNat pos neg
      r + rowCholAbsFlat divK B mu2 twoNM2 M uRevP uSum cRevP cSum i (j + 1) uFs uSs cFs cSs
  | _, _, _, _, _ => 0

private theorem rowCholAbsFlat_append (divK B mu2 twoNM2 M uRevP uSum cRevP cSum i : Nat) :
    (j : Nat) → (u1 u2 s1 s2 c1 c2 t1 t2 : List Nat) →
    u1.length = s1.length → u1.length = c1.length → u1.length = t1.length →
    rowCholAbsFlat divK B mu2 twoNM2 M uRevP uSum cRevP cSum i j (u1 ++ u2) (s1 ++ s2) (c1 ++ c2) (t1 ++ t2) =
    rowCholAbsFlat divK B mu2 twoNM2 M uRevP uSum cRevP cSum i j u1 s1 c1 t1 +
    rowCholAbsFlat divK B mu2 twoNM2 M uRevP uSum cRevP cSum i (j + u1.length) u2 s2 c2 t2
  | _, [], u2, [], s2, [], c2, [], t2, _, _, _ => by simp [rowCholAbsFlat]
  | j, u :: u1s, u2, s :: s1s, s2, c :: c1s, c2, t :: t1s, t2, h1, h2, h3 => by
      simp only [List.cons_append, List.length_cons, rowCholAbsFlat] at *
      rw [rowCholAbsFlat_append divK B mu2 twoNM2 M uRevP uSum cRevP cSum i (j + 1) u1s u2 s1s s2 c1s c2 t1s t2 (by omega) (by omega) (by omega)]
      have heq : j + (u1s.length + 1) = j + 1 + u1s.length := by omega
      rw [heq]; omega
  | _, [], _, _ :: _, _, _, _, _, _, h1, _, _ => by simp at h1
  | _, [], _, [], _, _ :: _, _, _, _, _, h2, _ => by simp at h2
  | _, [], _, [], _, [], _, _ :: _, _, _, _, h3 => by simp at h3
  | _, _ :: _, _, [], _, _, _, _, _, h1, _, _ => by simp at h1
  | _, _ :: _, _, _ :: _, _, [], _, _, _, _, h2, _ => by simp at h2
  | _, _ :: _, _, _ :: _, _, _ :: _, _, [], _, _, _, h3 => by simp at h3

private theorem rowCholAbsChunk_eq_flat (divK B mu2 twoNM2 M uRevP uSum cRevP cSum i : Nat) :
    (j : Nat) → (uf us cf cs : List Nat) →
    rowCholAbsChunk divK B mu2 twoNM2 M uRevP uSum cRevP cSum i j uf us cf cs =
    rowCholAbsFlat divK B mu2 twoNM2 M uRevP uSum cRevP cSum i j uf us cf cs
  | _, [], [], [], [] => rfl
  | j, u :: uf, s :: us, c :: cf, t :: cs => by
      simp only [rowCholAbsChunk, rowCholAbsFlat]
      rw [rowCholAbsChunk_eq_flat divK B mu2 twoNM2 M uRevP uSum cRevP cSum i (j + 1) uf us cf cs]
  | _, [], _ :: _, _, _ => rfl
  | _, [], [], _ :: _, _ => rfl
  | _, [], [], [], _ :: _ => rfl
  | _, _ :: _, [], _, _ => rfl
  | _, _ :: _, _ :: _, [], _ => rfl
  | _, _ :: _, _ :: _, _ :: _, [] => rfl

def chunksLensMatch : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | u :: us, c :: cs => decide (u.length == c.length) && chunksLensMatch us cs
  | _, _ => false

theorem rowCholAbsAllChunks_eq_flat (divK B mu2 twoNM2 M uRevP uSum cRevP cSum i : Nat) :
    (jBase : Nat) → (ufcs uscs cfcs cscs : List (List Nat)) →
    chunksLensMatch ufcs uscs = true →
    chunksLensMatch ufcs cfcs = true →
    chunksLensMatch ufcs cscs = true →
    rowCholAbsAllChunks divK B mu2 twoNM2 M uRevP uSum cRevP cSum i jBase ufcs uscs cfcs cscs =
    rowCholAbsFlat divK B mu2 twoNM2 M uRevP uSum cRevP cSum i jBase
      (flattenNatChunks ufcs) (flattenNatChunks uscs) (flattenNatChunks cfcs) (flattenNatChunks cscs)
  | _, [], [], [], [], _, _, _ => rfl
  | jBase, uc :: ucs, sc :: scs, cc :: ccs, tc :: tcs, h1, h2, h3 => by
      simp only [chunksLensMatch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 h3
      simp only [rowCholAbsAllChunks, flattenNatChunks]
      rw [rowCholAbsFlat_append _ _ _ _ _ _ _ _ _ _ jBase uc _ sc _ cc _ tc _ h1.1 h2.1 h3.1]
      rw [rowCholAbsChunk_eq_flat, rowCholAbsAllChunks_eq_flat divK B mu2 twoNM2 M uRevP uSum cRevP cSum i (jBase + uc.length) ucs scs ccs tcs h1.2 h2.2 h3.2]
  | _, [], _ :: _, _, _, h1, _, _ => by simp [chunksLensMatch] at h1
  | _, [], [], _ :: _, _, _, h2, _ => by simp [chunksLensMatch] at h2
  | _, [], [], [], _ :: _, _, _, h3 => by simp [chunksLensMatch] at h3
  | _, _ :: _, [], _, _, h1, _, _ => by simp [chunksLensMatch] at h1
  | _, _ :: _, _ :: _, [], _, _, h2, _ => by simp [chunksLensMatch] at h2
  | _, _ :: _, _ :: _, _ :: _, [], _, _, h3 => by simp [chunksLensMatch] at h3

private theorem rowCholAbsFlat_eq_finSumNat (divK B mu2 twoNM2 M n uRevP uSum cRevP cSum i : Nat) :
    (m shift : Nat) → (uf us cf cs : List Nat) →
    uf.length = m → us = uf.map (foldSumUnpack B n) →
    cf.length = m → cs = cf.map (foldSumUnpack B n) →
    rowCholAbsFlat divK B mu2 twoNM2 M uRevP uSum cRevP cSum i shift uf us cf cs =
    finSumNat m (fun j : Fin m =>
      let uFwdP := uf.getD j.val 0
      let cFwdP := cf.getD j.val 0
      let uFSum := foldSumUnpack B n uFwdP
      let cFSum := foldSumUnpack B n cFwdP
      let kdotU := ((uFwdP * uRevP) / divK) % B
      let kdotC := ((cFwdP * cRevP) / divK) % B
      let pos := kdotU + kdotC + twoNM2
      let neg := M * (uSum + uFSum + cSum + cFSum)
      if i == shift + j.val then absDiffNat (mu2 + neg) pos else absDiffNat pos neg)
  | 0, _, [], [], [], [], _, _, _, _ => rfl
  | m + 1, shift, u :: uf, s :: us, c :: cf, t :: cs, hu, hsu, hc, hsc => by
      simp only [List.length_cons, List.map_cons, List.cons.injEq] at hu hsu hc hsc
      simp only [rowCholAbsFlat, finSumNat, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, hsu.1, hsc.1]
      rw [rowCholAbsFlat_eq_finSumNat divK B mu2 twoNM2 M n uRevP uSum cRevP cSum i m (shift + 1) uf us cf cs (by omega) hsu.2 (by omega) hsc.2]
      congr 1; congr 1; funext j
      have heq : shift + 1 + j.val = shift + (j.val + 1) := by omega
      rw [heq]
  | 0, _, _ :: _, _, _, _, hu, _, _, _ => by simp at hu
  | 0, _, [], _ :: _, _, _, _, hsu, _, _ => by simp at hsu
  | 0, _, [], [], _ :: _, _, _, _, hc, _ => by simp at hc
  | 0, _, [], [], [], _ :: _, _, _, _, hsc => by simp at hsc
  | _ + 1, _, [], _, _, _, hu, _, _, _ => by simp at hu
  | _ + 1, _, _ :: _, [], _, _, _, hsu, _, _ => by simp at hsu
  | _ + 1, _, _ :: _, _ :: _, [], _, _, _, hc, _ => by simp at hc
  | _ + 1, _, _ :: _, _ :: _, _ :: _, [], _, _, _, hsc => by simp at hsc

def batchCholRowsOk (divK B mu2 twoNM2 M n deltaInf : Nat)
    (uFwdChunks uSumChunks cFwdChunks cSumChunks : List (List Nat)) :
    Nat → List Nat → List Nat → List Nat → List Nat → Bool
  | _, [], [], [], [] => true
  | i, uRevP :: uRs, uSum :: uSs, cRevP :: cRs, cSum :: cSs =>
      let rs := rowCholAbsAllChunks divK B mu2 twoNM2 M uRevP uSum cRevP cSum i 0 uFwdChunks uSumChunks cFwdChunks cSumChunks
      decide (rs ≤ deltaInf) &&
      batchCholRowsOk divK B mu2 twoNM2 M n deltaInf uFwdChunks uSumChunks cFwdChunks cSumChunks (i + 1) uRs uSs cRs cSs
  | _, _, _, _, _ => false

theorem batchCholRowsOk_sound (divK B mu2 twoNM2 M n deltaInf : Nat)
    (uFwdChunks uSumChunks cFwdChunks cSumChunks : List (List Nat)) :
    (i : Nat) → (uRs uSs cRs cSs : List Nat) →
    batchCholRowsOk divK B mu2 twoNM2 M n deltaInf uFwdChunks uSumChunks cFwdChunks cSumChunks i uRs uSs cRs cSs = true →
    uRs.length = uSs.length ∧ uRs.length = cRs.length ∧ uRs.length = cSs.length ∧
    ∀ t : Nat, t < uRs.length →
      rowCholAbsAllChunks divK B mu2 twoNM2 M (uRs.getD t 0) (uSs.getD t 0)
        (cRs.getD t 0) (cSs.getD t 0) (i + t) 0 uFwdChunks uSumChunks cFwdChunks cSumChunks ≤ deltaInf
  | _, [], [], [], [], _ => ⟨rfl, rfl, rfl, fun _ h => by simp at h⟩
  | i, uR :: uRs, uS :: uSs, cR :: cRs, cS :: cSs, h => by
      simp only [batchCholRowsOk, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := batchCholRowsOk_sound divK B mu2 twoNM2 M n deltaInf uFwdChunks uSumChunks cFwdChunks cSumChunks (i + 1) uRs uSs cRs cSs h.2
      refine ⟨by simp [ih.1], by simp [ih.2.1], by simp [ih.2.2.1], ?_⟩
      intro t ht
      cases t with
      | zero => simpa using h.1
      | succ t' =>
          have hsub := ih.2.2.2 t' (Nat.lt_of_succ_lt_succ ht)
          have heq : i + 1 + t' = i + (t' + 1) := by omega
          rw [heq] at hsub
          simpa using hsub
  | _, [], _ :: _, _, _, h => by simp [batchCholRowsOk] at h
  | _, [], [], _ :: _, _, h => by simp [batchCholRowsOk] at h
  | _, [], [], [], _ :: _, h => by simp [batchCholRowsOk] at h
  | _, _ :: _, [], _, _, h => by simp [batchCholRowsOk] at h
  | _, _ :: _, _ :: _, [], _, h => by simp [batchCholRowsOk] at h
  | _, _ :: _, _ :: _, _ :: _, [], h => by simp [batchCholRowsOk] at h

def allCholBatchesOk (divK B mu2 twoNM2 M n deltaInf : Nat)
    (uFwdChunks uSumChunks cFwdChunks cSumChunks : List (List Nat)) :
    Nat → List (List Nat) → List (List Nat) → List (List Nat) → List (List Nat) → Bool
  | _, [], [], [], [] => true
  | iBase, urc :: urcs, usc :: uscs, crc :: crcs, csc :: cscs =>
      batchCholRowsOk divK B mu2 twoNM2 M n deltaInf uFwdChunks uSumChunks cFwdChunks cSumChunks iBase urc usc crc csc &&
      allCholBatchesOk divK B mu2 twoNM2 M n deltaInf uFwdChunks uSumChunks cFwdChunks cSumChunks (iBase + urc.length) urcs uscs crcs cscs
  | _, _, _, _, _ => false

theorem allCholBatchesOk_sound (divK B mu2 twoNM2 M n deltaInf : Nat)
    (uFwdChunks uSumChunks cFwdChunks cSumChunks : List (List Nat)) :
    (iBase : Nat) → (urcs uscs crcs cscs : List (List Nat)) →
    allCholBatchesOk divK B mu2 twoNM2 M n deltaInf uFwdChunks uSumChunks cFwdChunks cSumChunks iBase urcs uscs crcs cscs = true →
    (flattenNatChunks urcs).length = (flattenNatChunks uscs).length ∧
    (flattenNatChunks urcs).length = (flattenNatChunks crcs).length ∧
    (flattenNatChunks urcs).length = (flattenNatChunks cscs).length ∧
    ∀ t : Nat, t < (flattenNatChunks urcs).length →
      rowCholAbsAllChunks divK B mu2 twoNM2 M
        ((flattenNatChunks urcs).getD t 0) ((flattenNatChunks uscs).getD t 0)
        ((flattenNatChunks crcs).getD t 0) ((flattenNatChunks cscs).getD t 0)
        (iBase + t) 0 uFwdChunks uSumChunks cFwdChunks cSumChunks ≤ deltaInf
  | _, [], [], [], [], _ => ⟨rfl, rfl, rfl, fun _ h => by simp [flattenNatChunks] at h⟩
  | iBase, uc :: ucs, sc :: scs, cc :: ccs, tc :: tcs, h => by
      simp only [allCholBatchesOk, Bool.and_eq_true] at h
      have h1 := batchCholRowsOk_sound divK B mu2 twoNM2 M n deltaInf uFwdChunks uSumChunks cFwdChunks cSumChunks iBase uc sc cc tc h.1
      have h2 := allCholBatchesOk_sound divK B mu2 twoNM2 M n deltaInf uFwdChunks uSumChunks cFwdChunks cSumChunks (iBase + uc.length) ucs scs ccs tcs h.2
      simp only [flattenNatChunks, List.length_append]
      refine ⟨by omega, by omega, by omega, ?_⟩
      intro t ht
      by_cases hlt : t < uc.length
      · have hgU : (uc ++ flattenNatChunks ucs).getD t 0 = uc.getD t 0 := by simp [List.getD, List.getElem?_append_left hlt]
        have hgS : (sc ++ flattenNatChunks scs).getD t 0 = sc.getD t 0 := by simp [List.getD, List.getElem?_append_left (by omega : t < sc.length)]
        have hgC : (cc ++ flattenNatChunks ccs).getD t 0 = cc.getD t 0 := by simp [List.getD, List.getElem?_append_left (by omega : t < cc.length)]
        have hgT : (tc ++ flattenNatChunks tcs).getD t 0 = tc.getD t 0 := by simp [List.getD, List.getElem?_append_left (by omega : t < tc.length)]
        simp only [hgU, hgS, hgC, hgT]
        exact h1.2.2.2 t hlt
      · have hge : uc.length ≤ t := Nat.le_of_not_lt hlt
        have hgU : (uc ++ flattenNatChunks ucs).getD t 0 = (flattenNatChunks ucs).getD (t - uc.length) 0 := by simp [List.getD, List.getElem?_append_right hge]
        have hgS : (sc ++ flattenNatChunks scs).getD t 0 = (flattenNatChunks scs).getD (t - uc.length) 0 := by simp [List.getD, List.getElem?_append_right (by omega : sc.length ≤ t), h1.1]
        have hgC : (cc ++ flattenNatChunks ccs).getD t 0 = (flattenNatChunks ccs).getD (t - uc.length) 0 := by simp [List.getD, List.getElem?_append_right (by omega : cc.length ≤ t), h1.2.1]
        have hgT : (tc ++ flattenNatChunks tcs).getD t 0 = (flattenNatChunks tcs).getD (t - uc.length) 0 := by simp [List.getD, List.getElem?_append_right (by omega : tc.length ≤ t), h1.2.2.1]
        simp only [hgU, hgS, hgC, hgT]
        have hsub := h2.2.2.2 (t - uc.length) (by omega)
        have heq : iBase + uc.length + (t - uc.length) = iBase + t := by omega
        rwa [heq] at hsub
  | _, [], _ :: _, _, _, h => by simp [allCholBatchesOk] at h
  | _, [], [], _ :: _, _, h => by simp [allCholBatchesOk] at h
  | _, [], [], [], _ :: _, h => by simp [allCholBatchesOk] at h
  | _, _ :: _, [], _, _, h => by simp [allCholBatchesOk] at h
  | _, _ :: _, _ :: _, [], _, h => by simp [allCholBatchesOk] at h
  | _, _ :: _, _ :: _, _ :: _, [], h => by simp [allCholBatchesOk] at h

/-! ## Structure & Main Soundness Theorem -/

structure KroneckerCholeskyCert where
  n          : Nat
  slotBitsW  : Nat
  offsetM    : Nat
  mu         : Nat
  deltaInf   : Nat
  uFwdChunks : List (List Nat)
  uRevChunks : List (List Nat)
  cFwdChunks : List (List Nat)
  cRevChunks : List (List Nat)
  uSumChunks : List (List Nat)
  cSumChunks : List (List Nat)

def KroneckerCholeskyCert.baseB (C : KroneckerCholeskyCert) : Nat :=
  2 ^ C.slotBitsW

def KroneckerCholeskyCert.checkMeta (C : KroneckerCholeskyCert) : Bool :=
  let B := C.baseB
  let M := C.offsetM
  let lim := C.n * (2 * M)
  decide (1 ≤ C.n) &&
  decide (C.slotBitsW ≤ 128) &&
  decide (1 ≤ M) &&
  decide (C.n * (2 * M) * (2 * M) ≤ B) &&
  decide (natChunksLen C.uFwdChunks == C.n) &&
  decide (natChunksLen C.uRevChunks == C.n) &&
  decide (natChunksLen C.cFwdChunks == C.n) &&
  decide (natChunksLen C.cRevChunks == C.n) &&
  chunksLensMatch C.uFwdChunks C.uSumChunks &&
  chunksLensMatch C.uFwdChunks C.cFwdChunks &&
  chunksLensMatch C.uFwdChunks C.cSumChunks &&
  decide (flattenNatChunks C.uSumChunks == (flattenNatChunks C.uFwdChunks).map (foldSumUnpack B C.n)) &&
  decide (flattenNatChunks C.cSumChunks == (flattenNatChunks C.cFwdChunks).map (foldSumUnpack B C.n)) &&
  checkPackedChunks B M C.n lim C.uFwdChunks &&
  checkPackedChunks B M C.n lim C.uRevChunks &&
  checkPackedChunks B M C.n lim C.cFwdChunks &&
  checkPackedChunks B M C.n lim C.cRevChunks &&
  checkFwdRevPair B C.n (flattenNatChunks C.uFwdChunks) (flattenNatChunks C.uRevChunks) &&
  checkFwdRevPair B C.n (flattenNatChunks C.cFwdChunks) (flattenNatChunks C.cRevChunks)

private theorem chunks_dot_identity (B M n : Nat) (hn1 : 1 ≤ n) (hM1 : 1 ≤ M)
    (hBase : n * (2 * M) * (2 * M) ≤ B) (hBpos : 0 < B)
    (fwdChunks revChunks : List (List Nat))
    (hfLen : (flattenNatChunks fwdChunks).length = n)
    (hrLen : (flattenNatChunks revChunks).length = n)
    (hfChk : checkPackedChunks B M n (n * (2 * M)) fwdChunks = true)
    (hrChk : checkPackedChunks B M n (n * (2 * M)) revChunks = true)
    (hFR : checkFwdRevPair B n (flattenNatChunks fwdChunks) (flattenNatChunks revChunks) = true)
    (i j : Fin n) :
    let PF := (flattenNatChunks fwdChunks).getD j.val 0
    let PR := (flattenNatChunks revChunks).getD i.val 0
    let Mmat := matFromPackedCols B M n fwdChunks
    finSum n (fun k => Mmat k i * Mmat k j) =
      Int.ofNat (((PF * PR) / B ^ (n - 1)) % B + n * M * M) -
      Int.ofNat (M * (foldSumUnpack B n PR + foldSumUnpack B n PF)) := by
  intro PF PR Mmat
  let PFi := (flattenNatChunks fwdChunks).getD i.val 0
  have hPFmem : PF ∈ flattenNatChunks fwdChunks := getD_mem_of_lt 0 _ j.val (by rw [hfLen]; exact j.isLt)
  have hPRmem : PR ∈ flattenNatChunks revChunks := getD_mem_of_lt 0 _ i.val (by rw [hrLen]; exact i.isLt)
  have hPFimem : PFi ∈ flattenNatChunks fwdChunks := getD_mem_of_lt 0 _ i.val (by rw [hfLen]; exact i.isLt)
  have hPFchk := checkPackedChunks_mem B M n (n * (2 * M)) fwdChunks PF hfChk hPFmem
  have hPRchk := checkPackedChunks_mem B M n (n * (2 * M)) revChunks PR hrChk hPRmem
  have hPFichk := checkPackedChunks_mem B M n (n * (2 * M)) fwdChunks PFi hfChk hPFimem
  have hPFscan := scanPackedRow_correct B M hBpos n PF
  have hPRscan := scanPackedRow_correct B M hBpos n PR
  have hPFiscan := scanPackedRow_correct B M hBpos n PFi
  let uj := unpackFwd B n PF
  let ui := unpackFwd B n PFi
  let ri := unpackFwd B n PR
  have hFRsound := (checkFwdRevPair_sound B n _ _ hFR).2 i.val (by rw [hfLen]; exact i.isLt)
  have hui_rev : ui.reverse = ri := hFRsound
  have hri_rev : ri.reverse = ui := by rw [← hui_rev, List.reverse_reverse]
  have hujLn : uj.length = n := unpackFwd_length B n PF
  have huiLn : ui.length = n := unpackFwd_length B n PFi
  have hujBd : ∀ d ∈ uj, d < 2 * M := hPFscan.2 hPFchk.2.1
  have huiBd : ∀ d ∈ ui, d < 2 * M := hPFiscan.2 hPFichk.2.1
  have hPFpack : packFwd B uj = PF := packFwd_unpackFwd B hBpos n PF (hPFscan.1 hPFchk.1)
  have hPRpack : packRev B ui = PR := by
    unfold packRev
    rw [hui_rev]
    exact packFwd_unpackFwd B hBpos n PR (hPRscan.1 hPRchk.1)
  have hkron := kronecker_packed_middle_coeff_eq_dotNat B n (2 * M) uj ui
    hn1 (by omega) hujLn huiLn hujBd huiBd hBase
  rw [hPFpack, hPRpack] at hkron
  have hcomm : finSum n (fun k => Mmat k i * Mmat k j) = finSum n (fun k => Mmat k j * Mmat k i) := by
    congr 1; funext k; exact Int.mul_comm _ _
  rw [hcomm]
  unfold Mmat matFromPackedCols
  rw [int_centered_dot_identity n M uj ui hujLn huiLn, hkron]
  have hujs : finSumNat n (fun k : Fin n => uj.getD k.val 0) = foldSumUnpack B n PF :=
    (foldSumUnpack_eq B n PF).symm
  have huis : finSumNat n (fun k : Fin n => ui.getD k.val 0) = foldSumUnpack B n PR := by
    have h1 : finSumNat n (fun k : Fin n => ui.getD k.val 0) =
              finSumNat n (fun k : Fin n => ri.getD k.val 0) := by
      rw [← hui_rev, list_sum_reverse_eq n ui huiLn]
    rw [h1]
    exact (foldSumUnpack_eq B n PR).symm
  rw [hujs, huis]
  have hswap : foldSumUnpack B n PF + foldSumUnpack B n PR = foldSumUnpack B n PR + foldSumUnpack B n PF :=
    Nat.add_comm _ _
  rw [hswap]

private theorem delta_natAbs_eq (mu2 n M dotU dotC sumUR sumUF sumCR sumCF : Nat) (isDiag : Bool) :
    ((if isDiag then Int.ofNat mu2 else 0) -
      ((Int.ofNat (dotU + n * M * M) - Int.ofNat (M * (sumUR + sumUF))) +
       (Int.ofNat (dotC + n * M * M) - Int.ofNat (M * (sumCR + sumCF))))).natAbs =
    if isDiag then
      absDiffNat (mu2 + M * (sumUR + sumUF + sumCR + sumCF)) (dotU + dotC + 2 * n * M * M)
    else
      absDiffNat (dotU + dotC + 2 * n * M * M) (M * (sumUR + sumUF + sumCR + sumCF)) := by
  have hpos : dotU + n * M * M + (dotC + n * M * M) = dotU + dotC + 2 * n * M * M := by
    have h2 : n * M * M + n * M * M = 2 * n * M * M := by
      calc n * M * M + n * M * M = 2 * (n * M * M) := by rw [← Nat.two_mul]
        _ = 2 * n * M * M := by simp only [Nat.mul_assoc]
    omega
  have hneg : M * (sumUR + sumUF) + M * (sumCR + sumCF) = M * (sumUR + sumUF + sumCR + sumCF) := by
    rw [← Nat.mul_add]
    congr 1; omega
  have hcomb :
      (Int.ofNat (dotU + n * M * M) - Int.ofNat (M * (sumUR + sumUF))) +
      (Int.ofNat (dotC + n * M * M) - Int.ofNat (M * (sumCR + sumCF))) =
      Int.ofNat (dotU + dotC + 2 * n * M * M) - Int.ofNat (M * (sumUR + sumUF + sumCR + sumCF)) := by
    simp only [Int.ofNat_eq_natCast] at *
    have hp : ((dotU + n * M * M : Nat) : Int) + ((dotC + n * M * M : Nat) : Int) =
              ((dotU + dotC + 2 * n * M * M : Nat) : Int) := by
      exact_mod_cast hpos
    have hn : ((M * (sumUR + sumUF) : Nat) : Int) + ((M * (sumCR + sumCF) : Nat) : Int) =
              ((M * (sumUR + sumUF + sumCR + sumCF) : Nat) : Int) := by
      exact_mod_cast hneg
    omega
  rw [hcomb]
  have hsub : (if isDiag then Int.ofNat mu2 else 0) -
      (Int.ofNat (dotU + dotC + 2 * n * M * M) - Int.ofNat (M * (sumUR + sumUF + sumCR + sumCF))) =
    if isDiag then
      Int.ofNat mu2 - (Int.ofNat (dotU + dotC + 2 * n * M * M) - Int.ofNat (M * (sumUR + sumUF + sumCR + sumCF)))
    else
      -(Int.ofNat (dotU + dotC + 2 * n * M * M) - Int.ofNat (M * (sumUR + sumUF + sumCR + sumCF))) := by
    cases isDiag <;> simp
  rw [hsub]
  exact nat_abs_residual_eq mu2 (dotU + dotC + 2 * n * M * M) (M * (sumUR + sumUF + sumCR + sumCF)) isDiag

theorem valid_kronecker_cholesky_sound (C : KroneckerCholeskyCert)
    (hMeta : C.checkMeta = true)
    (hRows : allCholBatchesOk (natPow C.baseB (C.n - 1)) C.baseB (C.mu * C.mu)
               (2 * C.n * C.offsetM * C.offsetM) C.offsetM C.n C.deltaInf
               C.uFwdChunks C.uSumChunks C.cFwdChunks C.cSumChunks 0
               C.uRevChunks C.uSumChunks C.cRevChunks C.cSumChunks = true) :
    ∀ v : Fin C.n → Int,
      l2Sq C.n (matVec C.n (matFromPackedCols C.baseB C.offsetM C.n C.uFwdChunks) v) ≤
      (C.mu * C.mu + C.deltaInf) * l2Sq C.n v := by
  unfold KroneckerCholeskyCert.checkMeta at hMeta
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMeta
  rcases hMeta with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, _⟩, hM1⟩, hBase⟩, hufLen⟩, hurLen⟩, hcfLen⟩, hcrLen⟩, hLensUS⟩, hLensCF⟩, hLensCS⟩, huSumEq⟩, hcSumEq⟩, hufChk⟩, hurChk⟩, hcfChk⟩, hcrChk⟩, huFR⟩, hcFR⟩
  have hUFLen : (flattenNatChunks C.uFwdChunks).length = C.n := by rw [flattenNatChunks_length]; exact hufLen
  have hURLen : (flattenNatChunks C.uRevChunks).length = C.n := by rw [flattenNatChunks_length]; exact hurLen
  have hCFLen : (flattenNatChunks C.cFwdChunks).length = C.n := by rw [flattenNatChunks_length]; exact hcfLen
  have hCRLen : (flattenNatChunks C.cRevChunks).length = C.n := by rw [flattenNatChunks_length]; exact hcrLen
  have hBpos : 0 < C.baseB := by
    have hKpos : 0 < C.n * (2 * C.offsetM) * (2 * C.offsetM) :=
      Nat.mul_pos (Nat.mul_pos hn1 (by omega)) (by omega)
    omega
  let U := matFromPackedCols C.baseB C.offsetM C.n C.uFwdChunks
  let L := matFromPackedCols C.baseB C.offsetM C.n C.cFwdChunks
  let Δ : Fin C.n → Fin C.n → Int := fun a b =>
    (if a = b then Int.ofNat (C.mu * C.mu) else 0) - finSum C.n (fun k => U k a * U k b + L k a * L k b)
  have hSym : ∀ i j : Fin C.n, Δ i j = Δ j i := by
    intro i j
    unfold Δ
    have hd : (if i = j then Int.ofNat (C.mu * C.mu) else 0) =
              (if j = i then Int.ofNat (C.mu * C.mu) else 0) := by
      by_cases h : i = j
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (fun hji => h hji.symm)]
    have hsum : finSum C.n (fun k => U k i * U k j + L k i * L k j) =
                finSum C.n (fun k => U k j * U k i + L k j * L k i) := by
      congr 1; funext k; rw [Int.mul_comm (U k i), Int.mul_comm (L k i)]
    rw [hd, hsum]
  have hBatches := allCholBatchesOk_sound (natPow C.baseB (C.n - 1)) C.baseB (C.mu * C.mu)
    (2 * C.n * C.offsetM * C.offsetM) C.offsetM C.n C.deltaInf
    C.uFwdChunks C.uSumChunks C.cFwdChunks C.cSumChunks 0
    C.uRevChunks C.uSumChunks C.cRevChunks C.cSumChunks hRows
  have hRow : ∀ i : Fin C.n, rowAbsInt C.n Δ i ≤ Int.ofNat C.deltaInf := by
    intro i
    have hiBound := hBatches.2.2.2 i.val (by rw [hURLen]; exact i.isLt)
    simp only [Nat.zero_add] at hiBound
    let uRevP := (flattenNatChunks C.uRevChunks).getD i.val 0
    let cRevP := (flattenNatChunks C.cRevChunks).getD i.val 0
    have hSumU_i : (flattenNatChunks C.uSumChunks).getD i.val 0 =
        foldSumUnpack C.baseB C.n ((flattenNatChunks C.uFwdChunks).getD i.val 0) := by
      rw [huSumEq]
      simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem (by rw [hUFLen]; exact i.isLt)]
    have hSumC_i : (flattenNatChunks C.cSumChunks).getD i.val 0 =
        foldSumUnpack C.baseB C.n ((flattenNatChunks C.cFwdChunks).getD i.val 0) := by
      rw [hcSumEq]
      simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem (by rw [hCFLen]; exact i.isLt)]
    have hRevSumEqU : foldSumUnpack C.baseB C.n uRevP =
        foldSumUnpack C.baseB C.n ((flattenNatChunks C.uFwdChunks).getD i.val 0) := by
      have hFR := (checkFwdRevPair_sound C.baseB C.n _ _ huFR).2 i.val (by rw [hUFLen]; exact i.isLt)
      rw [foldSumUnpack_eq C.baseB C.n uRevP, foldSumUnpack_eq C.baseB C.n ((flattenNatChunks C.uFwdChunks).getD i.val 0)]
      change finSumNat C.n (fun k => (unpackFwd C.baseB C.n uRevP).getD k.val 0) = _
      rw [← hFR, list_sum_reverse_eq C.n _ (unpackFwd_length C.baseB C.n _)]
    have hRevSumEqC : foldSumUnpack C.baseB C.n cRevP =
        foldSumUnpack C.baseB C.n ((flattenNatChunks C.cFwdChunks).getD i.val 0) := by
      have hFR := (checkFwdRevPair_sound C.baseB C.n _ _ hcFR).2 i.val (by rw [hCFLen]; exact i.isLt)
      rw [foldSumUnpack_eq C.baseB C.n cRevP, foldSumUnpack_eq C.baseB C.n ((flattenNatChunks C.cFwdChunks).getD i.val 0)]
      change finSumNat C.n (fun k => (unpackFwd C.baseB C.n cRevP).getD k.val 0) = _
      rw [← hFR, list_sum_reverse_eq C.n _ (unpackFwd_length C.baseB C.n _)]
    rw [hSumU_i, hSumC_i, ← hRevSumEqU, ← hRevSumEqC] at hiBound
    let uSum := foldSumUnpack C.baseB C.n uRevP
    let cSum := foldSumUnpack C.baseB C.n cRevP
    rw [rowCholAbsAllChunks_eq_flat _ _ _ _ _ _ _ _ _ _ 0 C.uFwdChunks C.uSumChunks C.cFwdChunks C.cSumChunks hLensUS hLensCF hLensCS] at hiBound
    rw [rowCholAbsFlat_eq_finSumNat _ _ _ _ _ C.n _ _ _ _ _ C.n 0 _ _ _ _ hUFLen huSumEq hCFLen hcSumEq] at hiBound
    rw [natPow_eq_pow] at hiBound
    have hEqSum : finSumNat C.n (fun j : Fin C.n => (Δ i j).natAbs) =
        finSumNat C.n (fun j : Fin C.n =>
          let uFwdP := (flattenNatChunks C.uFwdChunks).getD j.val 0
          let cFwdP := (flattenNatChunks C.cFwdChunks).getD j.val 0
          let uFSum := foldSumUnpack C.baseB C.n uFwdP
          let cFSum := foldSumUnpack C.baseB C.n cFwdP
          let kdotU := ((uFwdP * uRevP) / C.baseB ^ (C.n - 1)) % C.baseB
          let kdotC := ((cFwdP * cRevP) / C.baseB ^ (C.n - 1)) % C.baseB
          let pos := kdotU + kdotC + 2 * C.n * C.offsetM * C.offsetM
          let neg := C.offsetM * (uSum + uFSum + cSum + cFSum)
          if i.val == 0 + j.val then absDiffNat (C.mu * C.mu + neg) pos else absDiffNat pos neg) := by
      congr 1; funext j
      simp only [Nat.zero_add]
      unfold Δ
      rw [finSum_add]
      have hUdot := chunks_dot_identity C.baseB C.offsetM C.n hn1 hM1 hBase hBpos
        C.uFwdChunks C.uRevChunks hUFLen hURLen hufChk hurChk huFR i j
      have hCdot := chunks_dot_identity C.baseB C.offsetM C.n hn1 hM1 hBase hBpos
        C.cFwdChunks C.cRevChunks hCFLen hCRLen hcfChk hcrChk hcFR i j
      simp only [U, L] at *
      rw [hUdot, hCdot]
      have hdiag : (i = j) ↔ ((i.val == j.val) = true) := by
        constructor
        · intro h; subst h; simp
        · intro h; exact Fin.ext (beq_iff_eq.mp h)
      have hite : (if i = j then Int.ofNat (C.mu * C.mu) else 0) =
                  (if (i.val == j.val) = true then Int.ofNat (C.mu * C.mu) else 0) := by
        by_cases h : i = j
        · rw [ite_eq_left h, ite_eq_left (hdiag.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun ht => h (hdiag.mpr ht))]
      rw [hite]
      exact delta_natAbs_eq (C.mu * C.mu) C.n C.offsetM
        ((((flattenNatChunks C.uFwdChunks).getD j.val 0 * uRevP) / C.baseB ^ (C.n - 1)) % C.baseB)
        ((((flattenNatChunks C.cFwdChunks).getD j.val 0 * cRevP) / C.baseB ^ (C.n - 1)) % C.baseB)
        uSum (foldSumUnpack C.baseB C.n ((flattenNatChunks C.uFwdChunks).getD j.val 0))
        cSum (foldSumUnpack C.baseB C.n ((flattenNatChunks C.cFwdChunks).getD j.val 0))
        (i.val == j.val)
    unfold rowAbsInt
    rw [← intOfNat_finSumNat, hEqSum]
    exact Int.ofNat_le.mpr hiBound
  exact cholesky_spectral_l2_sq_bound C.n U L C.mu C.deltaInf hSym hRow

/-! ## Row-Packed `KroneckerBezoutCert.matU` vs Column-Packed Equality Check -/

def peelHeads (cols : List (List Nat)) : List Nat :=
  cols.map (fun col => match col with | [] => 0 | x :: _ => x)

def peelTails (cols : List (List Nat)) : List (List Nat) :=
  cols.map (fun col => match col with | [] => [] | _ :: xs => xs)

private theorem peelHeads_getD (cols : List (List Nat)) (k : Nat) (hk : k < cols.length) :
    (peelHeads cols).getD k 0 = (cols.getD k []).getD 0 0 := by
  simp only [peelHeads, List.getD, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
  cases cols[k] <;> rfl

private theorem peelTails_length (cols : List (List Nat)) : (peelTails cols).length = cols.length := by
  simp [peelTails]

private theorem peelTails_getD (cols : List (List Nat)) (k t : Nat) (hk : k < cols.length) :
    ((peelTails cols).getD k []).getD t 0 = (cols.getD k []).getD (t + 1) 0 := by
  simp only [peelTails, List.getD, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
  cases cols[k] with
  | nil => simp
  | cons x xs => simp

def checkAllRowsMatchCols (B n : Nat) : List (List Nat) → List Nat → Bool
  | _, [] => true
  | colLists, P :: Ps =>
      decide (unpackFwd B n P == peelHeads colLists) &&
      checkAllRowsMatchCols B n (peelTails colLists) Ps

theorem checkAllRowsMatchCols_sound (B n : Nat) :
    (colLists : List (List Nat)) → (rs : List Nat) →
    checkAllRowsMatchCols B n colLists rs = true →
    ∀ t : Nat, t < rs.length →
      ∀ k : Nat, k < colLists.length →
        (unpackFwd B n (rs.getD t 0)).getD k 0 = (colLists.getD k []).getD t 0
  | _, [], _, _, ht, _, _ => by simp at ht
  | colLists, P :: Ps, h, t, ht, k, hk => by
      simp only [checkAllRowsMatchCols, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      cases t with
      | zero =>
          simp only [List.getD_cons_zero]
          rw [h.1, peelHeads_getD colLists k hk]
      | succ t' =>
          have ih := checkAllRowsMatchCols_sound B n (peelTails colLists) Ps h.2 t'
            (Nat.lt_of_succ_lt_succ ht) k (by rw [peelTails_length]; exact hk)
          rw [peelTails_getD colLists k t' hk] at ih
          simpa using ih

def checkBezoutMatchesCholesky (B : KroneckerBezoutCert) (K : KroneckerCholeskyCert) : Bool :=
  let colLists := (flattenNatChunks K.uFwdChunks).map (unpackFwd K.baseB K.n)
  decide (B.n == K.n) &&
  decide (B.baseB == K.baseB) &&
  decide (B.offsetM == K.offsetM) &&
  checkAllRowsMatchCols B.baseB B.n colLists (flattenNatChunks B.uPackedChunks)

theorem bezout_matU_eq_cholesky_matU (B : KroneckerBezoutCert) (K : KroneckerCholeskyCert)
    (hBlen : (flattenNatChunks B.uPackedChunks).length = B.n)
    (hKlen : (flattenNatChunks K.uFwdChunks).length = K.n)
    (hMatch : checkBezoutMatchesCholesky B K = true)
    (hn : B.n = K.n) :
    ∀ i k : Fin B.n,
      B.matU i k = matFromPackedCols K.baseB K.offsetM K.n K.uFwdChunks ⟨i.val, hn ▸ i.isLt⟩ ⟨k.val, hn ▸ k.isLt⟩ := by
  unfold checkBezoutMatchesCholesky at hMatch
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨⟨_, hBase⟩, hOff⟩, hAll⟩
  intro i k
  unfold KroneckerBezoutCert.matU matFromPackedCols
  dsimp only
  have hkLt : k.val < ((flattenNatChunks K.uFwdChunks).map (unpackFwd K.baseB K.n)).length := by
    rw [List.length_map, hKlen, ← hn]; exact k.isLt
  have hget := checkAllRowsMatchCols_sound B.baseB B.n _ (flattenNatChunks B.uPackedChunks) hAll
    i.val (by rw [hBlen]; exact i.isLt) k.val hkLt
  rw [hget]
  have hcolMap : (((flattenNatChunks K.uFwdChunks).map (unpackFwd K.baseB K.n)).getD k.val []) =
      unpackFwd K.baseB K.n ((flattenNatChunks K.uFwdChunks).getD k.val 0) := by
    have hkl : k.val < (flattenNatChunks K.uFwdChunks).length := by rw [hKlen, ← hn]; exact k.isLt
    simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hkl]
  rw [hcolMap, hOff]

theorem bezout_sharp_u_l2_from_cholesky (B : KroneckerBezoutCert) (K : KroneckerCholeskyCert)
    (hMetaB : B.checkMeta = true)
    (hMetaK : K.checkMeta = true)
    (hRowsK : allCholBatchesOk (natPow K.baseB (K.n - 1)) K.baseB (K.mu * K.mu)
                (2 * K.n * K.offsetM * K.offsetM) K.offsetM K.n K.deltaInf
                K.uFwdChunks K.uSumChunks K.cFwdChunks K.cSumChunks 0
                K.uRevChunks K.uSumChunks K.cRevChunks K.cSumChunks = true)
    (hMatch : checkBezoutMatchesCholesky B K = true)
    (hn : B.n = K.n) :
    ∀ v : Fin B.n → Int,
      l2Sq B.n (matVec B.n B.matU v) ≤ (K.mu * K.mu + K.deltaInf) * l2Sq B.n v := by
  have hBlen : (flattenNatChunks B.uPackedChunks).length = B.n := by
    unfold KroneckerBezoutCert.checkMeta at hMetaB
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMetaB
    rw [flattenNatChunks_length]; exact hMetaB.1.1.1.1.1.1.2
  have hKlen : (flattenNatChunks K.uFwdChunks).length = K.n := by
    unfold KroneckerCholeskyCert.checkMeta at hMetaK
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMetaK
    rw [flattenNatChunks_length]; exact hMetaK.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hEq := bezout_matU_eq_cholesky_matU B K hBlen hKlen hMatch hn
  have hSound := valid_kronecker_cholesky_sound K hMetaK hRowsK
  cases B with
  | mk lbl nB wB sB mB uPB aPB uIB uOB rFB =>
    cases K with
    | mk nK wK mK muK dK ufK urK cfK crK usK csK =>
      dsimp only at hn hEq hSound ⊢
      subst hn
      intro v
      have hm : matVec nB (KroneckerBezoutCert.matU ⟨lbl, nB, wB, sB, mB, uPB, aPB, uIB, uOB, rFB⟩) v =
                matVec nB (matFromPackedCols (KroneckerCholeskyCert.baseB ⟨nB, wK, mK, muK, dK, ufK, urK, cfK, crK, usK, csK⟩) mK nB ufK) v := by
        funext i; unfold matVec; congr 1; funext k; rw [hEq i k]
      rw [hm]
      exact hSound v

/-- Unified pure-kernel theorem combining `KroneckerBezoutCert` (residual `‖sI - UA‖_F ≤ rFrob`)
    with `KroneckerCholeskyCert` (sharp spectral `‖U‖_2^2 ≤ μ^2 + δ_∞`) at arbitrary dimension `n`. -/
theorem kronecker_bezout_cholesky_resolvent_sound (B : KroneckerBezoutCert) (K : KroneckerCholeskyCert)
    (hMetaB : B.checkMeta = true)
    (hFrobB : totalFrobSqChunks B ≤ B.rFrobBound * B.rFrobBound)
    (hMetaK : K.checkMeta = true)
    (hRowsK : allCholBatchesOk (natPow K.baseB (K.n - 1)) K.baseB (K.mu * K.mu)
                (2 * K.n * K.offsetM * K.offsetM) K.offsetM K.n K.deltaInf
                K.uFwdChunks K.uSumChunks K.cFwdChunks K.cSumChunks 0
                K.uRevChunks K.uSumChunks K.cRevChunks K.cSumChunks = true)
    (hMatch : checkBezoutMatchesCholesky B K = true)
    (hn : B.n = K.n) :
    ∀ x : Fin B.n → Int,
      (B.scale - B.rFrobBound) * (B.scale - B.rFrobBound) * l2Sq B.n x ≤
      (K.mu * K.mu + K.deltaInf) * l2Sq B.n (matVec B.n B.matA x) ∧
      (matVec B.n B.matA x = (fun _ => 0) → ∀ i : Fin B.n, x i = 0) := by
  have hUSq := bezout_sharp_u_l2_from_cholesky B K hMetaB hMetaK hRowsK hMatch hn
  unfold KroneckerBezoutCert.checkMeta at hMetaB
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMetaB
  rcases hMetaB with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, _⟩, _⟩, hM1⟩, hBase⟩, huLen⟩, haLen⟩, huChk⟩, haChk⟩, _⟩, _⟩, hrLt⟩
  have hUflatLen : (flattenNatChunks B.uPackedChunks).length = B.n := by
    rw [flattenNatChunks_length]; exact huLen
  have hAflatLen : (flattenNatChunks B.aPackedChunks).length = B.n := by
    rw [flattenNatChunks_length]; exact haLen
  have hBpos : 0 < B.baseB := by
    have hKpos : 0 < B.n * (2 * B.offsetM) * (2 * B.offsetM) :=
      Nat.mul_pos (Nat.mul_pos hn1 (by omega)) (by omega)
    omega
  let R : Fin B.n → Fin B.n → Int := fun i j =>
    (if i = j then Int.ofNat B.scale else 0) - matMul B.n B.matU B.matA i j
  have hFrobEq : frobSq B.n R = totalFrobSqChunks B := by
    unfold totalFrobSqChunks
    rw [totalFrobSqGo_eq_flat, natPow_eq_pow]
    rw [flatNatSumIdx_eq_finSumNat _ _ B.n 0 hUflatLen]
    unfold frobSq
    congr 1; funext i
    simp only [Nat.zero_add]
    rw [rowFrobSqAllChunks_eq_flat, flatNatSumIdx_eq_finSumNat _ _ B.n 0 hAflatLen]
    congr 1; funext j
    simp only [Nat.zero_add]
    let P := (flattenNatChunks B.uPackedChunks).getD i.val 0
    let Q := (flattenNatChunks B.aPackedChunks).getD j.val 0
    have hPmem : P ∈ flattenNatChunks B.uPackedChunks := getD_mem_of_lt 0 _ i.val (by rw [hUflatLen]; exact i.isLt)
    have hQmem : Q ∈ flattenNatChunks B.aPackedChunks := getD_mem_of_lt 0 _ j.val (by rw [hAflatLen]; exact j.isLt)
    have hPchk := checkPackedChunks_mem B.baseB B.offsetM B.n B.uInf B.uPackedChunks P huChk hPmem
    have hQchk := checkPackedChunks_mem B.baseB B.offsetM B.n (B.n * (2 * B.offsetM)) B.aPackedChunks Q haChk hQmem
    have hPscan := scanPackedRow_correct B.baseB B.offsetM hBpos B.n P
    have hQscan := scanPackedRow_correct B.baseB B.offsetM hBpos B.n Q
    let u := unpackFwd B.baseB B.n P
    let qUnp := unpackFwd B.baseB B.n Q
    let a := qUnp.reverse
    have huBd : ∀ d ∈ u, d < 2 * B.offsetM := hPscan.2 hPchk.2.1
    have hqBd : ∀ d ∈ qUnp, d < 2 * B.offsetM := hQscan.2 hQchk.2.1
    have haBd : ∀ d ∈ a, d < 2 * B.offsetM := fun d hd => hqBd d (List.mem_reverse.mp hd)
    have huLn : u.length = B.n := unpackFwd_length B.baseB B.n P
    have haLn : a.length = B.n := by rw [List.length_reverse, unpackFwd_length]
    have hPpack : packFwd B.baseB u = P := packFwd_unpackFwd B.baseB hBpos B.n P (hPscan.1 hPchk.1)
    have hQpack : packRev B.baseB a = Q := by
      unfold packRev; rw [List.reverse_reverse]
      exact packFwd_unpackFwd B.baseB hBpos B.n Q (hQscan.1 hQchk.1)
    have hkron := kronecker_packed_middle_coeff_eq_dotNat B.baseB B.n (2 * B.offsetM) u a
      hn1 (by omega) huLn haLn huBd haBd hBase
    rw [hPpack, hQpack] at hkron
    have hMulEq : matMul B.n B.matU B.matA i j =
        Int.ofNat (((P * Q) / B.baseB ^ (B.n - 1)) % B.baseB + B.n * B.offsetM * B.offsetM) -
        Int.ofNat (B.offsetM * (foldSumUnpack B.baseB B.n P + foldSumUnpack B.baseB B.n Q)) := by
      unfold matMul KroneckerBezoutCert.matU KroneckerBezoutCert.matA
      rw [int_centered_dot_identity B.n B.offsetM u a huLn haLn, hkron]
      have hus : finSumNat B.n (fun k : Fin B.n => u.getD k.val 0) = foldSumUnpack B.baseB B.n P :=
        (foldSumUnpack_eq B.baseB B.n P).symm
      have has : finSumNat B.n (fun k : Fin B.n => a.getD k.val 0) = foldSumUnpack B.baseB B.n Q := by
        rw [list_sum_reverse_eq B.n qUnp (unpackFwd_length B.baseB B.n Q)]
        exact (foldSumUnpack_eq B.baseB B.n Q).symm
      rw [hus, has]
    have hRabs : (R i j).natAbs =
        if i.val == j.val then
          absDiffNat (B.scale + B.offsetM * (foldSumUnpack B.baseB B.n P + foldSumUnpack B.baseB B.n Q))
                     (((P * Q) / B.baseB ^ (B.n - 1)) % B.baseB + B.n * B.offsetM * B.offsetM)
        else
          absDiffNat (((P * Q) / B.baseB ^ (B.n - 1)) % B.baseB + B.n * B.offsetM * B.offsetM)
                     (B.offsetM * (foldSumUnpack B.baseB B.n P + foldSumUnpack B.baseB B.n Q)) := by
      have hdiag : (i = j) ↔ ((i.val == j.val) = true) := by
        constructor
        · intro h; subst h; simp
        · intro h; exact Fin.ext (beq_iff_eq.mp h)
      have hnr := nat_abs_residual_eq B.scale
        (((P * Q) / B.baseB ^ (B.n - 1)) % B.baseB + B.n * B.offsetM * B.offsetM)
        (B.offsetM * (foldSumUnpack B.baseB B.n P + foldSumUnpack B.baseB B.n Q))
        (i.val == j.val)
      cases hbij : (i.val == j.val) with
      | true =>
          have hij : i = j := hdiag.mpr hbij
          have hRi : R i j = Int.ofNat B.scale - matMul B.n B.matU B.matA i j := by simp [R, hij]
          rw [hRi, hMulEq]; simpa [hbij] using hnr
      | false =>
          have hne : i ≠ j := fun h => by have := hdiag.mp h; simp [hbij] at this
          have hRi : R i j = -matMul B.n B.matU B.matA i j := by simp [R, hne]
          rw [hRi, hMulEq]; simpa [hbij] using hnr
    rw [hRabs]
  have hRSq : ∀ v : Fin B.n → Int, l2Sq B.n (matVec B.n R v) ≤ (B.rFrobBound * B.rFrobBound) * l2Sq B.n v := by
    intro v
    have hf := frobenius_matrix_l2_sq_bound B.n R v
    have hle : frobSq B.n R ≤ B.rFrobBound * B.rFrobBound := by rw [hFrobEq]; exact hFrobB
    exact Nat.le_trans hf (Nat.mul_le_mul_right _ hle)
  exact dyadic_bezout_l2_resolvent_and_injective B.n B.scale B.rFrobBound (K.mu * K.mu + K.deltaInf)
    B.matU B.matA hrLt hRSq hUSq

/-! ## Per-Row Decomposition Lemmas (Avoids Kernel Exponential Reduction on Sparse Reversed Factors) -/

theorem checkPackedChunkRows_cons (B M n rowLim P : Nat) (Ps : List Nat)
    (h1 : checkPackedChunkRows B M n rowLim [P] = true)
    (h2 : checkPackedChunkRows B M n rowLim Ps = true) :
    checkPackedChunkRows B M n rowLim (P :: Ps) = true := by
  simp only [checkPackedChunkRows, Bool.and_eq_true] at h1 ⊢
  exact ⟨h1.1, h2⟩

theorem checkPackedChunks_cons (B M n rowLim : Nat) (c : List Nat) (cs : List (List Nat))
    (h1 : checkPackedChunkRows B M n rowLim c = true)
    (h2 : checkPackedChunks B M n rowLim cs = true) :
    checkPackedChunks B M n rowLim (c :: cs) = true := by
  simp only [checkPackedChunks, Bool.and_eq_true]
  exact ⟨h1, h2⟩

theorem checkPackedChunkRows_of_getD (B M n rowLim : Nat) :
    (ps : List Nat) →
    (∀ i : Nat, i < ps.length → checkPackedChunkRows B M n rowLim [ps.getD i 0] = true) →
    checkPackedChunkRows B M n rowLim ps = true
  | [], _ => rfl
  | P :: Ps, h =>
      checkPackedChunkRows_cons B M n rowLim P Ps
        (by simpa using h 0 (by simp))
        (checkPackedChunkRows_of_getD B M n rowLim Ps (fun i hi => by
          simpa using h (i + 1) (Nat.succ_lt_succ hi)))

theorem checkFwdRevPair_cons (B n P Q : Nat) (Ps Qs : List Nat)
    (h1 : checkFwdRevPair B n [P] [Q] = true)
    (h2 : checkFwdRevPair B n Ps Qs = true) :
    checkFwdRevPair B n (P :: Ps) (Q :: Qs) = true := by
  simp only [checkFwdRevPair, Bool.and_eq_true] at h1 ⊢
  exact ⟨h1.1, h2⟩

theorem checkFwdRevPair_append (B n : Nat) :
    (p1 p2 q1 q2 : List Nat) →
    p1.length = q1.length →
    checkFwdRevPair B n p1 q1 = true →
    checkFwdRevPair B n p2 q2 = true →
    checkFwdRevPair B n (p1 ++ p2) (q1 ++ q2) = true
  | [], p2, [], q2, _, _, h2 => by simpa using h2
  | P :: p1s, p2, Q :: q1s, q2, hl, h1, h2 => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.cons_append, checkFwdRevPair, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, checkFwdRevPair_append B n p1s p2 q1s q2 hl h1.2 h2⟩
  | _ :: _, _, [], _, hl, _, _ => by simp at hl
  | [], _, _ :: _, _, hl, _, _ => by simp at hl

theorem checkFwdRevPair_of_getD (B n : Nat) :
    (ps qs : List Nat) → ps.length = qs.length →
    (∀ i : Nat, i < ps.length → checkFwdRevPair B n [ps.getD i 0] [qs.getD i 0] = true) →
    checkFwdRevPair B n ps qs = true
  | [], [], _, _ => rfl
  | _ :: _, [], hl, _ => by simp at hl
  | [], _ :: _, hl, _ => by simp at hl
  | P :: Ps, Q :: Qs, hl, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      exact checkFwdRevPair_cons B n P Q Ps Qs
        (by simpa using h 0 (by simp))
        (checkFwdRevPair_of_getD B n Ps Qs hl (fun i hi => by
          simpa using h (i + 1) (Nat.succ_lt_succ hi)))

end VerifiedCAP
