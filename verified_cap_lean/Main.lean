/-
  Main.lean
  =========
  VerifiedCAP executable summary printer for historical v5.0.0 Stage R/S baseline
  and Stage AA (v11.0.0) Kronecker Matrix-Bezout & 2x2 Schur-Neumann certificates
  (16, 60, and 128 DOFs).
-/

import VerifiedCAP.NSStageUCertificates
import VerifiedCAP.NSStageAACertificates
import VerifiedCAP.NSStageACCertificates

open VerifiedCAP

def main : IO Unit := do
  IO.println "=== VerifiedCAP v12.1.0 — Pure Lean 4.36.0 Co-Moving R^3 Galerkin CAP (36 Headline Theorems) ==="
  IO.println "--- Historical v5.0.0 Stage R/S Baseline (Theorems 13-18) ---"
  IO.println s!"16-DOF Kronecker Bezout : checkMeta={cert16.checkMeta}, uInf={cert16.uInf}, uOne={cert16.uOne}, rFrob={cert16.rFrobBound}, scale={cert16.scale}"
  IO.println s!"16-DOF Cholesky L^2     : isValid={cert16Chol.isValid}, mu={cert16Chol.mu}, deltaInf={cert16Chol.deltaInf}"
  IO.println s!"60-DOF Kronecker Bezout : checkMeta={cert60.checkMeta}, uInf={cert60.uInf}, uOne={cert60.uOne}, rFrob={cert60.rFrobBound}, scale={cert60.scale}"
  IO.println s!"128-DOF Kronecker Bezout: checkMeta={cert128.checkMeta}, uInf={cert128.uInf}, uOne={cert128.uOne}, rFrob={cert128.rFrobBound}, scale={cert128.scale}"
  IO.println s!"SchurTailBudget (16)    : isValid={budget16.isValid}, mTotalNum={budget16.mTotalNum}/{budget16.scaleD}, etaCertLo={budget16.etaCertLoNum}/{budget16.scaleD}, E_Leray={budget16.eLerayResNum}/{budget16.scaleD}"
  IO.println s!"SchurTailBudget (60)    : isValid={budget60.isValid}, mTotalNum={budget60.mTotalNum}/{budget60.scaleD}, etaCertLo={budget60.etaCertLoNum}/{budget60.scaleD}, E_Leray={budget60.eLerayResNum}/{budget60.scaleD}"
  IO.println s!"SchurTailBudget (128)   : isValid={budget128.isValid}, mTotalNum={budget128.mTotalNum}/{budget128.scaleD}, etaCertLo={budget128.etaCertLoNum}/{budget128.scaleD}, E_Leray={budget128.eLerayResNum}/{budget128.scaleD}"
  IO.println "--- Stage AA v12.0.0 Unforced Q_bridge90 Baseline (Theorems 26-30) ---"
  IO.println s!"AA 16-DOF Kronecker Bezout : checkMeta={certAA16.checkMeta}, uInf={certAA16.uInf}, uOne={certAA16.uOne}, rFrob={certAA16.rFrobBound}, scale={certAA16.scale}"
  IO.println s!"AA 16-DOF Cholesky L^2     : isValid={certAA16Chol.isValid}, mu={certAA16Chol.mu}, deltaInf={certAA16Chol.deltaInf}"
  IO.println s!"AA 60-DOF Kronecker Bezout : checkMeta={certAA60.checkMeta}, uInf={certAA60.uInf}, uOne={certAA60.uOne}, rFrob={certAA60.rFrobBound}, scale={certAA60.scale}"
  IO.println s!"AA 128-DOF Kronecker Bezout: checkMeta={certAA128.checkMeta}, uInf={certAA128.uInf}, uOne={certAA128.uOne}, rFrob={certAA128.rFrobBound}, scale={certAA128.scale}"
  IO.println s!"AA SchurTailBudget (16)    : isValid={budgetAA16.isValid}, mTotalNum={budgetAA16.mTotalNum}/{budgetAA16.scaleD}, etaCertLo={budgetAA16.etaCertLoNum}/{budgetAA16.scaleD}, relPDE48={budgetAA16.eLerayResNum}/{budgetAA16.scaleD}"
  IO.println s!"AA SchurTailBudget (60)    : isValid={budgetAA60.isValid}, mTotalNum={budgetAA60.mTotalNum}/{budgetAA60.scaleD}, etaCertLo={budgetAA60.etaCertLoNum}/{budgetAA60.scaleD}, relPDE48={budgetAA60.eLerayResNum}/{budgetAA60.scaleD}"
  IO.println s!"AA SchurTailBudget (128)   : isValid={budgetAA128.isValid}, mTotalNum={budgetAA128.mTotalNum}/{budgetAA128.scaleD}, etaCertLo={budgetAA128.etaCertLoNum}/{budgetAA128.scaleD}, relPDE48={budgetAA128.eLerayResNum}/{budgetAA128.scaleD}"
  IO.println "--- Stage AC v12.1.0 Deep 48^3 & KroneckerCholesky 16/60/128 (Theorems 31-36) ---"
  IO.println s!"AC 16-DOF Bezout/Cholesky  : metaB={certAC16.checkMeta}, metaK={cholAC16.checkMeta}, mu={cholAC16.mu}, deltaInf={cholAC16.deltaInf}, scale={certAC16.scale}"
  IO.println s!"AC 60-DOF Bezout/Cholesky  : metaB={certAC60.checkMeta}, metaK={cholAC60.checkMeta}, mu={cholAC60.mu}, deltaInf={cholAC60.deltaInf}, scale={certAC60.scale}"
  IO.println s!"AC 128-DOF Bezout/Cholesky : metaB={certAC128.checkMeta}, metaK={cholAC128.checkMeta}, mu={cholAC128.mu}, deltaInf={cholAC128.deltaInf}, scale={certAC128.scale}"
  IO.println s!"AC SchurTailBudget (16)    : isValid={budgetAC16.isValid}, mTotalNum={budgetAC16.mTotalNum}/{budgetAC16.scaleD}, etaCertLo={budgetAC16.etaCertLoNum}/{budgetAC16.scaleD}, relPDE48={budgetAC16.eLerayResNum}/{budgetAC16.scaleD}"
  IO.println s!"AC SchurTailBudget (60)    : isValid={budgetAC60.isValid}, mTotalNum={budgetAC60.mTotalNum}/{budgetAC60.scaleD}, etaCertLo={budgetAC60.etaCertLoNum}/{budgetAC60.scaleD}, relPDE48={budgetAC60.eLerayResNum}/{budgetAC60.scaleD}"
  IO.println s!"AC SchurTailBudget (128)   : isValid={budgetAC128.isValid}, mTotalNum={budgetAC128.mTotalNum}/{budgetAC128.scaleD}, etaCertLo={budgetAC128.etaCertLoNum}/{budgetAC128.scaleD}, relPDE48={budgetAC128.eLerayResNum}/{budgetAC128.scaleD}"
