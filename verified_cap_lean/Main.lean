/-
  Main.lean
  =========
  VerifiedCAP executable summary printer for Stage U Kronecker Matrix-Bezout
  and 2x2 Schur-Neumann certificates (16, 60, and 128 DOFs).
-/

import VerifiedCAP.NSStageUCertificates

open VerifiedCAP

def main : IO Unit := do
  IO.println "=== VerifiedCAP v5.0.0 — Pure Lean 4.36.0 Co-Moving R^3 Galerkin CAP ==="
  IO.println s!"16-DOF Kronecker Bezout : checkMeta={cert16.checkMeta}, uInf={cert16.uInf}, uOne={cert16.uOne}, rFrob={cert16.rFrobBound}, scale={cert16.scale}"
  IO.println s!"16-DOF Cholesky L^2     : isValid={cert16Chol.isValid}, mu={cert16Chol.mu}, deltaInf={cert16Chol.deltaInf}"
  IO.println s!"60-DOF Kronecker Bezout : checkMeta={cert60.checkMeta}, uInf={cert60.uInf}, uOne={cert60.uOne}, rFrob={cert60.rFrobBound}, scale={cert60.scale}"
  IO.println s!"128-DOF Kronecker Bezout: checkMeta={cert128.checkMeta}, uInf={cert128.uInf}, uOne={cert128.uOne}, rFrob={cert128.rFrobBound}, scale={cert128.scale}"
  IO.println s!"SchurTailBudget (16)    : isValid={budget16.isValid}, mTotalNum={budget16.mTotalNum}/{budget16.scaleD}, etaCertLo={budget16.etaCertLoNum}/{budget16.scaleD}, E_Leray={budget16.eLerayResNum}/{budget16.scaleD}"
  IO.println s!"SchurTailBudget (60)    : isValid={budget60.isValid}, mTotalNum={budget60.mTotalNum}/{budget60.scaleD}, etaCertLo={budget60.etaCertLoNum}/{budget60.scaleD}, E_Leray={budget60.eLerayResNum}/{budget60.scaleD}"
  IO.println s!"SchurTailBudget (128)   : isValid={budget128.isValid}, mTotalNum={budget128.mTotalNum}/{budget128.scaleD}, etaCertLo={budget128.etaCertLoNum}/{budget128.scaleD}, E_Leray={budget128.eLerayResNum}/{budget128.scaleD}"
