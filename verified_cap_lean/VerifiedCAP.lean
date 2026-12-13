/-
  VerifiedCAP.lean
  ================
  Root module for the Pure Lean 4.36.0 Co-Moving Navier–Stokes Dyadic Matrix-Bezout
  Computer-Assisted Proof Suite (18 headline theorems, zero Mathlib4 dependencies, zero custom axioms).
-/

import VerifiedCAP.DyadicMatrixBezout
import VerifiedCAP.SchurNeumannBridge
import VerifiedCAP.NSStageUCertificates

-- Axiom Audit: Theorems 1-8 (DyadicMatrixBezout)
#print axioms VerifiedCAP.matVec_assoc
#print axioms VerifiedCAP.cauchy_schwarz_fin_sq
#print axioms VerifiedCAP.frobenius_matrix_l2_sq_bound
#print axioms VerifiedCAP.schur_matrix_l2_sq_bound
#print axioms VerifiedCAP.cholesky_spectral_l2_sq_bound
#print axioms VerifiedCAP.dyadic_bezout_l2_resolvent_and_injective
#print axioms VerifiedCAP.kronecker_packed_middle_coeff_eq_dotNat
#print axioms VerifiedCAP.valid_kronecker_bezout_cert_sound

-- Axiom Audit: Theorems 9-12 (SchurNeumannBridge)
#print axioms VerifiedCAP.quantized_operator_perturbation_bound
#print axioms VerifiedCAP.rational_schur_small_gain_coupled_resolvent
#print axioms VerifiedCAP.rational_kantorovich_and_honest_gap_audit
#print axioms VerifiedCAP.monotone_tail_cutoff_preserves_small_gain

-- Axiom Audit: Theorems 13-18 (NSStageUCertificates)
#print axioms VerifiedCAP.cert16_kronecker_bezout_certified
#print axioms VerifiedCAP.cert16_cholesky_sharp_l2_certified
#print axioms VerifiedCAP.cert60_kronecker_bezout_certified
#print axioms VerifiedCAP.cert128_kronecker_bezout_certified
#print axioms VerifiedCAP.stage_u_all_three_schur_tail_budgets_certified
#print axioms VerifiedCAP.stage_u_multiscale_16_60_128_resolvent_master
