/-
  VerifiedCAP.lean
  ================
  Root module for the Pure Lean 4.36.0 Co-Moving Navier–Stokes Dyadic Matrix-Bezout,
  KroneckerCholesky & OpenAI/Lei–Ren Anisotropic Energy Audit Computer-Assisted Proof Suite
  (36 headline theorems, zero Mathlib4 dependencies, zero custom axioms, zero sorry).
-/

import VerifiedCAP.DyadicMatrixBezout
import VerifiedCAP.SchurNeumannBridge
import VerifiedCAP.NSStageUCertificates
import VerifiedCAP.OpenAIAnisotropicEnergy
import VerifiedCAP.NSStageAACertificates
import VerifiedCAP.KroneckerCholesky
import VerifiedCAP.NSStageACCertificates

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

-- Axiom Audit: Theorems 13-18 (NSStageUCertificates — historical v5.0.0 baseline)
#print axioms VerifiedCAP.cert16_kronecker_bezout_certified
#print axioms VerifiedCAP.cert16_cholesky_sharp_l2_certified
#print axioms VerifiedCAP.cert60_kronecker_bezout_certified
#print axioms VerifiedCAP.cert128_kronecker_bezout_certified
#print axioms VerifiedCAP.stage_u_all_three_schur_tail_budgets_certified
#print axioms VerifiedCAP.stage_u_multiscale_16_60_128_resolvent_master

-- Axiom Audit: Theorems 19-25 (OpenAIAnisotropicEnergy — v11.0.0)
#print axioms VerifiedCAP.lei_ren_forward_scalar_strict_mono
#print axioms VerifiedCAP.anisotropic_finite_energy_iff_h_lt_sixth
#print axioms VerifiedCAP.anisotropic_comoving_vorticity_dilation_identity
#print axioms VerifiedCAP.discrete_weighted_derivative_sq_le_dissipation
#print axioms VerifiedCAP.discrete_neg_coupling_le_strain_energy
#print axioms VerifiedCAP.discrete_pressure_flux_factor_bound
#print axioms VerifiedCAP.forced_residual_power_injection_cauchy_schwarz

-- Axiom Audit: Theorems 26-30 (NSStageAACertificates — Stage AA v12.0.0 Track 4 baseline)
#print axioms VerifiedCAP.certAA16_kronecker_bezout_certified
#print axioms VerifiedCAP.certAA16_cholesky_sharp_l2_certified
#print axioms VerifiedCAP.certAA60_kronecker_bezout_certified
#print axioms VerifiedCAP.certAA128_kronecker_bezout_certified
#print axioms VerifiedCAP.stage_aa_multiscale_schur_and_honest_gap_master

-- Axiom Audit: Theorems 31-36 (NSStageACCertificates — Stage AC v12.1.0 KroneckerCholesky at 16/60/128 DOFs)
#print axioms VerifiedCAP.certAC16_kronecker_bezout_certified
#print axioms VerifiedCAP.certAC16_kronecker_cholesky_sharp_certified
#print axioms VerifiedCAP.certAC60_kronecker_bezout_certified
#print axioms VerifiedCAP.certAC60_kronecker_cholesky_sharp_certified
#print axioms VerifiedCAP.certAC128_kronecker_cholesky_sharp_certified
#print axioms VerifiedCAP.stage_ac_multiscale_cholesky_gap_master
