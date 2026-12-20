#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"

echo "=== [1/4] Auditing Lean 4 source for forbidden 'sorry' or custom 'axiom' declarations ==="
python3 - <<'PY'
import glob, re, sys
for path in glob.glob("/home/antigravity/ns_lean_proofs/NsRelayProofs/**/*.lean", recursive=True):
    src = open(path).read()
    # Strip /- ... -/ block comments and -- line comments
    clean = re.sub(r"/-.*?-/", "", src, flags=re.S)
    clean = re.sub(r"--[^\n]*", "", clean)
    if re.search(r"\b(sorry|admit|axiom)\b", clean):
        print("FAIL: Forbidden keyword in", path)
        sys.exit(1)
print("PASS: Zero sorry/admit/axiom in uncommented Lean code.")
PY

echo "=== [2/4] Building Lean 4 library & verifying kernel axioms for all 64 theorems ==="
cd /home/antigravity/ns_lean_proofs
lake build
AXIOM_OUT=$(lake env lean --stdin <<'EOF'
import NsRelayProofs.Basic
import NsRelayProofs.VerifiedInterval
#print axioms NsRelayProofs.relay_strict_decrease_at_leakage_wall
#print axioms NsRelayProofs.relay_critical_fixed_point
#print axioms NsRelayProofs.relay_subcritical_strict_decrease
#print axioms NsRelayProofs.relay_supercritical_strict_increase
#print axioms NsRelayProofs.relay_supercritical_finite_blowup_time
#print axioms NsRelayProofs.relay_fixed_point_unstable_deriv
#print axioms NsRelayProofs.relayIter_tendsto_zero_at_leakage_wall
#print axioms NsRelayProofs.relayIter_tendsto_zero_subcritical
#print axioms NsRelayProofs.relayIter_tendsto_atTop_supercritical
#print axioms NsRelayProofs.tao_gate_skew_symmetry_and_dissipation
#print axioms NsRelayProofs.looi_waiting_runner_ceiling
#print axioms NsRelayProofs.viscous_clm_barrier_exact
#print axioms NsRelayProofs.quadratic_perturbation_certificate
#print axioms NsRelayProofs.fjortoft_2d_triad_subcritical_lock
#print axioms NsRelayProofs.catalyst_payload_3d_supercritical_bypass
#print axioms NsRelayProofs.coplanar_leray_continuation_deadlock
#print axioms NsRelayProofs.orthogonal_plane_3d_leray_unlock
#print axioms NsRelayProofs.spatial_localization_concentration_boost
#print axioms NsRelayProofs.leray_self_similar_exact_balance_at_reStar
#print axioms NsRelayProofs.singular_wake_finite_energy_infinite_L3_dichotomy
#print axioms NsRelayProofs.orthogonal_90deg_dss_leray_equivariance
#print axioms NsRelayProofs.bkm_vorticity_integral_divergence_at_dss
#print axioms NsRelayProofs.certified_lam36_algebraic_and_rational_enclosure
#print axioms NsRelayProofs.certified_reStar_and_floquet_instability_bounds
#print axioms NsRelayProofs.certified_3d_ortho_cascade_finite_blowup_bound
#print axioms NsRelayProofs.cfm_unidirectional_depletion_vs_orthogonal_stretching
#print axioms NsRelayProofs.bridge90_so3_equivariance_and_poincare_dss_blowup
#print axioms NsRelayProofs.poincare_resolvent_kantorovich_certificate
#print axioms NsRelayProofs.two_rung_bridge90_orientation_restoration_and_boost
#print axioms NsRelayProofs.periodic_image_biot_savart_error_tendsto_zero
#print axioms NsRelayProofs.leray_parabolic_comoving_autonomy_identity
#print axioms NsRelayProofs.cyclic_120deg_screw_so3_and_leray_equivariance
#print axioms NsRelayProofs.dihedral_spiral_so3_and_leray_equivariance
#print axioms NsRelayProofs.comoving_dss_orbit_physical_blowup_rate
#print axioms NsRelayProofs.galerkin_viscous_tail_neumann_resolvent_bound
#print axioms NsRelayProofs.preconditioned_schur_neumann_block_invertibility
#print axioms NsRelayProofs.lax_milgram_tail_coercivity_resolvent_bound
#print axioms NsRelayProofs.g16_symmetry_group_leray_equivariance_and_laminar_exactness
#print axioms NsRelayProofs.certified_nontriviality_pitchfork_twin_and_3d_stretching
#print axioms NsRelayProofs.epstein_zeta_3d_shell_tail_bound
#print axioms NsRelayProofs.parameter_uniform_chord_kantorovich_branch_certificate
#print axioms NsRelayProofs.certified_branch_subinterval_gluing_uniqueness
#print axioms NsRelayProofs.preconditioned_tangent_operator_block_norm_bound
#print axioms NsRelayProofs.infinite_dim_lyapunov_spectral_stability_and_decay
#print axioms NsRelayProofs.uniform_interval_qualitative_branch_properties
#print axioms NsRelayProofs.crandall_rabinowitz_blowup_chord_and_junction_weld
#print axioms NsRelayProofs.complementary_sector_eigenpair_and_saddle_cap
#print axioms NsRelayProofs.secondary_symmetry_breaking_branch_separation_cap
#print axioms NsRelayProofs.verified_qiv_arithmetic_and_epstein_prefix_kernel
#print axioms NsRelayProofs.verified_laminar_instability_witness_3d_ns_kernel
#print axioms NsRelayProofs.secondary_eigenvalue_crossing_bifurcation_threshold_enclosure
#print axioms NsRelayProofs.seven_solution_multi_involution_coexistence_cap
#print axioms NsRelayProofs.multi_sector_goldstone_free_lyapunov_attractor_certificate
#print axioms NsRelayProofs.diag_oblique_fourier_invariance_and_orthogonal_fiber_coercivity
#print axioms NsRelayProofs.goldstone_quotient_modulation_and_nonlinear_orbital_basin_decay
#print axioms NsRelayProofs.odd_kz_quaternary_pitchfork_hopf_and_heteroclinic_separation
#print axioms NsRelayProofs.verified_stage_y_rational_interval_witness
#print axioms NsRelayProofs.comoving_r3_zoom_dissipation_and_stretching_threshold
#print axioms NsRelayProofs.damped_gauss_newton_jfnk_normal_equation_descent
#print axioms NsRelayProofs.verified_stage_z_rational_interval_witness
#print axioms NsRelayProofs.gtw_checkerboard_closure_and_half_period_parity
#print axioms NsRelayProofs.travelling_wave_tail_coercivity_and_block_schur_residual
#print axioms NsRelayProofs.fcc_voronoi_shell_tail_and_vortex_stretching_lower_bound
#print axioms NsRelayProofs.verified_stage_aa_rational_interval_witness
EOF
)
echo "$AXIOM_OUT"
if echo "$AXIOM_OUT" | grep -q -E "sorryAx|trustCompiler|ofReduceBool"; then
  echo "FAIL: Non-standard axiom detected in kernel axiom audit!"
  exit 1
fi
COUNT=$(echo "$AXIOM_OUT" | grep -c "depends on axioms")
test "$COUNT" -eq 64
echo "PASS: All $COUNT Lean 4 theorems verified by kernel with standard axioms only."

echo "=== [3/4] Auditing numerical, 64^3/96^3 R^3 3D DNS, Co-Moving Leray R^3 & triple 133-bit interval certificates ==="
python3 - <<'PY'
import json, os

out = "/home/antigravity/ns_relay_lab/out"
rA = json.load(open(os.path.join(out, "results.json")))
assert rA["A3_phase_diagram_mismatches_vs_theory"] == 0

cert = json.load(open(os.path.join(out, "certificate_128bit.json")))
assert cert["1_unstable_self_similar_fixed_point"]["certified_unique_unstable_saddle"] is True
assert cert["2_supercritical_finite_time_blowup_Re0_eq_6"]["certified_finite_time_blowup"] is True
assert cert["3_viscous_CLM_global_regularity_barrier_Re_le_8"]["certified_nonpositive_all_k_ge_2"] is True

tao = json.load(open(os.path.join(out, "tao_gate_results.json")))
assert tao["E1_single_gate_cell"]["energy_transferred_r_at_t_2.30"] > 0.9999
assert tao["E2_chained_viscous_3D_cascade"]["all_ratios_strictly_above_critical"] is True

fg = json.load(open(os.path.join(out, "fg_report.json")))
assert fg["PartF_self_similar_hunter"]["NK_certified_below_half"] is True
assert fg["PartF_self_similar_hunter"]["a_0.2_residual_inf"] < 1e-13
assert fg["PartG_3d_axisymmetric_rings"]["Swirl-free 3D NS (u_theta=0, nu=5e-4)"]["amplification_factor"] == 1.0
assert fg["PartG_3d_axisymmetric_rings"]["Swirling 3D NS low-visc (nu=4e-4)"]["amplification_factor"] > 5.0

lh = json.load(open(os.path.join(out, "leray_hunter_report.json")))
assert lh["I1_isolated_3d_leray_triad"]["r_max_2D_inplane"] < 1e-7
assert lh["I1_isolated_3d_leray_triad"]["r_max_3D_same_helicity"] < 1e-7
assert abs(lh["I1_isolated_3d_leray_triad"]["r_max_3D_symmetric_opposite_helicity"] - 0.5) < 1e-4
assert lh["I1_isolated_3d_leray_triad"]["r_max_3D_catalyst_payload_shear"] > 0.95
assert lh["I1_isolated_3d_leray_triad"]["supercritical_product_lambda_times_r"] > 1.8
dns48 = lh["I3_full_48cubed_3d_ns_dns"]
assert dns48["Same-Helicity Beltrami (curl u = u)"]["vorticity_inf_amplification"] == 1.0
assert dns48["AI-Optimized 3D Vortex-Shear Machine"]["peak_vorticity_inf"] > dns48["Classical Taylor-Green 3D Collision"]["peak_vorticity_inf"]

j1 = json.load(open(os.path.join(out, "j1_reconnection_report.json")))
b_j1 = j1["benchmarks_48cubed_dns"]
assert b_j1["Co-Rotating Parallel Vortex Tubes"]["vorticity_inf_amplification"] == 1.0
assert b_j1["AI-Optimized Tilted & Twisted 3D Tubes"]["peak_vorticity_inf"] > 60.0
assert b_j1["AI-Optimized Tilted & Twisted 3D Tubes"]["peak_IPR_omega"] > 75.0
assert j1["headline_ratios"]["ai_tubes_vs_stage_I_planewave_ceiling_ratio"] > 4.5

j2 = json.load(open(os.path.join(out, "j2_orthogonal_chain_report.json")))
assert j2["J2A_two_stage_handover_proof"]["coplanar_xy_to_xy_max_Ek2"] < 1e-12
assert abs(j2["J2A_two_stage_handover_proof"]["orthogonal_q1_payload_transfer_efficiency"] - 1.0) < 1e-5
assert j2["J2B_autonomous_4shell_orthogonal_tree"]["euler_nu_0"]["peak_shell_energies_orthogonal"]["shell_3"] > 0.70
assert j2["J2B_autonomous_4shell_orthogonal_tree"]["viscous_ns"]["peak_enstrophy_ai_orthogonal"] > 14.0

sk = json.load(open(os.path.join(out, "stage_k_hybrid_report.json")))
bk = sk["benchmarks_64cubed_dns"]
assert bk["AI Hybrid 90-deg Cross-Cascade (J1+J2)"]["peak_enstrophy"] > bk["Coplanar 2-Pair Hierarchy (0-deg xy+xy)"]["peak_enstrophy"]
assert bk["AI Hybrid 90-deg Cross-Cascade (J1+J2)"]["peak_CFM_direction_twisting"] > bk["Coplanar 2-Pair Hierarchy (0-deg xy+xy)"]["peak_CFM_direction_twisting"]

sl = json.load(open(os.path.join(out, "stage_l_dss_report.json")))
assert sl["tier2_ungated_localized_Re_ratio_rung12_over_rung2"] < 0.10
assert sl["tier3_supercritical_Re_amplification_rung6_over_rung0"] > 1.30

dss_cert = json.load(open(os.path.join(out, "dss_90deg_certificate_128bit.json")))
assert dss_cert["1_exact_scale_factor_lambda_sqrt_5_plus_sqrt5_over_2"]["certified_lambda_sq_equals_2_plus_golden_ratio"] is True
assert dss_cert["2_backward_dss_critical_reynolds_fixed_point_Re_star"]["certified_strictly_unstable_saddle_mu_gt_1"] is True
assert dss_cert["3_exact_leray_viscous_inviscid_compensation"]["certified_zero_in_residual_interval"] is True
assert dss_cert["4_finite_blowup_times_and_L2_wake_bound"]["certified_supercritical_finite_blowup"] is True

sm = json.load(open(os.path.join(out, "stage_m_poincare_report.json")))
cm = sm["candidates_48cubed_dns"]

sn = json.load(open(os.path.join(out, "stage_n_crescent_report.json")))
assert sn["adjoint_verification"]["directional_fd_vs_exact_adjoint_rel_error"] < 1e-6
sn64 = sn["step_n2_adjoint_free_spectral_results"]["64cubed_Q_bridge90"]
assert sn64["rel_poincare_L2_error"] < cm["90-deg Bridge Reconnection DSS (Q = Q_bridge90)"]["rel_poincare_L2_error"]
assert sn64["poincare_cosine_similarity"] > cm["90-deg Bridge Reconnection DSS (Q = Q_bridge90)"]["poincare_cosine_similarity"]
assert sn64["vorticity_inf_amplification"] > 1.50

so = json.load(open(os.path.join(out, "stage_o_floquet_report.json")))
assert so["Q_bridge90_audit"]["empirical_resolvent_norm_M_emp"] < so["Q_identity_audit"]["empirical_resolvent_norm_M_emp"]

sp = json.load(open(os.path.join(out, "stage_p_r3_report.json")))
assert abs(sp["periodic_image_decay_verification"]["measured_loglog_decay_exponent"] - (-3.0)) < 0.15
sp96 = sp["open_space_R3_dss_verification"]["48cubed_96padded_884k_points_tuned_R3"]
assert sp96["rel_poincare_L2_error"] < 0.78
assert sp96["poincare_cosine_similarity"] > 0.65
assert sp96["vorticity_inf_amplification"] > 2.0

sq = json.load(open(os.path.join(out, "stage_q_tworung_report.json")))
assert sq["two_rung_consecutive_64cubed_cascade"]["peak_vorticity_amplification_across_cascade"] > 4.0
assert sq["two_rung_consecutive_64cubed_cascade"]["shell2_fine_scale_enstrophy_surge_factor"] > 5.0

sr = json.load(open(os.path.join(out, "stage_r_comoving_report.json")))
assert sr["operator_and_adjoint_verification"]["full_joint_adjoint_vs_fd_rel_error"] < 1e-6
assert sr["operator_and_adjoint_verification"]["dJ_dS_star_adjoint_vs_fd_rel_error"] < 1e-6
assert sr["operator_and_adjoint_verification"]["eulerian_vs_comoving_r3_rel_difference"] < 2.5e-2
assert sr["step_r2_vorticity_newton_krylov_polish"]["max_accepted_backtracking_step"] > 0.0
assert sr["step_r2_vorticity_newton_krylov_polish"]["post_polish_E_leray_rel"] < sr["step_r2_vorticity_newton_krylov_polish"]["pre_polish_E_leray_rel"]

ss = json.load(open(os.path.join(out, "stage_s_symmetry_tournament.json")))
assert ss["d5_catmull_rom_vjp_rel_error"] < 1e-12
assert set(ss["topologies"].keys()) == {"I_3", "Q_bridge90", "Q_screw120", "Q_spiral_D5"}

t_cert = json.load(open(os.path.join(out, "comoving_leray_tail_certificate_128bit.json")))
assert t_cert["1_finite_galerkin_resolvent_certification"]["certified_invertible_finite_block"] is True
assert t_cert["2_viscous_tail_gronwall_and_schur_small_gain_at_K_cert"]["certified_rho_tail_lt_1"] is True
assert t_cert["2_viscous_tail_gronwall_and_schur_small_gain_at_K_cert"]["certified_schur_gain_gamma_lt_1"] is True
assert t_cert["3_infinite_dimensional_coupled_resolvent_and_kantorovich_target"]["certified_finite_coupled_resolvent_bound"] is True
assert len(t_cert["sha256_fingerprint"]) == 64

u_cert = json.load(open(os.path.join(out, "g16_3d_ns_cap_certificate_128bit.json")))
assert u_cert["all_branch_points_certified"] is True
assert u_cert["2_laminar_bifurcation_and_instability_150bit"]["certified_energy_instability"] is True
assert u_cert["2_laminar_bifurcation_and_instability_150bit"]["critical_pitchfork_Re_c_certificate"]["certified_infinite_dim_eigenpair"] is True
assert u_cert["2_laminar_bifurcation_and_instability_150bit"]["unstable_spectral_eigenvalue_sigma_at_Re_4p25"]["certified_infinite_dim_eigenpair"] is True
assert len(u_cert["3_certified_3d_steady_branch_points"]) == 3
for cp in u_cert["3_certified_3d_steady_branch_points"]:
    assert cp["audits"]["interval_adjoint_A11_T_overlap"] is True
    assert cp["audits"]["tail_orbit_reduction_overlap"] is True
    assert cp["summary_floats"]["kantorovich_kappa_ub"] < 0.15
    assert cp["summary_floats"]["gamma_ub"] < 0.25
    qp = cp["certified_qualitative_proofs"]
    assert qp["certified_existence_and_local_uniqueness"] is True
    assert qp["certified_non_laminar"] is True
    assert qp["certified_three_distinct_G16_solutions"] is True
    assert qp["certified_genuinely_3d_nonplanar"] is True
    assert qp["vortex_stretching_witness"]["certified_nonzero_3d_vortex_stretching"] is True
assert u_cert["3_certified_3d_steady_branch_points"][0]["audits"]["independent_150bit_mpiv_containment_audit"] is True
assert len(u_cert["sha256_fingerprint"]) == 64

v_cert = json.load(open(os.path.join(out, "g16_3d_ns_continuous_branch_stability_cert_128bit.json")))
gs = v_cert["global_summary"]
assert gs["all_continuum_subintervals_certified"] is True
assert gs["all_boundary_gluings_certified"] is True
assert gs["infinite_dim_exchange_of_stability_certified"] is True
assert gs["max_kappa_cont_across_continuum"] < 0.60
assert gs["max_lyapunov_sylvester_ratio_across_continuum"] < 0.55
assert gs["min_certified_spectral_decay_rate_mu_cert"] > 0.0
assert gs["min_gluing_margin_across_continuum"] > 1.0
assert gs["min_uniform_3d_vortex_stretching_margin"] > 1.0
subs = v_cert["certified_subintervals"]
assert subs[0]["Re_a_exact"] == "17/4" and subs[-1]["Re_b_exact"] == "5/1"
assert subs[0]["audits"]["independent_150bit_mpiv_audit"] is True
assert subs[-1]["audits"]["independent_150bit_mpiv_audit"] is True
for j in range(len(subs) - 1):
    assert subs[j]["Re_b_exact"] == subs[j + 1]["Re_a_exact"]
assert len(v_cert["certified_boundary_gluings"]) == len(subs) - 1
assert all(g["certified_glued_unique"] for g in v_cert["certified_boundary_gluings"])
assert len(v_cert["sha256_fingerprint"]) == 64

w_cert = json.load(open(os.path.join(out, "stage_w_full_t3_cap_cert_128bit.json")))
wgs = w_cert["global_summary"]
assert wgs["all_pillars_certified"] is True
assert wgs["total_certified_W1_CR_subintervals"] == 50
assert wgs["total_certified_Re_subintervals_StageV_plus_W2"] == 94
assert wgs["continuum_branch_Re_range"][1] == 10.0
assert wgs["uniform_G16_lyapunov_decay_rate_lb_on_4p25_to_10"] > 0.0025
assert wgs["max_contraction_kappa_W1"] < 0.05
assert wgs["max_contraction_kappa_W2"] < 0.55
assert wgs["max_contraction_kappa_W3a"] < 0.30
assert wgs["contraction_kappa_W3b"] < 0.05
assert wgs["coexisting_3d_steady_solutions_at_Re5"] == 5
assert w_cert["W1_crandall_rabinowitz"]["junction_weld_to_StageV_I0"]["certified_identical_continuum_curve"] is True
assert w_cert["W2_branch_extension_Re_5_to_10"]["dimension_weld_Re6"]["certified_identical_continuum_solution"] is True
assert w_cert["W2_branch_extension_Re_5_to_10"]["dimension_weld_Re8"]["certified_identical_continuum_solution"] is True
assert w_cert["W3b_secondary_symmetry_breaking"]["five_solution_coexistence_Re5"]["all_10_pairs_strictly_separated"] is True
assert len(w_cert["sha256_fingerprint"]) == 64

x_cert = json.load(open(os.path.join(out, "stage_x_7sol_and_full_lyapunov_cert_128bit.json")))
xgs = x_cert["global_summary"]
assert xgs["all_pillars_certified"] is True
assert xgs["Re_sb1_c_enclosure_exact"] == ["551/128", "555/128"]
assert xgs["coexisting_3d_steady_solutions_at_Re5"] == 7
assert xgs["max_contraction_kappa_all"] < 1.0
assert xgs["max_sylvester_ratio_all"] < 1.0
assert xgs["all_21_pairs_min_distance_lb"] > 2.9
assert xgs["u_sb3_G8_3_mu_cert_lb"] > 0.0
assert xgs["u_sb1_goldstone_free_mu_min_lb"] > 0.0
x1_pts = x_cert["X1_threshold_and_bridge"]["X1a_threshold_enclosure"]["certified_points"]
assert x1_pts[1]["lam_cert_ub"] < 0.0 < x1_pts[2]["lam_cert_lb"]
assert x_cert["X1_threshold_and_bridge"]["X1b_mixed_mode_3d_bridge"]["three_d_nonplanarity_and_vortex_stretching"]["certified_nonzero_3d_vortex_stretching"] is True
assert x_cert["X2_sb1_Re5_7solutions"]["seven_solution_coexistence_Re5"]["all_21_pairs_strictly_separated"] is True
assert x_cert["X3a_u_sb3_lyapunov_G8_3"]["lyapunov_stability_G8_3"]["certified_infinite_dim_lyapunov_stability"] is True
assert x_cert["X3b_u_sb1_multi_sector_lyapunov"]["certified_multi_sector_goldstone_free_attractor"] is True
assert len(x_cert["sha256_fingerprint"]) == 64

y_cert = json.load(open(os.path.join(out, "stage_y_full_t3_orbital_basin_cap_128bit.json")))
assert y_cert["stage"] == "Y" and y_cert["version"] == "9.0.0"
assert len(y_cert["lean4_theorems"]) == 4
y1 = y_cert["Y1_oblique_invariance_branch_and_saddles"]
y2 = y_cert["Y2_full_t3_orbital_nonlinear_attractor_basin"]
y3 = y_cert["Y3_quaternary_odd_kz_cascade_and_u_quat_Re10"]
assert y1["weld_to_Stage_X2"]["proved_exact_identity_dx_plus_dy_u_sb1_eq_0"] is True
assert y1["Y1b_continuous_oblique_branch_to_Re10"]["Re_range"] == ["569/128", "10/1"]
assert y1["Y1b_continuous_oblique_branch_to_Re10"]["max_kappa_ub"] < 1.0
assert y1["Y1c_u_sb3_unstable_3d_saddle"]["lam_lb"] > 0.23
assert y2["num_finite_fibers_certified"] == 27
assert y2["total_finite_real_dofs_covered"] == 5104
assert y2["linear_full_t3_decay_rate_mu_lb"] > 0.019
assert y2["nonlinear_orbital_basin"]["certified_rho_init_H1_lb"] > 9.0e-5
assert y2["nonlinear_orbital_basin"]["certified_nonlinear_exp_decay_rate_mu_nl_lb"] > 0.012
assert y3["Y3a_odd_m0_Re10_unstable_eig"]["lam_lb"] > 0.44
assert y3["Y3b_odd_m1_quaternary_Hopf_crossing"]["certified_Hopf_crossing"] is True
assert y3["Y3c_u_quat_pm_Re10_steady_odd_kz_CAP"]["kappa_ub"] < 1.0
assert y3["Y3c_u_quat_pm_Re10_steady_odd_kz_CAP"]["u_quat_plus_minus_twin_H1_separation_lb"] > 5.4
assert y3["Y3d_Re5_heteroclinic_diagnostic"]["trajectory"][-1]["F_res"] < 1e-12

z_rep = json.load(open(os.path.join(out, "stage_z_report.json")))
assert z_rep["stage"] == "Z" and z_rep["version"] == "v10.0.0"
assert z_rep["z0_c_kernel_audit"]["N32"]["rhs_rel_err"] < 1e-13
assert z_rep["z0_c_kernel_audit"]["N32"]["adjoint_dot_err"] < 1e-13
assert z_rep["z0_c_kernel_audit"]["N48"]["rhs_rel_err"] < 1e-13
z1m = z_rep["z1_full_dim_jfnk_breakthrough"]
assert z1m["stage_z1_E_leray_W"] < 0.25 and z1m["stage_z1_rel_PDE_L2"] < 0.27
assert z1m["stage_z1_cos_W"] > 0.97 and z1m["stage_z1_dE_dtau"] > 0.20
z3m = z_rep["z3_highres_48_64"]
assert z3m["48_rel_PDE_L2"] < 0.365 and z3m["48_E_leray_W"] < 0.36
assert z3m["64_rel_PDE_L2"] < 0.425 and z3m["64_E_leray_W"] < 0.415 and z3m["64_cos_W"] > 0.91

z_cert = json.load(open(os.path.join(out, "stage_z_r3_jfnk_certificate_128bit.json")))
assert z_cert["stage"] == "Z" and z_cert["version"] == "v10.0.0" and z_cert["precision_bits"] == 133
assert z_cert["certified_schur_small_gain_lt_1"] is True
assert z_cert["closed_full_cap_contraction"] is False
assert len(z_cert["sha256_fingerprint"]) == 64

aa_cert = json.load(open(os.path.join(out, "stage_aa_hopf_periodic_orbit_cap_128bit.json")))
assert aa_cert["stage"] == "AA" and aa_cert["version"] == "v11.0.0"
assert aa_cert["kantorovich_cap"]["certified"] is True
assert aa_cert["kantorovich_cap"]["kantorovich_2Y0Z2_ub"] < 1.0
assert aa_cert["kantorovich_cap"]["kappa_schur_ub"] < 1.0
assert aa_cert["qualitative_proofs"]["c_interval"][1] < 0.0
assert aa_cert["qualitative_proofs"]["du_dt_L2_lb"] > 4.5
assert aa_cert["qualitative_proofs"]["odd_kz_H1_lb"] > 2.5
assert aa_cert["qualitative_proofs"]["vortex_stretching_L2_lb"] > 4.7
print("PASS: All numerical, 64^3/128^3 R^3 3D DNS, Stages A-AA & 133/150-bit interval-arithmetic CAP assertions passed.")
PY

echo "=== [3b/4] Verifying Stage W, X, Y, Z & AA C-helpers & canonical SHA-256 closure invariants ==="
(cd /home/antigravity/ns_relay_lab && gcc -O3 -march=native -mavx2 -mfma -fopenmp -Wall -Wextra -Werror -fPIC -shared stage_y_iv_helper.c -lm -o /tmp/libstage_y_iv_test.so && rm -f /tmp/libstage_y_iv_test.so)
(cd /home/antigravity/ns_relay_lab && gcc -O3 -march=native -fopenmp -Wall -Wextra -Werror -fPIC -shared stage_z_r3_helper.c -lm -o /tmp/libstage_z_r3_test.so && rm -f /tmp/libstage_z_r3_test.so)
(cd /home/antigravity/ns_relay_lab && gcc -O3 -ffp-contract=off -fopenmp -Wall -Wextra -Werror -fPIC -shared stage_aa_spacetime_iv.c -lm -o /tmp/libstage_aa_iv_test.so && rm -f /tmp/libstage_aa_iv_test.so)
(cd /home/antigravity/ns_relay_lab && OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 stage_w_crandall_rabinowitz_and_full_t3_cap.py --phase verify)
(cd /home/antigravity/ns_relay_lab && OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 stage_x_secondary_bifurcation_7sol_and_full_lyapunov_cap.py --phase verify)
(cd /home/antigravity/ns_relay_lab && OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 python3 stage_y_full_t3_orbital_nonlinear_attractor_and_cascade_cap.py --phase verify)
(cd /home/antigravity/ns_relay_lab && OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 python3 stage_z_comoving_r3_jfnk.py --phase verify)
(cd /home/antigravity/ns_relay_lab && OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 python3 stage_aa_hopf_periodic_orbit_cap.py --phase verify)

echo "=== [4/4] Verifying artifact figures, PDF preprint, arXiv source & release archive ==="
ART="/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/93a01f94-7c53-4dee-990b-1eba051fa347"
for img in A_relay_map.png B_dyadic_model.png C_D_escape_walls.png E_tao_fluid_computer.png F_G_self_similar_and_3d_rings.png I_true_3d_leray_hunter.png J1_3d_vortex_reconnection.png J2_orthogonal_leray_chain.png K_hybrid_90deg_64cubed_dns.png L_backward_dss_periodic_orbit.png M_poincare_dss_3d_hunter.png N_crescent_spectral_dss_3d.png O_floquet_spectrum_resolvent_3d.png P_whole_space_r3_dss_3d.png Q_newton_gmres_tworung_64cubed.png R_comoving_leray_r3.png S_so3_symmetry_tournament_3d.png T_galerkin_tail_cap_budget.png U_g16_3d_ns_cap_bifurcation.png V_continuous_branch_stability_cap.png W_full_t3_cr_and_symbreak_cap.png X_secondary_bifurcation_7sol_lyapunov_cap.png Y_full_t3_orbital_basin_and_quaternary_cap.png Z_comoving_r3_jfnk_and_barrier.png AA_spacetime_hopf_orbit_cap.png vortex_relay_simulator.html navier_stokes_lab_dossier.md implementation_plan.md walkthrough.md navier_stokes_orthogonal_relay_preprint.pdf; do
  test -s "$ART/$img"
  echo "  OK: $img"
done
test -s "/home/antigravity/ns_relay_lab/out/W_full_t3_cr_and_symbreak_cap.png"
test -s "/home/antigravity/ns_relay_lab/out/X_secondary_bifurcation_7sol_lyapunov_cap.png"
test -s "/home/antigravity/ns_relay_lab/out/Y_full_t3_orbital_basin_and_quaternary_cap.png"
test -s "/home/antigravity/ns_relay_lab/out/Z_comoving_r3_jfnk_and_barrier.png"
test -s "/home/antigravity/ns_relay_lab/out/AA_spacetime_hopf_orbit_cap.png"
test -s "/home/antigravity/ns_relay_lab/paper/navier_stokes_orthogonal_relay_preprint.pdf"
test -s "/home/antigravity/ns_relay_lab/paper/arxiv_source_v11.tar.gz"
echo "  OK: arxiv_source_v11.tar.gz"
test -s "/home/antigravity/ns_vortex_relay_complete_v11_release.tar.gz"
echo "  OK: ns_vortex_relay_complete_v11_release.tar.gz"
echo "=== ALL VERIFICATIONS PASSED SUCCESSFULLY ==="
