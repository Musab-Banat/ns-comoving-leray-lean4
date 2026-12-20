# Makefile — Unified 3D Navier-Stokes Vortex-Relay & Lean 4 Verification Suite
SHELL := /bin/bash
PYTHON := python3

.PHONY: all verify lean paper stages-core stages-3d stages-phase2 stages-phase3 stages-round3 stages-round4 stages-round5 stages-round6 stages-round7 stages-round8 stages-round9 stages-round10 clean-tex

all: verify

verify:
	bash ./verify_all.sh

lean:
	export PATH="$$HOME/.elan/bin:$$PATH" && cd ../ns_lean_proofs && lake build

paper:
	cd paper && pdflatex -interaction=nonstopmode navier_stokes_orthogonal_relay_preprint.tex && pdflatex -interaction=nonstopmode navier_stokes_orthogonal_relay_preprint.tex

stages-core:
	$(PYTHON) relay_lab.py
	$(PYTHON) escape_walls_lab.py
	$(PYTHON) tao_fluid_gate_lab.py
	$(PYTHON) self_similar_hunter_and_3d_rings.py

stages-3d:
	$(PYTHON) true_3d_leray_hunter.py
	$(PYTHON) stage_j1_vortex_reconnection.py
	$(PYTHON) stage_j2_orthogonal_triad_chain.py
	$(PYTHON) stage_k_hybrid_90deg_cascade_dns.py
	$(PYTHON) stage_l_backward_dss_screw_analysis.py

stages-phase2:
	$(PYTHON) stage_m_poincare_dss_hunter_3d.py
	$(PYTHON) stage_n_crescent_adjoint_dss_3d.py
	$(PYTHON) stage_o_floquet_resolvent_audit.py

stages-phase3:
	$(PYTHON) stage_p_whole_space_r3_dss_3d.py
	$(PYTHON) stage_q_newton_gmres_tworung_3d.py

stages-round3:
	$(PYTHON) stage_r_comoving_leray_r3_solver.py
	$(PYTHON) stage_s_so3_symmetry_tournament_3d.py
	$(PYTHON) stage_t_galerkin_tail_cap_certificate.py

stages-round4:
	$(PYTHON) stage_u_g16_3d_ns_cap.py

stages-round5:
	$(PYTHON) stage_v_continuous_branch_and_stability_cap.py

stages-round6:
	$(PYTHON) stage_w_crandall_rabinowitz_and_full_t3_cap.py --phase verify

stages-round7:
	$(PYTHON) stage_x_secondary_bifurcation_7sol_and_full_lyapunov_cap.py --phase verify

stages-round8:
	$(PYTHON) stage_y_full_t3_orbital_nonlinear_attractor_and_cascade_cap.py --phase verify

stages-round9:
	gcc -O3 -march=native -fopenmp -Wall -Wextra -Werror -fPIC -shared stage_z_r3_helper.c -lm -o libstage_z_r3.so
	$(PYTHON) stage_z_comoving_r3_jfnk.py --phase verify

stages-round10:
	gcc -O3 -ffp-contract=off -Wall -Wextra -Werror -fopenmp -fPIC -shared stage_aa_spacetime_iv.c -lm -o libstage_aa_iv.so
	$(PYTHON) stage_aa_hopf_periodic_orbit_cap.py --phase verify

clean-tex:
	rm -f paper/*.aux paper/*.log paper/*.out paper/*.toc
