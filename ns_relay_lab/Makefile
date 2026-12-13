# Makefile — Unified 3D Navier-Stokes Vortex-Relay & Lean 4 Verification Suite
SHELL := /bin/bash
PYTHON := python3

.PHONY: all verify lean verifiedcap paper stages-core stages-3d stages-phase2 stages-phase3 stages-round3 stages-stageu clean-tex

all: verify

verify:
	bash ./verify_all.sh

lean: verifiedcap
	if [ -d "../ns_lean_proofs/.lake/build" ]; then export PATH="$$HOME/.elan/bin:$$PATH" && cd ../ns_lean_proofs && lake build; fi

verifiedcap:
	export PATH="$$HOME/.elan/bin:$$PATH" && cd ../verified_cap_lean && lake build && lake env lean VerifiedCAP.lean && lake exe verifiedcap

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

stages-stageu:
	$(PYTHON) stage_u_dyadic_bezout_galerkin.py

clean-tex:
	rm -f paper/*.aux paper/*.log paper/*.out paper/*.toc
