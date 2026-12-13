# 3D Navier–Stokes Orthogonal Vortex-Relay & Lean 4 Formal Verification Suite (Stages A–U, 53 Theorems)

**مختبر سُلّم الدوامات المتعامدة لمعادلات نافييه-ستوكس الثلاثية الأبعاد والبرهنة الرسمية في Lean 4 (الإصدار v5.0.0)**

A self-contained computational fluid dynamics (CFD), autonomous co-moving zoomed $\mathbb{R}^3$ Leray–Navier–Stokes solver, exact discrete-adjoint spectral optimization, $SO(3)$ symmetry tournament, 133-bit interval arithmetic, and dual **Lean 4 formal verification** (`Mathlib4` + standalone `VerifiedCAP`) research suite investigating multi-scale singularity mechanisms for the unforced 3D incompressible Navier–Stokes equations ($\nu > 0, f \equiv 0$) on both $\mathbb{T}^3$ and open whole-space $\mathbb{R}^3$.

---

## Key Architecture & Scientific Highlights

1. **18 Reproducible Python Laboratories (Stages A through U):**
   - `relay_lab.py` (Stages A–B): Exact 1D Reynolds renormalization map $\mathrm{Re}_{n+1} = \mathrm{Re}_n\sqrt{\lambda r}\,e^{-1/(2\mathrm{Re}_n)}$, Leray saddle $\mathrm{Re}_* = 1/\ln(\lambda r)$, and Katz–Pavlović dyadic baseline.
   - `escape_walls_lab.py` (Stages C–D): Looi waiting-runner pre-dissipation ceiling, viscous nonlocal CLM blow-up, and first 133-bit interval certificate (`out/certificate_128bit.json`).
   - `tao_fluid_gate_lab.py` (Stage E): Autonomous 4-mode quadratic pump/rotor delay gates achieving $r = 99.9988\%$ and overcoming $\gamma = 2/5$ unforced 3D viscous scaling.
   - `self_similar_hunter_and_3d_rings.py` (Stages F–G): Newton–Kantorovich self-similar solver ($< 10^{-15}$ residual) and axisymmetric 3D swirling vortex-ring collisions ($68.9\times$ / $44.5\times$ boost).
   - `true_3d_leray_hunter.py` (Stage I): Exact 3D Leray Catalyst–Payload orthogonal shear ($r = 96\%, \lambda r = 1.826 > 1$) vs. plane-wave Bessel sideband dispersion on $48^3$ DNS.
   - `stage_j1_vortex_reconnection.py` (Track J1): Spatial localization & opposite-helicity twisted 3D vortex tubes ($4.77\times$ above plane-wave ceiling, $\|\boldsymbol{\omega}\|_\infty = 68.08, \mathrm{IPR}_\omega = 81.78$).
   - `stage_j2_orthogonal_triad_chain.py` (Track J2): Chained $90^\circ$ triad-plane rotation (`xy -> xz -> yz`) with zero Leray pressure loss ($73.71\%$ arrival at Shell 3, $15.22\times$ viscous 3D enstrophy surge).
   - `stage_k_hybrid_90deg_cascade_dns.py` (Stage K): $64^3$ 3D Navier–Stokes DNS breaking unidirectional Constantin–Fefferman–Majda regularity ($\|\nabla(\boldsymbol{\omega}/|\boldsymbol{\omega}|)\|_{\mathrm{core}} = 7.23$).
   - `stage_l_backward_dss_screw_analysis.py` (Stage L): Three-Tier 3D Scaling Law, logarithmic-time soliton train, and second 133-bit interval certificate (`out/dss_90deg_certificate_128bit.json`).
   - `stage_m_poincare_dss_hunter_3d.py` (Stage M): Direct Poincaré–Leray $Q$-DSS shooting on $48^3$ DNS diagnosing the cylindrical-Gaussian crescent-sheet barrier.
   - `stage_n_crescent_adjoint_dss_3d.py` (Stage N): Crescent vortex-sheet & exact discrete-adjoint IFRK4 optimization ($2{,}694$ spectral DOFs, $2.08\times 10^{-9}$ gradient accuracy) verified on $48^3$ & $64^3$ DNS ($\cos\Theta = 0.726\text{--}0.837, 3.69\times$ vorticity amplification).
   - `stage_o_floquet_resolvent_audit.py` (Stage O): Matrix-free Arnoldi 3D Floquet spectrum proving $Q_{\mathrm{bridge90}} \in SO(3)$ improves linearized Poincaré resolvent conditioning by $14.4\times$ ($M_{\mathrm{emp}} = 4.09$ vs. $58.67$ for $Q = I_3$).
   - `stage_p_whole_space_r3_dss_3d.py` (Stage P): Open whole-space $\mathbb{R}^3$ 3D Navier–Stokes via Hockney–Eastwood $96^3$-padded ($884{,}736$-point) free-space Biot–Savart convolution ($\mathcal{O}(L^{-3})$ image decay slope $-2.975$, spontaneous $\lambda = 1.9046 \approx \lambda_{36}$).
   - `stage_q_newton_gmres_tworung_3d.py` (Stage Q): Joint $(\mathbf{u}_0, \lambda, \Delta t)$ refinement and uninterrupted two-rung consecutive $64^3$ DSS cascade ($4.92\times$ vorticity gain, $Q_{\mathrm{bridge90}}^2 = I_3$).
   - `stage_r_comoving_leray_r3_solver.py` (Stage R): Autonomous co-moving zoomed open-space $\mathbb{R}^3$ Leray–Navier–Stokes solver in logarithmic time $\tau = -\ln(T_* - t)$ with unfrozen saddle amplitude $A_0$, exact joint discrete adjoint ($5.71\times 10^{-9}$), 12-DOF Vorticity-$L^2$ subspace Gauss–Newton polish ($\mathcal{E} = 0.4918$ on $32^3/64^3$, $0.5706$ on $48^3/96^3$), and transparent 4-period diagnostic decay.
   - `stage_s_so3_symmetry_tournament_3d.py` (Stage S): Controlled 4-topology $SO(3)$ comparison on open-space $\mathbb{R}^3$ comparing `I_3`, `Q_bridge90`, `Q_screw120`, and `Q_spiral_D5` ($D_5$ dihedral spiral, exact Catmull–Rom VJP error `0.0`) with truncated 16-DOF Galerkin Floquet diagnostics.
   - `stage_t_galerkin_tail_cap_certificate.py` (Stage T): Preliminary hybrid Schur–Neumann resolvent-scaling budget combining a rigorous `mpmath.iv` SVD enclosure of the $16\times 16$ float64 Galerkin block with empirical $48^3/96^3$ tail/coupling diagnostics (`out/comoving_leray_tail_certificate_128bit.json`).
   - `stage_u_dyadic_bezout_galerkin.py` (Stage U, **`v5.0.0`**): Nested $160$-mode orthogonal probe scaling Galerkin resolvent bounds across `16, 32, 60, 128, 156` DOFs (`out/stage_u_galerkin_cap_report.json`, `out/stage_u_dyadic_bezout_certificate.json`, `out/U_dyadic_bezout_galerkin_cap.png`), emitting kernel-verified Kronecker Matrix–Bézout certificates (`16, 60, 128` DOFs) and sharp `16`-DOF Cholesky normalization ($M_{\mathrm{fin}}^{\mathrm{Chol}} = 1.2679$ vs.\ $1.2651$ SVD) into `verified_cap_lean/VerifiedCAP/NSStageUCertificates.lean`.

2. **53 Machine-Checked Formal Theorems in Lean 4 (`35 NsRelayProofs` + `18 VerifiedCAP`):**
   - `../ns_lean_proofs/NsRelayProofs/Basic.lean` (**35 Theorems**, Mathlib4 on `v4.37.0-rc1`): 1D renormalization dichotomy, triad/helicity identities, $SO(3)$ equivariance, and abstract Banach-space CAP templates.
   - `../verified_cap_lean/VerifiedCAP/` (**18 Theorems**, zero Mathlib4 on `v4.36.0`): Kronecker-packed Matrix–Bézout bounds, sharp Cholesky normalization, rational $2\times 2$ Sylvester Schur–Neumann small-gain transfer, honest Kantorovich gap audit (`E_Leray = 0.4918 >> eta_cert_lo`), and kernel-certified instances at `d ∈ {16, 60, 128}` (`#print axioms` verifies `[propext, Classical.choice, Quot.sound]` exclusively; full 3D Navier–Stokes PDE evolution remains outside Lean).

3. **Peer-Review-Hardened Preprint (`paper/navier_stokes_orthogonal_relay_preprint.tex` & `.pdf`):**
   - Self-contained 18-page LaTeX manuscript covering Stages A–U and all 53 theorems, compiling cleanly via `make paper`.

---

## One-Command End-to-End Verification

```bash
make verify
# or directly:
bash ./verify_all.sh
```

---

## Authorship, Citation, License & AI Assistance Disclosure

- **License:** MIT License (see [`LICENSE`](LICENSE)).
- **Citation Metadata:** Standard GitHub/Zenodo metadata in [`CITATION.cff`](CITATION.cff) and BibTeX in [`CITATIONS.bib`](CITATIONS.bib).
- **Publishing Guide:** Step-by-step GitHub + Zenodo DOI + arXiv + Journal workflow in [`PUBLISHING_CHECKLIST.md`](PUBLISHING_CHECKLIST.md).
- **AI Assistance Disclosure:** This repository and manuscript were developed by the sole human author with documented assistance from an AI coding and mathematical-research assistant (*Google Antigravity*) for solver/adjoint drafting, Lean 4 proof-tactic exploration, verification automation, and manuscript typesetting. All claims, limitations, and Lean 4 kernel audits were independently reviewed.
