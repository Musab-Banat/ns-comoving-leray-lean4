# Walkthrough — Stage AA (`v11.0.0`): Unified Unforced $\mathbb{R}^3$ Synthesis

## What Was Built & Verified
1. **Unforced Open-Space $\mathbb{R}^3$ Sobolev-JFNK (`Q_bridge90`, $f \equiv 0$, [`stage_aa_openai_synthesis_r3.py`](file:///home/antigravity/ns-comoving-leray-lean4/ns_relay_lab/stage_aa_openai_synthesis_r3.py)):**
   - **AA1a (`32³/64³`, $\tilde{\nu}=0.004$):** Broke Stage Z's `0.2619 / 0.2463` ceiling down to **`rel_PDE_L2 = 0.22432`**, **`E_Leray(W) = 0.19994 < 0.20`**, `cos_W = 0.98299`, `A0 = 7.223`, `dE/dτ = +0.4161`, `dyn_asym = 1.6074`.
   - **AA1b (`32³/64³`, $\tilde{\nu}=0.002$):** Continued down to **`rel_PDE_L2 = 0.22006`**, **`E_Leray(W) = 0.19241`**, `cos_W = 0.98331`, `dE/dτ = +0.4732`, `stretch/visc = 31.92×`.
   - **AA1c (`48³/96³` & `64³/128³`):** Direct polish improved `48³/96³` to **`rel_PDE_L2 = 0.33186`**, **`E_Leray(W) = 0.32201`**, `cos_W = 0.95657`; independent `64³/128³` (`2.1M` pts) verified **`0.40573 / 0.39572`**, `cos_W = 0.92708`; all 6 cascade cosines stayed positive (`[0.9566, 0.6421, 0.0638, 0.0431, 0.1470, 0.0662]`), Period-6 core norm `0.026` vs Stage Z's `0.016`. Unpolished `32³→48³` transfer at `ν̃=0.002` jumped to `0.72894` (mollification sensitivity `ε_g = 1.15h`).

2. **OpenAI / Lei–Ren Anisotropic Audit (`AA2`, exact $\mathbb{R}^3$):**
   - Verified 15 `SimilarityCoordinates.forwardScalar(a=2h, z, q) = τ` roots (`max_res = 7.08e-16`).
   - Verified axial energy scaling exponent `β_z = 1/2 - 3h` to 4 decimals across `h ∈ [0.00, 0.20]` (crossing `0` at `h = 1/6`) and viscous anisotropy `τ^{2h}`.
   - Found increasing `h: 0.00 → 0.16` lowers forced power-injection ratio `|<f,u>|/(ν‖∇u‖²)` by `2.39×` (`6.11× → 2.56×`, vs `0.00×` for unforced `Q_bridge90`) and lifts `τ=0.49` free-evolution `cos_W` (`0.0856 → 0.2762`, still decaying `dE/dτ ∈ [-1.208, -1.031]`).
   - Multi-start least-squares on 8 strictly zero-mean `m=2,4` annular modes (`r/ℓ_r ∈ [0.55, 2.05]`, zero germ at `r=0`) yielded `1.000×` axisymmetric residual reduction (`|c|=0`).

3. **Pure `Lean 4.36.0` `VerifiedCAP v11.0.0` (30 Headline Theorems, Zero Mathlib4, Zero `sorry`):**
   - Restored `v5.0.0` Theorems 1–18 (`DyadicMatrixBezout.lean`, `SchurNeumannBridge.lean`, `NSStageUCertificates.lean`).
   - Added [`OpenAIAnisotropicEnergy.lean`](file:///home/antigravity/ns-comoving-leray-lean4/verified_cap_lean/VerifiedCAP/OpenAIAnisotropicEnergy.lean) (Theorems 19–25) and [`NSStageAACertificates.lean`](file:///home/antigravity/ns-comoving-leray-lean4/verified_cap_lean/VerifiedCAP/NSStageAACertificates.lean) (Theorems 26–30, from exact `tlm_c` `160`-mode Jacobian extracted in `151.9s`).
   - Certified `16/60/128`-DOF Kronecker Bezout (`M_fin = 1.4051, 2.7448, 6.5328`), sharp `16`-DOF Cholesky (`1.2368`), and rational `2×2` Schur–Neumann budgets cutting the honest 16-DOF Kantorovich gap vs `48³` `rel_PDE` from `213.9×` to **`128.6×`** (`η_cert_lo = 2.5801e-3`).
   - Combined with untouched `ns_lean_proofs/` (`60` Mathlib4 theorems): **`90` total headline Lean 4 theorems**.

4. **Updated Deliverables:**
   - 4-panel figure: [`AA_openai_anisotropic_jfnk_and_cap.png`](file:///home/antigravity/ns-comoving-leray-lean4/ns_relay_lab/out/AA_openai_anisotropic_jfnk_and_cap.png)
   - Interactive 6-tab simulator: [`vortex_relay_simulator.html`](file:///home/antigravity/ns-comoving-leray-lean4/vortex_relay_simulator.html) (`JS SYNTAX OK`)
   - Preprint PDF (35 pp, 0 errors): [`navier_stokes_orthogonal_relay_preprint.pdf`](file:///home/antigravity/ns-comoving-leray-lean4/ns_relay_lab/paper/navier_stokes_orthogonal_relay_preprint.pdf)
   - Verification script: [`verify_all.sh`](file:///home/antigravity/ns-comoving-leray-lean4/ns_relay_lab/verify_all.sh)
   - Note: `Track 4` (unforced 3D Navier–Stokes singularity on $\mathbb{R}^3$) remains **open**.
