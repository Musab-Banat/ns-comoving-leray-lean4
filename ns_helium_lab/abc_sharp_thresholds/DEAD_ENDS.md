# Dead Ends & Abandoned Paths — ABC Sharp Thresholds (`ns_helium_lab/abc_sharp_thresholds/`)

> **بوابة الصدق (Honesty Gate):** **لم أثبت المسألة.** جميع النتائج محصورة على **Forced $\mathbb{T}^3 = [0, 2\pi)^3$** ($f = \nu u_{\mathrm{ABC}} \neq 0$) ولا تُحل مسألة الألفية لكلاي على $\mathbb{R}^3$ ($f \equiv 0$).

Applying multi-path search with explicit dead-end recording and lemma recycling:

| # | Abandoned Path | Why Stopped | What Was Recycled |
|---|---|---|---|
| 1 | Scalar-shell graph bound `M6` for `Re_E(ABC)` | Gave `Re_lo = 1.432`, worse than Neon's `1.50`, because lumping shells discards sign cancellation inside `B_{2→1,3,5}` | Exact bipartite structure (`odd |k|^2 ↔ even |k|^2`) and `O_ABC ≅ S_4` symmetry observation |
| 2 | Generalized eigenvalue `Re(eig(D^{-1} B))` for `Re_lin(ABC)` | Reported `10.14` (`K^2<=36`), **refuted by `16^3` DNS** (`Re=10.6` decayed at `-0.038936`); `D^{-1} B` only detects steady (`λ=0`) bifurcations, missing Hopf (`λ=±iω`) pairs | Switched to direct `eig(B - ν D)` across all 5 `O_ABC` irreps (`T1` Hopf `Re_lin ≈ 13.012` at `K^2<=64`, `ω=0.2781`) |
| 3 | `decide` on `Rat` matrices in Lean 4 kernel | Stuck reducing `Rat.normalize` / `Nat.gcd` inside Lean kernel | Switched all kernel-checked witnesses and SOS certificates to pure `Int` scaled matrices (`sM`, `sL`, `checkIntSOS`) with general soundness proofs (`diag_dom_quad_nn`, `ldlt_quad_nn`, `checkIntSOS_sound`) |
| 4 | Post-Cholesky diagonal scaling `0.999 * d_f` or subtracting `pad` after Cholesky | Shifted off-diagonal residuals, yielding `min_slack = -1.499e-04` | Factoring `np.linalg.cholesky(Mf - pad * I)` before rounding `L_q, d_q` made all 5 irreps strictly diagonally dominant immediately |
| 5 | Single orbit-representative seeding for `e_11` primitive idempotent | Incomplete basis (`62 != 112` on `K^2<=5`) because `g * e_11 ≠ c * e_11` for `d >= 2` (`E, T1, T2`) | Seeding over all `k0 in sm` restored exact completeness (`112 == 112` on `K^2<=5`, `4,216 == 4,216` on `K^2<=64`) |
| 6 | Primal scale `10,000` on `A2(K^2<=10)` | Rounded Rayleigh bound to `1.61619086 > 1.61619` | Bumping integer scale to `100,000` certified `1.6161891002 < 161619/100000` |
| 7 | `if_pos`/`if_neg` inside `foldl_if_eq_sumListZ` (Lean 4.37.0-rc1) | Emitted 4 deprecation warnings (`Use ite_eq_left instead`) | Local `have` equations closed by `simp [heq]` achieved **0 warnings** portably on both Lean 4.36.0 and 4.37.0-rc1 |
| 8 | Naive `L^2` Lyapunov forcing `Q_target = 2 ν D` on `T1(K^2<=64)` at `Re=12.5` | Non-normal amplification gave `||P_1||_2 = 444.6`, leaking `||P_1 B_12||_2 = 15.35` on outer shells `[50,64]` and breaking Schur Cholesky (`min_eig = -1,753`, though `A1` passed!) | Exact skew-cancellation diagnosis guided switching to Lyapunov-free sign-aware Schur–Homotopy–Rouché |
| 9 | Absolute-norm Schur bound `||L21 L11^{-1} L12||_2 < gamma_tail` | Gave `kap_H1 = 1.64` (`K^2<=64`), `1.16` (`K^2<=100`), `1.63` (`K^2<=121`) because taking norm throws away the positive sign of `Sym(K)` from skew-symmetric advection `L21 ≈ -L12^*` | Sign-aware `gamma_tail + lam_min(Sym(K)) > 0` gave **`+0.050–0.056` (`29×–58×` margin!)** immediately at `K^2<=64`! |
| 10 | `schur_ub` (`sqrt(||A||_1||A||_inf)`) fallback & default OpenBLAS multithreading on 2 cores | `schur_ub` failed boxes and doubled cost (`22.8s` vs `3.4s` on `A1`); 2 concurrent multi-threaded BLAS jobs contended heavily | Exact SVD + isometric band compression (`nb ~ 1416 -> m_red = 58..176`, `q_err <= 5.1e-15`) + `OPENBLAS_NUM_THREADS=1` + exact 3-strip `T1` partition certified all **2,269 boxes** cleanly! |
| 11 | Tight Rouché disk probe at `Re = 13.2` (`na = 128`) | `chol_fail` (`shift = +0.0248`, `sig_lb = 1.50e-4`) because `Re(lam0) = 0.00415` shrinks disk radius | Certified rock-solid **`Re = 13.5` (`na = 64`, `min_shift = +0.020103`, `Q1 = True`)** for `Re_lin(ABC) ∈ [12.5, 13.5]` |

