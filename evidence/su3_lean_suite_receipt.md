# 4D SU(3) Wilson Lattice Gauge Theory — Verified Mathlib Lean 4 Proof Suite Receipt

- **Author:** M. Drake Stapleton (sole human author; AI tooling disclosed via provenance notes)
- **Repository:** `yang` (`proofs/FundamentalSU3.lean` + `proofs/SU3*.lean`)
- **Date:** 2026-12-05 (CST)
- **Lean / Mathlib Toolchain:** Lean `4.32.0` + cached Mathlib (`spark:~/workspace/yang-lean-bridge`, built over `PublicTheory.lean`, `PublicWilson.lean`, `WilsonPolymerBridge.lean`, `PlaquettePositiveKernel.lean`, `OpenAiYmBridge.lean`)
- **Suite Totals:** **`23` verified Mathlib Lean 4 modules**, **`58,971` lines**, **`420/420` kernel-verified `#print axioms` declarations**, **`0` `sorry`**, **`0` `native_decide`**, strictly standard core axioms (`[propext, Classical.choice, Quot.sound]` or subsets)

---

## 1. What This Suite Proves

Building directly over the existing generic lattice gauge infrastructure in `yang` (`PublicTheory.lean`, `PublicWilson.lean`, `PlaquetteTransfer.lean`, `OpenAiYmBridge.lean`), I constructed and kernel-verified an end-to-end Mathlib Lean 4 formalization of **4D `SU(3)` Wilson lattice gauge theory** at fixed lattice spacing `a > 0`:

1. **Group, Haar Measure & Weingarten Calculus (`FundamentalSU3.lean`, `SU3HaarWeingarten.lean`):** Formalization of `su3GaugeGroup : GaugeGroup` (`3 x 3` special unitary matrices with `det = 1`, `U^* U = I`, simple Lie algebra `su(3)`), normalized probability Haar measure `su3Haar`, gauge-invariant 4D `SU(3)` Wilson measure `wilsonLaw su3GaugeGroup l beta su3Haar`, and exact quadratic/cubic/quartic `SU(3)` Weingarten moments.
2. **Transfer Matrix, Strict Positivity & Simple Vacuum (`SU3PlaquetteTransfer.lean`, `SU3PlaquettePositivity.lean`, `SU3PlaquetteHilbert.lean`, `SU3PlaquetteVacuum.lean`):** Exact transfer-matrix trace identity, strict positivity of the 4D `SU(3)` transfer quadratic form for ALL `beta > 0` and ALL `L >= 1` via 18 real matrix-entry coordinates plugged into `PlaquettePositiveKernel.exp_gram_pos`, compact self-adjoint positive transfer operator `hilbertTransfer L beta`, simple strictly positive Perron–Frobenius vacuum `Omega`, and exact spectral energy measure `mu_A`.
3. **Located-Loop Density & Unconditional Full-Hilbert-Space Spectral Mass Gap Progression:**
   - **Wave 2 (`0 < beta <= 33 / 200 = 0.165`):** `SU3StrongCouplingClustering.lean` + `SU3LoopDensityAndGap.lean` (complex-trace simultaneous conjugacy, Stone–Weierstrass density of located spatial loops in `physicalSlices L`, and unconditional full-Hilbert-space mass gap for all `L >= 2`). Published live as Paper `#345` (https://zenodo.org/records/24851884).
   - **Wave 7 (`0 < beta <= 47 / 200 = 0.235`, `+42.4%`):** `SU3SharpClusteringGap.lean` (exact cubic cofactor + quartic `(2,2)` Weingarten heat-bath contraction), `SU3MultiLoopOpenBall.lean` (unconditional 5-operator open-ball extension around pure Wilson), and `SU3BlockingAndContinuumBridge.lean` (factorization/blocking bridge to `OpenAiYmBridge.lean`). Published live as Paper `#354` (https://zenodo.org/records/24853323).
   - **Wave 10 (3-Op Positive-Cone Gap & Exact Adjoint Reflection-Positivity Boundary):** `SU3ThreeOpTransferGap.lean` (exact 3-operator positive-cone transfer gap at `beta <= 0.235`) and `SU3AdjointReflectionPositivity.lean` (strict reflection positivity for `beta_8 >= 0` vs explicit reflection-positivity failure at `beta_8 < 0` on 4D `SU(3)`). Published live as Paper `#359` (https://zenodo.org/records/24854740).
   - **Wave 15 / Milestone 1F (`0 < beta <= 71 / 250 = 0.284`, `+20.85%` over Wave 7 / `+72.12%` over Wave 2):** `SU3TemporalGaugeGap.lean` introduces the exact half-weight open-cylinder temporal gauge (`L^3 x {0, ..., N}`), proving measure-preserving equivalence to unfixed Haar (`cyl_temporal_gauge_eq_unfixed`), exact transfer-matrix operator chaining (`cyl_expect_eq_operator_chain`), exact `m -> infinity` convergence to periodic transfer-matrix spectral autocorrelations (`cyl_cov_tendsto_spectral`), pure uniform Degree `<= 14` Dobrushin contraction everywhere (`cylNeighborWeight_row_le_fourteen`), and the widened unconditional full-Hilbert-space 4D `SU(3)` spectral mass gap `su3_temporal_unconditional_spectral_mass_gap_at_0284` for ALL `L >= 2`, ALL `0 < beta <= 0.284`, and ALL nonzero `v in excitedSpace (ground L beta hbeta)`.
   - **Wave 16 / Milestone 2A (`0 < beta <= 3 / 10 = 0.300`, `+5.63%` over Wave 15 / `+81.82%` over Wave 2):** `SU3WidenedTemporalGap.lean` breaks the `beta = 0.300` barrier directly on `SU3Transfer.wilsonOperator` / `PublicWilson.wilsonLaw` for ALL `L >= 2` and ALL nonzero `v in excitedSpace (ground L beta hbeta)` via five combined analytical tightenings: (i) exact `Z_3` center-symmetric quadratic envelope `z3_pointwise_quad_bound` / `su3_z3_haar_exp_quad_bound` replacing `cH(6 beta)` with `cHZ3(beta)`, (ii) sharp `(9/8, 15/8)` `(2,2)` Weingarten quartic bound `su3_haar_re_trace_sq_mul_re_trace_sq_sharp` retaining the Frobenius inner product `Re Tr(B^* A)`, (iii) exact cubic adjugate moment bound `su3_haar_re_trace_sq_mul_re_trace_abs_le`, (iv) `t`-integrated variance Cauchy–Schwarz path coupling `gibbs_tilt_tv_le_half_sqrt_int_var` with single-plaquette slot telescoping (`su3_single_slot_tv_bound`, `su3_end_slot_tv_bound`), and (v) exact 3-interval rational certificate `su3RowWidened_lt_one_of_le_0300` (`su3RowWidened (3 / 10) ~ 0.99856 < 1`), yielding `su3_widened_unconditional_spectral_mass_gap_at_0300` and `su3_widened_plaquette_spectral_edge_at_0300`.
   - **Phase 2 / Milestone 2B (`0 < beta <= 77 / 200 = 0.385`, `+28.33%` over Wave 16 `0.300` / `+35.56%` over Wave 15 `0.284` / `+63.83%` over Wave 7 `0.235` / `+133.33%` over Wave 2 `0.165`):** `SU3PolymerOrW1Gap.lean` replaces total-variation (TV) path coupling with first-principles **`su(3)` Casimir Integration-by-Parts Frobenius-`W_1` path coupling** directly on `SU3Transfer.wilsonOperator` / `PublicWilson.wilsonLaw` for ALL `L >= 2` and ALL nonzero `v in excitedSpace (ground L beta hbeta)` (zero Riemannian charts, zero Peter–Weyl, zero Rademacher, zero grid search): (i) explicit Frobenius-orthonormal Gell-Mann basis `gellMannE : Fin 8 -> M3` (`gellMannE_mem_su3`, `gellMannE_orthonormal`, exact Casimir `sum_a E_a^2 = -(8/3) I_3` in `gellMannE_casimir`, and exact 9-entry orthogonal projection `gellMannE_proj_inner`); (ii) exact sharp `(2,2)` Weingarten variance formula (`su3_haar_G0c_sq_exact`) and tight universal bound `E_Haar[G0c(A, M)^2] <= (11 / 324) * ||A||_F^2 * ||M||_F^2` (`su3_haar_G0c_sq_le`, attained with equality `11/36` at `A = M = I_3`); (iii) left-convolution `C^1` mollifier `su3Mollify` preserving `L`-Frobenius-Lipschitz (`su3Mollify_approx_and_lip`), explicit `R`-linear directional derivatives along `su3Exp` (`hasDerivAt_su3Mollify`), pointwise gradient norm `sum_a (D_{E_a} f_eps)^2 <= L^2` (`su3MollifyDeriv_grad_sq_le`), exact `su3Haar` integration by parts (`su3_haar_ibp`), and the `||A||_F`-linear Frobenius-`W_1` covariance bound `su3_w1_cov_bound` cutting the leading strong-coupling slope by `2.45x` (`(7/6) beta` vs `(7/sqrt(6)) beta` in TV); (iv) unified single-slot `W_1` telescoping (`su3_single_slot_w1_bound`) simultaneously covering interior `w = 1` and free end-slices `w = 1/2` with exact rational certificate `su3RowW1_at_0385_lt_one` (`su3RowW1 (77 / 200) ~ 0.9949 < 1`, slashing contraction at `beta = 0.300` from `0.99716` to `0.59815`) and algebraic monotonicity `su3RowW1_mono` / `su3RowW1_lt_one_of_le_0385`; and (v) open-cylinder `CylFrobLip` contraction (`su3_w1_heatBath_single_flip_diff`, `su3_w1_cyl_temporal_clustering`), Frobenius-Lipschitz regularity of all located spatial Wilson loop products (`loopProducts_frobLip`, `observable_frobLip`), and the widened unconditional full-Hilbert-space spectral mass gap `su3_w1_unconditional_spectral_mass_gap_at_0385` + `su3_w1_plaquette_spectral_edge_at_0385`. Published live as Paper `#384` (https://zenodo.org/records/24873288).
   - **Phase 2 / Bonus Milestone 2C (`0 < beta <= 451 / 1000 = 0.451`, `+17.14%` over Milestone 2B `0.385` / `+50.33%` over Wave 16 `0.300` / `+91.91%` over Wave 7 `0.235` / `+173.33%` over Wave 2 `0.165`):** `SU3CasimirW1TightGap.lean` upgrades first-order Casimir-IBP Frobenius-`W_1` coupling into a **second-order Casimir–Stein self-consistent `Lambda_G` bootstrap** directly on `SU3Transfer.wilsonOperator` / `PublicWilson.wilsonLaw` for ALL `L >= 2` and ALL nonzero `v in excitedSpace (ground L beta hbeta)`: (i) exact `su(3)` Casimir-2 Fierz / contraction identities (`gellMannE_sum_trace_mul_sq`, `gellMannE_sum_mul_mul`, `gellMannE_sum_trace_mul_conj`) and exact Cayley–Hamilton identity `Tr(U^2) = (Tr U)^2 - 2 conj(Tr U)` (`su3_mat_trace_sq_eq`); (ii) exact Haar trace-moment recursion (`su3TraceMom_recursion`) and exact closed-form real trace moments `m_0..m_10` (`su3ReMom_table`), `SU(3)` unitary diagonalization (`su3_unitary_diag`), exact `Re Tr(U) >= -3/2` (`su3_re_trace_ge_neg_three_halves`), `su3_Q_nonneg`, `su3_conv_phi_le_one`, exact cubic/quartic Haar moments (`su3_haar_re_trace_cube`, `su3_haar_re_trace_fourth`), and sharp staple bounds (`su3_staple_Z1_Z2_Eh_bounds`, `su3_staple_extra_bounds`); (iii) exact second-order `su(3)` Stein potential `Psi` and gradient energies (`su3_haar_grad_Psi_exact`, `su3_haar_grad_Psi_sq_bounds` with sharp constant `13/1215`, `su3_haar_grad_Psi_sq_one_one`, `su3_haar_grad_h_energies`), exact high-mode operator decomposition `dm_dPsi_hi_eq`, centered linear contraction `L0_mat_centered_norm_le` moving `+(beta^2 / 24) * ((4/5) u + max 0 ((9/10)(u - 2)))` to the denominator, and the self-consistent `Lambda_G` Frobenius-`W_1` covariance bound `su3_w1_tight_cov_bound`; (iv) exact 6-band x 42-box rational certificate `su3RowW1TightAt_le_09995` proving `su3RowW1Tight beta <= 9995 / 10000 < 1` uniformly across `(0, 451 / 1000] x [0, 3]` (`su3RowW1Tight_lt_one_of_le_0451`); and (v) open-cylinder `CylFrobLip` contraction (`su3_single_slot_w1_tight_bound`, `su3_w1_tight_heatBath_single_flip_diff`, `su3_w1_tight_cyl_temporal_clustering`, `su3_w1_tight_slice_autocorr_decay_of_lip`) yielding the widened unconditional full-Hilbert-space spectral mass gap `su3_w1_tight_unconditional_spectral_mass_gap_at_0451` and `su3_w1_tight_plaquette_spectral_edge_at_0451`, shrinking the Mathlib strong-to-RG canyon ratio to `2.838x` (`< 3x`) against Paper `#387` (`1.28`, https://zenodo.org/records/24876950) and `9.534x` (`< 10x`) against Paper `#378` (`4.30`, https://zenodo.org/records/24867527).
4. **First-Principles 4D `SU(3)` Large-Field Peierls Exponential Suppression (Foundational Balaban Lemma #1 in Mathlib):**
   - **Wave 16 / Milestone 2B (`∀ beta > 0, ∀ delta > 0, ∀ L = 2M >= 2`):** `SU3LargeFieldPeierls.lean` proves directly on `PublicWilson.wilsonLaw su3GaugeGroup` on every even 4D periodic torus `(2M)^4`: (i) explicit positive Haar probability lower bound on Frobenius balls `su3Haar_frobBall_ge` yielding the volume-uniform normalized partition function lower bound `su3_wilson_partition_lower_bound`, (ii) abstract Fröhlich–Israel–Lieb–Simon chessboard inequality (`fils_chessboard_inequality`), site-hyperplane and bond-midpoint 4D reflection-positivity Cauchy–Schwarz (`site_hyperplane_rp_cs`, `bond_midpoint_rp_cs`), and the full 4D Osterwalder–Seiler hypercubic plaquette chessboard inequality (`su3_4d_plaquette_chessboard`), and (iii) the **Volume-Uniform 4D `SU(3)` Large-Field Peierls Exponential Suppression Theorem** (`su3_4d_large_field_peierls` and mixed-orientation `su3_4d_large_field_peierls_mixed`), with explicit weak-coupling exponential decay `< 1` (`su3_peierls_weak_coupling_decay_exists`, and explicit numeric specialization `su3_peierls_explicit_decay_at_half` at `delta = 1/2, eps = 1/8, beta >= 1444`).
5. **First-Principles 4D `SU(3)` Gauge-Covariant `2^4`-Block Axial Gauge, Small-Field/Large-Field Decomposition & Factorized Polymer Decoupling (Foundational Balaban Lemma #2 in Mathlib):**
   - **Phase 2 / Milestone 2A (`∀ M >= 1` on `(2M)^4`):** `SU3BalabanBlockStep.lean` builds directly on `PublicWilson.wilsonLaw su3GaugeGroup`, `SU3LargeFieldPeierls.lean` (`su3_4d_large_field_peierls_mixed`), `SU3BlockingAndContinuumBridge.lean` (`su3BlockSite`, `su3BlockLinks`), and `WilsonPolymerBridge.lean` (`PolymerModel.kotecky_preiss_partition_nonvanishing_and_ratio`), proving: (i) exact `2^4`-hypercube spanning-tree axial gauge (`16` sites, `15 M^4` tree links fixed to `I_3`, `49 M^4` dynamical links = `17 M^4` interior loop + `32 M^4` boundary-crossing), exact preservation of `wilsonEnergy` and `su3BlockLinks 2`, exact coarse-link identification `su3BlockLinks 2 (blockAxialFix M U) (y, mu) = blockAxialFix M U (2y + e_mu, mu)`, exact Balaban coarse gauge covariance (`blockAxialFix_coarse_gauge_covariant`), and **exact zero-Jacobian Haar invariance** (`blockAxialFix_haar_zero_jacobian`, `blockAxial_wilsonLaw_eq`); (ii) exact pointwise small-field / large-field block indicator decomposition (`block_small_large_indicator_decomposition`, `block_indicator_product_eq_ite`) wired directly into `su3_4d_large_field_peierls_mixed` to prove the volume-uniform large-field polymer activity bound `blockLargeFieldActivity eps beta delta = 96 * peierlsFactor^(1/6) -> 0` as `beta -> infinity` (`su3_4d_block_large_field_peierls_bound`, `blockLargeFieldActivity_tendsto_zero`, `blockLargeFieldActivity_explicit_decay_at_half` at `beta >= 1584`, `block_large_field_kotecky_preiss_exists`); and (iii) exact 3-way block action decomposition (`24` strictly interior + `48` face-bridge + `24` purely-boundary corner = `96` plaquettes/block, `block_action_exact_three_way_split`), exact nonlinear `2^4`-block quadratic fluctuation gap `(1/48) * sum_{17 interior loop links} ||U_e - I_3||_F^2 <= blockInteriorEnergy M y U` (`su3_block_interior_quadratic_fluctuation_gap`, `su3_small_field_interior_link_radius`), exact multi-block factorization of the interior Boltzmann integral (`su3_block_interior_factorized_integral`), strict volume-independent `O(1)`-per-face bridge bound (`su3_face_bridge_O1_per_face_bound`, `su3_face_bridge_small_field_O1_bound`), and uniform-in-`M` Kotecký–Preiss convergence of the factorized face-bridge polymer gas (`su3_face_bridge_polymer_decoupling_kp`, `face_bridge_kp_explicit_kappa` at `kappa = 1/46`), avoiding Paper `#375`'s monolithic `O(M^4)` extensivity barrier.
6. **Multi-Step (`k`-Step) Iterated Balaban Blocking, Banach-Space Polymer Contraction & Continuum Physical-Mass Bridge (Foundational Balaban Lemma #3 in Mathlib, 100% Center-Free):**
   - **Phase 2 / Balaban Lemma #3 (`∀ k : ℕ, ∀ M >= 1` on `(2^k M)^4`, arbitrary compact `GaugeGroup g` + `SU(3)`):** `SU3BalabanMultiStepInduct.lean` builds directly on `SU3BalabanBlockStep.lean`, `SU3BlockingAndContinuumBridge.lean`, `SU3MultiLoopOpenBall.lean`, `SU3PolymerOrW1Gap.lean`, and `OpenAiYmBridge.lean`, proving: (i) recursive `k`-step `2^4`-block straight-link blocking `multiBlockLinks g k` (`su3MultiBlockLinks k`), exact `k`-scale gauge covariance (`multiBlockLinks_gauge`, `su3MultiBlockLinks_gauge`, `su3MultiBlockedPlaquette_gauge`), exact semigroup composition `T_{k_1 + k_2} = T_{k_1} o T_{k_2}` (`blockLinks_mul_eq_comp`, `multiBlockLinks_add`, `su3MultiBlockLinks_add`, `multiBlockLinks_eq_blockLinks_pow2`, `su3MultiBlockLinks_eq_su3BlockLinks_pow2`), measure-level RG semigroup & exact coarse gauge invariance (`multiBlockedWilsonLaw_add`, `multiBlockedWilsonLaw_gauge_invariant`), and the exact `k`-scale `(2^k)^4` spanning-tree axial gauge `multiAxialFix g k M` fixing `(16^k - 1) M^4` tree links (`card_macroTreeOffsetEdge`, `card_multiTreeEdge`, `card_multiDynEdge`, `multiAxialFix_eq_one_on_tree`), collapsing each `2^k`-link coarse path to one exit link (`multiAxialFix_coarse_link_eq_exit`), coinciding identically with Lemma #2 at `k = 1` (`multiAxialFix_one_eq_blockAxialFix`), and obeying **exact zero-Jacobian Haar invariance** (`multiAxialFix_haar_zero_jacobian`, `multiAxial_wilsonLaw_eq`) for ALL compact `GaugeGroup g` (including centerless `G_2, F_4, E_8`); (ii) volume-uniform Balaban weighted polymer Banach space & norm (`UniformPolymerGeometry`, `UniformPolymerActivity`, `balabanPolymerNorm`, `balabanPolymerNorm_implies_kotecky_preiss`, instantiated on Lemma #2's `blockLargeFieldGeometry` and `coarseFaceBridgeGeometry`), 1-step reblocking contraction operator `BalabanReblockOp G`, **Exact `k`-Step Balaban Inductive Stability Theorem** (`balaban_multistep_polymer_stability`), quantitative geometric decay (`balaban_multistep_polymer_geometric_bound`), coupling-flow telescoping (`balaban_multistep_beta_flow`), finite-step canyon-crossing bound (`balaban_canyon_crossing_step_count`), and concrete weak-coupling `SU(3)` witness (`su3_weak_coupling_reblock_source_witness`); and (iii) exact multi-step canyon-crossing & continuum physical-mass bridge (`exists_dyadic_scale_match`, `hasRelativisticMassGap_mono`, center-free `gaugeGroup_multistep_balaban_to_relativistic_mass_gap`, `su3_multistep_balaban_to_physical_mass_gap` wired to `SU3PolymerOrW1Gap` at `beta <= 0.385` + `OpenAiYmBridge`, and `su3_multistep_balaban_to_fiveOp_open_ball_gap`), isolating `∀ j < k(beta), eps(beta_j) <= (1 - gamma) * rho*` through the crossover band as the single modular analytic input to `OpenAiYmBridge`. Published live as Paper `#393` (https://zenodo.org/records/24882974).
7. **First-Principles 8D `SU(3)` Covering, Sharp `2^4`-Block Axial-Gauge Peierls Thresholds, Exact `Q_4` BFS Chord Hessian (`lambda_min(H_BFS) > 1/4`) & 9-Clique Fernández–Procacci Polymer Convergence (Foundational Balaban Lemma #4 in Mathlib):**
   - **Phase 2 / Balaban Lemma #4 (`∀ M >= 1` on `(2M)^4` directly on `PublicWilson.wilsonLaw su3GaugeGroup`):** `SU3BalabanSharpLiePeierls.lean` upgrades Foundational Balaban Lemmas #1–#3 (`SU3LargeFieldPeierls.lean`, `SU3BalabanBlockStep.lean`, `SU3BalabanMultiStepInduct.lean`), proving: (i) first-principles 8D Pythagorean two-factor `SU(3)` covering (`su3_two_factor_surjective`, `su3FactorA_frob_sq_le`, `su3FactorB_frob_sq_le`, `su3Haar_frobBall_ge_of_8d_grid`, `su3Haar_frobBall_ge_8d`) replacing the 18D box floor `(ceil(9/eps)^18)^{-1}` with a sharp `Theta(eps^8)` bound directly on `su3Haar (frobBall eps)`; (ii) `2^4`-block spanning-tree axial-gauge partition function floor (`49 M^4` dynamical links, exact block energy coefficient `sum_{96} k(q)^2 = 1018`, `sum_blockPlaqDynCount_sq`, `su3_wilson_partition_lower_bound_axial`, `su3_4d_large_field_peierls_axial`, `su3_4d_large_field_peierls_mixed_axial`, `su3_4d_block_large_field_peierls_axial`), slashing the couplings where this analytic upper estimate first certifies exponential decay and KP convergence across ALL `M >= 1` to `beta >= 370` (`< exp(-1)`, `4.28x` sharper than `#382`'s `1584`) and `beta >= 431` (`< 321/100000`) at `delta = 1/2, eps = 1/18` (`su3_block_peierls_8d_explicit_at_half`), `beta >= 176` (`< exp(-1)`, `9.0x` sharper) and `beta >= 207` (`< 321/100000`) at `delta = 1, eps = 1/12` (`su3_block_peierls_8d_explicit_at_one`), plus the exact Weyl–Haar Lie-ball volume bridge `beta >= 165 / 200` at `delta = 1, eps = 1/10` (`su3_block_peierls_exact_lie_volume_bridge`); (iii) exact `17 x 17` `Q_4` BFS chord Hessian `H_BFS` (`q4HBFS_exact_inv48_and_proj`: exact `48 H_BFS^{-1}`, `Tr(H_BFS^{-1}) = 179/12`, `P_pp = 17/24`; `q4HBFS_tree_gauge_invariance_det_82944`: `det(H_BFS) = det(H_Gray) = 82,944`; `symm_diag_dom_quad_ge`, `q4HBFS_spectral_gap_gt_quarter`, `q4HBFS_matrix_spectral_gap_gt_quarter`: `lambda_min(H_BFS) > 1/4` with Gershgorin slack `353/4,000,000`), lifted unconditionally to the nonlinear `SU(3)` `blockInteriorEnergy` (`su3_block_interior_sharp_nonlinear_gap`: `((1/24) - 10 r) * sum_{17} ||su3Mat (U e) - 1||_F^2 <= blockInteriorEnergy M y U`, honestly accounting for the `1/6` `plaqDefect` normalization and strictly sharpening `#382`'s `1/48` for all `0 <= r < 1/480`); and (iv) exact 33-block conflict neighborhood (`L_inf <= 1` and `L_1 <= 2`, `card_blockConflict33_le_33`), exact 9-clique partition `(5,3,4,3,3,4,4,4,3)` (`su3_33_block_9_clique_cover`), strict Fernández–Procacci dominance `alphaFP9 sigma < exp(33 sigma)` (`su3_fp9_strictly_dominates_kp_all_sizes`), explicit `PolymerModel (Site M)` KP convergence at `beta >= 431` (`delta = 1/2`) and `beta >= 207` (`delta = 1`) (`su3_block_large_field_kp_explicit_431_and_207`), and direct wiring into `SU3BalabanMultiStepInduct.balaban_multistep_polymer_stability` (`su3_sharp_peierls_wires_multistep_stability`).
8. **Background-Field Saddle-Point Inter-Block Gaussian Integration, Volume-Uniform Combes–Thomas Decay & Non-Empty Simultaneous Small-Field / Large-Field Intersection (Foundational Balaban Lemma #5 in Mathlib):**
   - **Phase 2 / Balaban Lemma #5 (`∀ M >= 1` on `(2M)^4` directly on `PublicWilson.wilsonLaw su3GaugeGroup`):** `SU3BalabanBackgroundGaussian.lean` eliminates Lemma #2's `21,938,688 beta^2 delta <= 1` linear face-bridge incompatibility wall permanently by absorbing both linear sources (`O(beta r_b r)`) and quadratic inter-block cross-terms (`O(beta r^2)`) into the exact coupled `17 M^4 x 17 M^4` Gaussian Hessian: (i) exact covariant `SU(3)` anti-Hermitian tangent decomposition (`su3_frob_sq_eq_skew_sq_add_quad_sq`), exact Hermitian + self-commutator cancellation proving `|plaqDefect - (1/6) ||X_1 + X_2 - X_3 - X_4||_F^2| <= (4/3) r^3 + (83/8) r^4` (`su3_plaqDefect_gaussian_cubic_remainder`), covariant parallel-transported lift around arbitrary coarse background `b_0 in SU(3)` (`su3_face_plaq_covariant_cubic_remainder`, `su3_face_bridge_covariant_plaq_bound`), and exact `O(r^4)` Abelian/commuting quartic cancellation (`su3_plaqDefect_commuting_quartic_remainder`); (ii) exact full Gaussian + cubic/quartic non-Gaussian action split on `(2M)^4` (`block_action_exact_gaussian_nongaussian_split`), strictly `O(r^3)` per-face remainder `|faceBridgeNonGaussRem| <= 16 r^3 + (249/2) r^4` (`su3_face_bridge_nongauss_cubic_bound`) and per-block `|blockIntNonGaussRem| <= 32 r^3 + 249 r^4` (`su3_block_int_nongauss_cubic_bound`); (iii) exact face-bridge chord degree `fbChordDeg i = 3` (`fbChordDeg_eq_three`, `sum_fb_edge_sq_eq_three_normSq`), exact symmetry and uniform spectral bounds `(1/24) ||v||^2 <= <v, A_M v> <= 3 ||v||^2` (`kappa <= 72`, independent of `M`, `coupledHessianOp_symm_and_bounds`), unique inverse `A_M^{-1}` (`||A_M^{-1}|| <= 24`), exact saddle-point completion of the square & translation-invariant Lebesgue Gaussian integral identity (`coupledHessianOp_saddle_point_schur_and_gaussian_integral`), and exact volume-uniform **Combes–Thomas exponential Green's function decay** (`mu = 1/4`, `40^2 exp(-(1/2) torusDist1 M y y')`, `coupledHessianOp_combes_thomas_exp_decay`); and (iv) uniform-in-volume KP convergence of the `16`-neighbor non-Gaussian face-bridge polymer gas (`su3_nongauss_face_bridge_kp_cubic`) and the **Simultaneous Non-Empty Weak-Coupling Intersection Theorem** (`su3_small_field_large_field_nonempty_intersection`) certifying BOTH `33`-block 8D axial Large-Field Peierls (`< 321/100000`) AND `16`-neighbor cubic/quartic Non-Gaussian Face-Bridge KP (`<= 1/46`) at ONE common cutoff (`r(beta) = (1/10) beta^{-1/3}`, `delta(beta) = r(beta)^2/54`, `eps(beta) = r(beta)/50`) for every `beta >= 10^21` and every `M >= 1` (strictly where this analytic upper estimate first certifies both simultaneously; Haar-Jacobian determinant integration, intermediate crossover around `beta = 6.0`, and Clay `a -> 0` remain explicitly OPEN). Published live as Paper `#397` (https://zenodo.org/records/24884568); Lemma #4 published live as Paper `#396` (https://zenodo.org/records/24884479).
9. **Gauge-Covariant `8`-Path Averaged `2^4` Block-Spin, Exact `4x` Transverse-Face Stiffness Jump & Smooth Partition-Preserving Soft Gaussian Block-Spin Kernel (Foundational Balaban Lemma #6 in Mathlib):**
   - **Phase 2 / Balaban Lemma #6 (`∀ M >= 1` on `(2M)^4` directly on `PublicWilson.wilsonLaw su3GaugeGroup`):** `SU3BalabanAveragedBlockSpin.lean` replaces un-averaged `straightPath` decimation (which pins only `1/8` crossing links per coarse `2^3` face, creating the exact `1/8`-pinning asymptotic overshoot `sqrt(36 beta^2 + 16) - 4 < 6 (beta - (33/(4 pi^2)) log 2)` for all `beta >= 3`) with Balaban's genuine gauge-covariant `8`-path averaged block-spin kernel: (i) exact bijection `faceExitOffset` (`faceOffset_self`, `faceExitOffset_injective`, `faceExitOffset_surjective`) onto all `8` parallel boundary-crossing edges of coarse face `(y, mu)` parallel-transported via `blockTreeTransport` to common endpoints `(2y, 2(y + e_mu))`, exact fine-to-coarse gauge covariance (`balabanPath_gauge_covariant`, `balabanAvgMat_gauge_covariant`), exact `blockAxialFix` invariance + `tau = 0` `straightPath` identification (`balabanPath_axial_reduction_and_invariance`), and continuity (`balabanPath_continuous`, `balabanAvgMat_continuous`); (ii) exact small-field invertibility (`su3_avg_small_field_invertible`: `0 <= r < 1 => (1-r)^2 ||v||_2^2 <= ||Q v||_2^2`, `det Q != 0`), everywhere-existing bi-`SU(3)`-covariant variational polar projection `IsSU3PolarProj Q V` (`su3_polar_proj_exists_covariant_and_close`: `||V - Q|| <= r`, `||V - g_0|| <= 2r`), and quadratic `O(r^2)` tangent linearization (`su3_avg_skew_linearization_bound`: `||Q - (1 + X_bar)|| <= (1/2) r^2`); (iii) exact `4x` transverse-face stiffness jump (`balaban_8path_face_stiffness_four_times_straight`: `4 ||X_0||^2 <= (1/2) sum_tau ||X tau||^2` with equality iff all `8` parallel crossing links move coherently, and nonlinear `balaban_8path_nonlinear_su3_stiffness`: `4 (||g_0 - 1|| - eta)^2 <= sum_tau 3 (1 - normalizedTrace (u tau))`, coupling all `24` exterior perimeter plaquettes vs `6` for `straightPath`); and (iv) smooth everywhere-defined soft Gaussian block-spin kernel `balabanKernel` with strictly positive bi-`SU(3)`-invariant normalization `balabanEdgeNorm` (`balabanEdgeNorm_pos_le_one_and_bi_invariant`: `0 < exp(-kappa_B (sqrt 3 + ||Q||)^2) <= Z_norm <= 1` even at singular `Q = 0`), exact unit coarse-Haar marginal (`balabanKernel_exact_unit_marginal`: `int V, balabanKernel M kappa_B U V = 1`), exact coarse gauge & `blockAxialFix` invariance (`balabanKernel_exact_coarse_gauge_invariant`), and exact Wilson expectation/partition-function preservation (`balabanSoftBlocked_preserves_wilson_expectation`).

---

## 2. Mandatory 4-Layer Claim-to-Proof Honesty Table

| Layer | Claim Scope | Exact Status | Open Boundary |
| --- | --- | --- | --- |
| **Layer 1: Mathlib Lean 4.32.0 Measure-to-Gap, Peierls & Balaban Lemmas #1–#6 Suite (`23` modules)** | 4D `SU(3)` Wilson lattice gauge theory (`L >= 2`, fixed lattice spacing `a > 0`), full Hilbert space `excitedSpace (ground L beta hbeta)`, unconditional mass gap for `0 < beta <= 451 / 1000 = 0.451` (via second-order Casimir–Stein `Lambda_G` Frobenius-`W_1` path coupling) + volume-uniform 4D Large-Field Peierls exponential suppression (`∀ beta > 0, delta > 0, L = 2M >= 2`) + Foundational Balaban Lemmas #2–#5 (`2^4`-block axial gauge, center-free `k`-step blocking & Banach polymer induction, 8D covering, `beta >= 207/431` axial Peierls, exact `17 x 17` `Q_4` `H_BFS` nonlinear lift, 33-block 9-clique FP, covariant cubic/quartic plaquette split, exact coupled `17 M^4 x 17 M^4` Gaussian Hessian `kappa <= 72`, Combes–Thomas decay, and non-empty simultaneous SF+LF weak-coupling intersection for `beta >= 10^21`) + Foundational Balaban Lemma #6 (gauge-covariant `8`-path averaged `2^4` block-spin kernel, small-field invertibility & variational `SU(3)` polar projection, exact `4x` transverse-face stiffness jump eliminating `straightPath` `1/8`-pinning, and smooth everywhere-defined unit-marginal soft Gaussian `balabanKernel`) | **PROVED** (`420/420` `#print axioms`, `0 sorry`, `0 native_decide`, standard axioms only) | Does **NOT** prove a mass gap for `beta > 0.451` unconditionally in Mathlib yet; Lemma #4's `beta >= 207/431` and Lemma #5's `beta >= 10^21` are strictly where these analytic upper estimates first certify their steps (nonzero-polymer strong-coupling handoff, Haar-Jacobian determinant integration, intermediate crossover canyon `(0.451/0.656, 207)`, and Clay continuum limit `a -> 0` remain explicitly OPEN) |
| **Layer 2: Broken-Model Negative Controls (`neg_ctrl_*`)** | Explicit counterexamples inside the Lean modules proving sharpness and non-vacuity (`straightPath` pins only `1/8` crossing links, exact asymptotic `straightPath` overshoot `sqrt(36 beta^2 + 16) - 4 < 6 (beta - (33/(4 pi^2)) log 2)` for all `beta >= 3`, untransported `8`-link sum breaks coarse gauge covariance, `{I, D1, D2, D3} x 2` averages to `0` (`det = 0`), unnormalized `balabanEdgeNorm kappa_B 0 = exp(-3 kappa_B) < 1` breaks partition function, `k = 1` vs `k = 8` `4x` stiffness gap, Lemma #2 linear wall `21,938,688 beta^2 delta <= 1` vs `beta delta >= 1` impossible for all `beta >= 1`, naive unabsorbed `O(r^2)` remainder impossible for all `beta > 0`, explicit non-Abelian `su(3)` cubic vertex `= 4 != 0`, flipped-sign `-L_fb` turns `< 0` on `M = 2`, oversized Combes–Thomas tilt `mu = 1` breaks coercivity, subcritical `alpha = 1/2` cutoff violates cubic KP for all `beta >= 1`, old 18D box `> 1` at `beta = 431` where 8D axial `< 321/100000`, `lambda_min(H_BFS) < 26/100`, unfixed spanning tree has `blockInteriorEnergy = 0` nonzero mode, `diag(i,1,1) in U(3) \ SU(3)` outside 8D cover, antipodal conflict & 6-clique undercount, `eps = 1/4` at `delta = 1/2` breaks axial Peierls margin, `gamma >= 1` polymer blowup, `eps > (1-gamma) rho*` exits KP ball, missing dyadic scaling collapses physical mass, wrong-order composition breaks gauge covariance, `su3RowW1Tight (23/50) > 1`, `U(3) \ SU(3)` Casimir/trace/diameter breaks, `beta_8 < 0` reflection-positivity failure, periodic temporal gauge Polyakov obstruction) | **PROVED** in Lean 4 kernel inside the same 23 modules | Guard against vacuous theorems or weakened hypotheses |
| **Layer 3: Cross-Platform `OMSC01` Capsules (Waves 2, 7, 10, 15, 16, Phase 2)** | Pure seeded `OM-2` deterministic arithmetic verifiers and 3-node bit-exact `672`-byte `OMSC01` capsules (`MacBook == Spark Grace == Pi 5`) | **VERIFIED** (`#345`, `#354`, `#359`, `#382`, `#384`, `#393`, `#396`, `#397` live on Zenodo HTTP `200`; Balaban Lemma #6 ready for `#399` publication) | Cryptographic arithmetic witnesses; Lean 4 Mathlib kernel remains the authoritative formal proof |
| **Layer 4: Clay Millennium Continuum Limit (`a -> 0`) & Crossover Canyon** | Bridging the finite-coupling crossover canyon (`(0.451, 207)` unconditionally in Mathlib; vs live Paper `#362` https://zenodo.org/records/24855285, `2.838x` vs `#387` `1.28`, `9.534x` vs `#378` `4.30`) and constructing the interacting 4D `SU(3)` continuum quantum field theory (`a -> 0`) | **EXPLICITLY OPEN (`NOT_PROVED`)** | Neither the remaining crossover canyon nor the continuum limit `a -> 0` is claimed as proved |

---

## 3. Complete 23-Module Manifest & SHA-256 Hashes

All 23 modules live in `proofs/` and match byte-for-byte with the kernel-verified build in `spark:~/workspace/yang-lean-bridge`:

| Wave / Paper | Module (`proofs/...`) | Lines | `#print axioms` | SHA-256 |
| --- | --- | ---: | ---: | --- |
| Wave 2 (`#345`) | `proofs/FundamentalSU3.lean` | `770` | `9` | `fd4beaa70ec2380ef68c7d9dee03a0e5e6ca4c22b7188985fb0ea7834b625359` |
| Wave 2 (`#345`) | `proofs/SU3HaarWeingarten.lean` | `581` | `7` | `dbd44928b8d515c6ca41bb5f52636fcc4c0fc57fec8867abba336d3d12666a49` |
| Wave 2 (`#345`) | `proofs/SU3PlaquetteTransfer.lean` | `530` | `9` | `bdb9e28a325594f9d0702a89cdd2990024fbbc834022bab4ec1acdd40156a081` |
| Wave 2 (`#345`) | `proofs/SU3PlaquettePositivity.lean` | `287` | `6` | `1815f735e138df03daaa4c3444e872b62d4989aba169e9483619c705a884c4cc` |
| Wave 2 (`#345`) | `proofs/SU3PlaquetteHilbert.lean` | `316` | `6` | `b5133059bf618e67b7306309d9fab7359f2dd4c30ae79bd7dd61ed59f9738b37` |
| Wave 2 (`#345`) | `proofs/SU3PlaquetteVacuum.lean` | `571` | `6` | `d7a5c5987d884f2d1df3d0a2e99e361110eeb1a0a44c3c7db34a32e5979ea955` |
| Wave 2 (`#345`) | `proofs/SU3StrongCouplingClustering.lean` | `2,272` | `10` | `128607069c7dd2c1db8ef032517af0f1d1f632dc68a51801a900827e304b8e0e` |
| Wave 2 (`#345`) | `proofs/SU3LoopDensityAndGap.lean` | `1,150` | `7` | `081cff7da023c18b9a4ed34846f40a97ab81467b50f15fd179d7e154ecc67226` |
| Wave 7 (`#354`) | `proofs/SU3SharpClusteringGap.lean` | `4,272` | `21` | `6fd9bc58fede031767ac264edd61c373c071da0f24c58457e6e7a71afbfc1863` |
| Wave 7 (`#354`) | `proofs/SU3MultiLoopOpenBall.lean` | `3,209` | `22` | `3105563e89c284a2e70f103bc0c3e4b4b07e2ef655b975552f0f271defe3adf7` |
| Wave 7 (`#354`) | `proofs/SU3BlockingAndContinuumBridge.lean` | `804` | `17` | `747db4b6624838061a366cd5af2006718a0b29dbc4197734e9371ab92b67de78` |
| Wave 10 (`#359`) | `proofs/SU3ThreeOpTransferGap.lean` | `2,277` | `15` | `e5295515e94cb306d31c46d3718e392778df61b6bcb239cd61a2bff80f463032` |
| Wave 10 (`#359`) | `proofs/SU3AdjointReflectionPositivity.lean` | `2,845` | `22` | `16791162f4beea636e869d0fbc39f1dddc2611d2ff6b7cca8160849c13ecda99` |
| Wave 15 (M1F) | `proofs/SU3TemporalGaugeGap.lean` | `3,558` | `15` | `067e210a0db53f625d2222e8cc11873db0824511d3958351e10724569040c4f8` |
| Wave 16 (M2B) | `proofs/SU3LargeFieldPeierls.lean` | `3,350` | `17` | `bee3a5dee0cd27c24f97fc15c971f891284c2761133a6656961855d48d4472a3` |
| Wave 16 (M2A) | `proofs/SU3WidenedTemporalGap.lean` | `4,295` | `21` | `cade030648b444b5ca0c13488a04b3cbeaac8e585dcf57758ab965b2cc700881` |
| Phase 2 (`#382`, M2A) | `proofs/SU3BalabanBlockStep.lean` | `2,286` | `30` | `03697546252c982a25583dc2ec4c9428519baac3bfc7b915d52eb9818af42f1f` |
| Phase 2 (`#384`, M2B) | `proofs/SU3PolymerOrW1Gap.lean` | `4,031` | `29` | `c0adfcd3d6a2abb22c6bd855c66432ac71cd27d86fe216d7bdc8ec070762a760` |
| Phase 2 (M2C) | `proofs/SU3CasimirW1TightGap.lean` | `12,211` | `36` | `ea60f0170e66ff789677676eb8db756484e851fe533d2c4327c84dffa0d4835b` |
| Phase 2 (`#393`, Balaban #3) | `proofs/SU3BalabanMultiStepInduct.lean` | `2,636` | `41` | `302f6608b71674ca4c4be95a6a8e161e54a2c8f615292414f5f78cfd05b37777` |
| Phase 2 (`#396`, Balaban #4) | `proofs/SU3BalabanSharpLiePeierls.lean` | `3,274` | `30` | `f7ba6a7aa74b5a1b312ccf7cd3b933ca00c084f1858c1c0d2d80e7185fc245bc` |
| Phase 2 (`#397`, Balaban #5) | `proofs/SU3BalabanBackgroundGaussian.lean` | `2,339` | `21` | `eeb47f5e8bd8ba2d7c93bbae3d3d02aebbde4a5c61861f761e547e8f8328b549` |
| Phase 2 (Balaban #6) | `proofs/SU3BalabanAveragedBlockSpin.lean` | `1,107` | `23` | `a2e4e5c98214feb7b56232921e13f77ac4ecbde478b34f403c6f250f299da742` |
| **TOTAL** | **`23` Mathlib `SU(3)` modules** | **`58,971`** | **`420`** | **`0` `sorry`, `0` `native_decide`, standard core axioms only** |

---

## 4. Exact Reproducible Verification Command

On DGX Spark (`~/workspace/yang-lean-bridge`, Lean `4.32.0` + cached Mathlib):

```bash
cd ~/workspace/yang-lean-bridge
~/.elan/bin/lake build \
  FundamentalSU3 SU3HaarWeingarten SU3PlaquetteTransfer SU3PlaquettePositivity \
  SU3PlaquetteHilbert SU3PlaquetteVacuum SU3StrongCouplingClustering SU3LoopDensityAndGap \
  SU3SharpClusteringGap SU3MultiLoopOpenBall SU3BlockingAndContinuumBridge \
  SU3ThreeOpTransferGap SU3AdjointReflectionPositivity SU3TemporalGaugeGap \
  SU3LargeFieldPeierls SU3WidenedTemporalGap SU3BalabanBlockStep SU3PolymerOrW1Gap \
  SU3CasimirW1TightGap SU3BalabanMultiStepInduct SU3BalabanSharpLiePeierls \
  SU3BalabanBackgroundGaussian SU3BalabanAveragedBlockSpin
```

Final Phase 2 Foundational Balaban Lemma #6 module build output (`SU3BalabanAveragedBlockSpin.lean`, `0` errors, `0` warnings, `BUILD_RC=0`, `23/23` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`):

```text
info: SU3BalabanAveragedBlockSpin.lean:1082:0: 'YangMills.SU3BalabanAvg.faceOffset_self' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1083:0: 'YangMills.SU3BalabanAvg.faceExitOffset_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1084:0: 'YangMills.SU3BalabanAvg.faceExitOffset_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1085:0: 'YangMills.SU3BalabanAvg.balabanPath_gauge_covariant' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1086:0: 'YangMills.SU3BalabanAvg.balabanAvgMat_gauge_covariant' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1087:0: 'YangMills.SU3BalabanAvg.balabanPath_axial_reduction_and_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1088:0: 'YangMills.SU3BalabanAvg.balabanPath_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1089:0: 'YangMills.SU3BalabanAvg.balabanAvgMat_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1090:0: 'YangMills.SU3BalabanAvg.su3_avg_small_field_invertible' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1091:0: 'YangMills.SU3BalabanAvg.su3_polar_proj_exists_covariant_and_close' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1092:0: 'YangMills.SU3BalabanAvg.su3_avg_skew_linearization_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1093:0: 'YangMills.SU3BalabanAvg.balaban_8path_face_stiffness_four_times_straight' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1094:0: 'YangMills.SU3BalabanAvg.balaban_8path_nonlinear_su3_stiffness' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1095:0: 'YangMills.SU3BalabanAvg.balabanEdgeNorm_pos_le_one_and_bi_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1096:0: 'YangMills.SU3BalabanAvg.balabanKernel_exact_unit_marginal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1097:0: 'YangMills.SU3BalabanAvg.balabanKernel_exact_coarse_gauge_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1098:0: 'YangMills.SU3BalabanAvg.balabanSoftBlocked_preserves_wilson_expectation' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1099:0: 'YangMills.SU3BalabanAvg.neg_ctrl_01_straight_path_only_pins_one_of_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1100:0: 'YangMills.SU3BalabanAvg.neg_ctrl_02_straight_path_asymptotic_overshoot' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1101:0: 'YangMills.SU3BalabanAvg.neg_ctrl_03_naive_untransported_sum_breaks_gauge_covariance' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1102:0: 'YangMills.SU3BalabanAvg.neg_ctrl_04_large_spread_avg_hits_zero_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1103:0: 'YangMills.SU3BalabanAvg.neg_ctrl_05_unnormalized_kernel_breaks_partition_function' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanAveragedBlockSpin.lean:1104:0: 'YangMills.SU3BalabanAvg.neg_ctrl_06_single_path_stiffness_four_times_weaker' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (8685 jobs).
```

Prior Phase 2 Foundational Balaban Lemma #5 module build output (`SU3BalabanBackgroundGaussian.lean`, `0` errors, `0` warnings, `BUILD_RC=0`, `21/21` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`):

```text
info: SU3BalabanBackgroundGaussian.lean:2316:0: 'YangMills.SU3BalabanBgGauss.su3_frob_sq_eq_skew_sq_add_quad_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2317:0: 'YangMills.SU3BalabanBgGauss.su3_plaqDefect_gaussian_cubic_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2318:0: 'YangMills.SU3BalabanBgGauss.su3_face_plaq_covariant_cubic_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2319:0: 'YangMills.SU3BalabanBgGauss.su3_plaqDefect_commuting_quartic_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2320:0: 'YangMills.SU3BalabanBgGauss.block_action_exact_gaussian_nongaussian_split' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2321:0: 'YangMills.SU3BalabanBgGauss.su3_face_bridge_nongauss_cubic_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2322:0: 'YangMills.SU3BalabanBgGauss.su3_block_int_nongauss_cubic_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2323:0: 'YangMills.SU3BalabanBgGauss.su3_face_bridge_covariant_plaq_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2324:0: 'YangMills.SU3BalabanBgGauss.fbChordDeg_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2325:0: 'YangMills.SU3BalabanBgGauss.sum_fb_edge_sq_eq_three_normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2326:0: 'YangMills.SU3BalabanBgGauss.coupledHessianOp_symm_and_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2327:0: 'YangMills.SU3BalabanBgGauss.coupledHessianOp_saddle_point_schur_and_gaussian_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2328:0: 'YangMills.SU3BalabanBgGauss.coupledHessianOp_combes_thomas_exp_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2329:0: 'YangMills.SU3BalabanBgGauss.su3_nongauss_face_bridge_kp_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2330:0: 'YangMills.SU3BalabanBgGauss.su3_small_field_large_field_nonempty_intersection' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2331:0: 'YangMills.SU3BalabanBgGauss.neg_ctrl_01_linear_face_bridge_incompatibility' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2332:0: 'YangMills.SU3BalabanBgGauss.neg_ctrl_02_naive_quadratic_remainder_also_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2333:0: 'YangMills.SU3BalabanBgGauss.neg_ctrl_03_nonabelian_cubic_term_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2334:0: 'YangMills.SU3BalabanBgGauss.neg_ctrl_04_wrong_sign_interblock_breaks_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2335:0: 'YangMills.SU3BalabanBgGauss.neg_ctrl_05_combes_thomas_fails_at_large_mu' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBackgroundGaussian.lean:2336:0: 'YangMills.SU3BalabanBgGauss.neg_ctrl_06_alpha_half_cutoff_diverges' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (8684 jobs).
```

Prior Phase 2 Foundational Balaban Lemma #4 module build output (`SU3BalabanSharpLiePeierls.lean`, `0` errors, `0` warnings, `BUILD_RC=0`, `30/30` `#print axioms` strictly `⊆ [propext, Classical.choice, Quot.sound]`):

```text
info: SU3BalabanSharpLiePeierls.lean:3242:0: 'YangMills.SU3BalabanSharp.su3_two_factor_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3243:0: 'YangMills.SU3BalabanSharp.su3FactorA_frob_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3244:0: 'YangMills.SU3BalabanSharp.su3FactorB_frob_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3245:0: 'YangMills.SU3BalabanSharp.su3Haar_frobBall_ge_of_8d_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3246:0: 'YangMills.SU3BalabanSharp.su3Haar_frobBall_ge_8d' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3247:0: 'YangMills.SU3BalabanSharp.sum_blockPlaqDynCount_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3248:0: 'YangMills.SU3BalabanSharp.su3_wilson_partition_lower_bound_axial' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3249:0: 'YangMills.SU3BalabanSharp.su3_4d_large_field_peierls_axial' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3250:0: 'YangMills.SU3BalabanSharp.su3_4d_large_field_peierls_mixed_axial' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3251:0: 'YangMills.SU3BalabanSharp.su3_4d_block_large_field_peierls_axial' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3252:0: 'YangMills.SU3BalabanSharp.su3_block_peierls_8d_explicit_at_half' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3253:0: 'YangMills.SU3BalabanSharp.su3_block_peierls_8d_explicit_at_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3254:0: 'YangMills.SU3BalabanSharp.su3_block_peierls_exact_lie_volume_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3255:0: 'YangMills.SU3BalabanSharp.q4HBFS_exact_inv48_and_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3256:0: 'YangMills.SU3BalabanSharp.q4HBFS_tree_gauge_invariance_det_82944' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3257:0: 'YangMills.SU3BalabanSharp.symm_diag_dom_quad_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3258:0: 'YangMills.SU3BalabanSharp.q4HBFS_spectral_gap_gt_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3259:0: 'YangMills.SU3BalabanSharp.q4HBFS_matrix_spectral_gap_gt_quarter' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3260:0: 'YangMills.SU3BalabanSharp.su3_block_interior_sharp_nonlinear_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3261:0: 'YangMills.SU3BalabanSharp.su3_33_block_9_clique_cover' depends on axioms: [propext, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3262:0: 'YangMills.SU3BalabanSharp.card_blockConflict33_le_33' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3263:0: 'YangMills.SU3BalabanSharp.su3_fp9_strictly_dominates_kp_all_sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3264:0: 'YangMills.SU3BalabanSharp.su3_block_large_field_kp_explicit_431_and_207' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3265:0: 'YangMills.SU3BalabanSharp.su3_sharp_peierls_wires_multistep_stability' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3266:0: 'YangMills.SU3BalabanSharp.neg_ctrl_01_18d_box_fails_at_8d_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3267:0: 'YangMills.SU3BalabanSharp.neg_ctrl_02_h_bfs_fails_above_26_100' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3268:0: 'YangMills.SU3BalabanSharp.neg_ctrl_03_unfixed_tree_has_zero_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3269:0: 'YangMills.SU3BalabanSharp.neg_ctrl_04_u3_central_phase_outside_su3' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanSharpLiePeierls.lean:3270:0: 'YangMills.SU3BalabanSharp.neg_ctrl_05_antipodal_and_6clique_fail_n33' does not depend on any axioms
info: SU3BalabanSharpLiePeierls.lean:3271:0: 'YangMills.SU3BalabanSharp.neg_ctrl_06_oversized_eps_breaks_axial_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (8683 jobs).
```

Prior Phase 2 Foundational Balaban Lemma #3 module build output (`SU3BalabanMultiStepInduct.lean`, `0` errors, `0` warnings, `BUILD_RC=0`, `41/41` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`):

```text
info: SU3BalabanMultiStepInduct.lean:2593:0: 'YangMills.SU3BalabanMultiStep.blockLinks_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2594:0: 'YangMills.SU3BalabanMultiStep.blockLinks_mul_eq_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2595:0: 'YangMills.SU3BalabanMultiStep.multiBlockLinks_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2596:0: 'YangMills.SU3BalabanMultiStep.su3MultiBlockLinks_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2597:0: 'YangMills.SU3BalabanMultiStep.su3MultiBlockedPlaquette_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2598:0: 'YangMills.SU3BalabanMultiStep.multiBlockLinks_add' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2599:0: 'YangMills.SU3BalabanMultiStep.su3MultiBlockLinks_add' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2600:0: 'YangMills.SU3BalabanMultiStep.multiBlockLinks_eq_blockLinks_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2601:0: 'YangMills.SU3BalabanMultiStep.su3MultiBlockLinks_eq_su3BlockLinks_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2602:0: 'YangMills.SU3BalabanMultiStep.multiBlockedWilsonLaw_add' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2603:0: 'YangMills.SU3BalabanMultiStep.multiBlockedWilsonLaw_gauge_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2604:0: 'YangMills.SU3BalabanMultiStep.card_macroTreeOffsetEdge' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2605:0: 'YangMills.SU3BalabanMultiStep.card_multiTreeEdge' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2606:0: 'YangMills.SU3BalabanMultiStep.card_multiDynEdge' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2607:0: 'YangMills.SU3BalabanMultiStep.multiAxialFix_eq_one_on_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2608:0: 'YangMills.SU3BalabanMultiStep.multiAxialFix_preserves_wilsonEnergy' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2609:0: 'YangMills.SU3BalabanMultiStep.multiAxialFix_preserves_multiBlockLinks' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2610:0: 'YangMills.SU3BalabanMultiStep.multiAxialFix_coarse_link_eq_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2611:0: 'YangMills.SU3BalabanMultiStep.multiAxialFix_coarse_gauge_covariant' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2612:0: 'YangMills.SU3BalabanMultiStep.multiAxialFix_haar_zero_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2613:0: 'YangMills.SU3BalabanMultiStep.multiAxial_wilsonLaw_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2614:0: 'YangMills.SU3BalabanMultiStep.multiAxialFix_one_eq_blockAxialFix' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2615:0: 'YangMills.SU3BalabanMultiStep.balabanPolymerNorm_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2616:0: 'YangMills.SU3BalabanMultiStep.balabanPolymerNorm_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2617:0: 'YangMills.SU3BalabanMultiStep.balabanPolymerNorm_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2618:0: 'YangMills.SU3BalabanMultiStep.balabanPolymerNorm_implies_kotecky_preiss' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2619:0: 'YangMills.SU3BalabanMultiStep.balaban_multistep_polymer_stability' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2620:0: 'YangMills.SU3BalabanMultiStep.balaban_multistep_polymer_geometric_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2621:0: 'YangMills.SU3BalabanMultiStep.balaban_multistep_beta_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2622:0: 'YangMills.SU3BalabanMultiStep.balaban_canyon_crossing_step_count' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2623:0: 'YangMills.SU3BalabanMultiStep.su3_weak_coupling_reblock_source_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2624:0: 'YangMills.SU3BalabanMultiStep.exists_dyadic_scale_match' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2625:0: 'YangMills.SU3BalabanMultiStep.hasRelativisticMassGap_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2626:0: 'YangMills.SU3BalabanMultiStep.gaugeGroup_multistep_balaban_to_relativistic_mass_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2627:0: 'YangMills.SU3BalabanMultiStep.su3_multistep_balaban_to_physical_mass_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2628:0: 'YangMills.SU3BalabanMultiStep.su3_multistep_balaban_to_fiveOp_open_ball_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2629:0: 'YangMills.SU3BalabanMultiStep.neg_ctrl_gamma_ge_one_polymer_blowup' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2630:0: 'YangMills.SU3BalabanMultiStep.neg_ctrl_eps_above_threshold_exits_kp_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2631:0: 'YangMills.SU3BalabanMultiStep.neg_ctrl_missing_dyadic_scaling_collapses_physical_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2632:0: 'YangMills.SU3BalabanMultiStep.neg_ctrl_wrong_order_composition_breaks_gauge_covariance' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanMultiStepInduct.lean:2633:0: 'YangMills.SU3BalabanMultiStep.neg_ctrl_kp_fails_above_kappa_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (8704 jobs).
```

Prior Phase 2 Bonus Milestone 2C module build output (`SU3CasimirW1TightGap.lean`, `0` errors, `0` warnings, `BUILD_RC=0`, `36/36` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`):

```text
info: SU3CasimirW1TightGap.lean:12172:0: 'YangMills.SU3W1TightGap.gellMannE_sum_trace_mul_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12173:0: 'YangMills.SU3W1TightGap.gellMannE_sum_mul_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12174:0: 'YangMills.SU3W1TightGap.gellMannE_sum_trace_mul_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12175:0: 'YangMills.SU3W1TightGap.su3_mat_trace_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12176:0: 'YangMills.SU3W1TightGap.su3TraceMom_recursion' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12177:0: 'YangMills.SU3W1TightGap.su3ReMom_table' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12178:0: 'YangMills.SU3W1TightGap.exp_eq_taylor_integral_rem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12179:0: 'YangMills.SU3W1TightGap.su3_unitary_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12180:0: 'YangMills.SU3W1TightGap.su3_re_trace_ge_neg_three_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12181:0: 'YangMills.SU3W1TightGap.su3_Q_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12182:0: 'YangMills.SU3W1TightGap.su3_conv_phi_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12183:0: 'YangMills.SU3W1TightGap.su3_haar_re_trace_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12184:0: 'YangMills.SU3W1TightGap.su3_haar_re_trace_fourth' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12185:0: 'YangMills.SU3W1TightGap.su3_staple_Z1_Z2_Eh_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12186:0: 'YangMills.SU3W1TightGap.su3_staple_extra_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12187:0: 'YangMills.SU3W1TightGap.su3_haar_grad_Psi_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12188:0: 'YangMills.SU3W1TightGap.su3_haar_grad_Psi_sq_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12189:0: 'YangMills.SU3W1TightGap.su3_haar_grad_Psi_sq_one_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12190:0: 'YangMills.SU3W1TightGap.su3_haar_grad_h_energies' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12191:0: 'YangMills.SU3W1TightGap.dm_dPsi_hi_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12192:0: 'YangMills.SU3W1TightGap.L0_mat_centered_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12193:0: 'YangMills.SU3W1TightGap.su3_w1_tight_cov_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12194:0: 'YangMills.SU3W1TightGap.su3RowW1TightAt_le_09995' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12195:0: 'YangMills.SU3W1TightGap.su3RowW1TightAt_le_su3RowW1Tight' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12196:0: 'YangMills.SU3W1TightGap.su3RowW1Tight_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12197:0: 'YangMills.SU3W1TightGap.su3RowW1Tight_lt_one_of_le_0451' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12198:0: 'YangMills.SU3W1TightGap.su3_single_slot_w1_tight_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12199:0: 'YangMills.SU3W1TightGap.su3_w1_tight_heatBath_single_flip_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12200:0: 'YangMills.SU3W1TightGap.su3_w1_tight_cyl_temporal_clustering' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12201:0: 'YangMills.SU3W1TightGap.su3_w1_tight_slice_autocorr_decay_of_lip' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12202:0: 'YangMills.SU3W1TightGap.su3_w1_tight_plaquette_spectral_edge_at_0451' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12203:0: 'YangMills.SU3W1TightGap.su3_w1_tight_unconditional_spectral_mass_gap_at_0451' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12204:0: 'YangMills.SU3W1TightGap.neg_ctrl_su3RowW1Tight_gt_one_at_046' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12205:0: 'YangMills.SU3W1TightGap.neg_ctrl_m2b_fails_where_m2c_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12206:0: 'YangMills.SU3W1TightGap.neg_ctrl_u3_breaks_conv_phi_and_trace_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3CasimirW1TightGap.lean:12207:0: 'YangMills.SU3W1TightGap.neg_ctrl_grad_Psi_sq_constant_13_over_1215_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (8702 jobs).
```

Prior Phase 2 Milestone 2B module build output (`SU3PolymerOrW1Gap.lean`, `0` errors, `0` warnings, `BUILD_RC=0`, `29/29` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`):

```text
info: SU3PolymerOrW1Gap.lean:4000:0: 'YangMills.SU3W1Gap.gellMannE_mem_su3' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4001:0: 'YangMills.SU3W1Gap.gellMannE_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4002:0: 'YangMills.SU3W1Gap.gellMannE_casimir' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4003:0: 'YangMills.SU3W1Gap.gellMannE_proj_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4004:0: 'YangMills.SU3W1Gap.su3_haar_G0c_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4005:0: 'YangMills.SU3W1Gap.su3_haar_qFunc_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4006:0: 'YangMills.SU3W1Gap.su3_haar_G0c_sq_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4007:0: 'YangMills.SU3W1Gap.su3_haar_G0c_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4008:0: 'YangMills.SU3W1Gap.su3Exp_frob_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4009:0: 'YangMills.SU3W1Gap.hasDerivAt_max_zero_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4010:0: 'YangMills.SU3W1Gap.su3Mollify_approx_and_lip' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4011:0: 'YangMills.SU3W1Gap.hasDerivAt_su3Mollify' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4012:0: 'YangMills.SU3W1Gap.su3MollifyDeriv_grad_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4013:0: 'YangMills.SU3W1Gap.su3_haar_ibp' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4014:0: 'YangMills.SU3W1Gap.su3_w1_cov_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4015:0: 'YangMills.SU3W1Gap.su3RowW1_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4016:0: 'YangMills.SU3W1Gap.su3RowW1_at_0385_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4017:0: 'YangMills.SU3W1Gap.su3RowW1_lt_one_of_le_0385' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4018:0: 'YangMills.SU3W1Gap.su3_single_slot_w1_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4019:0: 'YangMills.SU3W1Gap.su3_w1_heatBath_single_flip_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4020:0: 'YangMills.SU3W1Gap.su3_w1_cyl_temporal_clustering' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4021:0: 'YangMills.SU3W1Gap.loopProducts_frobLip' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4022:0: 'YangMills.SU3W1Gap.observable_frobLip' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4023:0: 'YangMills.SU3W1Gap.su3_w1_plaquette_spectral_edge_at_0385' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4024:0: 'YangMills.SU3W1Gap.su3_w1_unconditional_spectral_mass_gap_at_0385' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4025:0: 'YangMills.SU3W1Gap.neg_ctrl_su3RowW1_gt_one_at_039' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4026:0: 'YangMills.SU3W1Gap.neg_ctrl_wave16_tv_fails_where_w1_succeeds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4027:0: 'YangMills.SU3W1Gap.neg_ctrl_u3_breaks_casimir_and_frob_diam' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3PolymerOrW1Gap.lean:4028:0: 'YangMills.SU3W1Gap.neg_ctrl_G0c_sq_constant_11_over_324_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (8678 jobs).
```

Prior Phase 2 Milestone 2A module build output (`SU3BalabanBlockStep.lean`, `0` errors, `0` warnings, `BUILD_RC=0`, `30/30` `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`):

```text
info: SU3BalabanBlockStep.lean:2254:0: 'YangMills.SU3BalabanBlock.blockFineSite_zero_eq_su3BlockSite' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2255:0: 'YangMills.SU3BalabanBlock.card_blockTreeEdge' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2256:0: 'YangMills.SU3BalabanBlock.card_blockDynEdge' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2257:0: 'YangMills.SU3BalabanBlock.blockAxialFix_eq_one_on_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2258:0: 'YangMills.SU3BalabanBlock.blockAxialFix_preserves_wilsonEnergy' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2259:0: 'YangMills.SU3BalabanBlock.blockAxialFix_preserves_su3BlockLinks' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2260:0: 'YangMills.SU3BalabanBlock.blockAxialFix_coarse_link_eq_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2261:0: 'YangMills.SU3BalabanBlock.blockAxialFix_coarse_gauge_covariant' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2262:0: 'YangMills.SU3BalabanBlock.blockAxialFix_haar_zero_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2263:0: 'YangMills.SU3BalabanBlock.blockAxial_wilsonLaw_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2264:0: 'YangMills.SU3BalabanBlock.block_small_large_indicator_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2265:0: 'YangMills.SU3BalabanBlock.block_indicator_product_eq_ite' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2266:0: 'YangMills.SU3BalabanBlock.su3_4d_block_large_field_peierls_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2267:0: 'YangMills.SU3BalabanBlock.blockLargeFieldActivity_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2268:0: 'YangMills.SU3BalabanBlock.blockLargeFieldActivity_explicit_decay_at_half' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2269:0: 'YangMills.SU3BalabanBlock.block_large_field_kotecky_preiss_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2270:0: 'YangMills.SU3BalabanBlock.blockInteriorEnergy_eq_local' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2271:0: 'YangMills.SU3BalabanBlock.blockCornerPlaq_indep_int' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2272:0: 'YangMills.SU3BalabanBlock.block_action_exact_three_way_split' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2273:0: 'YangMills.SU3BalabanBlock.su3_block_interior_quadratic_fluctuation_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2274:0: 'YangMills.SU3BalabanBlock.su3_small_field_interior_link_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2275:0: 'YangMills.SU3BalabanBlock.su3_face_bridge_O1_per_face_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2276:0: 'YangMills.SU3BalabanBlock.su3_face_bridge_small_field_O1_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2277:0: 'YangMills.SU3BalabanBlock.su3_block_interior_factorized_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2278:0: 'YangMills.SU3BalabanBlock.su3_face_bridge_polymer_decoupling_kp' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2279:0: 'YangMills.SU3BalabanBlock.face_bridge_kp_explicit_kappa' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2280:0: 'YangMills.SU3BalabanBlock.neg_ctrl_sixteen_edges_create_cycle_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2281:0: 'YangMills.SU3BalabanBlock.neg_ctrl_unfixed_tree_breaks_quadratic_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2282:0: 'YangMills.SU3BalabanBlock.neg_ctrl_large_field_rho_gt_one_at_beta_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3BalabanBlockStep.lean:2283:0: 'YangMills.SU3BalabanBlock.neg_ctrl_monolithic_extensivity_wall_diverges' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (8677 jobs).
```

Prior Wave 16 module build output (`SU3LargeFieldPeierls.lean` + `SU3WidenedTemporalGap.lean`, `0` errors, `0` warnings, `BUILD_RC=0`):

```text
info: SU3LargeFieldPeierls.lean:3331:0: 'YangMills.SU3Peierls.su3Haar_frobBall_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3LargeFieldPeierls.lean:3332:0: 'YangMills.SU3Peierls.one_sub_normalizedTrace_eq_frob_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3LargeFieldPeierls.lean:3333:0: 'YangMills.SU3Peierls.plaquette_defect_le_of_frobBall' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3LargeFieldPeierls.lean:3334:0: 'YangMills.SU3Peierls.su3_wilson_partition_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3LargeFieldPeierls.lean:3335:0: 'YangMills.SU3Peierls.fils_chessboard_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3LargeFieldPeierls.lean:3336:0: 'YangMills.SU3Peierls.site_hyperplane_rp_cs' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3LargeFieldPeierls.lean:3337:0: 'YangMills.SU3Peierls.bond_midpoint_rp_cs' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3LargeFieldPeierls.lean:3338:0: 'YangMills.SU3Peierls.wilsonEnergy_eq_slice_action' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3LargeFieldPeierls.lean:3339:0: 'YangMills.SU3Peierls.su3_axis_plaquette_chessboard' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3LargeFieldPeierls.lean:3340:0: 'YangMills.SU3Peierls.su3_4d_plaquette_chessboard' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3LargeFieldPeierls.lean:3341:0: 'YangMills.SU3Peierls.su3_4d_large_field_peierls' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3LargeFieldPeierls.lean:3342:0: 'YangMills.SU3Peierls.su3_4d_large_field_peierls_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3LargeFieldPeierls.lean:3343:0: 'YangMills.SU3Peierls.su3_peierls_weak_coupling_decay_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3LargeFieldPeierls.lean:3344:0: 'YangMills.SU3Peierls.su3_peierls_explicit_decay_at_half' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3LargeFieldPeierls.lean:3345:0: 'YangMills.SU3Peierls.neg_ctrl_peierls_delta_zero_prob_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3LargeFieldPeierls.lean:3346:0: 'YangMills.SU3Peierls.neg_ctrl_peierls_negative_beta_reverses_action' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3LargeFieldPeierls.lean:3347:0: 'YangMills.SU3Peierls.neg_ctrl_peierls_zero_radius_haar_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4272:0: 'YangMills.SU3WidenedGap.exp_ge_cubic_all' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4273:0: 'YangMills.SU3WidenedGap.exp_le_quad_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4274:0: 'YangMills.SU3WidenedGap.abs_exp_sub_quad_le_c3High' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4275:0: 'YangMills.SU3WidenedGap.exp_le_quart_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4276:0: 'YangMills.SU3WidenedGap.z3_pointwise_quad_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4277:0: 'YangMills.SU3WidenedGap.su3_z3_haar_exp_quad_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4278:0: 'YangMills.SU3WidenedGap.adjugate_frob_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4279:0: 'YangMills.SU3WidenedGap.su3_haar_re_trace_sq_mul_re_trace_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4280:0: 'YangMills.SU3WidenedGap.su3_haar_re_trace_sq_mul_re_trace_sq_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4281:0: 'YangMills.SU3WidenedGap.gibbs_tilt_tv_le_half_sqrt_int_var' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4282:0: 'YangMills.SU3WidenedGap.su3RowWidened_lt_one_of_le_0300' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4283:0: 'YangMills.SU3WidenedGap.su3_single_slot_tv_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4284:0: 'YangMills.SU3WidenedGap.su3_end_slot_tv_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4285:0: 'YangMills.SU3WidenedGap.su3_widened_heatBath_single_flip_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4286:0: 'YangMills.SU3WidenedGap.su3_widened_cyl_temporal_clustering' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4287:0: 'YangMills.SU3WidenedGap.su3_widened_slice_autocorr_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4288:0: 'YangMills.SU3WidenedGap.su3_widened_plaquette_spectral_edge_at_0300' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4289:0: 'YangMills.SU3WidenedGap.su3_widened_unconditional_spectral_mass_gap_at_0300' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4290:0: 'YangMills.SU3WidenedGap.neg_ctrl_su3RowWidened_gt_one_at_031' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4291:0: 'YangMills.SU3WidenedGap.neg_ctrl_wave15_deg14_fails_at_030' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SU3WidenedTemporalGap.lean:4292:0: 'YangMills.SU3WidenedGap.neg_ctrl_u3_breaks_re_trace_floor_and_ip27' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (8678 jobs).
```

---

## 5. Live Zenodo Records & Audit Scope

- Wave 2 (Paper `#345`): https://zenodo.org/records/24851884 (`HTTP 200`)
- Wave 7 (Paper `#354`): https://zenodo.org/records/24853323 (`HTTP 200`)
- Wave 10 (Paper `#359`): https://zenodo.org/records/24854740 (`HTTP 200`)
- Reference RG floor (Paper `#362`): https://zenodo.org/records/24855285 (`HTTP 200`)
- Phase 2 Milestone 2A (Paper `#382`, Foundational Balaban Lemma #2): https://zenodo.org/records/24870766 (`HTTP 200`)
- Phase 2 Milestone 2B (Paper `#384`, Casimir-IBP Frobenius-`W_1` Gap `<= 0.385`): https://zenodo.org/records/24873288 (`HTTP 200`)
- Reference Multi-Step RG Ceiling (Paper `#378`, `beta_min = 4.30`): https://zenodo.org/records/24867527 (`HTTP 200`)
- Reference Polymer/RG Bridge (Paper `#387`, `beta_min = 1.28`): https://zenodo.org/records/24876950 (`HTTP 200`)
- Phase 2 Foundational Balaban Lemma #3 (Paper `#393`, Multi-Step `k`-Step Blocking & Banach Polymer Induction): https://zenodo.org/records/24882974 (`HTTP 200`)
- Phase 2 Foundational Balaban Lemma #4 (Paper `#396`, 8D Covering, Axial Peierls, `H_BFS` & 9-Clique FP): https://zenodo.org/records/24884479 (`HTTP 200`)
- Phase 2 Foundational Balaban Lemma #5 (Paper `#397`, Background Gaussian, Combes–Thomas Decay & Simultaneous SF+LF Intersection): https://zenodo.org/records/24884568 (`HTTP 200`)
- **Broken-Model Negative Controls (`broken_model_controls`):** `PASS` (`neg_ctrl_01_straight_path_only_pins_one_of_eight`, `neg_ctrl_02_straight_path_asymptotic_overshoot`, `neg_ctrl_03_naive_untransported_sum_breaks_gauge_covariance`, `neg_ctrl_04_large_spread_avg_hits_zero_matrix`, `neg_ctrl_05_unnormalized_kernel_breaks_partition_function`, `neg_ctrl_06_single_path_stiffness_four_times_weaker`, `neg_ctrl_01_linear_face_bridge_incompatibility`, `neg_ctrl_02_naive_quadratic_remainder_also_fails`, `neg_ctrl_03_nonabelian_cubic_term_nonzero`, `neg_ctrl_04_wrong_sign_interblock_breaks_gap`, `neg_ctrl_05_combes_thomas_fails_at_large_mu`, `neg_ctrl_06_alpha_half_cutoff_diverges`, `neg_ctrl_01_18d_box_fails_at_8d_threshold`, `neg_ctrl_02_h_bfs_fails_above_26_100`, `neg_ctrl_03_unfixed_tree_has_zero_mode`, `neg_ctrl_04_u3_central_phase_outside_su3`, `neg_ctrl_05_antipodal_and_6clique_fail_n33`, `neg_ctrl_06_oversized_eps_breaks_axial_margin`, `neg_ctrl_gamma_ge_one_polymer_blowup`, `neg_ctrl_eps_above_threshold_exits_kp_ball`, `neg_ctrl_missing_dyadic_scaling_collapses_physical_mass`, `neg_ctrl_wrong_order_composition_breaks_gauge_covariance`, `neg_ctrl_kp_fails_above_kappa_threshold`, `neg_ctrl_su3RowW1Tight_gt_one_at_046`, `neg_ctrl_m2b_fails_where_m2c_succeeds`, `neg_ctrl_u3_breaks_conv_phi_and_trace_sq`, `neg_ctrl_grad_Psi_sq_constant_13_over_1215_sharp`, `neg_ctrl_su3RowW1_gt_one_at_039`, `neg_ctrl_wave16_tv_fails_where_w1_succeeds`, `neg_ctrl_u3_breaks_casimir_and_frob_diam`, `neg_ctrl_G0c_sq_constant_11_over_324_sharp`, `neg_ctrl_sixteen_edges_create_cycle_obstruction`, `neg_ctrl_unfixed_tree_breaks_quadratic_gap`, `neg_ctrl_large_field_rho_gt_one_at_beta_zero`, `neg_ctrl_monolithic_extensivity_wall_diverges`, `neg_ctrl_su3RowWidened_gt_one_at_031`, `neg_ctrl_wave15_deg14_fails_at_030`, `neg_ctrl_u3_breaks_re_trace_floor_and_ip27`, `neg_ctrl_peierls_delta_zero_prob_one`, `neg_ctrl_peierls_negative_beta_reverses_action`, `neg_ctrl_peierls_zero_radius_haar_zero`, `neg_ctrl_su3RowTemporal_gt_one_at_029`, `neg_ctrl_unfixed_deg18_fails_at_0284`, `neg_ctrl_periodic_temporal_gauge_holonomy_obstruction`, `neg_ctrl_u3_violates_su3_cubic_cofactor_bound`, `neg_ctrl_su3RowSharp_gt_one_at_024`, `neg_ctrl_real_trace_alone_fails_su3_conjugacy`, `neg_ctrl_pos_mirror_012_008_006_strictly_pos`, `neg_ctrl_cos2_pos_b_is_posDef`, and `neg_ctrl_single_adj_plaquette_even_power_nonneg` all kernel-checked in Lean 4, proving non-vacuity).
- **Compute Scope:** CPU-only formal verification (pure Lean 4 Mathlib formalization; no hardware accelerator execution claimed).
- **AI Provenance Disclosure:** M. Drake Stapleton is the sole human author; Antigravity AI tooling assisted with proof engineering and verification under strict Lean 4 kernel checking.
