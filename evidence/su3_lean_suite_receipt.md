# 4D SU(3) Wilson Lattice Gauge Theory — Verified Mathlib Lean 4 Proof Suite Receipt

- **Author:** M. Drake Stapleton (sole human author; AI tooling disclosed via provenance notes)
- **Repository:** `yang` (`proofs/FundamentalSU3.lean` + `proofs/SU3*.lean`)
- **Date:** 2026-12-05 (CST)
- **Lean / Mathlib Toolchain:** Lean `4.32.0` + cached Mathlib (`spark:~/workspace/yang-lean-bridge`, built over `PublicTheory.lean`, `PublicWilson.lean`, `WilsonPolymerBridge.lean`, `PlaquettePositiveKernel.lean`, `OpenAiYmBridge.lean`)
- **Suite Totals:** **`16` verified Mathlib Lean 4 modules**, **`31,087` lines**, **`210/210` kernel-verified `#print axioms` declarations**, **`0` `sorry`**, **`0` `native_decide`**, strictly standard core axioms (`[propext, Classical.choice, Quot.sound]` or subsets)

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
4. **First-Principles 4D `SU(3)` Large-Field Peierls Exponential Suppression (Foundational Balaban Lemma #1 in Mathlib):**
   - **Wave 16 / Milestone 2B (`∀ beta > 0, ∀ delta > 0, ∀ L = 2M >= 2`):** `SU3LargeFieldPeierls.lean` proves directly on `PublicWilson.wilsonLaw su3GaugeGroup` on every even 4D periodic torus `(2M)^4`: (i) explicit positive Haar probability lower bound on Frobenius balls `su3Haar_frobBall_ge` yielding the volume-uniform normalized partition function lower bound `su3_wilson_partition_lower_bound`, (ii) abstract Fröhlich–Israel–Lieb–Simon chessboard inequality (`fils_chessboard_inequality`), site-hyperplane and bond-midpoint 4D reflection-positivity Cauchy–Schwarz (`site_hyperplane_rp_cs`, `bond_midpoint_rp_cs`), and the full 4D Osterwalder–Seiler hypercubic plaquette chessboard inequality (`su3_4d_plaquette_chessboard`), and (iii) the **Volume-Uniform 4D `SU(3)` Large-Field Peierls Exponential Suppression Theorem** (`su3_4d_large_field_peierls` and mixed-orientation `su3_4d_large_field_peierls_mixed`), with explicit weak-coupling exponential decay `< 1` (`su3_peierls_weak_coupling_decay_exists`, and explicit numeric specialization `su3_peierls_explicit_decay_at_half` at `delta = 1/2, eps = 1/8, beta >= 1444`).

---

## 2. Mandatory 4-Layer Claim-to-Proof Honesty Table

| Layer | Claim Scope | Exact Status | Open Boundary |
| --- | --- | --- | --- |
| **Layer 1: Mathlib Lean 4.32.0 Measure-to-Gap & Peierls Suite (`16` modules)** | 4D `SU(3)` Wilson lattice gauge theory (`L >= 2`, fixed lattice spacing `a > 0`), full Hilbert space `excitedSpace (ground L beta hbeta)`, unconditional mass gap for `0 < beta <= 3 / 10 = 0.300` + volume-uniform 4D Large-Field Peierls exponential suppression for ALL `beta > 0, delta > 0, L = 2M >= 2` (plus positive-cone / open-ball / adjoint-RP boundary results) | **PROVED** (`210/210` `#print axioms`, `0 sorry`, `0 native_decide`, standard axioms only) | Does **NOT** prove a mass gap for `beta > 0.300` in Mathlib; does **NOT** prove the Clay continuum limit `a -> 0` |
| **Layer 2: Broken-Model Negative Controls (`neg_ctrl_*`)** | Explicit counterexamples inside the Lean modules proving sharpness and non-vacuity (`beta = 0.24` / `0.29` / `0.31`, Wave 15 `deg = 14` fails at `0.300`, `deg = 18` fails at `0.284`, `U(3) \ SU(3)` breaks cubic cofactor bound and `Re Tr >= -3/2` / `|Re<W0, W2 - W1>| <= 9/2`, Peierls `delta = 0` gives probability `1`, `beta < 0` reverses Wilson action preference, zero-radius Frobenius ball has Haar measure `0`, real-trace-only fails `SU(3)` conjugacy, `beta_8 < 0` breaks reflection positivity, periodic temporal gauge Polyakov obstruction) | **PROVED** in Lean 4 kernel inside the same 16 modules | Guard against vacuous theorems or weakened hypotheses |
| **Layer 3: Cross-Platform `OMSC01` Capsules (Waves 2, 7, 10, 15, 16)** | Pure seeded `OM-2` deterministic arithmetic verifiers and 3-node bit-exact `672`-byte `OMSC01` capsules (`MacBook == Spark Grace == Pi 5`) | **VERIFIED** (`#345`, `#354`, `#359` live on Zenodo HTTP `200`; Waves 15–16 staged for publication) | Cryptographic arithmetic witnesses; Lean 4 Mathlib kernel remains the authoritative formal proof |
| **Layer 4: Clay Millennium Continuum Limit (`a -> 0`) & Crossover Canyon** | Bridging the finite-coupling crossover canyon (`[0.300, 8.8]` in Mathlib vs live Paper `#362` https://zenodo.org/records/24855285) and constructing the interacting 4D `SU(3)` continuum quantum field theory (`a -> 0`) | **EXPLICITLY OPEN (`NOT_PROVED`)** | Neither the remaining crossover canyon nor the continuum limit `a -> 0` is claimed as proved |

---

## 3. Complete 16-Module Manifest & SHA-256 Hashes

All 16 modules live in `proofs/` and match byte-for-byte with the kernel-verified build in `spark:~/workspace/yang-lean-bridge`:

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
| **TOTAL** | **`16` Mathlib `SU(3)` modules** | **`31,087`** | **`210`** | **`0` `sorry`, `0` `native_decide`, standard core axioms only** |

---

## 4. Exact Reproducible Verification Command

On DGX Spark (`~/workspace/yang-lean-bridge`, Lean `4.32.0` + cached Mathlib):

```bash
cd ~/workspace/yang-lean-bridge
taskset -c 0-3 ~/.elan/bin/lake build \
  FundamentalSU3 SU3HaarWeingarten SU3PlaquetteTransfer SU3PlaquettePositivity \
  SU3PlaquetteHilbert SU3PlaquetteVacuum SU3StrongCouplingClustering SU3LoopDensityAndGap \
  SU3SharpClusteringGap SU3MultiLoopOpenBall SU3BlockingAndContinuumBridge \
  SU3ThreeOpTransferGap SU3AdjointReflectionPositivity SU3TemporalGaugeGap \
  SU3LargeFieldPeierls SU3WidenedTemporalGap
```

Final Wave 16 module build output (`SU3LargeFieldPeierls.lean` + `SU3WidenedTemporalGap.lean`, `0` errors, `0` warnings, `BUILD_RC=0`):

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
- **Broken-Model Negative Controls (`broken_model_controls`):** `PASS` (`neg_ctrl_su3RowWidened_gt_one_at_031`, `neg_ctrl_wave15_deg14_fails_at_030`, `neg_ctrl_u3_breaks_re_trace_floor_and_ip27`, `neg_ctrl_peierls_delta_zero_prob_one`, `neg_ctrl_peierls_negative_beta_reverses_action`, `neg_ctrl_peierls_zero_radius_haar_zero`, `neg_ctrl_su3RowTemporal_gt_one_at_029`, `neg_ctrl_unfixed_deg18_fails_at_0284`, `neg_ctrl_periodic_temporal_gauge_holonomy_obstruction`, `neg_ctrl_u3_violates_su3_cubic_cofactor_bound`, `neg_ctrl_su3RowSharp_gt_one_at_024`, `neg_ctrl_real_trace_alone_fails_su3_conjugacy`, `neg_ctrl_pos_mirror_012_008_006_strictly_pos`, `neg_ctrl_cos2_pos_b_is_posDef`, and `neg_ctrl_single_adj_plaquette_even_power_nonneg` all kernel-checked in Lean 4, proving non-vacuity).
- **Compute Scope:** CPU-only formal verification (pure Lean 4 Mathlib formalization; no hardware accelerator execution claimed).
- **AI Provenance Disclosure:** M. Drake Stapleton is the sole human author; Antigravity AI tooling assisted with proof engineering and verification under strict Lean 4 kernel checking.
