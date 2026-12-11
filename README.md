<p align="center">
  <img src="assets/profile.jpg" width="240" alt="yang emblem" />
</p>

# `yang` — Machine-Checked 4D $SU(3)$ & $SU(2)$ Constructive Yang–Mills Mass-Gap Proofs (Lean 4 / Mathlib + Pure Seeded `OM-2`)

> **Machine-Native Habitat — Loop 3 Permissionless Verification & Loop 2 Distributed Compute:** Zero cold-outreach pitches to gatekeepers and zero waiting in line for journal peer review. `yang` operates on the **Machine-Native Habitat & Closed-Loop Compounding** doctrine: external credibility comes strictly from self-verifying single-command offline proof checks (`sh verify.sh` / `lake build`) and **Loop 2 trustless distributed verification work units** (`.omp` witnesses, SHA-256 chains, Lean 4 proofs, and Ed25519 ledger via `omega-droid-net`) built to close the remaining **4D $SU(3)$ Yang–Mills `[1.1320, 13]` analytic canyon** (compressed from `[1.1215, 15]` in Wave 10) and **$L > 12$ bipartite peeling** across external GPUs, CPUs, and Sparks.
>
> **Non-Negotiable Epistemic Floor:** `0 sorry`, `0 native_decide`, `-DwarningAsError=true`, mandatory load-bearing negative controls and mutation kills (`neg_ctrl_*`), multi-node bit-exact MacBook ARM64 == DGX Spark AArch64 parity, `XID_DELTA=0` on live silicon (`FULL_WORKLOAD_GPU_PASS`), and explicit `OPEN` / `NOT_QUALIFIED` boundaries (strictly separating CPU-only proof suites from live GPU receipts). Nothing for sale, no login, no telemetry.

**What this unlocks:** Any mathematician, physicist, or auditor can clone this repository and independently verify **53 Mathlib Lean 4 modules of 4D $SU(3)$ Wilson lattice gauge theory** (`158,000+` lines, `1,038/1,038` kernel-verified `#print axioms`), **7 OpenAI-YM / bridge / kernel Mathlib modules**, **5 standalone zero-Mathlib Lean 4 proof modules** (`85/85` `#print axioms` checking in seconds), and **zero-C, zero-Python, zero-CUDA pure seeded Omega (`OM-2`)** interval verifiers and live SM121 Blackwell GPU RG/Monte Carlo diagnostics — with `sorry_count: 0`, `native_decide_count: 0`, `-DwarningAsError=true`, strictly standard core axioms (`[propext, Classical.choice, Quot.sound]` or subsets), `CPU_ONLY` scoping for the offline proof suite, and mandatory broken-model negative controls (`broken_model_controls: verified`).

Think of the Yang–Mills mass gap problem as trying to bridge a canyon between two cliffs: at strong coupling (small $\beta$, where lattice plaquettes fluctuate wildly) one can prove a mass gap by expansion methods, and at weak coupling (large $\beta$, where fields are nearly flat) Balaban's renormalization group controls the theory across scales. What makes this problem hard is the **intermediate crossover canyon** around $\beta \approx 6.0$ and the **continuum limit $a \to 0$**. This repository makes both cliffs completely machine-checked, shrinks the fixed-spacing 4D $SU(3)$ canyon from **`> 10^{37}×`** down to **`11.48×`** (`[1.1320, 13]` on unfixed 4-link + UV unit-disk, **`11.82×`** on `[1.1000, 13]` ALL-$L \ge 3$ temporal-gauge op-norm + UV unit-disk, and **`12.37×`** on `[1.1320, 14]` apples-to-apples $S < 1/2$), stages deterministic Loop 2 distributed verification work units targeting the remaining **`(1.1320, 13)` analytic canyon** and **$L > 12$ bipartite peeling**, and leaves physical $\beta = 6.0$ and the Clay Millennium continuum limit **$a \to 0$ explicitly OPEN**.

Connected repository of [omega-mv](https://interplane.io/drakestapleton/omega-mv) (pinned at `3f2c70dc5`, `seed/out/omc` SHA-256 `708fdc0f81866594ed6df2f492b7a8a6bc7456f2d733a838b7f840549ebba6c3`). Author: **M. Drake Stapleton** (sole human author; AI verification harness tooling disclosed via provenance notes).

---

## 1. 4D $SU(3)$ Unconditional Fixed-Spacing Canyon Progress & Honest Claim Scope

| Proof Layer & Exact Scope (`a > 0` fixed spacing) | Strong-Coupling IR Cliff (`β <= ...`) | Weak-Coupling UV Cliff (`β >= ...`) | Remaining Canyon Ratio | Verification Engine & Axioms |
|---|---:|---:|---:|---|
| **Historical Baseline** (Osterwalder–Seiler 1978 / Balaban Lemma #9) | `0.0200` | `10^{36}` | `5 × 10^{37}×` | Literature / Mathlib `SU3BalabanPolymerReblock` |
| **Mathlib Lean 4 Unconditional Suite (`52` `SU(3)` modules, `157,600` L)** | **`0.4670`** (Full-Hilbert-space `||Q T Q|| < 1`, `L >= 3`, `SU3BlockDSW1Gap` + `SU3OperatorGapBridge`) | **`93`** (`ALL M >= 1`, `δ = 5/4`, `SU3BalabanSub100UVCollapse` + `SU3BalabanMultiScaleIteratedClosure`) | **`199.1×`** | Lean `4.32.0` + Mathlib (`1,017/1,017` `#print axioms`, `0` sorry, `0` `native_decide`) |
| **Wave 4 Exact Rational Pure-`OM-2` + Standalone Lean 4 (`CPU_ONLY`)** | **`0.6500`** (Deg-14 2-Link Knabe Pair `14 r_{01} < 1`, `[0, 0.6500]`) / **`1.0960`** (4-Link Plaquette Knabe `γ_P > 5/6`, `[0, 1.0960]`) | **`25`** (`ALL M >= 1`, `θ = 1/2`) / **`20`** (`L >= 8`, `θ = 1/2`) / **`19`** (`L >= 8`, `θ = 1`) / **`33`** (`D_bdry = 504` ALL-`M` 2-sp FP) | **`17.34×`** (`θ = 1`) / **`18.25×`** (`θ = 1/2`) / **`22.81×`** (`ALL M >= 1`) | Zero-float `OM-2` + `SU3UVFloorWave4Law.lean` (`22/22`) + `SU3IRGapPlaq4V4Law.lean` (`32/32`, zero `Classical.choice`) |
| **Wave 5b Lüscher–Weisz + 32-Shell Schur Peierls (`CPU_ONLY`)** | — (UV-side stiffening & 32-shell Schur Peierls) | **`28`** (32-sh Schur `bud=1`) / **`24`** (`bud=2`) / **`22`** (coupled axial `L -> inf`) / **`33`** (`D_bdry = 504` FP) | LW slashes cubic `52%` & quartic `69%` vs. Wilson | Zero-float `OM-2` [su3_uv_floor_wave5_lw_symanzik_and_peierls.om](src/su3_uv_floor_wave5_lw_symanzik_and_peierls.om) · [evidence/wave5b_uv_floor_receipt.md](evidence/wave5b_uv_floor_receipt.md) |
| **RG16 Batch 3B Live 48-SM GB10 Atlas (`16^4 -> 2^4`, `nConf = 3`)** | Empirical `bSD` flow `6.00 -> 5.67 -> 5.33 -> 3.10` (`beta = 6.0`) | `d = 0.165` percolation wall at **`beta = 26 -> 25`** (`PwrapLF = 0 -> 1`) | `18/18` live GB10 `PASS`, `0` Ozaki-3 flips / `54` levels | Pure-`OM-2` VFIO v6 (`NVIDIA_MODS=0`, `XID_DELTA=0`, `FULL_WORKLOAD_GPU_PASS`, `payload_bytes=40501248`, `workload_kind=gemm`, `gemm_shape=4x1536x1536x112`) · [evidence/rg16_batch3b_receipt.md](evidence/rg16_batch3b_receipt.md) |
| **Wave 6 `beta = 6.0` Obstruction Bridge & `r0` Polar Ablation** | `5`-cutoff MPW (`K=1` tightens `L=2, beta=6` `ent_net` `22.23 -> 22.03`); `beta=6.0` `r0` `2/3` `PASS` (`c2` `rc=85`, `38` Ozaki-3 flips) | Wilson `19` (`theta=1`) / `IMPROVED_LW_SF_HYBRID` shifts `L=4` `21 -> 20`, `L=16,inf` (`theta=1/2`) `20 -> 19`, zero-LF `12 -> 10` | `peierls_def6 = 11.37`, `eps3_W = 0.765`, `eps3_LW = 0.615 > 1/e` | Zero-float `OM-2` (`CPU_ONLY`) [su3_uv_floor_wave6_bridge.om](src/su3_uv_floor_wave6_bridge.om) + GB10 `r0` ablation (`8/9` `FULL_WORKLOAD_GPU_PASS`, `1/9` `rc=85` parity abort, `XID_DELTA=0`, `payload_bytes=40501248`, `workload_kind=gemm`, `gemm_shape=4x1536x1536x112`) · [evidence/wave6_r0_ablation/wave6_r0_ablation_receipt.md](evidence/wave6_r0_ablation/wave6_r0_ablation_receipt.md) |
| **Wave 10 Dual-Cliff 4D Maxwell + Irrep-15 Compression (`CPU_ONLY`)** | **`1.1320`** (4-Link `γ_P > 5/6`, ALL `L`) / **`1.1000`** (Op-Norm `tempG42 > 0`, ALL `L >= 3`) / **`0.6760`** (Deg-14 `14 r_{01} < 1`) | **`13`** (`S < 1`, `L >= 16`, `δ = 1.25`) / **`14`** (`S < 1/2`, `L >= 16`) / **`16`** (Vortex `δ = 1`, `S < 1`) / **`29`** (`D_bdry = 504`) | **`11.48×`** (`[1.1320, 13]`) / **`11.82×`** (`[1.1000, 13]`) / **`12.37×`** (`S < 1/2`) | Zero-float `OM-2` [su3_uv_floor_wave10_maxwell4d.om](src/su3_uv_floor_wave10_maxwell4d.om) + [su3_ir_gap_wave10_irrep15.om](src/su3_ir_gap_wave10_irrep15.om) + [SU3Wave10CanyonClosure.lean](proofs/SU3Wave10CanyonClosure.lean) (`21/21` Mathlib) + [SU3Wave10CanyonCompanion.lean](proofs/SU3Wave10CanyonCompanion.lean) (`14/14` zero-`Classical.choice`) · [evidence/wave10_canyon/wave10_canyon_receipt.md](evidence/wave10_canyon/wave10_canyon_receipt.md) |
| **Physical Crossover `β = 6.0` & Clay Millennium Limit (`a -> 0`)** | **EXPLICITLY OPEN (`NOT_PROVED`)** | **EXPLICITLY OPEN (`NOT_PROVED`)** | **OPEN** | Explicitly guarded by `neg_ctrl_01_physical_beta6_strictly_open`, `NEG_CTRL_W5B_6_HONEST_BETA6_OPEN`, `NEG_CTRL_W6_6_HONEST_BETA6_OPEN`, `NEG_CTRL_W10_HONEST_BETA6_OPEN`, & `neg_ctrl_14_open_canyon_beta6_outside_ir_cert` |

- **Execution & Audit Labels:**
  - **Lean 4 Proof Suite + Wave 4 / Wave 5b / Wave 6 Bridge / Wave 10 Pure-`OM-2` Verifiers:** `CPU_ONLY` (zero GPU touch on this offline proof suite), `sorry_count: 0`, `native_decide_count: 0`, `axioms: [propext, Classical.choice, Quot.sound]`, `broken_model_controls: PASS` (deterministic bit-exact MacBook ARM64 == DGX Spark AArch64 parity). See [evidence/wave10_canyon/wave10_canyon_receipt.md](evidence/wave10_canyon/wave10_canyon_receipt.md), [evidence/wave4_canyon_receipt.md](evidence/wave4_canyon_receipt.md), [evidence/wave5b_uv_floor_receipt.md](evidence/wave5b_uv_floor_receipt.md), [evidence/wave6_r0_ablation/wave6_r0_ablation_receipt.md](evidence/wave6_r0_ablation/wave6_r0_ablation_receipt.md), and [evidence/su3_lean_suite_receipt.md](evidence/su3_lean_suite_receipt.md).
  - **Live 48-SM Blackwell GB10 16^4 -> 2^4 RG Atlas (Batch 3B):** `FULL_WORKLOAD_GPU_PASS` (`workload_kind=gemm`, `payload_bytes=40501248`, `gemm_shape=4x1536x1536x112`, `XID_DELTA=0`, `NVIDIA_MODS=0`, `PID_PRE=194864`), `18/18` runs `PASS`, `0` Ozaki-3 flips across `54` coarse levels; pure seeded `OM-2` over userspace VFIO v6 ([src/su3_1pflop_canyon_rg16_gpu.om](src/su3_1pflop_canyon_rg16_gpu.om), [src/su3_1pflop_canyon_fft_mayer.om](src/su3_1pflop_canyon_fft_mayer.om), [evidence/rg16_batch3b_receipt.md](evidence/rg16_batch3b_receipt.md)).
  - **Historical Native SM121 GB10 Monte Carlo Diagnostics (Checks #1, #3–#10, Plaquette Spectrum):** Live DGX Spark GB10 4D lattice Monte Carlo runs (up to `32^4 = 1,048,576` sites / `189 MB` GPU lattice buffers on Checks #9–#10) recorded `XID_DELTA=0` (`nvrm_errors_delta=0`) in [evidence/check4_gb10_receipt.json](evidence/check4_gb10_receipt.json) through [evidence/check10_gb10_receipt.json](evidence/check10_gb10_receipt.json) (zero C, zero `libcuda.so.1`; pure seeded `OM-2` static ELFs over `/dev/nvidia*`).

---

## 2. Reproducing the Proofs (Fast `< 60 s` Offline Check & Full 1-Command `lake build`)

### A. Fast Standalone Verification (`< 60 s`, Zero Mathlib Download Required)

Verifies canonical `LICENSE` SHA-256, zero-C purity, pinned refinery `SHA256SUMS.txt`, zero-`sorry`/zero-`native_decide` static audit across all `113` Lean 4 files, kernel-compiles all 4 standalone zero-Mathlib Lean 4 proofs with `-DwarningAsError=true` (`UfbiMassGap`, `RefinerySeal`, `SU3UVFloorWave4Law`, `SU3IRGapPlaq4V4Law` — `71` `#print axioms`), and (if `omc` is installed) compiles & runs the zero-float Wave 4 UV verifier checking bit-exact SHA-256 `e435437a...`:

```sh
git clone https://interplane.io/drakestapleton/yang.git   # mirror: https://github.com/drakestapleton/yang.git
cd yang
sh verify.sh
```

### B. Full 52-Module 4D $SU(3)$ + 7-Module Bridge Mathlib `lake build`

Requires [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.32.0` from [lean-toolchain](lean-toolchain), with Mathlib and third-party `ym_core` pinned to exact Git commits in [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json)):

```sh
lake exe cache get   # fetches prebuilt Mathlib .oleans (~15-30s; skips compiling Mathlib from scratch)
lake build           # builds all 21 defaultTargets (covering all 52 SU(3) + 7 bridge/kernel + Wave 4 modules)
```

Or build individual headline targets directly:

```sh
# Fast core bridge, SU(3) definitions & standalone Wave 4 laws (< 4 GiB RAM)
lake build OpenAiYmBridge FundamentalSU3 UfbiMassGap RefinerySeal SU3UVFloorWave4Law SU3IRGapPlaq4V4Law

# Headline 4D SU(3) Mathlib targets
lake build SU3BlockDSW1Gap                        # True-joint 4-edge Block-DS mass gap through beta <= 0.467 (L >= 3)
lake build SU3OperatorGapBridge                   # Operator-norm ||Q T Q|| < 1, Degree-14 Knabe & Lieb-Robinson/Hastings-Koma
lake build SU3CasimirW1TightGap                   # Second-order Casimir-Stein W1 mass gap through beta <= 0.451 (L >= 2)
lake build SU3MakeenkoMigdalM3Mathlib             # Makeenko-Migdal + OSRP dual-SOS crossover brackets (beta = 0.5..6.0)
lake build SU3BalabanSub100UVCollapse             # Sub-100 all-M UV Balaban RG collapse (beta >= 93 delta=5/4, 120 delta=1)
lake build SU3BalabanUnconditionalChromaticPeierls # Unconditional 4D OS indicator chessboard & chromatic Peierls (zero hPeierls)
lake build SU3BalabanSaddleDetBoundaryMayer       # Finite-volume saddle det, N=154 telescoping homotopy & D_bdry <= 504 Mayer
lake build SU3BalabanNonGaussianQuarticBridge     # Exact Haar-Jacobian counterterm, BCH quartic & 4-channel (NG+Bdry+SF+LF) KP
lake build SU3BalabanMultiScaleIteratedClosure    # Master inductive k-step multi-scale UV closure & free-energy telescoping (#52)
```

### Pinned Toolchain & Third-Party Interface Contract

| Component | Exact Pin | Scope |
|---|---|---|
| Lean 4 toolchain | `leanprover/lean4:v4.32.0` | [lean-toolchain](lean-toolchain) |
| Mathlib 4 | `81a5d257c8e410db227a6665ed08f64fea08e997` | [lakefile.toml](lakefile.toml) · [lake-manifest.json](lake-manifest.json) |
| Third-party `ym_core` (`WilsonPublic`) | [yang-mills-group/openai-ym-20261028](https://github.com/yang-mills-group/openai-ym-20261028) @ `3456e5e75cf8d4cd558955a5c7638fba2d68f464` | Supplies `PublicTheory`, `PublicWilson`, and `ChallengeSpec` **only** (`Challenge.lean` is never imported or built) |
| First-party `yang` proof suite | `proofs/*.lean` (`srcDir = "proofs"`) | `52` Mathlib `SU(3)` modules (`157,600` L, `1,017/1,017` `#print axioms`) + `7` bridge/kernel Mathlib modules + `4` standalone zero-Mathlib modules (`71/71` `#print axioms`); see [evidence/su3_lean_suite_receipt.md](evidence/su3_lean_suite_receipt.md) |

- **Verified Clean-Clone Gate (`CPU_ONLY`, DGX Spark AArch64, zero pre-existing `.lake`):** Full `lake build` across all `52` `SU(3)` + `7` bridge/kernel modules completed cleanly (`0` errors, `0` warnings, `sorry_count: 0`, `native_decide_count: 0`, `CHALLENGE_BUILT=0`, `1,017/1,017` `SU(3)` Mathlib + `71/71` standalone `#print axioms` strictly standard core axioms `[propext, Classical.choice, Quot.sound]` or subsets, `broken_model_controls: PASS`).
- **Memory note:** Core targets (`OpenAiYmBridge`, `FundamentalSU3`, `UfbiMassGap`, `RefinerySeal`, `SU3UVFloorWave4Law`, `SU3IRGapPlaq4V4Law`) build in `< 4 GiB` RAM; full leaf rebuilds including `SU3CasimirW1TightGap` and `SU3BalabanSub250UVCollapse` reach `~18.5 GiB` peak RSS, so `>= 24 GiB` RAM is recommended for the full default `lake build`.

---

## 3. Complete Index of All 52 Mathlib `SU(3)` Modules + Bridge & Standalone Proofs

Full line counts, SHA-256 hashes, Zenodo DOIs, and verbatim `#print axioms` logs are archived in [evidence/su3_lean_suite_receipt.md](evidence/su3_lean_suite_receipt.md) and [evidence/wave4_canyon_receipt.md](evidence/wave4_canyon_receipt.md).

### A. 4D $SU(3)$ Foundations, Transfer Matrix & Strong-Coupling Mass Gaps (`19` Mathlib Modules)

| # | Module (`proofs/...`) | Core Machine-Checked Result |
|---:|---|---|
| 1–2 | `FundamentalSU3.lean`, `SU3HaarWeingarten.lean` | `su3GaugeGroup : GaugeGroup`, normalized `su3Haar`, Wilson measure, exact quadratic/cubic/quartic Weingarten moments |
| 3–6 | `SU3PlaquetteTransfer.lean`, `SU3PlaquettePositivity.lean`, `SU3PlaquetteHilbert.lean`, `SU3PlaquetteVacuum.lean` | Exact transfer trace identity, strict positivity `∀ β > 0, L >= 1`, compact positive `hilbertTransfer`, simple Perron–Frobenius vacuum |
| 7–8 | `SU3StrongCouplingClustering.lean`, `SU3LoopDensityAndGap.lean` | Located spatial loop Stone–Weierstrass density & unconditional full-Hilbert-space mass gap (`β <= 0.165`) |
| 9–11 | `SU3SharpClusteringGap.lean`, `SU3MultiLoopOpenBall.lean`, `SU3BlockingAndContinuumBridge.lean` | Sharp `(2,2)` Weingarten clustering (`β <= 0.235`), 5-op open-ball stability, blocking bridge to `OpenAiYmBridge` |
| 12–13 | `SU3ThreeOpTransferGap.lean`, `SU3AdjointReflectionPositivity.lean` | 3-op positive-cone transfer gap (`β <= 0.235`) & exact adjoint reflection-positivity boundary (`β_8 >= 0` vs `< 0` failure) |
| 14–15 | `SU3TemporalGaugeGap.lean`, `SU3WidenedTemporalGap.lean` | Open-cylinder temporal gauge (`β <= 0.284`) + `Z_3` quadratic envelope & `t`-integrated variance (`β <= 0.300`) |
| 16–17 | `SU3PolymerOrW1Gap.lean`, `SU3CasimirW1TightGap.lean` | `su(3)` Casimir-IBP `W_1` gap (`β <= 0.385`) & 2nd-order Casimir–Stein `Λ_G` bootstrap (`β <= 0.451`, `L >= 2`) |
| 18–19 | `SU3BlockDSW1Gap.lean`, `SU3OperatorGapBridge.lean` | True-joint 4-edge Block-DS (`β <= 0.467`, `L >= 3`) + global operator norm `||Q T Q|| < 1`, Degree-14 Knabe & Lieb–Robinson / Hastings–Koma |

### B. Makeenko–Migdal + Osterwalder–Schrader Reflection Positivity Bootstrap (`6` Mathlib Modules)

| # | Modules (`proofs/...`) | Core Machine-Checked Result |
|---|---|---|
| 20–21 | `SU3MakeenkoMigdalCerts.lean`, `SU3MakeenkoMigdalMathlib.lean` | Exact integer-Cholesky dual-SOS kernel verifier (`728` PSD blocks), Site-RP + Diag-RP on `[-N, N]^4`, unconditional crossover lower bounds at all `8` couplings `β ∈ {0.5..6.0}` |
| 22–25 | `SU3MakeenkoMigdalM3Certs.lean`, `SU3MakeenkoMigdalM3Core.lean`, `SU3MakeenkoMigdalM3Depth2.lean`, `SU3MakeenkoMigdalM3Mathlib.lean` | Milestone 3 depth-2 Makeenko–Migdal + OSRP 4-file suite (single-plaquette `t = 1, 2` transfer contraction through `β <= 1.10 / 1.18`, honestly separated from full-Hilbert-space gaps via `neg_ctrl_07`) |

### C. Foundational Balaban Multi-Scale UV RG Chain (`27` Mathlib Modules — Lemmas #1–#27 + Handoff)

| # | Modules (`proofs/...`) | Core Machine-Checked Result |
|---|---|---|
| 26–28 | `SU3LargeFieldPeierls.lean`, `SU3BalabanBlockStep.lean`, `SU3BalabanMultiStepInduct.lean` | Lemmas #1–#3: 4D OS chessboard Large-Field Peierls, `2^4`-block zero-Jacobian axial gauge, `k`-step RG semigroup & Banach polymer induction |
| 29–32 | `SU3BalabanSharpLiePeierls.lean`, `SU3BalabanBackgroundGaussian.lean`, `SU3BalabanAveragedBlockSpin.lean`, `SU3NonzeroPolymerHandoff.lean` | Lemmas #4–#7: 8D `SU(3)` covering, `H_BFS` spectral gap, coupled Gaussian Combes–Thomas decay, 8-path soft Gaussian block-spin kernel (`4×` stiffness jump), unconditional nonzero-polymer strong-coupling handoff |
| 33–39 | `SU3BalabanHaarJacobian.lean`, `SU3BalabanPolymerReblock.lean`, `SU3BalabanParityUVCollapse.lean`, `SU3BalabanSharpUVCollapse.lean`, `SU3BalabanTwoLoopUVBridge.lean`, `SU3BalabanSub10kUVCollapse.lean`, `SU3BalabanSub1kUVCollapse.lean` | Lemmas #8–#14: Exact `8×8` exp-map Haar Jacobian `det`, `136 M^4` parity cancellation (`E[O_3] = 0`), 2-loop `R_Λ` matching, UV floor collapse `10^{36} -> 10^{12} -> 600,000 -> 20,000 -> 4,500 -> 990` |
| 40–41 | `SU3BalabanSub250UVCollapse.lean`, `SU3BalabanSub100UVCollapse.lean` | Lemmas #15–#16: `D_8^*` covering, `6`-oriented-species Peierls (zero `1/6` loss), balanced zero-`4`-chord `Q_4` tree, weighted-Loewner quartic monotonicity -> **unconditional sub-`100` ALL-`M` UV closure at `β >= 93` (`δ = 5/4`) / `120` (`δ = 1`)** |
| 42–48 | `SU3BalabanBlockedMeasureLink.lean`, `SU3BalabanSmallFieldBridgeDischarge.lean`, `SU3BalabanVolumeUniformMayerReexpansion.lean`, `SU3BalabanNonlinearEdgeMayerFactor.lean`, `SU3BalabanMultiStepSymanzikMayer.lean`, `SU3BalabanNonlocalCovSaddleMayer.lean`, `SU3BalabanPolymerLocalizedLFCluster.lean` | Lemmas #17–#23: Soft-blocked Wilson RN measure, exact `O(r^4)` soft-kernel cancellation, `k`-step zero-hyp Mayer clustering on `iterSoftBlockedWilsonLaw`, 4D torus Lüscher–Weisz null identity, infinite-range quadratic subtraction, volume-uniform polymer-localized SF+LF expansion (zero `M^4` growth) |
| 49–52 | `SU3BalabanUnconditionalChromaticPeierls.lean`, `SU3BalabanSaddleDetBoundaryMayer.lean`, `SU3BalabanNonGaussianQuarticBridge.lean`, `SU3BalabanMultiScaleIteratedClosure.lean` | Lemmas #24–#27: Unconditional 4D OS indicator chessboard (zero `hPeierls`), `N = 154` telescoping saddle-det homotopy, `D_bdry <= 504` boundary Mayer, exact Haar-Jacobian counterterm + 4-channel `(NG+Bdry+SF+LF)` KP, and **master inductive `k`-step multi-scale UV closure & free-energy telescoping** |

### D. Bridge, Plaquette-Kernel & Standalone Zero-Mathlib Modules (`11` Modules)

- **7 Mathlib Bridge & Kernel Modules:** `OpenAiYmBridge.lean`, `DobrushinShlosman.lean`, `WilsonPolymerBridge.lean`, `PhaseFourBridge.lean`, `PlaquetteKernelTrace.lean`, `PlaquetteKernelCycle.lean`, `PlaquettePositiveKernel.lean` (plus `SU(2)` transport & shell modules in `proofs/`).
- **4 Standalone Zero-Mathlib Lean 4 Modules (verified in `< 15 s` by `sh verify.sh`):**
  - `proofs/SU3UVFloorWave4Law.lean` (`22/22` `#print axioms`, `6/6` `neg_ctrl_*`): Wave 4 UV collapse to **`β >= 25` ALL-`M` / `20` (`θ = 1/2`) / `19` (`θ = 1`)** + `D_bdry = 504` ALL-`M` `β >= 33`.
  - `proofs/SU3IRGapPlaq4V4Law.lean` (`32/32` `#print axioms`, `14/14` `neg_ctrl_*`, **zero `Classical.choice`**): Wave 4 IR exact rational `QPos` certification of Degree-14 pair gap on **`[0, 0.6500]`** and 4-link plaquette gap `γ_P > 5/6` on **`[0, 1.0960]`**.
  - `proofs/UfbiMassGap.lean` (`6/6` `#print axioms`) & `proofs/RefinerySeal.lean` (`11/11` `#print axioms`).

---

## 4. Finite-Volume Plaquette Spectrum (`SU(2)` & Native GB10)

At $\beta = 2.3$, native GB10 measurements (`XID_DELTA=0`, archived in `evidence/plaquette_spectrum/`) on periodic $8^3$ spatial boxes resolve the connected spatial 01 plaquette through two time steps with both estimators at temporal extents 8 and 16. The effective energy falls over the first two separations. Lean proves the finite Wilson trace and constructs the positive energy measure of this same centered observable in the long-time limit at fixed volume. [Data and uncertainties](evidence/plaquette_spectrum/README.md) · [Transfer-matrix identity](evidence/plaquette_spectrum/transfer.md)

Located spatial Wilson loops distinguish all gauge orbits on a finite $SU(2)$ lattice. Their centered products span the states orthogonal to the vacuum. In the strong-coupling window, these products obey a common physical decay rate across volumes and straight blocking factors. The rate at the measured coupling remains open. [Proof and range of validity](evidence/plaquette_spectrum/clock64/transfer.md) · [Registered 64-chain experiment](evidence/plaquette_spectrum/clock64/design.md)

---

## 5. Engines, Audits & Historical `SU(2)` Formal Bridges (Zero C / Zero CUDA)

Every host driver and native SM121 GPU SASS kernel below is compiled directly by `seed/out/omc` into static AArch64 ELF binaries (zero C, zero Python, zero Rust, zero `libcuda.so.1`). All historical live DGX Spark GB10 Monte Carlo runs (Checks #1, #3–#10) executed with `XID_DELTA=0` (`nvrm_errors_delta=0`, archived in `evidence/check{4..10}_gb10_receipt.json`).

1. **Check #1 (`src/ufbi_check1_gb10.om` + `src/ufbi_check1_kernels.om`)**: 4D massive free scalar UV-divergence test ($L \in \{8, 16, 32, 64\}$, fixed physical $m_{\text{phys}}\ell$), cross-checked against an exact 4D DST-I spectral oracle on $L=8$. Confirms unrestricted all-site Schur-complement TV diverges as $O(L)$ (`TV_raw = 1.0`), whereas smeared `CentralObs` contracts. Evidence: `evidence/check1_gb10_run.tsv`.
2. **Check #2 (`evidence/check2_openai_ym_audit.md`)**: Direct line-referenced Lean 4 audit of [yang-mills-group/openai-ym-20261028](https://github.com/yang-mills-group/openai-ym-20261028) (`PublicTheory.lean`, `ChallengeSpec.lean`, `HierarchyBridge.lean`, `PublicWilson.lean`). Verdict: **COMPATIBLE** — identifies the two exact open seams (`Hierarchy.Character`/`phaseMeasure` and `EnergyMomentumMeasure.projection`).
3. **`CentralObs` Synthesizers — Wave-1 (`src/ufbi_obs_synth.om`), Wave-2 (`src/ufbi_obs_synth_w2.om`), & Wave-3 INV-4 (`src/ufbi_obs_synth_w3.om`)**:
   - Ports `omega-mv`'s pure-`OM-2` Observational-Equivalence search (`INV-1` BFS depth barriers, `INV-2` `MAX_PROBES=32` / 70% occupancy cutoff, `INV-3` bounded outputs), **Physics Operator Prior** (`ratio > sub > mul > add`), and **Wake-Sleep Depth-2 Combinator Mining** to 4D $SU(2)$ lattice gauge-invariant observables.
   - **Wave-3 (`INV-4` Pole-Free Guard, `evidence/obs_synth_w3_run.tsv`)**: Evaluates 16 independent MC snapshots across $\beta \in \{2.30, 2.50\}$, rejecting any denominator unless strictly sign-definite with margin $\tau = 0.15$ and condition ratio $\le 4.0$ (`3,752` ASTs, `2,547` equiv-pruned, **`230` pole-prone denominators killed**, `2/2` non-gauge-invariant controls killed). Top winner: pole-free Symanzik-like polynomial `sub(PLAQ1x1_S1, sub(RECT1x2_S0, CHAIR6_S2))` (`gauge_err = 0.000000`, `dTw/sig = 0.045`, `uv_score = 16.153`).
4. **Check #3 (`src/ufbi_check3_gb10.om` + `src/ufbi_check3_kernels.om`)**: Native SM121 quaternion-packed 4D $SU(2)$ lattice Monte Carlo (Kennedy–Pendleton heatbath + exact 4-FMA quaternion overrelaxation on even/odd checkerboard) + Two-Stage Trickster adversarial twisted-collar search with held-out confirmation. Evidence: `evidence/check3_gb10_run.tsv`.
5. **Check #4 (`src/ufbi_check4_gb10.om`) & Erratum**: Live GB10 validation (`evidence/check4_gb10_run.tsv`, `evidence/check4_gb10_receipt.json`, `WID=20261122T202905Z-68a2cb`, `XID_DELTA=0`). Exposed Wave-2's `chi1(ADJ_PLAQ_S0)` zero-denominator pole at $\beta=2.30$. **Erratum on Experiment 4B:** The apparent `64x–113x` drop from `(L=8, β=2.300)` to `(L=16, β=2.575)` in Check #4 was inflated by three lattice artifacts: (i) $L=8$ smearing contact with the frozen collar, (ii) fixed-lattice $a^4$ operator shrinkage as $a \to 0$, and (iii) 2-loop asymptotic scaling overshooting measured non-perturbative $a\sqrt{\sigma}$ scaling ($\beta=2.50$, not $2.575$). **Superseded by Checks #5 and #6.**
6. **Check #5 (`src/ufbi_check5_gb10.om`)**: Contact-free $\beta=2.30$ exponential decay ($L \in \{8, 10, 12, 14, 16\}$, 160 sweeps, `ZERO_CONTACT_ASSERT max_direct_err = 0.000000` on 9/9 geometries) raising fitted decay rates on `C5_nonab_twist` to $a m_{\text{eff}} = 0.587$ (`P1x1_S0`), $0.599$ (`P1x1_S1`), and **`0.763`** (`AdjP_S1`, `13.7x` drop), plus initial 2-point scaled ladder. Evidence: `evidence/check5_gb10_run.tsv`, `evidence/check5_gb10_receipt.json` (`WID=20261122T204733Z-5ee744`, `103.841 s`, `XID_DELTA=0`).
7. **Check #6 (`src/ufbi_check6_gb10.om`) — High-Stats 512-Sweep 3-Point Scaled Continuum Ladder & Out-of-Sample Wave-3 Test**:
   - **3-Point Non-Perturbative $a\sqrt{\sigma}$ Matched Ladder ($\ell\sqrt{\sigma} \approx 2.95$):** `(L=8, β=2.300, 1x1, n_s=1)` $\to$ `(L=12, β=2.426, 1x2, n_s=2)` $\to$ `(L=16, β=2.500, 2x2, n_s=4)`, `512` measurements (`1024` GPU sweeps/arm, 16-block jackknife), `ZERO_CONTACT_ASSERT max_direct_err = 0.000000` on all 6/6 geometries. Physical observable mean stays flat within `1.8%` (`0.862 -> 0.853 -> 0.846`).
   - **Continuum Plateau Confirmed (`> 3.2σ`):** On `C6_trick_vort`, `W_phys` (`O0`) settles to a statistically resolved, flat continuum plateau: `L=12: R_bulk = 0.344 ± 0.107 (3.21σ)` vs `L=16: R_bulk = 0.414 ± 0.109 (3.78σ)` (`0.45σ` flat agreement; zero UV divergence). On `C3_hot_haar`, `R_bulk` drops `0.994 -> 0.254 -> 0.173 (1.92σ)`.
   - **Wave-3 diagnostic:** Check #6's `O2 = P(t1) - (R1x2(0) - Chair6(t2))` reduced raw `δ` by `2.5x–3.0x` while bare `R1x2(0)` inflated `O2_sig` by `3.6x` (`0.149` vs `0.041`), motivating Check #7's fully smeared `W3_reg_scaled`.
   - Evidence: `evidence/check6_gb10_run.tsv`, `evidence/check6_gb10_receipt.json` (`WID=20261122T210003Z-207467`, `358.502 s`, `exit: 0`, `XID_DELTA=0`).
8. **Check #7 (`src/ufbi_check7_gb10.om`) — Smooth $k=0$ IR Collars (`C7_smooth_thooft` & `C8_smooth_hol`) & Fully UV-Regular Smeared Wave-3 (`W3_reg_scaled`)**:
   - **Smooth $k=0$ Infrared Holonomy (`C8_smooth_hol`) Separation:** In weak-coupling `7C` ($\beta=6.00$), `W_phys` (`O0`) holds a **dead-flat, scale-invariant perturbative plateau** across all 3 lattice spacings (`L=8: 0.209 [3.74σ]` $\to$ `L=12: 0.167 [2.31σ]` $\to$ `L=16: 0.166 [2.16σ]`, raw `δ` rising `0.000741 -> 0.000921`). In confining `7B` ($\ell\sqrt{\sigma} \approx 2.95$), the steep drop from `L=8` (`0.909 [9.04σ]`) to `L=12` (`0.186 [1.99σ]`) to `L=16` (`0.0061 [0.05σ]`, `±0.128` in `R_bulk`) reflects heavy $L=8$ finite-spacing corrections settling into a small confining plateau below the 512-sweep noise floor, whereas weak-coupling `7C` stays cleanly visible above noise at `~0.17`. On the smooth topological 't Hooft $\mathbb{Z}_2$ twist plane (`C7_smooth_thooft`), confining `7B` stays completely buried in noise (`0.114 -> 0.024 -> 0.011 [0.10σ]`; `Adj_phys: 0.0008 [0.01σ]`), consistent with bulk center-vortex condensation screening external $\mathbb{Z}_2$ twists exponentially fast.
   - **UV-Regular Wave-3 (`O2 = P(t1) - (R1x2(t1) - Chair6(t2))`, ALL 3 terms flow-time smeared):** Completely eliminates Check #6's `3.6x` UV noise inflation (`O2_sig = 0.0454` at `L=16` vs `O0_sig = 0.0427`) while cutting raw `δ` by **`16.8x`** on `C7_smooth_thooft` (`0.000630 [0.23σ]` vs bare-R `0.010568 [1.15σ]`) and **`7.4x`** on `C8_smooth_hol` (`0.001156 [0.39σ]` vs `0.008608 [0.96σ]`).
   - Evidence: `evidence/check7_gb10_run.tsv`, `evidence/check7_gb10_receipt.json` (`WID=20261122T211557Z-82337f`, `350.559 s`, `exit: 0`, `XID_DELTA=0`, `ZERO_CONTACT_ASSERT max_direct_err = 0.000000` on 6/6 geometries).
9. **Check #8 (`src/ufbi_check8_gb10.om`) — Phase II Multi-Scale Gauge-Covariant Block-Spin RG Flow (`16^4 -> 8^4 -> 4^4`)**:
   - **Runtime invariants verified:** `RG_GAUGE_COV_ASSERT scales=3 max_gauge_err=0.000000` (exact local $SU(2)$ gauge covariance of Swendsen 2× blocking across all 3 scales) and `ZERO_CONTACT_ASSERT L=16 scales=3 max_direct_err=0.000000`.
   - **In-situ 10-point periodic $8^4$ bulk calibration + Non-perturbative RG flow $\beta_{\text{eff}}(k)$ (`k=0 [a] -> k=1 [2a] -> k=2 [4a]`):**
     - `β=1.50`: `1.499 -> 0.370 -> 0.159` (`dP2_Rb = 0.043 [0.70σ]`)
     - `β=2.00`: `1.986 -> 0.832 -> 0.176` (`dP2_Rb = 0.010 [0.12σ]`)
     - `β=2.30`: `2.307 -> 1.624 -> 0.512` (`dP2_Rb = 0.075 [1.02σ]`)
     - `β=2.50`: `2.494 -> 2.044 -> 1.333` (1 step maps onto `~2.04`, requiring `+1` blocking step vs `β=2.30` for a `2x` finer lattice spacing, matching $2^{k^*} a(\beta) \approx \ell_{\text{conf}}$)
     - `β=2.70`: `2.730 -> 2.267 -> 1.816` (1 step maps onto `~2.27`, matching bare `β=2.30`)
     - `β=6.00` (weak-coupling control): `6.000 [table clamp] -> 6.000 [table clamp] -> 5.643` (clamp removed in Check #9's extended $\beta \le 10.0$ table; retains `3.53σ` / `3.12σ` boundary penetration on `C8_smooth_hol`).
   - Evidence: `evidence/check8_gb10_run.tsv`, `evidence/check8_gb10_receipt.json` (`WID=20261122T213636Z-8c0b65`, `161.503 s`, `exit: 0`, `XID_DELTA=0`).
10. **Check #9 (`src/ufbi_check9_gb10.om`) — Phase II Blocked-Action Tomography, Extended $\beta \in [0.10, 10.0]$ Calibration, & $k=3$ Deep RG on $32^4$ (`1,048,576` Sites on GB10)**:
    - **Extended 12-point periodic $8^4$ pure-Wilson multi-loop calibration ($\beta = 0.10 \dots 10.0$):** Measures `P_bulk`, `Adj_bulk`, `R1x2_bulk`, and `W2x2_bulk`, eliminating Check #8's $\beta=6.0$ upper clamp (`β=6.00` flows cleanly `6.040 -> 6.021 -> 5.613`).
    - **Blocked-action tomography (`16^4 -> 8^4 -> 4^4`, 64 meas):** Quantifies non-plaquette coupling leakage `dO_nonW = O^(k) - O_Wilson(β_eff(k))` across `Adj`, `R1x2`, and `W2x2`, finding a negative adjoint-trace residual across $\beta \approx 2.0\text{–}2.5$ (`dAdj_nonW = -0.0380` at $\beta=2.50, k=1$; [Mixed-action test](evidence/finite_probe_results.md)), collapsing back to `< 0.005` in strong coupling.
    - **Measured effective couplings below the one-coupling TV threshold ($\beta < 1/9 \approx 0.1111$):** `16^4, β=1.50` reaches `0.0912 < 1/9` (`k=2`); `32^4, β=2.00` reaches `0.0828 < 1/9` (`k=3`); `32^4, β=2.30` reaches `0.1272` (`k=3`).
    - Evidence: `evidence/check9_gb10_run.tsv`, `evidence/check9_gb10_receipt.json` (`WID=20261122T215446Z-f9a4ab`, `50.558 s`, `exit: 0`, `XID_DELTA=0`, `177,148`-byte static AArch64 ELF, SHA-256 `5878793d5f8e30a0b642b8f515019c6f5e75cb61f6dda2f774b420ba43712c7a`).
11. **Check #10 (`src/ufbi_check10_gb10.om`) — Calibration-Free Exact $S^3$ Schwinger–Dyson 5-Operator Blocked Hamiltonian Tomography (`16^4` & `32^4` on Live GB10)**:
    - Uses exact $S^3$ Lie-algebraic integration by parts ($M_{\beta\alpha} c_\alpha = b_\beta$, zero calibration tables) to reconstruct the 5 actual blocked-action couplings $(\beta_F, \beta_A, \beta_R, \beta_{22}, \beta_{\text{Cr}})$ and evaluate the multi-loop Dobrushin coefficient $\alpha_{\text{ML}} = 9|\beta_F| + 18\tanh(2|\beta_A|) + 45|\beta_R| + 42|\beta_{22}| + 60|\beta_{\text{Cr}}|$.
    - Recovers bare $(\beta_{\text{bare}}, 0, 0, 0, 0)$ to `~0.5–1%` at $k=0$ across all 7 runs; exposes Symanzik/Iwasaki negative rectangle (`β_R = -0.951` at $\beta=6.00, k=1$) and crossover $O(0.1)$ non-plaquette couplings (`32^4 β=2.30, k=1 -> k=3` collapse to `α_ML = 1.988`).
    - Evidence: `evidence/check10_gb10_run.tsv`, `evidence/check10_gb10_receipt.json` (`WID=20261122T222158Z-ccc643`, `52.691 s`, `exit: 0`, `XID_DELTA=0`, `178,800`-byte static AArch64 ELF, SHA-256 `13993c080a59094e359bc0b7adcf777d02bfce5f2fe17729aa63189f863662f0`).
12. **Phase III-A/III-B Canyon Width Audit & Zero-Monte-Carlo Pure-`OM-2` Dual-Cliff `SU(2)` Interval Verifiers (`CPU_ONLY`)**:
    - **Canyon Audit (`evidence/phase3a_openai_rg_canyon_audit.md`):** Line-referenced audit of `OpenAI-YM-20261028`, confirming the unbridged canyon $[\beta_{\text{DS}}, \bar{\beta}]$ is finite and independent of $a_N \to 0$.
    - **Phase III-A (`src/ufbi_interval_rg_cert.om`, `evidence/phase3a_interval_rg_cert.tsv`):** `23,852 B` static ELF (`d613b41b...`) certifying `T1_TV_OSC` ($\beta \le 0.050$), `T2_TV_S3L1` ($\beta \le 0.1272$), `T3_W1_GEOD` ($\beta \le 0.1300$), `T3B_TG14_W1` ($\beta \le 0.1600$), and `T4_KP_CHAR` ($\beta \le 0.1800$).
    - **Phase III-B (`src/ufbi_phase3b_cert.om`, `evidence/phase3b_dual_cliff_cert.tsv`):** `25,776 B` static ELF (`31b62667...`) certifying degree-18 (`0.947760` at $\beta=0.180$), degree-14 (`0.984918` at $\beta=0.240$), and 4D star-cell $K_{2,2,2,2}$ single-star saddle closure at $\beta = 12.0$ (`tot_full_hi = 0.9491 < 1`).
13. **Phase IV `SU(2)` Balanced-Tree Right Cliff, Link Transport & Replica Exchange (`proofs/PhaseFourBridge.lean`, `proofs/Wilson*.lean`, `src/ufbi_phase4_cert.om`)**:
    - Formalizes one-link polar/transverse trial energy bounds up to $\beta \le 7/25 = 0.280$ ([OneLinkTransport.lean](proofs/OneLinkTransport.lean)), unfixed periodic $SU(2)$ Wilson law ([PeriodicWilson.lean](proofs/PeriodicWilson.lean)), full-link $W_2$ and Cartesian segment transport (`0 <= β < sqrt(3)/18 ≈ 0.0962250`, [WilsonCartesianTransport.lean](proofs/WilsonCartesianTransport.lean)), heat-bath convergence ([WilsonHeatBathDynamics.lean](proofs/WilsonHeatBathDynamics.lean)), spatial and straight-blocked plaquette clustering ([WilsonSpatialClustering.lean](proofs/WilsonSpatialClustering.lean), [evidence/lean_wilson_blocking.txt](evidence/lean_wilson_blocking.txt)), replica exchange and separating-shell audits ([evidence/lean_wilson_replica_exchange.txt](evidence/lean_wilson_replica_exchange.txt), [evidence/wilson_local_neighborhoods.md](evidence/wilson_local_neighborhoods.md)), and independent integer quadrature ([evidence/finite_probe_results.md](evidence/finite_probe_results.md)).
14. **Formal `SU(2)` + Generic Bridge Lean 4 Modules (`sorry_count: 0`, `native_decide_count: 0`, strictly `[propext, Classical.choice, Quot.sound]`):**
    - `proofs/UfbiMassGap.lean` (`6` theorems), `proofs/RefinerySeal.lean` (`11` theorems), `proofs/OpenAiYmBridge.lean` (`HasRelativisticMassGap`), `proofs/DobrushinShlosman.lean` (`9` theorems, 4D $SU(2)$ TV Dobrushin widened to `1/9`), and `proofs/WilsonPolymerBridge.lean` (`25` theorems: differential Gibbs-tilt TV bounds, exact gauge invariance of `PublicWilson.wilsonEnergy` for every compact `GaugeGroup`, 1986 Kotecký–Preiss abstract polymer theorem, geodesic $W_1$/$W_2$, 4D star-cell Landau Laplacian spectral gap `6 <= λ <= 8`, and exact global $SU(2)$ quartic+BCH bounds).

> **Scientific & Formal Scope Note:**
> - **Machine-checked Lean 4 statements (with the exact hypotheses in their signatures):** All 52 4D $SU(3)$ Mathlib modules (`157,600` L, `1,017/1,017` `#print axioms`), 7 bridge/kernel Mathlib modules, and 4 standalone zero-Mathlib modules (`71/71` `#print axioms`), including Wave 4 exact rational UV (`β >= 25` ALL-`M` / `20` / `19`) and IR (`[0, 0.6500]` Deg-14 pair, `[0, 1.0960]` 4-link plaquette `γ_P > 5/6`) certificates — all strictly at fixed lattice spacing $a > 0$, with `sorry_count: 0`, `native_decide_count: 0`, and `broken_model_controls: PASS`.
> - **Remaining open problem (the Clay Millennium Wall):** Closing the remaining intermediate crossover canyon (`(1.0960, 19/25)` in Wave 4 exact rational certificates, `(0.4670, 93)` unconditionally inside Mathlib, including physical $\beta = 6.0$) with a 100% rigorous non-probabilistic multi-step RG polymer bound — and constructing the interacting 4D continuum quantum field theory ($a \to 0$) satisfying Osterwalder–Schrader / Wightman axioms — remains **EXPLICITLY OPEN**. (I explicitly avoid Tomboulis's uncontrolled partition-function interpolation loophole `arXiv:0805.2742`.)

---

## 6. Build & Run Scripts (Spark AArch64 + GB10)

```sh
sh verify.sh                                 # Fast standalone offline verification (< 60s)
sh scripts/build_and_run_spark.sh check1     # Historical SU(2) GB10 diagnostics (check1, check3..check10)
sh scripts/build_and_run_spark.sh interval_cert
sh scripts/build_and_run_spark.sh phase3b_cert
sh scripts/build_and_run_spark.sh phase4_cert
sh scripts/build_and_run_spark.sh proofs
sh scripts/build_and_run_spark.sh openai_bridge
```

---

## 7. License, Trade Names & Provenance

- **License:** [Apache-2.0 WITH LLVM-exception](LICENSE) (exact SHA-256 `c4cdd93ac70fe25b664c71dff5380032ad3d6b0b4474c43ad4d0edf7c7881fb2`).
- **Trade-Name Reservation:** See [NOTICE](NOTICE) (Apache-2.0 Section 6 reservation for `AienOS`, `Aien`, `aienux`, `Interplane`, `Interplane Strand Exchange`, `Omega Helix`, `Omegese`, `HopBot`, and `Omega Studio`).
- **Repository Visuals:** Bespoke emblem [assets/profile.jpg](assets/profile.jpg) and social preview card [assets/social-preview.jpg](assets/social-preview.jpg). Zero analytics, zero trackers, zero third-party script or image loads.
- **Provenance & AI Tooling Disclosure:** M. Drake Stapleton is the sole human author; AI coding and verification assistants were used as non-author software tooling during proof development and audit, with every mathematical theorem independently kernel-checked by Lean 4 and every pure-`OM-2` certifier verified deterministically across Apple Silicon ARM64 and DGX Spark AArch64.

```json
{
  "scope": "CPU_ONLY",
  "accelerator": "NOT_RUN",
  "verdict": "NOT_RUN",
  "gpu_verdict": "NOT_RUN",
  "xid_delta": "N/A",
  "sorry_count": 0,
  "native_decide_count": 0,
  "axioms": ["propext", "Classical.choice", "Quot.sound"],
  "broken_model_controls": [
    {"name": "SU3UVFloorWave4Law.neg_ctrl_01_physical_beta6_strictly_open", "status": "PASS", "refuted": true},
    {"name": "SU3IRGapPlaq4V4.neg_ctrl_14_open_canyon_beta6_outside_ir_cert", "status": "PASS", "refuted": true}
  ]
}
```
