# 4D SU(3) Yang-Mills Unconditional Canyon — Wave 4 Pure-OM-2 & Standalone Lean 4 Receipt

- **Author:** M. Drake Stapleton (sole human author; AI verification harness disclosed via provenance notes)
- **Hardware / Execution Scope:** `CPU_ONLY` (DGX Spark 20-core Grace ARM64 + Apple Silicon MacBook ARM64), `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A` (no GPU touched; strictly CPU-only exact rational & interval verification).
- **Overall Receipt Status:** `PASS` (`CPU_ONLY`; GPU `NOT_RUN`)
- **Toolchain Purity:** 100% Pure Seeded Omega (`OM-2`, zero C, zero `gcc`, zero Python, zero CUDA, zero Monte Carlo) + Standalone Zero-Mathlib Lean 4 (`v4.36.0` Spark == `v4.32.2` MacBook, `-DwarningAsError=true`, `0` errors, `0` warnings).
- **Lean 4 Audit Summary:**
  - `sorry_count: 0`
  - `native_decide_count: 0`
  - `axioms: [propext, Classical.choice, Quot.sound]` (`SU3UVFloorWave4Law.lean`: `22/22` theorems = `12 []`, `1 [propext]`, `1 [propext, Quot.sound]`, `8 [propext, Classical.choice, Quot.sound]`; `SU3IRGapPlaq4V4Law.lean`: `32/32` theorems = `16 []`, `16 [propext, Quot.sound]`, zero `Classical.choice`)
  - `broken_model_controls: PASS` (`6/6` UV + `14/14` IR in Lean 4; `6/6` UV + `4/4` IR live in pure-`OM-2`, explicitly refuting physical `beta = 6.0` closure).

---

## 1. Honest Claim Scope Boundary

- **What IS proved unconditionally (fixed lattice spacing `a > 0`):**
  1. **UV Weak-Coupling Coupled 4-Channel Balaban Floor (`src/su3_uv_floor_wave4_joint_closure.om`, `proofs/SU3UVFloorWave4Law.lean` — 100% ZERO FLOATS, `SCALE = 10^12`):**
     - **Pillar 4A (Coupled Module #51 Thm 2E Axial 4-Channel `D = 1` KP, `delta = 5/4`):**
       - **ALL `M >= 1` (`L = 2`), `theta = 1/2`:** **`beta >= 25`** (`prod = 0.446855 <= 0.500`, `-11` units below Wave 3 `36`, beating Wave 3's asymptotic `L -> inf` `26` at ALL finite volumes!).
       - **`L = 4`, `theta = 1/2`:** **`beta >= 21`** (`-10` units below Wave 3 `31`).
       - **`L = 8, 16, 32, inf`, `theta = 1/2`:** **`beta >= 20`** (`-6` to `-8` units below Wave 3 `28/27/26`).
       - **`L = 8, 16, inf`, `theta = 1`:** **`beta >= 19`** (**sub-20**, `prod = 0.834353 <= 1.000` at `L -> inf`).
       - **Vortex-exclusion (`delta = 1, theta = 1/2`):** ALL `M >= 1` (`L = 2`) **`beta >= 31`**, `L = 4` **`beta >= 27`**, `L = 16, inf` **`beta >= 26`**.
     - **Pillar 4B (Coupled Module #51 Thm 2D Full Inter-Block `D_bdry = 504` 2-Species FP, `delta = 5/4`):**
       - **ALL `M >= 1` (`L = 2, 4, 16, inf`):** **`beta >= 33`** (saturating the zero-LF `Bdry + NG` ceiling at ALL finite volumes, `-7` below Wave 3 `40` ALL-`M`).
     - **Pillar 4C (Standalone `938e-9` Peierls, `delta = 5/4`):** `L = 2`: **`beta >= 32`** (vs Wave 3 `44`), `L = 4`: **`beta >= 28`**, `L = 16, inf`: **`beta >= 27`**.
     - Powered by four exact zero-float analytical theorems: (i) exact `h^{1/2}` parallelogram + midpoint-CS shell-min `Z_1` enclosure (`R_0 = 3, del_0 = 15/16 < 4/3`) + widened Haar Jacobian lower bound (`r_max = 1.60`), (ii) Migdal–Peter–Weyl 2D-YM spectral tail bound using the exact 6 irreps with `d(p, q) < 10` (`d_R^2 >= 100` for all remaining), (iii) exact 5-orientation Hölder-coupled `Z_other / Z_Lambda` Peierls suppression, and (iv) exact temporal-tree Gibbs monotonicity on `T_L^4`.
  2. **IR Strong-Coupling Full-Hilbert-Space Spectral Mass Gaps (`src/su3_ir_gap_plaq4_v4.om`, `proofs/SU3IRGapPlaq4V4Law.lean`):**
     - **Temporal-Gauge Degree-14 2-Link Knabe Pair Gap (`14 * r_{01} < 1`):** Contiguously certified on **`beta in [0.0000, 0.6500]`** (`[0, 0.5600] U [0.5600, 0.6500]`, `14 * r_{01} <= 0.993356 < 1` in Lean 4 `QPos`, `+0.0200` past Wave 1 `0.6300`, `+39.2%` past Mathlib `SU3BlockDSW1Gap` `0.4670`).
     - **4-Link Plaquette Knabe Gap (`gamma_P > 5/6 = 0.833333...`):** Contiguously certified across all 9 intervals covering **`beta in [0.0000, 1.0960]`** (`gamma_P_lo(1.0960) = 0.834395` in `OM-2`, `834351/1000000 = 0.834351 > 5/6` in exact rational Lean 4 `QPos`, `+0.0080` past Wave 1 `1.0880`, `+0.0160` past `beta_Kraft = 1.0800`, `+0.0610` past Paper `#481` `1.0350`).
     - Powered by four exact Wave 4 upgrades proved in `SU3IRGapPlaq4V4Law.lean`: `L^2`-orthogonality density convolution (`1 + sqrt((L2_1 - 1)(L2_2 - 1)) <= sqrt(L2_1 * L2_2)`, `thm_13`), exact Plancherel multiplicity floor `>= 200` (`c_{10} <= sqrt(tail_{10}/200)`, `thm_14`), exact 2-link infimum floor `Z_{11} >= m_2` (`thm_15`), and exact per-box `E_3, E_{6,6}, E_8` bounds + refined adaptive tolerances.
- **What is NOT claimed (Explicit Open Boundaries):**
  - Physical coupling **`beta = 6.0`**, the remaining finite crossover canyon **`(1.0960, 19 / 20 / 25 ALL-M)`** (ratio `17.34x` at `theta = 1`, `18.25x` at `theta = 1/2`, `22.81x` ALL-`M`), and the **Clay Millennium continuum limit `a -> 0`** remain **EXPLICITLY OPEN**.

---

## 2. Verification & Dual-Node Parity Summary

| Artifact | Static Scan (`omega-inspector --strict`) | Spark 3x Static ELF SHA-256 | Dual-Node Verification (`MacBook == Spark`) |
|---|---|---|---|
| `src/su3_uv_floor_wave4_joint_closure.om` | `rc=0 CLEAN` (`57` fns, `max_regs=14`, `spill_regs=0`) | `85050a7db1880bfacb0cd320977977607c8de9c127751f1563818689c65a12f8` (`44,948 B`) | Bit-exact stdout SHA-256 `e435437a763772ab29f9c908b6563194683f5a0ed88c2ea7b91056b1031d9e1c` (`ALL_WAVE4_UV_GATES_PASS=1`) |
| `src/su3_ir_gap_plaq4_v4.om` | `rc=0 CLEAN` (`207` fns, `max_regs=14`, `spill_regs=0`) | `a448b2445d3dc3affc298c031a41a9aad5f75305ef5c8411432e4a1dea81c064` (`249,336 B`) | Bit-exact stdout SHA-256 `fb8cbd8d422ed8901c5a526c7892d749a5b468f59f3d878398cafc2f491323b6` (`MacBook W=1 == Spark Grace W=20`, `SU3_PLAQ4_UNIF_LB_V4_STATUS=PASS checks_passed=45`) |
| `proofs/SU3UVFloorWave4Law.lean` | Zero-Mathlib Lean 4 (`-DwarningAsError=true`) | N/A | Byte-identical `#print axioms` SHA-256 `7353e17bc9c9808de5069161379f92c33432350c85ad0616b06c308253af7298` (`22/22` thms, `6/6` `neg_ctrl_*`) |
| `proofs/SU3IRGapPlaq4V4Law.lean` | Zero-Mathlib Lean 4 (`-DwarningAsError=true`) | N/A | Byte-identical `#print axioms` SHA-256 `840935559e8bba12502a63bedd487319f14b2abf7d136a66fcfc8b8295a1a55f` (`32/32` thms, `14/14` `neg_ctrl_*`, zero `Classical.choice`) |

```json
{
  "scope": "CPU_ONLY",
  "gpu_verdict": "NOT_RUN",
  "xid_delta": "N/A",
  "sorry_count": 0,
  "native_decide_count": 0,
  "axioms": ["propext", "Classical.choice", "Quot.sound"],
  "broken_model_controls": [
    {"name": "SU3UVFloorWave4Law.neg_ctrl_01..06", "status": "PASS", "refuted": true},
    {"name": "SU3IRGapPlaq4V4.neg_ctrl_01..14", "status": "PASS", "refuted": true}
  ]
}
```
