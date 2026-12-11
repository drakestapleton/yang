# Wave 10 Dual-Cliff 4D $SU(3)$ Yang–Mills Canyon Compression Receipt (`[1.1215, 15] -> [1.1320, 13]`)

**Author:** M. Drake Stapleton (sole human author; AI verification harness tooling disclosed via provenance notes).  
**License:** `Apache-2.0 WITH LLVM-exception`  
**Date:** 2026-12-11  
**Execution Scope:** `CPU_ONLY` (`gpu_verdict: NOT_RUN`, `xid_delta: N/A`; zero GPU touch — deterministic outward-rounded integer pure seeded `OM-2` + Lean 4 / Mathlib verification across Apple Silicon MacBook ARM64 and DGX Spark AArch64).
**Lean 4 Audit Floor:** `sorry_count: 0`, `native_decide_count: 0`, `-DwarningAsError=true`, `axioms: [propext, Classical.choice, Quot.sound]` (Mathlib `21/21` `#print axioms`) and `axioms: [propext, Quot.sound]` / `[]` (standalone companion `14/14` `#print axioms`, zero `Classical.choice`), `broken_model_controls: PASS` (`10/10` Mathlib + `8/8` standalone negative controls executed and refuted).

```json
{
  "receipt_id": "yang_wave10_dual_cliff_canyon_20261211",
  "scope": "CPU_ONLY",
  "gpu_verdict": "NOT_RUN",
  "xid_delta": "N/A",
  "sorry_count": 0,
  "native_decide_count": 0,
  "lean_warning_as_error": true,
  "axioms": ["propext", "Classical.choice", "Quot.sound"],
  "companion_axioms": ["propext", "Quot.sound"],
  "classical_choice_in_companion": false,
  "broken_model_controls": "PASS",
  "omega_inspector_strict": {
    "src/su3_uv_floor_wave10_maxwell4d.om": "CLEAN (rc=0, reg_over=0, param_over6=0, unbounded_while=0)",
    "src/su3_ir_gap_wave10_irrep15.om": "CLEAN (rc=0, reg_over=0, param_over6=0, unbounded_while=0)"
  },
  "bit_exact_mac_spark_parity": {
    "uv_certifier_sha256": "01e3ae3a449bd6bcb4b2ecb3e7b06ef947f821bb7a445473fae454738fef7268",
    "ir_r28_certifier_sha256": "b11cd917833a15c2e75b7ec1558347497e0eee3cfb7564c521fa15c515428672",
    "lean_companion_ax_diff_bytes": 0
  },
  "negative_controls": [
    { "name": "neg_ctrl_w10_01_unit_disk_sharp_at_one", "refuted": true },
    { "name": "neg_ctrl_w10_02_beta12_unit_and_beta13_half_rejected", "refuted": true },
    { "name": "neg_ctrl_w10_03_drop_4d_maxwell_fails_both", "refuted": true },
    { "name": "neg_ctrl_w10_04_schatten10_sharp", "refuted": true },
    { "name": "neg_ctrl_w10_05_haar_cubic_sharp", "refuted": true },
    { "name": "neg_ctrl_w10_06_ir_unfixed_crosses_at_11380", "refuted": true },
    { "name": "neg_ctrl_w10_07_ir_opnorm_crosses_at_11050", "refuted": true },
    { "name": "neg_ctrl_w10_08_ir_deg14_crosses_at_06780", "refuted": true },
    { "name": "neg_ctrl_w10_09_dbdry504_beta28_rejected", "refuted": true },
    { "name": "NEG_CTRL_W10_HONEST_BETA6_OPEN", "refuted": true }
  ],
  "open_boundaries": {
    "physical_beta_6_0": "OPEN / NOT_PROVED",
    "open_canyon_unfixed_unit_disk": "(1.1320, 13)",
    "open_canyon_opnorm_unit_disk": "(1.1000, 13)",
    "clay_millennium_continuum_limit_a_to_0": "OPEN / NOT_PROVED"
  }
}
```

---

## 1. Plain-English Summary & Dual-Cliff Scorecard

I pushed **both** cliffs of the 4D $SU(3)$ Wilson lattice Yang–Mills mass-gap canyon inward simultaneously without Monte Carlo sampling, floating-point arithmetic, C/C++, or Python:

1. **Weak-Coupling UV Cliff (`15 -> 13` on $S < 1$, `16 -> 14` on $S < 1/2$):** Replacing the 3D spatial Gaussian with the exact **4D Coupled Maxwell Gaussian on $T_K^4$** (where longitudinal gauge modes cancel pointwise in the gauge-invariant curl covariance, $4(a + 2b + c) = \frac{2 w_s}{3\lambda_T}$) plus an exact **$SU(3)$ Fierz–Wick $O(A^8) + R_{10}$** plaquette expansion and exact Haar-Jacobian disk bound ($r_0^2 = 6.0 < 19.6 < 2\pi^2$) drops the proved UV floor by **two full $\beta$ units** on both the `1`-clique unit-disk criterion ($S < 1$) and the apples-to-apples $S < 1/2$ criterion, slashing the large-field defect probability $p_6(15, L = \infty)$ by **`> 9.28×`**.
2. **Strong-Coupling IR Cliff (ALL THREE IR Frontiers Advanced Simultaneously):** Splitting out the exact $SU(3)$ irreducible representation $15 = (2,1)$ ($\chi_{15} = \chi_3 \chi_8 - \chi_3 - \bar{\chi}_6$, removing $2 \cdot 15^2 c_{15}^2 = 450 c_{15}^2$ from the Plancherel tail — a `110×` tail reduction at $\beta = 1.1215$) together with a universal $\mathbb{Z}_3$-triality variance bound ($V_{15}(\rho) \le 1 + \sqrt{224 E_{8+}(\rho)}$) advances every single IR frontier in [src/su3_ir_gap_wave10_irrep15.om](../../src/su3_ir_gap_wave10_irrep15.om) and sharply brackets each crossing with an explicit negative control.

| Frontier (`a > 0` fixed spacing) | Wave 9 Baseline | **Wave 10 Certified** | Delta / Sharp Crossing Control |
|---|---:|---:|---|
| **IR Unfixed 4-Link Plaquette (`γ_P > 5/6`, ALL `L`)** | `1.1215` | **`1.1320`** (`γ_P ≥ 0.833853`) | **`+0.0105`** (`r30`: `1,629,015` boxes; crosses to `0.828839 < 5/6` on `r31` `[1.1320, 1.1380]`) |
| **IR Temporal-Gauge Op-Norm (`tempG42 > 0`, ALL `L ≥ 3`)** | `1.0905` | **`1.1000`** (`tempG42 ≥ +0.009017`) | **`+0.0095`** (`r29`: `1,331,158` boxes; crosses to `-0.010068 < 0` on `r33` `[1.1000, 1.1050]`) |
| **IR Degree-14 2-Link Knabe (`14 r_{01} < 1`)** | `0.6695` | **`0.6760`** (`14 r_{01} ≤ 0.9977`) | **`+0.0065`** (`r34`: `387,302` boxes; crosses to `1.0031 > 1` on `r35` `[0.5600, 0.6780]`) |
| **UV `1`-Clique Unit-Disk (`S < 1`, `L = 16, 32, ∞`, `δ = 1.25`)** | `15` | **`13`** (`S = 0.8677` at `L = ∞`) | **`-2` units** (`β = 12` rejected at `S = 2.5220 > 1`) |
| **UV Apples-to-Apples (`S < 1/2`, `L = 16, 32, ∞`, `δ = 1.25`)** | `16` | **`14`** (`S = 0.4500` at `L = ∞`) | **`-2` units** (`β = 13` rejected at `S = 0.8677 > 1/2`) |
| **UV Finite `L = 8` / `L = 4` (`δ = 1.25`)** | `15 / 16` (`S < 1`), `16 / 17` (`S < 1/2`) | **`14 / 15`** (`S < 1`), **`15 / 16`** (`S < 1/2`) | **`-1` unit** at every finite volume `L ∈ {4, 8}` |
| **UV Vortex `δ = 1.00` (`L = 16, ∞` / `L = 32, ∞`)** | `18` (`S < 1`), `19` (`S < 1/2`) | **`16`** (`S < 1`), **`17`** (`S < 1/2`) | **`-2` units** on both criteria |
| **UV `D_bdry = 504` (`ALL-M, ALL-L`)** | `29` | **`29`** (honestly unchanged) | `β = 28` rejected (`1.0052 > 1`) |
| **Open Canyon (Unfixed + UV `S < 1`)** | `[1.1215, 15]` (`13.38×`, width `13.8785`) | **`[1.1320, 13]` (`11.484×`, width `11.8680`)** | **`-2.0105` width (`14.5%` narrower, `< 11.49×`)** |
| **Open Canyon (ALL-`L ≥ 3` Op-Norm + UV `S < 1`)** | `[1.0905, 15]` (`13.76×`) | **`[1.1000, 13]` (`11.818×`)** | **`< 11.82×`** |
| **Open Canyon (Apples-to-Apples `S < 1/2`)** | `[1.1215, 16]` (`14.27×`) | **`[1.1320, 14]` (`12.367×`)** | **`< 12.37×`** |
| **Physical `β = 6.0` & Continuum Limit `a → 0`** | **OPEN (`NOT_PROVED`)** | **OPEN (`NOT_PROVED`)** | Explicitly guarded by `NEG_CTRL_W10_HONEST_BETA6_OPEN` (`1.1320 < 6.0 < 13`) |

---

## 2. Explicit Separation of Evidence Layers (Strict Mathematical Honesty)

1. **Unconditional Lean 4 Theorems (`0 sorry`, `0 native_decide`, `-DwarningAsError=true`):**
   - [proofs/SU3Wave10CanyonClosure.lean](../../proofs/SU3Wave10CanyonClosure.lean) (`21/21` `#print axioms`, strictly `[propext, Classical.choice, Quot.sound]`, kernel-verified on DGX Spark Mathlib `v4.36.0`, log [mathlib_w10_spark.ax](mathlib_w10_spark.ax)):
     - `maxwell4d_pointwise_gauge_cancellation`, `su3_traceless_p3_sq_le_p2_cube`, `su3_traceless_schatten6_8_10_bounds`, `su3_haar_jacobian_diff_bounds`, `one_clique_partition_eq`, `one_clique_unit_disk_nonvanishing_and_ratio`, `su3_fierz_4link_and_3link_es4_independent_limit`, `su3_wave10_uv_unit_disk_at_13_and_half_at_14`, `su3_irrep15_character_and_tail_reduction`, `su3_z3_triality_v15_dominance`, `su3_wave10_triple_ir_records_and_canyon`, plus 10 broken-model negative controls (`neg_ctrl_w10_01_unit_disk_sharp_at_one` through `NEG_CTRL_W10_HONEST_BETA6_OPEN`).
   - [proofs/SU3Wave10CanyonCompanion.lean](../../proofs/SU3Wave10CanyonCompanion.lean) (`14/14` `#print axioms`, **ZERO `Classical.choice`**, strictly `[]` or `[propext, Quot.sound]`, bit-exact identical across MacBook ARM64 [companion_w10_mac.ax](companion_w10_mac.ax) and DGX Spark AArch64 [companion_w10_spark.ax](companion_w10_spark.ax)).
2. **Deterministic Zero-MC Outward-Rounded Pure Seeded `OM-2` Interval Certificates (`CPU_ONLY`):**
   - UV certifier [src/su3_uv_floor_wave10_maxwell4d.om](../../src/su3_uv_floor_wave10_maxwell4d.om): `omega-inspector scan --strict` `CLEAN` (`rc=0`), bit-exact MacBook == Spark parity (`diff` = 0 bytes, SHA-256 `01e3ae3a449bd6bcb4b2ecb3e7b06ef947f821bb7a445473fae454738fef7268`, [w10uv_mac.txt](w10uv_mac.txt) == [w10uv_spark.txt](w10uv_spark.txt)).
   - IR certifier [src/su3_ir_gap_wave10_irrep15.om](../../src/su3_ir_gap_wave10_irrep15.om): `omega-inspector scan --strict` `CLEAN` (`rc=0`), bit-exact MacBook == Spark parity on rung 28 (`[0.5600, 0.6740]`, `349,335` boxes, SHA-256 `b11cd917833a15c2e75b7ec1558347497e0eee3cfb7564c521fa15c515428672`, [w10ir_r28_mac.txt](w10ir_r28_mac.txt) == [w10ir_r28.txt](w10ir_r28.txt)), plus contiguous frontier rungs `r24`, `r26`, `r29`, `r30`, `r31`, `r32`, `r33`, `r34`, `r35` ([w10ir_r24.txt](w10ir_r24.txt)–[w10ir_r35.txt](w10ir_r35.txt)).
3. **Live GB10 Statistical Evidence (Wave 10):** `NOT_RUN` (`CPU_ONLY` scope; prior live GB10 Batch 3B RG16 and Wave 6 `r0` ablation receipts remain untouched under `evidence/rg16_batch3b_receipt.md` and `evidence/wave6_r0_ablation/`).
4. **Remaining Open Mathematical Gap (Explicitly `NOT_PROVED`):**
   - The intermediate fixed-spacing 4D $SU(3)$ crossover canyon **`(1.1320, 13)`** (or **`(1.1000, 13)`** on ALL-$L \ge 3$ temporal-gauge operator norm), which strictly contains physical $\beta = 6.0$.
   - The **continuum limit $a \to 0$** and Osterwalder–Schrader reconstruction of continuum 4D $SU(3)$ Yang–Mills theory (the Clay Millennium Prize Problem) remain **OPEN**.

---

## 3. Artifact SHA-256 Manifest

| File | SHA-256 | Role |
|---|---|---|
| `src/su3_uv_floor_wave10_maxwell4d.om` | `50a1e0fff63cce3a62b1a61044b7176323b5139db8c8b81a072dd626ff197b69` | Pure `OM-2` Wave 10 UV certifier (`T_K^4` Maxwell + Fierz–Wick $O(A^8) + R_{10}$) |
| `src/su3_ir_gap_wave10_irrep15.om` | `7d365bf44002331aaf17c3bc5e3a8c207f416abdc1ab30d77981688083e3eec7` | Pure `OM-2` Wave 10 IR certifier (exact $15=(2,1)$ split + $\mathbb{Z}_3$-triality $V_{15}$) |
| `evidence/wave10_canyon/w10uv_mac.txt` | `01e3ae3a449bd6bcb4b2ecb3e7b06ef947f821bb7a445473fae454738fef7268` | MacBook ARM64 Wave 10 UV output (`ALL_WAVE10_UV_GATES_PASS=1`) |
| `evidence/wave10_canyon/w10uv_spark.txt` | `01e3ae3a449bd6bcb4b2ecb3e7b06ef947f821bb7a445473fae454738fef7268` | DGX Spark AArch64 Wave 10 UV output (bit-exact match) |
| `evidence/wave10_canyon/w10ir_r28_mac.txt` | `b11cd917833a15c2e75b7ec1558347497e0eee3cfb7564c521fa15c515428672` | MacBook ARM64 Wave 10 IR rung 28 `[0.5600, 0.6740]` (`349,335` boxes) |
| `evidence/wave10_canyon/w10ir_r28.txt` | `b11cd917833a15c2e75b7ec1558347497e0eee3cfb7564c521fa15c515428672` | DGX Spark AArch64 Wave 10 IR rung 28 (bit-exact match) |
| `evidence/wave10_canyon/w10ir_r24.txt` | `b24254dbf6b3723dda1ddf760a11ef114b1af4c9d7dc6440cc2b30f670eeb203` | `[1.0905, 1.0910]`: `tempG42=+0.045239`, `γ_P=0.863471` (`PASS`) |
| `evidence/wave10_canyon/w10ir_r26.txt` | `0c6f0b56c2bde0364739efeed0143bea985ab98ba57bdadfe6ab512bd7c4671f` | `[1.1215, 1.1220]`: `γ_P=0.841886 > 5/6` (`PASS`) |
| `evidence/wave10_canyon/w10ir_r29.txt` | `aa3a26b26b9fc3bea626912e493da395eb53d6c986bf81532bed711a36d39ee1` | `[1.0905, 1.1000]`: `tempG42=+0.009017 > 0`, `γ_P=0.857120` (`PASS`) |
| `evidence/wave10_canyon/w10ir_r30.txt` | `d081d90432eb27ec6c17e760a8514e574372b295c55eb045c505d8966f3c6c0f` | `[1.1215, 1.1320]`: `γ_P=0.833853 > 5/6` (`1,629,015` boxes, `PASS`) |
| `evidence/wave10_canyon/w10ir_r31.txt` | `4f13fe3725a1d0c90e133027662407651b852df0b963631851c7807f2845b0ff` | `[1.1320, 1.1380]`: `γ_P=0.828839 < 5/6` (`BELOW_5/6_(CONTROL)`) |
| `evidence/wave10_canyon/w10ir_r32.txt` | `da7392753062d032876fca278eea6207085dcb68f6228c4bb18a9b8478e33cb1` | `[1.1380, 1.1420]`: `γ_P=0.825340 < 5/6` (`BELOW_5/6_(CONTROL)`) |
| `evidence/wave10_canyon/w10ir_r33.txt` | `522886f9bb7bac597866ef1b323959fd74c39df596fba1c3745b00a05cbe158b` | `[1.1000, 1.1050]`: `tempG42=-0.010068 < 0` (sharp op-norm crossing control) |
| `evidence/wave10_canyon/w10ir_r34.txt` | `8a7f3e2abbc156f83845372c35b319705ccd66360b69c95f768d0ef87a4396f8` | `[0.5600, 0.6760]`: `14*r01=0.9977 < 1` (`387,302` boxes, `PASS`) |
| `evidence/wave10_canyon/w10ir_r35.txt` | `87abb794b5fb3f21d737d81715fa7c3625b2eba231008b987352e8fcf07ca5f` | `[0.5600, 0.6780]`: `14*r01=1.0031 > 1` (sharp Deg-14 crossing control) |
