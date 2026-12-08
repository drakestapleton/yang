# 4D SU(3) Yang-Mills Wave 6 — `beta = 6.0` Obstruction Bridge & `r0` Polar-Projection Ablation Receipt

- **Author:** M. Drake Stapleton (sole human author; AI verification harness disclosed via provenance notes)
- **Overall Claim Status:** Physical **`beta = 6.0`** and Clay Millennium continuum limit **`a -> 0`** remain **EXPLICITLY OPEN (`NOT_PROVED`)**.
- **Scope Separation (Two Distinct Artifacts):**
  1. **Pure-`OM-2` Zero-Float UV Bridge (`CPU_ONLY`, Zero GPU Touch):** Deterministic exact rational verification (`SCALE = 10^12`) across Apple Silicon MacBook ARM64 and DGX Spark AArch64 (`src/su3_uv_floor_wave6_bridge.om`, `evidence/wave6_r0_ablation/su3_uv_floor_wave6_bridge_spark.out`).
  2. **Pre-Generated 48-SM Blackwell GB10 `r0` Polar-Projection Ablation (`evidence/wave6_r0_ablation/`):** `8/9` runs completed with `FULL_WORKLOAD_GPU_PASS` (`workload_kind=gemm`, `payload_bytes=40501248`, `max_launch_payload_bytes=10125312`, `gemm_shape=4x1536x1536x112`, `XID_DELTA=0`, `NVIDIA_MODS=0`, `PID_PRE=194864`, `PID_POST=194864`, `DMESG_BASE=1540`, `DMESG_AFTER=1540`); `1/9` run (`beta = 6.0 r0 c2`) exited `rc=85` (precision-parity guard abort: `oz_flips_L1=38`, `oz_flips_L2=1`, `max_unit_L1=1415.662`, hardware `XID_DELTA=0`, `fault=0x00000000`, omitted from `fft_b6000_r0_n2.txt`).

---

## 1. Pure-`OM-2` Zero-Float Wave 6 Bridge (`CPU_ONLY`, `SCALE = 10^12`)

- **Toolchain Purity:** 100% Pure Seeded Omega (`OM-2`, zero C, zero `gcc`, zero Python, zero CUDA, zero floating-point arithmetic).
- **Arithmetic Self-Check (`ARITH_SELF_CHECK`):** `expm15 in [305901, 305904]`, `ln199 in [688134638720, 688134638752]`, `ln318 in [3459466289768, 3459466289806]` (`PASS`).
- **What Moved (and What Hit a Structural Wall) in the `beta = 6.0` Gap:**
  1. **5-Cutoff Migdal–Peter–Weyl 2D-YM Bound (`(K, D2) in {(1, 9), (3, 36), (6, 100), (8, 225), (12, 441)}`):**
     - `Z_{2D-YM}(L, beta) <= min_{K, D2} (K * Z_1(beta)^{L^2} + (1/D2) * Z_1(beta)^{L^2 - 4} * I_4(beta))`.
     - At **`beta = 6` (`L = 2`)**, `K = 1, D2 = 9` (`4.1700/site`) strictly tightens Wave 4's `K = 6` (`3.9731/site`), reducing `L = 2, beta = 6` net Peierls entropy `ent_net` from `22.2280` to **`22.0311`**.
     - At **`beta = 12` (`L = 2`)**, `K = 3, D2 = 36` (`6.8656/site`) wins (`ent_net = 23.6049` vs `23.6531`).
     - At **`beta >= 18` (`L = 2`)**, `K = 6, D2 = 100` (`9.5159/site` at `beta = 24`) dominates `K = 8, D2 = 225` (`9.4964`) and `K = 12, D2 = 441` (`9.4150`), proving that `K * Z_1^{L^2}` already exceeds `(1/D2) * I_4` in the UV regime — so cutting the `I_4` tail `4.41x` via higher `K` does **not** lower the `beta >= 19` UV cliff.
  2. **Standard Wilson Coupled Axial 12-Irrep (`WAVE6_WILSON_AXIAL_12IRREP`, `delta = 5/4`):**
     - `L = 2`: `min_beta = 25` (`theta = 1/2`: `prod = 0.446855`), `L = 4`: `21`, `L = 8, 16, 32, inf` (`theta = 1/2`): `20`, `L = 8, 16, inf` (`theta = 1`): **`19`** (`prod = 0.834353` at `L -> inf`). At `delta = 1`: `L = 2`: `31`, `L = inf`: `26`.
  3. **Strictly Separated `IMPROVED_LW_SF_HYBRID` Track (`WAVE6_LW_HYBRID_AXIAL_12IRREP`, `delta = 5/4`):**
     - Plugs Wave 5b Pillar 5C's ALL-`M` Lüscher–Weisz (`c_0 = 5/3, c_1 = -1/12`) Thomson stiffening (`M_scope = 3` conservative outward ceilings `tr_pct = 786/1000 >= 2609561/3324223` on `e_sf` and `jac_pct = 618/1000 >= 1019/1651` on `e_ng`) into the coupled axial small-field channel while conservatively retaining Wilson `e_bd` and Wilson `proved_6plf_hi_w6`.
     - **Shifts UV floors downward by `-1`:** `L = 4` (`theta = 1/2`): `21 ->` **`20`**, `L = 16, inf` (`theta = 1/2`): `20 ->` **`19`**, `L = inf` (`theta = 1, delta = 1`): `26 ->` **`25`**.
     - **Structural wall at `beta = 18`:** `L = 2` (`theta = 1/2`) stays `25` (`prod` drops `0.44685 -> 0.39202`) and `L = inf` (`theta = 1`) stays **`19`** (`prod = 0.71443`) because at `beta = 18` the Wilson LF Peierls tail `7 * p6 = 7 * 0.026868 = 0.18808` pushes `prodLW_th1 = 1.04149 > 1.000`.
  4. **Zero-LF Small-Field Ceiling (`WAVE6_ZERO_LF_SF_CEILING`, `p6 = 0`):**
     - Standard Wilson: `min_beta = 15` (`theta = 1/2`) / **`12`** (`theta = 1`, `prod = 0.998993`).
     - `IMPROVED_LW_SF_HYBRID`: `min_beta = 12` (`theta = 1/2`) / **`10`** (`theta = 1`, `prod = 0.973642`).
  5. **Quantitative `beta = 6..25` Two-Channel Obstruction Atlas (`WAVE6_OBSTRUCTION_ATLAS`, `L -> inf`):**

| `beta` | `eps3_W` | `eps3_LW` | `ent_net` (`L -> inf`) | `act` (`5/4 * beta`) | `p6` (`6 * p_LF`) | `prodW_th1` | `prodLW_th1` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `6` | `0.76476` | `0.61471` | `18.86594` | `7.50000` | `>= 1` (`10.0` cap) | `192.3586` | `191.9507` |
| `10` | `0.44457` | `0.35818` | `19.41797` | `12.50000` | `>= 1` (`10.0` cap) | `191.4882` | `191.2534` |
| `12` | `0.36751` | `0.29628` | `19.59289` | `15.00000` | `>= 1` (`10.0` cap) | `191.2787` | `191.0851` |
| `14` | `0.31320` | `0.25260` | `19.68987` | `17.50000` | `>= 1` (`10.0` cap) | `191.1311` | `190.9664` |
| `16` | `0.27286` | `0.22014` | `19.51057` | `20.00000` | `0.61298` | `12.4054` | `12.2621` |
| `18` | `0.24172` | `0.19507` | `18.88319` | `22.50000` | `0.02687` | `1.1683` | `1.0415` |
| `19` | `0.22867` | `0.18455` | `19.25648` | `23.75000` | `0.01118` | **`0.8344`** | **`0.7144`** |
| `25` | `0.17272` | `0.13946` | `21.49981` | `31.25000` | `0.000058` | **`0.4706`** | **`0.3802`** |

  6. **6/6 Broken-Model Negative Controls (`ALL_WAVE6_UV_GATES_PASS=1`):**
     - `NEG_CTRL_W6_1_MPW_CUTOFF_REGIMES`: `k1_b6 = 4.1700 > k6_b6 = 3.9731`, `k6_b24 = 9.5159 > k12_b24 = 9.4150` (`pass = 1`).
     - `NEG_CTRL_W6_2_WILSON_ZERO_LF_WALL_AT_B11_B12`: `ok11 = 0, ok12 = 1` (`pass = 1`).
     - `NEG_CTRL_W6_3_LW_ZERO_LF_SHIFTS_TO_B10`: `ok9 = 0, ok10 = 1, ok6 = 0` (`pass = 1`).
     - `NEG_CTRL_W6_4_FINITE_L_MONOTONE`: `mb_L2 = 25, mb_L4 = 21, mb_L16 = 20, mb_Linf = 20` (`pass = 1`).
     - `NEG_CTRL_W6_5_REJECTS_B14_BOTH_TRACKS`: `w14 = 0, lw14 = 0` (`pass = 1`).
     - `NEG_CTRL_W6_6_HONEST_BETA6_OPEN`: `w6 = 0, lw6 = 0, peierls_def6 = 11.365943426179, sf_prodW6 = 2.078842384` (`pass = 1`).

---

## 2. 48-SM GB10 `r0` Polar-Projection Ablation (`evidence/wave6_r0_ablation/`)

Verbatim 4D-FFT Mayer & Chromatic Peierls outputs are archived in `evidence/wave6_r0_ablation/fft_b25000_r0_n3.txt`, `evidence/wave6_r0_ablation/fft_b12000_r0_n3.txt`, and `evidence/wave6_r0_ablation/fft_b6000_r0_n2.txt`, with hardware telemetry in `evidence/wave6_r0_ablation/wave6_telemetry.txt`:

| Ensemble (`rec15 = 0` polar) | Seeds Passed | Ozaki-3 Flips (`k=1..3`) | `k=0` `W11` | `k=1` `bSD` | `k=2` `bSD` | `k=3` `bSD` | `k=0` `d=0.165` `pLF` / `PwrapLF` | `k=0 -> k=2` `psiNL_nw` |
|---|---|---|---|---:|---:|---:|---:|---:|
| `beta = 25.0 (r0)` | `3/3` (`c0..c2`) | `0` across `9/9` levels | `0.917756` | `220.185` | `390.735` | `832.968` | `3.98e-2` / `1.000` | `3.28 -> 15121.6` |
| `beta = 12.0 (r0)` | `3/3` (`c0..c2`) | `0` across `9/9` levels | `0.822462` | `88.185` | `143.106` | `229.656` | `4.97e-1` / `1.000` | `8.07 -> 4195.3` |
| `beta = 6.0 (r0)` | `2/3` (`c0, c1`; `c2` `rc=85` parity abort) | `0` (`c0, c1`); `38` `L1` + `1` `L2` (`c2`) | `0.594390` (`n2`) | `21.813` | `21.720` | `7.092` | `9.27e-1` / `1.000` | `32.57 -> 1479.3` |

- **Physical & Numerical Lesson (`r0` vs. `rec15 = 1`):** Unlike Batch 3B's stochastic soft-Gaussian `rec15` (`18/18 PASS`, `0` Ozaki-3 flips at `beta = 6.0`, `bSD` flowing smoothly `6.00 -> 5.67 -> 5.33 -> 3.10`), deterministic polar projection (`r0`) causes `bSD` to blow up (`25 -> 833`, `12 -> 230`), inflates `psiNL_nw` up to `15,121.6` (`beta = 25`) and `2,204.0` (`beta = 6, k = 1`), and at `beta = 6.0` seed `c2` triggers the Ozaki-3 parity guard (`rc=85`, `38` flips at `L1`, `max_unit_L1 = 1415.662`, while hardware recorded `XID_DELTA=0`, `fault=0x00000000`).

---

## 3. Verification & Dual-Node Integrity Summary

| Artifact | Verification / Static Scan | SHA-256 / Parity |
|---|---|---|
| `src/su3_uv_floor_wave6_bridge.om` | `omega-inspector scan --strict`: `rc=0 CLEAN` (`60` fns, `max_regs=12`, `spill_regs=0`) | Source SHA-256 `76a3868735975b3ae516c7f0e4a59408dd9ff141e71efd1eabf426b165ed8361` |
| `evidence/wave6_r0_ablation/su3_uv_floor_wave6_bridge_spark.out` | `ALL_WAVE6_UV_GATES_PASS=1` (`6/6` negative controls `pass=1`) | Bit-exact stdout SHA-256 `d82fb0b7c3c71f89311f8ef50cb620d1038791d14b91c7f0e9cda26fc02fdd80` (`MacBook ARM64 == Spark AArch64`; Spark ELF `42,360 B`: `8f17827cbc9a0507bc83f580391ac6099e7858237ba5adf151bf69aa6fa062b3`) |
| `evidence/wave6_r0_ablation/wave6_telemetry.txt` | Pre/post VFIO telemetry (`PID_PRE=PID_POST=194864`, `NVIDIA_MODS=0`, `DMESG_BASE=DMESG_AFTER=1540`, `XID_DELTA=0`, `rc=85` from `b6000_r0_c2`) | `8/9` runs `FULL_WORKLOAD_GPU_PASS`; `1/9` (`b6000_r0_c2`) exited `rc=85` parity abort (`0` XIDs) |

```json
{
  "scope": "FULL_WORKLOAD_GPU_PASS",
  "gpu_verdict": "FULL_WORKLOAD_GPU_PASS",
  "workload_kind": "gemm",
  "payload_bytes": 40501248,
  "max_launch_payload_bytes": 10125312,
  "gemm_shape": "4x1536x1536x112",
  "xid_delta": 0,
  "nvidia_mods": 0,
  "pid_pre": 194864,
  "pid_post": 194864,
  "gpu_runs_passed": 8,
  "gpu_runs_rc85_parity_abort": 1,
  "gpu_runs_total": 9,
  "cpu_bridge_scope": "CPU_ONLY",
  "cpu_bridge_status": "PASS",
  "sorry_count": 0,
  "native_decide_count": 0,
  "broken_model_controls": [
    {"name": "NEG_CTRL_W6_1..6", "status": "PASS", "refuted": true}
  ]
}
```
