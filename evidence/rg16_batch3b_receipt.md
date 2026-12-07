# 4D SU(3) Yang-Mills 1-PFLOP GB10 16^4 -> 2^4 Multi-Seed RG Atlas — Batch 3B Receipt

- **Author:** M. Drake Stapleton (sole human author; AI verification harness disclosed via provenance notes)
- **Hardware / Execution Scope:** Live DGX Spark Blackwell GB10 (`48` SMs, pure-`OM-2` Zero-CUDA userspace VFIO v6, zero `nvidia.ko` / `NVIDIA_MODS=0`, `PID_PRE=194864`, `PID_POST=194864`), paired with pure-`OM-2` 4D-FFT Nonlocal Mayer & Chromatic Peierls post-processing on Grace ARM64.
- **GPU Verdict & Telemetry:** `FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=40501248`, `max_launch_payload_bytes=10125312`, `gemm_shape=4x1536x1536x112`, `XID_DELTA=0` (`XID_PRE=0`, `XID_POST=0`, `DMESG_BASE=1527`, `DMESG_AFTER=1538`), `NVIDIA_MODS=0`, `PID_PRE=194864`, `PID_POST=194864`, `fault=0x00000000`.
- **Run Count & Precision Parity:** **`18/18` live 48-SM GB10 runs `PASS`** (`6` ensembles x `3` independent seeds `c0, c1, c2`, `16^4 -> 8^4 -> 4^4 -> 2^4`, `54/54` coarse levels, **`0` Ozaki-3 sign/projection flips across all `54` coarse levels**, `max_path <= 3e-7`, `max_unit <= 7e-7`, `max_r <= 2e-7` vs. FP64 CPU oracle).
- **Self-Tests:** `evidence/rg16_batch3b/st16.txt` (`4/4` `PASS`, `ZERO_CONTACT_ASSERT max_direct_err=0.0000000`, `pos_ctrl_err=0.3506183`) and `evidence/rg16_batch3b/fft_selftest.txt` (`7/7` exact checks `PASS`).

---

## 1. Multi-Seed (`nConf = 3`) 16^4 -> 8^4 -> 4^4 -> 2^4 RG Atlas & Percolation Wall

All six 3-seed 4D-FFT Mayer & Chromatic Peierls outputs are archived verbatim in `evidence/rg16_batch3b/fft_b*_n3.txt`. Each run blocks `16^4` Wilson configurations through three `2x` Balaban-style HYP/heat-kernel steps (`scheme=hypHK_rec15`, except the `r0` polar-projection negative/ablation control at `beta = 48.0`) and measures effective couplings `bSD`, nonlocal Gaussian covariance decay (`Z_UV_IR`, `M_CT0`), quartic Mayer KP norm (`psiNL_nw`), and large-field percolation (`pLF`, `SmaxLF`, `PwrapLF`) at thresholds `d in {0.05, 0.10, 0.165, 0.25}`:

| Ensemble (`nConf=3`) | `k=0` `W11` (`16^4`) | `k=1` `bSD` (`8^4`) | `k=2` `bSD` (`4^4`) | `k=3` `bSD` (`2^4`) | `k=0` `d=0.165` `pLF` / `PwrapLF` | `k=1` `d=0.165` `pLF` / `PwrapLF` | `k=0` `psiNL_nw` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `beta=48.0 (r1)` | `0.957719` | `44.552` | `42.635` | `44.870` | `1.01e-4` / `0.000` | `5.43e-5` / `0.000` | `1.618` |
| `beta=48.0 (r0 polar)` | `0.957719` | `450.438` | `804.831` | `2052.301` | `1.01e-4` / `0.000` | `0.000` / `0.000` | `1.618` |
| `beta=26.0 (r1)` | `0.921008` | `24.482` | `22.813` | `22.521` | `3.15e-2` / **`0.000`** (`Smax=499`) | `2.68e-2` / **`0.000`** (`Smax=71`) | `2.875` |
| `beta=25.0 (r1)` | `0.917756` | `23.437` | `21.724` | `17.403` | `3.98e-2` / **`1.000`** (`Smax=8263`) | `3.69e-2` / **`1.000`** (`Smax=350`) | `3.279` |
| `beta=12.0 (r1)` | `0.822462` | `11.596` | `11.029` | `9.766` | `4.97e-1` / `1.000` (`Smax=64052`) | `4.66e-1` / `1.000` (`Smax=3966`) | `8.069` |
| `beta=6.0 (r1)` | `0.594216` | `5.666` | `5.328` | `3.100` | `9.27e-1` / `1.000` (`Smax=65536`) | `9.33e-1` / `1.000` (`Smax=4096`) | `31.050` |

### Key Empirical Findings & Honest Obstruction at `beta = 6.0`
1. **Sharp 3-Seed Percolation Wall Between `beta = 26` and `beta = 25` (`d = 0.165`):** At the Balaban small-field threshold `d = 0.165`, `beta = 26.0` has **`PwrapLF = 0.000`** on both `16^4` (`k = 0`, `SmaxLF = 499.3`) and `8^4` (`k = 1`, `SmaxLF = 71.3`), whereas stepping down to `beta = 25.0` immediately triggers **`PwrapLF = 1.000`** across all 3 seeds on both `16^4` (`SmaxLF = 8262.7`) and `8^4` (`SmaxLF = 349.7`).
2. **Why `beta = 6.0` Remains Strictly Open Under Single-Plaquette Small-Field Peierls:** At physical `beta = 6.0`, the large-field occupancy at `d = 0.165` is **`pLF = 92.7%`** (`k = 0`) and rises to **`93.3%`** (`k = 1`), **`96.5%`** (`k = 2`), and **`99.7%`** (`k = 3`), with `PwrapLF = 1.000` even at `d = 0.250` (`pLF = 78.2% -> 96.9%`), while `bSD` flows downward toward strong coupling (`6.003 -> 5.666 -> 5.328 -> 3.100`) and `psiNL_nw` grows from `31.05` (`k = 0`) to `198.47` (`k = 1`) and `372.42` (`k = 2`).
3. **Polar (`r0`) vs. Stochastic Soft-Gaussian (`r1`) Blocking Control:** The `beta = 48.0 (r0)` ablation confirms that deterministic polar projection drives `bSD` to explode (`47.96 -> 450.4 -> 804.8 -> 2052.3`) and destroys locality (`M_CT0 = 92.5`, `psiNL_nw = 21128.5` at `k = 2`), whereas `rec15` soft-Gaussian blocking preserves the physical running coupling (`47.96 -> 44.55 -> 42.64 -> 44.87`) and keeps `M_CT0 <= 2.84`.

---

## 2. Artifact Integrity & Static Scan Summary

| Artifact | Static Scan (`omega-inspector --strict`) | Spark Artifact / Telemetry |
|---|---|---|
| `src/su3_1pflop_canyon_rg16_gpu.om` | `rc=0 CLEAN` (`256` fns, `max_regs=24`, `spill_regs=1`) | Spark static ELF SHA-256 `3a019b047844e1a42cf45b260c49a149ebbdb3a55f89b88d684109e7149300e4` (`177,508 B`) |
| `src/su3_1pflop_canyon_fft_mayer.om` | `rc=0 CLEAN` (`256` fns, `max_regs=15`, `spill_regs=0`) | Spark static ELF SHA-256 `bdaff7e6f42a385d312889abda2aae2b1cb53cf04320df340f4fa83af4975133` (`161,796 B`) |
| `evidence/rg16_batch3b/batch3b_telemetry.txt` | Pre/post live telemetry | `18/18 PASS`, `0` Ozaki-3 flips / `54` levels, `PID_PRE=PID_POST=194864`, `NVIDIA_MODS=0`, `XID_DELTA=0` |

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
  "runs_passed": 18,
  "runs_total": 18,
  "ozaki3_flips": 0,
  "coarse_levels": 54
}
```
