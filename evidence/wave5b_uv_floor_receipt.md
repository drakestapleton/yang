# 4D SU(3) Yang-Mills UV Floor — Wave 5b Pure-OM-2 Lüscher–Weisz Symanzik & 32-Shell Schur Peierls Receipt

- **Author:** M. Drake Stapleton (sole human author; AI verification harness disclosed via provenance notes)
- **Hardware / Execution Scope:** `CPU_ONLY` (DGX Spark 20-core Grace ARM64 + Apple Silicon MacBook ARM64), `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A` (no GPU touched; strictly CPU-only zero-float exact rational verification at `SCALE = 10^12`).
- **Overall Receipt Status:** `PASS` (`CPU_ONLY`; GPU `NOT_RUN`)
- **Toolchain Purity:** 100% Pure Seeded Omega (`OM-2`, zero C, zero `gcc`, zero Python, zero CUDA, zero Monte Carlo, zero floating-point arithmetic).
- **Broken-Model Negative Controls:** `broken_model_controls: PASS` (`6/6` executed in `src/su3_uv_floor_wave5_lw_symanzik_and_peierls.om`, explicitly refuting `beta = 15` and physical `beta = 6.0` closure).

---

## 1. Honest Claim Scope Boundary

- **What IS verified deterministically (zero-float pure `OM-2`, `SCALE = 10^12`, fixed spacing `a > 0`):**
  1. **Pillar 5C — Lüscher–Weisz (`c_1 = -1/12`) vs. Standard Wilson Thomson Stiffening (`M_scope = 1, 2, 3`, `max_div_err = 0`):**
     - Across all three `M_scope` regimes, the Symanzik-improved Lüscher–Weisz action strictly stiffens the Gaussian quadratic form and slashes nonlinear remainders relative to Wilson:
       - `M_scope = 3`: `trace_gram` `3324223 -> 2609561` (`78.5%`), cubic `cub_c_x1000` `1111 -> 532` (`47.8%`), quartic `quart_c_x100` `10129 -> 3129` (`30.8%`), Haar Jacobian `jac_c_x100` `1651 -> 1019` (`61.7%`).
       - `M_scope = 2`: `tr_pct = 78.4%`, `cub_pct = 47.6%`, `quart_pct = 30.9%`, `jac_pct = 61.5%`.
       - `M_scope = 1`: `tr_pct = 74.4%`, `cub_pct = 40.0%`, `quart_pct = 23.4%`, `jac_pct = 55.4%`.
  2. **Pillar 5D — 32-Shell Schur-Complement Peierls & Coupled 4-Channel Closure (`evidence/su3_uv_floor_wave5b_spark.out`):**
     - **Standalone 32-Shell Schur Peierls (`mode = 1, bud = 1, delta = 5/4`):** `L = 2: min_beta = 37`, `L = 4: 34`, `L = 8: 31`, `L = 16: 29`, `L = 32 / inf: 28` (`delta = 1`: `L = 2: 47`, `L = 16: 36`, `L = inf: 35`).
     - **Relaxed Budget (`mode = 2, bud = 2, delta = 5/4`):** `L = 16: min_beta = 26`, `L = inf: 24` (`delta = 1, L = inf: 30`).
     - **Coupled Axial (`theta = 1/2, delta = 5/4`):** `L = 2: min_beta = 30`, `L = 4: 27`, `L = 8: 24`, `L = 16: 23`, `L = inf: 22` (`delta = 1`: `L = 2: 38`, `L = 16: 28`, `L = inf: 26`).
     - **Coupled `D_bdry = 504` 2-Species FP (`delta = 5/4`):** `L = 2: min_beta = 34`, `L = 4, 16, inf: min_beta = 33` (`delta = 1`: `L = 16: 34`, `L = inf: 33`).
  3. **6/6 Negative Controls (`ALL_WAVE5B_GATES_PASS=1`):**
     - `NEG_CTRL_W5B_1_LW_STRICTLY_STIFFENS_WILSON_ALLM`: `w_cub = 1111, lw_cub = 532, w_q = 10129, lw_q = 3129` (`pass = 1`).
     - `NEG_CTRL_W5B_2_TAMPER_LW_FLOW_BREAKS_ZERO_DIV`: `clean3 = 0, pert3 = 1, clean2 = 0, pert2 = 1` (`pass = 1`).
     - `NEG_CTRL_W5B_3_BAD_C1_NEG13_BREAKS_SOS`: `c1_lw_diag_x12 = 101, c1_bad_diag_x12 = 33` (`pass = 1`).
     - `NEG_CTRL_W5B_4_SCHUR_XLO_BOUNDED_AND_POS`: `xlo30_sc = 18494244159 < asym30_sc = 22222222222` (`pass = 1`).
     - `NEG_CTRL_W5B_5_32SH_REJECTS_BETA15`: `b15_ok = 0` (`pass = 1`).
     - `NEG_CTRL_W5B_6_HONEST_BETA6_OPEN`: `lw_sf6_sc = 974722222223, ax6_ok = 0, p6_ok = 0` (`pass = 1`).
- **What is NOT claimed (Explicit Open Boundaries):**
  - Physical coupling **`beta = 6.0`** remains **EXPLICITLY OPEN** (`ax6_ok = 0, p6_ok = 0`), as does the remaining crossover canyon and the Clay Millennium continuum limit `a -> 0`.

---

## 2. Verification & Dual-Node Parity Summary

| Artifact | Static Scan (`omega-inspector --strict`) | Dual-Node Verification (`MacBook ARM64 == Spark AArch64`) |
|---|---|---|
| `src/su3_uv_floor_wave5_lw_symanzik_and_peierls.om` | `rc=0 CLEAN` (`116` fns, `max_regs=18`, `spill_regs=1`) | Source SHA-256 `7004ca4a92f954d135d23c5ef01aa3490f065eecf8048e7e99246a16ebcb2ac0` |
| `evidence/su3_uv_floor_wave5b_spark.out` | Verbatim Spark output | Bit-exact stdout SHA-256 `d6abab93272a08d640eb3ec37a37214ae3ee200aae4ba33e4c6e6ec651515f8a` (`MacBook == Spark`, `ALL_WAVE5B_GATES_PASS=1`) |

```json
{
  "scope": "CPU_ONLY",
  "gpu_verdict": "NOT_RUN",
  "xid_delta": "N/A",
  "sorry_count": 0,
  "native_decide_count": 0,
  "broken_model_controls": [
    {"name": "NEG_CTRL_W5B_1..6", "status": "PASS", "refuted": true}
  ]
}
```
