-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-
  proofs/SU3MakeenkoMigdalM3Mathlib.lean

  First-Principles Mathlib Lean 4 Formalization of Milestone 3 of the Non-Perturbative
  4D SU(3) Makeenko–Migdal + Casimir–Laplacian Inverse-Preimage + Finite-Depth-3 Z^4
  Double Schwinger–Dyson Bootstrap directly on `PublicWilson.wilsonLaw su3GaugeGroup`.

  KEY FIRST-PRINCIPLES AUDIT FINDING & DUAL BRIDGE:
  1. Honest Audit of Paper #398 (`SysM3` with `br1 : R_ext ⪰ 0`):
     `R_ext = R_opp + 4 R_orth` contains `R_orth`, whose PSD positivity requires Diagonal-RP
     (valid on `[-N, N]^4` and `L = ∞`, obstructed on periodic even tori `(2M)^4` by the
     antipodal glide reflection `x_1 - x_2 ≡ M (mod 2M)`). Negative control `neg_ctrl_01` explicitly
     exhibits `R_opp = (1/9) M_0, R_orth = -(1/4) M_0` satisfying ALL Site-RP (`R_opp ⪰ 0`,
     `[[M_0, R_orth], [R_orth, R_opp]] ⪰ 0`) and ALL `B_3` `star(e_0)` Gram blocks yet having
     `R_ext = -(8/9) M_0 ≺ 0`.
  2. 100% Unconditional Zero-Diagonal-RP Periodic-Torus Bridge (`SysM3Torus` with `M_0 + R_ext ⪰ 0`):
     Replacing `R_ext ⪰ 0` with the unconditional `star(e_0)` sum-of-squares block
     `M_0 + R_ext ⪰ 0` proves `wilsonTorus_feasibleSysM3Torus` directly from Mathlib
     `PublicWilson.wilsonLaw su3GaugeGroup (evenSide M) β` with ZERO Diagonal-RP and ZERO
     extra hypotheses, yielding:
       - Unconditional periodic-torus `(2M)^4` (`2M ≥ 4`) two-sided canyon brackets across
         `β ∈ {1.50, 2.00, 2.80, 4.00, 5.70, 6.00}`, including the tightened `β = 6.0` ceiling
         `P_3(6.0) ≤ 160591411608000 / 180000000000000 < 0.892175` (`E[1 - P_3] ≥ 0.107825`,
         beating Paper #398's `0.892965` with 100% Zero-Diagonal-RP!).
       - Unconditional periodic-torus `(2M)^4` (`2M ≥ 8`) `t = 1` (2-edge) & `t = 2` (4-edge)
         plaquette-channel transfer contraction `C_c(1)/C_c(0) ≤ ρ_1 < 1`, `C_c(2)/C_c(0) ≤ ρ_2 < 1`
         across `β ∈ {0.50, 0.70, 0.80, 0.90, 1.00, 1.10}` (`ρ_1(1.00) ≤ 0.350`, `ρ_1(1.10) ≤ 0.692`,
         shattering Paper #390 `ADV_110`!) plus `t = 2` contraction at `β = 1.15` (`ρ_2 ≤ 0.968 < 1`).
  3. Exact Mathlib `ℝ` Lift of Paper #398 (`SysM3InfVol`, `R_ext ⪰ 0`, reaching `β = 1.18`):
     Wired cleanly under explicit `hRext_psd` (valid on `L = ∞` / `[-N, N]^4`), certifying
     `ρ_1(1.00) ≤ 0.288`, `ρ_1(1.10) ≤ 0.519`, `ρ_1(1.15) ≤ 0.756`, `ρ_1(1.18) ≤ 0.972`.

  Honest Boundaries: Single-plaquette `t = 1, 2` transfer contraction does NOT imply the
  full-Hilbert-space spectral gap `Δ` (`neg_ctrl_07`; unconditional Mathlib full-Hilbert-space
  ceiling remains `β ≤ 0.451` in `SU3CasimirW1TightGap.lean`), and the Clay Millennium
  continuum limit (`a → 0`) remains explicitly OPEN.

  Zero `sorry`, zero `native_decide`, strictly standard core axioms.

  Author: M. Drake Stapleton (AIEN / Omega Principia, ORCID 0009-0002-6890-7111)
-/

import SU3MakeenkoMigdalMathlib
import SU3MakeenkoMigdalM3Depth2

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology Real Set
open YangMills.FundamentalSU3 YangMills.SU3Weingarten
open YangMills.SU3Transfer YangMills.PlaquetteTransfer
open YangMills.SU3Peierls YangMills.SU3W1Gap YangMills.SU3W1TightGap
open YangMills.SU3MakeenkoMigdal
open scoped BigOperators Matrix Matrix.Norms.Frobenius ComplexConjugate ENNReal

namespace YangMills.SU3MakeenkoMigdalM3

noncomputable section

/-! ### Section 4D: 2-Edge `t = 1` & 4-Edge `t = 2` Contraction Bridge (`SysM3Torus` Unconditional `0.50..1.10/1.15` & `SysM3InfVol` `hRext_psd` to `1.18`)

Here I close the full first-principles bridge from Mathlib `PublicWilson.wilsonLaw su3GaugeGroup (evenSide M) β`
directly into ALL `104` exact Cholesky certificates in `SU3MakeenkoMigdalM3Certs.lean`:
1. Exact arbitrary-edge first-order plaquette Schwinger–Dyson (`torusExpect_z4_sd_x`) and `2`-edge / `4`-edge
   double-SD contraction inequalities `|torusCc M β 1| ≤ (β²/64) E[(z4F2 - 1/2)²]` and
   `|torusCc M β 2| ≤ (β²/64) E[(z4F4 - 1/2)²]` (`wilsonTorus_cc1_le_half_sq`, `wilsonTorus_cc2_le_half_sq`).
2. Decidable `380`-pair off-diagonal double-SD cleanliness (`z4OffDiagClean_all_380`), `E[k_0]` & `E[k_0²]`
   certificate extraction (`torusEk0_bounds_of_m3_certs`), and 60-neighbor `B_1` + Schur assembly
   (`wilsonTorus_b2_and_schur_of_b1Witness`).
3. Unified `objGapM3` contraction bridge (`z4_fm_half_sq_le`, `wilsonTorus_contraction_of_objGapM3`).
4. **Headline Unconditional Periodic-Torus `(2M)⁴` Theorem (`su3_torus_unconditional_m3_contraction_050_to_110`):**
   ZERO Diagonal-RP, ZERO `R_ext ⪰ 0` — all `9` Depth-(2,1) plaquette brackets `β ∈ {0.50..1.20}`, strict `t = 1`
   and `t = 2` single-plaquette contraction across `β ∈ {0.50, 0.70, 0.80, 0.90, 1.00, 1.10}`, plus strict `t = 2`
   contraction at `β = 1.15` (`r₂ < 0.968 < 1`).
5. **Headline Paper `#398` Conditional `SysM3InfVol` Lift (`su3_infvol_m3_contraction_to_118_of_rext_psd`):**
   explicitly assuming `hRext_psd`, certifies all `5` brackets (`β ∈ {1.00, 1.10, 1.15, 1.18, 6.00}`) and strict
   `t = 1, 2` single-plaquette contraction all the way to `β = 1.18` (`r₁ < 0.972 < 1`, `r₂ < 0.917 < 1`). -/

private lemma int_div_cast_real {n d : Int} (hd : 0 < d) (hdiv : d ∣ n) :
    ((n / d : Int) : ℝ) = (n : ℝ) / (d : ℝ) := by
  rcases hdiv with ⟨q, rfl⟩
  rw [Int.mul_ediv_cancel_left q hd.ne']
  push_cast
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp [hdR]

private lemma torusExpect_finset_sum {ι : Type*} (M : ℕ+) (β : ℝ) (s : Finset ι)
    (f : ι → Configuration su3GaugeGroup (evenSide M) → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    torusExpect M β (fun U => ∑ i ∈ s, f i U) = ∑ i ∈ s, torusExpect M β (f i) := by
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  unfold torusExpect
  exact MeasureTheory.integral_finsetSum s fun i hi =>
    (hf i hi).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma z4EPVal_z4P0 (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) :
    z4EPVal M U z4P0 = torusPlaq M U 0 := by
  simpa only [z4StarPlaq_zero] using z4EPVal_starP0_eq_torusPlaq M U 0

/-- Edge force `F(ep, k) = (1/3) Re Tr(K(rp) * K_tot(rp.baseEdge))` attached to edge `k` of plaquette `ep`. -/
def z4EdgeForce (M : ℕ+) (ep : Z4EdgePlaq) (k : Fin 4)
    (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
  let rp := z4Rebase ep k
  (su3K (z4EPVal M U rp) * edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir).trace.re / 3

lemma z4EdgeForce_continuous (M : ℕ+) (ep : Z4EdgePlaq) (k : Fin 4) :
    Continuous (z4EdgeForce M ep k) := by
  let rp := z4Rebase ep k
  have cK : Continuous (fun U => su3K (z4EPVal M U rp)) := su3K_continuous.comp (z4EPVal_continuous M rp)
  have cKt : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      edgeStarKtot U (embedSite M rp.x) rp.μ rp.ν rp.negDir) :=
    continuous_finsetSum _ fun γ _ => su3K_continuous.comp
      ((torusPlaq_continuous M γ).comp (edgeDirSym_continuous M (embedSite M rp.x) rp.μ rp.ν rp.negDir))
  exact (Complex.continuous_re.comp ((cK.mul cKt).matrix_trace)).div_const 3

lemma su3X_z4Rebase_eq (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M))
    (ep : Z4EdgePlaq) (k : Fin 4) :
    su3X (z4EPVal M U ep) = su3X (z4EPVal M U (z4Rebase ep k)) := by
  rw [z4Rebase_eq M U ep k]
  cases z4RebaseIsInv ep k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [su3X_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
  · simp only [↓reduceIte]
    rw [su3X_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul, su3X_inv]

lemma su3K0_z4Rebase_eq (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M))
    (ep : Z4EdgePlaq) (k : Fin 4) :
    su3K0 (z4EPVal M U ep) = su3K0 (z4EPVal M U (z4Rebase ep k)) := by
  unfold su3K0
  rw [z4Rebase_eq M U ep k]
  have hconj (g Q : G3) : (su3K (g * Q * g⁻¹) * su3K (g * Q * g⁻¹)).trace = (su3K Q * su3K Q).trace := by
    rw [su3K_conj]
    calc (su3Mat g * su3K Q * star (su3Mat g) * (su3Mat g * su3K Q * star (su3Mat g))).trace
        = (su3Mat g * su3K Q * (star (su3Mat g) * su3Mat g) * su3K Q * star (su3Mat g)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (su3Mat g * su3K Q * su3K Q * star (su3Mat g)).trace := by
            rw [su3Mat_star_mul, Matrix.mul_one]
      _ = (star (su3Mat g) * (su3Mat g * su3K Q * su3K Q)).trace := by rw [Matrix.trace_mul_comm]
      _ = ((star (su3Mat g) * su3Mat g) * (su3K Q * su3K Q)).trace := by simp only [Matrix.mul_assoc]
      _ = (su3K Q * su3K Q).trace := by rw [su3Mat_star_mul, Matrix.one_mul]
  cases z4RebaseIsInv ep k
  · simp only [Bool.false_eq_true, ↓reduceIte, hconj]
  · simp only [↓reduceIte, hconj, su3K_inv, neg_mul, mul_neg, neg_neg]

lemma z4EdgeForce_eq_k0_add_sum (M : ℕ+) (ep : Z4EdgePlaq) (hμν : ep.μ ≠ ep.ν) (k : Fin 4)
    (U : Configuration su3GaugeGroup (evenSide M)) :
    z4EdgeForce M ep k U = su3K0 (z4EPVal M U ep) +
      ∑ γ : Fin 5, (su3K (z4EPVal M U (z4Rebase ep k)) *
        su3K (z4EPVal M U (z4StarPlaq (z4Rebase ep k) γ.succ))).trace.re / 3 := by
  unfold z4EdgeForce; dsimp only
  set rp := z4Rebase ep k
  have hrp_ne : rp.μ ≠ rp.ν := z4Rebase_mu_ne_nu hμν k
  rw [edgeStarKtot_eq_z4StarPlaq rp hrp_ne U, Fin.sum_univ_succ, z4StarPlaq_zero,
    mul_add, Matrix.trace_add, Complex.add_re, add_div,
    Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
  change su3K0 (z4EPVal M U rp) + _ = su3K0 (z4EPVal M U ep) + _
  rw [su3K0_z4Rebase_eq M U ep k]

/-- Exact base-link first-order plaquette Schwinger–Dyson identity for any `(0, 0)`-independent continuous `φ`. -/
lemma torusExpect_base_sd_x (M : ℕ+) (β : ℝ)
    {φ : Configuration su3GaugeGroup (evenSide M) → ℝ} (cφ : Continuous φ)
    (hφ_indep : ∀ U u, φ (Function.update U (0, 0) u) = φ U) :
    torusExpect M β (fun U => φ U * su3X (torusPlaq M U 0)) =
      (β / 8 : ℝ) * torusExpect M β (fun U =>
        φ U * ((su3K (torusPlaq M U 0) * ∑ α : Fin 6, su3K (torusPlaq M U α)).trace.re / 3)) := by
  have cKtot : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => ∑ α : Fin 6, su3K (torusPlaq M U α)) :=
    continuous_finsetSum _ fun α _ => su3K_continuous.comp (torusPlaq_continuous M α)
  have cF1 : Continuous (fun U => φ U * su3X (torusPlaq M U 0)) :=
    cφ.mul (su3X_continuous.comp (torusPlaq_continuous M 0))
  have cF2 : Continuous (fun U => φ U * ((su3K (torusPlaq M U 0) * ∑ α : Fin 6, su3K (torusPlaq M U α)).trace.re / 3)) :=
    cφ.mul ((Complex.continuous_re.comp (((su3K_continuous.comp (torusPlaq_continuous M 0)).mul cKtot).matrix_trace)).div_const 3)
  have cDiff : Continuous (fun U =>
      8 * (φ U * su3X (torusPlaq M U 0)) -
      β * (φ U * ((su3K (torusPlaq M U 0) * ∑ α : Fin 6, su3K (torusPlaq M U α)).trace.re / 3))) :=
    (continuous_const.mul cF1).sub (continuous_const.mul cF2)
  have hzero : torusExpect M β (fun U =>
      8 * (φ U * su3X (torusPlaq M U 0)) -
      β * (φ U * ((su3K (torusPlaq M U 0) * ∑ α : Fin 6, su3K (torusPlaq M U α)).trace.re / 3))) = 0 := by
    rw [torusExpect_eq_div M β cDiff, wilsonInt_split_baseEdge M β cDiff]
    have hinner (V : {e : Site (evenSide M) × Axis // e ≠ (0, 0)} → G3) :
        (∫ u : G3, (8 * (φ (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩) *
              su3X (torusPlaq M (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩) 0)) -
            β * (φ (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩) *
              ((su3K (torusPlaq M (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩) 0) *
                ∑ α : Fin 6, su3K (torusPlaq M (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩) α)).trace.re / 3))) *
          singleLinkWeight β (torusStaple M (fun e => if h : e = (0, 0) then 1 else V ⟨e, h⟩)) u ∂su3Haar) = 0 := by
      let putBase (u : G3) : Configuration su3GaugeGroup (evenSide M) :=
        fun e => if h : e = (0, 0) then u else V ⟨e, h⟩
      have hupd (u : G3) : Function.update (putBase u) (0, 0) 1 = putBase 1 := by
        funext e; by_cases h : e = (0, 0)
        · subst h; simp [putBase]
        · simp [putBase, h]
      have hφ_c (u : G3) : φ (putBase u) = φ (putBase 1) := by rw [← hupd u, hφ_indep]
      have hst (u : G3) : torusStaple M (putBase u) = torusStaple M (putBase 1) := by
        rw [← hupd u, torusStaple_update_base]
      have hpl (u : G3) (α : Fin 6) : torusPlaq M (putBase u) α = u * torusStaple M (putBase 1) α := by
        unfold torusPlaq; rw [hst u]; change (if h : (0, 0) = (0, 0) then u else _) * _ = _; rw [dif_pos rfl]
      have hpt (u : G3) :
          (8 * (φ (putBase u) * su3X (torusPlaq M (putBase u) 0)) -
            β * (φ (putBase u) * ((su3K (torusPlaq M (putBase u) 0) *
              ∑ α : Fin 6, su3K (torusPlaq M (putBase u) α)).trace.re / 3))) *
          singleLinkWeight β (torusStaple M (putBase 1)) u =
          φ (putBase 1) * ((8 * su3X (u * torusStaple M (putBase 1) 0) -
            (β / 3) * (su3K (u * torusStaple M (putBase 1) 0) *
              ∑ α : Fin 6, su3K (u * torusStaple M (putBase 1) α)).trace.re) *
            singleLinkWeight β (torusStaple M (putBase 1)) u) := by
        simp_rw [hφ_c, hpl]; ring
      change (∫ u : G3, (8 * (φ (putBase u) * su3X (torusPlaq M (putBase u) 0)) -
            β * (φ (putBase u) * ((su3K (torusPlaq M (putBase u) 0) *
              ∑ α : Fin 6, su3K (torusPlaq M (putBase u) α)).trace.re / 3))) *
          singleLinkWeight β (torusStaple M (putBase 1)) u ∂su3Haar) = 0
      simp_rw [hpt]
      rw [integral_const_mul, (su3_single_link_sd_c1_and_force_sq β (torusStaple M (putBase 1))).1, mul_zero]
    simp_rw [hinner, mul_zero, integral_zero, zero_div]
  rw [torusExpect_sub M β
      (F := fun U => 8 * (φ U * su3X (torusPlaq M U 0)))
      (G := fun U => β * (φ U * ((su3K (torusPlaq M U 0) * ∑ α : Fin 6, su3K (torusPlaq M U α)).trace.re / 3)))
      (continuous_const.mul cF1) (continuous_const.mul cF2),
    torusExpect_const_mul, torusExpect_const_mul] at hzero
  linarith

/-- Arbitrary-edge first-order plaquette Schwinger–Dyson identity. -/
lemma torusExpect_edge_sd_x (M : ℕ+) (β : ℝ)
    (x : Site (evenSide M)) {μ ν : Axis} (hμν : μ ≠ ν) (negDir : Bool)
    {φ : Configuration su3GaugeGroup (evenSide M) → ℝ} (cφ : Continuous φ)
    (hφ_indep : ∀ U u, φ (Function.update U (x, μ) u) = φ U) :
    torusExpect M β (fun U => φ U * su3X (plaqAtEdge U x μ ν negDir)) =
      (β / 8 : ℝ) * torusExpect M β (fun U =>
        φ U * ((su3K (plaqAtEdge U x μ ν negDir) * edgeStarKtot U x μ ν negDir).trace.re / 3)) := by
  let φ' (U : Configuration su3GaugeGroup (evenSide M)) : ℝ := φ (edgeDirSymInv x μ ν negDir U)
  have cφ' : Continuous φ' := cφ.comp (edgeDirSymInv_continuous M x μ ν negDir)
  have hφ'_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      φ' (Function.update U (0, 0) u) = φ' U := by
    dsimp only [φ']; rw [edgeDirSymInv_update_base x hμν negDir U u, hφ_indep]
  have hL : torusExpect M β (fun U => φ U * su3X (plaqAtEdge U x μ ν negDir)) =
      torusExpect M β (fun U => φ' U * su3X (torusPlaq M U 0)) := by
    have c1 : Continuous (fun U => φ' U * su3X (torusPlaq M U 0)) :=
      cφ'.mul (su3X_continuous.comp (torusPlaq_continuous M 0))
    rw [← torusExpect_edgeDirSym M β x μ ν negDir c1]
    refine congrArg (torusExpect M β) (funext fun U => ?_)
    dsimp only [φ']; rw [torusPlaq_zero_edgeDirSym x hμν negDir U, edgeDirSym_left_inv]
  have hR : torusExpect M β (fun U => φ U * ((su3K (plaqAtEdge U x μ ν negDir) * edgeStarKtot U x μ ν negDir).trace.re / 3)) =
      torusExpect M β (fun U => φ' U * ((su3K (torusPlaq M U 0) * ∑ α : Fin 6, su3K (torusPlaq M U α)).trace.re / 3)) := by
    have c2 : Continuous (fun U => φ' U * ((su3K (torusPlaq M U 0) * ∑ α : Fin 6, su3K (torusPlaq M U α)).trace.re / 3)) :=
      cφ'.mul ((Complex.continuous_re.comp (((su3K_continuous.comp (torusPlaq_continuous M 0)).mul
        (continuous_finsetSum _ fun α _ => su3K_continuous.comp (torusPlaq_continuous M α))).matrix_trace)).div_const 3)
    rw [← torusExpect_edgeDirSym M β x μ ν negDir c2]
    refine congrArg (torusExpect M β) (funext fun U => ?_)
    dsimp only [φ', edgeStarKtot]; rw [torusPlaq_zero_edgeDirSym x hμν negDir U, edgeDirSym_left_inv]
  rw [hL, hR]; exact torusExpect_base_sd_x M β cφ' hφ'_indep

/-- Rebased `Z4EdgePlaq` first-order plaquette Schwinger–Dyson identity. -/
lemma torusExpect_z4_sd_x (M : ℕ+) (β : ℝ) (ep : Z4EdgePlaq) (hμν : ep.μ ≠ ep.ν) (k : Fin 4)
    {φ : Configuration su3GaugeGroup (evenSide M) → ℝ} (cφ : Continuous φ)
    (hφ_indep : ∀ U u, φ (Function.update U (embedEdge M (z4EPEdge ep k)) u) = φ U) :
    torusExpect M β (fun U => φ U * su3X (z4EPVal M U ep)) =
      (β / 8 : ℝ) * torusExpect M β (fun U => φ U * z4EdgeForce M ep k U) := by
  let rp := z4Rebase ep k
  have hbase : embedEdge M (z4EPEdge ep k) = (embedSite M rp.x, rp.μ) := by
    rw [← z4Rebase_baseEdge ep k]; unfold z4EPEdge embedEdge; cases rp.negDir <;> rfl
  have hφ' : ∀ U u, φ (Function.update U (embedSite M rp.x, rp.μ) u) = φ U := by
    rw [← hbase]; exact hφ_indep
  have hrew : (fun U => φ U * su3X (z4EPVal M U ep)) = fun U => φ U * su3X (plaqAtEdge U (embedSite M rp.x) rp.μ rp.ν rp.negDir) :=
    funext fun U => by rw [su3X_z4Rebase_eq M U ep k]; rfl
  rw [hrew]
  exact torusExpect_edge_sd_x M β (embedSite M rp.x) (z4Rebase_mu_ne_nu hμν k) rp.negDir cφ hφ'

/-- Spatial plaquettes at Euclidean times `t = 1` and `t = 2` on `ℤ⁴`. -/
def z4P0_t1 : Z4EdgePlaq := ⟨⟨0, 0, 0, 1⟩, 0, 1, false⟩
def z4P0_t2 : Z4EdgePlaq := ⟨⟨0, 0, 0, 2⟩, 0, 1, false⟩

/-- `2`-edge (`t = 1`) and `4`-edge (`t = 2`) averaged plaquette forces around `z4P0`. -/
def z4F2 (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
  (1 / 2 : ℝ) * (z4EdgeForce M z4P0 0 U + z4EdgeForce M z4P0 2 U)

def z4F4 (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
  (1 / 4 : ℝ) * ∑ k : Fin 4, z4EdgeForce M z4P0 k U

lemma z4F2_continuous (M : ℕ+) : Continuous (z4F2 M) :=
  continuous_const.mul ((z4EdgeForce_continuous M z4P0 0).add (z4EdgeForce_continuous M z4P0 2))

lemma z4F4_continuous (M : ℕ+) : Continuous (z4F4 M) :=
  continuous_const.mul (continuous_finsetSum _ fun k _ => z4EdgeForce_continuous M z4P0 k)

private def z4Swap01T1Site (s : Z4Site) : Z4Site := ⟨s.x1, s.x0, s.x2, s.x3 + 1⟩
private def z4Swap01T1Plaq (ep : Z4EdgePlaq) : Z4EdgePlaq :=
  ⟨z4Swap01T1Site ep.x, z4SwapAxis 0 1 ep.μ, z4SwapAxis 0 1 ep.ν, ep.negDir⟩

private def z4ShiftT2Site (s : Z4Site) : Z4Site := ⟨s.x0, s.x1, s.x2, s.x3 + 2⟩
private def z4ShiftT2Plaq (ep : Z4EdgePlaq) : Z4EdgePlaq :=
  ⟨z4ShiftT2Site ep.x, ep.μ, ep.ν, ep.negDir⟩

private lemma z4EPVal_edgeDirSym_t1 (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) (ep : Z4EdgePlaq) :
    z4EPVal M (edgeDirSym (Pi.single 3 1) 1 0 false U) ep = z4EPVal M U (z4Swap01T1Plaq ep) := by
  let σ : Equiv.Perm Axis := axisPerm01 1 0
  have hσ_eq (a : Axis) : σ a = z4SwapAxis 0 1 a := by fin_cases a <;> decide
  have hσ_symm (a : Axis) : σ.symm a = z4SwapAxis 0 1 a := by
    have hinv : σ (z4SwapAxis 0 1 a) = a := by fin_cases a <;> decide
    exact (Equiv.symm_apply_eq σ).mpr hinv.symm
  have hsite (s : Z4Site) : permSite σ (embedSite M s) + Pi.single 3 1 = embedSite M (z4Swap01T1Site s) := by
    funext a
    simp only [Pi.add_apply, permSite, hσ_symm]
    fin_cases a
    · change (s.x1 : ZMod (evenSide M).val) + (Pi.single 3 1 : Site (evenSide M)) 0 =
        (s.x1 : ZMod (evenSide M).val)
      rw [Pi.single_eq_of_ne (by decide : (0 : Axis) ≠ 3)]; exact add_zero _
    · change (s.x0 : ZMod (evenSide M).val) + (Pi.single 3 1 : Site (evenSide M)) 1 =
        (s.x0 : ZMod (evenSide M).val)
      rw [Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 3)]; exact add_zero _
    · change (s.x2 : ZMod (evenSide M).val) + (Pi.single 3 1 : Site (evenSide M)) 2 =
        (s.x2 : ZMod (evenSide M).val)
      rw [Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 3)]; exact add_zero _
    · change (s.x3 : ZMod (evenSide M).val) + (Pi.single 3 1 : Site (evenSide M)) 3 =
        ((s.x3 + 1 : Int) : ZMod (evenSide M).val)
      rw [Pi.single_eq_same, Int.cast_add, Int.cast_one]
  have hp_add (x y : Site (evenSide M)) : permSite σ (x + y) = permSite σ x + permSite σ y := by
    funext a; rfl
  have hp_sub (x y : Site (evenSide M)) : permSite σ (x - y) = permSite σ x - permSite σ y := by
    funext a; rfl
  have hp_single (k : Axis) : permSite σ (Pi.single k 1 : Site (evenSide M)) = Pi.single (z4SwapAxis 0 1 k) 1 := by
    have h0 : permSite σ (0 : Site (evenSide M)) = 0 := funext fun _ => rfl
    rw [← hσ_eq]; simpa only [zero_add, h0] using permSite_single σ (0 : Site (evenSide M)) k
  have hcfg (y : Site (evenSide M)) (κ : Axis) :
      edgeDirSym (Pi.single 3 1) 1 0 false U (y, κ) = U (permSite σ y + Pi.single 3 1, z4SwapAxis 0 1 κ) := by
    unfold edgeDirSym; simp only [Bool.false_eq_true, ↓reduceIte, permConfig, shiftVec_apply]
    change U (permSite σ y + Pi.single 3 1, σ κ) = _; rw [hσ_eq]
  unfold z4EPVal plaqAtEdge z4Swap01T1Plaq
  cases ep.negDir
  · simp only [Bool.false_eq_true, ↓reduceIte, hcfg, hp_add, hp_single]
    have ha (k : Axis) : permSite σ (embedSite M ep.x) + Pi.single (z4SwapAxis 0 1 k) 1 + Pi.single 3 1 =
        embedSite M (z4Swap01T1Site ep.x) + Pi.single (z4SwapAxis 0 1 k) 1 := by
      rw [← hsite ep.x]; abel
    rw [hsite ep.x, ha ep.μ, ha ep.ν]
  · simp only [↓reduceIte, hcfg, hp_add, hp_sub, hp_single]
    have ha1 : permSite σ (embedSite M ep.x) + Pi.single (z4SwapAxis 0 1 ep.μ) 1 -
          Pi.single (z4SwapAxis 0 1 ep.ν) 1 + Pi.single 3 1 =
        embedSite M (z4Swap01T1Site ep.x) + Pi.single (z4SwapAxis 0 1 ep.μ) 1 -
          Pi.single (z4SwapAxis 0 1 ep.ν) 1 := by
      rw [← hsite ep.x]; abel
    have ha2 : permSite σ (embedSite M ep.x) - Pi.single (z4SwapAxis 0 1 ep.ν) 1 + Pi.single 3 1 =
        embedSite M (z4Swap01T1Site ep.x) - Pi.single (z4SwapAxis 0 1 ep.ν) 1 := by
      rw [← hsite ep.x]; abel
    rw [hsite ep.x, ha1, ha2]

private lemma z4EPVal_shiftVec_t2 (M : ℕ+) (U : Configuration su3GaugeGroup (evenSide M)) (ep : Z4EdgePlaq) :
    z4EPVal M (shiftVec (Pi.single 3 2) U) ep = z4EPVal M U (z4ShiftT2Plaq ep) := by
  have hsite (s : Z4Site) : embedSite M s + Pi.single 3 2 = embedSite M (z4ShiftT2Site s) := by
    funext a
    simp only [Pi.add_apply]
    fin_cases a
    · change (s.x0 : ZMod (evenSide M).val) + (Pi.single 3 2 : Site (evenSide M)) 0 =
        (s.x0 : ZMod (evenSide M).val)
      rw [Pi.single_eq_of_ne (by decide : (0 : Axis) ≠ 3)]; exact add_zero _
    · change (s.x1 : ZMod (evenSide M).val) + (Pi.single 3 2 : Site (evenSide M)) 1 =
        (s.x1 : ZMod (evenSide M).val)
      rw [Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 3)]; exact add_zero _
    · change (s.x2 : ZMod (evenSide M).val) + (Pi.single 3 2 : Site (evenSide M)) 2 =
        (s.x2 : ZMod (evenSide M).val)
      rw [Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 3)]; exact add_zero _
    · change (s.x3 : ZMod (evenSide M).val) + (Pi.single 3 2 : Site (evenSide M)) 3 =
        ((s.x3 + 2 : Int) : ZMod (evenSide M).val)
      rw [Pi.single_eq_same, Int.cast_add, Int.cast_ofNat]
  unfold z4EPVal plaqAtEdge z4ShiftT2Plaq
  cases ep.negDir
  · simp only [Bool.false_eq_true, ↓reduceIte, shiftVec_apply]
    have ha (k : Axis) : embedSite M ep.x + Pi.single k 1 + Pi.single 3 2 =
        embedSite M (z4ShiftT2Site ep.x) + Pi.single k 1 := by rw [← hsite ep.x]; abel
    rw [hsite ep.x, ha ep.μ, ha ep.ν]
  · simp only [↓reduceIte, shiftVec_apply]
    have ha1 : embedSite M ep.x + Pi.single ep.μ 1 - Pi.single ep.ν 1 + Pi.single 3 2 =
        embedSite M (z4ShiftT2Site ep.x) + Pi.single ep.μ 1 - Pi.single ep.ν 1 := by rw [← hsite ep.x]; abel
    have ha2 : embedSite M ep.x - Pi.single ep.ν 1 + Pi.single 3 2 =
        embedSite M (z4ShiftT2Site ep.x) - Pi.single ep.ν 1 := by rw [← hsite ep.x]; abel
    rw [hsite ep.x, ha1, ha2]

private lemma torusExpect_var_le_sq_sub (M : ℕ+) (β c : ℝ)
    {F : Configuration su3GaugeGroup (evenSide M) → ℝ} (cF : Continuous F) :
    torusExpect M β (fun U => (F U - torusExpect M β F) ^ 2) ≤
      torusExpect M β (fun U => (F U - c) ^ 2) := by
  set μ : ℝ := torusExpect M β F
  have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
      (F U - c) ^ 2 = (F U - μ) ^ 2 + (2 * (μ - c) * (F U - μ) + (μ - c) ^ 2) := by ring
  have h1 : torusExpect M β (fun U => (F U - c) ^ 2) =
      torusExpect M β (fun U => (F U - μ) ^ 2) +
        (2 * (μ - c) * torusExpect M β (fun U => F U - μ) + (μ - c) ^ 2) := by
    rw [show (fun U => (F U - c) ^ 2) = fun U => (F U - μ) ^ 2 + (2 * (μ - c) * (F U - μ) + (μ - c) ^ 2) from funext hpt,
      torusExpect_add M β (F := fun U => (F U - μ) ^ 2)
        (G := fun U => 2 * (μ - c) * (F U - μ) + (μ - c) ^ 2)
        ((cF.sub continuous_const).pow 2)
        ((continuous_const.mul (cF.sub continuous_const)).add continuous_const),
      torusExpect_add M β (F := fun U => 2 * (μ - c) * (F U - μ)) (G := fun _ => (μ - c) ^ 2)
        (continuous_const.mul (cF.sub continuous_const)) continuous_const,
      torusExpect_const_mul, torusExpect_const]
  have hmean : torusExpect M β (fun U => F U - μ) = 0 := by
    rw [torusExpect_sub M β cF continuous_const, torusExpect_const]; dsimp only [μ]; ring
  rw [hmean, mul_zero, zero_add] at h1
  nlinarith [sq_nonneg (μ - c)]

private lemma torusSpatialPlaq_eq_z4EPVal (M : ℕ+) (t : Nat) (U : Configuration su3GaugeGroup (evenSide M)) :
    torusSpatialPlaq M (t : ZMod (evenSide M).val) U =
      su3X (z4EPVal M U ⟨⟨0, 0, 0, Int.ofNat t⟩, 0, 1, false⟩) := by
  unfold torusSpatialPlaq z4EPVal plaqAtEdge plaquette
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hsite : embedSite M ⟨0, 0, 0, Int.ofNat t⟩ = Pi.single 3 (t : ZMod (evenSide M).val) := by
    funext a
    fin_cases a
    · change ((0 : Int) : ZMod (evenSide M).val) = (Pi.single 3 (t : ZMod (evenSide M).val) : Site (evenSide M)) 0
      rw [Pi.single_eq_of_ne (by decide : (0 : Axis) ≠ 3)]; exact Int.cast_zero
    · change ((0 : Int) : ZMod (evenSide M).val) = (Pi.single 3 (t : ZMod (evenSide M).val) : Site (evenSide M)) 1
      rw [Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 3)]; exact Int.cast_zero
    · change ((0 : Int) : ZMod (evenSide M).val) = (Pi.single 3 (t : ZMod (evenSide M).val) : Site (evenSide M)) 2
      rw [Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 3)]; exact Int.cast_zero
    · change ((Int.ofNat t : Int) : ZMod (evenSide M).val) = (Pi.single 3 (t : ZMod (evenSide M).val) : Site (evenSide M)) 3
      rw [Pi.single_eq_same]; exact Int.cast_natCast t
  rw [hsite]; simp only [mul_assoc]

private lemma z4EdgeForce_indep_of_not_mem {M : ℕ+} (hM : 4 ≤ M.val)
    {ep : Z4EdgePlaq} (hμν : ep.μ ≠ ep.ν) (k : Fin 4)
    (hStarBox : z4StarInBox (z4Rebase ep k) = true)
    {e : Z4Edge} (heBox : z4InBox e.s = true)
    (hnot : (z4StarEdges (z4Rebase ep k)).contains e = false)
    (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
    z4EdgeForce M ep k (Function.update U (embedEdge M e) u) = z4EdgeForce M ep k U := by
  unfold z4EdgeForce; dsimp only
  set rp := z4Rebase ep k
  have hrp_ne : rp.μ ≠ rp.ν := z4Rebase_mu_ne_nu hμν k
  have hnot_rp : (z4EPEdges rp).contains e = false := by
    rw [z4_contains_false_iff] at hnot ⊢
    intro hmem; apply hnot
    unfold z4StarEdges; rw [z4StarPlaq_zero]; simp [hmem]
  have h1 := z4EPVal_indep hM (z4StarInBox_imp_self hStarBox) heBox hnot_rp U u
  have h2 := edgeStarKtot_indep_of_not_mem hM hrp_ne hStarBox heBox hnot U u
  rw [h1, h2]

private lemma z4_t1_geom_checks :
    z4EPInBox z4P0 = true ∧ z4EPInBox z4P0_t1 = true ∧
    z4StarInBox (z4Rebase z4P0 0) = true ∧ z4StarInBox (z4Rebase z4P0 2) = true ∧
    (z4EPEdges z4P0_t1).contains (z4EPEdge z4P0 0) = false ∧
    (z4EPEdges z4P0_t1).contains (z4EPEdge z4P0 2) = false ∧
    (z4StarEdges (z4Rebase z4P0 0)).contains (z4EPEdge z4P0_t1 1) = false ∧
    (z4StarEdges (z4Rebase z4P0 0)).contains (z4EPEdge z4P0_t1 3) = false ∧
    (z4StarEdges (z4Rebase z4P0 2)).contains (z4EPEdge z4P0_t1 1) = false ∧
    (z4StarEdges (z4Rebase z4P0 2)).contains (z4EPEdge z4P0_t1 3) = false ∧
    (∀ α : Fin 6, z4Swap01T1Plaq (z4StarPlaq (z4Rebase z4P0 0) α) = z4StarPlaq (z4Rebase z4P0_t1 3) α) ∧
    (∀ α : Fin 6, z4Swap01T1Plaq (z4StarPlaq (z4Rebase z4P0 2) α) = z4StarPlaq (z4Rebase z4P0_t1 1) α) := by
  decide

private lemma z4_t2_geom_checks :
    z4EPInBox z4P0 = true ∧ z4EPInBox z4P0_t2 = true ∧
    (∀ k : Fin 4, z4StarInBox (z4Rebase z4P0 k) = true) ∧
    (∀ k : Fin 4, (z4EPEdges z4P0_t2).contains (z4EPEdge z4P0 k) = false) ∧
    (∀ k1 k2 : Fin 4, (z4StarEdges (z4Rebase z4P0 k1)).contains (z4EPEdge z4P0_t2 k2) = false) ∧
    (∀ (k : Fin 4) (α : Fin 6), z4ShiftT2Plaq (z4StarPlaq (z4Rebase z4P0 k) α) = z4StarPlaq (z4Rebase z4P0_t2 k) α) := by
  decide

/-- **Theorem 4.2 (`t = 1` 2-Edge Double-SD Contraction Inequality on `(2M)⁴`, `M ≥ 4`):**
`|torusCc M β 1| ≤ (β² / 64) * E[(z4F2 - 1/2)²]` unconditionally for ALL `M ≥ 4` and ALL `β : ℝ`! -/
theorem wilsonTorus_cc1_le_half_sq (M : ℕ+) (hM : 4 ≤ M.val) (β : ℝ) :
    |torusCc M β 1| ≤ (β ^ 2 / 64 : ℝ) * torusExpect M β (fun U => (z4F2 M U - 1 / 2) ^ 2) := by
  obtain ⟨hB0, hB1, hS0, hS2, hD0, hD2, hD01, hD03, hD21, hD23, hSw0, hSw2⟩ := z4_t1_geom_checks
  have hP0_eq (U : Configuration su3GaugeGroup (evenSide M)) : torusSpatialPlaq M 0 U = su3X (z4EPVal M U z4P0) := by
    have h := torusSpatialPlaq_eq_z4EPVal M 0 U
    simp only [Nat.cast_zero] at h; exact h
  have hP1_eq (U : Configuration su3GaugeGroup (evenSide M)) : torusSpatialPlaq M 1 U = su3X (z4EPVal M U z4P0_t1) := by
    have h := torusSpatialPlaq_eq_z4EPVal M 1 U
    simp only [Nat.cast_one] at h; exact h
  have hEP1_mean : torusExpect M β (torusSpatialPlaq M 1) = torusP3 M β := by
    have hshift : (fun U => torusSpatialPlaq M 0 (shiftVec (Pi.single 3 1) U)) = torusSpatialPlaq M 1 := by
      funext U; unfold torusSpatialPlaq plaquette
      simp only [shiftVec_apply, Pi.single_zero, zero_add]
      rw [add_comm (Pi.single 0 1), add_comm (Pi.single 1 1)]
    rw [← hshift, torusExpect_shiftVec M β (Pi.single 3 1) (torusSpatialPlaq_continuous M 0)]; rfl
  let Φ1 (U : Configuration su3GaugeGroup (evenSide M)) : ℝ := torusSpatialPlaq M 1 U - torusP3 M β
  have cΦ1 : Continuous Φ1 := (torusSpatialPlaq_continuous M 1).sub continuous_const
  have hΦ1_mean : torusExpect M β Φ1 = 0 := by
    dsimp only [Φ1]; rw [torusExpect_sub M β (torusSpatialPlaq_continuous M 1) continuous_const,
      torusExpect_const, hEP1_mean, sub_self]
  have hcc_eq1 : torusCc M β 1 = torusExpect M β (fun U => Φ1 U * su3X (z4EPVal M U z4P0)) := by
    unfold torusCc
    have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
        (torusSpatialPlaq M 0 U - torusP3 M β) * (torusSpatialPlaq M 1 U - torusP3 M β) =
        Φ1 U * su3X (z4EPVal M U z4P0) - torusP3 M β * Φ1 U := by
      dsimp only [Φ1]; rw [hP0_eq U]; ring
    rw [show (fun U => (torusSpatialPlaq M 0 U - torusP3 M β) * (torusSpatialPlaq M 1 U - torusP3 M β)) =
        fun U => Φ1 U * su3X (z4EPVal M U z4P0) - torusP3 M β * Φ1 U from funext hpt,
      torusExpect_sub M β (F := fun U => Φ1 U * su3X (z4EPVal M U z4P0)) (G := fun U => torusP3 M β * Φ1 U)
        (cΦ1.mul (su3X_continuous.comp (z4EPVal_continuous M z4P0))) (continuous_const.mul cΦ1),
      torusExpect_const_mul, hΦ1_mean, mul_zero, sub_zero]
  have hΦ1_indep (k : Fin 4) (hnot : (z4EPEdges z4P0_t1).contains (z4EPEdge z4P0 k) = false)
      (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      Φ1 (Function.update U (embedEdge M (z4EPEdge z4P0 k)) u) = Φ1 U := by
    dsimp only [Φ1]; rw [hP1_eq, hP1_eq]
    have heBox : z4InBox (z4EPEdge z4P0 k).s = true := z4EPInBox_mem hB0 (by fin_cases k <;> simp [z4EPEdges])
    rw [z4EPVal_indep hM hB1 heBox hnot U u]
  have hsd0 := torusExpect_z4_sd_x M β z4P0 (by decide) 0 cΦ1 (hΦ1_indep 0 hD0)
  have hsd2 := torusExpect_z4_sd_x M β z4P0 (by decide) 2 cΦ1 (hΦ1_indep 2 hD2)
  have hcc_eq2 : torusCc M β 1 = (β / 8 : ℝ) * torusExpect M β (fun U => (z4F2 M U - torusExpect M β (z4F2 M)) * su3X (z4EPVal M U z4P0_t1)) := by
    have havg : torusExpect M β (fun U => Φ1 U * z4F2 M U) =
        (1 / 2 : ℝ) * (torusExpect M β (fun U => Φ1 U * z4EdgeForce M z4P0 0 U) +
          torusExpect M β (fun U => Φ1 U * z4EdgeForce M z4P0 2 U)) := by
      have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
          Φ1 U * z4F2 M U = (1 / 2 : ℝ) * (Φ1 U * z4EdgeForce M z4P0 0 U + Φ1 U * z4EdgeForce M z4P0 2 U) := by
        unfold z4F2; ring
      rw [funext hpt, torusExpect_const_mul,
        torusExpect_add M β (F := fun U => Φ1 U * z4EdgeForce M z4P0 0 U) (G := fun U => Φ1 U * z4EdgeForce M z4P0 2 U)
          (cΦ1.mul (z4EdgeForce_continuous M z4P0 0)) (cΦ1.mul (z4EdgeForce_continuous M z4P0 2))]
    have hstep1 : torusCc M β 1 = (β / 8 : ℝ) * torusExpect M β (fun U => Φ1 U * z4F2 M U) := by
      rw [havg]; linarith [hcc_eq1, hsd0, hsd2]
    rw [hstep1]; congr 1
    have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
        Φ1 U * z4F2 M U = (z4F2 M U - torusExpect M β (z4F2 M)) * su3X (z4EPVal M U z4P0_t1) +
          (torusExpect M β (z4F2 M) * Φ1 U - torusP3 M β * (z4F2 M U - torusExpect M β (z4F2 M))) := by
      dsimp only [Φ1]; rw [hP1_eq U]; ring
    rw [funext hpt,
      torusExpect_add M β
        (F := fun U => (z4F2 M U - torusExpect M β (z4F2 M)) * su3X (z4EPVal M U z4P0_t1))
        (G := fun U => torusExpect M β (z4F2 M) * Φ1 U - torusP3 M β * (z4F2 M U - torusExpect M β (z4F2 M)))
        (((z4F2_continuous M).sub continuous_const).mul (su3X_continuous.comp (z4EPVal_continuous M z4P0_t1)))
        ((continuous_const.mul cΦ1).sub (continuous_const.mul ((z4F2_continuous M).sub continuous_const))),
      torusExpect_sub M β
        (F := fun U => torusExpect M β (z4F2 M) * Φ1 U)
        (G := fun U => torusP3 M β * (z4F2 M U - torusExpect M β (z4F2 M)))
        (continuous_const.mul cΦ1) (continuous_const.mul ((z4F2_continuous M).sub continuous_const)),
      torusExpect_const_mul, torusExpect_const_mul, hΦ1_mean,
      torusExpect_sub M β (F := z4F2 M) (G := fun _ => torusExpect M β (z4F2 M)) (z4F2_continuous M) continuous_const,
      torusExpect_const]
    ring
  -- Second SD on `z4P0_t1` at `k' ∈ {1, 3}`!
  let Ψ0 (U : Configuration su3GaugeGroup (evenSide M)) : ℝ := z4F2 M U - torusExpect M β (z4F2 M)
  have cΨ0 : Continuous Ψ0 := (z4F2_continuous M).sub continuous_const
  have hΨ0_indep (k' : Fin 4) (h0n : (z4StarEdges (z4Rebase z4P0 0)).contains (z4EPEdge z4P0_t1 k') = false)
      (h2n : (z4StarEdges (z4Rebase z4P0 2)).contains (z4EPEdge z4P0_t1 k') = false)
      (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      Ψ0 (Function.update U (embedEdge M (z4EPEdge z4P0_t1 k')) u) = Ψ0 U := by
    have heBox : z4InBox (z4EPEdge z4P0_t1 k').s = true := z4EPInBox_mem hB1 (by fin_cases k' <;> simp [z4EPEdges])
    dsimp only [Ψ0, z4F2]
    rw [z4EdgeForce_indep_of_not_mem hM (by decide) 0 hS0 heBox h0n U u,
      z4EdgeForce_indep_of_not_mem hM (by decide) 2 hS2 heBox h2n U u]
  have hsd1' := torusExpect_z4_sd_x M β z4P0_t1 (by decide) 1 cΨ0 (hΨ0_indep 1 hD01 hD21)
  have hsd3' := torusExpect_z4_sd_x M β z4P0_t1 (by decide) 3 cΨ0 (hΨ0_indep 3 hD03 hD23)
  let F2' (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
    (1 / 2 : ℝ) * (z4EdgeForce M z4P0_t1 3 U + z4EdgeForce M z4P0_t1 1 U)
  have cF2' : Continuous F2' :=
    continuous_const.mul ((z4EdgeForce_continuous M z4P0_t1 3).add (z4EdgeForce_continuous M z4P0_t1 1))
  have hF2'_sym (U : Configuration su3GaugeGroup (evenSide M)) :
      z4F2 M (edgeDirSym (Pi.single 3 1) 1 0 false U) = F2' U := by
    have hEF (k k' : Fin 4) (hsw : ∀ α : Fin 6, z4Swap01T1Plaq (z4StarPlaq (z4Rebase z4P0 k) α) = z4StarPlaq (z4Rebase z4P0_t1 k') α) :
        z4EdgeForce M z4P0 k (edgeDirSym (Pi.single 3 1) 1 0 false U) = z4EdgeForce M z4P0_t1 k' U := by
      unfold z4EdgeForce; dsimp only
      rw [edgeStarKtot_eq_z4StarPlaq (z4Rebase z4P0 k) (z4Rebase_mu_ne_nu (by decide) k),
        edgeStarKtot_eq_z4StarPlaq (z4Rebase z4P0_t1 k') (z4Rebase_mu_ne_nu (by decide) k')]
      have h0 := hsw 0; simp only [z4StarPlaq_zero] at h0
      rw [z4EPVal_edgeDirSym_t1, h0]
      exact congrArg (fun M' => (su3K (z4EPVal M U (z4Rebase z4P0_t1 k')) * M').trace.re / 3)
        (Finset.sum_congr rfl fun α _ => by rw [z4EPVal_edgeDirSym_t1, hsw α])
    dsimp only [z4F2, F2']; rw [hEF 0 3 hSw0, hEF 2 1 hSw2]
  have hE_F2' : torusExpect M β F2' = torusExpect M β (z4F2 M) := by
    rw [show F2' = fun U => z4F2 M (edgeDirSym (Pi.single 3 1) 1 0 false U) from (funext hF2'_sym).symm]
    exact torusExpect_edgeDirSym M β (Pi.single 3 1) 1 0 false (z4F2_continuous M)
  have hVar_F2' : torusExpect M β (fun U => (F2' U - torusExpect M β F2') ^ 2) =
      torusExpect M β (fun U => Ψ0 U ^ 2) := by
    rw [hE_F2']
    have hrew : (fun U => (F2' U - torusExpect M β (z4F2 M)) ^ 2) =
        fun U => Ψ0 (edgeDirSym (Pi.single 3 1) 1 0 false U) ^ 2 :=
      funext fun U => by dsimp only [Ψ0]; rw [hF2'_sym U]
    rw [hrew]
    exact torusExpect_edgeDirSym M β (Pi.single 3 1) 1 0 false (cΨ0.pow 2)
  have hcc_cov : torusCc M β 1 = (β ^ 2 / 64 : ℝ) * torusExpect M β (fun U => Ψ0 U * (F2' U - torusExpect M β F2')) := by
    have havg' : torusExpect M β (fun U => Ψ0 U * F2' U) =
        (1 / 2 : ℝ) * (torusExpect M β (fun U => Ψ0 U * z4EdgeForce M z4P0_t1 3 U) +
          torusExpect M β (fun U => Ψ0 U * z4EdgeForce M z4P0_t1 1 U)) := by
      have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
          Ψ0 U * F2' U = (1 / 2 : ℝ) * (Ψ0 U * z4EdgeForce M z4P0_t1 3 U + Ψ0 U * z4EdgeForce M z4P0_t1 1 U) := by
        dsimp only [F2']; ring
      rw [funext hpt, torusExpect_const_mul,
        torusExpect_add M β (F := fun U => Ψ0 U * z4EdgeForce M z4P0_t1 3 U) (G := fun U => Ψ0 U * z4EdgeForce M z4P0_t1 1 U)
          (cΨ0.mul (z4EdgeForce_continuous M z4P0_t1 3)) (cΨ0.mul (z4EdgeForce_continuous M z4P0_t1 1))]
    have hΨ0_mean : torusExpect M β Ψ0 = 0 := by
      dsimp only [Ψ0]; rw [torusExpect_sub M β (F := z4F2 M) (G := fun _ => torusExpect M β (z4F2 M)) (z4F2_continuous M) continuous_const, torusExpect_const, sub_self]
    have hsub : torusExpect M β (fun U => Ψ0 U * (F2' U - torusExpect M β F2')) =
        torusExpect M β (fun U => Ψ0 U * F2' U) := by
      have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
          Ψ0 U * (F2' U - torusExpect M β F2') = Ψ0 U * F2' U - torusExpect M β F2' * Ψ0 U := by ring
      rw [funext hpt,
        torusExpect_sub M β (F := fun U => Ψ0 U * F2' U) (G := fun U => torusExpect M β F2' * Ψ0 U)
          (cΨ0.mul cF2') (continuous_const.mul cΨ0), torusExpect_const_mul, hΨ0_mean, mul_zero, sub_zero]
    rw [hsub]
    have h1 : torusExpect M β (fun U => Ψ0 U * su3X (z4EPVal M U z4P0_t1)) =
        (β / 8 : ℝ) * torusExpect M β (fun U => Ψ0 U * F2' U) := by
      rw [havg']; linarith [hsd1', hsd3']
    rw [hcc_eq2]; change (β / 8 : ℝ) * torusExpect M β (fun U => Ψ0 U * su3X (z4EPVal M U z4P0_t1)) = _
    rw [h1]; ring
  -- Cauchy–Schwarz + `Var(F2) ≤ E[(F2 - 1/2)²]`!
  have hcs := torusExpect_cs M β (F := Ψ0) (G := fun U => F2' U - torusExpect M β F2') cΨ0 (cF2'.sub continuous_const)
  rw [hVar_F2'] at hcs
  have hvar_nn : 0 ≤ torusExpect M β (fun U => Ψ0 U ^ 2) := torusExpect_nonneg M β fun _ => sq_nonneg _
  have habs_cov : |torusExpect M β (fun U => Ψ0 U * (F2' U - torusExpect M β F2'))| ≤
      torusExpect M β (fun U => Ψ0 U ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (torusExpect M β (fun U => Ψ0 U * (F2' U - torusExpect M β F2')))]
  have hvar_le : torusExpect M β (fun U => Ψ0 U ^ 2) ≤ torusExpect M β (fun U => (z4F2 M U - 1 / 2) ^ 2) :=
    torusExpect_var_le_sq_sub M β (1 / 2) (z4F2_continuous M)
  rw [hcc_cov, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ β ^ 2 / 64)]
  exact mul_le_mul_of_nonneg_left (habs_cov.trans hvar_le) (by positivity)

/-- **Theorem 4.3 (`t = 2` 4-Edge Double-SD Contraction Inequality on `(2M)⁴`, `M ≥ 4`):**
`|torusCc M β 2| ≤ (β² / 64) * E[(z4F4 - 1/2)²]` unconditionally for ALL `M ≥ 4` and ALL `β : ℝ`! -/
theorem wilsonTorus_cc2_le_half_sq (M : ℕ+) (hM : 4 ≤ M.val) (β : ℝ) :
    |torusCc M β 2| ≤ (β ^ 2 / 64 : ℝ) * torusExpect M β (fun U => (z4F4 M U - 1 / 2) ^ 2) := by
  obtain ⟨hB0, hB2, hS, hD02, hDstar, hSh⟩ := z4_t2_geom_checks
  have hP0_eq (U : Configuration su3GaugeGroup (evenSide M)) : torusSpatialPlaq M 0 U = su3X (z4EPVal M U z4P0) := by
    have h := torusSpatialPlaq_eq_z4EPVal M 0 U
    simp only [Nat.cast_zero] at h; exact h
  have hP2_eq (U : Configuration su3GaugeGroup (evenSide M)) : torusSpatialPlaq M 2 U = su3X (z4EPVal M U z4P0_t2) := by
    have h := torusSpatialPlaq_eq_z4EPVal M 2 U
    simp only [Nat.cast_ofNat] at h; exact h
  have hEP2_mean : torusExpect M β (torusSpatialPlaq M 2) = torusP3 M β := by
    have hshift : (fun U => torusSpatialPlaq M 0 (shiftVec (Pi.single 3 2) U)) = torusSpatialPlaq M 2 := by
      funext U; unfold torusSpatialPlaq plaquette
      simp only [shiftVec_apply, Pi.single_zero, zero_add]
      rw [add_comm (Pi.single 0 1), add_comm (Pi.single 1 1)]
    rw [← hshift, torusExpect_shiftVec M β (Pi.single 3 2) (torusSpatialPlaq_continuous M 0)]; rfl
  let Φ2 (U : Configuration su3GaugeGroup (evenSide M)) : ℝ := torusSpatialPlaq M 2 U - torusP3 M β
  have cΦ2 : Continuous Φ2 := (torusSpatialPlaq_continuous M 2).sub continuous_const
  have hΦ2_mean : torusExpect M β Φ2 = 0 := by
    dsimp only [Φ2]; rw [torusExpect_sub M β (torusSpatialPlaq_continuous M 2) continuous_const,
      torusExpect_const, hEP2_mean, sub_self]
  have hcc_eq1 : torusCc M β 2 = torusExpect M β (fun U => Φ2 U * su3X (z4EPVal M U z4P0)) := by
    unfold torusCc
    have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
        (torusSpatialPlaq M 0 U - torusP3 M β) * (torusSpatialPlaq M 2 U - torusP3 M β) =
        Φ2 U * su3X (z4EPVal M U z4P0) - torusP3 M β * Φ2 U := by
      dsimp only [Φ2]; rw [hP0_eq U]; ring
    rw [funext hpt,
      torusExpect_sub M β (F := fun U => Φ2 U * su3X (z4EPVal M U z4P0)) (G := fun U => torusP3 M β * Φ2 U)
        (cΦ2.mul (su3X_continuous.comp (z4EPVal_continuous M z4P0))) (continuous_const.mul cΦ2),
      torusExpect_const_mul, hΦ2_mean, mul_zero, sub_zero]
  have hsd_k (k : Fin 4) : torusExpect M β (fun U => Φ2 U * su3X (z4EPVal M U z4P0)) =
      (β / 8 : ℝ) * torusExpect M β (fun U => Φ2 U * z4EdgeForce M z4P0 k U) := by
    refine torusExpect_z4_sd_x M β z4P0 (by decide) k cΦ2 fun U u => ?_
    dsimp only [Φ2]; rw [hP2_eq, hP2_eq]
    have heBox : z4InBox (z4EPEdge z4P0 k).s = true := z4EPInBox_mem hB0 (by fin_cases k <;> simp [z4EPEdges])
    rw [z4EPVal_indep hM hB2 heBox (hD02 k) U u]
  have hcc_eq2 : torusCc M β 2 = (β / 8 : ℝ) * torusExpect M β (fun U => (z4F4 M U - torusExpect M β (z4F4 M)) * su3X (z4EPVal M U z4P0_t2)) := by
    have havg : torusExpect M β (fun U => Φ2 U * z4F4 M U) =
        (1 / 4 : ℝ) * ∑ k : Fin 4, torusExpect M β (fun U => Φ2 U * z4EdgeForce M z4P0 k U) := by
      have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
          Φ2 U * z4F4 M U = (1 / 4 : ℝ) * ∑ k : Fin 4, Φ2 U * z4EdgeForce M z4P0 k U := by
        unfold z4F4; rw [← Finset.mul_sum]; ring
      rw [funext hpt, torusExpect_const_mul,
        torusExpect_finset_sum M β Finset.univ (fun k U => Φ2 U * z4EdgeForce M z4P0 k U) fun k _ => cΦ2.mul (z4EdgeForce_continuous M z4P0 k)]
    have hstep1 : torusCc M β 2 = (β / 8 : ℝ) * torusExpect M β (fun U => Φ2 U * z4F4 M U) := by
      rw [havg, Fin.sum_univ_four]
      have h0 := hsd_k 0; have h1 := hsd_k 1; have h2 := hsd_k 2; have h3 := hsd_k 3
      linarith [hcc_eq1]
    rw [hstep1]; congr 1
    have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
        Φ2 U * z4F4 M U = (z4F4 M U - torusExpect M β (z4F4 M)) * su3X (z4EPVal M U z4P0_t2) +
          (torusExpect M β (z4F4 M) * Φ2 U - torusP3 M β * (z4F4 M U - torusExpect M β (z4F4 M))) := by
      dsimp only [Φ2]; rw [hP2_eq U]; ring
    rw [funext hpt,
      torusExpect_add M β
        (F := fun U => (z4F4 M U - torusExpect M β (z4F4 M)) * su3X (z4EPVal M U z4P0_t2))
        (G := fun U => torusExpect M β (z4F4 M) * Φ2 U - torusP3 M β * (z4F4 M U - torusExpect M β (z4F4 M)))
        (((z4F4_continuous M).sub continuous_const).mul (su3X_continuous.comp (z4EPVal_continuous M z4P0_t2)))
        ((continuous_const.mul cΦ2).sub (continuous_const.mul ((z4F4_continuous M).sub continuous_const))),
      torusExpect_sub M β
        (F := fun U => torusExpect M β (z4F4 M) * Φ2 U)
        (G := fun U => torusP3 M β * (z4F4 M U - torusExpect M β (z4F4 M)))
        (continuous_const.mul cΦ2) (continuous_const.mul ((z4F4_continuous M).sub continuous_const)),
      torusExpect_const_mul, torusExpect_const_mul, hΦ2_mean,
      torusExpect_sub M β (F := z4F4 M) (G := fun _ => torusExpect M β (z4F4 M)) (z4F4_continuous M) continuous_const,
      torusExpect_const]
    ring
  -- Second SD on `z4P0_t2` at ALL `k' : Fin 4`!
  let Ψ0 (U : Configuration su3GaugeGroup (evenSide M)) : ℝ := z4F4 M U - torusExpect M β (z4F4 M)
  have cΨ0 : Continuous Ψ0 := (z4F4_continuous M).sub continuous_const
  have hsd_k' (k' : Fin 4) : torusExpect M β (fun U => Ψ0 U * su3X (z4EPVal M U z4P0_t2)) =
      (β / 8 : ℝ) * torusExpect M β (fun U => Ψ0 U * z4EdgeForce M z4P0_t2 k' U) := by
    refine torusExpect_z4_sd_x M β z4P0_t2 (by decide) k' cΨ0 fun U u => ?_
    have heBox : z4InBox (z4EPEdge z4P0_t2 k').s = true := z4EPInBox_mem hB2 (by fin_cases k' <;> simp [z4EPEdges])
    dsimp only [Ψ0, z4F4]
    refine congrArg (· - torusExpect M β (z4F4 M)) (congrArg ((1 / 4 : ℝ) * ·) ?_)
    refine Finset.sum_congr rfl fun k1 _ =>
      z4EdgeForce_indep_of_not_mem hM (by decide) k1 (hS k1) heBox (hDstar k1 k') U u
  let F4' (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
    (1 / 4 : ℝ) * ∑ k' : Fin 4, z4EdgeForce M z4P0_t2 k' U
  have cF4' : Continuous F4' := continuous_const.mul (continuous_finsetSum _ fun k' _ => z4EdgeForce_continuous M z4P0_t2 k')
  have hF4'_sym (U : Configuration su3GaugeGroup (evenSide M)) :
      z4F4 M (shiftVec (Pi.single 3 2) U) = F4' U := by
    dsimp only [z4F4, F4']
    refine congrArg ((1 / 4 : ℝ) * ·) (Finset.sum_congr rfl fun k _ => ?_)
    unfold z4EdgeForce; dsimp only
    rw [edgeStarKtot_eq_z4StarPlaq (z4Rebase z4P0 k) (z4Rebase_mu_ne_nu (by decide) k),
      edgeStarKtot_eq_z4StarPlaq (z4Rebase z4P0_t2 k) (z4Rebase_mu_ne_nu (by decide) k)]
    have h0 := hSh k 0; simp only [z4StarPlaq_zero] at h0
    rw [z4EPVal_shiftVec_t2, h0]
    exact congrArg (fun M' => (su3K (z4EPVal M U (z4Rebase z4P0_t2 k)) * M').trace.re / 3)
      (Finset.sum_congr rfl fun α _ => by rw [z4EPVal_shiftVec_t2, hSh k α])
  have hE_F4' : torusExpect M β F4' = torusExpect M β (z4F4 M) := by
    rw [show F4' = fun U => z4F4 M (shiftVec (Pi.single 3 2) U) from (funext hF4'_sym).symm]
    exact torusExpect_shiftVec M β (Pi.single 3 2) (z4F4_continuous M)
  have hVar_F4' : torusExpect M β (fun U => (F4' U - torusExpect M β F4') ^ 2) =
      torusExpect M β (fun U => Ψ0 U ^ 2) := by
    rw [hE_F4']
    have hrew : (fun U => (F4' U - torusExpect M β (z4F4 M)) ^ 2) =
        fun U => Ψ0 (shiftVec (Pi.single 3 2) U) ^ 2 :=
      funext fun U => by dsimp only [Ψ0]; rw [hF4'_sym U]
    rw [hrew]
    exact torusExpect_shiftVec M β (Pi.single 3 2) (cΨ0.pow 2)
  have hcc_cov : torusCc M β 2 = (β ^ 2 / 64 : ℝ) * torusExpect M β (fun U => Ψ0 U * (F4' U - torusExpect M β F4')) := by
    have havg' : torusExpect M β (fun U => Ψ0 U * F4' U) =
        (1 / 4 : ℝ) * ∑ k' : Fin 4, torusExpect M β (fun U => Ψ0 U * z4EdgeForce M z4P0_t2 k' U) := by
      have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
          Ψ0 U * F4' U = (1 / 4 : ℝ) * ∑ k' : Fin 4, Ψ0 U * z4EdgeForce M z4P0_t2 k' U := by
        dsimp only [F4']; rw [← Finset.mul_sum]; ring
      rw [funext hpt, torusExpect_const_mul,
        torusExpect_finset_sum M β Finset.univ (fun k' U => Ψ0 U * z4EdgeForce M z4P0_t2 k' U) fun k' _ => cΨ0.mul (z4EdgeForce_continuous M z4P0_t2 k')]
    have hΨ0_mean : torusExpect M β Ψ0 = 0 := by
      dsimp only [Ψ0]; rw [torusExpect_sub M β (F := z4F4 M) (G := fun _ => torusExpect M β (z4F4 M)) (z4F4_continuous M) continuous_const, torusExpect_const, sub_self]
    have hsub : torusExpect M β (fun U => Ψ0 U * (F4' U - torusExpect M β F4')) =
        torusExpect M β (fun U => Ψ0 U * F4' U) := by
      have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
          Ψ0 U * (F4' U - torusExpect M β F4') = Ψ0 U * F4' U - torusExpect M β F4' * Ψ0 U := by ring
      rw [funext hpt,
        torusExpect_sub M β (F := fun U => Ψ0 U * F4' U) (G := fun U => torusExpect M β F4' * Ψ0 U)
          (cΨ0.mul cF4') (continuous_const.mul cΨ0), torusExpect_const_mul, hΨ0_mean, mul_zero, sub_zero]
    rw [hsub]
    have h1 : torusExpect M β (fun U => Ψ0 U * su3X (z4EPVal M U z4P0_t2)) =
        (β / 8 : ℝ) * torusExpect M β (fun U => Ψ0 U * F4' U) := by
      rw [havg', Fin.sum_univ_four]
      have h0 := hsd_k' 0; have h1 := hsd_k' 1; have h2 := hsd_k' 2; have h3 := hsd_k' 3
      linarith
    rw [hcc_eq2]; change (β / 8 : ℝ) * torusExpect M β (fun U => Ψ0 U * su3X (z4EPVal M U z4P0_t2)) = _
    rw [h1]; ring
  have hcs := torusExpect_cs M β (F := Ψ0) (G := fun U => F4' U - torusExpect M β F4') cΨ0 (cF4'.sub continuous_const)
  rw [hVar_F4'] at hcs
  have hvar_nn : 0 ≤ torusExpect M β (fun U => Ψ0 U ^ 2) := torusExpect_nonneg M β fun _ => sq_nonneg _
  have habs_cov : |torusExpect M β (fun U => Ψ0 U * (F4' U - torusExpect M β F4'))| ≤
      torusExpect M β (fun U => Ψ0 U ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (torusExpect M β (fun U => Ψ0 U * (F4' U - torusExpect M β F4')))]
  have hvar_le : torusExpect M β (fun U => Ψ0 U ^ 2) ≤ torusExpect M β (fun U => (z4F4 M U - 1 / 2) ^ 2) :=
    torusExpect_var_le_sq_sub M β (1 / 2) (z4F4_continuous M)
  rw [hcc_cov, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ β ^ 2 / 64)]
  exact mul_le_mul_of_nonneg_left (habs_cov.trans hvar_le) (by positivity)

/-- All `60` neighbor edges `ke ∈ {1, 2, 3}` of all `20` star plaquettes around `z4P0` lie inside `[-3, 4]⁴`
    and are disjoint from `z4P0` (`by decide`). -/
private lemma z4BaseEdgeNotInP0_all_60 :
    ∀ (k0 : Fin 4) (γ : Fin 5) (ke : Fin 3),
      let q := z4StarPlaq (z4Rebase z4P0 k0) γ.succ
      z4EPInBox q = true ∧ (z4EPEdges z4P0).contains (z4EPEdge q ke.succ) = false := by
  decide

/-- Double-SD cleanliness predicate for an off-diagonal pair of star plaquettes `(q1, q2)` at edges `(ke1, ke2)`. -/
def z4OffDiagCleanPair (q1 q2 : Z4EdgePlaq) (ke1 ke2 : Fin 3) : Bool :=
  let e1 := z4EPEdge q1 ke1.succ
  let e2 := z4EPEdge q2 ke2.succ
  z4StarInBox (z4Rebase q1 ke1.succ) &&
  !((z4EPEdges z4P0 ++ z4EPEdges q2).contains e1) &&
  !((z4EPEdges z4P0 ++ z4EPEdges q1 ++ z4StarEdges (z4Rebase q1 ke1.succ)).contains e2)

private def z4OffDiagHasClean (k1 k2 : Fin 4) (γ1 γ2 : Fin 5) : Bool :=
  (k1 == k2 && γ1 == γ2) ||
  let q1 := z4StarPlaq (z4Rebase z4P0 k1) γ1.succ
  let q2 := z4StarPlaq (z4Rebase z4P0 k2) γ2.succ
  ([0, 1, 2] : List (Fin 3)).any fun ke1 =>
    ([0, 1, 2] : List (Fin 3)).any fun ke2 => z4OffDiagCleanPair q1 q2 ke1 ke2

private lemma z4OffDiagClean_slice_0 : ∀ (k2 : Fin 4) (γ1 γ2 : Fin 5), z4OffDiagHasClean 0 k2 γ1 γ2 = true := by decide
private lemma z4OffDiagClean_slice_1 : ∀ (k2 : Fin 4) (γ1 γ2 : Fin 5), z4OffDiagHasClean 1 k2 γ1 γ2 = true := by decide
private lemma z4OffDiagClean_slice_2 : ∀ (k2 : Fin 4) (γ1 γ2 : Fin 5), z4OffDiagHasClean 2 k2 γ1 γ2 = true := by decide
private lemma z4OffDiagClean_slice_3 : ∀ (k2 : Fin 4) (γ1 γ2 : Fin 5), z4OffDiagHasClean 3 k2 γ1 γ2 = true := by decide

/-- Every one of the `380` off-diagonal ordered pairs `(k1, γ1) ≠ (k2, γ2)` has a clean double-SD edge pair `(ke1, ke2)`! -/
theorem z4OffDiagClean_all_380 (k1 k2 : Fin 4) (γ1 γ2 : Fin 5) (hne : (k1, γ1) ≠ (k2, γ2)) :
    ∃ ke1 ke2 : Fin 3,
      z4OffDiagCleanPair (z4StarPlaq (z4Rebase z4P0 k1) γ1.succ)
        (z4StarPlaq (z4Rebase z4P0 k2) γ2.succ) ke1 ke2 = true := by
  have hall : z4OffDiagHasClean k1 k2 γ1 γ2 = true := by
    match k1 with
    | 0 => exact z4OffDiagClean_slice_0 k2 γ1 γ2
    | 1 => exact z4OffDiagClean_slice_1 k2 γ1 γ2
    | 2 => exact z4OffDiagClean_slice_2 k2 γ1 γ2
    | 3 => exact z4OffDiagClean_slice_3 k2 γ1 γ2
  unfold z4OffDiagHasClean at hall
  have hne_b : (k1 == k2 && γ1 == γ2) = false := by
    cases h : (k1 == k2 && γ1 == γ2)
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact absurd (Prod.ext h.1 h.2) hne
  rw [hne_b, Bool.false_or, List.any_eq_true] at hall
  rcases hall with ⟨ke1, _, h2⟩
  rw [List.any_eq_true] at h2
  rcases h2 with ⟨ke2, _, hclean⟩
  exact ⟨ke1, ke2, hclean⟩

/-- Extract `E[su3K0] ≤ ek0N / 1.8×10¹⁴` and `E[su3K0²] ≤ ek02N / 1.8×10¹⁴` from `objEk0Hi` & `objEk02Hi` certificates. -/
lemma torusEk0_bounds_of_m3_certs {M : ℕ+} {β : ℝ} {ek0N ek02N : Int}
    (h : M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt (-ek0N))
          (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
            (M3Dual.evalLin ℝ M3Dual.objEk0Hi (torusSysAVec M β))) ∧
         M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt (-ek02N))
          (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
            (M3Dual.evalLin ℝ M3Dual.objEk02Hi (torusSysAVec M β)))) :
    torusExpect M β (fun U => su3K0 (torusPlaq M U 0)) ≤ (ek0N : ℝ) / 180000000000000 ∧
    torusExpect M β (fun U => su3K0 (torusPlaq M U 0) ^ 2) ≤ (ek02N : ℝ) / 180000000000000 := by
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  have hv (j : Nat) (hj : j < 16) : torusSysAVec M β j = torusExpect M β (fun U => plaqMon j (torusPlaq M U 0)) := by
    unfold torusSysAVec; congr 1; funext U
    simp only [sysAEntry, hj, ↓reduceIte]; rfl
  have cP := torusPlaq_continuous M 0
  have cX : Continuous (fun U => su3X (torusPlaq M U 0)) := su3X_continuous.comp cP
  have cY : Continuous (fun U => su3Y (torusPlaq M U 0)) := su3Y_continuous.comp cP
  have hEk0_eq : torusExpect M β (fun U => su3K0 (torusPlaq M U 0)) =
      (1 / 2 : ℝ) * torusSysAVec M β 0 + torusSysAVec M β 1 -
        (3 / 2 : ℝ) * torusSysAVec M β 2 + (1 / 2 : ℝ) * torusSysAVec M β 3 := by
    have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
        su3K0 (torusPlaq M U 0) =
          (((1 / 2 : ℝ) * plaqMon 0 (torusPlaq M U 0) + plaqMon 1 (torusPlaq M U 0)) -
            (3 / 2 : ℝ) * plaqMon 2 (torusPlaq M U 0)) + (1 / 2 : ℝ) * plaqMon 3 (torusPlaq M U 0) := by
      unfold su3K0; simp only [plaqMon]; rw [(su3_channel_traces_exact _).1]; ring
    have c0 : Continuous (fun U => (1 / 2 : ℝ) * plaqMon 0 (torusPlaq M U 0)) := by simp only [plaqMon]; exact continuous_const
    have c1 : Continuous (fun U => plaqMon 1 (torusPlaq M U 0)) := cX
    have c2 : Continuous (fun U => (3 / 2 : ℝ) * plaqMon 2 (torusPlaq M U 0)) := continuous_const.mul (cX.pow 2)
    have c3 : Continuous (fun U => (1 / 2 : ℝ) * plaqMon 3 (torusPlaq M U 0)) := continuous_const.mul (cY.pow 2)
    rw [funext hpt,
      torusExpect_add M β
        (F := fun U => ((1 / 2 : ℝ) * plaqMon 0 (torusPlaq M U 0) + plaqMon 1 (torusPlaq M U 0)) - (3 / 2 : ℝ) * plaqMon 2 (torusPlaq M U 0))
        (G := fun U => (1 / 2 : ℝ) * plaqMon 3 (torusPlaq M U 0)) ((c0.add c1).sub c2) c3,
      torusExpect_sub M β
        (F := fun U => (1 / 2 : ℝ) * plaqMon 0 (torusPlaq M U 0) + plaqMon 1 (torusPlaq M U 0))
        (G := fun U => (3 / 2 : ℝ) * plaqMon 2 (torusPlaq M U 0)) (c0.add c1) c2,
      torusExpect_add M β (F := fun U => (1 / 2 : ℝ) * plaqMon 0 (torusPlaq M U 0)) (G := fun U => plaqMon 1 (torusPlaq M U 0)) c0 c1,
      torusExpect_const_mul, torusExpect_const_mul, torusExpect_const_mul,
      hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide)]
  have hEk02_eq : torusExpect M β (fun U => su3K0 (torusPlaq M U 0) ^ 2) =
      (1 / 4 : ℝ) * torusSysAVec M β 0 + torusSysAVec M β 1 -
        (1 / 2 : ℝ) * torusSysAVec M β 2 + (1 / 2 : ℝ) * torusSysAVec M β 3 -
        3 * torusSysAVec M β 4 + torusSysAVec M β 5 +
        (9 / 4 : ℝ) * torusSysAVec M β 6 - (3 / 2 : ℝ) * torusSysAVec M β 7 +
        (1 / 4 : ℝ) * torusSysAVec M β 8 := by
    have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
        su3K0 (torusPlaq M U 0) ^ 2 =
          ((((((((1 / 4 : ℝ) * plaqMon 0 (torusPlaq M U 0) + plaqMon 1 (torusPlaq M U 0)) -
            (1 / 2 : ℝ) * plaqMon 2 (torusPlaq M U 0)) + (1 / 2 : ℝ) * plaqMon 3 (torusPlaq M U 0)) -
            3 * plaqMon 4 (torusPlaq M U 0)) + plaqMon 5 (torusPlaq M U 0)) +
            (9 / 4 : ℝ) * plaqMon 6 (torusPlaq M U 0)) - (3 / 2 : ℝ) * plaqMon 7 (torusPlaq M U 0)) +
            (1 / 4 : ℝ) * plaqMon 8 (torusPlaq M U 0) := by
      unfold su3K0; simp only [plaqMon]; rw [(su3_channel_traces_exact _).1]; ring
    have c0 : Continuous (fun U => (1 / 4 : ℝ) * plaqMon 0 (torusPlaq M U 0)) := by simp only [plaqMon]; exact continuous_const
    have c1 : Continuous (fun U => plaqMon 1 (torusPlaq M U 0)) := cX
    have c2 : Continuous (fun U => (1 / 2 : ℝ) * plaqMon 2 (torusPlaq M U 0)) := continuous_const.mul (cX.pow 2)
    have c3 : Continuous (fun U => (1 / 2 : ℝ) * plaqMon 3 (torusPlaq M U 0)) := continuous_const.mul (cY.pow 2)
    have c4 : Continuous (fun U => 3 * plaqMon 4 (torusPlaq M U 0)) := continuous_const.mul (cX.pow 3)
    have c5 : Continuous (fun U => plaqMon 5 (torusPlaq M U 0)) := cX.mul (cY.pow 2)
    have c6 : Continuous (fun U => (9 / 4 : ℝ) * plaqMon 6 (torusPlaq M U 0)) := continuous_const.mul (cX.pow 4)
    have c7 : Continuous (fun U => (3 / 2 : ℝ) * plaqMon 7 (torusPlaq M U 0)) := continuous_const.mul ((cX.pow 2).mul (cY.pow 2))
    have c8 : Continuous (fun U => (1 / 4 : ℝ) * plaqMon 8 (torusPlaq M U 0)) := continuous_const.mul (cY.pow 4)
    rw [funext hpt,
      torusExpect_add M β
        (F := fun U => (((((((1 / 4 : ℝ) * plaqMon 0 (torusPlaq M U 0) + plaqMon 1 (torusPlaq M U 0)) -
            (1 / 2 : ℝ) * plaqMon 2 (torusPlaq M U 0)) + (1 / 2 : ℝ) * plaqMon 3 (torusPlaq M U 0)) -
            3 * plaqMon 4 (torusPlaq M U 0)) + plaqMon 5 (torusPlaq M U 0)) +
            (9 / 4 : ℝ) * plaqMon 6 (torusPlaq M U 0)) - (3 / 2 : ℝ) * plaqMon 7 (torusPlaq M U 0))
        (G := fun U => (1 / 4 : ℝ) * plaqMon 8 (torusPlaq M U 0)) (((((((c0.add c1).sub c2).add c3).sub c4).add c5).add c6).sub c7) c8,
      torusExpect_sub M β
        (F := fun U => ((((((1 / 4 : ℝ) * plaqMon 0 (torusPlaq M U 0) + plaqMon 1 (torusPlaq M U 0)) -
            (1 / 2 : ℝ) * plaqMon 2 (torusPlaq M U 0)) + (1 / 2 : ℝ) * plaqMon 3 (torusPlaq M U 0)) -
            3 * plaqMon 4 (torusPlaq M U 0)) + plaqMon 5 (torusPlaq M U 0)) +
            (9 / 4 : ℝ) * plaqMon 6 (torusPlaq M U 0))
        (G := fun U => (3 / 2 : ℝ) * plaqMon 7 (torusPlaq M U 0)) ((((((c0.add c1).sub c2).add c3).sub c4).add c5).add c6) c7,
      torusExpect_add M β
        (F := fun U => (((((1 / 4 : ℝ) * plaqMon 0 (torusPlaq M U 0) + plaqMon 1 (torusPlaq M U 0)) -
            (1 / 2 : ℝ) * plaqMon 2 (torusPlaq M U 0)) + (1 / 2 : ℝ) * plaqMon 3 (torusPlaq M U 0)) -
            3 * plaqMon 4 (torusPlaq M U 0)) + plaqMon 5 (torusPlaq M U 0))
        (G := fun U => (9 / 4 : ℝ) * plaqMon 6 (torusPlaq M U 0)) (((((c0.add c1).sub c2).add c3).sub c4).add c5) c6,
      torusExpect_add M β
        (F := fun U => ((((1 / 4 : ℝ) * plaqMon 0 (torusPlaq M U 0) + plaqMon 1 (torusPlaq M U 0)) -
            (1 / 2 : ℝ) * plaqMon 2 (torusPlaq M U 0)) + (1 / 2 : ℝ) * plaqMon 3 (torusPlaq M U 0)) -
            3 * plaqMon 4 (torusPlaq M U 0))
        (G := fun U => plaqMon 5 (torusPlaq M U 0)) ((((c0.add c1).sub c2).add c3).sub c4) c5,
      torusExpect_sub M β
        (F := fun U => (((1 / 4 : ℝ) * plaqMon 0 (torusPlaq M U 0) + plaqMon 1 (torusPlaq M U 0)) -
            (1 / 2 : ℝ) * plaqMon 2 (torusPlaq M U 0)) + (1 / 2 : ℝ) * plaqMon 3 (torusPlaq M U 0))
        (G := fun U => 3 * plaqMon 4 (torusPlaq M U 0)) (((c0.add c1).sub c2).add c3) c4,
      torusExpect_add M β
        (F := fun U => ((1 / 4 : ℝ) * plaqMon 0 (torusPlaq M U 0) + plaqMon 1 (torusPlaq M U 0)) -
            (1 / 2 : ℝ) * plaqMon 2 (torusPlaq M U 0))
        (G := fun U => (1 / 2 : ℝ) * plaqMon 3 (torusPlaq M U 0)) ((c0.add c1).sub c2) c3,
      torusExpect_sub M β
        (F := fun U => (1 / 4 : ℝ) * plaqMon 0 (torusPlaq M U 0) + plaqMon 1 (torusPlaq M U 0))
        (G := fun U => (1 / 2 : ℝ) * plaqMon 2 (torusPlaq M U 0)) (c0.add c1) c2,
      torusExpect_add M β
        (F := fun U => (1 / 4 : ℝ) * plaqMon 0 (torusPlaq M U 0))
        (G := fun U => plaqMon 1 (torusPlaq M U 0)) c0 c1,
      torusExpect_const_mul, torusExpect_const_mul, torusExpect_const_mul, torusExpect_const_mul,
      torusExpect_const_mul, torusExpect_const_mul, torusExpect_const_mul,
      hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide),
      hv 4 (by decide), hv 5 (by decide), hv 6 (by decide), hv 7 (by decide), hv 8 (by decide)]
  obtain ⟨h1, h2⟩ := h
  simp only [M3Dual.objEk0Hi, M3Dual.objEk02Hi, M3Dual.evalLin, M3Dual.QL2_INT, M3Dual.SM_INT,
    m3_le_real, m3_ofInt_real, m3_mul_real, m3_add_real, m3_zero_real] at h1 h2
  push_cast at h1 h2
  constructor <;> linarith

/-- Master 60-neighbor `B₂ ≤ b1S / 72000` + `c ∈ {1, 3, 4}` Schur assembler from a verified `checkB1Witness`. -/
theorem wilsonTorus_b2_and_schur_of_b1Witness (M : ℕ+) (hM : 4 ≤ M.val) (bcent : Nat)
    (ek0N ek02N b1S bS h1 h2 h3 o1 o2 o3 s3 s2 s1 b3 b2 : Int)
    (hW : checkB1Witness bcent ek0N ek02N b1S bS h1 h2 h3 o1 o2 o3 s3 s2 s1 b3 b2 = true)
    (hb1_nn : 0 ≤ b1S) (hb1_div4 : 4 ∣ b1S)
    (hP3 : torusP3 M ((bcent : ℝ) / 100) ≤ (bS : ℝ) / 72000)
    (hEk0 : torusExpect M ((bcent : ℝ) / 100) (fun U => su3K0 (torusPlaq M U 0)) ≤ (ek0N : ℝ) / 180000000000000)
    (hEk02 : torusExpect M ((bcent : ℝ) / 100) (fun U => su3K0 (torusPlaq M U 0) ^ 2) ≤ (ek02N : ℝ) / 180000000000000) :
    let β : ℝ := (bcent : ℝ) / 100
    (∀ (k0 : Fin 4) (γ : Fin 5) (ke : Fin 3),
      let rp0 := z4Rebase z4P0 k0
      let q := z4StarPlaq rp0 γ.succ
      let M_c (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
        star (su3Mat (z4RebaseG M U q ke.succ)) * su3K (z4EPVal M U rp0) * su3Mat (z4RebaseG M U q ke.succ)
      z4B2 M β (z4Rebase q ke.succ) M_c ≤ (b1S : ℝ) / 72000) ∧
    (torusRExt M β 0 1 ^ 2 ≤ ((15 / 4 : ℝ) * torusSysAVec M β 2) * ((((15 * b1S) / 4 : Int) : ℝ) / 72000) ∧
     torusRExt M β 0 3 ^ 2 ≤ ((15 / 4 : ℝ) * torusSysAVec M β 6) * ((((15 * b1S) / 4 : Int) : ℝ) / 72000) ∧
     torusRExt M β 0 4 ^ 2 ≤ ((15 / 4 : ℝ) * torusSysAVec M β 8) * ((((15 * b1S) / 4 : Int) : ℝ) / 72000)) := by
  intro β
  have hβ : 0 ≤ β := by positivity
  have hB2_all : ∀ (k0 : Fin 4) (γ : Fin 5) (ke : Fin 3),
      let rp0 := z4Rebase z4P0 k0
      let q := z4StarPlaq rp0 γ.succ
      let M_c (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
        star (su3Mat (z4RebaseG M U q ke.succ)) * su3K (z4EPVal M U rp0) * su3Mat (z4RebaseG M U q ke.succ)
      z4B2 M β (z4Rebase q ke.succ) M_c ≤ (b1S : ℝ) / 72000 := by
    intro k0 γ ke rp0 q M_c
    have hP0Box : z4EPInBox z4P0 = true := by decide
    have hrp0_ne : rp0.μ ≠ rp0.ν := z4Rebase_mu_ne_nu (by decide : z4P0.μ ≠ z4P0.ν) k0
    have hq_ne : q.μ ≠ q.ν := z4StarPlaq_mu_ne_nu hrp0_ne γ.succ
    have hq_geom := z4BaseEdgeNotInP0_all_60 k0 γ ke
    have hqBox : z4EPInBox q = true := hq_geom.1
    have he_not_P0 : (z4EPEdges z4P0).contains (z4EPEdge q ke.succ) = false := hq_geom.2
    have hrp0_Box : z4EPInBox rp0 = true := by
      unfold z4EPInBox; rw [List.all_eq_true]
      intro e he; exact z4EPInBox_mem hP0Box ((z4Rebase_edges_mem z4P0 k0 e).mp he)
    have hV : z4B2Valid 3 (z4Rebase q ke.succ) (z4EPEdges z4P0) = true := z4B2Valid_all_sixty_neighbors k0 γ ke
    have cG := z4RebaseG_continuous M q ke.succ
    have cM_c : Continuous M_c :=
      ((continuous_star.comp (su3Mat_continuous.comp cG)).mul (su3K_continuous.comp (z4EPVal_continuous M rp0))).mul
        (su3Mat_continuous.comp cG)
    have hM_star (U : Configuration su3GaugeGroup (evenSide M)) : star (M_c U) = M_c U := by
      dsimp only [M_c]; rw [star_mul, star_mul, star_star, su3K_star, Matrix.mul_assoc]
    have hM_tr (U : Configuration su3GaugeGroup (evenSide M)) : (M_c U).trace = 0 := by
      dsimp only [M_c]; rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, su3K_trace]
    have hM_sq (U : Configuration su3GaugeGroup (evenSide M)) :
        (M_c U * M_c U).trace.re / 3 = (su3K (torusPlaq M U 0) * su3K (torusPlaq M U 0)).trace.re / 3 := by
      have htr : (M_c U * M_c U).trace = (su3K (z4EPVal M U rp0) * su3K (z4EPVal M U rp0)).trace := by
        dsimp only [M_c]
        calc (star (su3Mat (z4RebaseG M U q ke.succ)) * su3K (z4EPVal M U rp0) * su3Mat (z4RebaseG M U q ke.succ) *
              (star (su3Mat (z4RebaseG M U q ke.succ)) * su3K (z4EPVal M U rp0) * su3Mat (z4RebaseG M U q ke.succ))).trace
            = (star (su3Mat (z4RebaseG M U q ke.succ)) * su3K (z4EPVal M U rp0) *
                (su3Mat (z4RebaseG M U q ke.succ) * star (su3Mat (z4RebaseG M U q ke.succ))) *
                su3K (z4EPVal M U rp0) * su3Mat (z4RebaseG M U q ke.succ)).trace := by simp only [Matrix.mul_assoc]
          _ = (su3Mat (z4RebaseG M U q ke.succ) *
                (star (su3Mat (z4RebaseG M U q ke.succ)) * su3K (z4EPVal M U rp0) * su3K (z4EPVal M U rp0))).trace := by
                rw [su3Mat_mul_star, Matrix.mul_one, Matrix.trace_mul_comm]
          _ = ((su3Mat (z4RebaseG M U q ke.succ) * star (su3Mat (z4RebaseG M U q ke.succ))) *
                (su3K (z4EPVal M U rp0) * su3K (z4EPVal M U rp0))).trace := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [su3Mat_mul_star, Matrix.one_mul]
      rw [htr]; change su3K0 (z4EPVal M U rp0) = su3K0 (torusPlaq M U 0)
      rw [← su3K0_z4Rebase_eq M U z4P0 k0, z4EPVal_z4P0]
    have hbase_eq : embedEdge M (z4EPEdge q ke.succ) = (embedSite M (z4Rebase q ke.succ).x, (z4Rebase q ke.succ).μ) := by
      rw [← z4Rebase_baseEdge q ke.succ]; unfold z4EPEdge embedEdge; cases (z4Rebase q ke.succ).negDir <;> rfl
    have he_box : z4InBox (z4EPEdge q ke.succ).s = true :=
      z4EPInBox_mem hqBox (by fin_cases ke <;> simp [z4EPEdges])
    have he_not_rp0 : (z4EPEdges rp0).contains (z4EPEdge q ke.succ) = false := by
      rw [z4_contains_false_iff] at he_not_P0 ⊢
      exact fun hm => he_not_P0 ((z4Rebase_edges_mem z4P0 k0 _).mp hm)
    have he0_box : z4InBox (z4EPEdge (z4Rebase q ke.succ) 0).s = true := z4EPInBox_rebase_base hqBox ke.succ
    have hM_indep_base (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        M_c (Function.update U (embedSite M (z4Rebase q ke.succ).x, (z4Rebase q ke.succ).μ) u) = M_c U := by
      rw [← hbase_eq]; dsimp only [M_c]
      rw [← z4Rebase_baseEdge q ke.succ, z4RebaseG_indep_base hM hq_ne hqBox ke.succ he0_box U u,
        z4Rebase_baseEdge q ke.succ, z4EPVal_indep hM hrp0_Box he_box he_not_rp0 U u]
    have hM_indep_out (e : Z4Edge) (heB : z4InBox e.s = true)
        (hnot : (z4EPEdges z4P0 ++ z4EPEdges (z4Rebase q ke.succ)).contains e = false)
        (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        M_c (Function.update U (embedEdge M e) u) = M_c U := by
      obtain ⟨hnotP0, hnotRp⟩ := z4_not_mem_cat hnot
      have hnotRp0 : (z4EPEdges rp0).contains e = false := by
        rw [z4_contains_false_iff] at hnotP0 ⊢
        exact fun hm => hnotP0 ((z4Rebase_edges_mem z4P0 k0 _).mp hm)
      have hnotQ : (z4EPEdges q).contains e = false := by
        rw [z4_contains_false_iff] at hnotRp ⊢
        exact fun hm => hnotRp ((z4Rebase_edges_mem q ke.succ _).mpr hm)
      dsimp only [M_c]
      rw [z4RebaseG_indep_of_ep_clean hM hq_ne hqBox ke.succ heB hnotQ U u,
        z4EPVal_indep hM hrp0_Box heB hnotRp0 U u]
    exact z4B2_le_of_b1Witness M hM bcent ek0N ek02N b1S bS h1 h2 h3 o1 o2 o3 s3 s2 s1 b3 b2
      hW hP3 hEk0 hEk02 (z4Rebase q ke.succ) (z4Rebase_mu_ne_nu hq_ne ke.succ) hV
      M_c cM_c hM_star hM_tr hM_sq hM_indep_base hM_indep_out
  refine ⟨hB2_all, ?_⟩
  -- Helper for Schur `c ∈ {1, 3, 4}`: `|R_{0, c}| ≤ (15/4) √(E[φ_c²] * (b1S / 72000))`!
  have hschur_c (c : Fin 6) (φ : G3 → ℝ) (cφ : Continuous φ) (momV : Nat)
      (hbasis : ∀ U : G3, mmBasis c U = ((φ U : ℝ) : ℂ) • su3K U)
      (hmom : torusSysAVec M β momV = torusExpect M β (fun U => φ (torusPlaq M U 0) ^ 2)) :
      torusRExt M β 0 c ^ 2 ≤
        ((15 / 4 : ℝ) * torusSysAVec M β momV) * ((((15 * b1S) / 4 : Int) : ℝ) / 72000) := by
    have hdiv_eq : ((((15 * b1S) / 4 : Int) : ℝ) / 72000) = (15 / 4 : ℝ) * ((b1S : ℝ) / 72000) := by
      have h4 : 4 ∣ (15 * b1S) := dvd_mul_of_dvd_right hb1_div4 15
      rw [int_div_cast_real (by omega : (0 : Int) < 4) h4]; push_cast; ring
    rw [hdiv_eq, torusRExt_symm M β 0 c]
    have hsum_eq : torusRExt M β c 0 = ∑ α : Fin 5,
        torusExpect M β (fun U => φ (torusPlaq M U 0) *
          ((su3K (z4EPVal M U (z4StarPlaq z4P0 α.succ)) * su3K (torusPlaq M U 0)).trace.re / 3)) := by
      unfold torusRExt singleLinkExt
      rw [torusExpect_finset_sum M β Finset.univ _ fun α _ =>
        (Complex.continuous_re.comp (((mmBasis_continuous c).comp (torusPlaq_continuous M 0)).mul
          ((mmBasis_continuous 0).comp (torusPlaq_continuous M α.succ))).matrix_trace).div_const 3]
      refine Finset.sum_congr rfl fun α _ => congrArg (torusExpect M β) (funext fun U => ?_)
      change (mmBasis c (torusPlaq M U 0) * su3K (torusPlaq M U α.succ)).trace.re / 3 = _
      rw [hbasis, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.trace_mul_comm,
        z4EPVal_starP0_eq_torusPlaq M U α.succ]
      ring
    have hb1_nnR : 0 ≤ (b1S : ℝ) / 72000 := div_nonneg (by exact_mod_cast hb1_nn) (by norm_num)
    have hm_nn : 0 ≤ torusSysAVec M β momV := by rw [hmom]; exact torusExpect_nonneg M β fun _ => sq_nonneg _
    have hterm (α : Fin 5) :
        |torusExpect M β (fun U => φ (torusPlaq M U 0) *
          ((su3K (z4EPVal M U (z4StarPlaq z4P0 α.succ)) * su3K (torusPlaq M U 0)).trace.re / 3))| ≤
          (3 / 4 : ℝ) * Real.sqrt (torusSysAVec M β momV * ((b1S : ℝ) / 72000)) := by
      set q := z4StarPlaq z4P0 α.succ
      have hgeom := z4BaseEdgeNotInP0_all_60 0 α 1
      have hqBox : z4EPInBox q = true := hgeom.1
      have hnotP0 : (z4EPEdges z4P0).contains (z4EPEdge q 2) = false := hgeom.2
      have heBox : z4InBox (z4EPEdge q 2).s = true := z4EPInBox_mem hqBox (by simp [z4EPEdges])
      have hP0Box : z4EPInBox z4P0 = true := by decide
      have hP0_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
          torusPlaq M (Function.update U (embedEdge M (z4EPEdge q 2)) u) 0 = torusPlaq M U 0 := by
        rw [← z4EPVal_z4P0, ← z4EPVal_z4P0]
        exact z4EPVal_indep hM hP0Box heBox hnotP0 U u
      have hsd := z4Shadow_sd_rebase hM hβ q (z4StarPlaq_mu_ne_nu (by decide) α.succ) hqBox 2
        (φ := fun U => φ (torusPlaq M U 0)) (cφ.comp (torusPlaq_continuous M 0)) (fun U u => by rw [hP0_indep U u])
        (M_obs := fun U => su3K (torusPlaq M U 0)) (su3K_continuous.comp (torusPlaq_continuous M 0))
        (fun U => su3K_star _) (fun U => su3K_trace _) (fun U u => by rw [hP0_indep U u])
      dsimp only at hsd
      let M_c (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
        star (su3Mat (z4RebaseG M U q 2)) * su3K (torusPlaq M U 0) * su3Mat (z4RebaseG M U q 2)
      have cG := z4RebaseG_continuous M q 2
      have cMc : Continuous M_c :=
        ((continuous_star.comp (su3Mat_continuous.comp cG)).mul (su3K_continuous.comp (torusPlaq_continuous M 0))).mul
          (su3Mat_continuous.comp cG)
      have hcs := torusExpect_cs M β (F := fun U => φ (torusPlaq M U 0)) (G := z4Shadow M β (z4Rebase q 2) M_c)
        (cφ.comp (torusPlaq_continuous M 0)) (z4Shadow_continuous M β (z4Rebase q 2) cMc)
      have hb2_le : z4B2 M β (z4Rebase q 2) M_c ≤ (b1S : ℝ) / 72000 := by
        have hb := hB2_all 0 α 1
        have hrew_q : z4StarPlaq (z4Rebase z4P0 0) α.succ = q := rfl
        have hrew_m : (fun U => star (su3Mat (z4RebaseG M U q 2)) * su3K (z4EPVal M U (z4Rebase z4P0 0)) *
            su3Mat (z4RebaseG M U q 2)) = M_c :=
          funext fun U => by dsimp only [M_c]; rw [show z4Rebase z4P0 0 = z4P0 from rfl, z4EPVal_z4P0]
        change z4B2 M β (z4Rebase (z4StarPlaq (z4Rebase z4P0 0) α.succ) 2)
          (fun U => star (su3Mat (z4RebaseG M U (z4StarPlaq (z4Rebase z4P0 0) α.succ) 2)) *
            su3K (z4EPVal M U (z4Rebase z4P0 0)) *
            su3Mat (z4RebaseG M U (z4StarPlaq (z4Rebase z4P0 0) α.succ) 2)) ≤ (b1S : ℝ) / 72000 at hb
        rw [hrew_q] at hb
        rwa [hrew_m] at hb
      have hsh_le : torusExpect M β (fun U => z4Shadow M β (z4Rebase q 2) M_c U ^ 2) ≤ (9 / 16 : ℝ) * ((b1S : ℝ) / 72000) := by
        unfold z4B2 at hb2_le; linarith
      have hsgn_abs : |if z4RebaseIsInv q 2 then (-1 : ℝ) else 1| = 1 := by
        cases z4RebaseIsInv q 2 <;> norm_num
      rw [hsd, abs_mul, hsgn_abs, one_mul]
      have hsq : torusExpect M β (fun U => φ (torusPlaq M U 0) * z4Shadow M β (z4Rebase q 2) M_c U) ^ 2 ≤
          ((3 / 4 : ℝ) * Real.sqrt (torusSysAVec M β momV * ((b1S : ℝ) / 72000))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hm_nn hb1_nnR)]
        rw [← hmom] at hcs
        have hmul := mul_le_mul_of_nonneg_left hsh_le hm_nn
        nlinarith [hcs, hmul]
      have hrhs_nn : 0 ≤ (3 / 4 : ℝ) * Real.sqrt (torusSysAVec M β momV * ((b1S : ℝ) / 72000)) := by positivity
      rw [abs_le]; constructor <;> nlinarith
    have habs : |torusRExt M β c 0| ≤ (15 / 4 : ℝ) * Real.sqrt (torusSysAVec M β momV * ((b1S : ℝ) / 72000)) := by
      rw [hsum_eq]
      calc |∑ α : Fin 5, torusExpect M β (fun U => φ (torusPlaq M U 0) *
              ((su3K (z4EPVal M U (z4StarPlaq z4P0 α.succ)) * su3K (torusPlaq M U 0)).trace.re / 3))|
          ≤ ∑ α : Fin 5, |torusExpect M β (fun U => φ (torusPlaq M U 0) *
              ((su3K (z4EPVal M U (z4StarPlaq z4P0 α.succ)) * su3K (torusPlaq M U 0)).trace.re / 3))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _α : Fin 5, ((3 / 4 : ℝ) * Real.sqrt (torusSysAVec M β momV * ((b1S : ℝ) / 72000))) :=
            Finset.sum_le_sum fun α _ => hterm α
        _ = (15 / 4 : ℝ) * Real.sqrt (torusSysAVec M β momV * ((b1S : ℝ) / 72000)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsq : torusRExt M β c 0 ^ 2 ≤ ((15 / 4 : ℝ) * Real.sqrt (torusSysAVec M β momV * ((b1S : ℝ) / 72000))) ^ 2 := by
      have h1 := abs_le.mp habs
      have hnn : 0 ≤ (15 / 4 : ℝ) * Real.sqrt (torusSysAVec M β momV * ((b1S : ℝ) / 72000)) := by positivity
      nlinarith
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hm_nn hb1_nnR)] at hsq
    linarith
  refine ⟨hschur_c 1 su3X su3X_continuous 2 (fun _ => rfl) rfl,
    hschur_c 3 (fun U => su3X U ^ 2) (su3X_continuous.pow 2) 6 (fun _ => rfl) ?_,
    hschur_c 4 (fun U => su3Y U ^ 2) (su3Y_continuous.pow 2) 8 (fun _ => rfl) ?_⟩
  · unfold torusSysAVec; congr 1; funext U
    simp only [sysAEntry, show (6 : Nat) < 16 by decide, ↓reduceIte]
    change su3X (torusPlaq M U 0) ^ 4 = (su3X (torusPlaq M U 0) ^ 2) ^ 2; ring
  · unfold torusSysAVec; congr 1; funext U
    simp only [sysAEntry, show (8 : Nat) < 16 by decide, ↓reduceIte]
    change su3Y (torusPlaq M U 0) ^ 4 = (su3Y (torusPlaq M U 0) ^ 2) ^ 2; ring

/-- Unified bound on `E[(z4F2 - 1/2)²]` (`isR1 = true`) and `E[(z4F4 - 1/2)²]` (`isR1 = false`)
    directly from the 60-neighbor `z4B2 ≤ b1S / 72000` bound + `checkRadWitness` + cross AM-GM! -/
private lemma z4_fm_half_sq_le (M : ℕ+) (hM : 4 ≤ M.val) (bcent : Nat)
    (isR1 : Bool) (ek02N aS bS b1S cinvS cb1S rad0S rad1S : Int)
    (hRad : checkRadWitness bcent ek02N aS bS rad0S rad1S = true)
    (hb1_nn : 0 ≤ b1S) (hcinv_nn : 0 ≤ cinvS) (hcb1_nn : 0 ≤ cb1S)
    (hCross : 16 * cinvS * cb1S ≥ 225 * b1S * 72000)
    (hEk02 : torusExpect M ((bcent : ℝ) / 100) (fun U => su3K0 (torusPlaq M U 0) ^ 2) ≤ (ek02N : ℝ) / 180000000000000)
    (hB2_all : ∀ (k0 : Fin 4) (γ : Fin 5) (ke : Fin 3),
      let rp0 := z4Rebase z4P0 k0
      let q := z4StarPlaq rp0 γ.succ
      let M_c (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
        star (su3Mat (z4RebaseG M U q ke.succ)) * su3K (z4EPVal M U rp0) * su3Mat (z4RebaseG M U q ke.succ)
      z4B2 M ((bcent : ℝ) / 100) (z4Rebase q ke.succ) M_c ≤ (b1S : ℝ) / 72000) :
    let β : ℝ := (bcent : ℝ) / 100
    let Fm : Configuration su3GaugeGroup (evenSide M) → ℝ := if isR1 then z4F2 M else z4F4 M
    let cK0 : ℝ := if isR1 then 5 / 36 else 5 / 72
    let cRad : ℝ := if isR1 then 5 / 2 else 5 / 4
    let cOff : ℝ := if isR1 then 405 / 32 else 855 / 64
    torusExpect M β (fun U => (Fm U - 1 / 2) ^ 2) ≤
      (1 + (cinvS : ℝ) / 72000) * torusExpect M β (fun U => (su3K0 (torusPlaq M U 0) - 1 / 2) ^ 2) +
      (cb1S : ℝ) / 72000 +
      cK0 * torusExpect M β (fun U => su3K0 (torusPlaq M U 0)) +
      cRad * ((rad0S : ℝ) / 72000 + ((rad1S : ℝ) / 72000) * torusP3 M β) +
      cOff * ((b1S : ℝ) / 72000) := by
  intro β Fm cK0 cRad cOff
  have hβ : 0 ≤ β := by positivity
  have hP3_nn : 0 ≤ torusP3 M β := (wilsonTorus_osrp_hankel_and_sd_c1_transfer_ratio M hβ).1.1
  set b1 : ℝ := (b1S : ℝ) / 72000
  set cinv : ℝ := (cinvS : ℝ) / 72000
  set cb1 : ℝ := (cb1S : ℝ) / 72000
  set rad0 : ℝ := (rad0S : ℝ) / 72000
  set rad1 : ℝ := (rad1S : ℝ) / 72000
  have hb1_nnR : 0 ≤ b1 := div_nonneg (by exact_mod_cast hb1_nn) (by norm_num)
  have hcinv_nnR : 0 ≤ cinv := div_nonneg (by exact_mod_cast hcinv_nn) (by norm_num)
  have hcb1_nnR : 0 ≤ cb1 := div_nonneg (by exact_mod_cast hcb1_nn) (by norm_num)
  -- Unpack `checkRadWitness` to prove `√(0.1944 * E[k_0²] * β * P_3) ≤ rad0 + rad1 * P_3`!
  have hrad_bound : Real.sqrt ((243 / 10000 : ℝ) * torusExpect M β (fun U => su3K0 (torusPlaq M U 0) ^ 2) * (8 * β * torusP3 M β)) ≤
      rad0 + rad1 * torusP3 M β := by
    unfold checkRadWitness at hRad
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hRad
    rcases hRad with ⟨⟨⟨⟨⟨_, _⟩, hek02_nn⟩, hrad0_nn⟩, hrad1_nn⟩, hrad_ineq⟩
    have hrad0_nnR : 0 ≤ rad0 := div_nonneg (by exact_mod_cast hrad0_nn) (by norm_num)
    have hrad1_nnR : 0 ≤ rad1 := div_nonneg (by exact_mod_cast hrad1_nn) (by norm_num)
    have hR : (1944 : ℝ) * (ek02N : ℝ) * (bcent : ℝ) * (72000 * 72000) ≤
        4 * (rad0S : ℝ) * (rad1S : ℝ) * 1000000 * 180000000000000 := by
      simpa only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
        (Int.cast_le (R := ℝ)).mpr hrad_ineq
    have h4rr : (243 / 10000 : ℝ) * ((ek02N : ℝ) / 180000000000000) * (8 * β) ≤ 4 * rad0 * rad1 := by
      have hdiv := div_le_div_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ 72000 * 72000 * 1000000 * 180000000000000)
      have hL : (1944 : ℝ) * (ek02N : ℝ) * (bcent : ℝ) * (72000 * 72000) /
            (72000 * 72000 * 1000000 * 180000000000000) =
          (243 / 10000 : ℝ) * ((ek02N : ℝ) / 180000000000000) * (8 * β) := by dsimp only [β]; ring
      have hRi : 4 * (rad0S : ℝ) * (rad1S : ℝ) * 1000000 * 180000000000000 /
            (72000 * 72000 * 1000000 * 180000000000000) = 4 * rad0 * rad1 := by dsimp only [rad0, rad1]; ring
      rwa [hL, hRi] at hdiv
    rw [Real.sqrt_le_iff]
    refine ⟨add_nonneg hrad0_nnR (mul_nonneg hrad1_nnR hP3_nn), ?_⟩
    have hmul1 : (243 / 10000 : ℝ) * torusExpect M β (fun U => su3K0 (torusPlaq M U 0) ^ 2) * (8 * β * torusP3 M β) ≤
        ((243 / 10000 : ℝ) * ((ek02N : ℝ) / 180000000000000) * (8 * β)) * torusP3 M β := by
      have h1 : (243 / 10000 : ℝ) * torusExpect M β (fun U => su3K0 (torusPlaq M U 0) ^ 2) * (8 * β * torusP3 M β) =
          ((243 / 10000 : ℝ) * (8 * β * torusP3 M β)) * torusExpect M β (fun U => su3K0 (torusPlaq M U 0) ^ 2) := by ring
      have h2 : ((243 / 10000 : ℝ) * ((ek02N : ℝ) / 180000000000000) * (8 * β)) * torusP3 M β =
          ((243 / 10000 : ℝ) * (8 * β * torusP3 M β)) * ((ek02N : ℝ) / 180000000000000) := by ring
      rw [h1, h2]; exact mul_le_mul_of_nonneg_left hEk02 (by positivity)
    nlinarith [sq_nonneg (rad0 - rad1 * torusP3 M β), mul_le_mul_of_nonneg_right h4rr hP3_nn]
  -- Define index set `I = S ×ˢ Finset.univ` (`|I| = 10` for `isR1`, `|I| = 20` for `!isR1`), `A`, and `T_i`!
  let S : Finset (Fin 4) := if isR1 then {0, 2} else Finset.univ
  let I : Finset (Fin 4 × Fin 5) := S ×ˢ (Finset.univ : Finset (Fin 5))
  let m : ℝ := if isR1 then 2 else 4
  have hm_pos : 0 < m := by dsimp only [m]; cases isR1 <;> norm_num
  have hI_card : (I.card : ℝ) = 5 * m := by
    dsimp only [I, S, m]; cases isR1 <;> simp [Finset.card_product] <;> norm_num
  let A (U : Configuration su3GaugeGroup (evenSide M)) : ℝ := su3K0 (torusPlaq M U 0) - 1 / 2
  have cA : Continuous A :=
    ((Complex.continuous_re.comp (((su3K_continuous.comp (torusPlaq_continuous M 0)).mul
      (su3K_continuous.comp (torusPlaq_continuous M 0))).matrix_trace)).div_const 3).sub continuous_const
  let T (i : Fin 4 × Fin 5) (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
    (su3K (z4EPVal M U (z4Rebase z4P0 i.1)) *
      su3K (z4EPVal M U (z4StarPlaq (z4Rebase z4P0 i.1) i.2.succ))).trace.re / 3
  have cT (i : Fin 4 × Fin 5) : Continuous (T i) :=
    (Complex.continuous_re.comp (((su3K_continuous.comp (z4EPVal_continuous M _)).mul
      (su3K_continuous.comp (z4EPVal_continuous M _))).matrix_trace)).div_const 3
  have hFm_eq (U : Configuration su3GaugeGroup (evenSide M)) :
      Fm U - 1 / 2 = A U + (1 / m) * ∑ i ∈ I, T i U := by
    have hEF (k : Fin 4) : z4EdgeForce M z4P0 k U = su3K0 (torusPlaq M U 0) + ∑ γ : Fin 5, T (k, γ) U := by
      rw [z4EdgeForce_eq_k0_add_sum M z4P0 (by decide) k U, z4EPVal_z4P0]
    dsimp only [Fm, I, S, m, A]
    cases isR1
    · simp only [Bool.false_eq_true, ↓reduceIte, z4F4, Finset.sum_product, hEF,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · simp only [↓reduceIte, z4F2, Finset.sum_product, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2), hEF]
      ring
  -- Bound 1 (Cross): `E[A * T i] ≤ (3/4) * √(E[A²] * b1)` for every `i ∈ I`!
  have hA2_nn : 0 ≤ torusExpect M β (fun U => A U ^ 2) := torusExpect_nonneg M β fun _ => sq_nonneg _
  have hcross_i (i : Fin 4 × Fin 5) :
      torusExpect M β (fun U => A U * T i U) ≤ (3 / 4 : ℝ) * Real.sqrt (torusExpect M β (fun U => A U ^ 2) * b1) := by
    set rp0 := z4Rebase z4P0 i.1
    set q := z4StarPlaq rp0 i.2.succ
    have hgeom := z4BaseEdgeNotInP0_all_60 i.1 i.2 1
    have hqBox : z4EPInBox q = true := hgeom.1
    have hnotP0 : (z4EPEdges z4P0).contains (z4EPEdge q 2) = false := hgeom.2
    have heBox : z4InBox (z4EPEdge q 2).s = true := z4EPInBox_mem hqBox (by simp [z4EPEdges])
    have hP0Box : z4EPInBox z4P0 = true := by decide
    have hrp0Box : z4EPInBox rp0 = true := by
      unfold z4EPInBox; rw [List.all_eq_true]
      intro e he; exact z4EPInBox_mem hP0Box ((z4Rebase_edges_mem z4P0 i.1 e).mp he)
    have hnotRp0 : (z4EPEdges rp0).contains (z4EPEdge q 2) = false := by
      rw [z4_contains_false_iff] at hnotP0 ⊢
      exact fun hm => hnotP0 ((z4Rebase_edges_mem z4P0 i.1 _).mp hm)
    have hA_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        A (Function.update U (embedEdge M (z4EPEdge q 2)) u) = A U := by
      dsimp only [A]; rw [← z4EPVal_z4P0, ← z4EPVal_z4P0, z4EPVal_indep hM hP0Box heBox hnotP0 U u]
    have hM_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        su3K (z4EPVal M (Function.update U (embedEdge M (z4EPEdge q 2)) u) rp0) = su3K (z4EPVal M U rp0) := by
      rw [z4EPVal_indep hM hrp0Box heBox hnotRp0 U u]
    have hrew : (fun U => A U * T i U) =
        fun U => A U * ((su3K (z4EPVal M U q) * su3K (z4EPVal M U rp0)).trace.re / 3) :=
      funext fun U => by dsimp only [T, rp0, q]; rw [Matrix.trace_mul_comm]
    rw [hrew]
    have hsd := z4Shadow_sd_rebase hM hβ q (z4StarPlaq_mu_ne_nu (z4Rebase_mu_ne_nu (by decide) i.1) i.2.succ)
      hqBox 2 (φ := A) cA hA_indep (M_obs := fun U => su3K (z4EPVal M U rp0))
      (su3K_continuous.comp (z4EPVal_continuous M rp0)) (fun _ => su3K_star _) (fun _ => su3K_trace _) hM_indep
    dsimp only at hsd; rw [hsd]
    let M_c (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
      star (su3Mat (z4RebaseG M U q 2)) * su3K (z4EPVal M U rp0) * su3Mat (z4RebaseG M U q 2)
    have cG := z4RebaseG_continuous M q 2
    have cMc : Continuous M_c :=
      ((continuous_star.comp (su3Mat_continuous.comp cG)).mul (su3K_continuous.comp (z4EPVal_continuous M rp0))).mul
        (su3Mat_continuous.comp cG)
    have hcs := torusExpect_cs M β cA (z4Shadow_continuous M β (z4Rebase q 2) cMc)
    have hb2_le : z4B2 M β (z4Rebase q 2) M_c ≤ b1 := hB2_all i.1 i.2 1
    have hsh_le : torusExpect M β (fun U => z4Shadow M β (z4Rebase q 2) M_c U ^ 2) ≤ (9 / 16 : ℝ) * b1 := by
      unfold z4B2 at hb2_le; linarith
    have hsgn_sq : (if z4RebaseIsInv q 2 then (-1 : ℝ) else 1) ^ 2 = 1 := by cases z4RebaseIsInv q 2 <;> norm_num
    have hsq : ((if z4RebaseIsInv q 2 then (-1 : ℝ) else 1) *
        torusExpect M β (fun U => A U * z4Shadow M β (z4Rebase q 2) M_c U)) ^ 2 ≤
        ((3 / 4 : ℝ) * Real.sqrt (torusExpect M β (fun U => A U ^ 2) * b1)) ^ 2 := by
      rw [mul_pow, hsgn_sq, one_mul, mul_pow, Real.sq_sqrt (mul_nonneg hA2_nn hb1_nnR)]
      have hmul := mul_le_mul_of_nonneg_left hsh_le hA2_nn
      nlinarith [hcs, hmul]
    nlinarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) * Real.sqrt (torusExpect M β (fun U => A U ^ 2) * b1) by positivity]
  -- Bound 2 (Diagonal): `E[T i²] ≤ (1/18) E[k_0] + rad0 + rad1 * P_3` for every `i ∈ I`!
  have hdiag_i (i : Fin 4 × Fin 5) :
      torusExpect M β (fun U => T i U ^ 2) ≤
        (1 / 18 : ℝ) * torusExpect M β (fun U => su3K0 (torusPlaq M U 0)) + (rad0 + rad1 * torusP3 M β) := by
    set rp0 := z4Rebase z4P0 i.1
    set q := z4StarPlaq rp0 i.2.succ
    set rq := z4Rebase q 2
    have hgeom := z4BaseEdgeNotInP0_all_60 i.1 i.2 1
    have hqBox : z4EPInBox q = true := hgeom.1
    have hnotP0 : (z4EPEdges z4P0).contains (z4EPEdge q 2) = false := hgeom.2
    have heBox : z4InBox (z4EPEdge q 2).s = true := z4EPInBox_mem hqBox (by simp [z4EPEdges])
    have hP0Box : z4EPInBox z4P0 = true := by decide
    have hrp0Box : z4EPInBox rp0 = true := by
      unfold z4EPInBox; rw [List.all_eq_true]
      intro e he; exact z4EPInBox_mem hP0Box ((z4Rebase_edges_mem z4P0 i.1 e).mp he)
    have hnotRp0 : (z4EPEdges rp0).contains (z4EPEdge q 2) = false := by
      rw [z4_contains_false_iff] at hnotP0 ⊢
      exact fun hm => hnotP0 ((z4Rebase_edges_mem z4P0 i.1 _).mp hm)
    let M_c (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
      star (su3Mat (z4RebaseG M U q 2)) * su3K (z4EPVal M U rp0) * su3Mat (z4RebaseG M U q 2)
    have cG := z4RebaseG_continuous M q 2
    have cMc : Continuous M_c :=
      ((continuous_star.comp (su3Mat_continuous.comp cG)).mul (su3K_continuous.comp (z4EPVal_continuous M rp0))).mul
        (su3Mat_continuous.comp cG)
    have hMc_star (U : Configuration su3GaugeGroup (evenSide M)) : star (M_c U) = M_c U := by
      dsimp only [M_c]; rw [star_mul, star_mul, star_star, su3K_star, Matrix.mul_assoc]
    have hMc_tr (U : Configuration su3GaugeGroup (evenSide M)) : (M_c U).trace = 0 := by
      dsimp only [M_c]; rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, su3K_trace]
    have hMc_sq (U : Configuration su3GaugeGroup (evenSide M)) :
        (M_c U * M_c U).trace.re / 3 = su3K0 (torusPlaq M U 0) := by
      have htr : (M_c U * M_c U).trace = (su3K (z4EPVal M U rp0) * su3K (z4EPVal M U rp0)).trace := by
        dsimp only [M_c]
        calc (star (su3Mat (z4RebaseG M U q 2)) * su3K (z4EPVal M U rp0) * su3Mat (z4RebaseG M U q 2) *
              (star (su3Mat (z4RebaseG M U q 2)) * su3K (z4EPVal M U rp0) * su3Mat (z4RebaseG M U q 2))).trace
            = (star (su3Mat (z4RebaseG M U q 2)) * su3K (z4EPVal M U rp0) *
                (su3Mat (z4RebaseG M U q 2) * star (su3Mat (z4RebaseG M U q 2))) *
                su3K (z4EPVal M U rp0) * su3Mat (z4RebaseG M U q 2)).trace := by simp only [Matrix.mul_assoc]
          _ = (su3Mat (z4RebaseG M U q 2) *
                (star (su3Mat (z4RebaseG M U q 2)) * su3K (z4EPVal M U rp0) * su3K (z4EPVal M U rp0))).trace := by
                rw [su3Mat_mul_star, Matrix.mul_one, Matrix.trace_mul_comm]
          _ = ((su3Mat (z4RebaseG M U q 2) * star (su3Mat (z4RebaseG M U q 2))) *
                (su3K (z4EPVal M U rp0) * su3K (z4EPVal M U rp0))).trace := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [su3Mat_mul_star, Matrix.one_mul]
      rw [htr]; change su3K0 (z4EPVal M U rp0) = su3K0 (torusPlaq M U 0)
      rw [← su3K0_z4Rebase_eq M U z4P0 i.1, z4EPVal_z4P0]
    have hbase_eq : embedEdge M (z4EPEdge q 2) = (embedSite M rq.x, rq.μ) := by
      rw [← z4Rebase_baseEdge q 2]; unfold z4EPEdge embedEdge; cases rq.negDir <;> rfl
    have hq_ne : q.μ ≠ q.ν := z4StarPlaq_mu_ne_nu (z4Rebase_mu_ne_nu (by decide) i.1) i.2.succ
    have he0_box : z4InBox (z4EPEdge (z4Rebase q 2) 0).s = true := z4EPInBox_rebase_base hqBox 2
    have hMc_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        M_c (Function.update U (embedSite M rq.x, rq.μ) u) = M_c U := by
      rw [← hbase_eq]; dsimp only [M_c]
      rw [← z4Rebase_baseEdge q 2, z4RebaseG_indep_base hM hq_ne hqBox 2 he0_box U u,
        z4Rebase_baseEdge q 2, z4EPVal_indep hM hrp0Box heBox hnotRp0 U u]
    have hT_sq_eq (U : Configuration su3GaugeGroup (evenSide M)) :
        T i U ^ 2 = su3Km (plaqAtEdge U (embedSite M rq.x) rq.μ rq.ν rq.negDir) (M_c U) ^ 2 := by
      have hK_eq : T i U = (if z4RebaseIsInv q 2 then (-1 : ℝ) else 1) * su3Km (z4EPVal M U rq) (M_c U) := by
        dsimp only [T, rp0, q, rq, M_c]
        rw [Matrix.trace_mul_comm, z4Rebase_eq M U q 2]
        cases z4RebaseIsInv q 2
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
          rw [su3K_conj, su3Km_eq_trace_K _ (hMc_star U) (hMc_tr U)]
          dsimp only [M_c]
          congr 2
          calc (su3Mat (z4RebaseG M U q 2) * su3K (z4EPVal M U (z4Rebase q 2)) *
                star (su3Mat (z4RebaseG M U q 2)) * su3K (z4EPVal M U rp0)).trace
              = (su3K (z4EPVal M U (z4Rebase q 2)) * star (su3Mat (z4RebaseG M U q 2)) *
                  su3K (z4EPVal M U rp0) * su3Mat (z4RebaseG M U q 2)).trace := by
                    rw [Matrix.mul_assoc (su3Mat (z4RebaseG M U q 2)),
                      Matrix.mul_assoc (su3Mat (z4RebaseG M U q 2)),
                      Matrix.trace_mul_comm (su3Mat (z4RebaseG M U q 2))]
            _ = _ := by dsimp only [q, rp0]; simp only [Matrix.mul_assoc]
        · simp only [↓reduceIte, neg_one_mul]
          exact su3Km_conj_inv (z4RebaseG M U q 2) (z4EPVal M U (z4Rebase q 2)) (su3K_star _) (su3K_trace _)
      rw [hK_eq, mul_pow]
      cases z4RebaseIsInv q 2 <;> simp [z4EPVal]
    have hwk2 := (torusExpect_edge_PhiR_and_quad_bounds M hβ (embedSite M rq.x)
      (z4Rebase_mu_ne_nu hq_ne 2) rq.negDir cMc hMc_star hMc_tr hMc_indep).2.1
    dsimp only at hwk2
    simp_rw [hMc_sq] at hwk2
    rw [show (fun U => T i U ^ 2) = _ from funext hT_sq_eq]
    linarith [hwk2, hrad_bound]
  -- Bound 3 (Off-diagonal): `E[T i * T j] ≤ (9/16) * b1` for every `i ≠ j`!
  have hoff_ij (i j : Fin 4 × Fin 5) (hne : i ≠ j) :
      torusExpect M β (fun U => T i U * T j U) ≤ (9 / 16 : ℝ) * b1 := by
    obtain ⟨ke1, ke2, hcl⟩ := z4OffDiagClean_all_380 i.1 j.1 i.2 j.2 (by rwa [Prod.mk.eta, Prod.mk.eta])
    set rp1 := z4Rebase z4P0 i.1
    set rp2 := z4Rebase z4P0 j.1
    set q1 := z4StarPlaq rp1 i.2.succ
    set q2 := z4StarPlaq rp2 j.2.succ
    unfold z4OffDiagCleanPair at hcl
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcl
    rcases hcl with ⟨⟨hS1Box, hnot_e1⟩, hnot_e2⟩
    obtain ⟨hnot_e1_P0, hnot_e1_q2⟩ := z4_not_mem_cat hnot_e1
    obtain ⟨hnot_e2_P0q1, hnot_e2_sh1⟩ := z4_not_mem_cat hnot_e2
    obtain ⟨hnot_e2_P0, hnot_e2_q1⟩ := z4_not_mem_cat hnot_e2_P0q1
    have hP0Box : z4EPInBox z4P0 = true := by decide
    have hq1Box : z4EPInBox q1 = true := (z4BaseEdgeNotInP0_all_60 i.1 i.2 ke1).1
    have hq2Box : z4EPInBox q2 = true := (z4BaseEdgeNotInP0_all_60 j.1 j.2 ke2).1
    have hrp1Box : z4EPInBox rp1 = true := by
      unfold z4EPInBox; rw [List.all_eq_true]; intro e he; exact z4EPInBox_mem hP0Box ((z4Rebase_edges_mem z4P0 i.1 e).mp he)
    have hrp2Box : z4EPInBox rp2 = true := by
      unfold z4EPInBox; rw [List.all_eq_true]; intro e he; exact z4EPInBox_mem hP0Box ((z4Rebase_edges_mem z4P0 j.1 e).mp he)
    have he1Box : z4InBox (z4EPEdge q1 ke1.succ).s = true := z4EPInBox_mem hq1Box (by fin_cases ke1 <;> simp [z4EPEdges])
    have he2Box : z4InBox (z4EPEdge q2 ke2.succ).s = true := z4EPInBox_mem hq2Box (by fin_cases ke2 <;> simp [z4EPEdges])
    have hq1_ne : q1.μ ≠ q1.ν := z4StarPlaq_mu_ne_nu (z4Rebase_mu_ne_nu (by decide) i.1) i.2.succ
    have hq2_ne : q2.μ ≠ q2.ν := z4StarPlaq_mu_ne_nu (z4Rebase_mu_ne_nu (by decide) j.1) j.2.succ
    have hnot_rp (k : Fin 4) {e : Z4Edge} (hn : (z4EPEdges z4P0).contains e = false) :
        (z4EPEdges (z4Rebase z4P0 k)).contains e = false := by
      rw [z4_contains_false_iff] at hn ⊢; exact fun hm => hn ((z4Rebase_edges_mem z4P0 k _).mp hm)
    -- Step 1: SD on `q1` at `ke1.succ`
    have hTj_indep_e1 (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        T j (Function.update U (embedEdge M (z4EPEdge q1 ke1.succ)) u) = T j U := by
      dsimp only [T]
      rw [z4EPVal_indep hM hrp2Box he1Box (hnot_rp j.1 hnot_e1_P0) U u,
        z4EPVal_indep hM hq2Box he1Box hnot_e1_q2 U u]
    have hM1_indep_e1 (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        su3K (z4EPVal M (Function.update U (embedEdge M (z4EPEdge q1 ke1.succ)) u) rp1) = su3K (z4EPVal M U rp1) := by
      rw [z4EPVal_indep hM hrp1Box he1Box (hnot_rp i.1 hnot_e1_P0) U u]
    have hrew1 : (fun U => T i U * T j U) =
        fun U => T j U * ((su3K (z4EPVal M U q1) * su3K (z4EPVal M U rp1)).trace.re / 3) :=
      funext fun U => by dsimp only [T, rp1, q1]; rw [Matrix.trace_mul_comm]; ring
    rw [hrew1]
    have hsd1 := z4Shadow_sd_rebase hM hβ q1 hq1_ne hq1Box ke1.succ (φ := T j) (cT j) hTj_indep_e1
      (M_obs := fun U => su3K (z4EPVal M U rp1)) (su3K_continuous.comp (z4EPVal_continuous M rp1))
      (fun _ => su3K_star _) (fun _ => su3K_trace _) hM1_indep_e1
    dsimp only at hsd1; rw [hsd1]
    let M_c1 (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
      star (su3Mat (z4RebaseG M U q1 ke1.succ)) * su3K (z4EPVal M U rp1) * su3Mat (z4RebaseG M U q1 ke1.succ)
    have cG1 := z4RebaseG_continuous M q1 ke1.succ
    have cMc1 : Continuous M_c1 :=
      ((continuous_star.comp (su3Mat_continuous.comp cG1)).mul (su3K_continuous.comp (z4EPVal_continuous M rp1))).mul
        (su3Mat_continuous.comp cG1)
    let sh1 (U : Configuration su3GaugeGroup (evenSide M)) : ℝ := z4Shadow M β (z4Rebase q1 ke1.succ) M_c1 U
    have csh1 : Continuous sh1 := z4Shadow_continuous M β (z4Rebase q1 ke1.succ) cMc1
    -- Step 2: SD on `q2` at `ke2.succ`
    have hsh1_indep_e2 (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        sh1 (Function.update U (embedEdge M (z4EPEdge q2 ke2.succ)) u) = sh1 U := by
      dsimp only [sh1, z4Shadow, M_c1]
      have hnot_rq1 : (z4EPEdges (z4Rebase q1 ke1.succ)).contains (z4EPEdge q2 ke2.succ) = false := by
        rw [z4_contains_false_iff] at hnot_e2_sh1 ⊢
        intro hm; apply hnot_e2_sh1; unfold z4StarEdges; rw [z4StarPlaq_zero]; simp [hm]
      rw [z4EPVal_indep hM (z4StarInBox_imp_self hS1Box) he2Box hnot_rq1 U u,
        z4RebaseG_indep_of_ep_clean hM hq1_ne hq1Box ke1.succ he2Box hnot_e2_q1 U u,
        z4EPVal_indep hM hrp1Box he2Box (hnot_rp i.1 hnot_e2_P0) U u,
        edgeStarKtot_indep_of_not_mem hM (z4Rebase_mu_ne_nu hq1_ne ke1.succ) hS1Box he2Box hnot_e2_sh1 U u]
    have hM2_indep_e2 (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        su3K (z4EPVal M (Function.update U (embedEdge M (z4EPEdge q2 ke2.succ)) u) rp2) = su3K (z4EPVal M U rp2) := by
      rw [z4EPVal_indep hM hrp2Box he2Box (hnot_rp j.1 hnot_e2_P0) U u]
    have hrew2 : (fun U => T j U * sh1 U) =
        fun U => sh1 U * ((su3K (z4EPVal M U q2) * su3K (z4EPVal M U rp2)).trace.re / 3) :=
      funext fun U => by dsimp only [T, rp2, q2]; rw [Matrix.trace_mul_comm]; ring
    change (if z4RebaseIsInv q1 ke1.succ then (-1 : ℝ) else 1) * torusExpect M β (fun U => T j U * sh1 U) ≤ _
    rw [hrew2]
    have hsd2 := z4Shadow_sd_rebase hM hβ q2 hq2_ne hq2Box ke2.succ (φ := sh1) csh1 hsh1_indep_e2
      (M_obs := fun U => su3K (z4EPVal M U rp2)) (su3K_continuous.comp (z4EPVal_continuous M rp2))
      (fun _ => su3K_star _) (fun _ => su3K_trace _) hM2_indep_e2
    dsimp only at hsd2; rw [hsd2]
    let M_c2 (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
      star (su3Mat (z4RebaseG M U q2 ke2.succ)) * su3K (z4EPVal M U rp2) * su3Mat (z4RebaseG M U q2 ke2.succ)
    have cG2 := z4RebaseG_continuous M q2 ke2.succ
    have cMc2 : Continuous M_c2 :=
      ((continuous_star.comp (su3Mat_continuous.comp cG2)).mul (su3K_continuous.comp (z4EPVal_continuous M rp2))).mul
        (su3Mat_continuous.comp cG2)
    let sh2 (U : Configuration su3GaugeGroup (evenSide M)) : ℝ := z4Shadow M β (z4Rebase q2 ke2.succ) M_c2 U
    have csh2 : Continuous sh2 := z4Shadow_continuous M β (z4Rebase q2 ke2.succ) cMc2
    have hcs := torusExpect_cs M β csh1 csh2
    have hsh1_le : torusExpect M β (fun U => sh1 U ^ 2) ≤ (9 / 16 : ℝ) * b1 := by
      have hb := hB2_all i.1 i.2 ke1; unfold z4B2 at hb; linarith
    have hsh2_le : torusExpect M β (fun U => sh2 U ^ 2) ≤ (9 / 16 : ℝ) * b1 := by
      have hb := hB2_all j.1 j.2 ke2; unfold z4B2 at hb; linarith
    have hs1_nn : 0 ≤ torusExpect M β (fun U => sh1 U ^ 2) := torusExpect_nonneg M β fun _ => sq_nonneg _
    have hs2_nn : 0 ≤ torusExpect M β (fun U => sh2 U ^ 2) := torusExpect_nonneg M β fun _ => sq_nonneg _
    have hsgn1 : (if z4RebaseIsInv q1 ke1.succ then (-1 : ℝ) else 1) ^ 2 = 1 := by cases z4RebaseIsInv q1 ke1.succ <;> norm_num
    have hsgn2 : (if z4RebaseIsInv q2 ke2.succ then (-1 : ℝ) else 1) ^ 2 = 1 := by cases z4RebaseIsInv q2 ke2.succ <;> norm_num
    have hsq : ((if z4RebaseIsInv q1 ke1.succ then (-1 : ℝ) else 1) *
        ((if z4RebaseIsInv q2 ke2.succ then (-1 : ℝ) else 1) *
          torusExpect M β (fun U => sh1 U * sh2 U))) ^ 2 ≤ ((9 / 16 : ℝ) * b1) ^ 2 := by
      rw [mul_pow, hsgn1, one_mul, mul_pow, hsgn2, one_mul]
      have hmul := mul_le_mul hsh1_le hsh2_le hs2_nn (by positivity)
      nlinarith [hcs, hmul]
    nlinarith [show (0 : ℝ) ≤ (9 / 16 : ℝ) * b1 by positivity]
  -- Expand `E[(Fm - 1/2)²] = E[A²] + (2/m) ∑_{i ∈ I} E[A T_i] + (1/m²) ∑_{i ∈ I} E[T_i²] + (1/m²) ∑_{i ≠ j ∈ I} E[T_i T_j]`!
  have hexp_pt (U : Configuration su3GaugeGroup (evenSide M)) :
      (Fm U - 1 / 2) ^ 2 = A U ^ 2 +
        ((2 / m) * ∑ i ∈ I, A U * T i U +
         (1 / m ^ 2) * (∑ i ∈ I, T i U ^ 2 + ∑ i ∈ I, ∑ j ∈ I.erase i, T i U * T j U)) := by
    rw [hFm_eq U]
    have hsq_sum : (∑ i ∈ I, T i U) ^ 2 = ∑ i ∈ I, T i U ^ 2 + ∑ i ∈ I, ∑ j ∈ I.erase i, T i U * T j U := by
      rw [sq, Finset.sum_mul]
      calc ∑ i ∈ I, T i U * ∑ j ∈ I, T j U
          = ∑ i ∈ I, ∑ j ∈ I, T i U * T j U := Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ i ∈ I, (T i U ^ 2 + ∑ j ∈ I.erase i, T i U * T j U) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [← Finset.add_sum_erase I (fun j => T i U * T j U) hi, sq]
        _ = _ := Finset.sum_add_distrib
    have hcross_sum : A U * ∑ i ∈ I, T i U = ∑ i ∈ I, A U * T i U := Finset.mul_sum _ _ _
    have h1 : (A U + (1 / m) * ∑ i ∈ I, T i U) ^ 2 =
        A U ^ 2 + (2 / m) * (A U * ∑ i ∈ I, T i U) + (1 / m ^ 2) * (∑ i ∈ I, T i U) ^ 2 := by ring
    rw [h1, hcross_sum, hsq_sum]; ring
  have hE_expand : torusExpect M β (fun U => (Fm U - 1 / 2) ^ 2) =
      torusExpect M β (fun U => A U ^ 2) +
        ((2 / m) * ∑ i ∈ I, torusExpect M β (fun U => A U * T i U) +
         (1 / m ^ 2) * ((∑ i ∈ I, torusExpect M β (fun U => T i U ^ 2)) +
           ∑ i ∈ I, ∑ j ∈ I.erase i, torusExpect M β (fun U => T i U * T j U))) := by
    have c1 : Continuous (fun U => ∑ i ∈ I, A U * T i U) := continuous_finsetSum I fun i _ => cA.mul (cT i)
    have c2 : Continuous (fun U => ∑ i ∈ I, T i U ^ 2) := continuous_finsetSum I fun i _ => (cT i).pow 2
    have c3 : Continuous (fun U => ∑ i ∈ I, ∑ j ∈ I.erase i, T i U * T j U) :=
      continuous_finsetSum I fun i _ => continuous_finsetSum (I.erase i) fun j _ => (cT i).mul (cT j)
    rw [funext hexp_pt,
      torusExpect_add M β
        (F := fun U => A U ^ 2)
        (G := fun U => (2 / m) * ∑ i ∈ I, A U * T i U + (1 / m ^ 2) * (∑ i ∈ I, T i U ^ 2 + ∑ i ∈ I, ∑ j ∈ I.erase i, T i U * T j U))
        (cA.pow 2) ((continuous_const.mul c1).add (continuous_const.mul (c2.add c3))),
      torusExpect_add M β
        (F := fun U => (2 / m) * ∑ i ∈ I, A U * T i U)
        (G := fun U => (1 / m ^ 2) * (∑ i ∈ I, T i U ^ 2 + ∑ i ∈ I, ∑ j ∈ I.erase i, T i U * T j U))
        (continuous_const.mul c1) (continuous_const.mul (c2.add c3)),
      torusExpect_const_mul, torusExpect_const_mul,
      torusExpect_add M β
        (F := fun U => ∑ i ∈ I, T i U ^ 2)
        (G := fun U => ∑ i ∈ I, ∑ j ∈ I.erase i, T i U * T j U) c2 c3,
      torusExpect_finset_sum M β I (fun i U => A U * T i U) fun i _ => cA.mul (cT i),
      torusExpect_finset_sum M β I (fun i U => T i U ^ 2) fun i _ => (cT i).pow 2,
      torusExpect_finset_sum M β I (fun i U => ∑ j ∈ I.erase i, T i U * T j U) fun i _ =>
        continuous_finsetSum (I.erase i) fun j _ => (cT i).mul (cT j)]
    refine congrArg (fun S' => torusExpect M β (fun U => A U ^ 2) +
        ((2 / m) * ∑ i ∈ I, torusExpect M β (fun U => A U * T i U) +
         (1 / m ^ 2) * ((∑ i ∈ I, torusExpect M β (fun U => T i U ^ 2)) + S')))
      (Finset.sum_congr rfl fun i _ =>
        torusExpect_finset_sum M β (I.erase i) (fun j U => T i U * T j U) fun j _ => (cT i).mul (cT j))
  -- Assemble the 3 sums cleanly!
  have hsum_cross : (2 / m) * ∑ i ∈ I, torusExpect M β (fun U => A U * T i U) ≤
      cinv * torusExpect M β (fun U => A U ^ 2) + cb1 := by
    have h1 : ∑ i ∈ I, torusExpect M β (fun U => A U * T i U) ≤
        (5 * m) * ((3 / 4 : ℝ) * Real.sqrt (torusExpect M β (fun U => A U ^ 2) * b1)) := by
      calc ∑ i ∈ I, torusExpect M β (fun U => A U * T i U)
          ≤ ∑ _i ∈ I, ((3 / 4 : ℝ) * Real.sqrt (torusExpect M β (fun U => A U ^ 2) * b1)) :=
            Finset.sum_le_sum fun i _ => hcross_i i
        _ = (I.card : ℝ) * ((3 / 4 : ℝ) * Real.sqrt (torusExpect M β (fun U => A U ^ 2) * b1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = _ := by rw [hI_card]
    have h2 : (2 / m) * ∑ i ∈ I, torusExpect M β (fun U => A U * T i U) ≤
        (15 / 2 : ℝ) * Real.sqrt (torusExpect M β (fun U => A U ^ 2) * b1) := by
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / m)
      have heq : (2 / m) * ((5 * m) * ((3 / 4 : ℝ) * Real.sqrt (torusExpect M β (fun U => A U ^ 2) * b1))) =
          (15 / 2 : ℝ) * Real.sqrt (torusExpect M β (fun U => A U ^ 2) * b1) := by field_simp [hm_pos.ne']; ring
      linarith
    have hamgm : (225 / 4 : ℝ) * b1 ≤ 4 * cinv * cb1 := by
      have hR : (225 : ℝ) * (b1S : ℝ) * 72000 ≤ 16 * (cinvS : ℝ) * (cb1S : ℝ) := by
        simpa only [Int.cast_mul, Int.cast_ofNat] using (Int.cast_le (R := ℝ)).mpr hCross
      have hdiv := div_le_div_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ 4 * 72000 * 72000)
      have hL : (225 : ℝ) * (b1S : ℝ) * 72000 / (4 * 72000 * 72000) = (225 / 4 : ℝ) * b1 := by dsimp only [b1]; ring
      have hRi : 16 * (cinvS : ℝ) * (cb1S : ℝ) / (4 * 72000 * 72000) = 4 * cinv * cb1 := by dsimp only [cinv, cb1]; ring
      rwa [hL, hRi] at hdiv
    have h3 : (15 / 2 : ℝ) * Real.sqrt (torusExpect M β (fun U => A U ^ 2) * b1) ≤
        cinv * torusExpect M β (fun U => A U ^ 2) + cb1 := by
      have hsq : ((15 / 2 : ℝ) * Real.sqrt (torusExpect M β (fun U => A U ^ 2) * b1)) ^ 2 ≤
          (cinv * torusExpect M β (fun U => A U ^ 2) + cb1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hA2_nn hb1_nnR)]
        nlinarith [sq_nonneg (cinv * torusExpect M β (fun U => A U ^ 2) - cb1), mul_le_mul_of_nonneg_right hamgm hA2_nn]
      nlinarith [show (0 : ℝ) ≤ (15 / 2 : ℝ) * Real.sqrt (torusExpect M β (fun U => A U ^ 2) * b1) by positivity,
        add_nonneg (mul_nonneg hcinv_nnR hA2_nn) hcb1_nnR]
    linarith
  have hsum_diag : (1 / m ^ 2) * ∑ i ∈ I, torusExpect M β (fun U => T i U ^ 2) ≤
      cK0 * torusExpect M β (fun U => su3K0 (torusPlaq M U 0)) + cRad * (rad0 + rad1 * torusP3 M β) := by
    have h1 : ∑ i ∈ I, torusExpect M β (fun U => T i U ^ 2) ≤
        (5 * m) * ((1 / 18 : ℝ) * torusExpect M β (fun U => su3K0 (torusPlaq M U 0)) + (rad0 + rad1 * torusP3 M β)) := by
      calc ∑ i ∈ I, torusExpect M β (fun U => T i U ^ 2)
          ≤ ∑ _i ∈ I, ((1 / 18 : ℝ) * torusExpect M β (fun U => su3K0 (torusPlaq M U 0)) + (rad0 + rad1 * torusP3 M β)) :=
            Finset.sum_le_sum fun i _ => hdiag_i i
        _ = (I.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = _ := by rw [hI_card]
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / m ^ 2)
    have heq : (1 / m ^ 2) * ((5 * m) * ((1 / 18 : ℝ) * torusExpect M β (fun U => su3K0 (torusPlaq M U 0)) + (rad0 + rad1 * torusP3 M β))) =
        cK0 * torusExpect M β (fun U => su3K0 (torusPlaq M U 0)) + cRad * (rad0 + rad1 * torusP3 M β) := by
      dsimp only [m, cK0, cRad]; cases isR1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
    linarith
  have hsum_off : (1 / m ^ 2) * ∑ i ∈ I, ∑ j ∈ I.erase i, torusExpect M β (fun U => T i U * T j U) ≤ cOff * b1 := by
    have h1 : ∑ i ∈ I, ∑ j ∈ I.erase i, torusExpect M β (fun U => T i U * T j U) ≤
        ((5 * m) * (5 * m - 1)) * ((9 / 16 : ℝ) * b1) := by
      calc ∑ i ∈ I, ∑ j ∈ I.erase i, torusExpect M β (fun U => T i U * T j U)
          ≤ ∑ i ∈ I, ∑ _j ∈ I.erase i, ((9 / 16 : ℝ) * b1) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hoff_ij i j (Finset.ne_of_mem_erase hj).symm
        _ = ∑ i ∈ I, (((I.erase i).card : ℝ) * ((9 / 16 : ℝ) * b1)) := by
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ _i ∈ I, ((5 * m - 1) * ((9 / 16 : ℝ) * b1)) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hc : ((I.erase i).card : ℝ) = 5 * m - 1 := by
              rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩), hI_card, Nat.cast_one]
            rw [hc]
        _ = (I.card : ℝ) * ((5 * m - 1) * ((9 / 16 : ℝ) * b1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = _ := by rw [hI_card]; ring
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / m ^ 2)
    have heq : (1 / m ^ 2) * (((5 * m) * (5 * m - 1)) * ((9 / 16 : ℝ) * b1)) = cOff * b1 := by
      dsimp only [m, cOff]; cases isR1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
    linarith
  rw [hE_expand]
  dsimp only [A] at hsum_cross ⊢
  linarith [hsum_cross, hsum_diag, hsum_off]

/-- **Theorem 4.4 (Master `objGapM3` Single-Plaquette Contraction Bridge on `(2M)⁴`, `M ≥ 4`):**
Converts a positive `M3Dual.objGapM3` certificate + `checkB1Witness` + `checkRadWitness` directly into the
strict Euclidean-time single-plaquette contraction inequality:
- `isR1 = true`:  `|torusCc M β 1| ≤ ((kU * bcent * bcent : ℝ) / 76800000) * torusCc M β 0`
- `isR1 = false`: `|torusCc M β 2| ≤ ((kU * bcent * bcent : ℝ) / 76800000) * torusCc M β 0`! -/
theorem wilsonTorus_contraction_of_objGapM3 (M : ℕ+) (hM : 4 ≤ M.val) (bcent : Nat)
    (isR1 : Bool) (kU ek02N aS bS b1S cinvS cb1S rad0S rad1S : Int)
    (hkU_nn : 0 ≤ kU)
    (ha_div : 120 ∣ aS) (hb_div : 120 ∣ bS) (hb1_div : 64 ∣ b1S)
    (hcinv_div : 4 ∣ cinvS) (hrad0_div : 4 ∣ rad0S) (hrad1_div : 4 ∣ rad1S)
    (hb1_nn : 0 ≤ b1S) (hcinv_nn : 0 ≤ cinvS) (hcb1_nn : 0 ≤ cb1S)
    (hCross : 16 * cinvS * cb1S ≥ 225 * b1S * 72000)
    (hRad : checkRadWitness bcent ek02N aS bS rad0S rad1S = true)
    (hSlice : (aS : ℝ) / 72000 ≤ torusP3 M ((bcent : ℝ) / 100) ∧ torusP3 M ((bcent : ℝ) / 100) ≤ (bS : ℝ) / 72000)
    (hEk02 : torusExpect M ((bcent : ℝ) / 100) (fun U => su3K0 (torusPlaq M U 0) ^ 2) ≤ (ek02N : ℝ) / 180000000000000)
    (hB2_all : ∀ (k0 : Fin 4) (γ : Fin 5) (ke : Fin 3),
      let rp0 := z4Rebase z4P0 k0
      let q := z4StarPlaq rp0 γ.succ
      let M_c (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
        star (su3Mat (z4RebaseG M U q ke.succ)) * su3K (z4EPVal M U rp0) * su3Mat (z4RebaseG M U q ke.succ)
      z4B2 M ((bcent : ℝ) / 100) (z4Rebase q ke.succ) M_c ≤ (b1S : ℝ) / 72000)
    (hGap : 0 ≤ M3Dual.evalLin ℝ (M3Dual.objGapM3 isR1 kU aS bS b1S cinvS cb1S rad0S rad1S)
      (torusSysAVec M ((bcent : ℝ) / 100))) :
    let β : ℝ := (bcent : ℝ) / 100
    |torusCc M β (if isR1 then 1 else 2)| ≤
      (((kU : ℝ) * (bcent : ℝ) * (bcent : ℝ)) / 76800000) * torusCc M β 0 := by
  intro β
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  have hv (j : Nat) (hj : j < 16) : torusSysAVec M β j = torusExpect M β (fun U => plaqMon j (torusPlaq M U 0)) := by
    unfold torusSysAVec; congr 1; funext U
    simp only [sysAEntry, hj, ↓reduceIte]; rfl
  have hv0 : torusSysAVec M β 0 = 1 := by
    rw [hv 0 (by decide)]; simp only [plaqMon]; exact torusExpect_const M β 1
  have hv1 : torusSysAVec M β 1 = torusP3 M β := by
    rw [hv 1 (by decide)]; unfold torusP3 torusSpatialPlaq; simp only [plaqMon]
    congr 1; funext U; rw [torusPlaq_zero_eq, Pi.single_zero]
  have hCc0 : torusCc M β 0 = torusSysAVec M β 2 - torusP3 M β ^ 2 := by
    unfold torusCc
    have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
        (torusSpatialPlaq M 0 U - torusP3 M β) * (torusSpatialPlaq M 0 U - torusP3 M β) =
        plaqMon 2 (torusPlaq M U 0) - 2 * torusP3 M β * torusSpatialPlaq M 0 U + torusP3 M β ^ 2 := by
      unfold torusSpatialPlaq; simp only [plaqMon]; rw [Pi.single_zero, ← torusPlaq_zero_eq]; ring
    have cP2 : Continuous (fun U => plaqMon 2 (torusPlaq M U 0)) := (su3X_continuous.comp (torusPlaq_continuous M 0)).pow 2
    rw [funext hpt,
      torusExpect_add M β
        (F := fun U => plaqMon 2 (torusPlaq M U 0) - 2 * torusP3 M β * torusSpatialPlaq M 0 U)
        (G := fun _ => torusP3 M β ^ 2)
        (cP2.sub (continuous_const.mul (torusSpatialPlaq_continuous M 0))) continuous_const,
      torusExpect_sub M β
        (F := fun U => plaqMon 2 (torusPlaq M U 0))
        (G := fun U => 2 * torusP3 M β * torusSpatialPlaq M 0 U)
        cP2 (continuous_const.mul (torusSpatialPlaq_continuous M 0)),
      torusExpect_const_mul, torusExpect_const, ← hv 2 (by decide)]
    change torusSysAVec M β 2 - 2 * torusP3 M β * torusP3 M β + torusP3 M β ^ 2 = _
    ring
  have cP := torusPlaq_continuous M 0
  have cX : Continuous (fun U => su3X (torusPlaq M U 0)) := su3X_continuous.comp cP
  have cY : Continuous (fun U => su3Y (torusPlaq M U 0)) := su3Y_continuous.comp cP
  have hEk0_eq : torusExpect M β (fun U => su3K0 (torusPlaq M U 0)) =
      (1 / 2 : ℝ) + torusP3 M β - (3 / 2 : ℝ) * torusSysAVec M β 2 + (1 / 2 : ℝ) * torusSysAVec M β 3 := by
    have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
        su3K0 (torusPlaq M U 0) =
          (((1 / 2 : ℝ) * plaqMon 0 (torusPlaq M U 0) + plaqMon 1 (torusPlaq M U 0)) -
            (3 / 2 : ℝ) * plaqMon 2 (torusPlaq M U 0)) + (1 / 2 : ℝ) * plaqMon 3 (torusPlaq M U 0) := by
      unfold su3K0; simp only [plaqMon]; rw [(su3_channel_traces_exact _).1]; ring
    have c0 : Continuous (fun U => (1 / 2 : ℝ) * plaqMon 0 (torusPlaq M U 0)) := by simp only [plaqMon]; exact continuous_const
    have c1 : Continuous (fun U => plaqMon 1 (torusPlaq M U 0)) := cX
    have c2 : Continuous (fun U => (3 / 2 : ℝ) * plaqMon 2 (torusPlaq M U 0)) := continuous_const.mul (cX.pow 2)
    have c3 : Continuous (fun U => (1 / 2 : ℝ) * plaqMon 3 (torusPlaq M U 0)) := continuous_const.mul (cY.pow 2)
    rw [funext hpt,
      torusExpect_add M β
        (F := fun U => ((1 / 2 : ℝ) * plaqMon 0 (torusPlaq M U 0) + plaqMon 1 (torusPlaq M U 0)) - (3 / 2 : ℝ) * plaqMon 2 (torusPlaq M U 0))
        (G := fun U => (1 / 2 : ℝ) * plaqMon 3 (torusPlaq M U 0)) ((c0.add c1).sub c2) c3,
      torusExpect_sub M β
        (F := fun U => (1 / 2 : ℝ) * plaqMon 0 (torusPlaq M U 0) + plaqMon 1 (torusPlaq M U 0))
        (G := fun U => (3 / 2 : ℝ) * plaqMon 2 (torusPlaq M U 0)) (c0.add c1) c2,
      torusExpect_add M β (F := fun U => (1 / 2 : ℝ) * plaqMon 0 (torusPlaq M U 0)) (G := fun U => plaqMon 1 (torusPlaq M U 0)) c0 c1,
      torusExpect_const_mul, torusExpect_const_mul, torusExpect_const_mul,
      ← hv 0 (by decide), ← hv 1 (by decide), ← hv 2 (by decide), ← hv 3 (by decide), hv0, hv1]
    ring
  have hEA2_eq : torusExpect M β (fun U => (su3K0 (torusPlaq M U 0) - 1 / 2) ^ 2) =
      torusSysAVec M β 2 - 3 * torusSysAVec M β 4 + torusSysAVec M β 5 +
        (9 / 4 : ℝ) * torusSysAVec M β 6 - (3 / 2 : ℝ) * torusSysAVec M β 7 + (1 / 4 : ℝ) * torusSysAVec M β 8 := by
    have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
        (su3K0 (torusPlaq M U 0) - 1 / 2) ^ 2 =
          ((((plaqMon 2 (torusPlaq M U 0) - 3 * plaqMon 4 (torusPlaq M U 0)) + plaqMon 5 (torusPlaq M U 0)) +
            (9 / 4 : ℝ) * plaqMon 6 (torusPlaq M U 0)) - (3 / 2 : ℝ) * plaqMon 7 (torusPlaq M U 0)) +
            (1 / 4 : ℝ) * plaqMon 8 (torusPlaq M U 0) := by
      unfold su3K0; simp only [plaqMon]; rw [(su3_channel_traces_exact _).1]; ring
    have c2 : Continuous (fun U => plaqMon 2 (torusPlaq M U 0)) := cX.pow 2
    have c4 : Continuous (fun U => 3 * plaqMon 4 (torusPlaq M U 0)) := continuous_const.mul (cX.pow 3)
    have c5 : Continuous (fun U => plaqMon 5 (torusPlaq M U 0)) := cX.mul (cY.pow 2)
    have c6 : Continuous (fun U => (9 / 4 : ℝ) * plaqMon 6 (torusPlaq M U 0)) := continuous_const.mul (cX.pow 4)
    have c7 : Continuous (fun U => (3 / 2 : ℝ) * plaqMon 7 (torusPlaq M U 0)) := continuous_const.mul ((cX.pow 2).mul (cY.pow 2))
    have c8 : Continuous (fun U => (1 / 4 : ℝ) * plaqMon 8 (torusPlaq M U 0)) := continuous_const.mul (cY.pow 4)
    rw [funext hpt,
      torusExpect_add M β
        (F := fun U => (((plaqMon 2 (torusPlaq M U 0) - 3 * plaqMon 4 (torusPlaq M U 0)) + plaqMon 5 (torusPlaq M U 0)) +
            (9 / 4 : ℝ) * plaqMon 6 (torusPlaq M U 0)) - (3 / 2 : ℝ) * plaqMon 7 (torusPlaq M U 0))
        (G := fun U => (1 / 4 : ℝ) * plaqMon 8 (torusPlaq M U 0)) ((((c2.sub c4).add c5).add c6).sub c7) c8,
      torusExpect_sub M β
        (F := fun U => ((plaqMon 2 (torusPlaq M U 0) - 3 * plaqMon 4 (torusPlaq M U 0)) + plaqMon 5 (torusPlaq M U 0)) +
            (9 / 4 : ℝ) * plaqMon 6 (torusPlaq M U 0))
        (G := fun U => (3 / 2 : ℝ) * plaqMon 7 (torusPlaq M U 0)) (((c2.sub c4).add c5).add c6) c7,
      torusExpect_add M β
        (F := fun U => (plaqMon 2 (torusPlaq M U 0) - 3 * plaqMon 4 (torusPlaq M U 0)) + plaqMon 5 (torusPlaq M U 0))
        (G := fun U => (9 / 4 : ℝ) * plaqMon 6 (torusPlaq M U 0)) ((c2.sub c4).add c5) c6,
      torusExpect_add M β
        (F := fun U => plaqMon 2 (torusPlaq M U 0) - 3 * plaqMon 4 (torusPlaq M U 0))
        (G := fun U => plaqMon 5 (torusPlaq M U 0)) (c2.sub c4) c5,
      torusExpect_sub M β
        (F := fun U => plaqMon 2 (torusPlaq M U 0))
        (G := fun U => 3 * plaqMon 4 (torusPlaq M U 0)) c2 c4,
      torusExpect_const_mul, torusExpect_const_mul, torusExpect_const_mul, torusExpect_const_mul,
      ← hv 2 (by decide), ← hv 4 (by decide), ← hv 5 (by decide),
      ← hv 6 (by decide), ← hv 7 (by decide), ← hv 8 (by decide)]
  -- Unpack `objGapM3` integer divisions cleanly!
  have haU : ((aS / 120 : Int) : ℝ) = (aS : ℝ) / 120 := int_div_cast_real (by omega) ha_div
  have hbU : ((bS / 120 : Int) : ℝ) = (bS : ℝ) / 120 := int_div_cast_real (by omega) hb_div
  have habLo_le : (((kU * (aS / 120) * (bS / 120)) / 600 : Int) : ℝ) ≤
      (kU : ℝ) * ((aS : ℝ) / 120) * ((bS : ℝ) / 120) / 600 := by
    have hmul := Int.ediv_mul_le (kU * (aS / 120) * (bS / 120)) (by omega : (600 : Int) ≠ 0)
    have hR : ((((kU * (aS / 120) * (bS / 120)) / 600 : Int) : ℝ) * 600) ≤
        (kU : ℝ) * ((aS / 120 : Int) : ℝ) * ((bS / 120 : Int) : ℝ) := by
      simpa only [Int.cast_mul, Int.cast_ofNat] using (Int.cast_le (R := ℝ)).mpr hmul
    rw [haU, hbU] at hR; linarith
  have hwVk_div4 : 4 ∣ (M3Dual.SM_INT + cinvS) := dvd_add (by decide : (4 : Int) ∣ 72000) hcinv_div
  have hwVk_div2 : 2 ∣ (M3Dual.SM_INT + cinvS) := dvd_trans (by decide : (2 : Int) ∣ 4) hwVk_div4
  have hneg9w : ((-(9 * (M3Dual.SM_INT + cinvS)) / 4 : Int) : ℝ) = -(9 * ((72000 : ℝ) + (cinvS : ℝ))) / 4 := by
    rw [int_div_cast_real (by omega : (0 : Int) < 4) (dvd_neg.mpr (dvd_mul_of_dvd_right hwVk_div4 9))]
    simp [M3Dual.SM_INT]
  have h3w2 : (((3 * (M3Dual.SM_INT + cinvS)) / 2 : Int) : ℝ) = 3 * ((72000 : ℝ) + (cinvS : ℝ)) / 2 := by
    rw [int_div_cast_real (by omega : (0 : Int) < 2) (dvd_mul_of_dvd_right hwVk_div2 3)]
    simp [M3Dual.SM_INT]
  have hnegw4 : ((-(M3Dual.SM_INT + cinvS) / 4 : Int) : ℝ) = -((72000 : ℝ) + (cinvS : ℝ)) / 4 := by
    rw [int_div_cast_real (by omega : (0 : Int) < 4) (dvd_neg.mpr hwVk_div4)]
    simp [M3Dual.SM_INT]
  have hr0_d2 : (((5 * rad0S) / 2 : Int) : ℝ) = 5 * (rad0S : ℝ) / 2 := by
    rw [int_div_cast_real (by omega) (dvd_mul_of_dvd_right (dvd_trans (by decide : (2 : Int) ∣ 4) hrad0_div) 5)]; push_cast; ring
  have hr0_d4 : (((5 * rad0S) / 4 : Int) : ℝ) = 5 * (rad0S : ℝ) / 4 := by
    rw [int_div_cast_real (by omega) (dvd_mul_of_dvd_right hrad0_div 5)]; push_cast; ring
  have hr1_d2 : (((5 * rad1S) / 2 : Int) : ℝ) = 5 * (rad1S : ℝ) / 2 := by
    rw [int_div_cast_real (by omega) (dvd_mul_of_dvd_right (dvd_trans (by decide : (2 : Int) ∣ 4) hrad1_div) 5)]; push_cast; ring
  have hr1_d4 : (((5 * rad1S) / 4 : Int) : ℝ) = 5 * (rad1S : ℝ) / 4 := by
    rw [int_div_cast_real (by omega) (dvd_mul_of_dvd_right hrad1_div 5)]; push_cast; ring
  have hb1_d32 : (((405 * b1S) / 32 : Int) : ℝ) = 405 * (b1S : ℝ) / 32 := by
    rw [int_div_cast_real (by omega) (dvd_mul_of_dvd_right (dvd_trans (by decide : (32 : Int) ∣ 64) hb1_div) 405)]; push_cast; ring
  have hb1_d64 : (((855 * b1S) / 64 : Int) : ℝ) = 855 * (b1S : ℝ) / 64 := by
    rw [int_div_cast_real (by omega) (dvd_mul_of_dvd_right hb1_div 855)]; push_cast; ring
  -- Slice quadratic lower bound `-P_3² ≥ a*b - (a+b)*P_3`!
  have hslice_quad : ((aS : ℝ) / 72000) * ((bS : ℝ) / 72000) -
      (((aS : ℝ) / 72000) + ((bS : ℝ) / 72000)) * torusP3 M β ≤ -(torusP3 M β ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hSlice.1) (sub_nonneg.mpr hSlice.2)]
  have hk_nnR : 0 ≤ (kU : ℝ) / 120 := div_nonneg (by exact_mod_cast hkU_nn) (by norm_num)
  have hfm := z4_fm_half_sq_le M hM bcent isR1 ek02N aS bS b1S cinvS cb1S rad0S rad1S
    hRad hb1_nn hcinv_nn hcb1_nn hCross hEk02 hB2_all
  dsimp only at hfm
  rw [hEk0_eq, hEA2_eq] at hfm
  -- Show `E[(Fm - 1/2)²] ≤ (kU / 120) * torusCc M β 0`!
  have hFm_le_kCc : torusExpect M β (fun U => ((if isR1 then z4F2 M else z4F4 M) U - 1 / 2) ^ 2) ≤
      ((kU : ℝ) / 120) * torusCc M β 0 := by
    rw [hCc0]
    have hmul_sl := mul_le_mul_of_nonneg_left hslice_quad hk_nnR
    change 0 ≤ M3Dual.evalLin ℝ (M3Dual.objGapM3 isR1 kU aS bS b1S cinvS cb1S rad0S rad1S) (torusSysAVec M β) at hGap
    change torusExpect M β (fun U => ((if isR1 then z4F2 M else z4F4 M) U - 1 / 2) ^ 2) ≤
      (1 + (cinvS : ℝ) / 72000) *
        (torusSysAVec M β 2 - 3 * torusSysAVec M β 4 + torusSysAVec M β 5 +
          (9 / 4 : ℝ) * torusSysAVec M β 6 - (3 / 2 : ℝ) * torusSysAVec M β 7 + (1 / 4 : ℝ) * torusSysAVec M β 8) +
      (cb1S : ℝ) / 72000 +
      (if isR1 then (5 / 36 : ℝ) else 5 / 72) *
        ((1 / 2 : ℝ) + torusP3 M β - (3 / 2 : ℝ) * torusSysAVec M β 2 + (1 / 2 : ℝ) * torusSysAVec M β 3) +
      (if isR1 then (5 / 2 : ℝ) else 5 / 4) * ((rad0S : ℝ) / 72000 + ((rad1S : ℝ) / 72000) * torusP3 M β) +
      (if isR1 then (405 / 32 : ℝ) else 855 / 64) * ((b1S : ℝ) / 72000) at hfm
    cases isR1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hfm hGap ⊢
      unfold M3Dual.objGapM3 at hGap
      simp only [Bool.false_eq_true, ↓reduceIte, M3Dual.evalLin, m3_add_real, m3_mul_real, m3_ofInt_real, m3_zero_real,
        hv0, hv1] at hGap
      push_cast at hGap
      rw [hneg9w, h3w2, hnegw4, hr0_d4, hr1_d4, hb1_d64, haU, hbU] at hGap
      have hSM : (M3Dual.SM_INT : ℝ) = 72000 := by norm_num [M3Dual.SM_INT]
      have hck : (((5 * M3Dual.SM_INT) / 72 : Int) : ℝ) = 5000 := by norm_num [M3Dual.SM_INT]
      have hck2 : (((((5 * M3Dual.SM_INT) / 72 : Int) / 2) : Int) : ℝ) = 2500 := by norm_num [M3Dual.SM_INT]
      have hck3 : ((((3 * ((5 * M3Dual.SM_INT) / 72 : Int)) / 2) : Int) : ℝ) = 7500 := by norm_num [M3Dual.SM_INT]
      have hckn : (((-((5 * M3Dual.SM_INT) / 72 : Int) / 2) : Int) : ℝ) = -2500 := by norm_num [M3Dual.SM_INT]
      rw [hck2, hck3, hckn, hck, hSM] at hGap
      linarith [hGap, hfm, habLo_le, hmul_sl]
    · simp only [↓reduceIte] at hfm hGap ⊢
      unfold M3Dual.objGapM3 at hGap
      simp only [↓reduceIte, M3Dual.evalLin, m3_add_real, m3_mul_real, m3_ofInt_real, m3_zero_real,
        hv0, hv1] at hGap
      push_cast at hGap
      rw [hneg9w, h3w2, hnegw4, hr0_d2, hr1_d2, hb1_d32, haU, hbU] at hGap
      have hSM : (M3Dual.SM_INT : ℝ) = 72000 := by norm_num [M3Dual.SM_INT]
      have hck : (((5 * M3Dual.SM_INT) / 36 : Int) : ℝ) = 10000 := by norm_num [M3Dual.SM_INT]
      have hck2 : (((((5 * M3Dual.SM_INT) / 36 : Int) / 2) : Int) : ℝ) = 5000 := by norm_num [M3Dual.SM_INT]
      have hck3 : ((((3 * ((5 * M3Dual.SM_INT) / 36 : Int)) / 2) : Int) : ℝ) = 15000 := by norm_num [M3Dual.SM_INT]
      have hckn : (((-((5 * M3Dual.SM_INT) / 36 : Int) / 2) : Int) : ℝ) = -5000 := by norm_num [M3Dual.SM_INT]
      rw [hck2, hck3, hckn, hck, hSM] at hGap
      linarith [hGap, hfm, habLo_le, hmul_sl]
  have hcoef : (β ^ 2 / 64 : ℝ) * ((kU : ℝ) / 120) = ((kU : ℝ) * (bcent : ℝ) * (bcent : ℝ)) / 76800000 := by
    dsimp only [β]; ring
  cases isR1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hFm_le_kCc ⊢
    have hcc := wilsonTorus_cc2_le_half_sq M hM β
    calc |torusCc M β 2| ≤ (β ^ 2 / 64 : ℝ) * torusExpect M β (fun U => (z4F4 M U - 1 / 2) ^ 2) := hcc
      _ ≤ (β ^ 2 / 64 : ℝ) * (((kU : ℝ) / 120) * torusCc M β 0) :=
          mul_le_mul_of_nonneg_left hFm_le_kCc (by positivity)
      _ = _ := by rw [← mul_assoc, hcoef]
  · simp only [↓reduceIte] at hFm_le_kCc ⊢
    have hcc := wilsonTorus_cc1_le_half_sq M hM β
    calc |torusCc M β 1| ≤ (β ^ 2 / 64 : ℝ) * torusExpect M β (fun U => (z4F2 M U - 1 / 2) ^ 2) := hcc
      _ ≤ (β ^ 2 / 64 : ℝ) * (((kU : ℝ) / 120) * torusCc M β 0) :=
          mul_le_mul_of_nonneg_left hFm_le_kCc (by positivity)
      _ = _ := by rw [← mul_assoc, hcoef]

private lemma evalGap_nonneg_of_m3_cert {obj : M3Dual.LinTerms} {v : Nat → ℝ} {bnd : Int}
    (hbnd : 0 ≤ bnd)
    (h : M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt bnd)
      (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT) (M3Dual.evalLin ℝ obj v))) :
    0 ≤ M3Dual.evalLin ℝ obj v := by
  simp only [m3_le_real, m3_ofInt_real, m3_mul_real, M3Dual.QL2_INT] at h
  push_cast at h
  have hbndR : (0 : ℝ) ≤ (bnd : ℝ) := by exact_mod_cast hbnd
  linarith

/-- Two-slice unconditional periodic-torus contraction helper (`t = 1` & `t = 2`). -/
private lemma wilsonTorus_gap_two_slice_torus (M : ℕ+) (hM : 4 ≤ M.val)
    (bcent : Nat) (cCstS cSlpS loN hiN ek0N ek02N : Int)
    (a0S midS b1S0 cinv0S cb10S rad00S rad10S k1_0 k2_0 : Int)
    (h1_0 h2_0 h3_0 o1_0 o2_0 o3_0 s3_0 s2_0 s1_0 b3_0 b2_0 : Int)
    (b1S_hi b1S1 cinv1S cb11S rad01S rad11S k1_1 k2_1 : Int)
    (h1_1 h2_1 h3_1 o1_1 o2_1 o3_1 s3_1 s2_1 s1_1 b3_1 b2_1 : Int)
    (hD21 : checkD21AMGM bcent cCstS cSlpS = true)
    (hW0 : checkB1Witness bcent ek0N ek02N b1S0 midS h1_0 h2_0 h3_0 o1_0 o2_0 o3_0 s3_0 s2_0 s1_0 b3_0 b2_0 = true)
    (hW1 : checkB1Witness bcent ek0N ek02N b1S1 b1S_hi h1_1 h2_1 h3_1 o1_1 o2_1 o3_1 s3_1 s2_1 s1_1 b3_1 b2_1 = true)
    (hRad0 : checkRadWitness bcent ek02N a0S midS rad00S rad10S = true)
    (hRad1 : checkRadWitness bcent ek02N midS b1S_hi rad01S rad11S = true)
    (hArith : a0S * 2500000000 ≤ loN ∧ hiN ≤ b1S_hi * 2500000000 ∧
      0 ≤ k1_0 ∧ k1_0 ≤ k1_1 ∧ 0 ≤ k2_0 ∧ k2_0 ≤ k2_1 ∧
      120 ∣ a0S ∧ 120 ∣ midS ∧ 120 ∣ b1S_hi ∧
      64 ∣ b1S0 ∧ 64 ∣ b1S1 ∧ 4 ∣ cinv0S ∧ 4 ∣ cinv1S ∧
      4 ∣ rad00S ∧ 4 ∣ rad10S ∧ 4 ∣ rad01S ∧ 4 ∣ rad11S ∧
      0 ≤ b1S0 ∧ 0 ≤ b1S1 ∧ 0 ≤ cinv0S ∧ 0 ≤ cinv1S ∧ 0 ≤ cb10S ∧ 0 ≤ cb11S ∧
      16 * cinv0S * cb10S ≥ 225 * b1S0 * 72000 ∧ 16 * cinv1S * cb11S ≥ 225 * b1S1 * 72000)
    (hBrk : M3Dual.FeasibleSysM3Torus ℝ bcent cCstS cSlpS 0 0 0 (torusSysAVec M ((bcent : ℝ) / 100)) →
      M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt loN) (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
        (M3Dual.evalLin ℝ M3Dual.objP3Lo (torusSysAVec M ((bcent : ℝ) / 100)))) ∧
      M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt (-hiN)) (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
        (M3Dual.evalLin ℝ M3Dual.objP3Hi (torusSysAVec M ((bcent : ℝ) / 100)))))
    (hEk0C : M3Dual.FeasibleSysM3Torus ℝ bcent cCstS cSlpS 0 0 0 (torusSysAVec M ((bcent : ℝ) / 100)) →
      M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt (-ek0N)) (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
        (M3Dual.evalLin ℝ M3Dual.objEk0Hi (torusSysAVec M ((bcent : ℝ) / 100)))) ∧
      M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt (-ek02N)) (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
        (M3Dual.evalLin ℝ M3Dual.objEk02Hi (torusSysAVec M ((bcent : ℝ) / 100)))))
    {bnd10 bnd20 bnd11 bnd21 : Int} (hbnd_nn : 0 ≤ bnd10 ∧ 0 ≤ bnd20 ∧ 0 ≤ bnd11 ∧ 0 ≤ bnd21)
    (hGap0 : M3Dual.FeasibleSysM3Torus ℝ bcent cCstS cSlpS b1S0 a0S midS (torusSysAVec M ((bcent : ℝ) / 100)) →
      M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt bnd10) (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
        (M3Dual.evalLin ℝ (M3Dual.objGapM3 true k1_0 a0S midS b1S0 cinv0S cb10S rad00S rad10S) (torusSysAVec M ((bcent : ℝ) / 100)))) ∧
      M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt bnd20) (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
        (M3Dual.evalLin ℝ (M3Dual.objGapM3 false k2_0 a0S midS b1S0 cinv0S cb10S rad00S rad10S) (torusSysAVec M ((bcent : ℝ) / 100)))))
    (hGap1 : M3Dual.FeasibleSysM3Torus ℝ bcent cCstS cSlpS b1S1 midS b1S_hi (torusSysAVec M ((bcent : ℝ) / 100)) →
      M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt bnd11) (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
        (M3Dual.evalLin ℝ (M3Dual.objGapM3 true k1_1 midS b1S_hi b1S1 cinv1S cb11S rad01S rad11S) (torusSysAVec M ((bcent : ℝ) / 100)))) ∧
      M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt bnd21) (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
        (M3Dual.evalLin ℝ (M3Dual.objGapM3 false k2_1 midS b1S_hi b1S1 cinv1S cb11S rad01S rad11S) (torusSysAVec M ((bcent : ℝ) / 100))))) :
    let β : ℝ := (bcent : ℝ) / 100
    ((loN : ℝ) / 180000000000000 ≤ torusP3 M β ∧ torusP3 M β ≤ (hiN : ℝ) / 180000000000000) ∧
    |torusCc M β 1| ≤ (((k1_1 : ℝ) * (bcent : ℝ) * (bcent : ℝ)) / 76800000) * torusCc M β 0 ∧
    |torusCc M β 2| ≤ (((k2_1 : ℝ) * (bcent : ℝ) * (bcent : ℝ)) / 76800000) * torusCc M β 0 := by
  intro β
  rcases hArith with ⟨hlo_cov, hhi_cov, hk10_nn, hk1_le, hk20_nn, hk2_le, ha0_d, hmid_d, hbhi_d,
    hb10_d, hb11_d, hci0_d, hci1_d, hr00_d, hr10_d, hr01_d, hr11_d,
    hb10_nn, hb11_nn, hci0_nn, hci1_nn, hcb0_nn, hcb1_nn, hcr0, hcr1⟩
  have hF0 : M3Dual.FeasibleSysM3Torus ℝ bcent cCstS cSlpS 0 0 0 (torusSysAVec M β) :=
    wilsonTorus_feasibleSysM3Torus_d21 M hM bcent cCstS cSlpS 0 0 0 hD21 (le_refl 0)
      (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
  have hP3_b := torusP3_bounds_of_m3_certs (hBrk hF0)
  have hEk0_b := torusEk0_bounds_of_m3_certs (hEk0C hF0)
  have hCc0_nn : 0 ≤ torusCc M β 0 := torusExpect_nonneg M β fun U => by
    have : (torusSpatialPlaq M 0 U - torusP3 M β) * (torusSpatialPlaq M 0 U - torusP3 M β) =
        (torusSpatialPlaq M 0 U - torusP3 M β) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have hP3_lo_a0 : (a0S : ℝ) / 72000 ≤ torusP3 M β := by
    have hR : (a0S : ℝ) * 2500000000 ≤ (loN : ℝ) := by
      simpa only [Int.cast_mul, Int.cast_ofNat] using (Int.cast_le (R := ℝ)).mpr hlo_cov
    linarith [hP3_b.1]
  have hP3_hi_bhi : torusP3 M β ≤ (b1S_hi : ℝ) / 72000 := by
    have hR : (hiN : ℝ) ≤ (b1S_hi : ℝ) * 2500000000 := by
      simpa only [Int.cast_mul, Int.cast_ofNat] using (Int.cast_le (R := ℝ)).mpr hhi_cov
    linarith [hP3_b.2]
  refine ⟨hP3_b, ?_⟩
  rcases le_total (torusP3 M β) ((midS : ℝ) / 72000) with hle_mid | hge_mid
  · obtain ⟨hB2, hSch⟩ := wilsonTorus_b2_and_schur_of_b1Witness M hM bcent ek0N ek02N b1S0 midS
      h1_0 h2_0 h3_0 o1_0 o2_0 o3_0 s3_0 s2_0 s1_0 b3_0 b2_0 hW0 hb10_nn
      (dvd_trans (by decide : (4 : Int) ∣ 64) hb10_d) hle_mid hEk0_b.1 hEk0_b.2
    have hS0 : M3Dual.FeasibleSysM3Torus ℝ bcent cCstS cSlpS b1S0 a0S midS (torusSysAVec M β) :=
      wilsonTorus_feasibleSysM3Torus_d21 M hM bcent cCstS cSlpS b1S0 a0S midS hD21 hb10_nn
        (fun _ => hSch) (fun _ => ⟨hP3_lo_a0, hle_mid⟩)
    obtain ⟨hg1, hg2⟩ := hGap0 hS0
    have hc1 := wilsonTorus_contraction_of_objGapM3 M hM bcent true k1_0 ek02N a0S midS b1S0 cinv0S cb10S rad00S rad10S
      hk10_nn ha0_d hmid_d hb10_d hci0_d hr00_d hr10_d hb10_nn hci0_nn hcb0_nn hcr0 hRad0
      ⟨hP3_lo_a0, hle_mid⟩ hEk0_b.2 hB2 (evalGap_nonneg_of_m3_cert hbnd_nn.1 hg1)
    have hc2 := wilsonTorus_contraction_of_objGapM3 M hM bcent false k2_0 ek02N a0S midS b1S0 cinv0S cb10S rad00S rad10S
      hk20_nn ha0_d hmid_d hb10_d hci0_d hr00_d hr10_d hb10_nn hci0_nn hcb0_nn hcr0 hRad0
      ⟨hP3_lo_a0, hle_mid⟩ hEk0_b.2 hB2 (evalGap_nonneg_of_m3_cert hbnd_nn.2.1 hg2)
    have hk1R : (k1_0 : ℝ) ≤ (k1_1 : ℝ) := by exact_mod_cast hk1_le
    have hk2R : (k2_0 : ℝ) ≤ (k2_1 : ℝ) := by exact_mod_cast hk2_le
    exact ⟨le_trans hc1 (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (bcent : ℝ)]) hCc0_nn),
      le_trans hc2 (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (bcent : ℝ)]) hCc0_nn)⟩
  · obtain ⟨hB2, hSch⟩ := wilsonTorus_b2_and_schur_of_b1Witness M hM bcent ek0N ek02N b1S1 b1S_hi
      h1_1 h2_1 h3_1 o1_1 o2_1 o3_1 s3_1 s2_1 s1_1 b3_1 b2_1 hW1 hb11_nn
      (dvd_trans (by decide : (4 : Int) ∣ 64) hb11_d) hP3_hi_bhi hEk0_b.1 hEk0_b.2
    have hS1 : M3Dual.FeasibleSysM3Torus ℝ bcent cCstS cSlpS b1S1 midS b1S_hi (torusSysAVec M β) :=
      wilsonTorus_feasibleSysM3Torus_d21 M hM bcent cCstS cSlpS b1S1 midS b1S_hi hD21 hb11_nn
        (fun _ => hSch) (fun _ => ⟨hge_mid, hP3_hi_bhi⟩)
    obtain ⟨hg1, hg2⟩ := hGap1 hS1
    have hc1 := wilsonTorus_contraction_of_objGapM3 M hM bcent true k1_1 ek02N midS b1S_hi b1S1 cinv1S cb11S rad01S rad11S
      (le_trans hk10_nn hk1_le) hmid_d hbhi_d hb11_d hci1_d hr01_d hr11_d hb11_nn hci1_nn hcb1_nn hcr1 hRad1
      ⟨hge_mid, hP3_hi_bhi⟩ hEk0_b.2 hB2 (evalGap_nonneg_of_m3_cert hbnd_nn.2.2.1 hg1)
    have hc2 := wilsonTorus_contraction_of_objGapM3 M hM bcent false k2_1 ek02N midS b1S_hi b1S1 cinv1S cb11S rad01S rad11S
      (le_trans hk20_nn hk2_le) hmid_d hbhi_d hb11_d hci1_d hr01_d hr11_d hb11_nn hci1_nn hcb1_nn hcr1 hRad1
      ⟨hge_mid, hP3_hi_bhi⟩ hEk0_b.2 hB2 (evalGap_nonneg_of_m3_cert hbnd_nn.2.2.2 hg2)
    exact ⟨hc1, hc2⟩

/-- **Theorem 4.5 (HEADLINE UNCONDITIONAL PERIODIC-TORUS `(2M)⁴` ZERO-DIAGONAL-RP `M3` CONTRACTION & BRACKETS):**
Directly from Mathlib `PublicWilson.wilsonLaw su3GaugeGroup (evenSide M) β` for EVERY periodic even torus `(2M)⁴`
with `M ≥ 4` (`2M ≥ 8`), with **ZERO Diagonal-RP** and **ZERO `R_ext ⪰ 0` hypothesis**:
1. Certifies all `9` Depth-(2,1) plaquette brackets `β ∈ {0.50, 0.70, 0.80, 0.90, 1.00, 1.10, 1.15, 1.18, 1.20}`.
2. Certifies **strict Euclidean-time single-plaquette contraction** `|torusCc M β t| ≤ r_t * torusCc M β 0` with `r_t < 1`
   at BOTH `t = 1` AND `t = 2` across `β ∈ {0.50, 0.70, 0.80, 0.90, 1.00, 1.10}` (reaching `r₁ = 53094800 / 76800000 < 0.692`
   and `r₂ = 49029200 / 76800000 < 0.639` at `β = 1.10`!).
3. Certifies **strict `t = 2` single-plaquette contraction at `β = 1.15`** (`r₂ = 74298050 / 76800000 < 0.968 < 1`)!
*(Honest scope note: this certifies single-plaquette connected-correlator contraction `|C_c(t)| ≤ r_t C_c(0)` on `(2M)⁴`
with `r_t < 1`; it does NOT assert a full-Hilbert-space spectral mass gap or continuum `a → 0` Clay mass gap.)* -/
theorem su3_torus_unconditional_m3_contraction_050_to_110 (M : ℕ+) (hM : 4 ≤ M.val) :
    -- 1. β = 0.50 (bracket + strict t=1, t=2 contraction: r1 < 0.024, r2 < 0.020)
    (((5015137377082 : ℝ) / 180000000000000 ≤ torusP3 M (50 / 100) ∧
        torusP3 M (50 / 100) ≤ (5399686109536 : ℝ) / 180000000000000) ∧
      |torusCc M (50 / 100) 1| ≤ ((726 * 50 * 50 : ℝ) / 76800000) * torusCc M (50 / 100) 0 ∧
      |torusCc M (50 / 100) 2| ≤ ((590 * 50 * 50 : ℝ) / 76800000) * torusCc M (50 / 100) 0) ∧
    -- 2. β = 0.70 (bracket + strict t=1, t=2 contraction: r1 < 0.074, r2 < 0.063)
    (((6724903484834 : ℝ) / 180000000000000 ≤ torusP3 M (70 / 100) ∧
        torusP3 M (70 / 100) ≤ (8137948965091 : ℝ) / 180000000000000) ∧
      |torusCc M (70 / 100) 1| ≤ ((1156 * 70 * 70 : ℝ) / 76800000) * torusCc M (70 / 100) 0 ∧
      |torusCc M (70 / 100) 2| ≤ ((986 * 70 * 70 : ℝ) / 76800000) * torusCc M (70 / 100) 0) ∧
    -- 3. β = 0.80 (bracket + strict t=1, t=2 contraction: r1 < 0.119, r2 < 0.103)
    (((7375408525160 : ℝ) / 180000000000000 ≤ torusP3 M (80 / 100) ∧
        torusP3 M (80 / 100) ≤ (9877082900772 : ℝ) / 180000000000000) ∧
      |torusCc M (80 / 100) 1| ≤ ((1424 * 80 * 80 : ℝ) / 76800000) * torusCc M (80 / 100) 0 ∧
      |torusCc M (80 / 100) 2| ≤ ((1232 * 80 * 80 : ℝ) / 76800000) * torusCc M (80 / 100) 0) ∧
    -- 4. β = 0.90 (bracket + strict t=1, t=2 contraction: r1 < 0.202, r2 < 0.179)
    (((7812125424044 : ℝ) / 180000000000000 ≤ torusP3 M (90 / 100) ∧
        torusP3 M (90 / 100) ≤ (12082326187412 : ℝ) / 180000000000000) ∧
      |torusCc M (90 / 100) 1| ≤ ((1907 * 90 * 90 : ℝ) / 76800000) * torusCc M (90 / 100) 0 ∧
      |torusCc M (90 / 100) 2| ≤ ((1688 * 90 * 90 : ℝ) / 76800000) * torusCc M (90 / 100) 0) ∧
    -- 5. β = 1.00 (bracket + strict t=1, t=2 contraction: r1 < 0.350, r2 < 0.317)
    (((7985527167275 : ℝ) / 180000000000000 ≤ torusP3 M (100 / 100) ∧
        torusP3 M (100 / 100) ≤ (15272173522000 : ℝ) / 180000000000000) ∧
      |torusCc M (100 / 100) 1| ≤ ((2686 * 100 * 100 : ℝ) / 76800000) * torusCc M (100 / 100) 0 ∧
      |torusCc M (100 / 100) 2| ≤ ((2429 * 100 * 100 : ℝ) / 76800000) * torusCc M (100 / 100) 0) ∧
    -- 6. β = 1.10 (bracket + strict t=1, t=2 contraction: r1 < 0.692, r2 < 0.639)
    (((7900957672545 : ℝ) / 180000000000000 ≤ torusP3 M (110 / 100) ∧
        torusP3 M (110 / 100) ≤ (20470280520997 : ℝ) / 180000000000000) ∧
      |torusCc M (110 / 100) 1| ≤ ((4388 * 110 * 110 : ℝ) / 76800000) * torusCc M (110 / 100) 0 ∧
      |torusCc M (110 / 100) 2| ≤ ((4052 * 110 * 110 : ℝ) / 76800000) * torusCc M (110 / 100) 0) ∧
    -- 7. β = 1.15 (bracket + strict t=2 contraction: r2 = 74298050/76800000 < 0.968 < 1)
    (((7770850184885 : ℝ) / 180000000000000 ≤ torusP3 M (115 / 100) ∧
        torusP3 M (115 / 100) ≤ (24701473913255 : ℝ) / 180000000000000) ∧
      |torusCc M (115 / 100) 2| ≤ ((5618 * 115 * 115 : ℝ) / 76800000) * torusCc M (115 / 100) 0) ∧
    -- 8. β = 1.18 & β = 1.20 Depth-(2,1) brackets + strict `< 1` contraction ratio inequalities
    (((7683530182000 : ℝ) / 180000000000000 ≤ torusP3 M (118 / 100) ∧
        torusP3 M (118 / 100) ≤ (28197872519488 : ℝ) / 180000000000000) ∧
     ((7600667142865 : ℝ) / 180000000000000 ≤ torusP3 M (120 / 100) ∧
        torusP3 M (120 / 100) ≤ (31133740774740 : ℝ) / 180000000000000) ∧
     ((4388 * 110 * 110 : ℝ) / 76800000 < 1 ∧ (5618 * 115 * 115 : ℝ) / 76800000 < 1)) := by
  have hb050 := wilsonTorus_gap_two_slice_torus M hM 50 3 10029 5015137377082 5399686109536 85496083741980 51710201651280
    1920 2040 192 77944 2496 1000 36280 682 555 246645 137175 81517 35510 23884 17066 17561 10649 12349 2704 1888
    2160 192 77944 2496 1028 35228 726 590 247676 138491 82799 36246 24509 17602 18157 10890 12492 2816 1932
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (M3Dual.torus_bracket_b050 ℝ _) (M3Dual.torus_ek0_b050 ℝ _) (by decide)
    (M3Dual.torus_gap_s0_b050 ℝ _) (M3Dual.torus_gap_s1_b050 ℝ _)
  have hb070 := wilsonTorus_gap_two_slice_torus M hM 70 9 32810 6724903484834 8137948965091 89080840006979 53595724486038
    2640 3000 576 135000 4320 1436 36620 1107 939 271874 162343 104229 47955 34404 26131 27411 20535 23323 9122 6465
    3360 640 142304 4556 1524 34484 1156 986 274901 166352 108298 50231 36437 27959 29365 21571 23997 9955 6844
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (M3Dual.torus_bracket_b070 ℝ _) (M3Dual.torus_ek0_b070 ℝ _) (by decide)
    (M3Dual.torus_gap_s0_b070 ℝ _) (M3Dual.torus_gap_s1_b070 ℝ _)
  have hb080 := wilsonTorus_gap_two_slice_torus M hM 80 16 52924 7375408525160 9877082900772 91065294113000 54602603553360
    2880 3360 960 174288 5580 1628 37564 1416 1232 284144 174297 115068 53781 39442 30572 32133 26466 30472 14499 10795
    3960 960 174288 5580 1764 34684 1424 1232 289220 181127 122115 57683 42996 33826 35561 28493 31857 16510 11799
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (M3Dual.torus_bracket_b080 ℝ _) (M3Dual.torus_ek0_b080 ℝ _) (by decide)
    (M3Dual.torus_gap_s0_b080 ℝ _) (M3Dual.torus_gap_s1_b080 ℝ _)
  have hb090 := wilsonTorus_gap_two_slice_torus M hM 90 26 80970 7812125424044 12082326187412 93535413628772 56015643913012
    3120 3960 1472 215816 6908 1864 37888 1809 1605 300101 190193 129760 61635 46361 36775 38651 34318 39876 23083 17999
    4920 1600 225000 7200 2088 33828 1907 1688 308029 201060 141195 67887 52192 42221 44295 37967 42480 27525 20426
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (M3Dual.torus_bracket_b090 ℝ _) (M3Dual.torus_ek0_b090 ℝ _) (by decide)
    (M3Dual.torus_gap_s0_b090 ℝ _) (M3Dual.torus_gap_s1_b090 ℝ _)
  have hb100 := wilsonTorus_gap_two_slice_torus M hM 100 42 118763 7985527167275 15272173522000 96678897227045 57789324104800
    3120 4560 2368 273728 8760 2080 38948 2467 2242 318159 207574 145702 70041 53829 43532 45673 43520 51450 35015 28989
    6120 2624 288144 9224 2452 33028 2686 2429 330751 225159 164558 80229 63543 52772 55107 50116 56361 44666 34788
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (M3Dual.torus_bracket_b100 ℝ _) (M3Dual.torus_ek0_b100 ℝ _) (by decide)
    (M3Dual.torus_gap_s0_b100 ℝ _) (M3Dual.torus_gap_s1_b100 ℝ _)
  have hb110 := wilsonTorus_gap_two_slice_torus M hM 110 68 168295 7900957672545 20470280520997 100625925241909 60368678910538
    3120 5640 3776 345652 11064 2380 39092 3568 3304 343172 232678 169416 82501 65161 53984 56403 56662 67545 55031 48005
    8280 4544 379180 12136 3000 31012 4388 4052 363217 261348 200911 99253 81594 69972 72428 68576 76684 76156 61873
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (M3Dual.torus_bracket_b110 ℝ _) (M3Dual.torus_ek0_b110 ℝ _) (by decide)
    (M3Dual.torus_gap_s0_b110 ℝ _) (M3Dual.torus_gap_s1_b110 ℝ _)
  -- β = 1.15 (`t = 2` strict contraction!)
  have hb115 : ((7770850184885 : ℝ) / 180000000000000 ≤ torusP3 M (115 / 100) ∧
      torusP3 M (115 / 100) ≤ (24701473913255 : ℝ) / 180000000000000) ∧
      |torusCc M (115 / 100) 2| ≤ ((5618 * 115 * 115 : ℝ) / 76800000) * torusCc M (115 / 100) 0 := by
    have hF0 := wilsonTorus_feasibleSysM3Torus_d21 M hM 115 87 198132 0 0 0 (by decide) (le_refl 0)
      (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
    have hP3_b := torusP3_bounds_of_m3_certs (M3Dual.torus_bracket_b115 ℝ _ hF0)
    have hP3_b' : (7770850184885 : ℝ) / 180000000000000 ≤ torusP3 M (115 / 100) ∧
        torusP3 M (115 / 100) ≤ (24701473913255 : ℝ) / 180000000000000 := by
      simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hP3_b
    have hEk0_b := torusEk0_bounds_of_m3_certs (M3Dual.torus_ek0_b115 ℝ _ hF0)
    have hCc0_nn : 0 ≤ torusCc M (115 / 100) 0 := torusExpect_nonneg M (115 / 100) fun U => by
      have : (torusSpatialPlaq M 0 U - torusP3 M (115 / 100)) * (torusSpatialPlaq M 0 U - torusP3 M (115 / 100)) =
          (torusSpatialPlaq M 0 U - torusP3 M (115 / 100)) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have hlo : (3000 : ℝ) / 72000 ≤ torusP3 M (115 / 100) := by linarith [hP3_b'.1]
    have hhi : torusP3 M (115 / 100) ≤ (9960 : ℝ) / 72000 := by linarith [hP3_b'.2]
    refine ⟨hP3_b', ?_⟩
    rcases le_total (torusP3 M (115 / 100)) ((6480 : ℝ) / 72000) with hle | hge
    · obtain ⟨hB2, hSch⟩ := wilsonTorus_b2_and_schur_of_b1Witness M hM 115 103329521250115 62251537560590 4928 6480
        360543 250288 186265 91292 73279 61569 64113 65718 78374 70461 62940
        (by decide) (by decide) (by decide) (by simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hle) hEk0_b.1 hEk0_b.2
      have hS0 := wilsonTorus_feasibleSysM3Torus_d21 M hM 115 87 198132 4928 3000 6480 (by decide) (by decide)
        (fun _ => hSch) (fun _ => ⟨by simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hlo,
          by simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hle⟩)
      have hc2 := wilsonTorus_contraction_of_objGapM3 M hM 115 false 4278 62251537560590 3000 6480 4928 394876 12636 2572 39016
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        ⟨by simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hlo,
          by simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hle⟩ hEk0_b.2 hB2
        (evalGap_nonneg_of_m3_cert (by decide) (M3Dual.torus_gap_t2_s0_b115 ℝ _ hS0))
      have hc2' : |torusCc M (115 / 100) 2| ≤ ((4278 * 115 * 115 : ℝ) / 76800000) * torusCc M (115 / 100) 0 := by
        simpa only [Nat.cast_ofNat, Int.cast_ofNat, Bool.false_eq_true, ↓reduceIte] using hc2
      exact le_trans hc2' (mul_le_mul_of_nonneg_right (by norm_num) hCc0_nn)
    · obtain ⟨hB2, hSch⟩ := wilsonTorus_b2_and_schur_of_b1Witness M hM 115 103329521250115 62251537560590 6080 9960
        385817 286957 227131 112826 94760 82741 85108 81716 90759 101804 84405
        (by decide) (by decide) (by decide) (by simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hhi) hEk0_b.1 hEk0_b.2
      have hS1 := wilsonTorus_feasibleSysM3Torus_d21 M hM 115 87 198132 6080 6480 9960 (by decide) (by decide)
        (fun _ => hSch) (fun _ => ⟨by simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hge,
          by simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hhi⟩)
      have hc2 := wilsonTorus_contraction_of_objGapM3 M hM 115 false 5618 62251537560590 6480 9960 6080 438608 14036 3384 29628
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        ⟨by simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hge,
          by simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hhi⟩ hEk0_b.2 hB2
        (evalGap_nonneg_of_m3_cert (by decide) (M3Dual.torus_gap_t2_s1_b115 ℝ _ hS1))
      simpa only [Nat.cast_ofNat, Int.cast_ofNat, Bool.false_eq_true, ↓reduceIte] using hc2
  have hb118 := torusP3_bounds_of_m3_certs (M3Dual.torus_bracket_b118 ℝ _
    (wilsonTorus_feasibleSysM3Torus_d21 M hM 118 102 217818 0 0 0 (by decide) (le_refl 0)
      (fun h => absurd h (by omega)) (fun h => absurd h (by omega))))
  have hb120 := torusP3_bounds_of_m3_certs (M3Dual.torus_bracket_b120 ℝ _
    (wilsonTorus_feasibleSysM3Torus_d21 M hM 120 114 231725 0 0 0 (by decide) (le_refl 0)
      (fun h => absurd h (by omega)) (fun h => absurd h (by omega))))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hb115, ?_, ?_, by norm_num⟩
  · simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hb050
  · simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hb070
  · simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hb080
  · simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hb090
  · simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hb100
  · simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hb110
  · simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hb118
  · simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hb120

/-- **Theorem 4.6 (Paper `#398` Conditional `FeasibleSysM3InfVol ℝ` Constructor under Explicit `hRext_psd`):**
Given an explicit external-staple PSD hypothesis `hRext_psd` (`0 ≤ cᵀ R_ext c` for all `c : List Int`),
lifts the periodic-torus feasibility construction directly into `M3Dual.FeasibleSysM3InfVol ℝ`! -/
theorem wilsonTorus_mk_feasibleSysM3InfVol (M : ℕ+) (hM : 2 ≤ M.val)
    (bcent : Nat) (cCstS cSlpS b1S aS bS : Int)
    (hcCst_nn : 0 ≤ cCstS) (hb1_nn : 0 ≤ b1S)
    (hRext_psd : ∀ col : List Int,
      0 ≤ ∑ r : Fin 6, ∑ c : Fin 6,
        (M3Dual.getI col r.val : ℝ) * (M3Dual.getI col c.val : ℝ) *
          torusRExt M ((bcent : ℝ) / 100) r c)
    (hR00 : |torusRExt M ((bcent : ℝ) / 100) 0 0| ≤
      (cCstS : ℝ) / 72000 + ((cSlpS : ℝ) / 72000) * torusP3 M ((bcent : ℝ) / 100))
    (hB1 : b1S > 0 →
      torusRExt M ((bcent : ℝ) / 100) 0 1 ^ 2 ≤
        ((15 / 4 : ℝ) * torusSysAVec M ((bcent : ℝ) / 100) 2) * ((((15 * b1S) / 4 : Int) : ℝ) / 72000) ∧
      torusRExt M ((bcent : ℝ) / 100) 0 3 ^ 2 ≤
        ((15 / 4 : ℝ) * torusSysAVec M ((bcent : ℝ) / 100) 6) * ((((15 * b1S) / 4 : Int) : ℝ) / 72000) ∧
      torusRExt M ((bcent : ℝ) / 100) 0 4 ^ 2 ≤
        ((15 / 4 : ℝ) * torusSysAVec M ((bcent : ℝ) / 100) 8) * ((((15 * b1S) / 4 : Int) : ℝ) / 72000))
    (hSlice : bS > 0 →
      (aS : ℝ) / 72000 ≤ torusP3 M ((bcent : ℝ) / 100) ∧
      torusP3 M ((bcent : ℝ) / 100) ≤ (bS : ℝ) / 72000) :
    M3Dual.FeasibleSysM3InfVol ℝ bcent cCstS cSlpS b1S aS bS (torusSysAVec M ((bcent : ℝ) / 100)) := by
  have hT := wilsonTorus_mk_feasibleSysM3Torus M hM bcent cCstS cSlpS b1S aS bS hcCst_nn hb1_nn hR00 hB1 hSlice
  refine ⟨hT.h0, hT.hBox, hT.hEqs, ?_⟩
  intro blk hblk col
  simp only [M3Dual.sysM3InfVolBlks, List.mem_append] at hblk
  rcases hblk with (hSt | hRE) | hEx
  · exact hT.hPSD blk (by simp [M3Dual.sysM3TorusBlks, hSt]) col
  · have hmem : blk = M3Dual.rExtBlksM3InfVol.getD 0 [] ∨ blk = M3Dual.rExtBlksM3InfVol.getD 1 [] := by
      simp only [M3Dual.rExtBlksM3InfVol, List.mem_cons, List.not_mem_nil, or_false] at hRE
      rcases hRE with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hmem with rfl | rfl
    · rw [rExtBlksM3InfVol_0_eq_scale, evalQuad_m3_scaleBlk]
      have h12 : MMDual.sysABlks.getD 12 [] =
          (MMDual.lowerPairs 6).flatMap (fun (i, j) => MMDual.symTerm i j (MMDual.rExtVar i j) 40) := by decide
      rw [h12, evalQuad_rExt_block 40 col (torusSysAVec M ((bcent : ℝ) / 100))
        (torusRExt M ((bcent : ℝ) / 100)) (torusRExt_symm M ((bcent : ℝ) / 100))
        (torusSysAVec_rExt M ((bcent : ℝ) / 100))]
      have hpsd := hRext_psd col
      have heq_get : ∀ i : Nat, MMDual.getI col i = M3Dual.getI col i := by
        suffices ∀ (xs : List Int) (i : Nat), MMDual.getI xs i = M3Dual.getI xs i from this col
        intro xs; induction xs with
        | nil => intro i; rfl
        | cons x rest ih => intro i; cases i with | zero => rfl | succ n => exact ih n
      simp_rw [heq_get]
      exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hpsd)
    · rw [rExtBlksM3InfVol_1_eq_scale, evalQuad_m3_scaleBlk]
      exact mul_nonneg (by norm_num) (wilsonTorus_site_osrp_and_loewner_ceiling M ((bcent : ℝ) / 100) col).2.2.2.2
  · exact hT.hPSD blk (by simp [M3Dual.sysM3TorusBlks, hEx]) col

/-- Two-slice conditional `SysM3InfVol` contraction helper under explicit `hRext_psd`. -/
private lemma wilsonTorus_gap_two_slice_infvol (M : ℕ+) (hM : 4 ≤ M.val)
    (bcent : Nat) (cCstS cSlpS loN hiN ek0N ek02N : Int)
    (a0S midS b1S0 cinv0S cb10S rad00S rad10S k1_0 k2_0 : Int)
    (h1_0 h2_0 h3_0 o1_0 o2_0 o3_0 s3_0 s2_0 s1_0 b3_0 b2_0 : Int)
    (b1S_hi b1S1 cinv1S cb11S rad01S rad11S k1_1 k2_1 : Int)
    (h1_1 h2_1 h3_1 o1_1 o2_1 o3_1 s3_1 s2_1 s1_1 b3_1 b2_1 : Int)
    (hRext_psd : ∀ col : List Int,
      0 ≤ ∑ r : Fin 6, ∑ c : Fin 6,
        (M3Dual.getI col r.val : ℝ) * (M3Dual.getI col c.val : ℝ) *
          torusRExt M ((bcent : ℝ) / 100) r c)
    (hD21 : checkD21AMGM bcent cCstS cSlpS = true)
    (hW0 : checkB1Witness bcent ek0N ek02N b1S0 midS h1_0 h2_0 h3_0 o1_0 o2_0 o3_0 s3_0 s2_0 s1_0 b3_0 b2_0 = true)
    (hW1 : checkB1Witness bcent ek0N ek02N b1S1 b1S_hi h1_1 h2_1 h3_1 o1_1 o2_1 o3_1 s3_1 s2_1 s1_1 b3_1 b2_1 = true)
    (hRad0 : checkRadWitness bcent ek02N a0S midS rad00S rad10S = true)
    (hRad1 : checkRadWitness bcent ek02N midS b1S_hi rad01S rad11S = true)
    (hArith : a0S * 2500000000 ≤ loN ∧ hiN ≤ b1S_hi * 2500000000 ∧
      0 ≤ k1_0 ∧ k1_0 ≤ k1_1 ∧ 0 ≤ k2_0 ∧ k2_0 ≤ k2_1 ∧
      120 ∣ a0S ∧ 120 ∣ midS ∧ 120 ∣ b1S_hi ∧
      64 ∣ b1S0 ∧ 64 ∣ b1S1 ∧ 4 ∣ cinv0S ∧ 4 ∣ cinv1S ∧
      4 ∣ rad00S ∧ 4 ∣ rad10S ∧ 4 ∣ rad01S ∧ 4 ∣ rad11S ∧
      0 ≤ b1S0 ∧ 0 ≤ b1S1 ∧ 0 ≤ cinv0S ∧ 0 ≤ cinv1S ∧ 0 ≤ cb10S ∧ 0 ≤ cb11S ∧
      16 * cinv0S * cb10S ≥ 225 * b1S0 * 72000 ∧ 16 * cinv1S * cb11S ≥ 225 * b1S1 * 72000)
    (hBrk : M3Dual.FeasibleSysM3InfVol ℝ bcent cCstS cSlpS 0 0 0 (torusSysAVec M ((bcent : ℝ) / 100)) →
      M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt loN) (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
        (M3Dual.evalLin ℝ M3Dual.objP3Lo (torusSysAVec M ((bcent : ℝ) / 100)))) ∧
      M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt (-hiN)) (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
        (M3Dual.evalLin ℝ M3Dual.objP3Hi (torusSysAVec M ((bcent : ℝ) / 100)))))
    (hEk0C : M3Dual.FeasibleSysM3InfVol ℝ bcent cCstS cSlpS 0 0 0 (torusSysAVec M ((bcent : ℝ) / 100)) →
      M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt (-ek0N)) (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
        (M3Dual.evalLin ℝ M3Dual.objEk0Hi (torusSysAVec M ((bcent : ℝ) / 100)))) ∧
      M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt (-ek02N)) (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
        (M3Dual.evalLin ℝ M3Dual.objEk02Hi (torusSysAVec M ((bcent : ℝ) / 100)))))
    {bnd10 bnd20 bnd11 bnd21 : Int} (hbnd_nn : 0 ≤ bnd10 ∧ 0 ≤ bnd20 ∧ 0 ≤ bnd11 ∧ 0 ≤ bnd21)
    (hGap0 : M3Dual.FeasibleSysM3InfVol ℝ bcent cCstS cSlpS b1S0 a0S midS (torusSysAVec M ((bcent : ℝ) / 100)) →
      M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt bnd10) (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
        (M3Dual.evalLin ℝ (M3Dual.objGapM3 true k1_0 a0S midS b1S0 cinv0S cb10S rad00S rad10S) (torusSysAVec M ((bcent : ℝ) / 100)))) ∧
      M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt bnd20) (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
        (M3Dual.evalLin ℝ (M3Dual.objGapM3 false k2_0 a0S midS b1S0 cinv0S cb10S rad00S rad10S) (torusSysAVec M ((bcent : ℝ) / 100)))))
    (hGap1 : M3Dual.FeasibleSysM3InfVol ℝ bcent cCstS cSlpS b1S1 midS b1S_hi (torusSysAVec M ((bcent : ℝ) / 100)) →
      M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt bnd11) (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
        (M3Dual.evalLin ℝ (M3Dual.objGapM3 true k1_1 midS b1S_hi b1S1 cinv1S cb11S rad01S rad11S) (torusSysAVec M ((bcent : ℝ) / 100)))) ∧
      M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt bnd21) (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
        (M3Dual.evalLin ℝ (M3Dual.objGapM3 false k2_1 midS b1S_hi b1S1 cinv1S cb11S rad01S rad11S) (torusSysAVec M ((bcent : ℝ) / 100))))) :
    let β : ℝ := (bcent : ℝ) / 100
    ((loN : ℝ) / 180000000000000 ≤ torusP3 M β ∧ torusP3 M β ≤ (hiN : ℝ) / 180000000000000) ∧
    |torusCc M β 1| ≤ (((k1_1 : ℝ) * (bcent : ℝ) * (bcent : ℝ)) / 76800000) * torusCc M β 0 ∧
    |torusCc M β 2| ≤ (((k2_1 : ℝ) * (bcent : ℝ) * (bcent : ℝ)) / 76800000) * torusCc M β 0 := by
  intro β
  rcases hArith with ⟨hlo_cov, hhi_cov, hk10_nn, hk1_le, hk20_nn, hk2_le, ha0_d, hmid_d, hbhi_d,
    hb10_d, hb11_d, hci0_d, hci1_d, hr00_d, hr10_d, hr01_d, hr11_d,
    hb10_nn, hb11_nn, hci0_nn, hci1_nn, hcb0_nn, hcb1_nn, hcr0, hcr1⟩
  have hcCst_nn : 0 ≤ cCstS := by
    unfold checkD21AMGM at hD21; simp only [Bool.and_eq_true, decide_eq_true_eq] at hD21; exact hD21.1.1.2
  have hR00 := wilsonTorus_r00_of_checkD21AMGM M hM bcent cCstS cSlpS hD21
  have hF0 : M3Dual.FeasibleSysM3InfVol ℝ bcent cCstS cSlpS 0 0 0 (torusSysAVec M β) :=
    wilsonTorus_mk_feasibleSysM3InfVol M (by omega) bcent cCstS cSlpS 0 0 0 hcCst_nn (le_refl 0) hRext_psd hR00
      (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
  have hP3_b := torusP3_bounds_of_m3_certs (hBrk hF0)
  have hEk0_b := torusEk0_bounds_of_m3_certs (hEk0C hF0)
  have hCc0_nn : 0 ≤ torusCc M β 0 := torusExpect_nonneg M β fun U => by
    have : (torusSpatialPlaq M 0 U - torusP3 M β) * (torusSpatialPlaq M 0 U - torusP3 M β) =
        (torusSpatialPlaq M 0 U - torusP3 M β) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have hP3_lo_a0 : (a0S : ℝ) / 72000 ≤ torusP3 M β := by
    have hR : (a0S : ℝ) * 2500000000 ≤ (loN : ℝ) := by
      simpa only [Int.cast_mul, Int.cast_ofNat] using (Int.cast_le (R := ℝ)).mpr hlo_cov
    linarith [hP3_b.1]
  have hP3_hi_bhi : torusP3 M β ≤ (b1S_hi : ℝ) / 72000 := by
    have hR : (hiN : ℝ) ≤ (b1S_hi : ℝ) * 2500000000 := by
      simpa only [Int.cast_mul, Int.cast_ofNat] using (Int.cast_le (R := ℝ)).mpr hhi_cov
    linarith [hP3_b.2]
  refine ⟨hP3_b, ?_⟩
  rcases le_total (torusP3 M β) ((midS : ℝ) / 72000) with hle_mid | hge_mid
  · obtain ⟨hB2, hSch⟩ := wilsonTorus_b2_and_schur_of_b1Witness M hM bcent ek0N ek02N b1S0 midS
      h1_0 h2_0 h3_0 o1_0 o2_0 o3_0 s3_0 s2_0 s1_0 b3_0 b2_0 hW0 hb10_nn
      (dvd_trans (by decide : (4 : Int) ∣ 64) hb10_d) hle_mid hEk0_b.1 hEk0_b.2
    have hS0 : M3Dual.FeasibleSysM3InfVol ℝ bcent cCstS cSlpS b1S0 a0S midS (torusSysAVec M β) :=
      wilsonTorus_mk_feasibleSysM3InfVol M (by omega) bcent cCstS cSlpS b1S0 a0S midS hcCst_nn hb10_nn hRext_psd hR00
        (fun _ => hSch) (fun _ => ⟨hP3_lo_a0, hle_mid⟩)
    obtain ⟨hg1, hg2⟩ := hGap0 hS0
    have hc1 := wilsonTorus_contraction_of_objGapM3 M hM bcent true k1_0 ek02N a0S midS b1S0 cinv0S cb10S rad00S rad10S
      hk10_nn ha0_d hmid_d hb10_d hci0_d hr00_d hr10_d hb10_nn hci0_nn hcb0_nn hcr0 hRad0
      ⟨hP3_lo_a0, hle_mid⟩ hEk0_b.2 hB2 (evalGap_nonneg_of_m3_cert hbnd_nn.1 hg1)
    have hc2 := wilsonTorus_contraction_of_objGapM3 M hM bcent false k2_0 ek02N a0S midS b1S0 cinv0S cb10S rad00S rad10S
      hk20_nn ha0_d hmid_d hb10_d hci0_d hr00_d hr10_d hb10_nn hci0_nn hcb0_nn hcr0 hRad0
      ⟨hP3_lo_a0, hle_mid⟩ hEk0_b.2 hB2 (evalGap_nonneg_of_m3_cert hbnd_nn.2.1 hg2)
    have hk1R : (k1_0 : ℝ) ≤ (k1_1 : ℝ) := by exact_mod_cast hk1_le
    have hk2R : (k2_0 : ℝ) ≤ (k2_1 : ℝ) := by exact_mod_cast hk2_le
    exact ⟨le_trans hc1 (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (bcent : ℝ)]) hCc0_nn),
      le_trans hc2 (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (bcent : ℝ)]) hCc0_nn)⟩
  · obtain ⟨hB2, hSch⟩ := wilsonTorus_b2_and_schur_of_b1Witness M hM bcent ek0N ek02N b1S1 b1S_hi
      h1_1 h2_1 h3_1 o1_1 o2_1 o3_1 s3_1 s2_1 s1_1 b3_1 b2_1 hW1 hb11_nn
      (dvd_trans (by decide : (4 : Int) ∣ 64) hb11_d) hP3_hi_bhi hEk0_b.1 hEk0_b.2
    have hS1 : M3Dual.FeasibleSysM3InfVol ℝ bcent cCstS cSlpS b1S1 midS b1S_hi (torusSysAVec M β) :=
      wilsonTorus_mk_feasibleSysM3InfVol M (by omega) bcent cCstS cSlpS b1S1 midS b1S_hi hcCst_nn hb11_nn hRext_psd hR00
        (fun _ => hSch) (fun _ => ⟨hge_mid, hP3_hi_bhi⟩)
    obtain ⟨hg1, hg2⟩ := hGap1 hS1
    have hc1 := wilsonTorus_contraction_of_objGapM3 M hM bcent true k1_1 ek02N midS b1S_hi b1S1 cinv1S cb11S rad01S rad11S
      (le_trans hk10_nn hk1_le) hmid_d hbhi_d hb11_d hci1_d hr01_d hr11_d hb11_nn hci1_nn hcb1_nn hcr1 hRad1
      ⟨hge_mid, hP3_hi_bhi⟩ hEk0_b.2 hB2 (evalGap_nonneg_of_m3_cert hbnd_nn.2.2.1 hg1)
    have hc2 := wilsonTorus_contraction_of_objGapM3 M hM bcent false k2_1 ek02N midS b1S_hi b1S1 cinv1S cb11S rad01S rad11S
      (le_trans hk20_nn hk2_le) hmid_d hbhi_d hb11_d hci1_d hr01_d hr11_d hb11_nn hci1_nn hcb1_nn hcr1 hRad1
      ⟨hge_mid, hP3_hi_bhi⟩ hEk0_b.2 hB2 (evalGap_nonneg_of_m3_cert hbnd_nn.2.2.2 hg2)
    exact ⟨hc1, hc2⟩

/-- **Theorem 4.7 (HEADLINE PAPER `#398` CONDITIONAL `SysM3InfVol` LIFT TO `β = 1.18` UNDER EXPLICIT `hRext_psd`):**
Under the EXPLICIT hypothesis `hRext_psd` (`R_ext ⪰ 0` at `β ∈ {1.00, 1.10, 1.15, 1.18, 6.00}` — which holds in the
diagonal-reflection-positive infinite-volume / `[-N, N]⁴` limit, and is explicitly separated from the unconditional
periodic-torus theorem `su3_torus_unconditional_m3_contraction_050_to_110`!):
1. Certifies all `5` Paper `#398` `SysM3InfVol` plaquette brackets (`β ∈ {1.00, 1.10, 1.15, 1.18, 6.00}`).
2. Certifies strict `t = 1` AND `t = 2` single-plaquette contraction ALL THE WAY TO **`β = 1.18`**:
   - `β = 1.00`: `r₁ = 22050000 / 76800000 < 0.288`, `r₂ = 20100000 / 76800000 < 0.262`
   - `β = 1.10`: `r₁ = 39809000 / 76800000 < 0.519`, `r₂ = 36699300 / 76800000 < 0.478`
   - `β = 1.15`: `r₁ = 58004850 / 76800000 < 0.756`, `r₂ = 54209275 / 76800000 < 0.706`
   - `β = 1.18`: `r₁ = 74618716 / 76800000 < 0.972 < 1`, `r₂ = 70385820 / 76800000 < 0.917 < 1`! -/
theorem su3_infvol_m3_contraction_to_118_of_rext_psd (M : ℕ+) (hM : 4 ≤ M.val)
    (hRext_psd : ∀ bcent ∈ ([100, 110, 115, 118, 600] : List Nat), ∀ col : List Int,
      0 ≤ ∑ r : Fin 6, ∑ c : Fin 6,
        (M3Dual.getI col r.val : ℝ) * (M3Dual.getI col c.val : ℝ) *
          torusRExt M ((bcent : ℝ) / 100) r c) :
    -- 1. β = 1.00
    (((10774161297226 : ℝ) / 180000000000000 ≤ torusP3 M (100 / 100) ∧
        torusP3 M (100 / 100) ≤ (14637953827895 : ℝ) / 180000000000000) ∧
      |torusCc M (100 / 100) 1| ≤ ((2205 * 100 * 100 : ℝ) / 76800000) * torusCc M (100 / 100) 0 ∧
      |torusCc M (100 / 100) 2| ≤ ((2010 * 100 * 100 : ℝ) / 76800000) * torusCc M (100 / 100) 0) ∧
    -- 2. β = 1.10
    (((11937213836187 : ℝ) / 180000000000000 ≤ torusP3 M (110 / 100) ∧
        torusP3 M (110 / 100) ≤ (19726966285906 : ℝ) / 180000000000000) ∧
      |torusCc M (110 / 100) 1| ≤ ((3290 * 110 * 110 : ℝ) / 76800000) * torusCc M (110 / 100) 0 ∧
      |torusCc M (110 / 100) 2| ≤ ((3033 * 110 * 110 : ℝ) / 76800000) * torusCc M (110 / 100) 0) ∧
    -- 3. β = 1.15
    (((12518502617624 : ℝ) / 180000000000000 ≤ torusP3 M (115 / 100) ∧
        torusP3 M (115 / 100) ≤ (23888299654760 : ℝ) / 180000000000000) ∧
      |torusCc M (115 / 100) 1| ≤ ((4386 * 115 * 115 : ℝ) / 76800000) * torusCc M (115 / 100) 0 ∧
      |torusCc M (115 / 100) 2| ≤ ((4099 * 115 * 115 : ℝ) / 76800000) * torusCc M (115 / 100) 0) ∧
    -- 4. β = 1.18 (strict contraction `r1 < 0.972 < 1`, `r2 < 0.917 < 1`!)
    (((12870543876926 : ℝ) / 180000000000000 ≤ torusP3 M (118 / 100) ∧
        torusP3 M (118 / 100) ≤ (27402803218565 : ℝ) / 180000000000000) ∧
      |torusCc M (118 / 100) 1| ≤ ((5359 * 118 * 118 : ℝ) / 76800000) * torusCc M (118 / 100) 0 ∧
      |torusCc M (118 / 100) 2| ≤ ((5055 * 118 * 118 : ℝ) / 76800000) * torusCc M (118 / 100) 0) ∧
    -- 5. β = 6.00 InfVol bracket + strict `< 1` contraction ratio at β = 1.18
    (((64401562542000 : ℝ) / 180000000000000 ≤ torusP3 M 6 ∧
        torusP3 M 6 ≤ (160733636124000 : ℝ) / 180000000000000) ∧
      ((5359 * 118 * 118 : ℝ) / 76800000 < 1 ∧ (5055 * 118 * 118 : ℝ) / 76800000 < 1)) := by
  have hi100 := wilsonTorus_gap_two_slice_infvol M hM 100 41 118774 10774161297226 14637953827895 92628148104095 56699664566495
    4200 5040 2368 273728 8760 2260 35172 2078 1901 311443 207246 148255 71771 55946 45817 47979 44712 51534 37756 30356
    5880 2560 284608 9108 2456 32352 2205 2010 318072 216494 158202 77126 61079 50721 52966 48177 54086 42922 33437
    (hRext_psd 100 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (M3Dual.infvol_bracket_b100 ℝ _) (M3Dual.infvol_ek0_b100 ℝ _) (by decide)
    (M3Dual.infvol_gap_s0_b100 ℝ _) (M3Dual.infvol_gap_s1_b100 ℝ _)
  have hi110 := wilsonTorus_gap_two_slice_infvol M hM 110 67 168306 11937213836187 19726966285906 96932513433845 59217757790338
    4680 6240 3904 351464 11248 2632 34676 2874 2680 338008 233902 173564 84999 68081 57095 59483 58509 68095 59573 50649
    7920 4352 371080 11876 2996 30452 3290 3033 350500 251774 193261 95442 78376 67149 69526 65933 73733 72954 59382
    (hRext_psd 110 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (M3Dual.infvol_bracket_b110 ℝ _) (M3Dual.infvol_ek0_b110 ℝ _) (by decide)
    (M3Dual.infvol_gap_s0_b110 ℝ _) (M3Dual.infvol_gap_s1_b110 ℝ _)
  have hi115 := wilsonTorus_gap_two_slice_infvol M hM 115 86 198142 12518502617624 23888299654760 100117443909872 61055741476456
    4920 7200 5120 402496 12880 2880 34172 3554 3337 357242 253256 192109 94618 77026 65504 67980 68253 79528 76704 66886
    9600 5888 431628 13812 3388 29028 4386 4099 374264 278006 219800 109164 91609 79935 82242 79056 87809 98225 81542
    (hRext_psd 115 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (M3Dual.infvol_bracket_b115 ℝ _) (M3Dual.infvol_ek0_b115 ℝ _) (by decide)
    (M3Dual.infvol_gap_s0_b115 ℝ _) (M3Dual.infvol_gap_s1_b115 ℝ _)
  have hi118 := wilsonTorus_gap_two_slice_infvol M hM 118 101 217828 12870543876926 27402803218565 102392750569400 62552696102145
    5040 8040 6080 438608 14036 3064 33728 4187 3944 372043 268561 207049 102347 84315 72435 74933 75877 88162 91025 80371
    11040 7168 476236 15240 3700 27928 5359 5055 392526 298681 241110 120117 102350 90445 92600 89411 98556 119798 100440
    (hRext_psd 118 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (M3Dual.infvol_bracket_b118 ℝ _) (M3Dual.infvol_ek0_b118 ℝ _) (by decide)
    (M3Dual.infvol_gap_s0_b118 ℝ _) (M3Dual.infvol_gap_s1_b118 ℝ _)
  have hF600 : M3Dual.FeasibleSysM3InfVol ℝ 600 0 1620000 0 0 0 (torusSysAVec M ((600 : ℝ) / 100)) := by
    refine wilsonTorus_mk_feasibleSysM3InfVol M (by omega) 600 0 1620000 0 0 0 (le_refl 0) (le_refl 0)
      (hRext_psd 600 (by decide)) ?_ (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
    have h1 := wilsonTorus_r00_depth1_bound M (by omega) (by norm_num : (0 : ℝ) ≤ ((600 : Nat) : ℝ) / 100)
    have hrew : ((0 : Int) : ℝ) / 72000 + ((1620000 : Int) : ℝ) / 72000 * torusP3 M (((600 : Nat) : ℝ) / 100) =
        (15 / 4 : ℝ) * (((600 : Nat) : ℝ) / 100) * torusP3 M (((600 : Nat) : ℝ) / 100) := by push_cast; ring
    rw [hrew]; exact h1
  have hi600 := torusP3_bounds_of_m3_certs (M3Dual.infvol_bracket_b600 ℝ _ hF600)
  have h6eq : ((600 : ℝ) / 100) = 6 := by norm_num
  rw [h6eq] at hi600
  refine ⟨?_, ?_, ?_, ?_, hi600, by norm_num⟩
  · simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hi100
  · simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hi110
  · simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hi115
  · simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hi118

/-! ## Section 5: 7 Broken-Model Negative Controls (`neg_ctrl_01..07`) & `#print axioms`

Every sharp constant, symmetry assumption, and scope boundary in this 4-file Milestone 3 Makeenko–Migdal suite is tested against an
explicit broken-model counterexample so no vacuous or overclaimed hypothesis can slip past the kernel:
1. `neg_ctrl_01_site_rp_and_b3_star_gram_fail_rext_psd`: explicit `M_0 = 1, R_opp = 1/9, R_orth = -1/4`
   satisfies the full `6×6` `B_3`-star Gram positivity (`G ⪰ 0`), `M_0 + R_ext = 1/9 > 0`, `5 M_0 - R_ext = 53/9 > 0`,
   AND the `12×12` Site-RP Schur block `[[R_opp, R_orth], [R_orth, M_0]] ⪰ 0` (`Schur = 7/144 > 0`), yet
   `R_ext = R_opp + 4 R_orth = -8/9 < 0`!
2. `neg_ctrl_02_k0_exceeds_68_100_on_su3`: explicit diagonal `G3` matrix with `su3K0 U = 3872/5625 > 68/100`.
3. `neg_ctrl_03_e0_attains_8_9_on_su3`: `diag(-1, -1, 1) ∈ G3` attains `su3E0 U = 8/9 > 7/8`.
4. `neg_ctrl_04_r2_exceeds_16_100_on_su3`: explicit diagonal `G3` matrix with `su3R2Poly (su3X U) (su3Y U) = 94136340608/565036352721 > 16/100`.
5. `neg_ctrl_05_adj_casimir_grad_exceeds_12_on_su3`: explicit diagonal `G3` matrix where the adjoint Casimir
   gradient energy `(1/2) ∑ a, (18 (x Re Tr(E_a U)/3 + y Im Tr(E_a U)/3))² = 7744/625 > 12`.
6. `neg_ctrl_06_quartic_identity_fails_without_traceless`: Hermitian non-traceless `diag(1, 0, 0)` violates
   `2 Tr(A⁴) = (Tr(A²))²` (`2 ≠ 1`).
7. `neg_ctrl_07_single_plaquette_contraction_does_not_imply_full_gap`: explicit PSD contraction `T = diag(1, 1/5, 1)`
   on `ℝ³` where observable `u = ![0, 1, 0]` contracts at `1/5, 1/25 < 1`, while dark mode `v_dark = ![0, 0, 1] ⊥ v_0`
   has eigenvalue `1` (`0` spectral gap). -/

/-- **Negative Control 1:** Full `6×6` `B_3`-star Gram positivity (`G ⪰ 0`, `M_0 + R_ext > 0`, `5 M_0 - R_ext > 0`)
    AND the `12×12` Site-RP Schur block `[[R_opp, R_orth], [R_orth, M_0]] ⪰ 0` (`7/144 > 0`) DO NOT imply `R_ext ≥ 0`! -/
theorem neg_ctrl_01_site_rp_and_b3_star_gram_fail_rext_psd :
    ∃ (M0 Ropp Rorth : ℝ),
      -- Full 6×6 B_3-star Gram positivity for ALL v ∈ ℝ⁶:
      (∀ v0 v1 v2 v3 v4 v5 : ℝ,
        0 ≤ M0 * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2 + v5 ^ 2) +
            2 * Ropp * (v0 * v1 + v2 * v3 + v4 * v5) +
            2 * Rorth * ((v0 + v1) * (v2 + v3) + (v0 + v1) * (v4 + v5) + (v2 + v3) * (v4 + v5))) ∧
      -- Site-RP 2×2 block `[[R_opp, R_orth], [R_orth, M_0]] ⪰ 0` (Schur complement `7/144 > 0`):
      (∀ a b : ℝ, 0 ≤ Ropp * a ^ 2 + 2 * Rorth * a * b + M0 * b ^ 2) ∧
      -- Both Zero-Diagonal-RP periodic-torus inequalities hold strictly:
      (0 < M0 + (Ropp + 4 * Rorth) ∧ 0 < 5 * M0 - (Ropp + 4 * Rorth)) ∧
      -- Yet Paper `#398`'s `R_ext ≥ 0` FAILS strictly (`R_ext = -8/9 < 0`)!
      Ropp + 4 * Rorth < 0 := by
  refine ⟨1, 1 / 9, -(1 / 4), ?_, ?_, by norm_num, by norm_num⟩
  · intro v0 v1 v2 v3 v4 v5
    have hident :
        1 * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2 + v5 ^ 2) +
          2 * (1 / 9 : ℝ) * (v0 * v1 + v2 * v3 + v4 * v5) +
          2 * (-(1 / 4 : ℝ)) * ((v0 + v1) * (v2 + v3) + (v0 + v1) * (v4 + v5) + (v2 + v3) * (v4 + v5)) =
        (1 / 54 : ℝ) * (v0 + v1 + v2 + v3 + v4 + v5) ^ 2 +
          (4 / 9 : ℝ) * ((v0 - v1) ^ 2 + (v2 - v3) ^ 2 + (v4 - v5) ^ 2) +
          (29 / 108 : ℝ) * ((v0 + v1 - v2 - v3) ^ 2 + (v2 + v3 - v4 - v5) ^ 2 + (v4 + v5 - v0 - v1) ^ 2) := by
      ring
    rw [hident]; positivity
  · intro a b
    have hschur : (1 / 9 : ℝ) * a ^ 2 + 2 * (-(1 / 4 : ℝ)) * a * b + 1 * b ^ 2 =
        (b - a / 4) ^ 2 + (7 / 144 : ℝ) * a ^ 2 := by ring
    rw [hschur]; positivity

private noncomputable def mkDiagG3 (z0 z1 z2 : ℂ)
    (h0 : star z0 * z0 = 1) (h1 : star z1 * z1 = 1) (h2 : star z2 * z2 = 1)
    (hdet : z0 * z1 * z2 = 1) : G3 :=
  ⟨⟨Matrix.diagonal ![z0, z1, z2], by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Pi.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [Matrix.cons_val_zero]
    · exact h0
    · exact h1
    · exact h2⟩, by
    change (Matrix.diagonal ![z0, z1, z2]).det = 1
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    exact hdet⟩

private lemma mkDiagG3_trace (z0 z1 z2 : ℂ)
    (h0 : star z0 * z0 = 1) (h1 : star z1 * z1 = 1) (h2 : star z2 * z2 = 1)
    (hdet : z0 * z1 * z2 = 1) :
    (su3Mat (mkDiagG3 z0 z1 z2 h0 h1 h2 hdet)).trace = z0 + z1 + z2 := by
  change (Matrix.diagonal ![z0, z1, z2]).trace = z0 + z1 + z2
  rw [Matrix.trace_diagonal, Fin.sum_univ_three]; rfl

/-- **Negative Control 2:** `su3K0` cannot be capped at `68/100` on `SU(3)` (`diag((3+4i)/5, (3+4i)/5, (-7-24i)/25)` attains `3872/5625 > 68/100`). -/
theorem neg_ctrl_02_k0_exceeds_68_100_on_su3 :
    ∃ U : G3, (68 / 100 : ℝ) < su3K0 U := by
  let z0 : ℂ := ⟨3 / 5, 4 / 5⟩
  let z2 : ℂ := ⟨-(7 / 25), -(24 / 25)⟩
  have h0 : star z0 * z0 = 1 := by apply Complex.ext <;> simp [z0] <;> norm_num
  have h2 : star z2 * z2 = 1 := by apply Complex.ext <;> simp [z2] <;> norm_num
  have hdet : z0 * z0 * z2 = 1 := by apply Complex.ext <;> simp [z0, z2] <;> norm_num
  let U : G3 := mkDiagG3 z0 z0 z2 h0 h0 h2 hdet
  refine ⟨U, ?_⟩
  have htr := mkDiagG3_trace z0 z0 z2 h0 h0 h2 hdet
  have hx : su3X U = 23 / 75 := by unfold su3X; rw [htr]; simp [z0, z2]; norm_num
  have hy : su3Y U = 16 / 75 := by unfold su3Y; rw [htr]; simp [z0, z2]; norm_num
  have hk0 : su3K0 U = (1 + 2 * su3X U - 3 * su3X U ^ 2 + su3Y U ^ 2) / 2 := (su3_channel_traces_exact U).1
  rw [hk0, hx, hy]; norm_num

/-- **Negative Control 3:** `su3E0 U ≤ 8/9` is tight on `SU(3)` (`diag(-1, -1, 1)` attains `8/9 > 7/8`). -/
theorem neg_ctrl_03_e0_attains_8_9_on_su3 :
    ∃ U : G3, su3E0 U = (8 / 9 : ℝ) ∧ (7 / 8 : ℝ) < su3E0 U := by
  have h1 : star (-1 : ℂ) * (-1 : ℂ) = 1 := by norm_num
  have h2 : star (1 : ℂ) * (1 : ℂ) = 1 := by norm_num
  let U : G3 := mkDiagG3 (-1) (-1) 1 h1 h1 h2 (by norm_num)
  refine ⟨U, ?_⟩
  have htr := mkDiagG3_trace (-1) (-1) 1 h1 h1 h2 (by norm_num)
  have hx : su3X U = -(1 / 3) := by unfold su3X; rw [htr]; norm_num
  have hy : su3Y U = 0 := by unfold su3Y; rw [htr]; norm_num
  have he0 : su3E0 U = ((1 - su3X U) ^ 2 - 3 * su3Y U ^ 2) / 2 := (su3_channel_traces_exact U).2.1
  rw [he0, hx, hy]; constructor <;> norm_num

/-- **Negative Control 4:** `su3R2Poly (su3X U) (su3Y U) ≤ 17/100` cannot be lowered to `16/100` on `SU(3)`. -/
theorem neg_ctrl_04_r2_exceeds_16_100_on_su3 :
    ∃ U : G3, (16 / 100 : ℝ) < su3R2Poly (su3X U) (su3Y U) := by
  let z0 : ℂ := ⟨15 / 17, 8 / 17⟩
  let z2 : ℂ := ⟨161 / 289, -(240 / 289)⟩
  have h0 : star z0 * z0 = 1 := by apply Complex.ext <;> simp [z0] <;> norm_num
  have h2 : star z2 * z2 = 1 := by apply Complex.ext <;> simp [z2] <;> norm_num
  have hdet : z0 * z0 * z2 = 1 := by apply Complex.ext <;> simp [z0, z2] <;> norm_num
  let U : G3 := mkDiagG3 z0 z0 z2 h0 h0 h2 hdet
  refine ⟨U, ?_⟩
  have htr := mkDiagG3_trace z0 z0 z2 h0 h0 h2 hdet
  have hx : su3X U = 671 / 867 := by unfold su3X; rw [htr]; simp [z0, z2]; norm_num
  have hy : su3Y U = 32 / 867 := by unfold su3Y; rw [htr]; simp [z0, z2]; norm_num
  unfold su3R2Poly; rw [hx, hy]; norm_num

/-- **Negative Control 5:** Adjoint Casimir gradient energy `(1/2) ∑_a (18 (x Re Tr(E_a U)/3 + y Im Tr(E_a U)/3))²`
    exceeds `12` on `SU(3)` (`diag((3+4i)/5, (3-4i)/5, 1)` attains `7744/625 = 12.3904 > 12`). -/
theorem neg_ctrl_05_adj_casimir_grad_exceeds_12_on_su3 :
    ∃ U : G3,
      (12 : ℝ) < (1 / 2 : ℝ) * ∑ a : Fin 8,
        (18 * (su3X U * ((gellMannE a * su3Mat U).trace.re / 3) +
               su3Y U * ((gellMannE a * su3Mat U).trace.im / 3))) ^ 2 := by
  let z0 : ℂ := ⟨3 / 5, 4 / 5⟩
  let z1 : ℂ := ⟨3 / 5, -(4 / 5)⟩
  have h0 : star z0 * z0 = 1 := by apply Complex.ext <;> simp [z0] <;> norm_num
  have h1 : star z1 * z1 = 1 := by apply Complex.ext <;> simp [z1] <;> norm_num
  have h2 : star (1 : ℂ) * (1 : ℂ) = 1 := by norm_num
  have hdet : z0 * z1 * 1 = 1 := by apply Complex.ext <;> simp [z0, z1] <;> norm_num
  let U : G3 := mkDiagG3 z0 z1 1 h0 h1 h2 hdet
  refine ⟨U, ?_⟩
  have htr := mkDiagG3_trace z0 z1 1 h0 h1 h2 hdet
  have hx : su3X U = 11 / 15 := by unfold su3X; rw [htr]; simp [z0, z1]; norm_num
  have hy : su3Y U = 0 := by unfold su3Y; rw [htr]; simp [z0, z1]
  have hsum_re := (gellMannE_sum_re_im_sq (su3Mat U)).2
  have hstarU : (star (su3Mat U) * su3Mat U).trace.re = 3 := by
    rw [su3Mat_star_mul, Matrix.trace_one, Fintype.card_fin]; norm_num
  have hsqU : (su3Mat U * su3Mat U).trace.re = 11 / 25 := by
    change (Matrix.diagonal ![z0, z1, (1 : ℂ)] * Matrix.diagonal ![z0, z1, (1 : ℂ)]).trace.re = 11 / 25
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
    simp [z0, z1]; norm_num
  have htrIm : (su3Mat U).trace.im = 0 := by rw [htr]; simp [z0, z1]
  have hsum_val : (∑ a : Fin 8, ((gellMannE a * su3Mat U).trace.re) ^ 2) = 32 / 25 := by
    rw [hsum_re, hstarU, hsqU, htrIm]; norm_num
  have hrew : (1 / 2 : ℝ) * ∑ a : Fin 8,
        (18 * (su3X U * ((gellMannE a * su3Mat U).trace.re / 3) +
               su3Y U * ((gellMannE a * su3Mat U).trace.im / 3))) ^ 2 =
      18 * su3X U ^ 2 * ∑ a : Fin 8, ((gellMannE a * su3Mat U).trace.re) ^ 2 := by
    rw [hy, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [hrew, hx, hsum_val]; norm_num

/-- **Negative Control 6:** The `3×3` quartic identity `2 Tr(A⁴) = (Tr(A²))²` FAILS for non-traceless Hermitian matrices (`diag(1, 0, 0)` has `2 ≠ 1`). -/
theorem neg_ctrl_06_quartic_identity_fails_without_traceless :
    ∃ A : M3, star A = A ∧ A.trace ≠ 0 ∧ 2 * (A * A * A * A).trace ≠ (A * A).trace ^ 2 := by
  let A : M3 := Matrix.diagonal ![1, 0, 0]
  refine ⟨A, ?_, ?_, ?_⟩
  · ext i j
    simp only [A, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_apply, Pi.star_apply]
    fin_cases i <;> fin_cases j <;> simp
  · simp [A, Matrix.trace_diagonal, Fin.sum_univ_three]
  · have hA2 : A * A = A := by
      dsimp only [A]; rw [Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hA2, hA2, hA2]
    have htr : A.trace = 1 := by simp [A, Matrix.trace_diagonal, Fin.sum_univ_three]
    rw [htr]; norm_num

/-- **Negative Control 7 (Scope Firewall):** Single-observable Euclidean contraction `⟨u, T u⟩ ≤ (1/5) ⟨u, u⟩` &
    `⟨u, T² u⟩ ≤ (1/25) ⟨u, u⟩` DOES NOT imply a full-Hilbert-space spectral mass gap (dark orthogonal mode `v_dark` has `T v_dark = v_dark`). -/
theorem neg_ctrl_07_single_plaquette_contraction_does_not_imply_full_gap :
    ∃ (T : Matrix (Fin 3) (Fin 3) ℝ) (v0 u vDark : Fin 3 → ℝ),
      -- `T` is symmetric PSD with vacuum eigenvector `T v0 = v0`:
      T.transpose = T ∧
      (∀ w : Fin 3 → ℝ, 0 ≤ dotProduct w (T.mulVec w)) ∧
      T.mulVec v0 = v0 ∧
      -- Centered single-plaquette observable `u ⊥ v0` contracts strictly at `t = 1, 2`:
      dotProduct v0 u = 0 ∧ dotProduct u u = 1 ∧
      dotProduct u (T.mulVec u) ≤ (1 / 5 : ℝ) * dotProduct u u ∧
      dotProduct u (T.mulVec (T.mulVec u)) ≤ (1 / 25 : ℝ) * dotProduct u u ∧
      -- Yet orthogonal dark mode `vDark ⊥ v0` has eigenvalue `1` (ZERO full-Hilbert spectral gap!):
      dotProduct v0 vDark = 0 ∧ dotProduct vDark vDark = 1 ∧ T.mulVec vDark = vDark := by
  let T : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1 / 5, 1]
  let v0 : Fin 3 → ℝ := ![1, 0, 0]
  let u : Fin 3 → ℝ := ![0, 1, 0]
  let vDark : Fin 3 → ℝ := ![0, 0, 1]
  refine ⟨T, v0, u, vDark, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [T]
  · intro w
    have h : dotProduct w (T.mulVec w) = w 0 ^ 2 + (1 / 5 : ℝ) * w 1 ^ 2 + w 2 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, T, Fin.sum_univ_three]; ring
    rw [h]; positivity
  · ext i; fin_cases i <;> simp [T, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [v0, u, dotProduct, Fin.sum_univ_three]
  · simp [u, dotProduct, Fin.sum_univ_three]
  · simp [T, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [T, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  · simp [v0, vDark, dotProduct, Fin.sum_univ_three]
  · simp [vDark, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [T, vDark, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end

#print axioms su3_k0_le_seven_tenths
#print axioms su3_e0_le_eight_ninths
#print axioms su3_r2_eq_self_force_sq_and_le_17_100
#print axioms wilsonTorus_m0_add_rext_psd
#print axioms wilsonTorus_site_rp_12x12_orth_opp_psd
#print axioms su3_torus_canyon_brackets_and_beta6_ceiling_unconditional
#print axioms wilsonTorus_r00_depth2_bound
#print axioms wilsonTorus_p3_le_223_1000
#print axioms wilsonTorus_r00_depth21_bound
#print axioms wilsonTorus_cc1_le_half_sq
#print axioms wilsonTorus_cc2_le_half_sq
#print axioms wilsonTorus_contraction_of_objGapM3
#print axioms su3_torus_unconditional_m3_contraction_050_to_110
#print axioms su3_infvol_m3_contraction_to_118_of_rext_psd
#print axioms neg_ctrl_01_site_rp_and_b3_star_gram_fail_rext_psd
#print axioms neg_ctrl_02_k0_exceeds_68_100_on_su3
#print axioms neg_ctrl_03_e0_attains_8_9_on_su3
#print axioms neg_ctrl_04_r2_exceeds_16_100_on_su3
#print axioms neg_ctrl_05_adj_casimir_grad_exceeds_12_on_su3
#print axioms neg_ctrl_06_quartic_identity_fails_without_traceless
#print axioms neg_ctrl_07_single_plaquette_contraction_does_not_imply_full_gap

end YangMills.SU3MakeenkoMigdalM3
