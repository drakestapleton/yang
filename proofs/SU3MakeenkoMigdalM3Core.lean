-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-
  proofs/SU3MakeenkoMigdalM3Core.lean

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
import SU3MakeenkoMigdalM3Certs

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

/-! ## Section 1: Exact `SU(3)` Pointwise Ceilings, Traceless Quartic Polarization & Casimir–Laplacian Preimages on Mathlib `G3` -/

/-! ### 1A. Sharp Pointwise Channel Ceilings `k_0(U) ≤ 7/10` and `e_0(U) ≤ 8/9` on `G3` -/

/-- Exact normalized plaquette kinetic observable `k_0(U) = (1/3) Re Tr(su3K U * su3K U)`. -/
def su3K0 (U : G3) : ℝ := (su3K U * su3K U).trace.re / 3

/-- Exact normalized traceless-real channel norm `e_0(U) = (1/3) Re Tr(su3Etl U * su3Etl U)`. -/
def su3E0 (U : G3) : ℝ := (su3Etl U * su3Etl U).trace.re / 3

/-- Exact quartic self-force residual `r_2(x, y)` on `SU(3)`. -/
def su3R2Poly (x y : ℝ) : ℝ :=
  (1 - 4 * x - 6 * x ^ 2 - 2 * y ^ 2 + 36 * x ^ 3 - 4 * x * y ^ 2 -
    27 * x ^ 4 + 34 * x ^ 2 * y ^ 2 - 3 * y ^ 4) / 8

/-- **Theorem 1.1 (Exact Universal `k_0(U) ≤ 7/10` on `G3`):**
Strictly sharpens the quadratic `3/4` SOS ceiling to `7/10` on ALL of `SU(3)` using the
Steiner deltoid `D_4(x, y) ≥ 0` and the exact discriminant cancellation
`120 C(x) - B(x)² = 960 (1 - 40 x³)` (max attained on `SU(3)` is `≈ 0.68849 < 7/10`). -/
theorem su3_k0_le_seven_tenths (U : G3) : su3K0 U ≤ (7 / 10 : ℝ) := by
  have hK := (su3_channel_traces_exact U).1
  obtain ⟨_, hhalf, _, _, _, hD4⟩ := su3_pointwise_deltoid_and_three_quarter_sos U
  set x : ℝ := su3X U
  set u : ℝ := su3Y U ^ 2
  have hu : 0 ≤ u := sq_nonneg (su3Y U)
  have hP_eq : 240 * (7 / 10 - su3K0 U) - 10 * steinerD4 x (su3Y U) =
      30 * u ^ 2 + 60 * (x ^ 2 + 4 * x - 1) * u +
        (30 * x ^ 4 - 80 * x ^ 3 + 420 * x ^ 2 - 240 * x + 38) := by
    unfold su3K0 steinerD4; rw [hK]; dsimp only [x, u]; ring
  have hP_nn : 0 ≤ 240 * (7 / 10 - su3K0 U) - 10 * steinerD4 x (su3Y U) := by
    rw [hP_eq]
    by_cases hB : 0 ≤ x ^ 2 + 4 * x - 1
    · have hC : 0 ≤ 30 * x ^ 4 - 80 * x ^ 3 + 420 * x ^ 2 - 240 * x + 38 := by
        nlinarith [sq_nonneg (30 * x ^ 2 - 40 * x), sq_nonneg (100 * x - 36)]
      nlinarith [sq_nonneg u, mul_nonneg hB hu]
    · push Not at hB
      have hx_lt : x < (1 / 4 : ℝ) := by
        by_contra hge; push Not at hge; nlinarith
      have hx3 : 40 * x ^ 3 < 1 := by
        by_cases hxn : x ≤ 0
        · have hx3_le : x ^ 3 ≤ 0 := by nlinarith [sq_nonneg x]
          linarith
        · push Not at hxn
          have h1 : x ^ 2 < 1 / 16 := by nlinarith
          have h2 : x ^ 3 < 1 / 64 := by nlinarith
          linarith
      have hdisc : 120 * (30 * u ^ 2 + 60 * (x ^ 2 + 4 * x - 1) * u +
          (30 * x ^ 4 - 80 * x ^ 3 + 420 * x ^ 2 - 240 * x + 38)) =
          (60 * u + 60 * (x ^ 2 + 4 * x - 1)) ^ 2 + 960 * (1 - 40 * x ^ 3) := by ring
      nlinarith [sq_nonneg (60 * u + 60 * (x ^ 2 + 4 * x - 1))]
  linarith

/-- **Theorem 1.2 (Exact Universal `e_0(U) ≤ 8/9` on `G3`, Sharp at `diag(-1, -1, 1)`):**
Proved directly from `su3_unitary_diag` via the 1-line cube-vertex identity
`8 - ((a-b)² + (b-c)² + (c-a)²) = (1+a)(1+b)(1+c) + (1-a)(1-b)(1-c) + 2(1-a²) + 2(1-b²) + 2(1-c²)`. -/
theorem su3_e0_le_eight_ninths (U : G3) : su3E0 U ≤ (8 / 9 : ℝ) := by
  obtain ⟨Q, u, hu_norm, _, hdiag⟩ := su3_unitary_diag U
  have hE_diag : su3E0 U =
      (((u 0).re - (u 1).re) ^ 2 + ((u 1).re - (u 2).re) ^ 2 + ((u 2).re - (u 0).re) ^ 2) / 9 := by
    have htr : (su3Mat U).trace = u 0 + u 1 + u 2 := by
      rw [hdiag, Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp Q.2, Matrix.one_mul,
        Matrix.trace_diagonal, Fin.sum_univ_three]
    have hx : su3X U = ((u 0).re + (u 1).re + (u 2).re) / 3 := by
      unfold su3X; rw [htr]; simp [Complex.add_re]
    have hstar : star (su3Mat U) = Q.1 * Matrix.diagonal (fun i => star (u i)) * star Q.1 := by
      rw [hdiag, star_mul, star_mul, star_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      simp only [Matrix.mul_assoc]; rfl
    have hE_mat : su3Etl U = Q.1 * Matrix.diagonal (fun i => (((u i).re - su3X U : ℝ) : ℂ)) * star Q.1 := by
      unfold su3Etl
      rw [hstar, hdiag]
      have hQ1 : (1 : M3) = Q.1 * (1 : M3) * star Q.1 := by
        rw [Matrix.mul_one, Matrix.mem_unitaryGroup_iff.mp Q.2]
      conv_lhs => rw [hQ1]
      rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.smul_mul, ← Matrix.mul_smul,
        ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq, smul_eq_mul, Complex.star_def, Complex.add_conj]
        push_cast; ring
      · simp [hij, Matrix.diagonal_apply_ne, Matrix.one_apply_ne]
    have hE_sq : (su3Etl U * su3Etl U).trace =
        ∑ i : Fin 3, ((((u i).re - su3X U : ℝ) : ℂ) * (((u i).re - su3X U : ℝ) : ℂ)) := by
      rw [hE_mat]
      set D : M3 := Matrix.diagonal (fun i => (((u i).re - su3X U : ℝ) : ℂ))
      have hQmul : (Q.1 * D * star Q.1) * (Q.1 * D * star Q.1) = Q.1 * (D * D) * star Q.1 := by
        calc (Q.1 * D * star Q.1) * (Q.1 * D * star Q.1)
            = Q.1 * D * ((star Q.1 * Q.1) * D) * star Q.1 := by simp only [Matrix.mul_assoc]
          _ = Q.1 * (D * D) * star Q.1 := by rw [Matrix.mem_unitaryGroup_iff'.mp Q.2, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      rw [hQmul, Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp Q.2, Matrix.one_mul]
      dsimp only [D]; rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    unfold su3E0; rw [hE_sq, Complex.re_sum, Fin.sum_univ_three]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hx]; ring
  rw [hE_diag]
  have hb (i : Fin 3) : -1 ≤ (u i).re ∧ (u i).re ≤ 1 := by
    have h1 := Complex.abs_re_le_norm (u i)
    rw [hu_norm i] at h1
    exact abs_le.mp h1
  set a := (u 0).re; set b := (u 1).re; set c := (u 2).re
  have ha1 : 0 ≤ 1 + a := by linarith [(hb 0).1]
  have ha2 : 0 ≤ 1 - a := by linarith [(hb 0).2]
  have hb1 : 0 ≤ 1 + b := by linarith [(hb 1).1]
  have hb2 : 0 ≤ 1 - b := by linarith [(hb 1).2]
  have hc1 : 0 ≤ 1 + c := by linarith [(hb 2).1]
  have hc2 : 0 ≤ 1 - c := by linarith [(hb 2).2]
  have hid : 8 - ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) =
      (1 + a) * (1 + b) * (1 + c) + (1 - a) * (1 - b) * (1 - c) +
      2 * (1 - a ^ 2) + 2 * (1 - b ^ 2) + 2 * (1 - c ^ 2) := by ring
  have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith
  have h1b2 : 0 ≤ 1 - b ^ 2 := by nlinarith
  have h1c2 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hnn : 0 ≤ 8 - ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
    rw [hid]
    nlinarith [mul_nonneg (mul_nonneg ha1 hb1) hc1, mul_nonneg (mul_nonneg ha2 hb2) hc2]
  linarith

/-- **Theorem 1.3 (Exact `3 × 3` Traceless Quartic Identity & Hermitian Polarization Ceiling on `M3`):**
For EVERY traceless `3 × 3` complex matrix `A` (`A.trace = 0`), `2 Tr(A⁴) = (Tr(A²))²` identically
over `ℂ` (pure Cayley–Hamilton identity on the 9 entries). For ANY two traceless `3 × 3` Hermitian
matrices `X₀, Y₀`, the traceless anticommutator `Z₀ = (X₀ Y₀ + Y₀ X₀) - (1/3) Tr(X₀ Y₀ + Y₀ X₀) I₃`
obeys `6 ‖Z₀‖² ≤ (‖X₀‖² + ‖Y₀‖²)²`, i.e., `‖Z₀‖ ≤ (1 / √6) (‖X₀‖² + ‖Y₀‖²)`. -/
theorem su3_traceless_quartic_and_polarization :
    (∀ A : M3, A.trace = 0 → 2 * (A * A * A * A).trace = (A * A).trace ^ 2) ∧
    (∀ X₀ Y₀ : M3, star X₀ = X₀ → star Y₀ = Y₀ → X₀.trace = 0 → Y₀.trace = 0 →
      let Z₀ : M3 := (X₀ * Y₀ + Y₀ * X₀) - (((X₀ * Y₀ + Y₀ * X₀).trace / 3) • (1 : M3))
      6 * ‖Z₀‖ ^ 2 ≤ (‖X₀‖ ^ 2 + ‖Y₀‖ ^ 2) ^ 2) := by
  have hquart : ∀ A : M3, A.trace = 0 → 2 * (A * A * A * A).trace = (A * A).trace ^ 2 := by
    intro A htr
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three] at htr ⊢
    have h22 : A 2 2 = -(A 0 0 + A 1 1) := eq_neg_of_add_eq_zero_right (by linear_combination htr)
    rw [h22]; ring
  refine ⟨hquart, ?_⟩
  intro X₀ Y₀ hX hY htrX htrY Z₀
  have hZstar : star Z₀ = Z₀ := by
    have htr_re : star ((X₀ * Y₀ + Y₀ * X₀).trace) = (X₀ * Y₀ + Y₀ * X₀).trace := by
      have h1 : star (X₀ * Y₀ + Y₀ * X₀) = X₀ * Y₀ + Y₀ * X₀ := by
        rw [star_add, star_mul, star_mul, hX, hY, add_comm]
      have h2 : (Matrix.conjTranspose (X₀ * Y₀ + Y₀ * X₀)).trace = star (X₀ * Y₀ + Y₀ * X₀).trace :=
        Matrix.trace_conjTranspose _
      rw [← Matrix.star_eq_conjTranspose, h1] at h2
      exact h2.symm
    dsimp only [Z₀]
    rw [star_sub, star_add, star_mul, star_mul, hX, hY, add_comm (Y₀ * X₀), star_smul, star_one,
      star_div₀, htr_re, star_ofNat]
  have htr_sq (A : M3) (hA : star A = A) : (A * A).trace = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
    have him : (A * A).trace.im = 0 := by
      have h1 : star (A * A) = A * A := by rw [star_mul, hA]
      have h2 : (Matrix.conjTranspose (A * A)).trace = star (A * A).trace := Matrix.trace_conjTranspose _
      rw [← Matrix.star_eq_conjTranspose, h1] at h2
      have h3 := congrArg Complex.im h2
      simp only [Complex.star_def, Complex.conj_im] at h3
      linarith
    apply Complex.ext
    · simp only [Complex.ofReal_re]; exact hermitian_sq_trace_re_eq_norm_sq hA
    · simp only [Complex.ofReal_im]; exact him
  have hsq_tl (A : M3) (hA : star A = A) (htA : A.trace = 0) :
      let B : M3 := A * A - (((A * A).trace / 3) • (1 : M3))
      6 * ‖B‖ ^ 2 = (‖A‖ ^ 2) ^ 2 := by
    intro B
    have hBstar : star B = B := by
      dsimp only [B]
      rw [star_sub, star_mul, hA, star_smul, star_one, htr_sq A hA]
      simp
    have htr1 : (1 : M3).trace = 3 := by rw [Matrix.trace_one, Fintype.card_fin]; norm_num
    have hB2 : (B * B).trace = (A * A * A * A).trace - ((A * A).trace) ^ 2 / 3 := by
      dsimp only [B]
      simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        smul_smul, Matrix.trace_sub, Matrix.trace_smul, htr1, smul_eq_mul, ← Matrix.mul_assoc]
      ring
    have hq := hquart A htA
    have hB2_re : (B * B).trace.re = (‖A‖ ^ 2) ^ 2 / 6 := by
      rw [hB2]
      have h4 : (A * A * A * A).trace = (A * A).trace ^ 2 / 2 := by linear_combination (1 / 2 : ℂ) * hq
      rw [h4, htr_sq A hA]
      have : (((‖A‖ ^ 2 : ℝ) : ℂ) ^ 2 / 2 - ((‖A‖ ^ 2 : ℝ) : ℂ) ^ 2 / 3) =
          ((((‖A‖ ^ 2) ^ 2 / 6 : ℝ) : ℂ)) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [← hermitian_sq_trace_re_eq_norm_sq hBstar, hB2_re]; ring
  -- Polarization: `2 Z₀ = B(X₀ + Y₀) - B(X₀ - Y₀)`!
  let Bp : M3 := (X₀ + Y₀) * (X₀ + Y₀) - ((((X₀ + Y₀) * (X₀ + Y₀)).trace / 3) • (1 : M3))
  let Bm : M3 := (X₀ - Y₀) * (X₀ - Y₀) - ((((X₀ - Y₀) * (X₀ - Y₀)).trace / 3) • (1 : M3))
  have hpol : (2 : ℂ) • Z₀ = Bp - Bm := by
    dsimp only [Z₀, Bp, Bm]
    have hadd : (X₀ + Y₀) * (X₀ + Y₀) - (X₀ - Y₀) * (X₀ - Y₀) = (2 : ℂ) • (X₀ * Y₀ + Y₀ * X₀) := by
      rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub]
      ext i j; simp; ring
    have htr_diff : ((X₀ + Y₀) * (X₀ + Y₀)).trace - ((X₀ - Y₀) * (X₀ - Y₀)).trace =
        2 * (X₀ * Y₀ + Y₀ * X₀).trace := by
      rw [← Matrix.trace_sub, hadd, Matrix.trace_smul]; simp
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    have h1 := congrFun (congrFun hadd i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h1
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one]; linear_combination -h1 + (1 / 3 : ℂ) * htr_diff
    · simp only [hij, ↓reduceIte, mul_zero, sub_zero]; linear_combination -h1
  have hBp_norm : 6 * ‖Bp‖ ^ 2 = (‖X₀ + Y₀‖ ^ 2) ^ 2 :=
    hsq_tl (X₀ + Y₀) (by rw [star_add, hX, hY]) (by rw [Matrix.trace_add, htrX, htrY, add_zero])
  have hBm_norm : 6 * ‖Bm‖ ^ 2 = (‖X₀ - Y₀‖ ^ 2) ^ 2 :=
    hsq_tl (X₀ - Y₀) (by rw [star_sub, hX, hY]) (by rw [Matrix.trace_sub, htrX, htrY, sub_zero])
  have hpar : ‖X₀ + Y₀‖ ^ 2 + ‖X₀ - Y₀‖ ^ 2 = 2 * (‖X₀‖ ^ 2 + ‖Y₀‖ ^ 2) := by
    rw [← hermitian_sq_trace_re_eq_norm_sq (by rw [star_add, hX, hY]),
      ← hermitian_sq_trace_re_eq_norm_sq (by rw [star_sub, hX, hY]),
      ← hermitian_sq_trace_re_eq_norm_sq hX, ← hermitian_sq_trace_re_eq_norm_sq hY]
    have h1 : (X₀ + Y₀) * (X₀ + Y₀) + (X₀ - Y₀) * (X₀ - Y₀) = (2 : ℂ) • (X₀ * X₀ + Y₀ * Y₀) := by
      rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub]; ext i j; simp; ring
    have h2 := congrArg (fun M : M3 => M.trace.re) h1
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h2
    linarith
  have htri : 2 * ‖Z₀‖ ≤ ‖Bp‖ + ‖Bm‖ := by
    have h1 : ‖(2 : ℂ) • Z₀‖ = 2 * ‖Z₀‖ := by
      rw [norm_smul]; norm_num
    rw [← h1, hpol]
    exact norm_sub_le Bp Bm
  have h6Bp : Real.sqrt 6 * ‖Bp‖ = ‖X₀ + Y₀‖ ^ 2 := by
    have h1 : (Real.sqrt 6 * ‖Bp‖) ^ 2 = (‖X₀ + Y₀‖ ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hBp_norm
    nlinarith [mul_nonneg (Real.sqrt_nonneg 6) (norm_nonneg Bp), sq_nonneg ‖X₀ + Y₀‖]
  have h6Bm : Real.sqrt 6 * ‖Bm‖ = ‖X₀ - Y₀‖ ^ 2 := by
    have h1 : (Real.sqrt 6 * ‖Bm‖) ^ 2 = (‖X₀ - Y₀‖ ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hBm_norm
    nlinarith [mul_nonneg (Real.sqrt_nonneg 6) (norm_nonneg Bm), sq_nonneg ‖X₀ - Y₀‖]
  have hle : Real.sqrt 6 * ‖Z₀‖ ≤ ‖X₀‖ ^ 2 + ‖Y₀‖ ^ 2 := by
    have h1 : 2 * (Real.sqrt 6 * ‖Z₀‖) ≤ Real.sqrt 6 * ‖Bp‖ + Real.sqrt 6 * ‖Bm‖ := by
      nlinarith [Real.sqrt_nonneg 6]
    rw [h6Bp, h6Bm, hpar] at h1; linarith
  have hsq := mul_self_le_mul_self (mul_nonneg (Real.sqrt_nonneg 6) (norm_nonneg Z₀)) hle
  have h6 : (Real.sqrt 6 * ‖Z₀‖) * (Real.sqrt 6 * ‖Z₀‖) = 6 * ‖Z₀‖ ^ 2 := by
    have : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  linarith

/-! ### 1B. Exact Directional Derivatives on `G3`, `‖d_X K(U)‖ ≤ ‖X‖`, `r_2 ≤ 17/100`, `Φ_R`, `W_{k2}`, `W_{Ha2}` & `‖∇χ₈‖² ≤ 25/2` -/

/-- Exact left-invariant directional derivative `d_X K(U) = d/dt|_{0} su3K(exp(t X) * U)` on `G3`. -/
def su3DerivK (U : G3) (X : M3) : M3 :=
  ((-(1 / 2 : ℂ) * Complex.I) • (X * su3Mat U + star (su3Mat U) * X)) -
    (((X * su3Mat U).trace.im / 3 : ℝ) : ℂ) • (1 : M3)

/-- Exact left-invariant directional derivative `d_X E_tl(U) = d/dt|_{0} su3Etl(exp(t X) * U)` on `G3`. -/
def su3DerivEtl (U : G3) (X : M3) : M3 :=
  ((1 / 2 : ℂ) • (X * su3Mat U - star (su3Mat U) * X)) -
    (((X * su3Mat U).trace.re / 3 : ℝ) : ℂ) • (1 : M3)

/-- Exact `SU(3)` Casimir–Laplacian inverse-preimage `Φ_R(U) = ((7/15) x - 3/10) K_U + (2/15) y E_tl(U)`. -/
def su3PhiR (U : G3) : M3 :=
  (((7 / 15 : ℝ) * su3X U - 3 / 10 : ℝ) : ℂ) • su3K U +
    (((2 / 15 : ℝ) * su3Y U : ℝ) : ℂ) • su3Etl U

/-- Exact left-invariant directional derivative `d_X Φ_R(U)` on `G3`. -/
def su3DerivPhiR (U : G3) (X : M3) : M3 :=
  (((7 / 15 : ℝ) * su3X U - 3 / 10 : ℝ) : ℂ) • su3DerivK U X +
    (((2 / 15 : ℝ) * su3Y U : ℝ) : ℂ) • su3DerivEtl U X +
    (((7 / 15 : ℝ) * ((X * su3Mat U).trace.re / 3) : ℝ) : ℂ) • su3K U +
    (((2 / 15 : ℝ) * ((X * su3Mat U).trace.im / 3) : ℝ) : ℂ) • su3Etl U

private def entryComplexCLM_m3 (r c : Fin 3) : M3 →L[ℝ] ℂ :=
  (((LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) c).comp
    (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => Fin 3 → ℂ) r)).toContinuousLinearMap).restrictScalars ℝ

/-- Exact `HasDerivAt` of `t ↦ su3K (su3Exp X hX t * U)` and `su3Etl` at `t = 0`. -/
lemma hasDerivAt_su3K_and_Etl (U : G3) (X : M3) (hX : X ∈ su3LieAlgebra) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => su3K (su3Exp X hX t * U) i j)
      (su3DerivK U X i j) 0 ∧
    HasDerivAt (fun t : ℝ => su3Etl (su3Exp X hX t * U) i j)
      (su3DerivEtl U X i j) 0 := by
  have hXstar : star X = -X := hX.1
  have hM0 := (hasDerivAt_su3Exp X hX 0).mul_const (su3Mat U)
  have hU_deriv (r c : Fin 3) :
      HasDerivAt (fun t : ℝ => su3Mat (su3Exp X hX t * U) r c) ((X * su3Mat U) r c) 0 := by
    have h1 := (entryComplexCLM_m3 r c).hasFDerivAt.comp_hasDerivAt 0 hM0
    have h0 : su3Mat (su3Exp X hX 0) = 1 := by rw [su3Exp_zero]; rfl
    have heq : (fun t : ℝ => su3Mat (su3Exp X hX t * U) r c) =
        (fun t : ℝ => entryComplexCLM_m3 r c (su3Mat (su3Exp X hX t) * su3Mat U)) := by
      funext t; rfl
    rw [heq]
    refine h1.congr_deriv ?_
    change (X * su3Mat (su3Exp X hX 0) * su3Mat U) r c = (X * su3Mat U) r c
    rw [h0, Matrix.mul_one]
  have hUstar_deriv (r c : Fin 3) :
      HasDerivAt (fun t : ℝ => star (su3Mat (su3Exp X hX t * U)) r c)
        (-(star (su3Mat U) * X) r c) 0 := by
    have h1 : (fun t : ℝ => star (su3Mat (su3Exp X hX t * U)) r c) =
        (fun t : ℝ => star (su3Mat (su3Exp X hX t * U) c r)) := by
      funext t; rfl
    rw [h1]
    have hd := (hU_deriv c r).star
    refine hd.congr_deriv ?_
    have hst : star (X * su3Mat U) = -(star (su3Mat U) * X) := by rw [star_mul, hXstar, mul_neg]
    exact congrFun (congrFun hst r) c
  have htr_deriv :
      HasDerivAt (fun t : ℝ => (su3Mat (su3Exp X hX t * U)).trace) ((X * su3Mat U).trace) 0 := by
    have h1 : (fun t : ℝ => (su3Mat (su3Exp X hX t * U)).trace) =
        (fun t : ℝ => ∑ k : Fin 3, su3Mat (su3Exp X hX t * U) k k) := by funext t; rfl
    rw [h1]
    exact HasDerivAt.fun_sum fun k _ => hU_deriv k k
  have hx_deriv :
      HasDerivAt (fun t : ℝ => (su3X (su3Exp X hX t * U) : ℂ))
        ((((X * su3Mat U).trace.re / 3 : ℝ) : ℂ)) 0 := by
    have hr : HasDerivAt (fun t : ℝ => su3X (su3Exp X hX t * U))
        ((X * su3Mat U).trace.re / 3) 0 := by
      unfold su3X; exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 htr_deriv).div_const 3
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hr
  have hy_deriv :
      HasDerivAt (fun t : ℝ => (su3Y (su3Exp X hX t * U) : ℂ))
        ((((X * su3Mat U).trace.im / 3 : ℝ) : ℂ)) 0 := by
    have hi : HasDerivAt (fun t : ℝ => su3Y (su3Exp X hX t * U))
        ((X * su3Mat U).trace.im / 3) 0 := by
      unfold su3Y; exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 htr_deriv).div_const 3
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hi
  constructor
  · have hK : (fun t : ℝ => su3K (su3Exp X hX t * U) i j) =
        (fun t : ℝ => (-(1 / 2 : ℂ) * Complex.I) * (su3Mat (su3Exp X hX t * U) i j -
          star (su3Mat (su3Exp X hX t * U)) i j) -
        (su3Y (su3Exp X hX t * U) : ℂ) * ((1 : M3) i j)) := by
      funext t; simp only [su3K, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hK]
    have hd := (((hU_deriv i j).sub (hUstar_deriv i j)).const_mul (-(1 / 2 : ℂ) * Complex.I)).sub
      (hy_deriv.mul_const ((1 : M3) i j))
    refine hd.congr_deriv ?_
    simp only [su3DerivK, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · have hE : (fun t : ℝ => su3Etl (su3Exp X hX t * U) i j) =
        (fun t : ℝ => (1 / 2 : ℂ) * (su3Mat (su3Exp X hX t * U) i j +
          star (su3Mat (su3Exp X hX t * U)) i j) -
        (su3X (su3Exp X hX t * U) : ℂ) * ((1 : M3) i j)) := by
      funext t; simp only [su3Etl, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hE]
    have hd := (((hU_deriv i j).add (hUstar_deriv i j)).const_mul (1 / 2 : ℂ)).sub
      (hx_deriv.mul_const ((1 : M3) i j))
    refine hd.congr_deriv ?_
    simp only [su3DerivEtl, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Exact Pythagorean identity for `X * U` decomposed into `(d_X K, d_X E_tl, d_X x, d_X y)`! -/
lemma su3_deriv_pythagorean (U : G3) (X : M3) (hX : star X = -X) :
    ‖su3DerivK U X‖ ^ 2 + ‖su3DerivEtl U X‖ ^ 2 +
      3 * ((X * su3Mat U).trace.re / 3) ^ 2 + 3 * ((X * su3Mat U).trace.im / 3) ^ 2 = ‖X‖ ^ 2 := by
  have hKstar : star (su3DerivK U X) = su3DerivK U X := by
    unfold su3DerivK
    simp only [star_sub, star_add, star_smul, star_mul, star_star, star_one, hX]
    ext i j; simp; ring
  have hEstar : star (su3DerivEtl U X) = su3DerivEtl U X := by
    unfold su3DerivEtl
    simp only [star_sub, star_smul, star_mul, star_star, star_one, hX]
    ext i j; simp; ring
  have hA : X * su3Mat U =
      (su3DerivEtl U X + (((X * su3Mat U).trace.re / 3 : ℝ) : ℂ) • (1 : M3)) +
      Complex.I • (su3DerivK U X + (((X * su3Mat U).trace.im / 3 : ℝ) : ℂ) • (1 : M3)) := by
    unfold su3DerivK su3DerivEtl
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * ((X * su3Mat U) i j + (star (su3Mat U) * X) i j) * Complex.I_sq
  have hnorm_XU : ‖X * su3Mat U‖ ^ 2 = ‖X‖ ^ 2 := by
    have h1 (A : M3) : ‖A‖ ^ 2 = (star A * A).trace.re := by
      rw [Matrix.frobenius_norm_def]
      have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ (2 : ℝ) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
      simp only [Real.rpow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
        Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h1, star_mul, Matrix.mul_assoc, Matrix.trace_mul_comm (star (su3Mat U)),
      Matrix.mul_assoc, Matrix.mul_assoc, su3Mat_mul_star, Matrix.mul_one]
  have htrK : (su3DerivK U X).trace = 0 := by
    unfold su3DerivK
    have htr1 : (1 : M3).trace = 3 := by rw [Matrix.trace_one, Fintype.card_fin]; norm_num
    have htr2 : (star (su3Mat U) * X).trace = -starRingEnd ℂ (X * su3Mat U).trace := by
      have : star (X * su3Mat U) = -(star (su3Mat U) * X) := by rw [star_mul, hX, mul_neg]
      have h3 := congrArg Matrix.trace this
      rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Matrix.trace_neg, Complex.star_def] at h3
      linear_combination h3
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, htr2, Matrix.trace_smul, htr1]
    apply Complex.ext
    · simp; ring
    · simp
  have htrE : (su3DerivEtl U X).trace = 0 := by
    unfold su3DerivEtl
    have htr1 : (1 : M3).trace = 3 := by rw [Matrix.trace_one, Fintype.card_fin]; norm_num
    have htr2 : (star (su3Mat U) * X).trace = -starRingEnd ℂ (X * su3Mat U).trace := by
      have : star (X * su3Mat U) = -(star (su3Mat U) * X) := by rw [star_mul, hX, mul_neg]
      have h3 := congrArg Matrix.trace this
      rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Matrix.trace_neg, Complex.star_def] at h3
      linear_combination h3
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sub, htr2, Matrix.trace_smul, htr1]
    apply Complex.ext
    · simp; ring
    · simp
  have h1 (A : M3) : ‖A‖ ^ 2 = (star A * A).trace.re := by
    rw [Matrix.frobenius_norm_def]
    have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
    simp only [Real.rpow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
      Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← hnorm_XU, h1 (X * su3Mat U), ← hermitian_sq_trace_re_eq_norm_sq hKstar, ← hermitian_sq_trace_re_eq_norm_sq hEstar]
  set E := su3DerivEtl U X
  set K := su3DerivK U X
  set xr : ℝ := (X * su3Mat U).trace.re / 3
  set yi : ℝ := (X * su3Mat U).trace.im / 3
  have hstarA : star (X * su3Mat U) =
      (E + (xr : ℂ) • (1 : M3)) - Complex.I • (K + (yi : ℂ) • (1 : M3)) := by
    rw [hA, star_add, star_add, hEstar, star_smul, star_one, star_smul, star_add, hKstar, star_smul, star_one]
    ext i j; simp; ring
  have htr1 : (1 : M3).trace = 3 := by rw [Matrix.trace_one, Fintype.card_fin]; norm_num
  have hmul : (star (X * su3Mat U) * (X * su3Mat U)).trace =
      (E * E).trace + (K * K).trace + (((3 * xr ^ 2 + 3 * yi ^ 2 : ℝ) : ℂ)) := by
    rw [hstarA, hA]
    set P := E + (xr : ℂ) • (1 : M3)
    set Q := K + (yi : ℂ) • (1 : M3)
    have hPQ : (P - Complex.I • Q) * (P + Complex.I • Q) =
        P * P + Q * Q + Complex.I • (P * Q - Q * P) := by
      simp only [sub_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.I_mul_I]
      ext i j; simp; ring
    have hP2 : (P * P).trace = (E * E).trace + ((3 * xr ^ 2 : ℝ) : ℂ) := by
      simp only [P, add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        smul_smul, Matrix.trace_add, Matrix.trace_smul, htrE, htr1, smul_eq_mul]
      push_cast; ring
    have hQ2 : (Q * Q).trace = (K * K).trace + ((3 * yi ^ 2 : ℝ) : ℂ) := by
      simp only [Q, add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        smul_smul, Matrix.trace_add, Matrix.trace_smul, htrK, htr1, smul_eq_mul]
      push_cast; ring
    rw [hPQ, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_mul_comm Q P, sub_self, smul_zero, add_zero, hP2, hQ2]
    push_cast; ring
  rw [hmul]
  simp only [Complex.add_re, Complex.ofReal_re]; ring

/-- **Theorem 1.4 (`‖d_X K(U)‖ ≤ ‖X‖` and Exact Pythagorean Ceiling `‖d_X Φ_R(U)‖² ≤ (403/900) ‖X‖²` on `G3`):**
For EVERY `U ∈ SU(3)` and EVERY `X ∈ su(3)` (`star X = -X`):
1. `‖su3DerivK U X‖ ≤ ‖X‖`,
2. `‖su3DerivPhiR U X‖² ≤ (403 / 900) * ‖X‖²` (corresponding to `c_{ΦR} = 403 / 32400`). -/
theorem su3_deriv_K_and_PhiR_frob_bounds (U : G3) (X : M3) (hX : star X = -X) :
    ‖su3DerivK U X‖ ≤ ‖X‖ ∧ ‖su3DerivPhiR U X‖ ^ 2 ≤ (403 / 900 : ℝ) * ‖X‖ ^ 2 := by
  have hpyth := su3_deriv_pythagorean U X hX
  have hK_le : ‖su3DerivK U X‖ ≤ ‖X‖ := by
    have hsq : ‖su3DerivK U X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
      nlinarith [sq_nonneg ‖su3DerivEtl U X‖, sq_nonneg ((X * su3Mat U).trace.re / 3),
        sq_nonneg ((X * su3Mat U).trace.im / 3)]
    nlinarith [norm_nonneg (su3DerivK U X), norm_nonneg X]
  refine ⟨hK_le, ?_⟩
  -- 3-line Pythagorean Cauchy–Schwarz proof of `‖d_X Φ_R‖² ≤ (403/900) ‖X‖²`!
  set a : ℝ := (7 / 15 : ℝ) * su3X U - 3 / 10
  set b : ℝ := (2 / 15 : ℝ) * su3Y U
  set xr : ℝ := (X * su3Mat U).trace.re / 3
  set yi : ℝ := (X * su3Mat U).trace.im / 3
  have htri : ‖su3DerivPhiR U X‖ ≤
      |a| * ‖su3DerivK U X‖ + |b| * ‖su3DerivEtl U X‖ +
      (7 / 15 : ℝ) * |xr| * ‖su3K U‖ + (2 / 15 : ℝ) * |yi| * ‖su3Etl U‖ := by
    unfold su3DerivPhiR
    have h1 := norm_add_le
      (((a : ℂ) • su3DerivK U X + (b : ℂ) • su3DerivEtl U X) + (((7 / 15 : ℝ) * xr : ℝ) : ℂ) • su3K U)
      ((((2 / 15 : ℝ) * yi : ℝ) : ℂ) • su3Etl U)
    have h2 := norm_add_le
      ((a : ℂ) • su3DerivK U X + (b : ℂ) • su3DerivEtl U X)
      ((((7 / 15 : ℝ) * xr : ℝ) : ℂ) • su3K U)
    have h3 := norm_add_le ((a : ℂ) • su3DerivK U X) ((b : ℂ) • su3DerivEtl U X)
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (show (0 : ℝ) < 7 / 15 by norm_num),
      abs_of_pos (show (0 : ℝ) < 2 / 15 by norm_num)] at h1 h2 h3
    linarith
  have hKE_norm : ‖su3K U‖ ^ 2 + ‖su3Etl U‖ ^ 2 = 3 * (1 - su3X U ^ 2 - su3Y U ^ 2) := by
    rw [← hermitian_sq_trace_re_eq_norm_sq (su3K_star U),
      ← hermitian_sq_trace_re_eq_norm_sq (su3Etl_star U)]
    obtain ⟨hK, hE, _⟩ := su3_channel_traces_exact U
    linarith
  -- Cauchy–Schwarz on 4 terms `(u_1 v_1 + u_2 v_2 + u_3 v_3 + u_4 v_4)^2 ≤ (∑ u_i^2)(∑ v_i^2)`!
  have hcs4 : (|a| * ‖su3DerivK U X‖ + |b| * ‖su3DerivEtl U X‖ +
      ((7 / 15 : ℝ) * ‖su3K U‖ / Real.sqrt 3) * (Real.sqrt 3 * |xr|) +
      ((2 / 15 : ℝ) * ‖su3Etl U‖ / Real.sqrt 3) * (Real.sqrt 3 * |yi|)) ^ 2 ≤
      (a ^ 2 + b ^ 2 + (7 / 15 : ℝ) ^ 2 * ‖su3K U‖ ^ 2 / 3 + (2 / 15 : ℝ) ^ 2 * ‖su3Etl U‖ ^ 2 / 3) *
      (‖su3DerivK U X‖ ^ 2 + ‖su3DerivEtl U X‖ ^ 2 + 3 * xr ^ 2 + 3 * yi ^ 2) := by
    set u1 := |a|; set u2 := |b|
    set u3 := (7 / 15 : ℝ) * ‖su3K U‖ / Real.sqrt 3
    set u4 := (2 / 15 : ℝ) * ‖su3Etl U‖ / Real.sqrt 3
    set v1 := ‖su3DerivK U X‖; set v2 := ‖su3DerivEtl U X‖
    set v3 := Real.sqrt 3 * |xr|; set v4 := Real.sqrt 3 * |yi|
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hu1 : u1 ^ 2 = a ^ 2 := sq_abs a
    have hu2 : u2 ^ 2 = b ^ 2 := sq_abs b
    have hu3 : u3 ^ 2 = (7 / 15 : ℝ) ^ 2 * ‖su3K U‖ ^ 2 / 3 := by
      dsimp only [u3]; rw [div_pow, mul_pow, hsq3]
    have hu4 : u4 ^ 2 = (2 / 15 : ℝ) ^ 2 * ‖su3Etl U‖ ^ 2 / 3 := by
      dsimp only [u4]; rw [div_pow, mul_pow, hsq3]
    have hv3 : v3 ^ 2 = 3 * xr ^ 2 := by dsimp only [v3]; rw [mul_pow, hsq3, sq_abs]
    have hv4 : v4 ^ 2 = 3 * yi ^ 2 := by dsimp only [v4]; rw [mul_pow, hsq3, sq_abs]
    rw [← hu1, ← hu2, ← hu3, ← hu4, ← hv3, ← hv4]
    nlinarith [sq_nonneg (u1 * v2 - u2 * v1), sq_nonneg (u1 * v3 - u3 * v1),
      sq_nonneg (u1 * v4 - u4 * v1), sq_nonneg (u2 * v3 - u3 * v2),
      sq_nonneg (u2 * v4 - u4 * v2), sq_nonneg (u3 * v4 - u4 * v3)]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsimp3 : ((7 / 15 : ℝ) * ‖su3K U‖ / Real.sqrt 3) * (Real.sqrt 3 * |xr|) =
      (7 / 15 : ℝ) * |xr| * ‖su3K U‖ := by field_simp [hsqrt3_pos.ne']
  have hsimp4 : ((2 / 15 : ℝ) * ‖su3Etl U‖ / Real.sqrt 3) * (Real.sqrt 3 * |yi|) =
      (2 / 15 : ℝ) * |yi| * ‖su3Etl U‖ := by field_simp [hsqrt3_pos.ne']
  rw [hsimp3, hsimp4, hpyth] at hcs4
  have hcoef_le : a ^ 2 + b ^ 2 + (7 / 15 : ℝ) ^ 2 * ‖su3K U‖ ^ 2 / 3 +
      (2 / 15 : ℝ) ^ 2 * ‖su3Etl U‖ ^ 2 / 3 ≤ (403 / 900 : ℝ) := by
    have hstep1 : (7 / 15 : ℝ) ^ 2 * ‖su3K U‖ ^ 2 / 3 + (2 / 15 : ℝ) ^ 2 * ‖su3Etl U‖ ^ 2 / 3 ≤
        (7 / 15 : ℝ) ^ 2 * (1 - su3X U ^ 2 - su3Y U ^ 2) := by
      have h1 : (2 / 15 : ℝ) ^ 2 ≤ (7 / 15 : ℝ) ^ 2 := by norm_num
      nlinarith [sq_nonneg ‖su3Etl U‖]
    have hhalf := (su3_pointwise_deltoid_and_three_quarter_sos U).2.1
    have hcancel : a ^ 2 + b ^ 2 + (7 / 15 : ℝ) ^ 2 * (1 - su3X U ^ 2 - su3Y U ^ 2) =
        (277 - 252 * su3X U - 180 * su3Y U ^ 2) / 900 := by
      dsimp only [a, b]; ring
    linarith [sq_nonneg (su3Y U)]
  have hsq_tri : ‖su3DerivPhiR U X‖ ^ 2 ≤
      (|a| * ‖su3DerivK U X‖ + |b| * ‖su3DerivEtl U X‖ +
        (7 / 15 : ℝ) * |xr| * ‖su3K U‖ + (2 / 15 : ℝ) * |yi| * ‖su3Etl U‖) ^ 2 := by
    nlinarith [norm_nonneg (su3DerivPhiR U X)]
  calc ‖su3DerivPhiR U X‖ ^ 2
      ≤ (a ^ 2 + b ^ 2 + (7 / 15 : ℝ) ^ 2 * ‖su3K U‖ ^ 2 / 3 +
          (2 / 15 : ℝ) ^ 2 * ‖su3Etl U‖ ^ 2 / 3) * ‖X‖ ^ 2 := le_trans hsq_tri hcs4
    _ ≤ (403 / 900 : ℝ) * ‖X‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg ‖X‖)

/-- **Theorem 1.5 (Exact Self-Force Residual `r_2(x, y) = (1/3) ‖d_{i K_U} K(U)‖² ≤ 17/100` on `G3`):**
Proves BOTH the exact matrix identity `(su3DerivK U (i K_U)) = (-K + 3 x K + y E_tl) / 2` with
`(1/3) Re Tr((d_{i K} K)²) = su3R2Poly (su3X U) (su3Y U)` AND the universal sharp ceiling `≤ 17/100`
via exact positive Bernstein polynomials + `(5 x - 4)²` factorization on the Steiner deltoid. -/
theorem su3_r2_eq_self_force_sq_and_le_17_100 (U : G3) :
    su3DerivK U (Complex.I • su3K U) =
      (1 / 2 : ℂ) • (-su3K U + ((3 * su3X U : ℝ) : ℂ) • su3K U + ((su3Y U : ℝ) : ℂ) • su3Etl U) ∧
    (su3DerivK U (Complex.I • su3K U) * su3DerivK U (Complex.I • su3K U)).trace.re / 3 =
      su3R2Poly (su3X U) (su3Y U) ∧
    su3R2Poly (su3X U) (su3Y U) ≤ (17 / 100 : ℝ) := by
  -- Step 1: Exact Cayley–Hamilton identity `su3DerivK U (i K_U) = (1/2)(-K + 3x K + y E_tl)`!
  have hmat : su3DerivK U (Complex.I • su3K U) =
      (1 / 2 : ℂ) • (-su3K U + ((3 * su3X U : ℝ) : ℂ) • su3K U + ((su3Y U : ℝ) : ℂ) • su3Etl U) := by
    have hKE_eq : su3K U * su3Etl U + su3Etl U * su3K U -
        ((2 * (2 * su3X U + 1) * su3Y U : ℝ) : ℂ) • (1 : M3) =
        -su3K U + ((su3X U : ℝ) : ℂ) • su3K U + ((su3Y U : ℝ) : ℂ) • su3Etl U := by
      -- Follows from `su3_four_channel_product_identities` (`(E_tl K + K E_tl)_0 = -K + x K + y E_tl`!)
      -- Actually prove directly from `U^2 - 3(x+iy) U + 3(x-iy) U^* - I_3 = 0` (`su3_unitary_diag`)!
      obtain ⟨Q, u, hu_norm, hdet, hdiag⟩ := su3_unitary_diag U
      have htr : (su3Mat U).trace = u 0 + u 1 + u 2 := by
        rw [hdiag, Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp Q.2, Matrix.one_mul,
          Matrix.trace_diagonal, Fin.sum_univ_three]
      have hx : su3X U = ((u 0).re + (u 1).re + (u 2).re) / 3 := by
        unfold su3X; rw [htr]; simp [Complex.add_re]
      have hy : su3Y U = ((u 0).im + (u 1).im + (u 2).im) / 3 := by
        unfold su3Y; rw [htr]; simp [Complex.add_im]
      have hstar : star (su3Mat U) = Q.1 * Matrix.diagonal (fun i => star (u i)) * star Q.1 := by
        rw [hdiag, star_mul, star_mul, star_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
        simp only [Matrix.mul_assoc]; rfl
      have hQ1 : (1 : M3) = Q.1 * (1 : M3) * star Q.1 := by
        rw [Matrix.mul_one, Matrix.mem_unitaryGroup_iff.mp Q.2]
      have hK_d : su3K U = Q.1 * Matrix.diagonal (fun i => (((u i).im - su3Y U : ℝ) : ℂ)) * star Q.1 := by
        unfold su3K; rw [hstar, hdiag]; conv_lhs => rw [hQ1]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul,
          ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
            Matrix.one_apply_eq, smul_eq_mul, Complex.star_def, Complex.sub_conj]
          push_cast; linear_combination -((u i).im : ℂ) * Complex.I_sq
        · simp [hij, Matrix.diagonal_apply_ne, Matrix.one_apply_ne]
      have hE_d : su3Etl U = Q.1 * Matrix.diagonal (fun i => (((u i).re - su3X U : ℝ) : ℂ)) * star Q.1 := by
        unfold su3Etl; rw [hstar, hdiag]; conv_lhs => rw [hQ1]
        rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.smul_mul, ← Matrix.mul_smul,
          ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
            Matrix.diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul, Complex.star_def, Complex.add_conj]
          push_cast; ring
        · simp [hij, Matrix.diagonal_apply_ne, Matrix.one_apply_ne]
      have hconj_mul (d₁ d₂ : Fin 3 → ℂ) :
          (Q.1 * Matrix.diagonal d₁ * star Q.1) * (Q.1 * Matrix.diagonal d₂ * star Q.1) =
          Q.1 * Matrix.diagonal (fun i => d₁ i * d₂ i) * star Q.1 := by
        calc _ = Q.1 * Matrix.diagonal d₁ * ((star Q.1 * Q.1) * Matrix.diagonal d₂) * star Q.1 := by
                simp only [Matrix.mul_assoc]
          _ = Q.1 * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * star Q.1 := by
                rw [Matrix.mem_unitaryGroup_iff'.mp Q.2, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [Matrix.diagonal_mul_diagonal]
      -- Each eigenvalue `u i` satisfies `u_i² - 3(x + iy) u_i + 3(x - iy) conj(u_i) - 1 = 0`!
      have heig_ch (i : Fin 3) :
          u i ^ 2 - (u 0 + u 1 + u 2) * u i +
            (starRingEnd ℂ (u 0) + starRingEnd ℂ (u 1) + starRingEnd ℂ (u 2)) - starRingEnd ℂ (u i) = 0 := by
        have hinv (k : Fin 3) : u k * starRingEnd ℂ (u k) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm k]; norm_num
        have hsym : u 0 * u 1 + u 1 * u 2 + u 2 * u 0 =
            starRingEnd ℂ (u 0) + starRingEnd ℂ (u 1) + starRingEnd ℂ (u 2) := by
          have h0 : u 1 * u 2 = starRingEnd ℂ (u 0) := by
            calc u 1 * u 2 = (u 0 * u 1 * u 2) * starRingEnd ℂ (u 0) := by
                    linear_combination -(u 1 * u 2) * hinv 0
              _ = starRingEnd ℂ (u 0) := by rw [hdet, one_mul]
          have h1 : u 2 * u 0 = starRingEnd ℂ (u 1) := by
            calc u 2 * u 0 = (u 0 * u 1 * u 2) * starRingEnd ℂ (u 1) := by
                    linear_combination -(u 2 * u 0) * hinv 1
              _ = starRingEnd ℂ (u 1) := by rw [hdet, one_mul]
          have h2 : u 0 * u 1 = starRingEnd ℂ (u 2) := by
            calc u 0 * u 1 = (u 0 * u 1 * u 2) * starRingEnd ℂ (u 2) := by
                    linear_combination -(u 0 * u 1) * hinv 2
              _ = starRingEnd ℂ (u 2) := by rw [hdet, one_mul]
          rw [h0, h1, h2]; ring
        have hfac : (u i - u 0) * (u i - u 1) * (u i - u 2) = 0 := by
          fin_cases i <;> simp
        have hch : u i ^ 3 - (u 0 + u 1 + u 2) * u i ^ 2 +
            (u 0 * u 1 + u 1 * u 2 + u 2 * u 0) * u i - 1 = 0 := by
          linear_combination hfac + hdet
        rw [hsym] at hch
        calc u i ^ 2 - (u 0 + u 1 + u 2) * u i +
              (starRingEnd ℂ (u 0) + starRingEnd ℂ (u 1) + starRingEnd ℂ (u 2)) - starRingEnd ℂ (u i)
            = (u i ^ 3 - (u 0 + u 1 + u 2) * u i ^ 2 +
                (starRingEnd ℂ (u 0) + starRingEnd ℂ (u 1) + starRingEnd ℂ (u 2)) * u i - 1) *
                starRingEnd ℂ (u i) := by
              linear_combination -(u i ^ 2 - (u 0 + u 1 + u 2) * u i +
                (starRingEnd ℂ (u 0) + starRingEnd ℂ (u 1) + starRingEnd ℂ (u 2))) * hinv i
          _ = 0 := by rw [hch, zero_mul]
      have hconj_smul (c : ℂ) (D : M3) : c • (Q.1 * D * star Q.1) = Q.1 * (c • D) * star Q.1 := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      have hconj_add (D₁ D₂ : M3) : Q.1 * D₁ * star Q.1 + Q.1 * D₂ * star Q.1 = Q.1 * (D₁ + D₂) * star Q.1 := by
        rw [← Matrix.add_mul, ← Matrix.mul_add]
      have hconj_sub (D₁ D₂ : M3) : Q.1 * D₁ * star Q.1 - Q.1 * D₂ * star Q.1 = Q.1 * (D₁ - D₂) * star Q.1 := by
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      have hconj_neg (D : M3) : -(Q.1 * D * star Q.1) = Q.1 * (-D) * star Q.1 := by
        rw [← Matrix.neg_mul, ← Matrix.mul_neg]
      rw [hK_d, hE_d, hconj_mul, hconj_mul]
      conv_lhs => rw [hQ1]
      simp only [hconj_smul, hconj_add, hconj_sub, hconj_neg]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        have him := congrArg Complex.im (heig_ch i)
        simp only [sq, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.conj_im, Complex.add_re,
          Complex.zero_im] at him
        apply Complex.ext
        · simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          rw [hx, hy]; linarith
        · simp
      · simp [hij, Matrix.diagonal_apply_ne, Matrix.one_apply_ne]
    -- Now expand `su3DerivK U (i K_U)` directly using `su3_four_channel_decomp`!
    have htr_iKU : ((Complex.I • su3K U) * su3Mat U).trace.im / 3 = (2 * su3X U + 1) * su3Y U := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_add]
      have hdecomp := su3_four_channel_decomp U
      rw [hdecomp]
      simp only [mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
        su3K_trace, smul_zero, add_zero]
      simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub]
      have hK_im : (su3K U * su3K U).trace.im = 0 := by
        have h1 : star (su3K U * su3K U) = su3K U * su3K U := by rw [star_mul, su3K_star]
        have h2 : (Matrix.conjTranspose (su3K U * su3K U)).trace = star (su3K U * su3K U).trace :=
          Matrix.trace_conjTranspose _
        rw [← Matrix.star_eq_conjTranspose, h1] at h2
        have h3 := congrArg Complex.im h2
        simp only [Complex.star_def, Complex.conj_im] at h3; linarith
      rw [hK_im, neg_zero, add_zero, Matrix.trace_mul_comm (su3K U) (su3Etl U)]
      exact (su3_channel_traces_exact U).2.2
    unfold su3DerivK
    rw [htr_iKU]
    have hterm : (-(1 / 2 : ℂ) * Complex.I) • ((Complex.I • su3K U) * su3Mat U + star (su3Mat U) * (Complex.I • su3K U)) =
        (1 / 2 : ℂ) • (su3K U * su3Mat U + star (su3Mat U) * su3K U) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_smul]
      congr 1; linear_combination -(1 / 2 : ℂ) * Complex.I_sq
    rw [hterm]
    have hdecomp := su3_four_channel_decomp U
    have hstar_decomp : star (su3Mat U) =
        (su3Etl U + (su3X U : ℂ) • (1 : M3)) - Complex.I • (su3K U + (su3Y U : ℂ) • (1 : M3)) := by
      rw [hdecomp, star_add, star_add, su3Etl_star, star_smul, star_one, star_smul, star_add,
        su3K_star, star_smul, star_one]
      ext i j; simp; ring
    have hsum_U : su3K U * su3Mat U + star (su3Mat U) * su3K U =
        (su3K U * su3Etl U + su3Etl U * su3K U) + ((2 * su3X U : ℝ) : ℂ) • su3K U := by
      set P : M3 := su3Etl U + (su3X U : ℂ) • (1 : M3)
      set Q : M3 := su3K U + (su3Y U : ℂ) • (1 : M3)
      have hKQ : su3K U * Q = Q * su3K U := by
        dsimp only [Q]; rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      rw [hstar_decomp, hdecomp]
      change su3K U * (P + Complex.I • Q) + (P - Complex.I • Q) * su3K U = _
      rw [mul_add, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hKQ]
      have hcancel : su3K U * P + Complex.I • (Q * su3K U) + (P * su3K U - Complex.I • (Q * su3K U)) =
          su3K U * P + P * su3K U := by abel
      rw [hcancel]
      dsimp only [P]
      rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [hsum_U]
    ext i j
    have h1 := congrFun (congrFun hKE_eq i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at h1 ⊢
    push_cast at h1 ⊢
    linear_combination (1 / 2 : ℂ) * h1
  -- Step 2: Trace of square = `su3R2Poly (su3X U) (su3Y U)`!
  have htr_r2 : (su3DerivK U (Complex.I • su3K U) * su3DerivK U (Complex.I • su3K U)).trace.re / 3 =
      su3R2Poly (su3X U) (su3Y U) := by
    rw [hmat]
    set a : ℝ := 3 * su3X U - 1
    set b : ℝ := su3Y U
    have hrew : (1 / 2 : ℂ) • (-su3K U + ((3 * su3X U : ℝ) : ℂ) • su3K U + ((su3Y U : ℝ) : ℂ) • su3Etl U) =
        ((a / 2 : ℝ) : ℂ) • su3K U + ((b / 2 : ℝ) : ℂ) • su3Etl U := by
      ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, a, b]
      push_cast; ring
    rw [hrew, add_mul, mul_add, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, smul_smul, smul_smul, smul_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_mul_comm (su3K U) (su3Etl U)]
    obtain ⟨hK, hE, hEK⟩ := su3_channel_traces_exact U
    simp only [smul_eq_mul, ← Complex.ofReal_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    unfold su3R2Poly
    have hK' : (su3K U * su3K U).trace.re = 3 * ((1 + 2 * su3X U - 3 * su3X U ^ 2 + su3Y U ^ 2) / 2) := by linarith
    have hE' : (su3Etl U * su3Etl U).trace.re = 3 * (((1 - su3X U) ^ 2 - 3 * su3Y U ^ 2) / 2) := by linarith
    have hEK' : (su3Etl U * su3K U).trace.re = 3 * ((2 * su3X U + 1) * su3Y U) := by linarith
    rw [hK', hE', hEK']; dsimp only [a, b]; ring
  refine ⟨hmat, htr_r2, ?_⟩
  -- Step 3: Exact algebraic proof of `su3R2Poly x y ≤ 17 / 100` on the Steiner deltoid!
  obtain ⟨h1mx, hhalf, _, _, _, hD4⟩ := su3_pointwise_deltoid_and_three_quarter_sos U
  set x : ℝ := su3X U
  set u : ℝ := su3Y U ^ 2
  have hu : 0 ≤ u := sq_nonneg (su3Y U)
  have hP_eq : 8 * (17 / 100 - su3R2Poly x (su3Y U)) - x ^ 2 * steinerD4 x (su3Y U) =
      (3 + 3 * x ^ 2) * u ^ 2 + (2 + 4 * x - 28 * x ^ 2 + 24 * x ^ 3 + 6 * x ^ 4) * u +
      (9 / 25 + 4 * x + 5 * x ^ 2 - 36 * x ^ 3 + 33 * x ^ 4 - 8 * x ^ 5 + 3 * x ^ 6) := by
    unfold su3R2Poly steinerD4; dsimp only [x, u]; ring
  have hP_nn : 0 ≤ 8 * (17 / 100 - su3R2Poly x (su3Y U)) - x ^ 2 * steinerD4 x (su3Y U) := by
    rw [hP_eq]
    set A : ℝ := 3 + 3 * x ^ 2
    set B : ℝ := 2 + 4 * x - 28 * x ^ 2 + 24 * x ^ 3 + 6 * x ^ 4
    set C : ℝ := 9 / 25 + 4 * x + 5 * x ^ 2 - 36 * x ^ 3 + 33 * x ^ 4 - 8 * x ^ 5 + 3 * x ^ 6
    by_cases h1 : 0 ≤ x
    · have hB_nn : 0 ≤ B := by
        have hid : B = 2 * (1 - 2 * x) ^ 2 +
            6 * x * (x * (x - 1 / 2) ^ 2 + 5 * (x - 5 / 8) ^ 2 + 3 / 64) := by dsimp only [B]; ring
        rw [hid]
        have hinner : 0 ≤ x * (x - 1 / 2) ^ 2 + 5 * (x - 5 / 8) ^ 2 + 3 / 64 := by positivity
        nlinarith [sq_nonneg (1 - 2 * x), mul_nonneg h1 hinner]
      have hC_nn : 0 ≤ C := by
        have hid : 25 * C = (5 * x - 4) ^ 2 *
            (3 * x ^ 2 * (x - 8 / 15) ^ 2 + (1883 / 75) * x ^ 2 + (948 / 125) * x + 13 / 25) +
            (17 / 125) * (5 - 4 * x) := by dsimp only [C]; ring
        have hq : 0 ≤ 3 * x ^ 2 * (x - 8 / 15) ^ 2 + (1883 / 75) * x ^ 2 + (948 / 125) * x + 13 / 25 := by positivity
        have hr : 0 ≤ 5 - 4 * x := by linarith
        nlinarith [sq_nonneg (5 * x - 4), mul_nonneg (sq_nonneg (5 * x - 4)) hq]
      nlinarith [sq_nonneg u, mul_nonneg hB_nn hu, sq_nonneg x]
    · push Not at h1
      by_cases h2 : -(1 / 6 : ℝ) ≤ x
      · have hs1 : 0 ≤ x - (-1 / 6 : ℝ) := by linarith
        have hs2 : 0 ≤ (0 : ℝ) - x := by linarith
        have hB_nn : 0 ≤ B := by
          have hid : B = (582 : ℝ) * (x - (-1 / 6)) ^ 0 * (0 - x) ^ 4 +
              5616 * (x - (-1 / 6)) ^ 1 * (0 - x) ^ 3 + 11952 * (x - (-1 / 6)) ^ 2 * (0 - x) ^ 2 +
              9504 * (x - (-1 / 6)) ^ 3 * (0 - x) ^ 1 + 2592 * (x - (-1 / 6)) ^ 4 * (0 - x) ^ 0 := by
            dsimp only [B]; ring
          rw [hid]; positivity
        have hC_nn : 0 ≤ C := by
          by_cases h3 : -(1 / 12 : ℝ) ≤ x
          · have ht1 : 0 ≤ x - (-1 / 12 : ℝ) := by linarith
            have hid : C = (6259131 / 25 : ℝ) * (x - (-1 / 12)) ^ 0 * (0 - x) ^ 6 +
                (52100736 / 25) * (x - (-1 / 12)) ^ 1 * (0 - x) ^ 5 +
                (34922448 / 5) * (x - (-1 / 12)) ^ 2 * (0 - x) ^ 4 +
                (60113664 / 5) * (x - (-1 / 12)) ^ 3 * (0 - x) ^ 3 +
                (56256768 / 5) * (x - (-1 / 12)) ^ 4 * (0 - x) ^ 2 +
                (136359936 / 25) * (x - (-1 / 12)) ^ 5 * (0 - x) ^ 1 +
                (26873856 / 25) * (x - (-1 / 12)) ^ 6 * (0 - x) ^ 0 := by dsimp only [C]; ring
            rw [hid]; positivity
          · push Not at h3
            have ht2 : 0 ≤ (-1 / 12 : ℝ) - x := by linarith
            have hid : C = (1899456 / 25 : ℝ) * (x - (-1 / 6)) ^ 0 * ((-1 / 12) - x) ^ 6 +
                (3241536 / 25) * (x - (-1 / 6)) ^ 1 * ((-1 / 12) - x) ^ 5 +
                (540048 / 5) * (x - (-1 / 6)) ^ 2 * ((-1 / 12) - x) ^ 4 +
                (2752224 / 5) * (x - (-1 / 6)) ^ 3 * ((-1 / 12) - x) ^ 3 +
                (5830548 / 5) * (x - (-1 / 6)) ^ 4 * ((-1 / 12) - x) ^ 2 +
                (23008836 / 25) * (x - (-1 / 6)) ^ 5 * ((-1 / 12) - x) ^ 1 +
                (6259131 / 25) * (x - (-1 / 6)) ^ 6 * ((-1 / 12) - x) ^ 0 := by dsimp only [C]; ring
            rw [hid]; positivity
        nlinarith [sq_nonneg u, mul_nonneg hB_nn hu, sq_nonneg x]
      · push Not at h2
        have hs1 : 0 ≤ x - (-1 / 2 : ℝ) := by linarith
        have hs2 : 0 ≤ (-1 / 6 : ℝ) - x := by linarith
        have hD_nn : 0 ≤ 4 * A * C - B ^ 2 := by
          have hid : 4 * A * C - B ^ 2 =
              (144342 / 5 : ℝ) * (x - (-1 / 2)) ^ 0 * ((-1 / 6) - x) ^ 8 +
              (11989134 / 25) * (x - (-1 / 2)) ^ 1 * ((-1 / 6) - x) ^ 7 +
              (9828378 / 5) * (x - (-1 / 2)) ^ 2 * ((-1 / 6) - x) ^ 6 +
              (92194686 / 25) * (x - (-1 / 2)) ^ 3 * ((-1 / 6) - x) ^ 5 +
              (18563094 / 5) * (x - (-1 / 2)) ^ 4 * ((-1 / 6) - x) ^ 4 +
              (10343538 / 5) * (x - (-1 / 2)) ^ 5 * ((-1 / 6) - x) ^ 3 +
              (14988294 / 25) * (x - (-1 / 2)) ^ 6 * ((-1 / 6) - x) ^ 2 +
              71370 * (x - (-1 / 2)) ^ 7 * ((-1 / 6) - x) ^ 1 +
              (18396 / 25) * (x - (-1 / 2)) ^ 8 * ((-1 / 6) - x) ^ 0 := by
            dsimp only [A, B, C]; ring
          rw [hid]; positivity
        have hA_pos : 0 < A := by dsimp only [A]; positivity
        have hsq : 4 * A * (A * u ^ 2 + B * u + C) = (2 * A * u + B) ^ 2 + (4 * A * C - B ^ 2) := by ring
        have h4_nn : 0 ≤ 4 * A * (A * u ^ 2 + B * u + C) := by
          rw [hsq]; exact add_nonneg (sq_nonneg _) hD_nn
        exact nonneg_of_mul_nonneg_right h4_nn (by linarith)
  nlinarith [mul_nonneg (sq_nonneg x) hD4]

/-- **Theorem 1.6 (Exact Degree-4 SOS Adjoint Character Gradient Ceiling `(1/2) ∑_a (D_{E_a} χ₈)² ≤ 25/2` on `G3`):**
Proves directly on Mathlib `G3` that `χ₈(U) = 9(x² + y²) - 1` has exact gradient energy
`(1/2) ∑_{a : Fin 8} (D_{E_a} χ₈(U))² = 27 (r² + 2 Re(u³) - 3 r⁴) ≤ 25/2` via the exact
2-square positive-definite SOS identity `197568(162 r⁴ - 108 r³ - 54 r² + 25) = 8064(63 r² - 21 r - 18)² + (2016 r - 1512)² + 40320`. -/
theorem su3_grad_chi8_sq_le_25_halves (U : G3) :
    let dChi8 (a : Fin 8) : ℝ :=
      6 * (su3X U * (gellMannE a * su3Mat U).trace.re + su3Y U * (gellMannE a * su3Mat U).trace.im)
    (1 / 2 : ℝ) * ∑ a : Fin 8, (dChi8 a) ^ 2 =
      27 * ((su3X U ^ 2 + su3Y U ^ 2) + 2 * (su3X U ^ 3 - 3 * su3X U * su3Y U ^ 2) -
        3 * (su3X U ^ 2 + su3Y U ^ 2) ^ 2) ∧
    (1 / 2 : ℝ) * ∑ a : Fin 8, (dChi8 a) ^ 2 ≤ (25 / 2 : ℝ) := by
  intro dChi8
  set x : ℝ := su3X U
  set y : ℝ := su3Y U
  have hsum : (1 / 2 : ℝ) * ∑ a : Fin 8, (dChi8 a) ^ 2 =
      27 * ((x ^ 2 + y ^ 2) + 2 * (x ^ 3 - 3 * x * y ^ 2) - 3 * (x ^ 2 + y ^ 2) ^ 2) := by
    let H : M3 := (x : ℂ) • su3K U - (y : ℂ) • su3Etl U
    have hH_star : star H = H := by
      dsimp only [H]; rw [star_sub, star_smul, star_smul, su3K_star, su3Etl_star]
      simp
    have hH_tr : H.trace = 0 := by
      dsimp only [H]; rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, su3K_trace, su3Etl_trace]; simp
    have hiH_mem : Complex.I • H ∈ su3LieAlgebra := by
      refine ⟨?_, ?_⟩
      · rw [star_smul, hH_star]; simp
      · rw [Matrix.trace_smul, hH_tr, smul_zero]
    have hd_neg (a : Fin 8) : dChi8 a = -6 * ((star (gellMannE a) * (Complex.I • H)).trace.re) := by
      have hEa_st : star (gellMannE a) = -gellMannE a := (gellMannE_mem_su3 a).1
      have hEa_tr : (gellMannE a).trace = 0 := (gellMannE_mem_su3 a).2
      have hdecomp := su3_four_channel_decomp U
      have hK_re : (gellMannE a * su3K U).trace.re = 0 := by
        have h1 : star (gellMannE a * su3K U) = -(su3K U * gellMannE a) := by
          rw [star_mul, hEa_st, su3K_star, mul_neg]
        have h2 : (Matrix.conjTranspose (gellMannE a * su3K U)).trace = star (gellMannE a * su3K U).trace :=
          Matrix.trace_conjTranspose _
        rw [← Matrix.star_eq_conjTranspose, h1, Matrix.trace_neg, Matrix.trace_mul_comm] at h2
        have h3 := congrArg Complex.re h2
        simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h3; linarith
      have hE_re : (gellMannE a * su3Etl U).trace.re = 0 := by
        have h1 : star (gellMannE a * su3Etl U) = -(su3Etl U * gellMannE a) := by
          rw [star_mul, hEa_st, su3Etl_star, mul_neg]
        have h2 : (Matrix.conjTranspose (gellMannE a * su3Etl U)).trace = star (gellMannE a * su3Etl U).trace :=
          Matrix.trace_conjTranspose _
        rw [← Matrix.star_eq_conjTranspose, h1, Matrix.trace_neg, Matrix.trace_mul_comm] at h2
        have h3 := congrArg Complex.re h2
        simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h3; linarith
      have hU_tr : (gellMannE a * su3Mat U).trace =
          (gellMannE a * su3Etl U).trace + Complex.I * (gellMannE a * su3K U).trace := by
        rw [hdecomp]
        simp only [smul_add, mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
          hEa_tr, smul_eq_mul, mul_zero, add_zero]
      have hUre : (gellMannE a * su3Mat U).trace.re = -(gellMannE a * su3K U).trace.im := by
        rw [hU_tr]; simp [hE_re]
      have hUim : (gellMannE a * su3Mat U).trace.im = (gellMannE a * su3Etl U).trace.im := by
        rw [hU_tr]; simp [hK_re]
      dsimp only [dChi8]
      rw [hUre, hUim, hEa_st, Matrix.neg_mul, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul]
      dsimp only [H]
      rw [mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul]
      simp only [smul_eq_mul, Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hK_re, hE_re]
      ring
    have hparseval : ∑ a : Fin 8, ((star (gellMannE a) * (Complex.I • H)).trace.re) ^ 2 = (H * H).trace.re := by
      have hst := gellMannE_sum_trace_mul_sq (Complex.I • H) (Complex.I • H)
      have hsq_eq (a : Fin 8) : ((star (gellMannE a) * (Complex.I • H)).trace.re) ^ 2 =
          ((gellMannE a * (Complex.I • H)).trace * (gellMannE a * (Complex.I • H)).trace).re := by
        have hEa_st : star (gellMannE a) = -gellMannE a := (gellMannE_mem_su3 a).1
        have hre_z : ((gellMannE a * (Complex.I • H)).trace).im = 0 := by
          have h1 : star (gellMannE a * (Complex.I • H)) = (Complex.I • H) * gellMannE a := by
            rw [star_mul, hEa_st, hiH_mem.1, neg_mul_neg]
          have h2 : (Matrix.conjTranspose (gellMannE a * (Complex.I • H))).trace =
              star (gellMannE a * (Complex.I • H)).trace := Matrix.trace_conjTranspose _
          rw [← Matrix.star_eq_conjTranspose, h1, Matrix.trace_mul_comm] at h2
          have h3 := congrArg Complex.im h2
          simp only [Complex.star_def, Complex.conj_im] at h3; linarith
        rw [hEa_st, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, sq, Complex.mul_re, hre_z]
        ring
      have hre_tot := congrArg Complex.re hst
      rw [Complex.re_sum] at hre_tot
      have hsum_sq : ∑ a : Fin 8, ((star (gellMannE a) * (Complex.I • H)).trace.re) ^ 2 =
          ∑ a : Fin 8, ((gellMannE a * (Complex.I • H)).trace * (gellMannE a * (Complex.I • H)).trace).re :=
        Finset.sum_congr rfl fun a _ => hsq_eq a
      rw [hsum_sq, hre_tot, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
        neg_one_smul, Matrix.trace_neg, neg_neg, Matrix.trace_smul, hH_tr]
      simp
    have hH2 : (H * H).trace.re =
        (3 / 2 : ℝ) * ((x ^ 2 + y ^ 2) + 2 * (x ^ 3 - 3 * x * y ^ 2) - 3 * (x ^ 2 + y ^ 2) ^ 2) := by
      dsimp only [H]
      rw [sub_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, smul_smul, smul_smul, smul_smul, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_mul_comm (su3K U) (su3Etl U)]
      obtain ⟨hK, hE, hEK⟩ := su3_channel_traces_exact U
      simp only [smul_eq_mul, ← Complex.ofReal_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]
      have hK' : (su3K U * su3K U).trace.re = 3 * ((1 + 2 * x - 3 * x ^ 2 + y ^ 2) / 2) := by linarith
      have hE' : (su3Etl U * su3Etl U).trace.re = 3 * (((1 - x) ^ 2 - 3 * y ^ 2) / 2) := by linarith
      have hEK' : (su3Etl U * su3K U).trace.re = 3 * ((2 * x + 1) * y) := by linarith
      rw [hK', hE', hEK']; ring
    have hsq_sum : ∑ a : Fin 8, (dChi8 a) ^ 2 = 36 * (H * H).trace.re := by
      rw [← hparseval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hd_neg a]; ring
    rw [hsq_sum, hH2]; ring
  refine ⟨hsum, ?_⟩
  rw [hsum]
  set r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hre_u3 : x ^ 3 - 3 * x * y ^ 2 ≤ r ^ 3 := by
    have h1 : (x ^ 3 - 3 * x * y ^ 2) ^ 2 ≤ (r ^ 3) ^ 2 := by
      have hid : (x ^ 3 - 3 * x * y ^ 2) ^ 2 + (3 * x ^ 2 * y - y ^ 3) ^ 2 = (x ^ 2 + y ^ 2) ^ 3 := by ring
      have hr6 : (r ^ 3) ^ 2 = (x ^ 2 + y ^ 2) ^ 3 := by
        calc (r ^ 3) ^ 2 = (r ^ 2) ^ 3 := by ring
          _ = (x ^ 2 + y ^ 2) ^ 3 := by rw [hr2]
      rw [hr6]; nlinarith [sq_nonneg (3 * x ^ 2 * y - y ^ 3)]
    nlinarith [pow_nonneg hr_nn 3]
  have hsos : 0 ≤ 162 * r ^ 4 - 108 * r ^ 3 - 54 * r ^ 2 + 25 := by
    have hid : 197568 * (162 * r ^ 4 - 108 * r ^ 3 - 54 * r ^ 2 + 25) =
        8064 * (63 * r ^ 2 - 21 * r - 18) ^ 2 + (2016 * r - 1512) ^ 2 + 40320 := by ring
    nlinarith [sq_nonneg (63 * r ^ 2 - 21 * r - 18), sq_nonneg (2016 * r - 1512)]
  have hr4 : (r ^ 2) ^ 2 = r ^ 4 := by ring
  rw [← hr2, hr4]
  linarith

/-! ### 1C. Exact `SU(3)` Adjoint-Channel Operator `su3MatrixSymE`, Casimir–Laplacian Preimages (`Φ_R, W_{k2}, W_{Ha2}, W_{Ha2,h}`) & Single-Link IBP -/

/-- Normalized imaginary trace `k_M(U) = (1/3) Im Tr(U M) = (1/3) Re Tr(K(U) M)` for Hermitian traceless `M`. -/
def su3Km (U : G3) (M : M3) : ℝ := (su3Mat U * M).trace.im / 3

/-- Normalized real trace `e_M(U) = (1/3) Re Tr(U M) = (1/3) Re Tr(E_tl(U) M)` for Hermitian traceless `M`. -/
def su3Em (U : G3) (M : M3) : ℝ := (su3Mat U * M).trace.re / 3

/-- Normalized quadratic real trace `reUM2(U, M) = (1/3) Re Tr((U M)²)`. -/
def su3ReUM2 (U : G3) (M : M3) : ℝ := ((su3Mat U * M) * (su3Mat U * M)).trace.re / 3

/-- Exact adjoint-force squared energy `H_a(U, M) = (1/2) m + (1/2) reUM2(U, M) - e_M(U)²`. -/
def su3Ha (U : G3) (M : M3) : ℝ :=
  (1 / 2 : ℝ) * ((M * M).trace.re / 3) + (1 / 2 : ℝ) * su3ReUM2 U M - (su3Em U M) ^ 2

/-- Left-action traceless Hermitian symmetrization `E_{U, M} = (U M + M U^*)/2 - e_M I_3`. -/
def su3MatrixSymE (U : G3) (M : M3) : M3 :=
  (1 / 2 : ℂ) • (su3Mat U * M + M * star (su3Mat U)) - ((su3Em U M : ℝ) : ℂ) • (1 : M3)

/-- Adjoint traceless Hermitian symmetrization `Ẽ_{U, M} = (M U + U^* M)/2 - e_M I_3`. -/
def su3MatrixSymEAdj (U : G3) (M : M3) : M3 :=
  (1 / 2 : ℂ) • (M * su3Mat U + star (su3Mat U) * M) - ((su3Em U M : ℝ) : ℂ) • (1 : M3)

/-- Exact Casimir–Laplacian preimage `W_{k2}` solving `-Δ W_{k2} = k_M² - m/18`. -/
def su3Wk2 (U : G3) (M : M3) : ℝ :=
  (103 / 480 : ℝ) * (su3Km U M) ^ 2 - (23 / 480 : ℝ) * (su3Em U M) ^ 2 + (3 / 160 : ℝ) * su3ReUM2 U M

/-- Exact Casimir–Laplacian preimage `W_{Ha2}` solving `-Δ W_{Ha2} = H_a - (4/9) m`. -/
def su3WHa2 (U : G3) (M : M3) : ℝ :=
  (13 / 60 : ℝ) * (su3Km U M) ^ 2 - (23 / 60 : ℝ) * (su3Em U M) ^ 2 + (3 / 20 : ℝ) * su3ReUM2 U M

/-- Exact Casimir–Laplacian preimage `W_{Ha2,h}` solving `-Δ W_{Ha2,h} = (1/2) reUM2 ≥ H_a - (1/2) m`. -/
def su3WHa2h (U : G3) (M : M3) : ℝ :=
  (27 / 160 : ℝ) * (su3Km U M) ^ 2 - (27 / 160 : ℝ) * (su3Em U M) ^ 2 + (21 / 160 : ℝ) * su3ReUM2 U M

lemma su3Km_eq_trace_K (U : G3) {M : M3} (hMs : star M = M) (hMt : M.trace = 0) :
    su3Km U M = (su3K U * M).trace.re / 3 := by
  have h1 : (star (su3Mat U) * M).trace = starRingEnd ℂ (su3Mat U * M).trace := by
    have hc : (Matrix.conjTranspose (su3Mat U * M)).trace = starRingEnd ℂ (su3Mat U * M).trace :=
      Matrix.trace_conjTranspose _
    rw [← hc, ← Matrix.star_eq_conjTranspose, star_mul, hMs, Matrix.trace_mul_comm]
  unfold su3Km su3K
  rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, sub_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub, hMt, smul_zero, sub_zero, h1]
  simp only [smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

lemma su3Em_eq_trace_Etl (U : G3) {M : M3} (hMs : star M = M) (hMt : M.trace = 0) :
    su3Em U M = (su3Etl U * M).trace.re / 3 := by
  have h1 : (star (su3Mat U) * M).trace = starRingEnd ℂ (su3Mat U * M).trace := by
    have hc : (Matrix.conjTranspose (su3Mat U * M)).trace = starRingEnd ℂ (su3Mat U * M).trace :=
      Matrix.trace_conjTranspose _
    rw [← hc, ← Matrix.star_eq_conjTranspose, star_mul, hMs, Matrix.trace_mul_comm]
  unfold su3Em su3Etl
  rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, add_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, hMt, smul_zero, sub_zero, h1]
  simp only [smul_eq_mul, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.one_re, Complex.one_im, Complex.add_re, Complex.conj_re]
  ring

lemma su3MatrixSymE_star (U : G3) {M : M3} (hMs : star M = M) :
    star (su3MatrixSymE U M) = su3MatrixSymE U M := by
  unfold su3MatrixSymE
  rw [star_sub, star_smul, star_add, star_mul, star_mul, hMs, star_star, star_smul, star_one, add_comm]
  simp

lemma su3MatrixSymEAdj_star (U : G3) {M : M3} (hMs : star M = M) :
    star (su3MatrixSymEAdj U M) = su3MatrixSymEAdj U M := by
  unfold su3MatrixSymEAdj
  rw [star_sub, star_smul, star_add, star_mul, star_mul, hMs, star_star, star_smul, star_one, add_comm]
  simp

lemma su3MatrixSymE_trace (U : G3) {M : M3} (hMs : star M = M) :
    (su3MatrixSymE U M).trace = 0 := by
  have h1 : (M * star (su3Mat U)).trace = starRingEnd ℂ (su3Mat U * M).trace := by
    have hc : (Matrix.conjTranspose (su3Mat U * M)).trace = starRingEnd ℂ (su3Mat U * M).trace :=
      Matrix.trace_conjTranspose _
    rw [← hc, ← Matrix.star_eq_conjTranspose, star_mul, hMs]
  have htr1 : (1 : M3).trace = 3 := by rw [Matrix.trace_one, Fintype.card_fin]; norm_num
  unfold su3MatrixSymE su3Em
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, htr1, h1]
  apply Complex.ext
  · simp; ring
  · simp

lemma su3MatrixSymEAdj_trace (U : G3) {M : M3} (hMs : star M = M) :
    (su3MatrixSymEAdj U M).trace = 0 := by
  have h1 : (star (su3Mat U) * M).trace = starRingEnd ℂ (su3Mat U * M).trace := by
    have hc : (Matrix.conjTranspose (su3Mat U * M)).trace = starRingEnd ℂ (su3Mat U * M).trace :=
      Matrix.trace_conjTranspose _
    rw [← hc, ← Matrix.star_eq_conjTranspose, star_mul, hMs, Matrix.trace_mul_comm]
  have htr1 : (1 : M3).trace = 3 := by rw [Matrix.trace_one, Fintype.card_fin]; norm_num
  unfold su3MatrixSymEAdj su3Em
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, htr1,
    Matrix.trace_mul_comm M (su3Mat U), h1]
  apply Complex.ext
  · simp; ring
  · simp

lemma su3MatrixSymE_adjoint (U : G3) {M B : M3} (hMt : M.trace = 0) (hBt : B.trace = 0) :
    (su3MatrixSymE U M * B).trace = (M * su3MatrixSymEAdj U B).trace := by
  unfold su3MatrixSymE su3MatrixSymEAdj
  rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, add_mul, Matrix.one_mul,
    mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_add, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, hBt, smul_zero, sub_zero,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, hMt, smul_zero, sub_zero]
  congr 1
  have h1 : (su3Mat U * M * B).trace = (M * (B * su3Mat U)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm (su3Mat U) (M * B), Matrix.mul_assoc]
  have h2 : (M * star (su3Mat U) * B).trace = (M * (star (su3Mat U) * B)).trace := by
    rw [Matrix.mul_assoc]
  rw [h1, h2]

lemma su3MatrixSymE_sq_trace_and_le (U : G3) {M : M3} (hMs : star M = M) :
    (su3MatrixSymE U M * su3MatrixSymE U M).trace.re / 3 = su3Ha U M ∧
    (su3MatrixSymEAdj U M * su3MatrixSymEAdj U M).trace.re / 3 = su3Ha U M ∧
    su3Ha U M ≤ (M * M).trace.re / 3 := by
  have hst := su3Mat_star_mul U
  have hms := su3Mat_mul_star U
  have hconj_sq : ((M * star (su3Mat U)) * (M * star (su3Mat U))).trace.re =
      ((su3Mat U * M) * (su3Mat U * M)).trace.re := by
    have h1 : star ((su3Mat U * M) * (su3Mat U * M)) = (M * star (su3Mat U)) * (M * star (su3Mat U)) := by
      rw [star_mul, star_mul, hMs]
    have hc : (Matrix.conjTranspose ((su3Mat U * M) * (su3Mat U * M))).trace =
        starRingEnd ℂ ((su3Mat U * M) * (su3Mat U * M)).trace := Matrix.trace_conjTranspose _
    rw [← Matrix.star_eq_conjTranspose, h1] at hc
    have hre := congrArg Complex.re hc
    simpa [Complex.conj_re] using hre
  have hE_eq : (su3MatrixSymE U M * su3MatrixSymE U M).trace.re / 3 = su3Ha U M := by
    set A : M3 := (1 / 2 : ℂ) • (su3Mat U * M + M * star (su3Mat U))
    have hAtr : A.trace = ((3 * su3Em U M : ℝ) : ℂ) := by
      have h1 : (M * star (su3Mat U)).trace = starRingEnd ℂ (su3Mat U * M).trace := by
        have hc : (Matrix.conjTranspose (su3Mat U * M)).trace = starRingEnd ℂ (su3Mat U * M).trace :=
          Matrix.trace_conjTranspose _
        rw [← hc, ← Matrix.star_eq_conjTranspose, star_mul, hMs]
      dsimp only [A]; unfold su3Em
      rw [Matrix.trace_smul, Matrix.trace_add, h1]
      apply Complex.ext
      · simp; ring
      · simp
    have htr1 : (1 : M3).trace = 3 := by rw [Matrix.trace_one, Fintype.card_fin]; norm_num
    have hsub_sq : (su3MatrixSymE U M * su3MatrixSymE U M).trace =
        (A * A).trace - ((3 * (su3Em U M) ^ 2 : ℝ) : ℂ) := by
      have hdef : su3MatrixSymE U M = A - ((su3Em U M : ℝ) : ℂ) • (1 : M3) := rfl
      simp only [hdef, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, smul_smul, Matrix.trace_sub, Matrix.trace_smul, hAtr, htr1, smul_eq_mul]
      push_cast; ring
    have hA2 : (A * A).trace.re =
        (1 / 2 : ℝ) * (M * M).trace.re + (1 / 2 : ℝ) * ((su3Mat U * M) * (su3Mat U * M)).trace.re := by
      dsimp only [A]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add,
        Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
      have hmid1 : (su3Mat U * M * (M * star (su3Mat U))).trace = (M * M).trace := by
        calc (su3Mat U * M * (M * star (su3Mat U))).trace
            = ((M * star (su3Mat U)) * (su3Mat U * M)).trace := Matrix.trace_mul_comm _ _
          _ = (M * ((star (su3Mat U) * su3Mat U) * M)).trace := by simp only [Matrix.mul_assoc]
          _ = (M * M).trace := by rw [hst, Matrix.one_mul]
      have hmid2 : (M * star (su3Mat U) * (su3Mat U * M)).trace = (M * M).trace := by
        calc (M * star (su3Mat U) * (su3Mat U * M)).trace
            = (M * ((star (su3Mat U) * su3Mat U) * M)).trace := by simp only [Matrix.mul_assoc]
          _ = (M * M).trace := by rw [hst, Matrix.one_mul]
      have h14 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [hmid1, hmid2, h14]
      simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, hconj_sq]
      ring
    rw [hsub_sq, Complex.sub_re, Complex.ofReal_re, hA2]
    unfold su3Ha su3ReUM2; ring
  have hAdj_eq : (su3MatrixSymEAdj U M * su3MatrixSymEAdj U M).trace.re / 3 = su3Ha U M := by
    have hconj : su3MatrixSymEAdj U M = star (su3Mat U) * su3MatrixSymE U M * su3Mat U := by
      unfold su3MatrixSymEAdj su3MatrixSymE
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul]
      have h1 : star (su3Mat U) * (su3Mat U * M) * su3Mat U = M * su3Mat U := by
        calc _ = (star (su3Mat U) * su3Mat U) * M * su3Mat U := by simp only [Matrix.mul_assoc]
          _ = M * su3Mat U := by rw [hst, Matrix.one_mul]
      have h2 : star (su3Mat U) * (M * star (su3Mat U)) * su3Mat U = star (su3Mat U) * M := by
        calc _ = star (su3Mat U) * M * (star (su3Mat U) * su3Mat U) := by simp only [Matrix.mul_assoc]
          _ = star (su3Mat U) * M := by rw [hst, Matrix.mul_one]
      rw [h1, h2, hst]
    have hsq : (su3MatrixSymEAdj U M * su3MatrixSymEAdj U M).trace =
        (su3MatrixSymE U M * su3MatrixSymE U M).trace := by
      rw [hconj]
      calc (star (su3Mat U) * su3MatrixSymE U M * su3Mat U * (star (su3Mat U) * su3MatrixSymE U M * su3Mat U)).trace
          = (star (su3Mat U) * su3MatrixSymE U M * ((su3Mat U * star (su3Mat U)) * su3MatrixSymE U M) * su3Mat U).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((star (su3Mat U) * (su3MatrixSymE U M * su3MatrixSymE U M)) * su3Mat U).trace := by
              rw [hms, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = (su3Mat U * (star (su3Mat U) * (su3MatrixSymE U M * su3MatrixSymE U M))).trace := Matrix.trace_mul_comm _ _
        _ = ((su3Mat U * star (su3Mat U)) * (su3MatrixSymE U M * su3MatrixSymE U M)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (su3MatrixSymE U M * su3MatrixSymE U M).trace := by rw [hms, Matrix.one_mul]
    rw [hsq, hE_eq]
  refine ⟨hE_eq, hAdj_eq, ?_⟩
  -- `su3Ha U M ≤ (M * M).trace.re / 3` because `‖E_{U,M}‖² ≤ ‖U M‖² = ‖M‖²`!
  have hK_nn : 0 ≤ (1 / 2 : ℝ) * ((M * M).trace.re / 3) - (1 / 2 : ℝ) * su3ReUM2 U M := by
    set K_UM : M3 := (-(1 / 2 : ℂ) * Complex.I) • (su3Mat U * M - M * star (su3Mat U))
    have hK_star : star K_UM = K_UM := by
      dsimp only [K_UM]
      simp only [star_smul, star_sub, star_mul, star_star, hMs]
      ext i j; simp; ring
    have hnn := hermitian_sq_trace_re_nonneg hK_star
    have hK2 : (K_UM * K_UM).trace.re =
        (1 / 2 : ℝ) * (M * M).trace.re - (1 / 2 : ℝ) * ((su3Mat U * M) * (su3Mat U * M)).trace.re := by
      dsimp only [K_UM]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, mul_sub,
        Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
      have hmid1 : (su3Mat U * M * (M * star (su3Mat U))).trace = (M * M).trace := by
        calc _ = ((M * star (su3Mat U)) * (su3Mat U * M)).trace := Matrix.trace_mul_comm _ _
          _ = (M * ((star (su3Mat U) * su3Mat U) * M)).trace := by simp only [Matrix.mul_assoc]
          _ = (M * M).trace := by rw [hst, Matrix.one_mul]
      have hmid2 : (M * star (su3Mat U) * (su3Mat U * M)).trace = (M * M).trace := by
        calc _ = (M * ((star (su3Mat U) * su3Mat U) * M)).trace := by simp only [Matrix.mul_assoc]
          _ = (M * M).trace := by rw [hst, Matrix.one_mul]
      rw [hmid1, hmid2]
      have hcoef : (-(1 / 2 : ℂ) * Complex.I) * (-(1 / 2 : ℂ) * Complex.I) = -(1 / 4 : ℂ) := by
        linear_combination (1 / 4 : ℂ) * Complex.I_sq
      rw [hcoef]
      simp only [smul_eq_mul, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
        Complex.sub_re, hconj_sq]
      ring
    unfold su3ReUM2; linarith
  unfold su3Ha; nlinarith [sq_nonneg (su3Em U M)]

lemma su3MatrixSymE_su3K_eq (U : G3) :
    su3MatrixSymE U (su3K U) = su3DerivK U (Complex.I • su3K U) ∧
    su3MatrixSymEAdj U (su3K U) = su3DerivK U (Complex.I • su3K U) := by
  have hcomm : su3Mat U * su3K U = su3K U * su3Mat U := by
    unfold su3K
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, mul_sub, sub_mul, su3Mat_mul_star, su3Mat_star_mul]
  have hcomm_st : star (su3Mat U) * su3K U = su3K U * star (su3Mat U) := by
    have h1 := congrArg star hcomm
    rw [star_mul, star_mul, su3K_star] at h1; exact h1.symm
  have htr : ((Complex.I • su3K U) * su3Mat U).trace.im / 3 = su3Em U (su3K U) := by
    unfold su3Em
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, Matrix.trace_mul_comm]
  have hterm : (-(1 / 2 : ℂ) * Complex.I) • ((Complex.I • su3K U) * su3Mat U + star (su3Mat U) * (Complex.I • su3K U)) =
      (1 / 2 : ℂ) • (su3K U * su3Mat U + star (su3Mat U) * su3K U) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_smul]
    congr 1; linear_combination -(1 / 2 : ℂ) * Complex.I_sq
  constructor
  · unfold su3MatrixSymE su3DerivK; rw [htr, hterm, hcomm, hcomm_st]
  · unfold su3MatrixSymEAdj su3DerivK; rw [htr, hterm]

/-- **Theorem 1.7 (Exact `SU(3)` Casimir–Laplacian Preimage Gradient Ceilings `C_{k2} = 243/10000`, `C_{Ha2} = 388/10000`, `C_{Ha2,h} = 337/10000`):**
For EVERY `U : G3` and EVERY traceless Hermitian `M` (`m = (1/3) Re Tr(M²)`), proves the exact
directional derivative and sharp gradient energy ceiling for `W_{k2}`, `W_{Ha2}`, and `W_{Ha2,h}`
via the traceless quartic polarization theorem (`su3_traceless_quartic_and_polarization`) and
the 1-line identity `(2 α - 1)² + 4 α (1 - α) = 1`. -/
theorem su3_quad_preimages_grad_bounds (U : G3) {M : M3} (hMs : star M = M) :
    let m : ℝ := (M * M).trace.re / 3
    let dWk2 (a : Fin 8) : ℝ :=
      (103 / 240 : ℝ) * su3Km U M * ((gellMannE a * (su3Mat U * M)).trace.im / 3) -
      (23 / 240 : ℝ) * su3Em U M * ((gellMannE a * (su3Mat U * M)).trace.re / 3) +
      (1 / 80 : ℝ) * ((gellMannE a * ((su3Mat U * M) * (su3Mat U * M))).trace.re)
    let dWHa2 (a : Fin 8) : ℝ :=
      (13 / 30 : ℝ) * su3Km U M * ((gellMannE a * (su3Mat U * M)).trace.im / 3) -
      (23 / 30 : ℝ) * su3Em U M * ((gellMannE a * (su3Mat U * M)).trace.re / 3) +
      (1 / 10 : ℝ) * ((gellMannE a * ((su3Mat U * M) * (su3Mat U * M))).trace.re)
    let dWHa2h (a : Fin 8) : ℝ :=
      (27 / 80 : ℝ) * su3Km U M * ((gellMannE a * (su3Mat U * M)).trace.im / 3) -
      (27 / 80 : ℝ) * su3Em U M * ((gellMannE a * (su3Mat U * M)).trace.re / 3) +
      (7 / 80 : ℝ) * ((gellMannE a * ((su3Mat U * M) * (su3Mat U * M))).trace.re)
    (∑ a : Fin 8, (dWk2 a) ^ 2) ≤ (1 / 2 : ℝ) * (243 / 10000 : ℝ) * m ^ 2 ∧
    (∑ a : Fin 8, (dWHa2 a) ^ 2) ≤ (1 / 2 : ℝ) * (388 / 10000 : ℝ) * m ^ 2 ∧
    (∑ a : Fin 8, (dWHa2h a) ^ 2) ≤ (1 / 2 : ℝ) * (337 / 10000 : ℝ) * m ^ 2 := by
  intro m dWk2 dWHa2 dWHa2h
  -- Master helper for ANY `W(c1, c2, c3) = c1 k² + c2 e² + c3 reUM2`!
  set A : M3 := su3Mat U * M
  set e : ℝ := su3Em U M
  set k : ℝ := su3Km U M
  set X0 : M3 := (1 / 2 : ℂ) • (A + star A) - (e : ℂ) • (1 : M3)
  set Y0 : M3 := (-(1 / 2 : ℂ) * Complex.I) • (A - star A) - (k : ℂ) • (1 : M3)
  set Z0 : M3 := (X0 * Y0 + Y0 * X0) - ((((X0 * Y0 + Y0 * X0).trace.re / 3 : ℝ) : ℂ)) • (1 : M3)
  have hX0_star : star X0 = X0 := by
    dsimp only [X0]; rw [star_sub, star_smul, star_add, star_star, add_comm, star_smul, star_one]; simp
  have hY0_star : star Y0 = Y0 := by
    dsimp only [Y0]; rw [star_sub, star_smul, star_sub, star_star, star_smul, star_one]
    ext i j; simp; ring
  have hXY_star : star (X0 * Y0 + Y0 * X0) = X0 * Y0 + Y0 * X0 := by
    rw [star_add, star_mul, star_mul, hX0_star, hY0_star, add_comm]
  have hXY_im : (X0 * Y0 + Y0 * X0).trace.im = 0 := by
    have hc : (Matrix.conjTranspose (X0 * Y0 + Y0 * X0)).trace = starRingEnd ℂ (X0 * Y0 + Y0 * X0).trace :=
      Matrix.trace_conjTranspose _
    rw [← Matrix.star_eq_conjTranspose, hXY_star] at hc
    have h2 := congrArg Complex.im hc; simp only [Complex.conj_im] at h2; linarith
  have hZ0_star : star Z0 = Z0 := by
    dsimp only [Z0]; rw [star_sub, hXY_star, star_smul, star_one]; simp
  have htr1 : (1 : M3).trace = 3 := by rw [Matrix.trace_one, Fintype.card_fin]; norm_num
  have hX0_tr : X0.trace = 0 := by
    have hst : (star A).trace = starRingEnd ℂ A.trace := by
      have hc := Matrix.trace_conjTranspose A; rw [← Matrix.star_eq_conjTranspose] at hc; exact hc
    dsimp only [X0, e]; unfold su3Em; rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, hst,
      Matrix.trace_smul, htr1]
    apply Complex.ext
    · simp; ring
    · simp
  have hY0_tr : Y0.trace = 0 := by
    have hst : (star A).trace = starRingEnd ℂ A.trace := by
      have hc := Matrix.trace_conjTranspose A; rw [← Matrix.star_eq_conjTranspose] at hc; exact hc
    dsimp only [Y0, k]; unfold su3Km; rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sub, hst,
      Matrix.trace_smul, htr1]
    apply Complex.ext
    · simp; dsimp only [A]; ring
    · simp
  have hZ0_tr : Z0.trace = 0 := by
    dsimp only [Z0]; rw [Matrix.trace_sub, Matrix.trace_smul, htr1]
    apply Complex.ext
    · simp
    · rw [Complex.sub_im, hXY_im, smul_eq_mul]; simp
  have hA_decomp : A = (X0 + (e : ℂ) • (1 : M3)) + Complex.I • (Y0 + (k : ℂ) • (1 : M3)) := by
    dsimp only [X0, Y0]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    linear_combination ((1 / 2 : ℂ) * (A i j - (star A) i j)) * Complex.I_sq
  have hA2_im : (-(1 / 2 : ℂ) * Complex.I) • (A * A - star A * star A) =
      Z0 + ((2 * e : ℝ) : ℂ) • Y0 + ((2 * k : ℝ) : ℂ) • X0 +
        ((((X0 * Y0 + Y0 * X0).trace.re / 3 + 2 * e * k : ℝ) : ℂ)) • (1 : M3) := by
    have hstA : star A = (X0 + (e : ℂ) • (1 : M3)) - Complex.I • (Y0 + (k : ℂ) • (1 : M3)) := by
      rw [hA_decomp, star_add, star_add, hX0_star, star_smul, star_one, star_smul, star_add,
        hY0_star, star_smul, star_one]
      ext i j; simp; ring
    set P := X0 + (e : ℂ) • (1 : M3)
    set Q := Y0 + (k : ℂ) • (1 : M3)
    have hdiff : A * A - star A * star A = (2 * Complex.I) • (P * Q + Q * P) := by
      rw [hstA, hA_decomp]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_three]
      ring
    rw [hdiff, smul_smul]
    have hcoef : (-(1 / 2 : ℂ) * Complex.I) * (2 * Complex.I) = 1 := by
      linear_combination -(1 : ℂ) * Complex.I_sq
    rw [hcoef, one_smul]
    dsimp only [P, Q, Z0]
    simp only [add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hpyth_A : ‖X0‖ ^ 2 + ‖Y0‖ ^ 2 + 3 * e ^ 2 + 3 * k ^ 2 = 3 * m := by
    have hstA_A : (star A * A).trace.re = 3 * m := by
      dsimp only [A, m]
      calc (star (su3Mat U * M) * (su3Mat U * M)).trace.re
          = (M * ((star (su3Mat U) * su3Mat U) * M)).trace.re := by
              rw [star_mul, hMs]; simp only [Matrix.mul_assoc]
        _ = (M * M).trace.re := by rw [su3Mat_star_mul, Matrix.one_mul]
        _ = 3 * ((M * M).trace.re / 3) := by ring
    have hstA : star A = (X0 + (e : ℂ) • (1 : M3)) - Complex.I • (Y0 + (k : ℂ) • (1 : M3)) := by
      rw [hA_decomp, star_add, star_add, hX0_star, star_smul, star_one, star_smul, star_add,
        hY0_star, star_smul, star_one]
      ext i j; simp; ring
    set P := X0 + (e : ℂ) • (1 : M3)
    set Q := Y0 + (k : ℂ) • (1 : M3)
    have hPQ : (P - Complex.I • Q) * (P + Complex.I • Q) =
        P * P + Q * Q + Complex.I • (P * Q - Q * P) := by
      simp only [sub_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.I_mul_I]
      ext i j; simp; ring
    have hP2 : (P * P).trace = (X0 * X0).trace + ((3 * e ^ 2 : ℝ) : ℂ) := by
      simp only [P, add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        smul_smul, Matrix.trace_add, Matrix.trace_smul, hX0_tr, htr1, smul_eq_mul]
      push_cast; ring
    have hQ2 : (Q * Q).trace = (Y0 * Y0).trace + ((3 * k ^ 2 : ℝ) : ℂ) := by
      simp only [Q, add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        smul_smul, Matrix.trace_add, Matrix.trace_smul, hY0_tr, htr1, smul_eq_mul]
      push_cast; ring
    have htr_tot : (star A * A).trace =
        (X0 * X0).trace + (Y0 * Y0).trace + (((3 * e ^ 2 + 3 * k ^ 2 : ℝ) : ℂ)) := by
      rw [hstA, hA_decomp, hPQ, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_sub, Matrix.trace_mul_comm Q P, sub_self, smul_zero, add_zero, hP2, hQ2]
      push_cast; ring
    rw [← hermitian_sq_trace_re_eq_norm_sq hX0_star, ← hermitian_sq_trace_re_eq_norm_sq hY0_star]
    have hre := congrArg Complex.re htr_tot
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    linarith
  have hm_nn : 0 ≤ m := div_nonneg (hermitian_sq_trace_re_nonneg hMs) (by norm_num)
  have hZ0_bd : 6 * ‖Z0‖ ^ 2 ≤ (‖X0‖ ^ 2 + ‖Y0‖ ^ 2) ^ 2 := by
    have hpol := su3_traceless_quartic_and_polarization.2 X0 Y0 hX0_star hY0_star hX0_tr hY0_tr
    have hZeq : (X0 * Y0 + Y0 * X0) - ((X0 * Y0 + Y0 * X0).trace / 3) • (1 : M3) = Z0 := by
      dsimp only [Z0]; congr 1; congr 1; apply Complex.ext
      · simp
      · simp only [Complex.div_ofNat_im, Complex.ofReal_im, hXY_im, zero_div]
    rwa [hZeq] at hpol
  -- Generic Parseval + Cauchy–Schwarz gradient bound for `W(c1, c2, c3) = c1 k² + c2 e² + c3 reUM2`!
  have hmaster (c1 c2 c3 C aSq bSq : ℝ)
      (hC_nn : 0 ≤ C)
      (hA_ge : 12 * (max (|(-2 * c1 + 4 * c3) / 3|) (|(2 * c2 + 4 * c3) / 3|)) ^ 2 ≤ aSq)
      (hB_ge : 6 * (2 * c3 / 3) ^ 2 ≤ bSq)
      (ha_nn : 0 ≤ aSq) (hb_nn : 0 ≤ bSq)
      (hrem_nn : 0 ≤ 8 * C - aSq - 2 * bSq)
      (hdisc : 4 * bSq * (aSq + bSq) ≤ (8 * C - aSq - 2 * bSq) ^ 2) :
      (∑ a : Fin 8,
        ((2 * c1 * k * ((gellMannE a * A).trace.im / 3) +
          2 * c2 * e * ((gellMannE a * A).trace.re / 3) +
          2 * c3 * ((gellMannE a * (A * A)).trace.re / 3))) ^ 2) ≤
      (1 / 2 : ℝ) * C * m ^ 2 := by
    set p1 : ℝ := (-2 * c1 + 4 * c3) / 3
    set p2 : ℝ := (2 * c2 + 4 * c3) / 3
    set p3 : ℝ := (2 * c3) / 3
    let H : M3 := ((p1 * k : ℝ) : ℂ) • X0 + ((p2 * e : ℝ) : ℂ) • Y0 + (p3 : ℂ) • Z0
    have hH_star : star H = H := by
      dsimp only [H]; rw [star_add, star_add, star_smul, star_smul, star_smul,
        hX0_star, hY0_star, hZ0_star]; simp
    have hH_tr : H.trace = 0 := by
      dsimp only [H]; rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul, hX0_tr, hY0_tr, hZ0_tr]; simp
    have hEa_tr_im (a : Fin 8) : (gellMannE a * A).trace.im = -(gellMannE a * (Complex.I • X0)).trace.re := by
      have hEa_st : star (gellMannE a) = -gellMannE a := (gellMannE_mem_su3 a).1
      have hEa_t : (gellMannE a).trace = 0 := (gellMannE_mem_su3 a).2
      have hY_re : (gellMannE a * Y0).trace.re = 0 := by
        have h1 : star (gellMannE a * Y0) = -(Y0 * gellMannE a) := by rw [star_mul, hEa_st, hY0_star, mul_neg]
        have hc := Matrix.trace_conjTranspose (gellMannE a * Y0)
        rw [← Matrix.star_eq_conjTranspose, h1, Matrix.trace_neg, Matrix.trace_mul_comm] at hc
        have h2 := congrArg Complex.re hc; simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h2; linarith
      have hX_re : (gellMannE a * X0).trace.re = 0 := by
        have h1 : star (gellMannE a * X0) = -(X0 * gellMannE a) := by rw [star_mul, hEa_st, hX0_star, mul_neg]
        have hc := Matrix.trace_conjTranspose (gellMannE a * X0)
        rw [← Matrix.star_eq_conjTranspose, h1, Matrix.trace_neg, Matrix.trace_mul_comm] at hc
        have h2 := congrArg Complex.re hc; simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h2; linarith
      have hAtr : (gellMannE a * A).trace = (gellMannE a * X0).trace + Complex.I * (gellMannE a * Y0).trace := by
        rw [hA_decomp]
        simp only [smul_add, mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
          hEa_t, smul_eq_mul, mul_zero, add_zero]
      rw [hAtr, Matrix.mul_smul, Matrix.trace_smul]; simp [hY_re, hX_re]
    have hEa_tr_re (a : Fin 8) : (gellMannE a * A).trace.re = (gellMannE a * (Complex.I • Y0)).trace.re := by
      have hEa_st : star (gellMannE a) = -gellMannE a := (gellMannE_mem_su3 a).1
      have hEa_t : (gellMannE a).trace = 0 := (gellMannE_mem_su3 a).2
      have hX_re : (gellMannE a * X0).trace.re = 0 := by
        have h1 : star (gellMannE a * X0) = -(X0 * gellMannE a) := by rw [star_mul, hEa_st, hX0_star, mul_neg]
        have hc := Matrix.trace_conjTranspose (gellMannE a * X0)
        rw [← Matrix.star_eq_conjTranspose, h1, Matrix.trace_neg, Matrix.trace_mul_comm] at hc
        have h2 := congrArg Complex.re hc; simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h2; linarith
      have hAtr : (gellMannE a * A).trace = (gellMannE a * X0).trace + Complex.I * (gellMannE a * Y0).trace := by
        rw [hA_decomp]
        simp only [smul_add, mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
          hEa_t, smul_eq_mul, mul_zero, add_zero]
      rw [hAtr, Matrix.mul_smul, Matrix.trace_smul]; simp [hX_re]
    have hEa_tr_A2 (a : Fin 8) :
        (gellMannE a * (A * A)).trace.re =
          (gellMannE a * (Complex.I • (Z0 + ((2 * e : ℝ) : ℂ) • Y0 + ((2 * k : ℝ) : ℂ) • X0))).trace.re := by
      have hEa_st : star (gellMannE a) = -gellMannE a := (gellMannE_mem_su3 a).1
      have hEa_t : (gellMannE a).trace = 0 := (gellMannE_mem_su3 a).2
      have hconjA2 : (gellMannE a * (star A * star A)).trace.re = -(gellMannE a * (A * A)).trace.re := by
        have h1 : star (gellMannE a * (A * A)) = -(star A * star A * gellMannE a) := by
          rw [star_mul, star_mul, hEa_st, mul_neg]
        have hc := Matrix.trace_conjTranspose (gellMannE a * (A * A))
        rw [← Matrix.star_eq_conjTranspose, h1, Matrix.trace_neg, Matrix.trace_mul_comm] at hc
        have h2 := congrArg Complex.re hc; simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h2; linarith
      have hmulI : Complex.I • ((-(1 / 2 : ℂ) * Complex.I) • (A * A - star A * star A)) =
          (1 / 2 : ℂ) • (A * A - star A * star A) := by
        rw [smul_smul]; congr 1; linear_combination -(1 / 2 : ℂ) * Complex.I_sq
      have hstep := congrArg (fun M => (gellMannE a * (Complex.I • M)).trace.re) hA2_im
      rw [hmulI, Matrix.mul_smul, mul_sub, Matrix.trace_smul, Matrix.trace_sub] at hstep
      simp only [smul_add, mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
        Matrix.trace_smul, hEa_t, smul_eq_mul, mul_zero, add_zero] at hstep ⊢
      simp only [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.one_re, Complex.one_im, hconjA2] at hstep
      linarith
    have hterm_eq (a : Fin 8) :
        2 * c1 * k * ((gellMannE a * A).trace.im / 3) +
        2 * c2 * e * ((gellMannE a * A).trace.re / 3) +
        2 * c3 * ((gellMannE a * (A * A)).trace.re / 3) =
        (gellMannE a * (Complex.I • H)).trace.re := by
      rw [hEa_tr_im a, hEa_tr_re a, hEa_tr_A2 a]
      dsimp only [H, p1, p2, p3]
      have hcomm1 (r : ℝ) (B : M3) :
          (gellMannE a * (Complex.I • ((r : ℂ) • B))).trace.re =
            r * (gellMannE a * (Complex.I • B)).trace.re := by
        rw [smul_comm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      simp only [smul_add, mul_add, Matrix.trace_add, Complex.add_re]
      rw [hcomm1 (2 * e) Y0, hcomm1 (2 * k) X0, hcomm1 _ X0, hcomm1 _ Y0, hcomm1 _ Z0]
      ring
    have hparseval : (∑ a : Fin 8, ((gellMannE a * (Complex.I • H)).trace.re) ^ 2) = ‖H‖ ^ 2 := by
      have hiH_st : star (Complex.I • H) = -(Complex.I • H) := by
        rw [star_smul, hH_star]; simp
      have hst := gellMannE_sum_trace_mul_sq (Complex.I • H) (Complex.I • H)
      have hsq_eq (a : Fin 8) : ((gellMannE a * (Complex.I • H)).trace.re) ^ 2 =
          ((gellMannE a * (Complex.I • H)).trace * (gellMannE a * (Complex.I • H)).trace).re := by
        have hEa_st : star (gellMannE a) = -gellMannE a := (gellMannE_mem_su3 a).1
        have him0 : (gellMannE a * (Complex.I • H)).trace.im = 0 := by
          have h1 : star (gellMannE a * (Complex.I • H)) = (Complex.I • H) * gellMannE a := by
            rw [star_mul, hEa_st, hiH_st, neg_mul_neg]
          have hc := Matrix.trace_conjTranspose (gellMannE a * (Complex.I • H))
          rw [← Matrix.star_eq_conjTranspose, h1, Matrix.trace_mul_comm] at hc
          have h2 := congrArg Complex.im hc; simp only [Complex.star_def, Complex.conj_im] at h2; linarith
        rw [sq, Complex.mul_re, him0]; ring
      have hre_tot := congrArg Complex.re hst
      rw [Complex.re_sum] at hre_tot
      rw [← hermitian_sq_trace_re_eq_norm_sq hH_star]
      have hsum_eq : (∑ a : Fin 8, ((gellMannE a * (Complex.I • H)).trace.re) ^ 2) =
          ∑ a : Fin 8, ((gellMannE a * (Complex.I • H)).trace * (gellMannE a * (Complex.I • H)).trace).re :=
        Finset.sum_congr rfl fun a _ => hsq_eq a
      rw [hsum_eq, hre_tot, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
        neg_one_smul, Matrix.trace_neg, neg_neg, Matrix.trace_smul, hH_tr]
      simp
    have hsum_eq : (∑ a : Fin 8,
        ((2 * c1 * k * ((gellMannE a * A).trace.im / 3) +
          2 * c2 * e * ((gellMannE a * A).trace.re / 3) +
          2 * c3 * ((gellMannE a * (A * A)).trace.re / 3))) ^ 2) = ‖H‖ ^ 2 := by
      rw [← hparseval]; exact Finset.sum_congr rfl fun a _ => by rw [hterm_eq a]
    rw [hsum_eq]
    have htri : ‖H‖ ≤ (|p1| * |k| * ‖X0‖ + |p2| * |e| * ‖Y0‖) + |p3| * ‖Z0‖ := by
      dsimp only [H]
      have h1 := norm_add_le (((p1 * k : ℝ) : ℂ) • X0 + ((p2 * e : ℝ) : ℂ) • Y0) ((p3 : ℂ) • Z0)
      have h2 := norm_add_le (((p1 * k : ℝ) : ℂ) • X0) (((p2 * e : ℝ) : ℂ) • Y0)
      simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul] at h1 h2; linarith
    clear hH_star hH_tr hEa_tr_im hEa_tr_re hEa_tr_A2 hterm_eq hparseval hsum_eq
      hX0_star hY0_star hXY_star hXY_im hZ0_star htr1 hX0_tr hY0_tr hZ0_tr hA_decomp hA2_im
    by_cases hm0 : m = 0
    · have hX0_z : ‖X0‖ = 0 := by nlinarith [sq_nonneg ‖X0‖, sq_nonneg ‖Y0‖, sq_nonneg e, sq_nonneg k]
      have hY0_z : ‖Y0‖ = 0 := by nlinarith [sq_nonneg ‖X0‖, sq_nonneg ‖Y0‖, sq_nonneg e, sq_nonneg k]
      have hZ0_z : ‖Z0‖ = 0 := by nlinarith [sq_nonneg ‖Z0‖]
      rw [hX0_z, hY0_z, hZ0_z, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at htri
      have hH0 : ‖H‖ = 0 := le_antisymm htri (norm_nonneg H)
      rw [hH0, hm0]; norm_num
    · have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
      set α : ℝ := (‖X0‖ ^ 2 + ‖Y0‖ ^ 2) / (3 * m)
      have hα_nn : 0 ≤ α := by positivity
      have h1mα : 1 - α = (e ^ 2 + k ^ 2) / m := by
        dsimp only [α]; field_simp [hm_pos.ne']; linarith
      have h1mα_nn : 0 ≤ 1 - α := by rw [h1mα]; positivity
      set pMax : ℝ := max (|p1|) (|p2|)
      have hp1_le : |p1| ≤ pMax := le_max_left _ _
      have hp2_le : |p2| ≤ pMax := le_max_right _ _
      have hpMax_nn : 0 ≤ pMax := le_trans (abs_nonneg p1) hp1_le
      have hlin_sq : (|p1| * |k| * ‖X0‖ + |p2| * |e| * ‖Y0‖) ^ 2 ≤
          3 * pMax ^ 2 * m ^ 2 * (α * (1 - α)) := by
        have hcs : (|k| * ‖X0‖ + |e| * ‖Y0‖) ^ 2 ≤ (k ^ 2 + e ^ 2) * (‖X0‖ ^ 2 + ‖Y0‖ ^ 2) := by
          have h1 : (|k| * ‖Y0‖ - |e| * ‖X0‖) ^ 2 ≥ 0 := sq_nonneg _
          have hk2 : |k| ^ 2 = k ^ 2 := sq_abs k
          have he2 : |e| ^ 2 = e ^ 2 := sq_abs e
          nlinarith
        have hstep1 : |p1| * |k| * ‖X0‖ + |p2| * |e| * ‖Y0‖ ≤ pMax * (|k| * ‖X0‖ + |e| * ‖Y0‖) := by
          have ha : |p1| * (|k| * ‖X0‖) ≤ pMax * (|k| * ‖X0‖) :=
            mul_le_mul_of_nonneg_right hp1_le (by positivity)
          have hb : |p2| * (|e| * ‖Y0‖) ≤ pMax * (|e| * ‖Y0‖) :=
            mul_le_mul_of_nonneg_right hp2_le (by positivity)
          linarith
        have hsq1 : (|p1| * |k| * ‖X0‖ + |p2| * |e| * ‖Y0‖) ^ 2 ≤
            pMax ^ 2 * (|k| * ‖X0‖ + |e| * ‖Y0‖) ^ 2 := by
          have hnn : 0 ≤ |p1| * |k| * ‖X0‖ + |p2| * |e| * ‖Y0‖ := by positivity
          nlinarith
        have hprod : (k ^ 2 + e ^ 2) * (‖X0‖ ^ 2 + ‖Y0‖ ^ 2) = 3 * m ^ 2 * (α * (1 - α)) := by
          rw [h1mα]; dsimp only [α]; field_simp [hm_pos.ne']; ring
        rw [hprod] at hcs
        nlinarith [sq_nonneg pMax]
      have hquad_sq : (|p3| * ‖Z0‖) ^ 2 ≤ (3 / 2 : ℝ) * p3 ^ 2 * m ^ 2 * α ^ 2 := by
        have h1 : ‖Z0‖ ^ 2 ≤ (3 / 2 : ℝ) * m ^ 2 * α ^ 2 := by
          have hαeq : (‖X0‖ ^ 2 + ‖Y0‖ ^ 2) = 3 * m * α := by
            dsimp only [α]; field_simp [hm_pos.ne']
          rw [hαeq] at hZ0_bd; nlinarith
        have hp3_sq : |p3| ^ 2 = p3 ^ 2 := sq_abs p3
        rw [mul_pow, hp3_sq]; nlinarith [sq_nonneg p3]
      set a0 : ℝ := Real.sqrt aSq
      set b0 : ℝ := Real.sqrt bSq
      have ha0_sq : a0 ^ 2 = aSq := Real.sq_sqrt ha_nn
      have hb0_sq : b0 ^ 2 = bSq := Real.sq_sqrt hb_nn
      have ha0_nn : 0 ≤ a0 := Real.sqrt_nonneg _
      have hb0_nn : 0 ≤ b0 := Real.sqrt_nonneg _
      have hlin_le : |p1| * |k| * ‖X0‖ + |p2| * |e| * ‖Y0‖ ≤ (a0 / 2) * m * Real.sqrt (α * (1 - α)) := by
        have hsq_le : (|p1| * |k| * ‖X0‖ + |p2| * |e| * ‖Y0‖) ^ 2 ≤
            ((a0 / 2) * m * Real.sqrt (α * (1 - α))) ^ 2 := by
          have hR : ((a0 / 2) * m * Real.sqrt (α * (1 - α))) ^ 2 = (aSq / 4) * m ^ 2 * (α * (1 - α)) := by
            have hsr : Real.sqrt (α * (1 - α)) ^ 2 = α * (1 - α) := Real.sq_sqrt (mul_nonneg hα_nn h1mα_nn)
            have : ((a0 / 2) * m * Real.sqrt (α * (1 - α))) ^ 2 =
                (a0 ^ 2 / 4) * m ^ 2 * Real.sqrt (α * (1 - α)) ^ 2 := by ring
            rw [this, ha0_sq, hsr]
          rw [hR]
          have hcoef : 3 * pMax ^ 2 ≤ aSq / 4 := by linarith only [hA_ge]
          have hfac_nn : 0 ≤ m ^ 2 * (α * (1 - α)) := mul_nonneg (sq_nonneg m) (mul_nonneg hα_nn h1mα_nn)
          have hm1 := mul_le_mul_of_nonneg_right hcoef hfac_nn
          linarith only [hlin_sq, hm1]
        have hR_nn : 0 ≤ (a0 / 2) * m * Real.sqrt (α * (1 - α)) := by positivity
        have hL_nn : 0 ≤ |p1| * |k| * ‖X0‖ + |p2| * |e| * ‖Y0‖ := by positivity
        nlinarith only [hsq_le, hR_nn, hL_nn]
      have hquad_le : |p3| * ‖Z0‖ ≤ (b0 / 2) * m * α := by
        have hsq_le : (|p3| * ‖Z0‖) ^ 2 ≤ ((b0 / 2) * m * α) ^ 2 := by
          have hR : ((b0 / 2) * m * α) ^ 2 = (bSq / 4) * m ^ 2 * α ^ 2 := by
            have : ((b0 / 2) * m * α) ^ 2 = (b0 ^ 2 / 4) * m ^ 2 * α ^ 2 := by ring
            rw [this, hb0_sq]
          rw [hR]
          have hcoef : (3 / 2 : ℝ) * p3 ^ 2 ≤ bSq / 4 := by linarith only [hB_ge]
          have hfac_nn : 0 ≤ m ^ 2 * α ^ 2 := mul_nonneg (sq_nonneg m) (sq_nonneg α)
          have hm1 := mul_le_mul_of_nonneg_right hcoef hfac_nn
          linarith only [hquad_sq, hm1]
        have hR_nn : 0 ≤ (b0 / 2) * m * α := by positivity
        have hL_nn : 0 ≤ |p3| * ‖Z0‖ := by positivity
        nlinarith only [hsq_le, hR_nn, hL_nn]
      -- 1-line identity `(2 α - 1)² + 4 α (1 - α) = 1`!
      have hcs_trig : a0 * Real.sqrt (α * (1 - α)) + b0 * α ≤ (b0 + Real.sqrt (aSq + bSq)) / 2 := by
        have hs2 : Real.sqrt (α * (1 - α)) ^ 2 = α * (1 - α) := Real.sq_sqrt (mul_nonneg hα_nn h1mα_nn)
        have hcs1 : (a0 * (2 * Real.sqrt (α * (1 - α))) + b0 * (2 * α - 1)) ^ 2 ≤ aSq + bSq := by
          have h1 : (a0 * (2 * Real.sqrt (α * (1 - α))) + b0 * (2 * α - 1)) ^ 2 +
              (a0 * (2 * α - 1) - b0 * (2 * Real.sqrt (α * (1 - α)))) ^ 2 =
              (a0 ^ 2 + b0 ^ 2) * (4 * Real.sqrt (α * (1 - α)) ^ 2 + (2 * α - 1) ^ 2) := by ring
          rw [ha0_sq, hb0_sq, hs2] at h1
          have hunit : 4 * (α * (1 - α)) + (2 * α - 1) ^ 2 = 1 := by ring
          rw [hunit, mul_one] at h1
          linarith only [h1, sq_nonneg (a0 * (2 * α - 1) - b0 * (2 * Real.sqrt (α * (1 - α))))]
        have hrt : a0 * (2 * Real.sqrt (α * (1 - α))) + b0 * (2 * α - 1) ≤ Real.sqrt (aSq + bSq) :=
          Real.le_sqrt_of_sq_le hcs1
        linarith only [hrt]
      have hnorm_le : ‖H‖ ≤ ((b0 + Real.sqrt (aSq + bSq)) / 4) * m := by
        have h1 : ‖H‖ ≤ (a0 * Real.sqrt (α * (1 - α)) + b0 * α) * (m / 2) := by
          linarith only [htri, hlin_le, hquad_le]
        have h2 := mul_le_mul_of_nonneg_right hcs_trig (by positivity : (0 : ℝ) ≤ m / 2)
        linarith only [h1, h2]
      have hsq_b0 : (b0 + Real.sqrt (aSq + bSq)) ^ 2 ≤ 8 * C := by
        have ht2 : Real.sqrt (aSq + bSq) ^ 2 = aSq + bSq := Real.sq_sqrt (by linarith only [ha_nn, hb_nn])
        have h2bt : 2 * b0 * Real.sqrt (aSq + bSq) ≤ 8 * C - aSq - 2 * bSq := by
          have hsq : (2 * b0 * Real.sqrt (aSq + bSq)) ^ 2 ≤ (8 * C - aSq - 2 * bSq) ^ 2 := by
            have : (2 * b0 * Real.sqrt (aSq + bSq)) ^ 2 = 4 * b0 ^ 2 * Real.sqrt (aSq + bSq) ^ 2 := by ring
            rw [this, hb0_sq, ht2]; exact hdisc
          have hnn : 0 ≤ 2 * b0 * Real.sqrt (aSq + bSq) := by positivity
          nlinarith only [hsq, hnn, hrem_nn]
        have hexp : (b0 + Real.sqrt (aSq + bSq)) ^ 2 =
            b0 ^ 2 + Real.sqrt (aSq + bSq) ^ 2 + 2 * b0 * Real.sqrt (aSq + bSq) := by ring
        rw [hexp, hb0_sq, ht2]
        linarith only [h2bt]
      have hH2 : ‖H‖ ^ 2 ≤ (((b0 + Real.sqrt (aSq + bSq)) / 4) * m) ^ 2 := by
        have hR_nn : 0 ≤ ((b0 + Real.sqrt (aSq + bSq)) / 4) * m := by positivity
        nlinarith only [hnorm_le, hR_nn, norm_nonneg H]
      calc ‖H‖ ^ 2 ≤ ((b0 + Real.sqrt (aSq + bSq)) ^ 2 / 16) * m ^ 2 := by
              have : (((b0 + Real.sqrt (aSq + bSq)) / 4) * m) ^ 2 = ((b0 + Real.sqrt (aSq + bSq)) ^ 2 / 16) * m ^ 2 := by ring
              rwa [← this]
        _ ≤ (8 * C / 16) * m ^ 2 := by
              have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq_b0 (by norm_num : (0 : ℝ) ≤ 16)) (sq_nonneg m)
              exact this
        _ = (1 / 2 : ℝ) * C * m ^ 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · have hm := hmaster (103 / 480) (-23 / 480) (3 / 160) (243 / 10000) (289 / 1728) (3 / 3200)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine le_trans ?_ hm
    exact le_of_eq (Finset.sum_congr rfl fun a _ => by dsimp only [dWk2, A, e, k]; ring)
  · have hm := hmaster (13 / 60) (-23 / 60) (3 / 20) (388 / 10000) (1 / 27) (3 / 50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine le_trans ?_ hm
    exact le_of_eq (Finset.sum_congr rfl fun a _ => by dsimp only [dWHa2, A, e, k]; ring)
  · have hm := hmaster (27 / 160) (-27 / 160) (21 / 160) (337 / 10000) (3 / 64) (147 / 3200)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine le_trans ?_ hm
    exact le_of_eq (Finset.sum_congr rfl fun a _ => by dsimp only [dWHa2h, A, e, k]; ring)

private lemma hasDerivAt_singleLinkWeight_m3 (β : ℝ) (S : Fin 6 → G3)
    (X : M3) (hX : X ∈ su3LieAlgebra) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => singleLinkWeight β S (su3Exp X hX τ * v))
      ((β * ∑ α : Fin 6, (X * su3Mat (su3Exp X hX s * v * S α)).trace.re / 3) *
        singleLinkWeight β S (su3Exp X hX s * v)) s := by
  have hsum : HasDerivAt (fun τ : ℝ => ∑ α : Fin 6, su3X (su3Exp X hX τ * v * S α))
      (∑ α : Fin 6, (X * su3Mat (su3Exp X hX s * v * S α)).trace.re / 3) s :=
    HasDerivAt.fun_sum fun α _ => hasDerivAt_su3X_left X hX (S α) v s
  have hexp := (hsum.const_mul β).exp
  refine hexp.congr_deriv ?_
  unfold singleLinkWeight; ring

/-- Master single-link Casimir–Laplacian IBP identity on `G3`:
for ANY smooth `Φ : G3 → ℝ` with left directional derivatives `dΦ, ddΦ`,
`∫ u, (-∑ a, ddΦ a u) * W u ∂su3Haar = ∫ u, (∑ a, dΦ a u * D_a(log W u)) * W u ∂su3Haar`. -/
theorem singleLink_laplacian_ibp (β : ℝ) (S : Fin 6 → G3)
    (dΦ ddΦ : Fin 8 → G3 → ℝ)
    (cd : ∀ a, Continuous (dΦ a)) (cdd : ∀ a, Continuous (ddΦ a))
    (hd : ∀ a v s, HasDerivAt (fun τ => dΦ a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
      (ddΦ a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) s) :
    (∫ u : G3, (-(∑ a : Fin 8, ddΦ a u)) * singleLinkWeight β S u ∂su3Haar) =
    (∫ u : G3, (∑ a : Fin 8, dΦ a u *
      (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
      singleLinkWeight β S u ∂su3Haar) := by
  have ha_zero (a : Fin 8) :
      (∫ u : G3, (ddΦ a u + dΦ a u *
        (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
        singleLinkWeight β S u ∂su3Haar) = 0 := by
    let F : G3 → ℝ := fun u => dΦ a u * singleLinkWeight β S u
    let F' : G3 → ℝ := fun u => (ddΦ a u + dΦ a u *
        (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) * singleLinkWeight β S u
    have cW := singleLinkWeight_continuous β S
    have cDW : Continuous (fun u : G3 => β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3) :=
      continuous_const.mul (continuous_finsetSum _ fun α _ =>
        (Complex.continuous_re.comp ((continuous_const.mul
          (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3)
    have hF' : Continuous F' := ((cdd a).add ((cd a).mul cDW)).mul cW
    have hderiv (v : G3) (s : ℝ) :
        HasDerivAt (fun τ => F (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
          (F' (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) s := by
      have h1 := hd a v s
      have h2 := hasDerivAt_singleLinkWeight_m3 β S (gellMannE a) (gellMannE_mem_su3 a) v s
      refine (h1.mul h2).congr_deriv ?_
      dsimp only [F']; ring
    exact su3_haar_ibp (gellMannE a) (gellMannE_mem_su3 a) ((cd a).mul cW) hF' hderiv
  have hsum : (∑ a : Fin 8, ∫ u : G3, (ddΦ a u + dΦ a u *
      (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
      singleLinkWeight β S u ∂su3Haar) = 0 :=
    Finset.sum_eq_zero fun a _ => ha_zero a
  have hint (a : Fin 8) : Integrable (fun u : G3 => (ddΦ a u + dΦ a u *
      (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
      singleLinkWeight β S u) su3Haar := by
    have cW := singleLinkWeight_continuous β S
    have cDW : Continuous (fun u : G3 => β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3) :=
      continuous_const.mul (continuous_finsetSum _ fun α _ =>
        (Complex.continuous_re.comp ((continuous_const.mul
          (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3)
    exact (((cdd a).add ((cd a).mul cDW)).mul cW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum _ fun a _ => hint a] at hsum
  have hL_int : Integrable (fun u : G3 => (-(∑ a : Fin 8, ddΦ a u)) * singleLinkWeight β S u) su3Haar :=
    ((continuous_finsetSum _ fun a _ => cdd a).neg.mul (singleLinkWeight_continuous β S)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hR_int : Integrable (fun u : G3 => (∑ a : Fin 8, dΦ a u *
      (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
      singleLinkWeight β S u) su3Haar :=
    ((continuous_finsetSum _ fun a _ => (cd a).mul (continuous_const.mul (continuous_finsetSum _ fun α _ =>
      (Complex.continuous_re.comp ((continuous_const.mul
        (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3))).mul
      (singleLinkWeight_continuous β S)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff : (∫ u : G3, (∑ a : Fin 8, dΦ a u *
      (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
      singleLinkWeight β S u ∂su3Haar) -
      (∫ u : G3, (-(∑ a : Fin 8, ddΦ a u)) * singleLinkWeight β S u ∂su3Haar) = 0 := by
    rw [← integral_sub hR_int hL_int]
    convert hsum using 1
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    rw [neg_mul, sub_neg_eq_add, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  linarith

private def traceComplexCLM_m3 : M3 →L[ℝ] ℂ :=
  (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 3) ℂ ℂ)).restrictScalars ℝ

private lemma hasDerivAt_trace_re_mul_const (X : M3) (hX : X ∈ su3LieAlgebra) (A : M3) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => (su3Mat (su3Exp X hX τ * v) * A).trace.re)
      ((X * (su3Mat (su3Exp X hX s * v) * A)).trace.re) s := by
  have hM := (hasDerivAt_su3Exp X hX s).mul_const (su3Mat v * A)
  have htr := traceComplexCLM_m3.hasFDerivAt.comp_hasDerivAt s hM
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s htr
  have heq : (fun τ : ℝ => (su3Mat (su3Exp X hX τ * v) * A).trace.re) =
      (fun τ : ℝ => (Complex.reCLM (traceComplexCLM_m3 (su3Mat (su3Exp X hX τ) * (su3Mat v * A))))) := by
    funext τ
    change (su3Mat (su3Exp X hX τ) * su3Mat v * A).trace.re =
      (su3Mat (su3Exp X hX τ) * (su3Mat v * A)).trace.re
    rw [Matrix.mul_assoc]
  rw [heq]
  refine hre.congr_deriv ?_
  change (X * su3Mat (su3Exp X hX s) * (su3Mat v * A)).trace.re =
    (X * (su3Mat (su3Exp X hX s) * su3Mat v * A)).trace.re
  simp only [Matrix.mul_assoc]

private lemma hasDerivAt_trace_im_mul_const (X : M3) (hX : X ∈ su3LieAlgebra) (A : M3) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => (su3Mat (su3Exp X hX τ * v) * A).trace.im)
      ((X * (su3Mat (su3Exp X hX s * v) * A)).trace.im) s := by
  have hM := (hasDerivAt_su3Exp X hX s).mul_const (su3Mat v * A)
  have htr := traceComplexCLM_m3.hasFDerivAt.comp_hasDerivAt s hM
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s htr
  have heq : (fun τ : ℝ => (su3Mat (su3Exp X hX τ * v) * A).trace.im) =
      (fun τ : ℝ => (Complex.imCLM (traceComplexCLM_m3 (su3Mat (su3Exp X hX τ) * (su3Mat v * A))))) := by
    funext τ
    change (su3Mat (su3Exp X hX τ) * su3Mat v * A).trace.im =
      (su3Mat (su3Exp X hX τ) * (su3Mat v * A)).trace.im
    rw [Matrix.mul_assoc]
  rw [heq]
  refine him.congr_deriv ?_
  change (X * su3Mat (su3Exp X hX s) * (su3Mat v * A)).trace.im =
    (X * (su3Mat (su3Exp X hX s) * su3Mat v * A)).trace.im
  simp only [Matrix.mul_assoc]

private lemma hasDerivAt_trace_re_B_mul (X : M3) (hX : X ∈ su3LieAlgebra) (B A : M3) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => (B * (su3Mat (su3Exp X hX τ * v) * A)).trace.re)
      ((B * X * (su3Mat (su3Exp X hX s * v) * A)).trace.re) s := by
  have hM := ((hasDerivAt_su3Exp X hX s).mul_const (su3Mat v * A)).const_mul B
  have htr := traceComplexCLM_m3.hasFDerivAt.comp_hasDerivAt s hM
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s htr
  have heq : (fun τ : ℝ => (B * (su3Mat (su3Exp X hX τ * v) * A)).trace.re) =
      (fun τ : ℝ => (Complex.reCLM (traceComplexCLM_m3 (B * (su3Mat (su3Exp X hX τ) * (su3Mat v * A)))))) := by
    funext τ
    change (B * (su3Mat (su3Exp X hX τ) * su3Mat v * A)).trace.re =
      (B * (su3Mat (su3Exp X hX τ) * (su3Mat v * A))).trace.re
    rw [Matrix.mul_assoc]
  rw [heq]
  refine hre.congr_deriv ?_
  change (B * (X * su3Mat (su3Exp X hX s) * (su3Mat v * A))).trace.re =
    (B * X * (su3Mat (su3Exp X hX s) * su3Mat v * A)).trace.re
  simp only [Matrix.mul_assoc]

private lemma hasDerivAt_trace_im_B_mul (X : M3) (hX : X ∈ su3LieAlgebra) (B A : M3) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => (B * (su3Mat (su3Exp X hX τ * v) * A)).trace.im)
      ((B * X * (su3Mat (su3Exp X hX s * v) * A)).trace.im) s := by
  have hM := ((hasDerivAt_su3Exp X hX s).mul_const (su3Mat v * A)).const_mul B
  have htr := traceComplexCLM_m3.hasFDerivAt.comp_hasDerivAt s hM
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s htr
  have heq : (fun τ : ℝ => (B * (su3Mat (su3Exp X hX τ * v) * A)).trace.im) =
      (fun τ : ℝ => (Complex.imCLM (traceComplexCLM_m3 (B * (su3Mat (su3Exp X hX τ) * (su3Mat v * A)))))) := by
    funext τ
    change (B * (su3Mat (su3Exp X hX τ) * su3Mat v * A)).trace.im =
      (B * (su3Mat (su3Exp X hX τ) * (su3Mat v * A))).trace.im
    rw [Matrix.mul_assoc]
  rw [heq]
  refine him.congr_deriv ?_
  change (B * (X * su3Mat (su3Exp X hX s) * (su3Mat v * A))).trace.im =
    (B * X * (su3Mat (su3Exp X hX s) * su3Mat v * A)).trace.im
  simp only [Matrix.mul_assoc]

private lemma hasDerivAt_trace_re_B_mul_sq (X : M3) (hX : X ∈ su3LieAlgebra) (B A : M3) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => (B * ((su3Mat (su3Exp X hX τ * v) * A) * (su3Mat (su3Exp X hX τ * v) * A))).trace.re)
      ((B * X * ((su3Mat (su3Exp X hX s * v) * A) * (su3Mat (su3Exp X hX s * v) * A)) +
        B * (su3Mat (su3Exp X hX s * v) * A) * X * (su3Mat (su3Exp X hX s * v) * A)).trace.re) s := by
  have hM := (hasDerivAt_su3Exp X hX s).mul_const (su3Mat v * A)
  have hM2 := (hM.mul hM).const_mul B
  have htr := traceComplexCLM_m3.hasFDerivAt.comp_hasDerivAt s hM2
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s htr
  have heq : (fun τ : ℝ => (B * ((su3Mat (su3Exp X hX τ * v) * A) * (su3Mat (su3Exp X hX τ * v) * A))).trace.re) =
      (fun τ : ℝ => (Complex.reCLM (traceComplexCLM_m3
        (B * ((su3Mat (su3Exp X hX τ) * (su3Mat v * A)) * (su3Mat (su3Exp X hX τ) * (su3Mat v * A))))))) := by
    funext τ
    change (B * ((su3Mat (su3Exp X hX τ) * su3Mat v * A) * (su3Mat (su3Exp X hX τ) * su3Mat v * A))).trace.re =
      (B * ((su3Mat (su3Exp X hX τ) * (su3Mat v * A)) * (su3Mat (su3Exp X hX τ) * (su3Mat v * A)))).trace.re
    simp only [Matrix.mul_assoc]
  rw [heq]
  refine hre.congr_deriv ?_
  change (B * (X * su3Mat (su3Exp X hX s) * (su3Mat v * A) * (su3Mat (su3Exp X hX s) * (su3Mat v * A)) +
      su3Mat (su3Exp X hX s) * (su3Mat v * A) * (X * su3Mat (su3Exp X hX s) * (su3Mat v * A)))).trace.re =
    (B * X * ((su3Mat (su3Exp X hX s) * su3Mat v * A) * (su3Mat (su3Exp X hX s) * su3Mat v * A)) +
      B * (su3Mat (su3Exp X hX s) * su3Mat v * A) * X * (su3Mat (su3Exp X hX s) * su3Mat v * A)).trace.re
  rw [mul_add]; simp only [Matrix.mul_assoc]

private lemma continuous_trace_re_mul_m3 (B : M3) (S0 : G3) (A : M3) :
    Continuous (fun u : G3 => (B * (su3Mat (u * S0) * A)).trace.re) :=
  Complex.continuous_re.comp ((continuous_const.mul
    ((su3Mat_continuous.comp (continuous_id.mul continuous_const)).mul continuous_const)).matrix_trace)

private lemma continuous_trace_im_mul_m3 (B : M3) (S0 : G3) (A : M3) :
    Continuous (fun u : G3 => (B * (su3Mat (u * S0) * A)).trace.im) :=
  Complex.continuous_im.comp ((continuous_const.mul
    ((su3Mat_continuous.comp (continuous_id.mul continuous_const)).mul continuous_const)).matrix_trace)

private lemma gellMannE_sum_sq_eq :
    (∑ a : Fin 8, gellMannE a * gellMannE a) = (-(8 / 3 : ℂ)) • (1 : M3) := by
  have h := gellMannE_sum_mul_mul (1 : M3)
  have htr1 : (1 : M3).trace = 3 := by rw [Matrix.trace_one, Fintype.card_fin]; norm_num
  simp only [Matrix.mul_one, htr1] at h
  rw [h]; ext i j; simp; ring

lemma gellMannE_sum_re_im_sq (A : M3) :
    (∑ a : Fin 8, ((gellMannE a * A).trace.im) ^ 2) =
      (1 / 2 : ℝ) * (star A * A).trace.re + (1 / 2 : ℝ) * (A * A).trace.re -
      (1 / 3 : ℝ) * (A.trace.re) ^ 2 ∧
    (∑ a : Fin 8, ((gellMannE a * A).trace.re) ^ 2) =
      (1 / 2 : ℝ) * (star A * A).trace.re - (1 / 2 : ℝ) * (A * A).trace.re -
      (1 / 3 : ℝ) * (A.trace.im) ^ 2 := by
  have h1 := congrArg Complex.re (gellMannE_sum_trace_mul_sq A A)
  have h2 := congrArg Complex.re (gellMannE_sum_trace_mul_conj A A)
  rw [Complex.re_sum] at h1 h2
  have h1' : (∑ a : Fin 8, ((gellMannE a * A).trace.re ^ 2 - (gellMannE a * A).trace.im ^ 2)) =
      -(A * A).trace.re + (1 / 3 : ℝ) * (A.trace.re ^ 2 - A.trace.im ^ 2) := by
    convert h1 using 1
    · refine Finset.sum_congr rfl fun a _ => by simp only [Complex.mul_re]; ring
    · simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.one_re, Complex.one_im]; ring
  have h2' : (∑ a : Fin 8, ((gellMannE a * A).trace.re ^ 2 + (gellMannE a * A).trace.im ^ 2)) =
      (star A * A).trace.re - (1 / 3 : ℝ) * (A.trace.re ^ 2 + A.trace.im ^ 2) := by
    convert h2 using 1
    · refine Finset.sum_congr rfl fun a _ => by simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    · simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]; ring
  rw [Finset.sum_sub_distrib] at h1'
  rw [Finset.sum_add_distrib] at h2'
  constructor <;> linarith

/-- **Theorem 1.8 (Exact Single-Link `k_M` Schwinger–Dyson Identity on `G3`):**
For EVERY `β : ℝ`, 6-staple environment `S`, and fixed traceless Hermitian `M`:
`∫ u, su3Km (u * S 0) M * W u ∂su3Haar = -(β / 8) * ∫ u, ((su3MatrixSymE (u * S 0) M * ∑ α, su3K (u * S α)).trace.re / 3) * W u ∂su3Haar`. -/
theorem singleLink_kM_sd (β : ℝ) (S : Fin 6 → G3) {M : M3} (hMs : star M = M) :
    (∫ u : G3, su3Km (u * S 0) M * singleLinkWeight β S u ∂su3Haar) =
    -(β / 8 : ℝ) * (∫ u : G3,
      (((su3MatrixSymE (u * S 0) M * ∑ α : Fin 6, su3K (u * S α)).trace.re / 3) *
        singleLinkWeight β S u) ∂su3Haar) := by
  let dΦ (a : Fin 8) (u : G3) : ℝ := (gellMannE a * (su3Mat (u * S 0) * M)).trace.im / 3
  let ddΦ (a : Fin 8) (u : G3) : ℝ := (gellMannE a * gellMannE a * (su3Mat (u * S 0) * M)).trace.im / 3
  have cd (a : Fin 8) : Continuous (dΦ a) :=
    (Complex.continuous_im.comp ((continuous_const.mul
      ((su3Mat_continuous.comp (continuous_id.mul continuous_const)).mul continuous_const)).matrix_trace)).div_const 3
  have cdd (a : Fin 8) : Continuous (ddΦ a) :=
    (Complex.continuous_im.comp ((continuous_const.mul
      ((su3Mat_continuous.comp (continuous_id.mul continuous_const)).mul continuous_const)).matrix_trace)).div_const 3
  have hd (a : Fin 8) (v : G3) (s : ℝ) :
      HasDerivAt (fun τ => dΦ a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
        (ddΦ a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) s := by
    have h1 := (hasDerivAt_trace_im_B_mul (gellMannE a) (gellMannE_mem_su3 a)
      (gellMannE a) (su3Mat (S 0) * M) v s).div_const 3
    simpa only [dΦ, ddΦ, su3Mat_mul, Matrix.mul_assoc] using h1
  have hibp := singleLink_laplacian_ibp β S dΦ ddΦ cd cdd hd
  have hLHS (u : G3) : -(∑ a : Fin 8, ddΦ a u) = (8 / 3 : ℝ) * su3Km (u * S 0) M := by
    dsimp only [ddΦ]; unfold su3Km
    rw [← Finset.sum_div, ← Complex.im_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
      gellMannE_sum_sq_eq, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
    simp only [smul_eq_mul, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hRHS (u : G3) :
      (∑ a : Fin 8, dΦ a u * (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) =
      -(β / 3 : ℝ) * ((su3MatrixSymE (u * S 0) M * ∑ α : Fin 6, su3K (u * S α)).trace.re / 3) := by
    set U : G3 := u * S 0
    set EUM : M3 := su3MatrixSymE U M
    have hE_st : star EUM = EUM := su3MatrixSymE_star U hMs
    have hE_tr : EUM.trace = 0 := su3MatrixSymE_trace U hMs
    set Ktot : M3 := ∑ α : Fin 6, su3K (u * S α)
    have hKt_st : star Ktot = Ktot := by
      dsimp only [Ktot]; rw [star_sum]; exact Finset.sum_congr rfl fun α _ => su3K_star _
    have hKt_tr : Ktot.trace = 0 := by
      dsimp only [Ktot]; rw [Matrix.trace_sum]; exact Finset.sum_eq_zero fun α _ => su3K_trace _
    have hd_eq (a : Fin 8) : dΦ a u = -(1 / 3 : ℝ) * (gellMannE a * (Complex.I • EUM)).trace.re := by
      dsimp only [dΦ, EUM]; unfold su3MatrixSymE
      have hEa_st : star (gellMannE a) = -gellMannE a := (gellMannE_mem_su3 a).1
      have hEa_tr : (gellMannE a).trace = 0 := (gellMannE_mem_su3 a).2
      have hconj : (gellMannE a * (M * star (su3Mat U))).trace =
          -starRingEnd ℂ (gellMannE a * (su3Mat U * M)).trace := by
        have h1 : star (gellMannE a * (su3Mat U * M)) = -(M * star (su3Mat U) * gellMannE a) := by
          rw [star_mul, star_mul, hMs, hEa_st, mul_neg]
        have hc := Matrix.trace_conjTranspose (gellMannE a * (su3Mat U * M))
        rw [← Matrix.star_eq_conjTranspose, h1, Matrix.trace_neg, Matrix.trace_mul_comm, Complex.star_def] at hc
        linear_combination -hc
      simp only [smul_sub, mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
        Matrix.trace_smul, hEa_tr, smul_eq_mul, mul_zero, sub_zero, mul_add, Matrix.trace_add, hconj,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.one_re, Complex.one_im, Complex.add_re,
        Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
      ring
    have hlog_eq (a : Fin 8) :
        (∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3) =
        (1 / 3 : ℝ) * (gellMannE a * (Complex.I • Ktot)).trace.re := by
      dsimp only [Ktot]
      rw [Finset.smul_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hEa_st : star (gellMannE a) = -gellMannE a := (gellMannE_mem_su3 a).1
      have hEa_tr : (gellMannE a).trace = 0 := (gellMannE_mem_su3 a).2
      have hE_zero : (gellMannE a * su3Etl (u * S α)).trace.re = 0 := by
        have h1 : star (gellMannE a * su3Etl (u * S α)) = -(su3Etl (u * S α) * gellMannE a) := by
          rw [star_mul, hEa_st, su3Etl_star, mul_neg]
        have hc := Matrix.trace_conjTranspose (gellMannE a * su3Etl (u * S α))
        rw [← Matrix.star_eq_conjTranspose, h1, Matrix.trace_neg, Matrix.trace_mul_comm] at hc
        have h2 := congrArg Complex.re hc; simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h2; linarith
      rw [su3_four_channel_decomp (u * S α)]
      simp only [smul_add, mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
        hEa_tr, smul_eq_mul, mul_zero, add_zero, Complex.add_re, hE_zero, zero_add]
      ring
    have hsum_pair :
        (∑ a : Fin 8, (gellMannE a * (Complex.I • EUM)).trace.re * (gellMannE a * (Complex.I • Ktot)).trace.re) =
        (EUM * Ktot).trace.re := by
      have hst := gellMannE_sum_trace_mul_sq (Complex.I • EUM) (Complex.I • Ktot)
      have hre := congrArg Complex.re hst
      rw [Complex.re_sum] at hre
      have him_zero (H : M3) (hHs : star H = H) (a : Fin 8) :
          (gellMannE a * (Complex.I • H)).trace.im = 0 := by
        have h1 : star (gellMannE a * (Complex.I • H)) = (Complex.I • H) * gellMannE a := by
          rw [star_mul, (gellMannE_mem_su3 a).1, star_smul, hHs]; simp
        have hc := Matrix.trace_conjTranspose (gellMannE a * (Complex.I • H))
        rw [← Matrix.star_eq_conjTranspose, h1, Matrix.trace_mul_comm] at hc
        have h2 := congrArg Complex.im hc; simp only [Complex.star_def, Complex.conj_im] at h2; linarith
      have hlhs : (∑ a : Fin 8, (gellMannE a * (Complex.I • EUM)).trace.re *
          (gellMannE a * (Complex.I • Ktot)).trace.re) =
          ∑ a : Fin 8, ((gellMannE a * (Complex.I • EUM)).trace *
            (gellMannE a * (Complex.I • Ktot)).trace).re := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.mul_re, him_zero EUM hE_st a, him_zero Ktot hKt_st a]; ring
      rw [hlhs, hre, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
        Matrix.trace_neg, neg_neg, Matrix.trace_smul, hE_tr]
      simp
    calc (∑ a : Fin 8, dΦ a u * (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3))
        = -(β / 9 : ℝ) * ∑ a : Fin 8, (gellMannE a * (Complex.I • EUM)).trace.re *
            (gellMannE a * (Complex.I • Ktot)).trace.re := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [hd_eq a, hlog_eq a]; ring
      _ = -(β / 3 : ℝ) * ((EUM * Ktot).trace.re / 3) := by rw [hsum_pair]; ring
  simp_rw [hLHS, hRHS] at hibp
  have hL : (∫ u : G3, (8 / 3 : ℝ) * su3Km (u * S 0) M * singleLinkWeight β S u ∂su3Haar) =
      (8 / 3 : ℝ) * ∫ u : G3, su3Km (u * S 0) M * singleLinkWeight β S u ∂su3Haar := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun u => by ring)
  have hR : (∫ u : G3, -(β / 3 : ℝ) * ((su3MatrixSymE (u * S 0) M * ∑ α : Fin 6, su3K (u * S α)).trace.re / 3) *
        singleLinkWeight β S u ∂su3Haar) =
      -(β / 3 : ℝ) * ∫ u : G3, ((su3MatrixSymE (u * S 0) M * ∑ α : Fin 6, su3K (u * S α)).trace.re / 3) *
        singleLinkWeight β S u ∂su3Haar := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun u => by ring)
  rw [hL, hR] at hibp; linarith

/-- **Theorem 1.9 (Exact Single-Link `Φ_R` Casimir–Laplacian Preimage IBP Identity on `G3`):**
For EVERY `β : ℝ`, 6-staple environment `S`, and fixed traceless Hermitian `M`:
`∫ u, ((su3DerivK (u * S 0) (i K(u * S 0)) * M).trace.re / 3) * W u = (1/2) ∫ u, ((su3DerivPhiR (u * S 0) (-(β/3) i K_tot(u)) * M).trace.re / 3) * W u`. -/
theorem singleLink_PhiR_ibp (β : ℝ) (S : Fin 6 → G3) {M : M3} (hMs : star M = M) (hMt : M.trace = 0) :
    (∫ u : G3,
      ((su3DerivK (u * S 0) (Complex.I • su3K (u * S 0)) * M).trace.re / 3) *
      singleLinkWeight β S u ∂su3Haar) =
    (1 / 2 : ℝ) * (∫ u : G3,
      ((su3DerivPhiR (u * S 0) ((-(β / 3 : ℝ) : ℂ) • (Complex.I • ∑ α : Fin 6, su3K (u * S α))) * M).trace.re / 3) *
      singleLinkWeight β S u ∂su3Haar) := by
  -- Express `(1/3) Re Tr(Φ_R(U) * M) = ((7/15) x - 3/10) k_M + (2/15) y e_M`!
  let dΦ (a : Fin 8) (u : G3) : ℝ :=
    (su3DerivPhiR (u * S 0) (gellMannE a) * M).trace.re / 3
  let ddΦ (a : Fin 8) (u : G3) : ℝ :=
    ((7 / 15 : ℝ) * ((gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re / 3) * su3Km (u * S 0) M +
      (14 / 15 : ℝ) * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) * ((gellMannE a * (su3Mat (u * S 0) * M)).trace.im / 3) +
      ((7 / 15 : ℝ) * su3X (u * S 0) - 3 / 10) * ((gellMannE a * gellMannE a * (su3Mat (u * S 0) * M)).trace.im / 3)) +
    ((2 / 15 : ℝ) * ((gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im / 3) * su3Em (u * S 0) M +
      (4 / 15 : ℝ) * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) * ((gellMannE a * (su3Mat (u * S 0) * M)).trace.re / 3) +
      (2 / 15 : ℝ) * su3Y (u * S 0) * ((gellMannE a * gellMannE a * (su3Mat (u * S 0) * M)).trace.re / 3))
  have hdΦ_eq (a : Fin 8) (U : G3) :
      (su3DerivPhiR U (gellMannE a) * M).trace.re / 3 =
      ((7 / 15 : ℝ) * ((gellMannE a * su3Mat U).trace.re / 3) * su3Km U M +
        ((7 / 15 : ℝ) * su3X U - 3 / 10) * ((gellMannE a * (su3Mat U * M)).trace.im / 3)) +
      ((2 / 15 : ℝ) * ((gellMannE a * su3Mat U).trace.im / 3) * su3Em U M +
        (2 / 15 : ℝ) * su3Y U * ((gellMannE a * (su3Mat U * M)).trace.re / 3)) := by
    have hEa_st : star (gellMannE a) = -gellMannE a := (gellMannE_mem_su3 a).1
    have hDK_tr : (su3DerivK U (gellMannE a) * M).trace.re / 3 = (gellMannE a * (su3Mat U * M)).trace.im / 3 := by
      have hconj : (star (su3Mat U) * gellMannE a * M).trace =
          -starRingEnd ℂ (gellMannE a * (su3Mat U * M)).trace := by
        have h1 : star (gellMannE a * (su3Mat U * M)) = -(M * star (su3Mat U) * gellMannE a) := by
          rw [star_mul, star_mul, hMs, hEa_st, mul_neg]
        have hc := Matrix.trace_conjTranspose (gellMannE a * (su3Mat U * M))
        rw [← Matrix.star_eq_conjTranspose, h1, Matrix.trace_neg, Matrix.mul_assoc M,
          Matrix.trace_mul_comm M, ← Matrix.mul_assoc, Complex.star_def, Matrix.mul_assoc (gellMannE a)] at hc
        linear_combination -hc
      unfold su3DerivK
      rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, add_mul, Matrix.one_mul, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, hMt, smul_zero, sub_zero,
        Matrix.mul_assoc, hconj]
      simp only [smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im, Complex.I_re,
        Complex.I_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
      ring
    have hDE_tr : (su3DerivEtl U (gellMannE a) * M).trace.re / 3 = (gellMannE a * (su3Mat U * M)).trace.re / 3 := by
      have hconj : (star (su3Mat U) * gellMannE a * M).trace =
          -starRingEnd ℂ (gellMannE a * (su3Mat U * M)).trace := by
        have h1 : star (gellMannE a * (su3Mat U * M)) = -(M * star (su3Mat U) * gellMannE a) := by
          rw [star_mul, star_mul, hMs, hEa_st, mul_neg]
        have hc := Matrix.trace_conjTranspose (gellMannE a * (su3Mat U * M))
        rw [← Matrix.star_eq_conjTranspose, h1, Matrix.trace_neg, Matrix.mul_assoc M,
          Matrix.trace_mul_comm M, ← Matrix.mul_assoc, Complex.star_def, Matrix.mul_assoc (gellMannE a)] at hc
        linear_combination -hc
      unfold su3DerivEtl
      rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, sub_mul, Matrix.one_mul, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub, hMt, smul_zero, sub_zero,
        Matrix.mul_assoc, hconj]
      simp only [smul_eq_mul, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.one_re, Complex.one_im, Complex.sub_re, Complex.neg_re, Complex.conj_re]
      ring
    unfold su3DerivPhiR
    rw [add_mul, add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul]
    simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have hDK' : (su3DerivK U (gellMannE a) * M).trace.re = (gellMannE a * (su3Mat U * M)).trace.im := by linarith
    have hDE' : (su3DerivEtl U (gellMannE a) * M).trace.re = (gellMannE a * (su3Mat U * M)).trace.re := by linarith
    have hK' : (su3K U * M).trace.re = 3 * su3Km U M := by linarith [su3Km_eq_trace_K U hMs hMt]
    have hE' : (su3Etl U * M).trace.re = 3 * su3Em U M := by linarith [su3Em_eq_trace_Etl U hMs hMt]
    rw [hDK', hDE', hK', hE']; ring
  have cd (a : Fin 8) : Continuous (dΦ a) := by
    have hfun : dΦ a = fun u =>
        ((7 / 15 : ℝ) * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) * su3Km (u * S 0) M +
          ((7 / 15 : ℝ) * su3X (u * S 0) - 3 / 10) * ((gellMannE a * (su3Mat (u * S 0) * M)).trace.im / 3)) +
        ((2 / 15 : ℝ) * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) * su3Em (u * S 0) M +
          (2 / 15 : ℝ) * su3Y (u * S 0) * ((gellMannE a * (su3Mat (u * S 0) * M)).trace.re / 3)) :=
      funext fun u => hdΦ_eq a (u * S 0)
    rw [hfun]
    have cU : Continuous (fun u : G3 => su3Mat (u * S 0)) := su3Mat_continuous.comp (continuous_id.mul continuous_const)
    have cX : Continuous (fun u : G3 => su3X (u * S 0)) := (Complex.continuous_re.comp cU.matrix_trace).div_const 3
    have cY : Continuous (fun u : G3 => su3Y (u * S 0)) := (Complex.continuous_im.comp cU.matrix_trace).div_const 3
    have cKm : Continuous (fun u : G3 => su3Km (u * S 0) M) := (Complex.continuous_im.comp (cU.mul continuous_const).matrix_trace).div_const 3
    have cEm : Continuous (fun u : G3 => su3Em (u * S 0) M) := (Complex.continuous_re.comp (cU.mul continuous_const).matrix_trace).div_const 3
    have cdX : Continuous (fun u : G3 => (gellMannE a * su3Mat (u * S 0)).trace.re / 3) :=
      (Complex.continuous_re.comp (continuous_const.mul cU).matrix_trace).div_const 3
    have cdY : Continuous (fun u : G3 => (gellMannE a * su3Mat (u * S 0)).trace.im / 3) :=
      (Complex.continuous_im.comp (continuous_const.mul cU).matrix_trace).div_const 3
    have cdKm : Continuous (fun u : G3 => (gellMannE a * (su3Mat (u * S 0) * M)).trace.im / 3) :=
      (continuous_trace_im_mul_m3 (gellMannE a) (S 0) M).div_const 3
    have cdEm : Continuous (fun u : G3 => (gellMannE a * (su3Mat (u * S 0) * M)).trace.re / 3) :=
      (continuous_trace_re_mul_m3 (gellMannE a) (S 0) M).div_const 3
    exact (((continuous_const.mul cdX).mul cKm).add (((continuous_const.mul cX).sub continuous_const).mul cdKm)).add
      (((continuous_const.mul cdY).mul cEm).add ((continuous_const.mul cY).mul cdEm))
  have cdd (a : Fin 8) : Continuous (ddΦ a) := by
    dsimp only [ddΦ]
    have cU : Continuous (fun u : G3 => su3Mat (u * S 0)) := su3Mat_continuous.comp (continuous_id.mul continuous_const)
    have cX : Continuous (fun u : G3 => su3X (u * S 0)) := (Complex.continuous_re.comp cU.matrix_trace).div_const 3
    have cY : Continuous (fun u : G3 => su3Y (u * S 0)) := (Complex.continuous_im.comp cU.matrix_trace).div_const 3
    have cKm : Continuous (fun u : G3 => su3Km (u * S 0) M) := (Complex.continuous_im.comp (cU.mul continuous_const).matrix_trace).div_const 3
    have cEm : Continuous (fun u : G3 => su3Em (u * S 0) M) := (Complex.continuous_re.comp (cU.mul continuous_const).matrix_trace).div_const 3
    have cE2re : Continuous (fun u : G3 => (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re / 3) :=
      (Complex.continuous_re.comp (continuous_const.mul cU).matrix_trace).div_const 3
    have cE2im : Continuous (fun u : G3 => (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im / 3) :=
      (Complex.continuous_im.comp (continuous_const.mul cU).matrix_trace).div_const 3
    have cdX : Continuous (fun u : G3 => (gellMannE a * su3Mat (u * S 0)).trace.re / 3) :=
      (Complex.continuous_re.comp (continuous_const.mul cU).matrix_trace).div_const 3
    have cdY : Continuous (fun u : G3 => (gellMannE a * su3Mat (u * S 0)).trace.im / 3) :=
      (Complex.continuous_im.comp (continuous_const.mul cU).matrix_trace).div_const 3
    have cdKm : Continuous (fun u : G3 => (gellMannE a * (su3Mat (u * S 0) * M)).trace.im / 3) :=
      (continuous_trace_im_mul_m3 (gellMannE a) (S 0) M).div_const 3
    have cdEm : Continuous (fun u : G3 => (gellMannE a * (su3Mat (u * S 0) * M)).trace.re / 3) :=
      (continuous_trace_re_mul_m3 (gellMannE a) (S 0) M).div_const 3
    have cddKm : Continuous (fun u : G3 => (gellMannE a * gellMannE a * (su3Mat (u * S 0) * M)).trace.im / 3) :=
      (continuous_trace_im_mul_m3 (gellMannE a * gellMannE a) (S 0) M).div_const 3
    have cddEm : Continuous (fun u : G3 => (gellMannE a * gellMannE a * (su3Mat (u * S 0) * M)).trace.re / 3) :=
      (continuous_trace_re_mul_m3 (gellMannE a * gellMannE a) (S 0) M).div_const 3
    exact ((((continuous_const.mul cE2re).mul cKm).add ((continuous_const.mul cdX).mul cdKm)).add
        (((continuous_const.mul cX).sub continuous_const).mul cddKm)).add
      ((((continuous_const.mul cE2im).mul cEm).add ((continuous_const.mul cdY).mul cdEm)).add
        ((continuous_const.mul cY).mul cddEm))
  have hd (a : Fin 8) (v : G3) (s : ℝ) :
      HasDerivAt (fun τ => dΦ a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
        (ddΦ a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) s := by
    have hfun : (fun τ => dΦ a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v)) =
        fun τ =>
          let u := su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v
          ((7 / 15 : ℝ) * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) * su3Km (u * S 0) M +
            ((7 / 15 : ℝ) * su3X (u * S 0) - 3 / 10) * ((gellMannE a * (su3Mat (u * S 0) * M)).trace.im / 3)) +
          ((2 / 15 : ℝ) * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) * su3Em (u * S 0) M +
            (2 / 15 : ℝ) * su3Y (u * S 0) * ((gellMannE a * (su3Mat (u * S 0) * M)).trace.re / 3)) :=
      funext fun τ => hdΦ_eq a _
    rw [hfun]
    have hEa := gellMannE_mem_su3 a
    have hx := hasDerivAt_su3X_left (gellMannE a) hEa (S 0) v s
    have hy := hasDerivAt_su3Y_left (gellMannE a) hEa (S 0) v s
    have hdx : HasDerivAt (fun τ => (gellMannE a * su3Mat (su3Exp (gellMannE a) hEa τ * v * S 0)).trace.re / 3)
        ((gellMannE a * gellMannE a * su3Mat (su3Exp (gellMannE a) hEa s * v * S 0)).trace.re / 3) s := by
      have h := (hasDerivAt_trace_re_B_mul (gellMannE a) hEa (gellMannE a) (su3Mat (S 0)) v s).div_const 3
      simpa only [su3Mat_mul, Matrix.mul_assoc] using h
    have hdy : HasDerivAt (fun τ => (gellMannE a * su3Mat (su3Exp (gellMannE a) hEa τ * v * S 0)).trace.im / 3)
        ((gellMannE a * gellMannE a * su3Mat (su3Exp (gellMannE a) hEa s * v * S 0)).trace.im / 3) s := by
      have h := (hasDerivAt_trace_im_B_mul (gellMannE a) hEa (gellMannE a) (su3Mat (S 0)) v s).div_const 3
      simpa only [su3Mat_mul, Matrix.mul_assoc] using h
    have hkM : HasDerivAt (fun τ => su3Km (su3Exp (gellMannE a) hEa τ * v * S 0) M)
        ((gellMannE a * (su3Mat (su3Exp (gellMannE a) hEa s * v * S 0) * M)).trace.im / 3) s := by
      have h := (hasDerivAt_trace_im_mul_const (gellMannE a) hEa (su3Mat (S 0) * M) v s).div_const 3
      simpa only [su3Km, su3Mat_mul, Matrix.mul_assoc] using h
    have heM : HasDerivAt (fun τ => su3Em (su3Exp (gellMannE a) hEa τ * v * S 0) M)
        ((gellMannE a * (su3Mat (su3Exp (gellMannE a) hEa s * v * S 0) * M)).trace.re / 3) s := by
      have h := (hasDerivAt_trace_re_mul_const (gellMannE a) hEa (su3Mat (S 0) * M) v s).div_const 3
      simpa only [su3Em, su3Mat_mul, Matrix.mul_assoc] using h
    have hdkM : HasDerivAt (fun τ => (gellMannE a * (su3Mat (su3Exp (gellMannE a) hEa τ * v * S 0) * M)).trace.im / 3)
        ((gellMannE a * gellMannE a * (su3Mat (su3Exp (gellMannE a) hEa s * v * S 0) * M)).trace.im / 3) s := by
      have h := (hasDerivAt_trace_im_B_mul (gellMannE a) hEa (gellMannE a) (su3Mat (S 0) * M) v s).div_const 3
      simpa only [su3Mat_mul, Matrix.mul_assoc] using h
    have hdeM : HasDerivAt (fun τ => (gellMannE a * (su3Mat (su3Exp (gellMannE a) hEa τ * v * S 0) * M)).trace.re / 3)
        ((gellMannE a * gellMannE a * (su3Mat (su3Exp (gellMannE a) hEa s * v * S 0) * M)).trace.re / 3) s := by
      have h := (hasDerivAt_trace_re_B_mul (gellMannE a) hEa (gellMannE a) (su3Mat (S 0) * M) v s).div_const 3
      simpa only [su3Mat_mul, Matrix.mul_assoc] using h
    have ht1 := ((hdx.const_mul (7 / 15 : ℝ)).mul hkM).add (((hx.const_mul (7 / 15 : ℝ)).sub_const (3 / 10 : ℝ)).mul hdkM)
    have ht2 := ((hdy.const_mul (2 / 15 : ℝ)).mul heM).add ((hy.const_mul (2 / 15 : ℝ)).mul hdeM)
    refine (ht1.add ht2).congr_deriv ?_
    dsimp only [ddΦ]; ring
  have hibp := singleLink_laplacian_ibp β S dΦ ddΦ cd cdd hd
  -- Evaluate `-∑_a ddΦ a u = 2 * ((1/3) Re Tr(d_{i K} K * M))`!
  have hLHS (u : G3) :
      -(∑ a : Fin 8, ddΦ a u) =
      2 * ((su3DerivK (u * S 0) (Complex.I • su3K (u * S 0)) * M).trace.re / 3) := by
    set U : G3 := u * S 0
    -- Exact Cayley–Hamilton on `SU(3)`: `U² = (3 x + 3 i y) U - (3 x - 3 i y) I₃ + U*`!
    have hU2 : su3Mat U * su3Mat U =
        ((3 * su3X U : ℝ) : ℂ) • su3Mat U + (Complex.I * ((3 * su3Y U : ℝ) : ℂ)) • su3Mat U -
        ((3 * su3X U : ℝ) : ℂ) • (1 : M3) + (Complex.I * ((3 * su3Y U : ℝ) : ℂ)) • (1 : M3) +
        star (su3Mat U) := by
      obtain ⟨Q, ev, hev_norm, hdet, hdiag⟩ := su3_unitary_diag U
      have htr : (su3Mat U).trace = ev 0 + ev 1 + ev 2 := by
        rw [hdiag, Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp Q.2, Matrix.one_mul,
          Matrix.trace_diagonal, Fin.sum_univ_three]
      have hx : ((3 * su3X U : ℝ) : ℂ) + Complex.I * ((3 * su3Y U : ℝ) : ℂ) = ev 0 + ev 1 + ev 2 := by
        unfold su3X su3Y; rw [← htr]
        apply Complex.ext <;> simp <;> ring
      have hxc : ((3 * su3X U : ℝ) : ℂ) - Complex.I * ((3 * su3Y U : ℝ) : ℂ) =
          starRingEnd ℂ (ev 0) + starRingEnd ℂ (ev 1) + starRingEnd ℂ (ev 2) := by
        unfold su3X su3Y; rw [htr]
        apply Complex.ext <;> simp <;> ring
      have hstar : star (su3Mat U) = Q.1 * Matrix.diagonal (fun i => starRingEnd ℂ (ev i)) * star Q.1 := by
        rw [hdiag, star_mul, star_mul, star_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
        simp only [Matrix.mul_assoc]; rfl
      have hQ1 : (1 : M3) = Q.1 * (1 : M3) * star Q.1 := by
        rw [Matrix.mul_one, Matrix.mem_unitaryGroup_iff.mp Q.2]
      have hU2_d : su3Mat U * su3Mat U = Q.1 * Matrix.diagonal (fun i => ev i ^ 2) * star Q.1 := by
        rw [hdiag]
        calc _ = Q.1 * Matrix.diagonal ev * ((star Q.1 * Q.1) * Matrix.diagonal ev) * star Q.1 := by
                simp only [Matrix.mul_assoc]
          _ = Q.1 * (Matrix.diagonal ev * Matrix.diagonal ev) * star Q.1 := by
                rw [Matrix.mem_unitaryGroup_iff'.mp Q.2, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = Q.1 * Matrix.diagonal (fun i => ev i ^ 2) * star Q.1 := by
                rw [Matrix.diagonal_mul_diagonal]; congr 2; ext i; ring
      have heig_ch (i : Fin 3) :
          ev i ^ 2 = (ev 0 + ev 1 + ev 2) * ev i -
            (starRingEnd ℂ (ev 0) + starRingEnd ℂ (ev 1) + starRingEnd ℂ (ev 2)) + starRingEnd ℂ (ev i) := by
        have hinv (k : Fin 3) : ev k * starRingEnd ℂ (ev k) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hev_norm k]; norm_num
        have hsym : ev 0 * ev 1 + ev 1 * ev 2 + ev 2 * ev 0 =
            starRingEnd ℂ (ev 0) + starRingEnd ℂ (ev 1) + starRingEnd ℂ (ev 2) := by
          have h0 : ev 1 * ev 2 = starRingEnd ℂ (ev 0) := by
            calc ev 1 * ev 2 = (ev 0 * ev 1 * ev 2) * starRingEnd ℂ (ev 0) := by linear_combination -(ev 1 * ev 2) * hinv 0
              _ = starRingEnd ℂ (ev 0) := by rw [hdet, one_mul]
          have h1 : ev 2 * ev 0 = starRingEnd ℂ (ev 1) := by
            calc ev 2 * ev 0 = (ev 0 * ev 1 * ev 2) * starRingEnd ℂ (ev 1) := by linear_combination -(ev 2 * ev 0) * hinv 1
              _ = starRingEnd ℂ (ev 1) := by rw [hdet, one_mul]
          have h2 : ev 0 * ev 1 = starRingEnd ℂ (ev 2) := by
            calc ev 0 * ev 1 = (ev 0 * ev 1 * ev 2) * starRingEnd ℂ (ev 2) := by linear_combination -(ev 0 * ev 1) * hinv 2
              _ = starRingEnd ℂ (ev 2) := by rw [hdet, one_mul]
          rw [h0, h1, h2]; ring
        have hfac : (ev i - ev 0) * (ev i - ev 1) * (ev i - ev 2) = 0 := by fin_cases i <;> simp
        have hch : ev i ^ 3 - (ev 0 + ev 1 + ev 2) * ev i ^ 2 +
            (starRingEnd ℂ (ev 0) + starRingEnd ℂ (ev 1) + starRingEnd ℂ (ev 2)) * ev i - 1 = 0 := by
          rw [← hsym]; linear_combination hfac + hdet
        linear_combination (hch * starRingEnd ℂ (ev i)) -
          (ev i ^ 2 - (ev 0 + ev 1 + ev 2) * ev i +
            (starRingEnd ℂ (ev 0) + starRingEnd ℂ (ev 1) + starRingEnd ℂ (ev 2))) * hinv i
      have hconj_smul (c : ℂ) (D : M3) : c • (Q.1 * D * star Q.1) = Q.1 * (c • D) * star Q.1 := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      have hconj_add (D₁ D₂ : M3) : Q.1 * D₁ * star Q.1 + Q.1 * D₂ * star Q.1 = Q.1 * (D₁ + D₂) * star Q.1 := by
        rw [← Matrix.add_mul, ← Matrix.mul_add]
      have hconj_sub (D₁ D₂ : M3) : Q.1 * D₁ * star Q.1 - Q.1 * D₂ * star Q.1 = Q.1 * (D₁ - D₂) * star Q.1 := by
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      rw [hU2_d, hstar, hdiag]; conv_rhs => rw [hQ1]
      simp only [hconj_smul, hconj_add, hconj_sub]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq, smul_eq_mul, mul_one]
        linear_combination heig_ch i - ev i * hx + hxc
      · simp [hij, Matrix.diagonal_apply_ne, Matrix.one_apply_ne]
    have htrU2M : (su3Mat U * su3Mat U * M).trace.im =
        9 * su3X U * su3Km U M + 9 * su3Y U * su3Em U M - 3 * su3Km U M := by
      have hstM : (star (su3Mat U) * M).trace = starRingEnd ℂ (su3Mat U * M).trace := by
        have hc := Matrix.trace_conjTranspose (su3Mat U * M)
        rw [← Matrix.star_eq_conjTranspose, star_mul, hMs, Matrix.trace_mul_comm, Complex.star_def] at hc
        exact hc
      rw [hU2, add_mul, add_mul, sub_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        hMt, smul_zero, smul_zero, sub_zero, add_zero, hstM]
      unfold su3Km su3Em
      simp only [smul_eq_mul, Complex.add_im, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_im]
      ring
    have hcross1 := congrArg Complex.im (gellMannE_sum_trace_mul_sq (su3Mat U) (su3Mat U * M))
    have hcross2 := congrArg Complex.im (gellMannE_sum_trace_mul_conj (su3Mat U) (su3Mat U * M))
    rw [Complex.im_sum] at hcross1 hcross2
    have hstar_tr : (star (su3Mat U * M) * su3Mat U).trace = 0 := by
      rw [star_mul, hMs, Matrix.mul_assoc, su3Mat_star_mul, Matrix.mul_one, hMt]
    rw [hstar_tr, zero_sub] at hcross2
    have hc1' : (∑ a : Fin 8, ((gellMannE a * su3Mat U).trace.re * (gellMannE a * (su3Mat U * M)).trace.im +
        (gellMannE a * su3Mat U).trace.im * (gellMannE a * (su3Mat U * M)).trace.re)) =
        -6 * su3X U * su3Km U M - 6 * su3Y U * su3Em U M + 3 * su3Km U M := by
      have h1 : (su3Mat U * (su3Mat U * M)).trace.im =
          9 * su3X U * su3Km U M + 9 * su3Y U * su3Em U M - 3 * su3Km U M := by
        rw [← Matrix.mul_assoc]; exact htrU2M
      have h2 : ((1 / 3 : ℂ) * (su3Mat U).trace * (su3Mat U * M).trace).im =
          3 * su3X U * su3Km U M + 3 * su3Y U * su3Em U M := by
        unfold su3X su3Y su3Km su3Em
        simp only [Complex.mul_im, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.one_re, Complex.one_im]; ring
      have h3 : (-(su3Mat U * (su3Mat U * M)).trace + (1 / 3 : ℂ) * (su3Mat U).trace * (su3Mat U * M).trace).im =
          -6 * su3X U * su3Km U M - 6 * su3Y U * su3Em U M + 3 * su3Km U M := by
        rw [Complex.add_im, Complex.neg_im, h1, h2]; ring
      rw [← h3, ← hcross1]; refine Finset.sum_congr rfl fun a _ => by rw [Complex.mul_im]
    have hc2' : (∑ a : Fin 8, ((gellMannE a * su3Mat U).trace.im * (gellMannE a * (su3Mat U * M)).trace.re -
        (gellMannE a * su3Mat U).trace.re * (gellMannE a * (su3Mat U * M)).trace.im)) =
        3 * su3X U * su3Km U M - 3 * su3Y U * su3Em U M := by
      have h2 : (-((1 / 3 : ℂ) * (su3Mat U).trace * starRingEnd ℂ (su3Mat U * M).trace)).im =
          3 * su3X U * su3Km U M - 3 * su3Y U * su3Em U M := by
        unfold su3X su3Y su3Km su3Em
        simp only [Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.div_ofNat_re,
          Complex.div_ofNat_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]; ring
      rw [← h2, ← hcross2]
      refine Finset.sum_congr rfl fun a _ => by rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [Finset.sum_add_distrib] at hc1'
    rw [Finset.sum_sub_distrib] at hc2'
    -- Sum `ddΦ a u` over `a : Fin 8`!
    have hs1 : (∑ a : Fin 8, (gellMannE a * gellMannE a * su3Mat U).trace.re / 3) = -(8 / 3 : ℝ) * su3X U := by
      rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, gellMannE_sum_sq_eq,
        Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]; unfold su3X
      simp only [smul_eq_mul, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat]; ring
    have hs2 : (∑ a : Fin 8, (gellMannE a * gellMannE a * su3Mat U).trace.im / 3) = -(8 / 3 : ℝ) * su3Y U := by
      rw [← Finset.sum_div, ← Complex.im_sum, ← Matrix.trace_sum, ← Finset.sum_mul, gellMannE_sum_sq_eq,
        Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]; unfold su3Y
      simp only [smul_eq_mul, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat]; ring
    have hs3 : (∑ a : Fin 8, (gellMannE a * gellMannE a * (su3Mat U * M)).trace.im / 3) = -(8 / 3 : ℝ) * su3Km U M := by
      rw [← Finset.sum_div, ← Complex.im_sum, ← Matrix.trace_sum, ← Finset.sum_mul, gellMannE_sum_sq_eq,
        Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]; unfold su3Km
      simp only [smul_eq_mul, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat]; ring
    have hs4 : (∑ a : Fin 8, (gellMannE a * gellMannE a * (su3Mat U * M)).trace.re / 3) = -(8 / 3 : ℝ) * su3Em U M := by
      rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, gellMannE_sum_sq_eq,
        Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]; unfold su3Em
      simp only [smul_eq_mul, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat]; ring
    have hsum_dd : -(∑ a : Fin 8, ddΦ a u) = -su3Km U M + 3 * su3X U * su3Km U M + su3Y U * su3Em U M := by
      dsimp only [ddΦ]
      simp only [Finset.sum_add_distrib]
      have hA : (∑ a : Fin 8, (7 / 15 : ℝ) * ((gellMannE a * gellMannE a * su3Mat U).trace.re / 3) * su3Km U M) =
          (7 / 15 : ℝ) * (-(8 / 3 : ℝ) * su3X U) * su3Km U M := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hs1]
      have hB : (∑ a : Fin 8, (14 / 15 : ℝ) * ((gellMannE a * su3Mat U).trace.re / 3) *
          ((gellMannE a * (su3Mat U * M)).trace.im / 3)) =
          (14 / 135 : ℝ) * (∑ a : Fin 8, (gellMannE a * su3Mat U).trace.re * (gellMannE a * (su3Mat U * M)).trace.im) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      have hC : (∑ a : Fin 8, ((7 / 15 : ℝ) * su3X U - 3 / 10) *
          ((gellMannE a * gellMannE a * (su3Mat U * M)).trace.im / 3)) =
          ((7 / 15 : ℝ) * su3X U - 3 / 10) * (-(8 / 3 : ℝ) * su3Km U M) := by
        rw [← Finset.mul_sum, hs3]
      have hD : (∑ a : Fin 8, (2 / 15 : ℝ) * ((gellMannE a * gellMannE a * su3Mat U).trace.im / 3) * su3Em U M) =
          (2 / 15 : ℝ) * (-(8 / 3 : ℝ) * su3Y U) * su3Em U M := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hs2]
      have hE : (∑ a : Fin 8, (4 / 15 : ℝ) * ((gellMannE a * su3Mat U).trace.im / 3) *
          ((gellMannE a * (su3Mat U * M)).trace.re / 3)) =
          (4 / 135 : ℝ) * (∑ a : Fin 8, (gellMannE a * su3Mat U).trace.im * (gellMannE a * (su3Mat U * M)).trace.re) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      have hF : (∑ a : Fin 8, (2 / 15 : ℝ) * su3Y U *
          ((gellMannE a * gellMannE a * (su3Mat U * M)).trace.re / 3)) =
          (2 / 15 : ℝ) * su3Y U * (-(8 / 3 : ℝ) * su3Em U M) := by
        rw [← Finset.mul_sum, hs4]
      rw [hA, hB, hC, hD, hE, hF]
      linarith only [hc1', hc2']
    rw [hsum_dd, (su3_r2_eq_self_force_sq_and_le_17_100 U).1]
    rw [Matrix.smul_mul, add_mul, add_mul, neg_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_neg,
      Matrix.trace_smul, Matrix.trace_smul]
    simp only [smul_eq_mul, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im]
    have hK' : (su3K U * M).trace.re = 3 * su3Km U M := by linarith [su3Km_eq_trace_K U hMs hMt]
    have hE' : (su3Etl U * M).trace.re = 3 * su3Em U M := by linarith [su3Em_eq_trace_Etl U hMs hMt]
    rw [hK', hE']; ring
  -- Evaluate RHS via `su3DerivPhiR` ℝ-linearity in `X` and `∑_a (Re Tr(E_a (i Ktot))) • E_a = -(i Ktot)`!
  have hRHS (u : G3) :
      (∑ a : Fin 8, dΦ a u * (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) =
      (su3DerivPhiR (u * S 0) ((-(β / 3 : ℝ) : ℂ) • (Complex.I • ∑ α : Fin 6, su3K (u * S α))) * M).trace.re / 3 := by
    set Ktot : M3 := ∑ α : Fin 6, su3K (u * S α)
    have hKt_st : star Ktot = Ktot := by
      dsimp only [Ktot]; rw [star_sum]; exact Finset.sum_congr rfl fun α _ => su3K_star _
    have hKt_tr : Ktot.trace = 0 := by
      dsimp only [Ktot]; rw [Matrix.trace_sum]; exact Finset.sum_eq_zero fun α _ => su3K_trace _
    have hXW : (∑ a : Fin 8, ((β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3 : ℝ) : ℂ) • gellMannE a) =
        ((-(β / 3 : ℝ) : ℂ) • (Complex.I • Ktot)) := by
      have hcoef (a : Fin 8) :
          (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3) =
          (β / 3 : ℝ) * (gellMannE a * (Complex.I • Ktot)).trace.re := by
        dsimp only [Ktot]
        rw [Finset.smul_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hEa_st : star (gellMannE a) = -gellMannE a := (gellMannE_mem_su3 a).1
        have hEa_tr : (gellMannE a).trace = 0 := (gellMannE_mem_su3 a).2
        have hE_zero : (gellMannE a * su3Etl (u * S α)).trace.re = 0 := by
          have h1 : star (gellMannE a * su3Etl (u * S α)) = -(su3Etl (u * S α) * gellMannE a) := by
            rw [star_mul, hEa_st, su3Etl_star, mul_neg]
          have hc := Matrix.trace_conjTranspose (gellMannE a * su3Etl (u * S α))
          rw [← Matrix.star_eq_conjTranspose, h1, Matrix.trace_neg, Matrix.trace_mul_comm] at hc
          have h2 := congrArg Complex.re hc; simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h2; linarith
        rw [su3_four_channel_decomp (u * S α)]
        simp only [smul_add, mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
          hEa_tr, smul_zero, add_zero, Complex.add_re, hE_zero, zero_add]
        ring
      have hbasis (H : M3) (hHs : star H = H) (hHt : H.trace = 0) :
          (∑ a : Fin 8, (((gellMannE a * (Complex.I • H)).trace.re : ℝ) : ℂ) • gellMannE a) =
          -(Complex.I • H) := by
        -- Prove via `gellMannE_sum_trace_mul_sq` tested against `Matrix.single j i 1`!
        ext i j
        have htr_single (A : M3) : (A * Matrix.single j i (1 : ℂ)).trace = A i j := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
          rw [Finset.sum_eq_single i (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]) (by simp)]
          rw [Finset.sum_eq_single j (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
          simp
        have him0 (a : Fin 8) : (gellMannE a * (Complex.I • H)).trace.im = 0 := by
          have h1 : star (gellMannE a * (Complex.I • H)) = (Complex.I • H) * gellMannE a := by
            rw [star_mul, (gellMannE_mem_su3 a).1, star_smul, hHs]; simp
          have hc := Matrix.trace_conjTranspose (gellMannE a * (Complex.I • H))
          rw [← Matrix.star_eq_conjTranspose, h1, Matrix.trace_mul_comm] at hc
          have h2 := congrArg Complex.im hc; simp only [Complex.star_def, Complex.conj_im] at h2; linarith
        have hst := gellMannE_sum_trace_mul_sq (Complex.I • H) (Matrix.single j i (1 : ℂ))
        rw [Matrix.trace_smul, hHt, smul_zero, mul_zero, zero_mul, add_zero, htr_single] at hst
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]
        calc (∑ a : Fin 8, (((gellMannE a * (Complex.I • H)).trace.re : ℝ) : ℂ) * gellMannE a i j)
            = ∑ a : Fin 8, (gellMannE a * (Complex.I • H)).trace * (gellMannE a * Matrix.single j i (1 : ℂ)).trace := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [htr_single (gellMannE a)]; congr 1
                apply Complex.ext
                · simp
                · rw [Complex.ofReal_im, him0 a]
          _ = -((Complex.I • H) i j) := hst
      simp_rw [hcoef]
      have hfactor : (∑ a : Fin 8, ((((β / 3 : ℝ) * (gellMannE a * (Complex.I • Ktot)).trace.re : ℝ) : ℂ)) • gellMannE a) =
          ((β / 3 : ℝ) : ℂ) • ∑ a : Fin 8, (((gellMannE a * (Complex.I • Ktot)).trace.re : ℝ) : ℂ) • gellMannE a := by
        calc (∑ a : Fin 8, ((((β / 3 : ℝ) * (gellMannE a * (Complex.I • Ktot)).trace.re : ℝ) : ℂ)) • gellMannE a)
            = ∑ a : Fin 8, ((β / 3 : ℝ) : ℂ) • ((((gellMannE a * (Complex.I • Ktot)).trace.re : ℝ) : ℂ) • gellMannE a) :=
                Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_mul, mul_smul]
          _ = ((β / 3 : ℝ) : ℂ) • ∑ a : Fin 8, (((gellMannE a * (Complex.I • Ktot)).trace.re : ℝ) : ℂ) • gellMannE a :=
                (Finset.smul_sum).symm
      rw [hfactor, hbasis Ktot hKt_st hKt_tr, smul_neg, ← neg_smul, ← Complex.ofReal_neg]
    -- `su3DerivPhiR U` is ℝ-linear in `X`!
    have hlin (U : G3) (f : Fin 8 → ℝ) :
        su3DerivPhiR U (∑ a : Fin 8, ((f a : ℝ) : ℂ) • gellMannE a) =
        ∑ a : Fin 8, ((f a : ℝ) : ℂ) • su3DerivPhiR U (gellMannE a) := by
      unfold su3DerivPhiR su3DerivK su3DerivEtl
      have h1 : (∑ a : Fin 8, ((f a : ℝ) : ℂ) • gellMannE a) * su3Mat U =
          ∑ a : Fin 8, ((f a : ℝ) : ℂ) • (gellMannE a * su3Mat U) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => Matrix.smul_mul _ _ _
      have h2 : star (su3Mat U) * (∑ a : Fin 8, ((f a : ℝ) : ℂ) • gellMannE a) =
          ∑ a : Fin 8, ((f a : ℝ) : ℂ) • (star (su3Mat U) * gellMannE a) := by
        rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun a _ => Matrix.mul_smul _ _ _
      have h3 : ((∑ a : Fin 8, ((f a : ℝ) : ℂ) • gellMannE a) * su3Mat U).trace.re / 3 =
          ∑ a : Fin 8, f a * ((gellMannE a * su3Mat U).trace.re / 3) := by
        rw [h1, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => by
          rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      have h4 : ((∑ a : Fin 8, ((f a : ℝ) : ℂ) • gellMannE a) * su3Mat U).trace.im / 3 =
          ∑ a : Fin 8, f a * ((gellMannE a * su3Mat U).trace.im / 3) := by
        rw [h1, Matrix.trace_sum, Complex.im_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => by
          rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [h3, h4, h1, h2]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.one_apply, smul_eq_mul]
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [← hXW, hlin, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]; dsimp only [dΦ]; ring
  simp_rw [hLHS, hRHS] at hibp
  have hL : (∫ u : G3, 2 * ((su3DerivK (u * S 0) (Complex.I • su3K (u * S 0)) * M).trace.re / 3) *
        singleLinkWeight β S u ∂su3Haar) =
      2 * ∫ u : G3, ((su3DerivK (u * S 0) (Complex.I • su3K (u * S 0)) * M).trace.re / 3) *
        singleLinkWeight β S u ∂su3Haar := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun u => by ring)
  rw [hL] at hibp; linarith

/-- **Theorem 1.10 (Exact Single-Link `W_{k2}`, `W_{Ha2}`, `W_{Ha2,h}` Casimir–Laplacian Preimage IBP on `G3`):**
Proves all three exact single-link identities directly from `singleLink_laplacian_ibp`:
1. `∫ (k_M² - m/18) W = ∫ (∑_a dWk2_a · D_a(log W)) W`,
2. `∫ (H_a - (4/9) m) W = ∫ (∑_a dWHa2_a · D_a(log W)) W`,
3. `∫ ((1/2) reUM2) W = ∫ (∑_a dWHa2h_a · D_a(log W)) W`. -/
theorem singleLink_quad_preimage_ibp (β : ℝ) (S : Fin 6 → G3) {M : M3} (hMs : star M = M)
    (c1 c2 c3 : ℝ) :
    let m : ℝ := (M * M).trace.re / 3
    (∫ u : G3,
      (((16 / 3 : ℝ) * c1 + (2 / 3 : ℝ) * c2 - 6 * c3) * ((su3Km (u * S 0) M) ^ 2 - m / 18) +
       ((2 / 3 : ℝ) * c1 + (16 / 3 : ℝ) * c2 + 6 * c3) * ((su3Em (u * S 0) M) ^ 2 - m / 18) +
       (-(1 / 3 : ℝ) * c1 + (1 / 3 : ℝ) * c2 + (14 / 3 : ℝ) * c3) * su3ReUM2 (u * S 0) M) *
      singleLinkWeight β S u ∂su3Haar) =
    (∫ u : G3,
      (∑ a : Fin 8,
        (2 * c1 * su3Km (u * S 0) M * ((gellMannE a * (su3Mat (u * S 0) * M)).trace.im / 3) +
         2 * c2 * su3Em (u * S 0) M * ((gellMannE a * (su3Mat (u * S 0) * M)).trace.re / 3) +
         2 * c3 * ((gellMannE a * ((su3Mat (u * S 0) * M) * (su3Mat (u * S 0) * M))).trace.re / 3)) *
        (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
      singleLinkWeight β S u ∂su3Haar) := by
  intro m
  let dΦ (a : Fin 8) (u : G3) : ℝ :=
    2 * c1 * su3Km (u * S 0) M * ((gellMannE a * (su3Mat (u * S 0) * M)).trace.im / 3) +
    2 * c2 * su3Em (u * S 0) M * ((gellMannE a * (su3Mat (u * S 0) * M)).trace.re / 3) +
    2 * c3 * ((gellMannE a * ((su3Mat (u * S 0) * M) * (su3Mat (u * S 0) * M))).trace.re / 3)
  let ddΦ (a : Fin 8) (u : G3) : ℝ :=
    2 * c1 * (((gellMannE a * (su3Mat (u * S 0) * M)).trace.im / 3) ^ 2 +
      su3Km (u * S 0) M * ((gellMannE a * gellMannE a * (su3Mat (u * S 0) * M)).trace.im / 3)) +
    2 * c2 * (((gellMannE a * (su3Mat (u * S 0) * M)).trace.re / 3) ^ 2 +
      su3Em (u * S 0) M * ((gellMannE a * gellMannE a * (su3Mat (u * S 0) * M)).trace.re / 3)) +
    2 * c3 * ((gellMannE a * gellMannE a * ((su3Mat (u * S 0) * M) * (su3Mat (u * S 0) * M)) +
      gellMannE a * (su3Mat (u * S 0) * M) * gellMannE a * (su3Mat (u * S 0) * M)).trace.re / 3)
  have cd (a : Fin 8) : Continuous (dΦ a) := by
    dsimp only [dΦ]
    have cU : Continuous (fun u : G3 => su3Mat (u * S 0)) := su3Mat_continuous.comp (continuous_id.mul continuous_const)
    have cUM : Continuous (fun u : G3 => su3Mat (u * S 0) * M) := cU.mul continuous_const
    have cKm : Continuous (fun u : G3 => su3Km (u * S 0) M) := (Complex.continuous_im.comp cUM.matrix_trace).div_const 3
    have cEm : Continuous (fun u : G3 => su3Em (u * S 0) M) := (Complex.continuous_re.comp cUM.matrix_trace).div_const 3
    have cdKm : Continuous (fun u : G3 => (gellMannE a * (su3Mat (u * S 0) * M)).trace.im / 3) :=
      (continuous_trace_im_mul_m3 (gellMannE a) (S 0) M).div_const 3
    have cdEm : Continuous (fun u : G3 => (gellMannE a * (su3Mat (u * S 0) * M)).trace.re / 3) :=
      (continuous_trace_re_mul_m3 (gellMannE a) (S 0) M).div_const 3
    have cA2 : Continuous (fun u : G3 => (gellMannE a * ((su3Mat (u * S 0) * M) * (su3Mat (u * S 0) * M))).trace.re / 3) :=
      (Complex.continuous_re.comp (continuous_const.mul (cUM.mul cUM)).matrix_trace).div_const 3
    exact (((continuous_const.mul cKm).mul cdKm).add ((continuous_const.mul cEm).mul cdEm)).add (continuous_const.mul cA2)
  have cdd (a : Fin 8) : Continuous (ddΦ a) := by
    dsimp only [ddΦ]
    have cU : Continuous (fun u : G3 => su3Mat (u * S 0)) := su3Mat_continuous.comp (continuous_id.mul continuous_const)
    have cUM : Continuous (fun u : G3 => su3Mat (u * S 0) * M) := cU.mul continuous_const
    have cKm : Continuous (fun u : G3 => su3Km (u * S 0) M) := (Complex.continuous_im.comp cUM.matrix_trace).div_const 3
    have cEm : Continuous (fun u : G3 => su3Em (u * S 0) M) := (Complex.continuous_re.comp cUM.matrix_trace).div_const 3
    have cdKm : Continuous (fun u : G3 => (gellMannE a * (su3Mat (u * S 0) * M)).trace.im / 3) :=
      (continuous_trace_im_mul_m3 (gellMannE a) (S 0) M).div_const 3
    have cdEm : Continuous (fun u : G3 => (gellMannE a * (su3Mat (u * S 0) * M)).trace.re / 3) :=
      (continuous_trace_re_mul_m3 (gellMannE a) (S 0) M).div_const 3
    have cddKm : Continuous (fun u : G3 => (gellMannE a * gellMannE a * (su3Mat (u * S 0) * M)).trace.im / 3) :=
      (continuous_trace_im_mul_m3 (gellMannE a * gellMannE a) (S 0) M).div_const 3
    have cddEm : Continuous (fun u : G3 => (gellMannE a * gellMannE a * (su3Mat (u * S 0) * M)).trace.re / 3) :=
      (continuous_trace_re_mul_m3 (gellMannE a * gellMannE a) (S 0) M).div_const 3
    have cddA2 : Continuous (fun u : G3 => (gellMannE a * gellMannE a * ((su3Mat (u * S 0) * M) * (su3Mat (u * S 0) * M)) +
        gellMannE a * (su3Mat (u * S 0) * M) * gellMannE a * (su3Mat (u * S 0) * M)).trace.re / 3) :=
      (Complex.continuous_re.comp
        (((continuous_const.mul (cUM.mul cUM)).add (((continuous_const.mul cUM).mul continuous_const).mul cUM)).matrix_trace)).div_const 3
    exact ((continuous_const.mul ((cdKm.pow 2).add (cKm.mul cddKm))).add
      (continuous_const.mul ((cdEm.pow 2).add (cEm.mul cddEm)))).add (continuous_const.mul cddA2)
  have hd (a : Fin 8) (v : G3) (s : ℝ) :
      HasDerivAt (fun τ => dΦ a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
        (ddΦ a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) s := by
    have hEa := gellMannE_mem_su3 a
    have hkM : HasDerivAt (fun τ => su3Km (su3Exp (gellMannE a) hEa τ * v * S 0) M)
        ((gellMannE a * (su3Mat (su3Exp (gellMannE a) hEa s * v * S 0) * M)).trace.im / 3) s := by
      have h := (hasDerivAt_trace_im_mul_const (gellMannE a) hEa (su3Mat (S 0) * M) v s).div_const 3
      simpa only [su3Km, su3Mat_mul, Matrix.mul_assoc] using h
    have heM : HasDerivAt (fun τ => su3Em (su3Exp (gellMannE a) hEa τ * v * S 0) M)
        ((gellMannE a * (su3Mat (su3Exp (gellMannE a) hEa s * v * S 0) * M)).trace.re / 3) s := by
      have h := (hasDerivAt_trace_re_mul_const (gellMannE a) hEa (su3Mat (S 0) * M) v s).div_const 3
      simpa only [su3Em, su3Mat_mul, Matrix.mul_assoc] using h
    have hdkM : HasDerivAt (fun τ => (gellMannE a * (su3Mat (su3Exp (gellMannE a) hEa τ * v * S 0) * M)).trace.im / 3)
        ((gellMannE a * gellMannE a * (su3Mat (su3Exp (gellMannE a) hEa s * v * S 0) * M)).trace.im / 3) s := by
      have h := (hasDerivAt_trace_im_B_mul (gellMannE a) hEa (gellMannE a) (su3Mat (S 0) * M) v s).div_const 3
      simpa only [su3Mat_mul, Matrix.mul_assoc] using h
    have hdeM : HasDerivAt (fun τ => (gellMannE a * (su3Mat (su3Exp (gellMannE a) hEa τ * v * S 0) * M)).trace.re / 3)
        ((gellMannE a * gellMannE a * (su3Mat (su3Exp (gellMannE a) hEa s * v * S 0) * M)).trace.re / 3) s := by
      have h := (hasDerivAt_trace_re_B_mul (gellMannE a) hEa (gellMannE a) (su3Mat (S 0) * M) v s).div_const 3
      simpa only [su3Mat_mul, Matrix.mul_assoc] using h
    have h3 : HasDerivAt (fun τ => (gellMannE a * ((su3Mat (su3Exp (gellMannE a) hEa τ * v * S 0) * M) *
        (su3Mat (su3Exp (gellMannE a) hEa τ * v * S 0) * M))).trace.re / 3)
        ((gellMannE a * gellMannE a * ((su3Mat (su3Exp (gellMannE a) hEa s * v * S 0) * M) *
          (su3Mat (su3Exp (gellMannE a) hEa s * v * S 0) * M)) +
          gellMannE a * (su3Mat (su3Exp (gellMannE a) hEa s * v * S 0) * M) * gellMannE a *
          (su3Mat (su3Exp (gellMannE a) hEa s * v * S 0) * M)).trace.re / 3) s := by
      have h := (hasDerivAt_trace_re_B_mul_sq (gellMannE a) hEa (gellMannE a) (su3Mat (S 0) * M) v s).div_const 3
      simpa only [su3Mat_mul, Matrix.mul_assoc] using h
    have htot := ((hkM.const_mul (2 * c1)).mul hdkM).add ((heM.const_mul (2 * c2)).mul hdeM) |>.add (h3.const_mul (2 * c3))
    refine htot.congr_deriv ?_
    dsimp only [ddΦ]; ring
  have hibp := singleLink_laplacian_ibp β S dΦ ddΦ cd cdd hd
  rw [← hibp]
  refine integral_congr_ae (.of_forall fun u => ?_)
  refine congrArg (· * singleLinkWeight β S u) ?_
  set U : G3 := u * S 0
  set A : M3 := su3Mat U * M
  have hstAA : (star A * A).trace.re = 3 * m := by
    dsimp only [A, m]
    calc (star (su3Mat U * M) * (su3Mat U * M)).trace.re
        = (M * ((star (su3Mat U) * su3Mat U) * M)).trace.re := by
            rw [star_mul, hMs]; simp only [Matrix.mul_assoc]
      _ = (M * M).trace.re := by rw [su3Mat_star_mul, Matrix.one_mul]
      _ = 3 * ((M * M).trace.re / 3) := by ring
  obtain ⟨hsum_im2, hsum_re2⟩ := gellMannE_sum_re_im_sq A
  rw [hstAA] at hsum_im2 hsum_re2
  have hsum_E2_im : (∑ a : Fin 8, (gellMannE a * gellMannE a * A).trace.im / 3) = -(8 / 3 : ℝ) * su3Km U M := by
    rw [← Finset.sum_div, ← Complex.im_sum, ← Matrix.trace_sum, ← Finset.sum_mul, gellMannE_sum_sq_eq,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]; unfold su3Km
    simp only [smul_eq_mul, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  have hsum_E2_re : (∑ a : Fin 8, (gellMannE a * gellMannE a * A).trace.re / 3) = -(8 / 3 : ℝ) * su3Em U M := by
    rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, gellMannE_sum_sq_eq,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]; unfold su3Em
    simp only [smul_eq_mul, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  have hsum_A2 : (∑ a : Fin 8, (gellMannE a * gellMannE a * (A * A) + gellMannE a * A * gellMannE a * A).trace.re / 3) =
      -(7 / 3 : ℝ) * su3ReUM2 U M + 3 * (su3Km U M) ^ 2 - 3 * (su3Em U M) ^ 2 := by
    rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, gellMannE_sum_sq_eq, gellMannE_sum_mul_mul A,
      Matrix.smul_mul, Matrix.one_mul, add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
    unfold su3ReUM2 su3Km su3Em
    simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  dsimp only [ddΦ]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ a : Fin 8, ((gellMannE a * A).trace.im / 3) ^ 2) =
      (1 / 6 : ℝ) * m + (1 / 6 : ℝ) * su3ReUM2 U M - (1 / 3 : ℝ) * (su3Em U M) ^ 2 := by
    have : (∑ a : Fin 8, ((gellMannE a * A).trace.im / 3) ^ 2) =
        (1 / 9 : ℝ) * ∑ a : Fin 8, ((gellMannE a * A).trace.im) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, hsum_im2]; unfold su3ReUM2 su3Em; ring
  have h2 : (∑ a : Fin 8, ((gellMannE a * A).trace.re / 3) ^ 2) =
      (1 / 6 : ℝ) * m - (1 / 6 : ℝ) * su3ReUM2 U M - (1 / 3 : ℝ) * (su3Km U M) ^ 2 := by
    have : (∑ a : Fin 8, ((gellMannE a * A).trace.re / 3) ^ 2) =
        (1 / 9 : ℝ) * ∑ a : Fin 8, ((gellMannE a * A).trace.re) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, hsum_re2]; unfold su3ReUM2 su3Km; ring
  rw [h1, h2, hsum_E2_im, hsum_E2_re, hsum_A2]
  ring

/-! ## Section 2: Torus Zero-Diagonal-RP Blocks, `M3Dual` Bridge, Arbitrary-Edge IBP & Depth-1 Schur/Double-SD Bounds on `(2M)⁴` -/

/-! ### 2A. `M3Dual` Real-Ring Evaluation & Exact `1800×` Scaling Bridge from `MMDual` -/

lemma m3_zero_real : (M3Dual.M3Ring.zero (R := ℝ)) = (0 : ℝ) := rfl
lemma m3_one_real : (M3Dual.M3Ring.one (R := ℝ)) = (1 : ℝ) := rfl
lemma m3_add_real (a b : ℝ) : M3Dual.M3Ring.add a b = a + b := rfl
lemma m3_sub_real (a b : ℝ) : M3Dual.M3Ring.sub a b = a - b := rfl
lemma m3_mul_real (a b : ℝ) : M3Dual.M3Ring.mul a b = a * b := rfl
lemma m3_neg_real (a : ℝ) : M3Dual.M3Ring.neg a = -a := rfl
lemma m3_ofInt_real (m : Int) : (M3Dual.M3Ring.ofInt (R := ℝ) m) = (m : ℝ) := rfl
lemma m3_le_real (a b : ℝ) : M3Dual.M3Ring.le a b ↔ a ≤ b := Iff.rfl

private lemma m3_getI_eq_mm_getI (col : List Int) (i : Nat) :
    M3Dual.getI col i = MMDual.getI col i := by
  induction col generalizing i with
  | nil => cases i <;> rfl
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k

lemma evalQuad_m3_real_append (b₁ b₂ : M3Dual.BlkTerms) (col : List Int) (v : Nat → ℝ) :
    M3Dual.evalQuad ℝ (b₁ ++ b₂) col v = M3Dual.evalQuad ℝ b₁ col v + M3Dual.evalQuad ℝ b₂ col v := by
  induction b₁ with
  | nil => simp only [List.nil_append, M3Dual.evalQuad, m3_zero_real, zero_add]
  | cons t rest ih =>
    rcases t with ⟨r, c, j, f⟩
    simp only [List.cons_append, M3Dual.evalQuad, m3_add_real, m3_mul_real, m3_ofInt_real, ih, add_assoc]

lemma evalLin_m3_real_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (eq : M3Dual.LinTerms) (f : Nat → Ω → ℝ) (hf : ∀ j, Integrable (f j) μ) :
    M3Dual.evalLin ℝ eq (fun j => ∫ ω, f j ω ∂μ) = ∫ ω, M3Dual.evalLin ℝ eq (fun j => f j ω) ∂μ := by
  induction eq with
  | nil => simp only [M3Dual.evalLin, m3_zero_real, integral_zero]
  | cons t rest ih =>
    rcases t with ⟨j, a⟩
    simp only [M3Dual.evalLin, m3_add_real, m3_mul_real, m3_ofInt_real]
    have hrest_int : Integrable (fun ω => M3Dual.evalLin ℝ rest (fun k => f k ω)) μ := by
      clear ih
      induction rest with
      | nil => exact integrable_zero _ _ _
      | cons s r ih2 =>
        rcases s with ⟨k, b⟩
        simp only [M3Dual.evalLin, m3_add_real, m3_mul_real, m3_ofInt_real]
        exact ((hf k).const_mul (b : ℝ)).add ih2
    rw [ih, ← integral_const_mul, ← integral_add ((hf j).const_mul (a : ℝ)) hrest_int]

private def scaleBlk (k : Int) (b : MMDual.BlkTerms) : M3Dual.BlkTerms :=
  b.map fun (r, c, j, f) => (r, c, j, k * f)

lemma evalQuad_m3_scaleBlk (k : Int) (b : MMDual.BlkTerms) (col : List Int) (v : Nat → ℝ) :
    M3Dual.evalQuad ℝ (scaleBlk k b) col v = (k : ℝ) * MMDual.evalQuad ℝ b col v := by
  induction b with
  | nil => simp only [scaleBlk, List.map_nil, M3Dual.evalQuad, MMDual.evalQuad, m3_zero_real, mm_zero_real, mul_zero]
  | cons t rest ih =>
    rcases t with ⟨r, c, j, f⟩
    simp only [scaleBlk, List.map_cons, M3Dual.evalQuad, MMDual.evalQuad, m3_add_real, m3_mul_real,
      m3_ofInt_real, mm_add_real, mm_mul_real, mm_ofInt_real, m3_getI_eq_mm_getI]
    change _ + M3Dual.evalQuad ℝ (scaleBlk k rest) col v = _
    rw [ih]; push_cast; ring

private lemma steinerBlksM3_eq_scale :
    M3Dual.steinerBlksM3 = (MMDual.sysABlks.take 12).map (scaleBlk 1800) := by decide

private lemma rExtBlksM3Torus_0_eq_scale :
    M3Dual.rExtBlksM3Torus.getD 0 [] =
      scaleBlk 1800 (MMDual.m0_6x6 1 ++
        (MMDual.lowerPairs 6).flatMap (fun (i, j) => MMDual.symTerm i j (MMDual.rExtVar i j) 40)) := by
  decide

private lemma rExtBlksM3Torus_1_eq_scale :
    M3Dual.rExtBlksM3Torus.getD 1 [] = scaleBlk 1800 (MMDual.sysABlks.getD 13 []) := by decide

lemma rExtBlksM3InfVol_0_eq_scale :
    M3Dual.rExtBlksM3InfVol.getD 0 [] = scaleBlk 1800 (MMDual.sysABlks.getD 12 []) := by decide

lemma rExtBlksM3InfVol_1_eq_scale :
    M3Dual.rExtBlksM3InfVol.getD 1 [] = scaleBlk 1800 (MMDual.sysABlks.getD 13 []) := by decide

private lemma m3_boxBound_eq_mm (j : Nat) : M3Dual.boxBoundM3 j = MMDual.sysABox j := rfl

/-! ### 2B. Unconditional Zero-Diagonal-RP Periodic-Torus `M_0 + R_ext ⪰ 0`, `12×12` Site-RP Block & Exact 6 MM Equations (`bcent : ℕ`) -/

/-- **Theorem 2.1 (Unconditional Periodic-Torus Zero-Diagonal-RP `star(e_0)` Gram Positivity `M_0 + R_ext ⪰ 0`):**
For EVERY even torus `(2M)⁴` (`M : ℕ+`), EVERY `β : ℝ`, and EVERY `col : List Int`,
`0 ≤ (1/6) E[(1/3) Re Tr((∑_{α : Fin 6} linCombMM col (torusPlaq M U α))²)] = cᵀ (M_0 + R_ext) c`,
giving BOTH `rExtBlksM3Torus` blocks (`M_0 + R_ext ⪰ 0` and `5 M_0 - R_ext ⪰ 0`) with ZERO Diagonal-RP! -/
theorem wilsonTorus_m0_add_rext_psd (M : ℕ+) (β : ℝ) (col : List Int) :
    ∀ blk ∈ M3Dual.rExtBlksM3Torus,
      0 ≤ M3Dual.evalQuad ℝ blk col (torusSysAVec M β) := by
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  -- First show `0 ≤ qM0 + qRExt` directly from `E[((∑ α, A α)²) / 3] ≥ 0` via `B_3` symmetry!
  have hsum_psd :
      0 ≤ MMDual.evalQuad ℝ
        (MMDual.m0_6x6 1 ++
          (MMDual.lowerPairs 6).flatMap (fun (i, j) => MMDual.symTerm i j (MMDual.rExtVar i j) 40))
        col (torusSysAVec M β) := by
    let A (α : Fin 6) (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
      linCombMM col (torusPlaq M U α)
    have cA (α : Fin 6) : Continuous (A α) := (linCombMM_continuous col).comp (torusPlaq_continuous M α)
    let Atot (U : Configuration su3GaugeGroup (evenSide M)) : M3 := ∑ α : Fin 6, A α U
    have cAtot : Continuous Atot := continuous_finsetSum _ fun α _ => cA α
    have hAtot_star (U : Configuration su3GaugeGroup (evenSide M)) : star (Atot U) = Atot U := by
      dsimp only [Atot]; rw [star_sum]; exact Finset.sum_congr rfl fun α _ => linCombMM_star col _
    have hAtot_nn : 0 ≤ torusExpect M β (fun U => (Atot U * Atot U).trace.re / 3) :=
      torusExpect_nonneg M β fun U => div_nonneg (herm_sq_trace_re_nonneg _ (hAtot_star U)) (by norm_num)
    -- Every `B_3` symmetry preserves `Atot U` pointwise!
    have hAtot_refl1 (U : Configuration su3GaugeGroup (evenSide M)) : Atot (reflectConfig 1 U) = Atot U := by
      dsimp only [Atot, A]; rw [Fin.sum_univ_six, Fin.sum_univ_six]
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := torusPlaq_reflect1 M U
      rw [h0, h1, h2, h3, h4, h5]; abel
    have hAtot_swap12 (U : Configuration su3GaugeGroup (evenSide M)) :
        Atot (permConfig (Equiv.swap 1 2) U) = Atot U := by
      dsimp only [Atot, A]; rw [Fin.sum_univ_six, Fin.sum_univ_six]
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := torusPlaq_swap12 M U
      rw [h0, h1, h2, h3, h4, h5]; abel
    have hAtot_swap13 (U : Configuration su3GaugeGroup (evenSide M)) :
        Atot (permConfig (Equiv.swap 1 3) U) = Atot U := by
      dsimp only [Atot, A]; rw [Fin.sum_univ_six, Fin.sum_univ_six]
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := torusPlaq_swap13 M U
      rw [h0, h1, h2, h3, h4, h5]; abel
    have cPair (α : Fin 6) : Continuous (fun U => (A α U * Atot U).trace.re / 3) :=
      (Complex.continuous_re.comp (((cA α).mul cAtot).matrix_trace)).div_const 3
    have hrow_eq (α : Fin 6) :
        torusExpect M β (fun U => (A α U * Atot U).trace.re / 3) =
        torusExpect M β (fun U => (A 0 U * Atot U).trace.re / 3) := by
      rw [torusExpect_eq_div M β (cPair α), torusExpect_eq_div M β (cPair 0)]
      refine congrArg (· / torusZ M β) ?_
      rcases α with ⟨k, hk⟩
      interval_cases k
      · rfl
      · calc wilsonInt M β (fun U => (A 1 U * Atot U).trace.re / 3)
            = wilsonInt M β (fun U => (A 0 (reflectConfig 1 U) * Atot (reflectConfig 1 U)).trace.re / 3) :=
                congrArg (wilsonInt M β) (funext fun U => by
                  dsimp only [A]; rw [(torusPlaq_reflect1 M U).1, hAtot_refl1])
          _ = wilsonInt M β (fun U => (A 0 U * Atot U).trace.re / 3) :=
                wilsonInt_reflectConfig M β 1 (fun U => (A 0 U * Atot U).trace.re / 3)
      · calc wilsonInt M β (fun U => (A 2 U * Atot U).trace.re / 3)
            = wilsonInt M β (fun U => (A 0 (permConfig (Equiv.swap 1 2) U) * Atot (permConfig (Equiv.swap 1 2) U)).trace.re / 3) :=
                congrArg (wilsonInt M β) (funext fun U => by
                  dsimp only [A]; rw [(torusPlaq_swap12 M U).1, hAtot_swap12])
          _ = wilsonInt M β (fun U => (A 0 U * Atot U).trace.re / 3) :=
                wilsonInt_permConfig M β (Equiv.swap 1 2) (fun U => (A 0 U * Atot U).trace.re / 3)
      · calc wilsonInt M β (fun U => (A 3 U * Atot U).trace.re / 3)
            = wilsonInt M β (fun U => (A 1 (permConfig (Equiv.swap 1 2) U) * Atot (permConfig (Equiv.swap 1 2) U)).trace.re / 3) :=
                congrArg (wilsonInt M β) (funext fun U => by
                  dsimp only [A]; rw [(torusPlaq_swap12 M U).2.1, hAtot_swap12])
          _ = wilsonInt M β (fun U => (A 1 U * Atot U).trace.re / 3) :=
                wilsonInt_permConfig M β (Equiv.swap 1 2) (fun U => (A 1 U * Atot U).trace.re / 3)
          _ = wilsonInt M β (fun U => (A 0 (reflectConfig 1 U) * Atot (reflectConfig 1 U)).trace.re / 3) :=
                congrArg (wilsonInt M β) (funext fun U => by
                  dsimp only [A]; rw [(torusPlaq_reflect1 M U).1, hAtot_refl1])
          _ = wilsonInt M β (fun U => (A 0 U * Atot U).trace.re / 3) :=
                wilsonInt_reflectConfig M β 1 (fun U => (A 0 U * Atot U).trace.re / 3)
      · calc wilsonInt M β (fun U => (A 4 U * Atot U).trace.re / 3)
            = wilsonInt M β (fun U => (A 0 (permConfig (Equiv.swap 1 3) U) * Atot (permConfig (Equiv.swap 1 3) U)).trace.re / 3) :=
                congrArg (wilsonInt M β) (funext fun U => by
                  dsimp only [A]; rw [(torusPlaq_swap13 M U).1, hAtot_swap13])
          _ = wilsonInt M β (fun U => (A 0 U * Atot U).trace.re / 3) :=
                wilsonInt_permConfig M β (Equiv.swap 1 3) (fun U => (A 0 U * Atot U).trace.re / 3)
      · calc wilsonInt M β (fun U => (A 5 U * Atot U).trace.re / 3)
            = wilsonInt M β (fun U => (A 1 (permConfig (Equiv.swap 1 3) U) * Atot (permConfig (Equiv.swap 1 3) U)).trace.re / 3) :=
                congrArg (wilsonInt M β) (funext fun U => by
                  dsimp only [A]; rw [(torusPlaq_swap13 M U).2.1, hAtot_swap13])
          _ = wilsonInt M β (fun U => (A 1 U * Atot U).trace.re / 3) :=
                wilsonInt_permConfig M β (Equiv.swap 1 3) (fun U => (A 1 U * Atot U).trace.re / 3)
          _ = wilsonInt M β (fun U => (A 0 (reflectConfig 1 U) * Atot (reflectConfig 1 U)).trace.re / 3) :=
                congrArg (wilsonInt M β) (funext fun U => by
                  dsimp only [A]; rw [(torusPlaq_reflect1 M U).1, hAtot_refl1])
          _ = wilsonInt M β (fun U => (A 0 U * Atot U).trace.re / 3) :=
                wilsonInt_reflectConfig M β 1 (fun U => (A 0 U * Atot U).trace.re / 3)
    have htot_eq : torusExpect M β (fun U => (Atot U * Atot U).trace.re / 3) =
        6 * torusExpect M β (fun U => (A 0 U * Atot U).trace.re / 3) := by
      have hexp (U : Configuration su3GaugeGroup (evenSide M)) :
          (Atot U * Atot U).trace.re / 3 = ∑ α : Fin 6, (A α U * Atot U).trace.re / 3 := by
        dsimp only [Atot]; rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
      unfold torusExpect; simp_rw [hexp]
      rw [integral_finsetSum (f := fun (α : Fin 6) (U : Configuration su3GaugeGroup (evenSide M)) =>
          (A α U * Atot U).trace.re / 3) Finset.univ fun α _ =>
          (cPair α).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
      change ∑ α : Fin 6, torusExpect M β (fun U => (A α U * Atot U).trace.re / 3) =
        6 * torusExpect M β (fun U => (A 0 U * Atot U).trace.re / 3)
      simp_rw [hrow_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hrow0_nn : 0 ≤ torusExpect M β (fun U => (A 0 U * Atot U).trace.re / 3) := by linarith
    -- Express `MMDual.evalQuad ℝ (m0_6x6 1 ++ rExt 40) col (torusSysAVec M β) = 40 * E[(A 0 * Atot).trace.re / 3]`!
    have hm0_eq : MMDual.evalQuad ℝ (MMDual.m0_6x6 1) col (torusSysAVec M β) =
        40 * torusExpect M β (fun U => (A 0 U * A 0 U).trace.re / 3) := by
      have hq := evalQuad_real_integral (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar)
        (MMDual.m0_6x6 1) col (fun j U => sysAEntry (torusStaple M U) j (U (0, 0)))
        (fun j => ((by
          unfold sysAEntry; split_ifs
          · match j with
            | 0 => exact continuous_const
            | 1 => exact su3X_continuous.comp (torusPlaq_continuous M 0)
            | 2 => exact (su3X_continuous.pow 2).comp (torusPlaq_continuous M 0)
            | 3 => exact (su3Y_continuous.pow 2).comp (torusPlaq_continuous M 0)
            | 4 => exact (su3X_continuous.pow 3).comp (torusPlaq_continuous M 0)
            | 5 => exact (su3X_continuous.mul (su3Y_continuous.pow 2)).comp (torusPlaq_continuous M 0)
            | 6 => exact (su3X_continuous.pow 4).comp (torusPlaq_continuous M 0)
            | 7 => exact ((su3X_continuous.pow 2).mul (su3Y_continuous.pow 2)).comp (torusPlaq_continuous M 0)
            | 8 => exact (su3Y_continuous.pow 4).comp (torusPlaq_continuous M 0)
            | 9 => exact (su3X_continuous.pow 5).comp (torusPlaq_continuous M 0)
            | 10 => exact ((su3X_continuous.pow 3).mul (su3Y_continuous.pow 2)).comp (torusPlaq_continuous M 0)
            | 11 => exact (su3X_continuous.mul (su3Y_continuous.pow 4)).comp (torusPlaq_continuous M 0)
            | 12 => exact (su3X_continuous.pow 6).comp (torusPlaq_continuous M 0)
            | 13 => exact ((su3X_continuous.pow 4).mul (su3Y_continuous.pow 2)).comp (torusPlaq_continuous M 0)
            | 14 => exact ((su3X_continuous.pow 2).mul (su3Y_continuous.pow 4)).comp (torusPlaq_continuous M 0)
            | 15 => exact (su3Y_continuous.pow 6).comp (torusPlaq_continuous M 0)
            | _ + 16 => exact continuous_const
          · match j - 16 with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 =>
              exact continuous_finsetSum _ fun α _ =>
                (Complex.continuous_re.comp (((mmBasis_continuous _).comp (torusPlaq_continuous M 0)).mul
                  ((mmBasis_continuous _).comp (torusPlaq_continuous M α.succ))).matrix_trace).div_const 3
            | _ + 21 => exact continuous_const : Continuous _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      change MMDual.evalQuad ℝ (MMDual.m0_6x6 1) col (fun j => ∫ U, sysAEntry (torusStaple M U) j (U (0, 0))
          ∂wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) = _
      rw [hq, ← torusExpect_const_mul]
      refine congrArg (torusExpect M β) (funext fun U => ?_)
      have hmatch : MMDual.evalQuad ℝ (MMDual.m0_6x6 1) col (fun j => sysAEntry (torusStaple M U) j (U (0, 0))) =
          MMDual.evalQuad ℝ (MMDual.m0_6x6 1) col (fun j => plaqMon j (torusPlaq M U 0)) := by
        have hlt : (MMDual.m0_6x6 1).all (fun t => decide (t.2.2.1 < 16)) = true := by decide
        generalize MMDual.m0_6x6 1 = blk at hlt ⊢
        induction blk with
        | nil => rfl
        | cons t rest ih =>
          rcases t with ⟨r, c, j, f⟩
          simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hlt
          simp only [MMDual.evalQuad, mm_add_real, mm_mul_real, mm_ofInt_real, ih hlt.2]
          unfold sysAEntry; rw [if_pos hlt.1]; rfl
      rw [hmatch, su3_m0_6x6_quad_eq 1 col (torusPlaq M U 0)]
      dsimp only [A, linCombMM]; push_cast; ring
    have hrext_eq : MMDual.evalQuad ℝ
          ((MMDual.lowerPairs 6).flatMap (fun (i, j) => MMDual.symTerm i j (MMDual.rExtVar i j) 40))
          col (torusSysAVec M β) =
        40 * torusExpect M β (fun U => (A 0 U * ∑ α : Fin 5, A α.succ U).trace.re / 3) := by
      rw [evalQuad_rExt_block 40 col (torusSysAVec M β) (torusRExt M β) (torusRExt_symm M β)
        (torusSysAVec_rExt M β)]
      push_cast; congr 1
      have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
          (A 0 U * ∑ α : Fin 5, A α.succ U).trace.re / 3 =
          ∑ r : Fin 6, ∑ c : Fin 6, (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) *
            singleLinkExt (torusStaple M U) r c (U (0, 0)) := by
        rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
        have h1 (α : Fin 5) : (A 0 U * A α.succ U).trace.re / 3 =
            ∑ r : Fin 6, ∑ c : Fin 6, (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) *
              ((mmBasis r (torusPlaq M U 0) * mmBasis c (torusPlaq M U α.succ)).trace.re / 3) :=
          linCombMM_inner_eq col (torusPlaq M U 0) (torusPlaq M U α.succ)
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        unfold singleLinkExt; rw [Finset.mul_sum]; rfl
      have cSLE (r c : Fin 6) : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
          singleLinkExt (torusStaple M U) r c (U (0, 0))) := by
        unfold singleLinkExt
        exact continuous_finsetSum (Finset.univ : Finset (Fin 5)) fun α _ =>
          (Complex.continuous_re.comp (((mmBasis_continuous r).comp (torusPlaq_continuous M 0)).mul
            ((mmBasis_continuous c).comp (torusPlaq_continuous M α.succ))).matrix_trace).div_const 3
      unfold torusExpect; simp_rw [hpt]
      rw [integral_finsetSum (f := fun (r : Fin 6) (U : Configuration su3GaugeGroup (evenSide M)) =>
          ∑ c : Fin 6, (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) *
            singleLinkExt (torusStaple M U) r c (U (0, 0)))
        Finset.univ fun r _ => (continuous_finsetSum (Finset.univ : Finset (Fin 6)) fun c _ =>
          continuous_const.mul (cSLE r c)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [integral_finsetSum (f := fun (c : Fin 6) (U : Configuration su3GaugeGroup (evenSide M)) =>
          (MMDual.getI col r.val : ℝ) * (MMDual.getI col c.val : ℝ) *
            singleLinkExt (torusStaple M U) r c (U (0, 0)))
        Finset.univ fun c _ => (continuous_const.mul (cSLE r c)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_const_mul]; rfl
    rw [evalQuad_real_append, hm0_eq, hrext_eq]
    have hsplit : torusExpect M β (fun U => (A 0 U * Atot U).trace.re / 3) =
        torusExpect M β (fun U => (A 0 U * A 0 U).trace.re / 3) +
        torusExpect M β (fun U => (A 0 U * ∑ α : Fin 5, A α.succ U).trace.re / 3) := by
      have h1 (U : Configuration su3GaugeGroup (evenSide M)) :
          (A 0 U * Atot U).trace.re / 3 =
          (A 0 U * A 0 U).trace.re / 3 + (A 0 U * ∑ α : Fin 5, A α.succ U).trace.re / 3 := by
        have hAt : Atot U = A 0 U + ∑ α : Fin 5, A α.succ U := Fin.sum_univ_succ (fun α : Fin 6 => A α U)
        rw [hAt, mul_add, Matrix.trace_add, Complex.add_re, add_div]
      rw [← torusExpect_add M β
        (F := fun U => (A 0 U * A 0 U).trace.re / 3)
        (G := fun U => (A 0 U * ∑ α : Fin 5, A α.succ U).trace.re / 3)
        ((Complex.continuous_re.comp (((cA 0).mul (cA 0)).matrix_trace)).div_const 3)
        ((Complex.continuous_re.comp (((cA 0).mul (continuous_finsetSum (Finset.univ : Finset (Fin 5)) fun α _ => cA α.succ)).matrix_trace)).div_const 3)]
      exact congrArg (torusExpect M β) (funext h1)
    linarith
  intro blk hblk
  have hmem : blk = M3Dual.rExtBlksM3Torus.getD 0 [] ∨ blk = M3Dual.rExtBlksM3Torus.getD 1 [] := by
    simp only [M3Dual.rExtBlksM3Torus, List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hmem with rfl | rfl
  · rw [rExtBlksM3Torus_0_eq_scale, evalQuad_m3_scaleBlk]
    exact mul_nonneg (by norm_num) hsum_psd
  · rw [rExtBlksM3Torus_1_eq_scale, evalQuad_m3_scaleBlk]
    exact mul_nonneg (by norm_num) (wilsonTorus_site_osrp_and_loewner_ceiling M β col).2.2.2.2

/-- **Theorem 2.2 (Bonus Unconditional `12×12` Site-RP Schur Block `[[R_opp, R_orth], [R_orthᵀ, M_0]] ⪰ 0` on `(2M)⁴`):**
For EVERY `M : ℕ+`, EVERY `β : ℝ`, and ALL independent vectors `c₁, c₂ : List Int`,
`0 ≤ c₁ᵀ R_opp c₁ + 2 c₁ᵀ R_orth c₂ + c₂ᵀ M_0 c₂` directly from Site-Hyperplane OS-RP! -/
theorem wilsonTorus_site_rp_12x12_orth_opp_psd (M : ℕ+) (β : ℝ) (c₁ c₂ : List Int) :
    0 ≤ (∑ r : Fin 6, ∑ c : Fin 6, (M3Dual.getI c₁ r.val : ℝ) * (M3Dual.getI c₁ c.val : ℝ) * torusRSite M β r c) +
      2 * (∑ r : Fin 6, ∑ c : Fin 6, (M3Dual.getI c₁ r.val : ℝ) * (M3Dual.getI c₂ c.val : ℝ) * torusRDiag M β r c) +
      torusExpect M β (fun U => (linCombMM c₂ (torusPlaq M U 0) * linCombMM c₂ (torusPlaq M U 0)).trace.re / 3) := by
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  let A (U : Configuration su3GaugeGroup (evenSide M)) : M3 := linCombMM c₁ (torusPlaq M U 0)
  let A1 (U : Configuration su3GaugeGroup (evenSide M)) : M3 := linCombMM c₁ (torusPlaq M U 1)
  let B (U : Configuration su3GaugeGroup (evenSide M)) : M3 := linCombMM c₂ (torusPlaq M U 2)
  have cA : Continuous A := (linCombMM_continuous c₁).comp (torusPlaq_continuous M 0)
  have cA1 : Continuous A1 := (linCombMM_continuous c₁).comp (torusPlaq_continuous M 1)
  have cB : Continuous B := (linCombMM_continuous c₂).comp (torusPlaq_continuous M 2)
  have hAB_indep (U V : Configuration su3GaugeGroup (evenSide M))
      (h : ∀ e, ¬ isRightEdge M 1 e → U e = V e) :
      torusPlaq M U 0 = torusPlaq M V 0 ∧ torusPlaq M U 2 = torusPlaq M V 2 := by
    have hM : 0 < M.val := M.pos
    have hlt1 : (1 : ZMod (evenSide M).val).val = 1 := by
      have h2 : 1 < (evenSide M).val := by dsimp [evenSide]; omega
      exact ZMod.val_one'' h2.ne'
    have hnr (x : Site (evenSide M)) (ν : Axis) (h1 : ν = 1 → (x 1).val < M.val)
        (h2 : ν ≠ 1 → (x 1).val ≤ M.val) : U (x, ν) = V (x, ν) := by
      apply h (x, ν); unfold isRightEdge; push Not; exact ⟨h1, h2⟩
    constructor
    · unfold torusPlaq torusStaple
      rw [hnr 0 0 (fun hc => absurd hc (by decide)) (fun _ => by simp only [Pi.zero_apply, ZMod.val_zero, zero_le]),
        hnr (Pi.single 0 1) 1 (fun _ => by simp only [Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 0), ZMod.val_zero, hM])
          (fun hc => absurd rfl hc),
        hnr (Pi.single 1 1) 0 (fun hc => absurd hc (by decide))
          (fun _ => by simp only [Pi.single_eq_same, hlt1]; omega),
        hnr 0 1 (fun _ => by simp only [Pi.zero_apply, ZMod.val_zero, hM]) (fun hc => absurd rfl hc)]
    · unfold torusPlaq torusStaple
      rw [hnr 0 0 (fun hc => absurd hc (by decide)) (fun _ => by simp only [Pi.zero_apply, ZMod.val_zero, zero_le]),
        hnr (Pi.single 0 1) 2 (fun hc => absurd hc (by decide))
          (fun _ => by simp only [Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 0), ZMod.val_zero, zero_le]),
        hnr (Pi.single 2 1) 0 (fun hc => absurd hc (by decide))
          (fun _ => by simp only [Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 2), ZMod.val_zero, zero_le]),
        hnr 0 2 (fun hc => absurd hc (by decide)) (fun _ => by simp only [Pi.zero_apply, ZMod.val_zero, zero_le])]
  have hentry_nn (a b : Fin 3) :
      0 ≤ torusExpect M β (fun U =>
          ((A U a b).re + (B U a b).re) * ((A1 U a b).re + (B U a b).re) +
          ((A U a b).im + (B U a b).im) * ((A1 U a b).im + (B U a b).im)) := by
    let Φre : Configuration su3GaugeGroup (evenSide M) → ℝ := fun U => (A U a b).re + (B U a b).re
    let Φim : Configuration su3GaugeGroup (evenSide M) → ℝ := fun U => (A U a b).im + (B U a b).im
    have cRe : Continuous Φre := (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp cA))).add
      (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp cB)))
    have cIm : Continuous Φim := (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp cA))).add
      (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp cB)))
    have hRe_ind : ∀ U V, (∀ e, ¬ isRightEdge M 1 e → U e = V e) → Φre U = Φre V := fun U V h => by
      obtain ⟨h0, h2⟩ := hAB_indep U V h; simp only [Φre, A, B, h0, h2]
    have hIm_ind : ∀ U V, (∀ e, ¬ isRightEdge M 1 e → U e = V e) → Φim U = Φim V := fun U V h => by
      obtain ⟨h0, h2⟩ := hAB_indep U V h; simp only [Φim, A, B, h0, h2]
    have hr1 := site_hyperplane_rp_nonneg M 1 β cRe hRe_ind
    have hr2 := site_hyperplane_rp_nonneg M 1 β cIm hIm_ind
    have hrfRe (U : Configuration su3GaugeGroup (evenSide M)) : Φre (reflectConfig 1 U) = (A1 U a b).re + (B U a b).re := by
      simp only [Φre, A, A1, B, (torusPlaq_reflect1 M U).1, (torusPlaq_reflect1 M U).2.2.1]
    have hrfIm (U : Configuration su3GaugeGroup (evenSide M)) : Φim (reflectConfig 1 U) = (A1 U a b).im + (B U a b).im := by
      simp only [Φim, A, A1, B, (torusPlaq_reflect1 M U).1, (torusPlaq_reflect1 M U).2.2.1]
    simp_rw [hrfRe] at hr1; simp_rw [hrfIm] at hr2
    have c1 : Continuous (fun U => Φre U * ((A1 U a b).re + (B U a b).re)) :=
      cRe.mul ((Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp cA1))).add
        (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp cB))))
    have c2 : Continuous (fun U => Φim U * ((A1 U a b).im + (B U a b).im)) :=
      cIm.mul ((Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp cA1))).add
        (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp cB))))
    rw [torusExpect_add M β c1 c2, torusExpect_eq_div M β c1, torusExpect_eq_div M β c2]
    exact add_nonneg (div_nonneg hr1 (le_of_lt (torusZ_pos M β))) (div_nonneg hr2 (le_of_lt (torusZ_pos M β)))
  have htr_nn : 0 ≤ torusExpect M β (fun U => ((A U + B U) * (A1 U + B U)).trace.re / 3) := by
    have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
        ((A U + B U) * (A1 U + B U)).trace.re / 3 =
        (1 / 3 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
          (((A U a b).re + (B U a b).re) * ((A1 U a b).re + (B U a b).re) +
           ((A U a b).im + (B U a b).im) * ((A1 U a b).im + (B U a b).im)) := by
      have hst : star (A1 U + B U) = A1 U + B U := by
        rw [star_add, linCombMM_star, linCombMM_star]
      have hba (a b : Fin 3) : (A1 U + B U) b a = starRingEnd ℂ ((A1 U + B U) a b) := by
        have := congrFun (congrFun hst b) a
        simpa only [Matrix.star_apply, Complex.star_def] using this.symm
      rw [Matrix.trace, Complex.re_sum, div_eq_inv_mul, ← one_div]
      refine congrArg ((1 / 3 : ℝ) * ·) (Finset.sum_congr rfl fun a _ => ?_)
      simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hba a b]
      simp only [Matrix.add_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hpt, torusExpect_const_mul]
    refine mul_nonneg (by norm_num) ?_
    unfold torusExpect
    have cEnt (a b : Fin 3) : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
        ((A U a b).re + (B U a b).re) * ((A1 U a b).re + (B U a b).re) +
        ((A U a b).im + (B U a b).im) * ((A1 U a b).im + (B U a b).im)) :=
      (((Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp cA))).add
        (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp cB)))).mul
       ((Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp cA1))).add
        (Complex.continuous_re.comp ((continuous_apply b).comp ((continuous_apply a).comp cB))))).add
      (((Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp cA))).add
        (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp cB)))).mul
       ((Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp cA1))).add
        (Complex.continuous_im.comp ((continuous_apply b).comp ((continuous_apply a).comp cB)))))
    rw [integral_finsetSum (f := fun (a : Fin 3) (U : Configuration su3GaugeGroup (evenSide M)) =>
        ∑ b : Fin 3, (((A U a b).re + (B U a b).re) * ((A1 U a b).re + (B U a b).re) +
          ((A U a b).im + (B U a b).im) * ((A1 U a b).im + (B U a b).im)))
      Finset.univ fun a _ => (continuous_finsetSum (Finset.univ : Finset (Fin 3)) fun b _ => cEnt a b).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_nonneg fun a _ => ?_
    rw [integral_finsetSum (f := fun (b : Fin 3) (U : Configuration su3GaugeGroup (evenSide M)) =>
        ((A U a b).re + (B U a b).re) * ((A1 U a b).re + (B U a b).re) +
        ((A U a b).im + (B U a b).im) * ((A1 U a b).im + (B U a b).im))
      Finset.univ fun b _ => (cEnt a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    exact Finset.sum_nonneg fun b _ => hentry_nn a b
  -- Expand `(A + B) * (A1 + B) = A A1 + A B + B A1 + B B` and identify each expectation!
  have hexp_pt (U : Configuration su3GaugeGroup (evenSide M)) :
      ((A U + B U) * (A1 U + B U)).trace.re / 3 =
      ((A U * A1 U).trace.re / 3 + (A U * B U).trace.re / 3) +
      ((B U * A1 U).trace.re / 3 + (B U * B U).trace.re / 3) := by
    rw [add_mul, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    simp only [Complex.add_re]; ring
  simp_rw [hexp_pt] at htr_nn
  have cAA1 : Continuous (fun U => (A U * A1 U).trace.re / 3) := (Complex.continuous_re.comp ((cA.mul cA1).matrix_trace)).div_const 3
  have cAB : Continuous (fun U => (A U * B U).trace.re / 3) := (Complex.continuous_re.comp ((cA.mul cB).matrix_trace)).div_const 3
  have cBA1 : Continuous (fun U => (B U * A1 U).trace.re / 3) := (Complex.continuous_re.comp ((cB.mul cA1).matrix_trace)).div_const 3
  have cBB : Continuous (fun U => (B U * B U).trace.re / 3) := (Complex.continuous_re.comp ((cB.mul cB).matrix_trace)).div_const 3
  rw [torusExpect_add M β
      (F := fun U => (A U * A1 U).trace.re / 3 + (A U * B U).trace.re / 3)
      (G := fun U => (B U * A1 U).trace.re / 3 + (B U * B U).trace.re / 3)
      (cAA1.add cAB) (cBA1.add cBB),
    torusExpect_add M β (F := fun U => (A U * A1 U).trace.re / 3) (G := fun U => (A U * B U).trace.re / 3) cAA1 cAB,
    torusExpect_add M β (F := fun U => (B U * A1 U).trace.re / 3) (G := fun U => (B U * B U).trace.re / 3) cBA1 cBB] at htr_nn
  have hBA1_eq : torusExpect M β (fun U => (B U * A1 U).trace.re / 3) =
      torusExpect M β (fun U => (A U * B U).trace.re / 3) := by
    rw [torusExpect_eq_div M β cBA1, torusExpect_eq_div M β cAB]
    refine congrArg (· / torusZ M β) ?_
    calc wilsonInt M β (fun U => (B U * A1 U).trace.re / 3)
        = wilsonInt M β (fun U => (A (reflectConfig 1 U) * B (reflectConfig 1 U)).trace.re / 3) :=
            congrArg (wilsonInt M β) (funext fun U => by
              dsimp only [A, A1, B]; rw [(torusPlaq_reflect1 M U).1, (torusPlaq_reflect1 M U).2.2.1, Matrix.trace_mul_comm])
      _ = wilsonInt M β (fun U => (A U * B U).trace.re / 3) :=
            wilsonInt_reflectConfig M β 1 (fun U => (A U * B U).trace.re / 3)
  have hBB_eq : torusExpect M β (fun U => (B U * B U).trace.re / 3) =
      torusExpect M β (fun U => (linCombMM c₂ (torusPlaq M U 0) * linCombMM c₂ (torusPlaq M U 0)).trace.re / 3) :=
    torusExpect_torusPlaq_eq M β
      ((Complex.continuous_re.comp (((linCombMM_continuous c₂).mul (linCombMM_continuous c₂)).matrix_trace)).div_const 3) 2
  have hlin_inner (k₁ k₂ : List Int) (α γ : Fin 6) :
      torusExpect M β (fun U => (linCombMM k₁ (torusPlaq M U α) * linCombMM k₂ (torusPlaq M U γ)).trace.re / 3) =
      ∑ r : Fin 6, ∑ c : Fin 6, (M3Dual.getI k₁ r.val : ℝ) * (M3Dual.getI k₂ c.val : ℝ) *
        torusExpect M β (fun U => (mmBasis r (torusPlaq M U α) * mmBasis c (torusPlaq M U γ)).trace.re / 3) := by
    have hpt (U : Configuration su3GaugeGroup (evenSide M)) :
        (linCombMM k₁ (torusPlaq M U α) * linCombMM k₂ (torusPlaq M U γ)).trace.re / 3 =
        ∑ r : Fin 6, ∑ c : Fin 6, (M3Dual.getI k₁ r.val : ℝ) * (M3Dual.getI k₂ c.val : ℝ) *
          ((mmBasis r (torusPlaq M U α) * mmBasis c (torusPlaq M U γ)).trace.re / 3) := by
      unfold linCombMM
      rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        m3_getI_eq_mm_getI, m3_getI_eq_mm_getI]
      simp only [smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    unfold torusExpect; simp_rw [hpt]
    have cPairM (r c : Fin 6) : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
        (mmBasis r (torusPlaq M U α) * mmBasis c (torusPlaq M U γ)).trace.re / 3) :=
      (Complex.continuous_re.comp (((mmBasis_continuous r).comp (torusPlaq_continuous M α)).mul
        ((mmBasis_continuous c).comp (torusPlaq_continuous M γ))).matrix_trace).div_const 3
    rw [integral_finsetSum (f := fun (r : Fin 6) (U : Configuration su3GaugeGroup (evenSide M)) =>
        ∑ c : Fin 6, (M3Dual.getI k₁ r.val : ℝ) * (M3Dual.getI k₂ c.val : ℝ) *
          ((mmBasis r (torusPlaq M U α) * mmBasis c (torusPlaq M U γ)).trace.re / 3))
      Finset.univ fun r _ => (continuous_finsetSum (Finset.univ : Finset (Fin 6)) fun c _ =>
        continuous_const.mul (cPairM r c)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum (f := fun (c : Fin 6) (U : Configuration su3GaugeGroup (evenSide M)) =>
        (M3Dual.getI k₁ r.val : ℝ) * (M3Dual.getI k₂ c.val : ℝ) *
          ((mmBasis r (torusPlaq M U α) * mmBasis c (torusPlaq M U γ)).trace.re / 3))
      Finset.univ fun c _ => (continuous_const.mul (cPairM r c)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    exact Finset.sum_congr rfl fun c _ => integral_const_mul _ _
  have hAA1_eq : torusExpect M β (fun U => (A U * A1 U).trace.re / 3) =
      ∑ r : Fin 6, ∑ c : Fin 6, (M3Dual.getI c₁ r.val : ℝ) * (M3Dual.getI c₁ c.val : ℝ) * torusRSite M β r c :=
    hlin_inner c₁ c₁ 0 1
  have hAB_eq : torusExpect M β (fun U => (A U * B U).trace.re / 3) =
      ∑ r : Fin 6, ∑ c : Fin 6, (M3Dual.getI c₁ r.val : ℝ) * (M3Dual.getI c₂ c.val : ℝ) * torusRDiag M β r c :=
    hlin_inner c₁ c₂ 0 2
  rw [hBA1_eq, hBB_eq, hAA1_eq, hAB_eq] at htr_nn
  linarith

private theorem singleLink_casimir_ibp_re_m3 (β : ℝ) (S : Fin 6 → G3)
    (f : G3 → ℝ) (df : Fin 8 → G3 → ℝ)
    (cf : Continuous f) (cdf : ∀ a, Continuous (df a))
    (hf : ∀ a v s, HasDerivAt (fun τ => f (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
      (df a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) s) :
    (∫ u : G3,
      ((∑ a : Fin 8, df a u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3)) -
       (8 / 3 : ℝ) * f u * su3X (u * S 0) +
       f u * (β / 9) * ∑ α : Fin 6, (su3K (u * S 0) * su3K (u * S α)).trace.re) *
      singleLinkWeight β S u ∂su3Haar) = 0 := by
  have ha_zero (a : Fin 8) :
      (∫ u : G3,
        (df a u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) +
         f u * ((gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re / 3) +
         f u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) *
           (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
        singleLinkWeight β S u ∂su3Haar) = 0 := by
    let F : G3 → ℝ := fun u => f u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) * singleLinkWeight β S u
    let F' : G3 → ℝ := fun u =>
      (df a u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) +
       f u * ((gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re / 3) +
       f u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) *
         (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
      singleLinkWeight β S u
    have c1 : Continuous (fun u : G3 => (gellMannE a * su3Mat (u * S 0)).trace.re / 3) :=
      (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3
    have c2 : Continuous (fun u : G3 => (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re / 3) :=
      (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3
    have c3 : Continuous (fun u : G3 => β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3) :=
      continuous_const.mul (continuous_finsetSum _ fun α _ =>
        (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3)
    exact su3_haar_ibp (gellMannE a) (gellMannE_mem_su3 a) ((cf.mul c1).mul (singleLinkWeight_continuous β S))
      ((((cdf a).mul c1).add (cf.mul c2) |>.add ((cf.mul c1).mul c3)).mul (singleLinkWeight_continuous β S))
      fun v s => by
        have hd1 := hf a v s
        have hd2 := (hasDerivAt_trace_re_B_mul (gellMannE a) (gellMannE_mem_su3 a) (gellMannE a) (su3Mat (S 0)) v s).div_const 3
        have hd2' : HasDerivAt (fun τ => (gellMannE a * su3Mat (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v * S 0)).trace.re / 3)
            ((gellMannE a * gellMannE a * su3Mat (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v * S 0)).trace.re / 3) s := by
          simpa only [su3Mat_mul] using hd2
        have hd3 := hasDerivAt_singleLinkWeight_m3 β S (gellMannE a) (gellMannE_mem_su3 a) v s
        have hd := (hd1.mul hd2').mul hd3
        refine hd.congr_deriv ?_; simp only [Pi.mul_apply]; ring
  have hsum_zero : (∑ a : Fin 8, ∫ u : G3,
      (df a u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) +
       f u * ((gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re / 3) +
       f u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) *
         (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
      singleLinkWeight β S u ∂su3Haar) = 0 := Finset.sum_eq_zero fun a _ => ha_zero a
  rw [← integral_finsetSum] at hsum_zero
  · convert hsum_zero using 1
    refine integral_congr_ae (.of_forall fun u => ?_); dsimp only
    have hcas : (∑ a : Fin 8, (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re / 3) =
        -(8 / 3 : ℝ) * su3X (u * S 0) := by
      have h1 : (∑ a : Fin 8, (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re) =
          ((∑ a : Fin 8, gellMannE a * gellMannE a) * su3Mat (u * S 0)).trace.re := by
        rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      rw [← Finset.sum_div, h1, gellMannE_sum_sq_eq, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat]
      unfold su3X; ring
    have hproj : (∑ a : Fin 8, ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) *
        (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) =
        (β / 9) * ∑ α : Fin 6, (su3K (u * S 0) * su3K (u * S α)).trace.re := by
      have hswap : (∑ a : Fin 8, ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) *
          (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) =
          (β / 9) * ∑ α : Fin 6, ∑ a : Fin 8,
            (gellMannE a * su3Mat (u * S 0)).trace.re * (gellMannE a * su3Mat (u * S α)).trace.re := by
        conv_rhs => rw [Finset.sum_comm]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
      rw [hswap]; congr 1
      exact Finset.sum_congr rfl fun α _ => (su3_gellMann_channel_contractions (u * S 0) (u * S α)).1
    have hsplit : (∑ a : Fin 8,
        (df a u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) +
         f u * ((gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re / 3) +
         f u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) *
           (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
        singleLinkWeight β S u) =
        ((∑ a : Fin 8, df a u * ((gellMannE a * su3Mat (u * S 0)).trace.re / 3)) +
         f u * (∑ a : Fin 8, (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re / 3) +
         f u * (∑ a : Fin 8, ((gellMannE a * su3Mat (u * S 0)).trace.re / 3) *
           (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3))) *
        singleLinkWeight β S u := by
      rw [← Finset.sum_mul]; congr 1; simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hsplit, hcas, hproj]; ring
  · intro a _
    have c1 : Continuous (fun u : G3 => (gellMannE a * su3Mat (u * S 0)).trace.re / 3) :=
      (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3
    have c2 : Continuous (fun u : G3 => (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.re / 3) :=
      (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3
    have c3 : Continuous (fun u : G3 => β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3) :=
      continuous_const.mul (continuous_finsetSum _ fun α _ =>
        (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3)
    exact ((((cdf a).mul c1).add (cf.mul c2) |>.add ((cf.mul c1).mul c3)).mul
      (singleLinkWeight_continuous β S)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem singleLink_casimir_ibp_im_m3 (β : ℝ) (S : Fin 6 → G3)
    (f : G3 → ℝ) (df : Fin 8 → G3 → ℝ)
    (cf : Continuous f) (cdf : ∀ a, Continuous (df a))
    (hf : ∀ a v s, HasDerivAt (fun τ => f (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
      (df a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) s) :
    (∫ u : G3,
      ((∑ a : Fin 8, df a u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3)) -
       (8 / 3 : ℝ) * f u * su3Y (u * S 0) -
       f u * (β / 9) * ∑ α : Fin 6, (su3Etl (u * S 0) * su3K (u * S α)).trace.re) *
      singleLinkWeight β S u ∂su3Haar) = 0 := by
  have ha_zero (a : Fin 8) :
      (∫ u : G3,
        (df a u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) +
         f u * ((gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im / 3) +
         f u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) *
           (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
        singleLinkWeight β S u ∂su3Haar) = 0 := by
    have c1 : Continuous (fun u : G3 => (gellMannE a * su3Mat (u * S 0)).trace.im / 3) :=
      (Complex.continuous_im.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3
    have c2 : Continuous (fun u : G3 => (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im / 3) :=
      (Complex.continuous_im.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3
    have c3 : Continuous (fun u : G3 => β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3) :=
      continuous_const.mul (continuous_finsetSum _ fun α _ =>
        (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3)
    exact su3_haar_ibp (gellMannE a) (gellMannE_mem_su3 a) ((cf.mul c1).mul (singleLinkWeight_continuous β S))
      ((((cdf a).mul c1).add (cf.mul c2) |>.add ((cf.mul c1).mul c3)).mul (singleLinkWeight_continuous β S))
      fun v s => by
        have hd1 := hf a v s
        have hd2 := (hasDerivAt_trace_im_B_mul (gellMannE a) (gellMannE_mem_su3 a) (gellMannE a) (su3Mat (S 0)) v s).div_const 3
        have hd2' : HasDerivAt (fun τ => (gellMannE a * su3Mat (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v * S 0)).trace.im / 3)
            ((gellMannE a * gellMannE a * su3Mat (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v * S 0)).trace.im / 3) s := by
          simpa only [su3Mat_mul] using hd2
        have hd3 := hasDerivAt_singleLinkWeight_m3 β S (gellMannE a) (gellMannE_mem_su3 a) v s
        have hd := (hd1.mul hd2').mul hd3
        refine hd.congr_deriv ?_; simp only [Pi.mul_apply]; ring
  have hsum_zero : (∑ a : Fin 8, ∫ u : G3,
      (df a u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) +
       f u * ((gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im / 3) +
       f u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) *
         (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
      singleLinkWeight β S u ∂su3Haar) = 0 := Finset.sum_eq_zero fun a _ => ha_zero a
  rw [← integral_finsetSum] at hsum_zero
  · convert hsum_zero using 1
    refine integral_congr_ae (.of_forall fun u => ?_); dsimp only
    have hcas : (∑ a : Fin 8, (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im / 3) =
        -(8 / 3 : ℝ) * su3Y (u * S 0) := by
      have h1 : (∑ a : Fin 8, (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im) =
          ((∑ a : Fin 8, gellMannE a * gellMannE a) * su3Mat (u * S 0)).trace.im := by
        rw [Finset.sum_mul, Matrix.trace_sum, Complex.im_sum]
      rw [← Finset.sum_div, h1, gellMannE_sum_sq_eq, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat]
      unfold su3Y; ring
    have hproj : (∑ a : Fin 8, ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) *
        (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) =
        -(β / 9) * ∑ α : Fin 6, (su3Etl (u * S 0) * su3K (u * S α)).trace.re := by
      have hswap : (∑ a : Fin 8, ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) *
          (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) =
          (β / 9) * ∑ α : Fin 6, ∑ a : Fin 8,
            (gellMannE a * su3Mat (u * S 0)).trace.im * (gellMannE a * su3Mat (u * S α)).trace.re := by
        conv_rhs => rw [Finset.sum_comm]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
      rw [hswap]
      have hterm (α : Fin 6) : (∑ a : Fin 8, (gellMannE a * su3Mat (u * S 0)).trace.im *
          (gellMannE a * su3Mat (u * S α)).trace.re) = -(su3Etl (u * S 0) * su3K (u * S α)).trace.re :=
        (su3_gellMann_channel_contractions (u * S 0) (u * S α)).2.1
      simp_rw [hterm, Finset.sum_neg_distrib]; ring
    have hsplit : (∑ a : Fin 8,
        (df a u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) +
         f u * ((gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im / 3) +
         f u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) *
           (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3)) *
        singleLinkWeight β S u) =
        ((∑ a : Fin 8, df a u * ((gellMannE a * su3Mat (u * S 0)).trace.im / 3)) +
         f u * (∑ a : Fin 8, (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im / 3) +
         f u * (∑ a : Fin 8, ((gellMannE a * su3Mat (u * S 0)).trace.im / 3) *
           (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3))) *
        singleLinkWeight β S u := by
      rw [← Finset.sum_mul]; congr 1; simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hsplit, hcas, hproj]; ring
  · intro a _
    have c1 : Continuous (fun u : G3 => (gellMannE a * su3Mat (u * S 0)).trace.im / 3) :=
      (Complex.continuous_im.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3
    have c2 : Continuous (fun u : G3 => (gellMannE a * gellMannE a * su3Mat (u * S 0)).trace.im / 3) :=
      (Complex.continuous_im.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3
    have c3 : Continuous (fun u : G3 => β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * S α)).trace.re / 3) :=
      continuous_const.mul (continuous_finsetSum _ fun α _ =>
        (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp (continuous_id.mul continuous_const))).matrix_trace)).div_const 3)
    exact ((((cdf a).mul c1).add (cf.mul c2) |>.add ((cf.mul c1).mul c3)).mul
      (singleLinkWeight_continuous β S)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Theorem 2.3 (Exact `6`-Equation Makeenko–Migdal System at Arbitrary Hundredth Coupling `β = bcent / 100`):**
Proves `∀ eq ∈ M3Dual.sysM3Eqs bcent, M3Dual.evalLin ℝ eq (torusSysAVec M (bcent / 100)) = 0` for EVERY
`M : ℕ+` and EVERY `bcent : ℕ` (including `115`, `118`, etc.) directly on `PublicWilson.wilsonLaw`. -/
theorem wilsonTorus_m3_six_eqs (M : ℕ+) (bcent : Nat) :
    ∀ eq ∈ M3Dual.sysM3Eqs bcent,
      M3Dual.evalLin ℝ eq (torusSysAVec M ((bcent : ℝ) / 100)) = 0 := by
  set β : ℝ := (bcent : ℝ) / 100
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  have hsingle (S : Fin 6 → G3) :
      ∀ eq ∈ M3Dual.sysM3Eqs bcent,
        (∫ u : G3, M3Dual.evalLin ℝ eq (fun j => sysAEntry S j u) * singleLinkWeight β S u ∂su3Haar) = 0 := by
    intro eq heq
    set P : G3 → G3 := fun u => u * S 0
    have hP_cont : Continuous P := continuous_id.mul continuous_const
    have hx_cont : Continuous (fun u => su3X (P u)) := su3X_continuous.comp hP_cont
    have hy_cont : Continuous (fun u => su3Y (P u)) := su3Y_continuous.comp hP_cont
    have hdx_cont (a : Fin 8) : Continuous (fun u => (gellMannE a * su3Mat (P u)).trace.re / 3) :=
      (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp hP_cont)).matrix_trace)).div_const 3
    have hdy_cont (a : Fin 8) : Continuous (fun u => (gellMannE a * su3Mat (P u)).trace.im / 3) :=
      (Complex.continuous_im.comp ((continuous_const.mul (su3Mat_continuous.comp hP_cont)).matrix_trace)).div_const 3
    have hsum6 (u : G3) (M0 : M3) :
        (∑ α : Fin 6, (M0 * su3K (u * S α)).trace.re) =
        (M0 * su3K (P u)).trace.re + ∑ α : Fin 5, (M0 * su3K (u * S α.succ)).trace.re :=
      Fin.sum_univ_succ (fun α : Fin 6 => (M0 * su3K (u * S α)).trace.re)
    have hscale_ext (u : G3) (c : ℝ) (M0 : M3) :
        c * (∑ α : Fin 5, (M0 * su3K (u * S α.succ)).trace.re) =
        3 * ∑ α : Fin 5, (((c : ℂ) • M0) * su3K (u * S α.succ)).trace.re / 3 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    have hKK (u : G3) :
        (∑ a : Fin 8, ((gellMannE a * su3Mat (P u)).trace.re / 3) *
          ((gellMannE a * su3Mat (P u)).trace.re / 3)) =
        (1 + 2 * su3X (P u) - 3 * su3X (P u) ^ 2 + su3Y (P u) ^ 2) / 6 := by
      have h1 : (∑ a : Fin 8, ((gellMannE a * su3Mat (P u)).trace.re / 3) *
          ((gellMannE a * su3Mat (P u)).trace.re / 3)) =
          (∑ a : Fin 8, (gellMannE a * su3Mat (P u)).trace.re * (gellMannE a * su3Mat (P u)).trace.re) / 9 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, (su3_gellMann_channel_contractions (P u) (P u)).1]
      linarith [(su3_channel_traces_exact (P u)).1]
    have hEE (u : G3) :
        (∑ a : Fin 8, ((gellMannE a * su3Mat (P u)).trace.im / 3) *
          ((gellMannE a * su3Mat (P u)).trace.im / 3)) =
        ((1 - su3X (P u)) ^ 2 - 3 * su3Y (P u) ^ 2) / 6 := by
      have h1 : (∑ a : Fin 8, ((gellMannE a * su3Mat (P u)).trace.im / 3) *
          ((gellMannE a * su3Mat (P u)).trace.im / 3)) =
          (∑ a : Fin 8, (gellMannE a * su3Mat (P u)).trace.im * (gellMannE a * su3Mat (P u)).trace.im) / 9 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, (su3_gellMann_channel_contractions (P u) (P u)).2.2]
      linarith [(su3_channel_traces_exact (P u)).2.1]
    have hEK (u : G3) :
        (∑ a : Fin 8, ((gellMannE a * su3Mat (P u)).trace.im / 3) *
          ((gellMannE a * su3Mat (P u)).trace.re / 3)) =
        -(2 * su3X (P u) + 1) * su3Y (P u) / 3 := by
      have h1 : (∑ a : Fin 8, ((gellMannE a * su3Mat (P u)).trace.im / 3) *
          ((gellMannE a * su3Mat (P u)).trace.re / 3)) =
          (∑ a : Fin 8, (gellMannE a * su3Mat (P u)).trace.im * (gellMannE a * su3Mat (P u)).trace.re) / 9 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, (su3_gellMann_channel_contractions (P u) (P u)).2.1]
      linarith [(su3_channel_traces_exact (P u)).2.2]
    have hbS_eq_int : (M3Dual.SM_INT * Int.ofNat bcent) / 100 = 720 * Int.ofNat bcent := by
      unfold M3Dual.SM_INT; omega
    have hbS_half_int : (720 * Int.ofNat bcent) / 2 = 360 * Int.ofNat bcent := by omega
    have hbS_neg_half : (-(720 * Int.ofNat bcent)) / 2 = -(360 * Int.ofNat bcent) := by omega
    have hbS_3half : (3 * (720 * Int.ofNat bcent)) / 2 = 1080 * Int.ofNat bcent := by omega
    have hmul_zero (c : ℝ) {g : G3 → ℝ} (hg : (∫ u : G3, g u ∂su3Haar) = 0) :
        (∫ u : G3, c * g u ∂su3Haar) = 0 := by rw [integral_const_mul, hg, mul_zero]
    simp only [M3Dual.sysM3Eqs, List.mem_cons, List.not_mem_nil, or_false] at heq
    rcases heq with rfl | rfl | rfl | rfl | rfl | rfl
    · have hibp := singleLink_casimir_ibp_re_m3 β S (fun _ => (1 : ℝ)) (fun _ _ => 0)
        continuous_const (fun _ => continuous_const) fun a v s => hasDerivAt_const s (1 : ℝ)
      have hz := hmul_zero (-216000) hibp
      convert hz using 1
      refine integral_congr_ae (.of_forall fun u => ?_); dsimp only
      have hK := (su3_channel_traces_exact (P u)).1
      have h6 := hsum6 u (su3K (P u))
      have hext : (∑ α : Fin 5, (su3K (P u) * su3K (u * S α.succ)).trace.re) = 3 * singleLinkExt S 0 0 u := by
        unfold singleLinkExt; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by
          change _ = 3 * ((su3K (P u) * su3K (u * S α.succ)).trace.re / 3); ring
      dsimp only [P] at hK h6 hext
      simp only [zero_mul, Finset.sum_const_zero, h6, hext, M3Dual.evalLin, M3Dual.rExtVar,
        m3_zero_real, m3_add_real, m3_mul_real, m3_ofInt_real, sysAEntry, plaqMon,
        Nat.reduceLT, Nat.zero_le, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, ↓reduceIte,
        hbS_eq_int, hbS_neg_half, hbS_3half]
      simp only [M3Dual.SM_INT, β, Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      have hK' : (su3K (u * S 0) * su3K (u * S 0)).trace.re =
          (3 / 2 : ℝ) * (1 + 2 * su3X (u * S 0) - 3 * su3X (u * S 0) ^ 2 + su3Y (u * S 0) ^ 2) := by linarith
      rw [hK']; ring
    · have hibp := singleLink_casimir_ibp_re_m3 β S (fun u => su3X (P u))
        (fun a u => (gellMannE a * su3Mat (P u)).trace.re / 3)
        hx_cont hdx_cont fun a v s => by
          have hd := (hasDerivAt_trace_re_B_mul (gellMannE a) (gellMannE_mem_su3 a) (1 : M3) (su3Mat (S 0)) v s).div_const 3
          simpa only [Matrix.one_mul, su3Mat_mul, su3X, P] using hd
      have hz := hmul_zero (-216000) hibp
      convert hz using 1
      refine integral_congr_ae (.of_forall fun u => ?_); dsimp only
      have hK := (su3_channel_traces_exact (P u)).1
      have h6 := hsum6 u (su3K (P u))
      have hext : su3X (P u) * (∑ α : Fin 5, (su3K (P u) * su3K (u * S α.succ)).trace.re) =
          3 * singleLinkExt S 1 0 u := hscale_ext u (su3X (P u)) (su3K (P u))
      have hKKu := hKK u
      dsimp only [P] at hK h6 hext hKKu ⊢
      have hrv1 : M3Dual.rExtVar 0 1 = 17 := rfl
      rw [hKKu, h6, hrv1]
      simp only [M3Dual.evalLin, m3_zero_real, m3_add_real, m3_mul_real,
        m3_ofInt_real, sysAEntry, plaqMon,
        Nat.reduceLT, ↓reduceIte,
        hbS_eq_int, hbS_half_int, hbS_neg_half, hbS_3half]
      simp only [M3Dual.SM_INT, β, Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      have hK' : (su3K (u * S 0) * su3K (u * S 0)).trace.re =
          (3 / 2 : ℝ) * (1 + 2 * su3X (u * S 0) - 3 * su3X (u * S 0) ^ 2 + su3Y (u * S 0) ^ 2) := by linarith
      rw [hK']
      linear_combination 720 * (bcent : ℝ) * singleLinkWeight ((bcent : ℝ) / 100) S u * hext / 3
    · have hibp := singleLink_casimir_ibp_im_m3 β S (fun u => su3Y (P u))
        (fun a u => (gellMannE a * su3Mat (P u)).trace.im / 3)
        hy_cont hdy_cont fun a v s => by
          have hd := (hasDerivAt_trace_im_B_mul (gellMannE a) (gellMannE_mem_su3 a) (1 : M3) (su3Mat (S 0)) v s).div_const 3
          simpa only [Matrix.one_mul, su3Mat_mul, su3Y, P] using hd
      have hz := hmul_zero 216000 hibp
      convert hz using 1
      refine integral_congr_ae (.of_forall fun u => ?_); dsimp only
      have hE := (su3_channel_traces_exact (P u)).2.2
      have h6 := hsum6 u (su3Etl (P u))
      have hext : su3Y (P u) * (∑ α : Fin 5, (su3Etl (P u) * su3K (u * S α.succ)).trace.re) =
          3 * singleLinkExt S 2 0 u := hscale_ext u (su3Y (P u)) (su3Etl (P u))
      have hEEu := hEE u
      dsimp only [P] at hE h6 hext hEEu ⊢
      have hrv2 : M3Dual.rExtVar 0 2 = 18 := rfl
      rw [hEEu, h6, hrv2]
      simp only [M3Dual.evalLin, m3_zero_real, m3_add_real, m3_mul_real,
        m3_ofInt_real, sysAEntry, plaqMon,
        Nat.reduceLT, ↓reduceIte,
        hbS_eq_int]
      simp only [M3Dual.SM_INT, β, Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      have hE' : (su3Etl (u * S 0) * su3K (u * S 0)).trace.re = 3 * (2 * su3X (u * S 0) + 1) * su3Y (u * S 0) := by linarith
      rw [hE']
      linear_combination 720 * (bcent : ℝ) * singleLinkWeight ((bcent : ℝ) / 100) S u * hext / 3
    · have hibp := singleLink_casimir_ibp_re_m3 β S (fun u => su3X (P u) ^ 2)
        (fun a u => 2 * su3X (P u) * ((gellMannE a * su3Mat (P u)).trace.re / 3))
        (hx_cont.pow 2) (fun a => (continuous_const.mul hx_cont).mul (hdx_cont a)) fun a v s => by
          have hd0 : HasDerivAt (fun τ => su3X (P (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v)))
              ((gellMannE a * su3Mat (P (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v))).trace.re / 3) s := by
            have hd := (hasDerivAt_trace_re_B_mul (gellMannE a) (gellMannE_mem_su3 a) (1 : M3) (su3Mat (S 0)) v s).div_const 3
            simpa only [Matrix.one_mul, su3Mat_mul, su3X, P] using hd
          refine (hd0.pow 2).congr_deriv ?_; ring
      have hz := hmul_zero (-216000) hibp
      convert hz using 1
      refine integral_congr_ae (.of_forall fun u => ?_); dsimp only
      have hK := (su3_channel_traces_exact (P u)).1
      have h6 := hsum6 u (su3K (P u))
      have hext : su3X (P u) ^ 2 * (∑ α : Fin 5, (su3K (P u) * su3K (u * S α.succ)).trace.re) =
          3 * singleLinkExt S 3 0 u := hscale_ext u (su3X (P u) ^ 2) (su3K (P u))
      have hsum_dx : (∑ a : Fin 8, 2 * su3X (P u) * ((gellMannE a * su3Mat (P u)).trace.re / 3) *
          ((gellMannE a * su3Mat (P u)).trace.re / 3)) =
          2 * su3X (P u) * ((1 + 2 * su3X (P u) - 3 * su3X (P u) ^ 2 + su3Y (P u) ^ 2) / 6) := by
        rw [← hKK u, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      dsimp only [P] at hK h6 hext hsum_dx ⊢
      have hrv3 : M3Dual.rExtVar 0 3 = 19 := rfl
      rw [hsum_dx, h6, hrv3]
      simp only [M3Dual.evalLin, m3_zero_real, m3_add_real, m3_mul_real,
        m3_ofInt_real, sysAEntry, plaqMon,
        Nat.reduceLT, ↓reduceIte,
        hbS_eq_int, hbS_half_int, hbS_neg_half, hbS_3half]
      simp only [M3Dual.SM_INT, β, Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      have hK' : (su3K (u * S 0) * su3K (u * S 0)).trace.re =
          (3 / 2 : ℝ) * (1 + 2 * su3X (u * S 0) - 3 * su3X (u * S 0) ^ 2 + su3Y (u * S 0) ^ 2) := by linarith
      rw [hK']
      linear_combination 720 * (bcent : ℝ) * singleLinkWeight ((bcent : ℝ) / 100) S u * hext / 3
    · have hibp := singleLink_casimir_ibp_re_m3 β S (fun u => su3Y (P u) ^ 2)
        (fun a u => 2 * su3Y (P u) * ((gellMannE a * su3Mat (P u)).trace.im / 3))
        (hy_cont.pow 2) (fun a => (continuous_const.mul hy_cont).mul (hdy_cont a)) fun a v s => by
          have hd0 : HasDerivAt (fun τ => su3Y (P (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v)))
              ((gellMannE a * su3Mat (P (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v))).trace.im / 3) s := by
            have hd := (hasDerivAt_trace_im_B_mul (gellMannE a) (gellMannE_mem_su3 a) (1 : M3) (su3Mat (S 0)) v s).div_const 3
            simpa only [Matrix.one_mul, su3Mat_mul, su3Y, P] using hd
          refine (hd0.pow 2).congr_deriv ?_; ring
      have hz := hmul_zero (-216000) hibp
      convert hz using 1
      refine integral_congr_ae (.of_forall fun u => ?_); dsimp only
      have hK := (su3_channel_traces_exact (P u)).1
      have h6 := hsum6 u (su3K (P u))
      have hext : su3Y (P u) ^ 2 * (∑ α : Fin 5, (su3K (P u) * su3K (u * S α.succ)).trace.re) =
          3 * singleLinkExt S 4 0 u := hscale_ext u (su3Y (P u) ^ 2) (su3K (P u))
      have hsum_dy : (∑ a : Fin 8, 2 * su3Y (P u) * ((gellMannE a * su3Mat (P u)).trace.im / 3) *
          ((gellMannE a * su3Mat (P u)).trace.re / 3)) =
          2 * su3Y (P u) * (-(2 * su3X (P u) + 1) * su3Y (P u) / 3) := by
        rw [← hEK u, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      dsimp only [P] at hK h6 hext hsum_dy ⊢
      have hrv4 : M3Dual.rExtVar 0 4 = 20 := rfl
      rw [hsum_dy, h6, hrv4]
      simp only [M3Dual.evalLin, m3_zero_real, m3_add_real, m3_mul_real,
        m3_ofInt_real, sysAEntry, plaqMon,
        Nat.reduceLT, ↓reduceIte,
        hbS_eq_int, hbS_half_int, hbS_neg_half, hbS_3half]
      simp only [M3Dual.SM_INT, β, Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      have hK' : (su3K (u * S 0) * su3K (u * S 0)).trace.re =
          (3 / 2 : ℝ) * (1 + 2 * su3X (u * S 0) - 3 * su3X (u * S 0) ^ 2 + su3Y (u * S 0) ^ 2) := by linarith
      rw [hK']
      linear_combination 720 * (bcent : ℝ) * singleLinkWeight ((bcent : ℝ) / 100) S u * hext / 3
    · have hibp := singleLink_casimir_ibp_im_m3 β S (fun u => su3X (P u) * su3Y (P u))
        (fun a u => ((gellMannE a * su3Mat (P u)).trace.re / 3) * su3Y (P u) +
          su3X (P u) * ((gellMannE a * su3Mat (P u)).trace.im / 3))
        (hx_cont.mul hy_cont)
        (fun a => ((hdx_cont a).mul hy_cont).add (hx_cont.mul (hdy_cont a))) fun a v s => by
          have hdx0 : HasDerivAt (fun τ => su3X (P (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v)))
              ((gellMannE a * su3Mat (P (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v))).trace.re / 3) s := by
            have hd := (hasDerivAt_trace_re_B_mul (gellMannE a) (gellMannE_mem_su3 a) (1 : M3) (su3Mat (S 0)) v s).div_const 3
            simpa only [Matrix.one_mul, su3Mat_mul, su3X, P] using hd
          have hdy0 : HasDerivAt (fun τ => su3Y (P (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v)))
              ((gellMannE a * su3Mat (P (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v))).trace.im / 3) s := by
            have hd := (hasDerivAt_trace_im_B_mul (gellMannE a) (gellMannE_mem_su3 a) (1 : M3) (su3Mat (S 0)) v s).div_const 3
            simpa only [Matrix.one_mul, su3Mat_mul, su3Y, P] using hd
          exact hdx0.mul hdy0
      have hz := hmul_zero 216000 hibp
      convert hz using 1
      refine integral_congr_ae (.of_forall fun u => ?_); dsimp only
      have hE := (su3_channel_traces_exact (P u)).2.2
      have h6 := hsum6 u (su3Etl (P u))
      have hext : (su3X (P u) * su3Y (P u)) * (∑ α : Fin 5, (su3Etl (P u) * su3K (u * S α.succ)).trace.re) =
          3 * singleLinkExt S 5 0 u := hscale_ext u (su3X (P u) * su3Y (P u)) (su3Etl (P u))
      have hsum_dxy :
          (∑ a : Fin 8, (((gellMannE a * su3Mat (P u)).trace.re / 3) * su3Y (P u) +
            su3X (P u) * ((gellMannE a * su3Mat (P u)).trace.im / 3)) *
            ((gellMannE a * su3Mat (P u)).trace.im / 3)) =
          su3Y (P u) * (-(2 * su3X (P u) + 1) * su3Y (P u) / 3) +
          su3X (P u) * (((1 - su3X (P u)) ^ 2 - 3 * su3Y (P u) ^ 2) / 6) := by
        have hKE : (∑ a : Fin 8, ((gellMannE a * su3Mat (P u)).trace.re / 3) *
            ((gellMannE a * su3Mat (P u)).trace.im / 3)) = -(2 * su3X (P u) + 1) * su3Y (P u) / 3 := by
          rw [← hEK u]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [← hKE, ← hEE u, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      dsimp only [P] at hE h6 hext hsum_dxy ⊢
      have hrv5 : M3Dual.rExtVar 0 5 = 21 := rfl
      rw [hsum_dxy, h6, hrv5]
      simp only [M3Dual.evalLin, m3_zero_real, m3_add_real, m3_mul_real,
        m3_ofInt_real, sysAEntry, plaqMon,
        Nat.reduceLT, ↓reduceIte,
        hbS_eq_int]
      simp only [M3Dual.SM_INT, β, Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      have hE' : (su3Etl (u * S 0) * su3K (u * S 0)).trace.re = 3 * (2 * su3X (u * S 0) + 1) * su3Y (u * S 0) := by linarith
      rw [hE']
      linear_combination 720 * (bcent : ℝ) * singleLinkWeight ((bcent : ℝ) / 100) S u * hext / 3
  intro eq heq
  have cEntry (j : Nat) : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      sysAEntry (torusStaple M U) j (U (0, 0))) := by
    unfold sysAEntry; split_ifs
    · match j with
      | 0 => exact continuous_const
      | 1 => exact su3X_continuous.comp (torusPlaq_continuous M 0)
      | 2 => exact (su3X_continuous.pow 2).comp (torusPlaq_continuous M 0)
      | 3 => exact (su3Y_continuous.pow 2).comp (torusPlaq_continuous M 0)
      | 4 => exact (su3X_continuous.pow 3).comp (torusPlaq_continuous M 0)
      | 5 => exact (su3X_continuous.mul (su3Y_continuous.pow 2)).comp (torusPlaq_continuous M 0)
      | 6 => exact (su3X_continuous.pow 4).comp (torusPlaq_continuous M 0)
      | 7 => exact ((su3X_continuous.pow 2).mul (su3Y_continuous.pow 2)).comp (torusPlaq_continuous M 0)
      | 8 => exact (su3Y_continuous.pow 4).comp (torusPlaq_continuous M 0)
      | 9 => exact (su3X_continuous.pow 5).comp (torusPlaq_continuous M 0)
      | 10 => exact ((su3X_continuous.pow 3).mul (su3Y_continuous.pow 2)).comp (torusPlaq_continuous M 0)
      | 11 => exact (su3X_continuous.mul (su3Y_continuous.pow 4)).comp (torusPlaq_continuous M 0)
      | 12 => exact (su3X_continuous.pow 6).comp (torusPlaq_continuous M 0)
      | 13 => exact ((su3X_continuous.pow 4).mul (su3Y_continuous.pow 2)).comp (torusPlaq_continuous M 0)
      | 14 => exact ((su3X_continuous.pow 2).mul (su3Y_continuous.pow 4)).comp (torusPlaq_continuous M 0)
      | 15 => exact (su3Y_continuous.pow 6).comp (torusPlaq_continuous M 0)
      | _ + 16 => exact continuous_const
    · match j - 16 with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 =>
        exact continuous_finsetSum _ fun α _ =>
          (Complex.continuous_re.comp (((mmBasis_continuous _).comp (torusPlaq_continuous M 0)).mul
            ((mmBasis_continuous _).comp (torusPlaq_continuous M α.succ))).matrix_trace).div_const 3
      | _ + 21 => exact continuous_const
  have hlin := evalLin_m3_real_integral (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) eq
    (fun j U => sysAEntry (torusStaple M U) j (U (0, 0)))
    (fun j => (cEntry j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  change M3Dual.evalLin ℝ eq (fun j => ∫ U, sysAEntry (torusStaple M U) j (U (0, 0))
      ∂wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) = 0
  rw [hlin]
  have cEq : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      M3Dual.evalLin ℝ eq (fun j => sysAEntry (torusStaple M U) j (U (0, 0)))) := by
    clear heq hlin
    induction eq with
    | nil => exact continuous_const
    | cons t rest ih => exact (continuous_const.mul (cEntry t.1)).add ih
  change torusExpect M β (fun U => M3Dual.evalLin ℝ eq (fun j => sysAEntry (torusStaple M U) j (U (0, 0)))) = 0
  rw [torusExpect_eq_div M β cEq, wilsonInt_split_baseEdge M β cEq]
  have hinner (V : {e : Site (evenSide M) × Axis // e ≠ (0, 0)} → G3) :
      (∫ u : G3, M3Dual.evalLin ℝ eq (fun j => sysAEntry (torusStaple M (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩)) j
          (if h : ((0 : Site (evenSide M)), (0 : Axis)) = (0, 0) then u else V ⟨(0, 0), h⟩)) *
        singleLinkWeight β (torusStaple M (fun e => if h : e = (0, 0) then 1 else V ⟨e, h⟩)) u ∂su3Haar) = 0 := by
    let putBase (u : G3) : Configuration su3GaugeGroup (evenSide M) :=
      fun e => if h : e = (0, 0) then u else V ⟨e, h⟩
    have hst (u : G3) : torusStaple M (putBase u) = torusStaple M (putBase 1) := by
      have hupd : Function.update (putBase u) (0, 0) 1 = putBase 1 := by
        funext e; by_cases h : e = (0, 0)
        · subst h; simp [putBase]
        · simp [putBase, h]
      rw [← hupd, torusStaple_update_base]
    have heq_f : (fun u : G3 => M3Dual.evalLin ℝ eq (fun j => sysAEntry (torusStaple M (putBase u)) j
          (if h : ((0 : Site (evenSide M)), (0 : Axis)) = (0, 0) then u else V ⟨(0, 0), h⟩)) *
        singleLinkWeight β (torusStaple M (putBase 1)) u) =
        fun u : G3 => M3Dual.evalLin ℝ eq (fun j => sysAEntry (torusStaple M (putBase 1)) j u) *
          singleLinkWeight β (torusStaple M (putBase 1)) u := by
      funext u; rw [dif_pos rfl, hst u]
    change (∫ u : G3, M3Dual.evalLin ℝ eq (fun j => sysAEntry (torusStaple M (putBase u)) j
          (if h : ((0 : Site (evenSide M)), (0 : Axis)) = (0, 0) then u else V ⟨(0, 0), h⟩)) *
        singleLinkWeight β (torusStaple M (putBase 1)) u ∂su3Haar) = 0
    rw [heq_f]; exact hsingle (torusStaple M (putBase 1)) eq heq
  have hzero_int : (∫ V, Real.exp (-β * restEnergy M (fun e => if h : e = (0, 0) then 1 else V ⟨e, h⟩)) *
      (∫ u : G3, M3Dual.evalLin ℝ eq (fun j => sysAEntry (torusStaple M (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩)) j
          (if h : ((0 : Site (evenSide M)), (0 : Axis)) = (0, 0) then u else V ⟨(0, 0), h⟩)) *
        singleLinkWeight β (torusStaple M (fun e => if h : e = (0, 0) then 1 else V ⟨e, h⟩)) u ∂su3Haar)
      ∂Measure.pi (fun _ : {e : Site (evenSide M) × Axis // e ≠ (0, 0)} => su3Haar)) = 0 :=
    integral_eq_zero_of_ae (.of_forall fun V => by dsimp only; rw [hinner V, mul_zero]; rfl)
  exact div_eq_zero_iff.mpr (Or.inl hzero_int)

/-! ### 2C. General Torus Base-Link & Arbitrary-Edge IBP Master Toolkit (`shiftVec`, `edgeDirSym`) -/

/-- Exact force-squared identity `48 * torusP3 M β = β * E[(1/3) Re Tr(Ktot²)]` at base link `(0, 0)`. -/
theorem torusExpect_base_force_sq (M : ℕ+) (β : ℝ) :
    48 * torusP3 M β =
      β * torusExpect M β (fun U =>
        ((∑ α : Fin 6, su3K (torusPlaq M U α)) * (∑ α : Fin 6, su3K (torusPlaq M U α))).trace.re / 3) := by
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  let Ktot (U : Configuration su3GaugeGroup (evenSide M)) : M3 := ∑ α : Fin 6, su3K (torusPlaq M U α)
  have cKtot : Continuous Ktot := continuous_finsetSum _ fun α _ => su3K_continuous.comp (torusPlaq_continuous M α)
  have cDiff : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      8 * (∑ α : Fin 6, su3X (torusPlaq M U α)) - (β / 3) * (Ktot U * Ktot U).trace.re) :=
    (continuous_const.mul (continuous_finsetSum _ fun α _ => su3X_continuous.comp (torusPlaq_continuous M α))).sub
      (continuous_const.mul (Complex.continuous_re.comp ((cKtot.mul cKtot).matrix_trace)))
  have hzero : torusExpect M β (fun U =>
      8 * (∑ α : Fin 6, su3X (torusPlaq M U α)) - (β / 3) * (Ktot U * Ktot U).trace.re) = 0 := by
    rw [torusExpect_eq_div M β cDiff, wilsonInt_split_baseEdge M β cDiff]
    have hinner (V : {e : Site (evenSide M) × Axis // e ≠ (0, 0)} → G3) :
        (∫ u : G3, (8 * (∑ α : Fin 6, su3X (torusPlaq M (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩) α)) -
            (β / 3) * (Ktot (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩) *
              Ktot (fun e => if h : e = (0, 0) then u else V ⟨e, h⟩)).trace.re) *
          singleLinkWeight β (torusStaple M (fun e => if h : e = (0, 0) then 1 else V ⟨e, h⟩)) u ∂su3Haar) = 0 := by
      let putBase (u : G3) : Configuration su3GaugeGroup (evenSide M) :=
        fun e => if h : e = (0, 0) then u else V ⟨e, h⟩
      have hst (u : G3) : torusStaple M (putBase u) = torusStaple M (putBase 1) := by
        have hupd : Function.update (putBase u) (0, 0) 1 = putBase 1 := by
          funext e; by_cases h : e = (0, 0)
          · subst h; simp [putBase]
          · simp [putBase, h]
        rw [← hupd, torusStaple_update_base]
      have hpl (u : G3) (α : Fin 6) : torusPlaq M (putBase u) α = u * torusStaple M (putBase 1) α := by
        unfold torusPlaq; rw [hst u]; change (if h : (0, 0) = (0, 0) then u else _) * _ = _; rw [dif_pos rfl]
      change (∫ u : G3, (8 * (∑ α : Fin 6, su3X (torusPlaq M (putBase u) α)) -
            (β / 3) * (Ktot (putBase u) * Ktot (putBase u)).trace.re) *
          singleLinkWeight β (torusStaple M (putBase 1)) u ∂su3Haar) = 0
      simp_rw [Ktot, hpl]
      exact (su3_single_link_sd_c1_and_force_sq β (torusStaple M (putBase 1))).2
    simp_rw [hinner, mul_zero, integral_zero, zero_div]
  rw [torusExpect_sub M β
      (F := fun U => 8 * ∑ α : Fin 6, su3X (torusPlaq M U α))
      (G := fun U => (β / 3) * (Ktot U * Ktot U).trace.re)
      (continuous_const.mul (continuous_finsetSum _ fun α _ => su3X_continuous.comp (torusPlaq_continuous M α)))
      (continuous_const.mul (Complex.continuous_re.comp ((cKtot.mul cKtot).matrix_trace))),
    torusExpect_const_mul, torusExpect_const_mul] at hzero
  have hsum6 : torusExpect M β (fun U => ∑ α : Fin 6, su3X (torusPlaq M U α)) = 6 * torusP3 M β := by
    unfold torusExpect
    rw [integral_finsetSum (f := fun (α : Fin 6) (U : Configuration su3GaugeGroup (evenSide M)) => su3X (torusPlaq M U α))
      Finset.univ fun α _ =>
      (su3X_continuous.comp (torusPlaq_continuous M α)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    have hterm (α : Fin 6) : torusExpect M β (fun U => su3X (torusPlaq M U α)) = torusP3 M β := by
      rw [torusExpect_torusPlaq_eq M β su3X_continuous α]
      unfold torusP3 torusSpatialPlaq; congr 1; funext U; rw [torusPlaq_zero_eq, Pi.single_zero]
    change ∑ α : Fin 6, torusExpect M β (fun U => su3X (torusPlaq M U α)) = 6 * torusP3 M β
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hdiv3 : torusExpect M β (fun U => (Ktot U * Ktot U).trace.re / 3) =
      (1 / 3 : ℝ) * torusExpect M β (fun U => (Ktot U * Ktot U).trace.re) := by
    rw [← torusExpect_const_mul]; congr 1; funext U; ring
  rw [hsum6] at hzero; rw [hdiv3]; linarith

/-- Master torus base-link `k_M` Schwinger–Dyson identity for ANY `(0, 0)`-independent Hermitian `M_obs`. -/
theorem torusExpect_base_kM_sd (M : ℕ+) (β : ℝ)
    {M_obs : Configuration su3GaugeGroup (evenSide M) → M3}
    (cM : Continuous M_obs)
    (hM_star : ∀ U, star (M_obs U) = M_obs U)
    (hM_indep : ∀ U u, M_obs (Function.update U (0, 0) u) = M_obs U) :
    torusExpect M β (fun U => su3Km (torusPlaq M U 0) (M_obs U)) =
    -(β / 8 : ℝ) * torusExpect M β (fun U =>
      (su3MatrixSymE (torusPlaq M U 0) (M_obs U) * ∑ α : Fin 6, su3K (torusPlaq M U α)).trace.re / 3) := by
  have cLHS : Continuous (fun U => su3Km (torusPlaq M U 0) (M_obs U)) :=
    (Complex.continuous_im.comp (((su3Mat_continuous.comp (torusPlaq_continuous M 0)).mul cM).matrix_trace)).div_const 3
  have cSymE : Continuous (fun U => su3MatrixSymE (torusPlaq M U 0) (M_obs U)) := by
    unfold su3MatrixSymE su3Em
    have cU : Continuous (fun U => su3Mat (torusPlaq M U 0)) := su3Mat_continuous.comp (torusPlaq_continuous M 0)
    exact (((cU.mul cM).add (cM.mul (continuous_star.comp cU))).const_smul (1 / 2 : ℂ)).sub
      ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp ((cU.mul cM).matrix_trace)).div_const 3)).smul continuous_const)
  have cRHS : Continuous (fun U =>
      (su3MatrixSymE (torusPlaq M U 0) (M_obs U) * ∑ α : Fin 6, su3K (torusPlaq M U α)).trace.re / 3) :=
    (Complex.continuous_re.comp ((cSymE.mul (continuous_finsetSum _ fun α _ =>
      su3K_continuous.comp (torusPlaq_continuous M α))).matrix_trace)).div_const 3
  rw [torusExpect_eq_div M β cLHS, torusExpect_eq_div M β cRHS, ← mul_div_assoc,
    wilsonInt_split_baseEdge M β cLHS, wilsonInt_split_baseEdge M β cRHS]
  refine congrArg (· / torusZ M β) ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun V => ?_)
  let putBase (u : G3) : Configuration su3GaugeGroup (evenSide M) :=
    fun e => if h : e = (0, 0) then u else V ⟨e, h⟩
  have hupd (u : G3) : Function.update (putBase u) (0, 0) 1 = putBase 1 := by
    funext e; by_cases h : e = (0, 0)
    · subst h; simp [putBase]
    · simp [putBase, h]
  have hst (u : G3) : torusStaple M (putBase u) = torusStaple M (putBase 1) := by
    rw [← hupd u, torusStaple_update_base]
  have hM (u : G3) : M_obs (putBase u) = M_obs (putBase 1) := by
    rw [← hupd u, hM_indep]
  have hpl (u : G3) (α : Fin 6) : torusPlaq M (putBase u) α = u * torusStaple M (putBase 1) α := by
    unfold torusPlaq; rw [hst u]; change (if h : (0, 0) = (0, 0) then u else _) * _ = _; rw [dif_pos rfl]
  dsimp only
  change Real.exp (-β * restEnergy M (putBase 1)) *
      (∫ u : G3, su3Km (torusPlaq M (putBase u) 0) (M_obs (putBase u)) *
        singleLinkWeight β (torusStaple M (putBase 1)) u ∂su3Haar) =
    -(β / 8 : ℝ) * (Real.exp (-β * restEnergy M (putBase 1)) *
      (∫ u : G3, ((su3MatrixSymE (torusPlaq M (putBase u) 0) (M_obs (putBase u)) *
          ∑ α : Fin 6, su3K (torusPlaq M (putBase u) α)).trace.re / 3) *
        singleLinkWeight β (torusStaple M (putBase 1)) u ∂su3Haar))
  simp_rw [hpl, hM]
  rw [singleLink_kM_sd β (torusStaple M (putBase 1)) (hM_star (putBase 1))]; ring

/-- Master torus base-link Single-SD Cauchy–Schwarz bound for ANY `(0, 0)`-independent Hermitian `M_obs`:
`E[su3Km P_0 M_obs]² ≤ (3 / 4) * β * P_3 * E[(1/3) Re Tr(M_obs²)]` (ALL `M : ℕ+`, ALL `β ≥ 0`)! -/
theorem torusExpect_base_kM_sq_le (M : ℕ+) {β : ℝ} (_hβ : 0 ≤ β)
    {M_obs : Configuration su3GaugeGroup (evenSide M) → M3}
    (cM : Continuous M_obs)
    (hM_star : ∀ U, star (M_obs U) = M_obs U)
    (hM_indep : ∀ U u, M_obs (Function.update U (0, 0) u) = M_obs U) :
    torusExpect M β (fun U => su3Km (torusPlaq M U 0) (M_obs U)) ^ 2 ≤
    (3 / 4 : ℝ) * β * torusP3 M β * torusExpect M β (fun U => (M_obs U * M_obs U).trace.re / 3) := by
  rw [torusExpect_base_kM_sd M β cM hM_star hM_indep]
  let E_obs (U : Configuration su3GaugeGroup (evenSide M)) : M3 := su3MatrixSymE (torusPlaq M U 0) (M_obs U)
  let Ktot (U : Configuration su3GaugeGroup (evenSide M)) : M3 := ∑ α : Fin 6, su3K (torusPlaq M U α)
  have cE : Continuous E_obs := by
    unfold E_obs su3MatrixSymE su3Em
    have cU : Continuous (fun U => su3Mat (torusPlaq M U 0)) := su3Mat_continuous.comp (torusPlaq_continuous M 0)
    exact (((cU.mul cM).add (cM.mul (continuous_star.comp cU))).const_smul (1 / 2 : ℂ)).sub
      ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp ((cU.mul cM).matrix_trace)).div_const 3)).smul continuous_const)
  have cKt : Continuous Ktot := continuous_finsetSum _ fun α _ => su3K_continuous.comp (torusPlaq_continuous M α)
  have cE2 : Continuous (fun U => (E_obs U * E_obs U).trace.re / 3) := (Complex.continuous_re.comp ((cE.mul cE).matrix_trace)).div_const 3
  have cK2 : Continuous (fun U => (Ktot U * Ktot U).trace.re / 3) := (Complex.continuous_re.comp ((cKt.mul cKt).matrix_trace)).div_const 3
  have cM2 : Continuous (fun U => (M_obs U * M_obs U).trace.re / 3) := (Complex.continuous_re.comp ((cM.mul cM).matrix_trace)).div_const 3
  have cEK : Continuous (fun U => (E_obs U * Ktot U).trace.re / 3) := (Complex.continuous_re.comp ((cE.mul cKt).matrix_trace)).div_const 3
  have hpt_abs (U : Configuration su3GaugeGroup (evenSide M)) :
      |(E_obs U * Ktot U).trace.re / 3| ≤
      Real.sqrt ((M_obs U * M_obs U).trace.re / 3) * Real.sqrt ((Ktot U * Ktot U).trace.re / 3) := by
    have hE_st : star (E_obs U) = E_obs U := su3MatrixSymE_star _ (hM_star U)
    have hK_st : star (Ktot U) = Ktot U := by
      dsimp only [Ktot]; rw [star_sum]; exact Finset.sum_congr rfl fun α _ => su3K_star _
    have hcs := herm_trace_mul_cs (E_obs U) (Ktot U) hE_st hK_st
    have hE_le := su3MatrixSymE_sq_trace_and_le (torusPlaq M U 0) (hM_star U)
    have hM2_nn : 0 ≤ (M_obs U * M_obs U).trace.re / 3 := div_nonneg (herm_sq_trace_re_nonneg _ (hM_star U)) (by norm_num)
    have hK2_nn : 0 ≤ (Ktot U * Ktot U).trace.re / 3 := div_nonneg (herm_sq_trace_re_nonneg _ hK_st) (by norm_num)
    have hsq : ((E_obs U * Ktot U).trace.re / 3) ^ 2 ≤
        ((M_obs U * M_obs U).trace.re / 3) * ((Ktot U * Ktot U).trace.re / 3) := by
      have h1 : ((E_obs U * Ktot U).trace.re / 3) ^ 2 ≤
          ((E_obs U * E_obs U).trace.re / 3) * ((Ktot U * Ktot U).trace.re / 3) := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [hE_le.1, hE_le.2.2]) hK2_nn)
    rw [← Real.sqrt_mul hM2_nn]
    exact Real.abs_le_sqrt hsq
  have hcs_tot : torusExpect M β (fun U => (E_obs U * Ktot U).trace.re / 3) ^ 2 ≤
      torusExpect M β (fun U => (M_obs U * M_obs U).trace.re / 3) *
      torusExpect M β (fun U => (Ktot U * Ktot U).trace.re / 3) := by
    have h1 : |torusExpect M β (fun U => (E_obs U * Ktot U).trace.re / 3)| ≤
        torusExpect M β (fun U => Real.sqrt ((M_obs U * M_obs U).trace.re / 3) *
          Real.sqrt ((Ktot U * Ktot U).trace.re / 3)) := by
      have habs : |torusExpect M β (fun U => (E_obs U * Ktot U).trace.re / 3)| ≤
          torusExpect M β (fun U => |(E_obs U * Ktot U).trace.re / 3|) := by
        unfold torusExpect; exact abs_integral_le_integral_abs
      exact habs.trans (torusExpect_mono M β cEK.abs ((Real.continuous_sqrt.comp cM2).mul (Real.continuous_sqrt.comp cK2)) hpt_abs)
    have hsq1 : torusExpect M β (fun U => (E_obs U * Ktot U).trace.re / 3) ^ 2 ≤
        torusExpect M β (fun U => Real.sqrt ((M_obs U * M_obs U).trace.re / 3) *
          Real.sqrt ((Ktot U * Ktot U).trace.re / 3)) ^ 2 := by
      rw [← sq_abs]
      have hR_nn : 0 ≤ torusExpect M β (fun U => Real.sqrt ((M_obs U * M_obs U).trace.re / 3) *
          Real.sqrt ((Ktot U * Ktot U).trace.re / 3)) :=
        torusExpect_nonneg M β fun U => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hcs2 := torusExpect_cs M β
      (F := fun U => Real.sqrt ((M_obs U * M_obs U).trace.re / 3))
      (G := fun U => Real.sqrt ((Ktot U * Ktot U).trace.re / 3))
      (Real.continuous_sqrt.comp cM2) (Real.continuous_sqrt.comp cK2)
    have hM_sq : (fun U => Real.sqrt ((M_obs U * M_obs U).trace.re / 3) ^ 2) =
        fun U => (M_obs U * M_obs U).trace.re / 3 := funext fun U =>
      Real.sq_sqrt (div_nonneg (herm_sq_trace_re_nonneg _ (hM_star U)) (by norm_num))
    have hK_sq : (fun U => Real.sqrt ((Ktot U * Ktot U).trace.re / 3) ^ 2) =
        fun U => (Ktot U * Ktot U).trace.re / 3 := funext fun U =>
      Real.sq_sqrt (div_nonneg (herm_sq_trace_re_nonneg _ (by
        dsimp only [Ktot]; rw [star_sum]; exact Finset.sum_congr rfl fun α _ => su3K_star _)) (by norm_num))
    rw [hM_sq, hK_sq] at hcs2
    exact hsq1.trans hcs2
  have hforce := torusExpect_base_force_sq M β
  calc (-(β / 8 : ℝ) * torusExpect M β (fun U => (E_obs U * Ktot U).trace.re / 3)) ^ 2
      = (β ^ 2 / 64) * torusExpect M β (fun U => (E_obs U * Ktot U).trace.re / 3) ^ 2 := by ring
    _ ≤ (β ^ 2 / 64) * (torusExpect M β (fun U => (M_obs U * M_obs U).trace.re / 3) *
          torusExpect M β (fun U => (Ktot U * Ktot U).trace.re / 3)) :=
        mul_le_mul_of_nonneg_left hcs_tot (by positivity)
    _ = (β / 64) * (β * torusExpect M β (fun U => (Ktot U * Ktot U).trace.re / 3)) *
          torusExpect M β (fun U => (M_obs U * M_obs U).trace.re / 3) := by ring
    _ = (β / 64) * (48 * torusP3 M β) * torusExpect M β (fun U => (M_obs U * M_obs U).trace.re / 3) := by
        rw [← hforce]
    _ = (3 / 4 : ℝ) * β * torusP3 M β * torusExpect M β (fun U => (M_obs U * M_obs U).trace.re / 3) := by ring

/-- Master torus base-link `Φ_R` Casimir–Laplacian IBP for ANY `(0, 0)`-independent traceless Hermitian `M_obs`. -/
theorem torusExpect_base_PhiR_ibp (M : ℕ+) (β : ℝ)
    {M_obs : Configuration su3GaugeGroup (evenSide M) → M3}
    (cM : Continuous M_obs)
    (hM_star : ∀ U, star (M_obs U) = M_obs U)
    (hM_tr : ∀ U, (M_obs U).trace = 0)
    (hM_indep : ∀ U u, M_obs (Function.update U (0, 0) u) = M_obs U) :
    torusExpect M β (fun U =>
      (su3DerivK (torusPlaq M U 0) (Complex.I • su3K (torusPlaq M U 0)) * M_obs U).trace.re / 3) =
    (1 / 2 : ℝ) * torusExpect M β (fun U =>
      (su3DerivPhiR (torusPlaq M U 0)
        ((-(β / 3 : ℝ) : ℂ) • (Complex.I • ∑ α : Fin 6, su3K (torusPlaq M U α))) * M_obs U).trace.re / 3) := by
  have cDK : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      su3DerivK (torusPlaq M U 0) (Complex.I • su3K (torusPlaq M U 0))) := by
    have hrew : (fun U => su3DerivK (torusPlaq M U 0) (Complex.I • su3K (torusPlaq M U 0))) =
        fun U => (1 / 2 : ℂ) • (-su3K (torusPlaq M U 0) +
          ((3 * su3X (torusPlaq M U 0) : ℝ) : ℂ) • su3K (torusPlaq M U 0) +
          ((su3Y (torusPlaq M U 0) : ℝ) : ℂ) • su3Etl (torusPlaq M U 0)) :=
      funext fun U => (su3_r2_eq_self_force_sq_and_le_17_100 _).1
    rw [hrew]
    have cK := su3K_continuous.comp (torusPlaq_continuous M 0)
    have cE := su3Etl_continuous.comp (torusPlaq_continuous M 0)
    have cX := su3X_continuous.comp (torusPlaq_continuous M 0)
    have cY := su3Y_continuous.comp (torusPlaq_continuous M 0)
    exact ((cK.neg.add ((Complex.continuous_ofReal.comp (continuous_const.mul cX)).smul cK)).add
      ((Complex.continuous_ofReal.comp cY).smul cE)).const_smul (1 / 2 : ℂ)
  have cLHS : Continuous (fun U =>
      (su3DerivK (torusPlaq M U 0) (Complex.I • su3K (torusPlaq M U 0)) * M_obs U).trace.re / 3) :=
    (Complex.continuous_re.comp ((cDK.mul cM).matrix_trace)).div_const 3
  have cPhiR_arg : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      su3DerivPhiR (torusPlaq M U 0)
        ((-(β / 3 : ℝ) : ℂ) • (Complex.I • ∑ α : Fin 6, su3K (torusPlaq M U α)))) := by
    unfold su3DerivPhiR su3DerivK su3DerivEtl
    let U0 (U : Configuration su3GaugeGroup (evenSide M)) : M3 := su3Mat (torusPlaq M U 0)
    let Xarg (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
      (-(β / 3 : ℝ) : ℂ) • (Complex.I • ∑ α : Fin 6, su3K (torusPlaq M U α))
    have cU : Continuous U0 := su3Mat_continuous.comp (torusPlaq_continuous M 0)
    have cX := su3X_continuous.comp (torusPlaq_continuous M 0)
    have cY := su3Y_continuous.comp (torusPlaq_continuous M 0)
    have cK := su3K_continuous.comp (torusPlaq_continuous M 0)
    have cE := su3Etl_continuous.comp (torusPlaq_continuous M 0)
    have cXarg : Continuous Xarg :=
      ((continuous_finsetSum (Finset.univ : Finset (Fin 6)) fun α _ =>
        su3K_continuous.comp (torusPlaq_continuous M α)).const_smul Complex.I).const_smul (-(β / 3 : ℝ) : ℂ)
    have cXU : Continuous (fun U => Xarg U * U0 U) := cXarg.mul cU
    have cUsX : Continuous (fun U => star (U0 U) * Xarg U) := (continuous_star.comp cU).mul cXarg
    have cdK : Continuous (fun U => (-(1 / 2 : ℂ) * Complex.I) • (Xarg U * U0 U + star (U0 U) * Xarg U) -
        (((Xarg U * U0 U).trace.im / 3 : ℝ) : ℂ) • (1 : M3)) :=
      ((cXU.add cUsX).const_smul (-(1 / 2 : ℂ) * Complex.I)).sub
        ((Complex.continuous_ofReal.comp ((Complex.continuous_im.comp cXU.matrix_trace).div_const 3)).smul continuous_const)
    have cdE : Continuous (fun U => (1 / 2 : ℂ) • (Xarg U * U0 U - star (U0 U) * Xarg U) -
        (((Xarg U * U0 U).trace.re / 3 : ℝ) : ℂ) • (1 : M3)) :=
      ((cXU.sub cUsX).const_smul (1 / 2 : ℂ)).sub
        ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp cXU.matrix_trace).div_const 3)).smul continuous_const)
    exact ((((Complex.continuous_ofReal.comp ((continuous_const.mul cX).sub continuous_const)).smul cdK).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul cY)).smul cdE)).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul ((Complex.continuous_re.comp cXU.matrix_trace).div_const 3))).smul cK)).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul ((Complex.continuous_im.comp cXU.matrix_trace).div_const 3))).smul cE)
  have cRHS : Continuous (fun U =>
      (su3DerivPhiR (torusPlaq M U 0)
        ((-(β / 3 : ℝ) : ℂ) • (Complex.I • ∑ α : Fin 6, su3K (torusPlaq M U α))) * M_obs U).trace.re / 3) :=
    (Complex.continuous_re.comp ((cPhiR_arg.mul cM).matrix_trace)).div_const 3
  rw [torusExpect_eq_div M β cLHS, torusExpect_eq_div M β cRHS, ← mul_div_assoc,
    wilsonInt_split_baseEdge M β cLHS, wilsonInt_split_baseEdge M β cRHS]
  refine congrArg (· / torusZ M β) ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun V => ?_)
  let putBase (u : G3) : Configuration su3GaugeGroup (evenSide M) :=
    fun e => if h : e = (0, 0) then u else V ⟨e, h⟩
  have hupd (u : G3) : Function.update (putBase u) (0, 0) 1 = putBase 1 := by
    funext e; by_cases h : e = (0, 0)
    · subst h; simp [putBase]
    · simp [putBase, h]
  have hst (u : G3) : torusStaple M (putBase u) = torusStaple M (putBase 1) := by
    rw [← hupd u, torusStaple_update_base]
  have hM (u : G3) : M_obs (putBase u) = M_obs (putBase 1) := by
    rw [← hupd u, hM_indep]
  have hpl (u : G3) (α : Fin 6) : torusPlaq M (putBase u) α = u * torusStaple M (putBase 1) α := by
    unfold torusPlaq; rw [hst u]; change (if h : (0, 0) = (0, 0) then u else _) * _ = _; rw [dif_pos rfl]
  dsimp only
  change Real.exp (-β * restEnergy M (putBase 1)) *
      (∫ u : G3, ((su3DerivK (torusPlaq M (putBase u) 0) (Complex.I • su3K (torusPlaq M (putBase u) 0)) *
          M_obs (putBase u)).trace.re / 3) * singleLinkWeight β (torusStaple M (putBase 1)) u ∂su3Haar) =
    (1 / 2 : ℝ) * (Real.exp (-β * restEnergy M (putBase 1)) *
      (∫ u : G3, ((su3DerivPhiR (torusPlaq M (putBase u) 0)
          ((-(β / 3 : ℝ) : ℂ) • (Complex.I • ∑ α : Fin 6, su3K (torusPlaq M (putBase u) α))) *
          M_obs (putBase u)).trace.re / 3) * singleLinkWeight β (torusStaple M (putBase 1)) u ∂su3Haar))
  simp_rw [hpl, hM]
  rw [singleLink_PhiR_ibp β (torusStaple M (putBase 1)) (hM_star (putBase 1)) (hM_tr (putBase 1))]; ring

/-- Master torus base-link quadratic preimage bounds (`W_{k2}`, `W_{Ha2}`, `W_{Ha2,h}`) for ANY `(0, 0)`-independent Hermitian `M_obs`! -/
theorem torusExpect_base_quad_preimage_bounds (M : ℕ+) {β : ℝ} (_hβ : 0 ≤ β)
    {M_obs : Configuration su3GaugeGroup (evenSide M) → M3}
    (cM : Continuous M_obs)
    (hM_star : ∀ U, star (M_obs U) = M_obs U)
    (hM_indep : ∀ U u, M_obs (Function.update U (0, 0) u) = M_obs U) :
    let m (U : Configuration su3GaugeGroup (evenSide M)) : ℝ := (M_obs U * M_obs U).trace.re / 3
    torusExpect M β (fun U => (su3Km (torusPlaq M U 0) (M_obs U)) ^ 2) ≤
      (1 / 18 : ℝ) * torusExpect M β m +
        Real.sqrt ((243 / 10000 : ℝ) * torusExpect M β (fun U => m U ^ 2) * (8 * β * torusP3 M β)) ∧
    torusExpect M β (fun U => su3Ha (torusPlaq M U 0) (M_obs U)) ≤
      (4 / 9 : ℝ) * torusExpect M β m +
        Real.sqrt ((388 / 10000 : ℝ) * torusExpect M β (fun U => m U ^ 2) * (8 * β * torusP3 M β)) ∧
    torusExpect M β (fun U => su3Ha (torusPlaq M U 0) (M_obs U)) ≤
      (1 / 2 : ℝ) * torusExpect M β m +
        Real.sqrt ((337 / 10000 : ℝ) * torusExpect M β (fun U => m U ^ 2) * (8 * β * torusP3 M β)) := by
  intro m
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  have cU : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => su3Mat (torusPlaq M U 0)) :=
    su3Mat_continuous.comp (torusPlaq_continuous M 0)
  have cUM : Continuous (fun U => su3Mat (torusPlaq M U 0) * M_obs U) := cU.mul cM
  have cm : Continuous m := (Complex.continuous_re.comp ((cM.mul cM).matrix_trace)).div_const 3
  have cKm : Continuous (fun U => su3Km (torusPlaq M U 0) (M_obs U)) := (Complex.continuous_im.comp cUM.matrix_trace).div_const 3
  have cEm : Continuous (fun U => su3Em (torusPlaq M U 0) (M_obs U)) := (Complex.continuous_re.comp cUM.matrix_trace).div_const 3
  have cRe2 : Continuous (fun U => su3ReUM2 (torusPlaq M U 0) (M_obs U)) := (Complex.continuous_re.comp ((cUM.mul cUM).matrix_trace)).div_const 3
  have cHa : Continuous (fun U => su3Ha (torusPlaq M U 0) (M_obs U)) :=
    ((continuous_const.mul cm).add (continuous_const.mul cRe2)).sub (cEm.pow 2)
  have cDW (a : Fin 8) : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3) :=
    continuous_const.mul (continuous_finsetSum _ fun α _ =>
      (Complex.continuous_re.comp ((continuous_const.mul (su3Mat_continuous.comp (torusPlaq_continuous M α))).matrix_trace)).div_const 3)
  -- Exact energy `E[∑_a (D_a log W)²] = 16 β P_3`!
  have hDW_sum_eq (U : Configuration su3GaugeGroup (evenSide M)) :
      (∑ a : Fin 8, (β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3) ^ 2) =
      (β ^ 2 / 3) * (((∑ α : Fin 6, su3K (torusPlaq M U α)) * (∑ α : Fin 6, su3K (torusPlaq M U α))).trace.re / 3) := by
    set Ktot : M3 := ∑ α : Fin 6, su3K (torusPlaq M U α)
    have hKt_st : star Ktot = Ktot := by dsimp only [Ktot]; rw [star_sum]; exact Finset.sum_congr rfl fun α _ => su3K_star _
    have hKt_tr : Ktot.trace = 0 := by dsimp only [Ktot]; rw [Matrix.trace_sum]; exact Finset.sum_eq_zero fun α _ => su3K_trace _
    have hterm (a : Fin 8) :
        (∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3) =
        (1 / 3 : ℝ) * (gellMannE a * (Complex.I • Ktot)).trace.re := by
      dsimp only [Ktot]
      rw [Finset.smul_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hEa_st : star (gellMannE a) = -gellMannE a := (gellMannE_mem_su3 a).1
      have hEa_tr : (gellMannE a).trace = 0 := (gellMannE_mem_su3 a).2
      have hE_zero : (gellMannE a * su3Etl (torusPlaq M U α)).trace.re = 0 := by
        have h1 : star (gellMannE a * su3Etl (torusPlaq M U α)) = -(su3Etl (torusPlaq M U α) * gellMannE a) := by
          rw [star_mul, hEa_st, su3Etl_star, mul_neg]
        have hc := Matrix.trace_conjTranspose (gellMannE a * su3Etl (torusPlaq M U α))
        rw [← Matrix.star_eq_conjTranspose, h1, Matrix.trace_neg, Matrix.trace_mul_comm] at hc
        have h2 := congrArg Complex.re hc; simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h2; linarith
      rw [su3_four_channel_decomp (torusPlaq M U α)]
      simp only [smul_add, mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
        hEa_tr, smul_eq_mul, mul_zero, add_zero, Complex.add_re, hE_zero, zero_add]; ring
    have hparseval : (∑ a : Fin 8, ((gellMannE a * (Complex.I • Ktot)).trace.re) ^ 2) = (Ktot * Ktot).trace.re := by
      have hst := gellMannE_sum_trace_mul_sq (Complex.I • Ktot) (Complex.I • Ktot)
      have hre := congrArg Complex.re hst; rw [Complex.re_sum] at hre
      have him0 (a : Fin 8) : (gellMannE a * (Complex.I • Ktot)).trace.im = 0 := by
        have h1 : star (gellMannE a * (Complex.I • Ktot)) = (Complex.I • Ktot) * gellMannE a := by
          rw [star_mul, (gellMannE_mem_su3 a).1, star_smul, hKt_st]; simp
        have hc := Matrix.trace_conjTranspose (gellMannE a * (Complex.I • Ktot))
        rw [← Matrix.star_eq_conjTranspose, h1, Matrix.trace_mul_comm] at hc
        have h2 := congrArg Complex.im hc; simp only [Complex.star_def, Complex.conj_im] at h2; linarith
      have hlhs : (∑ a : Fin 8, ((gellMannE a * (Complex.I • Ktot)).trace.re) ^ 2) =
          ∑ a : Fin 8, ((gellMannE a * (Complex.I • Ktot)).trace * (gellMannE a * (Complex.I • Ktot)).trace).re :=
        Finset.sum_congr rfl fun a _ => by rw [sq, Complex.mul_re, him0 a]; ring
      rw [hlhs, hre, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
        Matrix.trace_neg, neg_neg, Matrix.trace_smul, hKt_tr]; simp
    calc (∑ a : Fin 8, (β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3) ^ 2)
        = (β ^ 2 / 9) * ∑ a : Fin 8, ((gellMannE a * (Complex.I • Ktot)).trace.re) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [hterm a]; ring
      _ = (β ^ 2 / 3) * ((Ktot * Ktot).trace.re / 3) := by rw [hparseval]; ring
  have hDW_E : torusExpect M β (fun U =>
      ∑ a : Fin 8, (β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3) ^ 2) =
      16 * β * torusP3 M β := by
    simp_rw [hDW_sum_eq, torusExpect_const_mul]
    have hforce := torusExpect_base_force_sq M β
    calc (β ^ 2 / 3) * torusExpect M β (fun U =>
            ((∑ α : Fin 6, su3K (torusPlaq M U α)) * (∑ α : Fin 6, su3K (torusPlaq M U α))).trace.re / 3)
        = (β / 3) * (β * torusExpect M β (fun U =>
            ((∑ α : Fin 6, su3K (torusPlaq M U α)) * (∑ α : Fin 6, su3K (torusPlaq M U α))).trace.re / 3)) := by ring
      _ = (β / 3) * (48 * torusP3 M β) := by rw [← hforce]
      _ = 16 * β * torusP3 M β := by ring
  -- Master helper: for ANY `(c1, c2, c3, C)` whose gradient energy is `≤ (1/2) C m²`, `E[L] ≤ √(C E[m²] (8 β P_3))`!
  have hmaster (c1 c2 c3 C : ℝ) (hC_nn : 0 ≤ C)
      (hgrad : ∀ U, (∑ a : Fin 8,
        (2 * c1 * su3Km (torusPlaq M U 0) (M_obs U) * ((gellMannE a * (su3Mat (torusPlaq M U 0) * M_obs U)).trace.im / 3) +
         2 * c2 * su3Em (torusPlaq M U 0) (M_obs U) * ((gellMannE a * (su3Mat (torusPlaq M U 0) * M_obs U)).trace.re / 3) +
         2 * c3 * ((gellMannE a * ((su3Mat (torusPlaq M U 0) * M_obs U) * (su3Mat (torusPlaq M U 0) * M_obs U))).trace.re / 3)) ^ 2) ≤
        (1 / 2 : ℝ) * C * m U ^ 2) :
      torusExpect M β (fun U =>
        ((16 / 3 : ℝ) * c1 + (2 / 3 : ℝ) * c2 - 6 * c3) * ((su3Km (torusPlaq M U 0) (M_obs U)) ^ 2 - m U / 18) +
        ((2 / 3 : ℝ) * c1 + (16 / 3 : ℝ) * c2 + 6 * c3) * ((su3Em (torusPlaq M U 0) (M_obs U)) ^ 2 - m U / 18) +
        (-(1 / 3 : ℝ) * c1 + (1 / 3 : ℝ) * c2 + (14 / 3 : ℝ) * c3) * su3ReUM2 (torusPlaq M U 0) (M_obs U)) ≤
      Real.sqrt (C * torusExpect M β (fun U => m U ^ 2) * (8 * β * torusP3 M β)) := by
    let dΦ (a : Fin 8) (U : Configuration su3GaugeGroup (evenSide M)) : ℝ :=
      2 * c1 * su3Km (torusPlaq M U 0) (M_obs U) * ((gellMannE a * (su3Mat (torusPlaq M U 0) * M_obs U)).trace.im / 3) +
      2 * c2 * su3Em (torusPlaq M U 0) (M_obs U) * ((gellMannE a * (su3Mat (torusPlaq M U 0) * M_obs U)).trace.re / 3) +
      2 * c3 * ((gellMannE a * ((su3Mat (torusPlaq M U 0) * M_obs U) * (su3Mat (torusPlaq M U 0) * M_obs U))).trace.re / 3)
    have cdΦ (a : Fin 8) : Continuous (dΦ a) :=
      (((continuous_const.mul cKm).mul ((Complex.continuous_im.comp ((continuous_const.mul cUM).matrix_trace)).div_const 3)).add
       ((continuous_const.mul cEm).mul ((Complex.continuous_re.comp ((continuous_const.mul cUM).matrix_trace)).div_const 3))).add
      (continuous_const.mul ((Complex.continuous_re.comp ((continuous_const.mul (cUM.mul cUM)).matrix_trace)).div_const 3))
    have cL : Continuous (fun U =>
        ((16 / 3 : ℝ) * c1 + (2 / 3 : ℝ) * c2 - 6 * c3) * ((su3Km (torusPlaq M U 0) (M_obs U)) ^ 2 - m U / 18) +
        ((2 / 3 : ℝ) * c1 + (16 / 3 : ℝ) * c2 + 6 * c3) * ((su3Em (torusPlaq M U 0) (M_obs U)) ^ 2 - m U / 18) +
        (-(1 / 3 : ℝ) * c1 + (1 / 3 : ℝ) * c2 + (14 / 3 : ℝ) * c3) * su3ReUM2 (torusPlaq M U 0) (M_obs U)) :=
      ((continuous_const.mul ((cKm.pow 2).sub (cm.div_const 18))).add
       (continuous_const.mul ((cEm.pow 2).sub (cm.div_const 18)))).add (continuous_const.mul cRe2)
    have cR : Continuous (fun U =>
        ∑ a : Fin 8, dΦ a U * (β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3)) :=
      continuous_finsetSum _ fun a _ => (cdΦ a).mul (cDW a)
    have hibp : torusExpect M β (fun U =>
          ((16 / 3 : ℝ) * c1 + (2 / 3 : ℝ) * c2 - 6 * c3) * ((su3Km (torusPlaq M U 0) (M_obs U)) ^ 2 - m U / 18) +
          ((2 / 3 : ℝ) * c1 + (16 / 3 : ℝ) * c2 + 6 * c3) * ((su3Em (torusPlaq M U 0) (M_obs U)) ^ 2 - m U / 18) +
          (-(1 / 3 : ℝ) * c1 + (1 / 3 : ℝ) * c2 + (14 / 3 : ℝ) * c3) * su3ReUM2 (torusPlaq M U 0) (M_obs U)) =
        torusExpect M β (fun U =>
          ∑ a : Fin 8, dΦ a U * (β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3)) := by
      rw [torusExpect_eq_div M β cL, torusExpect_eq_div M β cR,
        wilsonInt_split_baseEdge M β cL, wilsonInt_split_baseEdge M β cR]
      refine congrArg (· / torusZ M β) (integral_congr_ae (.of_forall fun V => ?_))
      let putBase (u : G3) : Configuration su3GaugeGroup (evenSide M) :=
        fun e => if h : e = (0, 0) then u else V ⟨e, h⟩
      have hupd (u : G3) : Function.update (putBase u) (0, 0) 1 = putBase 1 := by
        funext e; by_cases h : e = (0, 0)
        · subst h; simp [putBase]
        · simp [putBase, h]
      have hst (u : G3) : torusStaple M (putBase u) = torusStaple M (putBase 1) := by
        rw [← hupd u, torusStaple_update_base]
      have hM (u : G3) : M_obs (putBase u) = M_obs (putBase 1) := by
        rw [← hupd u, hM_indep]
      have hpl (u : G3) (α : Fin 6) : torusPlaq M (putBase u) α = u * torusStaple M (putBase 1) α := by
        unfold torusPlaq; rw [hst u]; change (if h : (0, 0) = (0, 0) then u else _) * _ = _; rw [dif_pos rfl]
      dsimp only [m, dΦ]; congr 1
      have h1 : (fun u : G3 =>
          (((16 / 3 : ℝ) * c1 + (2 / 3 : ℝ) * c2 - 6 * c3) * ((su3Km (torusPlaq M (putBase u) 0) (M_obs (putBase u))) ^ 2 - (M_obs (putBase u) * M_obs (putBase u)).trace.re / 3 / 18) +
           ((2 / 3 : ℝ) * c1 + (16 / 3 : ℝ) * c2 + 6 * c3) * ((su3Em (torusPlaq M (putBase u) 0) (M_obs (putBase u))) ^ 2 - (M_obs (putBase u) * M_obs (putBase u)).trace.re / 3 / 18) +
           (-(1 / 3 : ℝ) * c1 + (1 / 3 : ℝ) * c2 + (14 / 3 : ℝ) * c3) * su3ReUM2 (torusPlaq M (putBase u) 0) (M_obs (putBase u))) *
          singleLinkWeight β (torusStaple M (putBase 1)) u) =
          fun u : G3 =>
          (((16 / 3 : ℝ) * c1 + (2 / 3 : ℝ) * c2 - 6 * c3) * ((su3Km (u * torusStaple M (putBase 1) 0) (M_obs (putBase 1))) ^ 2 - (M_obs (putBase 1) * M_obs (putBase 1)).trace.re / 3 / 18) +
           ((2 / 3 : ℝ) * c1 + (16 / 3 : ℝ) * c2 + 6 * c3) * ((su3Em (u * torusStaple M (putBase 1) 0) (M_obs (putBase 1))) ^ 2 - (M_obs (putBase 1) * M_obs (putBase 1)).trace.re / 3 / 18) +
           (-(1 / 3 : ℝ) * c1 + (1 / 3 : ℝ) * c2 + (14 / 3 : ℝ) * c3) * su3ReUM2 (u * torusStaple M (putBase 1) 0) (M_obs (putBase 1))) *
          singleLinkWeight β (torusStaple M (putBase 1)) u := funext fun u => by rw [hpl u 0, hM u]
      have h2 : (fun u : G3 =>
          (∑ a : Fin 8,
            (2 * c1 * su3Km (torusPlaq M (putBase u) 0) (M_obs (putBase u)) * ((gellMannE a * (su3Mat (torusPlaq M (putBase u) 0) * M_obs (putBase u))).trace.im / 3) +
             2 * c2 * su3Em (torusPlaq M (putBase u) 0) (M_obs (putBase u)) * ((gellMannE a * (su3Mat (torusPlaq M (putBase u) 0) * M_obs (putBase u))).trace.re / 3) +
             2 * c3 * ((gellMannE a * ((su3Mat (torusPlaq M (putBase u) 0) * M_obs (putBase u)) * (su3Mat (torusPlaq M (putBase u) 0) * M_obs (putBase u)))).trace.re / 3)) *
            (β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M (putBase u) α)).trace.re / 3)) *
          singleLinkWeight β (torusStaple M (putBase 1)) u) =
          fun u : G3 =>
          (∑ a : Fin 8,
            (2 * c1 * su3Km (u * torusStaple M (putBase 1) 0) (M_obs (putBase 1)) * ((gellMannE a * (su3Mat (u * torusStaple M (putBase 1) 0) * M_obs (putBase 1))).trace.im / 3) +
             2 * c2 * su3Em (u * torusStaple M (putBase 1) 0) (M_obs (putBase 1)) * ((gellMannE a * (su3Mat (u * torusStaple M (putBase 1) 0) * M_obs (putBase 1))).trace.re / 3) +
             2 * c3 * ((gellMannE a * ((su3Mat (u * torusStaple M (putBase 1) 0) * M_obs (putBase 1)) * (su3Mat (u * torusStaple M (putBase 1) 0) * M_obs (putBase 1)))).trace.re / 3)) *
            (β * ∑ α : Fin 6, (gellMannE a * su3Mat (u * torusStaple M (putBase 1) α)).trace.re / 3)) *
          singleLinkWeight β (torusStaple M (putBase 1)) u := funext fun u => by simp_rw [hpl, hM]
      change (∫ u : G3, _ * singleLinkWeight β (torusStaple M (putBase 1)) u ∂su3Haar) =
        (∫ u : G3, _ * singleLinkWeight β (torusStaple M (putBase 1)) u ∂su3Haar)
      rw [h1, h2]
      exact singleLink_quad_preimage_ibp β (torusStaple M (putBase 1)) (hM_star (putBase 1)) c1 c2 c3
    rw [hibp]
    -- Pointwise Cauchy–Schwarz over `a : Fin 8` + expectation Cauchy–Schwarz!
    have hpt_le (U : Configuration su3GaugeGroup (evenSide M)) :
        (∑ a : Fin 8, dΦ a U * (β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3)) ≤
        Real.sqrt ((1 / 2 : ℝ) * C * m U ^ 2) *
          Real.sqrt (∑ a : Fin 8, (β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3) ^ 2) := by
      have hcs8 : (∑ a : Fin 8, dΦ a U * (β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3)) ^ 2 ≤
          (∑ a : Fin 8, dΦ a U ^ 2) *
          (∑ a : Fin 8, (β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      have h1 : (∑ a : Fin 8, dΦ a U ^ 2) *
            (∑ a : Fin 8, (β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3) ^ 2) ≤
          ((1 / 2 : ℝ) * C * m U ^ 2) *
            (∑ a : Fin 8, (β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3) ^ 2) :=
        mul_le_mul_of_nonneg_right (hgrad U) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (hcs8.trans h1)
    have hE1 := torusExpect_mono M β
      (F := fun U => ∑ a : Fin 8, dΦ a U * (β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3))
      (G := fun U => Real.sqrt ((1 / 2 : ℝ) * C * m U ^ 2) *
        Real.sqrt (∑ a : Fin 8, (β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3) ^ 2))
      cR (((continuous_const.mul (cm.pow 2)).sqrt).mul
        ((continuous_finsetSum (Finset.univ : Finset (Fin 8)) fun a _ => (cDW a).pow 2).sqrt)) hpt_le
    have hcs_E := torusExpect_cs M β
      (F := fun U => Real.sqrt ((1 / 2 : ℝ) * C * m U ^ 2))
      (G := fun U => Real.sqrt (∑ a : Fin 8, (β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3) ^ 2))
      ((continuous_const.mul (cm.pow 2)).sqrt)
      ((continuous_finsetSum (Finset.univ : Finset (Fin 8)) fun a _ => (cDW a).pow 2).sqrt)
    have hsqL : (fun U => Real.sqrt ((1 / 2 : ℝ) * C * m U ^ 2) ^ 2) = fun U => (1 / 2 : ℝ) * C * m U ^ 2 :=
      funext fun U => Real.sq_sqrt (by positivity)
    have hsqR : (fun U => Real.sqrt (∑ a : Fin 8, (β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3) ^ 2) ^ 2) =
        fun U => ∑ a : Fin 8, (β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3) ^ 2 :=
      funext fun U => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hsqL, hsqR, torusExpect_const_mul, hDW_E] at hcs_E
    have hE_le : torusExpect M β (fun U => Real.sqrt ((1 / 2 : ℝ) * C * m U ^ 2) *
          Real.sqrt (∑ a : Fin 8, (β * ∑ α : Fin 6, (gellMannE a * su3Mat (torusPlaq M U α)).trace.re / 3) ^ 2)) ≤
        Real.sqrt (C * torusExpect M β (fun U => m U ^ 2) * (8 * β * torusP3 M β)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have heq : (1 / 2 : ℝ) * C * torusExpect M β (fun U => m U ^ 2) * (16 * β * torusP3 M β) =
          C * torusExpect M β (fun U => m U ^ 2) * (8 * β * torusP3 M β) := by ring
      rwa [← heq]
    exact hE1.trans hE_le
  refine ⟨?_, ?_, ?_⟩
  · -- `W_{k2}`: `(103/480, -23/480, 3/160)` → `E[k_M² - m/18] ≤ √((243/10000) E[m²] (8 β P_3))`!
    have hm := hmaster (103 / 480) (-23 / 480) (3 / 160) (243 / 10000) (by norm_num) fun U => by
      have hg := (su3_quad_preimages_grad_bounds (torusPlaq M U 0) (hM_star U)).1
      refine le_trans ?_ hg
      exact le_of_eq (Finset.sum_congr rfl fun a _ => by ring)
    have hrew : (fun U =>
        ((16 / 3 : ℝ) * (103 / 480) + (2 / 3 : ℝ) * (-23 / 480) - 6 * (3 / 160)) * ((su3Km (torusPlaq M U 0) (M_obs U)) ^ 2 - m U / 18) +
        ((2 / 3 : ℝ) * (103 / 480) + (16 / 3 : ℝ) * (-23 / 480) + 6 * (3 / 160)) * ((su3Em (torusPlaq M U 0) (M_obs U)) ^ 2 - m U / 18) +
        (-(1 / 3 : ℝ) * (103 / 480) + (1 / 3 : ℝ) * (-23 / 480) + (14 / 3 : ℝ) * (3 / 160)) * su3ReUM2 (torusPlaq M U 0) (M_obs U)) =
        fun U => (su3Km (torusPlaq M U 0) (M_obs U)) ^ 2 - (1 / 18 : ℝ) * m U := funext fun U => by ring
    rw [hrew, torusExpect_sub M β
      (F := fun U => (su3Km (torusPlaq M U 0) (M_obs U)) ^ 2)
      (G := fun U => (1 / 18 : ℝ) * m U) (cKm.pow 2) (continuous_const.mul cm), torusExpect_const_mul] at hm
    linarith
  · -- `W_{Ha2}`: `(13/60, -23/60, 3/20)` → `E[H_a - (4/9) m] ≤ √((388/10000) E[m²] (8 β P_3))`!
    have hm := hmaster (13 / 60) (-23 / 60) (3 / 20) (388 / 10000) (by norm_num) fun U => by
      have hg := (su3_quad_preimages_grad_bounds (torusPlaq M U 0) (hM_star U)).2.1
      refine le_trans ?_ hg
      exact le_of_eq (Finset.sum_congr rfl fun a _ => by ring)
    have hrew : (fun U =>
        ((16 / 3 : ℝ) * (13 / 60) + (2 / 3 : ℝ) * (-23 / 60) - 6 * (3 / 20)) * ((su3Km (torusPlaq M U 0) (M_obs U)) ^ 2 - m U / 18) +
        ((2 / 3 : ℝ) * (13 / 60) + (16 / 3 : ℝ) * (-23 / 60) + 6 * (3 / 20)) * ((su3Em (torusPlaq M U 0) (M_obs U)) ^ 2 - m U / 18) +
        (-(1 / 3 : ℝ) * (13 / 60) + (1 / 3 : ℝ) * (-23 / 60) + (14 / 3 : ℝ) * (3 / 20)) * su3ReUM2 (torusPlaq M U 0) (M_obs U)) =
        fun U => su3Ha (torusPlaq M U 0) (M_obs U) - (4 / 9 : ℝ) * m U := funext fun U => by
      unfold su3Ha; dsimp only [m]; ring
    rw [hrew, torusExpect_sub M β
      (F := fun U => su3Ha (torusPlaq M U 0) (M_obs U))
      (G := fun U => (4 / 9 : ℝ) * m U) cHa (continuous_const.mul cm), torusExpect_const_mul] at hm
    linarith
  · -- `W_{Ha2,h}`: `(27/160, -27/160, 21/160)` → `E[H_a - (1/2) m] ≤ E[(1/2) reUM2] ≤ √((337/10000) E[m²] (8 β P_3))`!
    have hm := hmaster (27 / 160) (-27 / 160) (21 / 160) (337 / 10000) (by norm_num) fun U => by
      have hg := (su3_quad_preimages_grad_bounds (torusPlaq M U 0) (hM_star U)).2.2
      refine le_trans ?_ hg
      exact le_of_eq (Finset.sum_congr rfl fun a _ => by ring)
    have hrew : (fun U =>
        ((16 / 3 : ℝ) * (27 / 160) + (2 / 3 : ℝ) * (-27 / 160) - 6 * (21 / 160)) * ((su3Km (torusPlaq M U 0) (M_obs U)) ^ 2 - m U / 18) +
        ((2 / 3 : ℝ) * (27 / 160) + (16 / 3 : ℝ) * (-27 / 160) + 6 * (21 / 160)) * ((su3Em (torusPlaq M U 0) (M_obs U)) ^ 2 - m U / 18) +
        (-(1 / 3 : ℝ) * (27 / 160) + (1 / 3 : ℝ) * (-27 / 160) + (14 / 3 : ℝ) * (21 / 160)) * su3ReUM2 (torusPlaq M U 0) (M_obs U)) =
        fun U => (1 / 2 : ℝ) * su3ReUM2 (torusPlaq M U 0) (M_obs U) := funext fun U => by ring
    rw [hrew] at hm
    have hle_Ha : torusExpect M β (fun U => su3Ha (torusPlaq M U 0) (M_obs U) - (1 / 2 : ℝ) * m U) ≤
        torusExpect M β (fun U => (1 / 2 : ℝ) * su3ReUM2 (torusPlaq M U 0) (M_obs U)) :=
      torusExpect_mono M β (cHa.sub (continuous_const.mul cm)) (continuous_const.mul cRe2) fun U => by
        unfold su3Ha; dsimp only [m]; nlinarith [sq_nonneg (su3Em (torusPlaq M U 0) (M_obs U))]
    rw [torusExpect_sub M β
      (F := fun U => su3Ha (torusPlaq M U 0) (M_obs U))
      (G := fun U => (1 / 2 : ℝ) * m U) cHa (continuous_const.mul cm), torusExpect_const_mul] at hle_Ha
    linarith

/-! ### 2D. Arbitrary-Edge Torus Symmetry Lift (`shiftVec`, `edgeDirSym`) & Conjugated-Plaquette IBP -/

/-- Full 4D site translation `shiftVec x U (y, κ) = U (y + x, κ)` on `(2M)⁴`. -/
def shiftVec {M : ℕ+} (x : Site (evenSide M)) (U : Configuration su3GaugeGroup (evenSide M)) :
    Configuration su3GaugeGroup (evenSide M) :=
  shiftConfig 3 (x 3) (shiftConfig 2 (x 2) (shiftConfig 1 (x 1) (shiftConfig 0 (x 0) U)))

lemma shiftVec_apply {M : ℕ+} (x : Site (evenSide M)) (U : Configuration su3GaugeGroup (evenSide M))
    (y : Site (evenSide M)) (κ : Axis) :
    shiftVec x U (y, κ) = U (y + x, κ) := by
  unfold shiftVec shiftConfig
  congr 1; refine Prod.ext (funext fun ν => ?_) rfl
  simp only [Pi.add_apply]
  match ν with
  | 0 => simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Axis) ≠ 1),
      Pi.single_eq_of_ne (by decide : (0 : Axis) ≠ 2), Pi.single_eq_of_ne (by decide : (0 : Axis) ≠ 3), add_zero]
  | 1 => simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 0),
      Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 2), Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 3), add_zero]
  | 2 => simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 1), Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 3), add_zero]
  | 3 => simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (3 : Axis) ≠ 0),
      Pi.single_eq_of_ne (by decide : (3 : Axis) ≠ 1), Pi.single_eq_of_ne (by decide : (3 : Axis) ≠ 2), add_zero]

lemma wilsonInt_shiftVec (M : ℕ+) (β : ℝ) (x : Site (evenSide M))
    (F : Configuration su3GaugeGroup (evenSide M) → ℝ) :
    wilsonInt M β (fun U => F (shiftVec x U)) = wilsonInt M β F := by
  unfold shiftVec
  rw [wilsonInt_shiftConfig M β 0 (x 0) (fun U => F (shiftConfig 3 (x 3) (shiftConfig 2 (x 2) (shiftConfig 1 (x 1) U)))),
    wilsonInt_shiftConfig M β 1 (x 1) (fun U => F (shiftConfig 3 (x 3) (shiftConfig 2 (x 2) U))),
    wilsonInt_shiftConfig M β 2 (x 2) (fun U => F (shiftConfig 3 (x 3) U)),
    wilsonInt_shiftConfig M β 3 (x 3) F]

lemma torusExpect_shiftVec (M : ℕ+) (β : ℝ) (x : Site (evenSide M))
    {F : Configuration su3GaugeGroup (evenSide M) → ℝ} (cF : Continuous F) :
    torusExpect M β (fun U => F (shiftVec x U)) = torusExpect M β F := by
  have cS : Continuous (shiftVec (M := M) x) := continuous_pi fun e => by
    have : (fun U : Configuration su3GaugeGroup (evenSide M) => shiftVec x U e) = fun U => U (e.1 + x, e.2) :=
      funext fun U => shiftVec_apply x U e.1 e.2
    rw [this]; exact continuous_apply _
  rw [torusExpect_eq_div M β (F := fun U => F (shiftVec x U)) (cF.comp cS),
    torusExpect_eq_div M β cF, wilsonInt_shiftVec]

/-- Canonical axis permutation sending `0 ↦ μ` and `1 ↦ ν` for any `μ ≠ ν`. -/
def axisPerm01 (μ ν : Axis) : Equiv.Perm Axis :=
  let σ1 := Equiv.swap (0 : Axis) μ
  (Equiv.swap (1 : Axis) (σ1.symm ν)).trans σ1

lemma axisPerm01_zero {μ ν : Axis} (h : μ ≠ ν) : axisPerm01 μ ν 0 = μ := by
  fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl h | decide

lemma axisPerm01_one {μ ν : Axis} (h : μ ≠ ν) : axisPerm01 μ ν 1 = ν := by
  fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl h | decide

/-- Oriented plaquette starting at edge `(x, μ)` in signed direction `(ν, negDir)` (`μ ≠ ν`). -/
def plaqAtEdge {M : ℕ+} (U : Configuration su3GaugeGroup (evenSide M))
    (x : Site (evenSide M)) (μ ν : Axis) (negDir : Bool) : G3 :=
  if negDir then
    U (x, μ) * (U (x + Pi.single μ 1 - Pi.single ν 1, ν))⁻¹ * (U (x - Pi.single ν 1, μ))⁻¹ * U (x - Pi.single ν 1, ν)
  else
    U (x, μ) * U (x + Pi.single μ 1, ν) * (U (x + Pi.single ν 1, μ))⁻¹ * (U (x, ν))⁻¹

/-- Torus symmetry `edgeDirSym x μ ν negDir` sending base `(0, 0)` to `(x, μ)` and `torusPlaq 0` to `plaqAtEdge x μ ν negDir`. -/
def edgeDirSym {M : ℕ+} (x : Site (evenSide M)) (μ ν : Axis) (negDir : Bool)
    (U : Configuration su3GaugeGroup (evenSide M)) : Configuration su3GaugeGroup (evenSide M) :=
  if negDir then reflectConfig 1 (permConfig (axisPerm01 μ ν) (shiftVec x U))
  else permConfig (axisPerm01 μ ν) (shiftVec x U)

/-- Exact inverse of `edgeDirSym x μ ν negDir`. -/
def edgeDirSymInv {M : ℕ+} (x : Site (evenSide M)) (μ ν : Axis) (negDir : Bool)
    (U : Configuration su3GaugeGroup (evenSide M)) : Configuration su3GaugeGroup (evenSide M) :=
  shiftVec (-x) (permConfig (axisPerm01 μ ν).symm (if negDir then reflectConfig 1 U else U))

lemma edgeDirSym_continuous (M : ℕ+) (x : Site (evenSide M)) (μ ν : Axis) (negDir : Bool) :
    Continuous (edgeDirSym (M := M) x μ ν negDir) := by
  have cShift : Continuous (shiftVec (M := M) x) := continuous_pi fun e => by
    have : (fun U => shiftVec x U e) = fun U => U (e.1 + x, e.2) := funext fun U => shiftVec_apply x U e.1 e.2
    rw [this]; exact continuous_apply _
  have cPerm : Continuous (permConfig (l := evenSide M) (axisPerm01 μ ν)) :=
    continuous_pi fun e => continuous_apply _
  have cRefl : Continuous (reflectConfig (l := evenSide M) 1) := continuous_pi fun e => by
    unfold reflectConfig; split_ifs
    · exact ContinuousInv.continuous_inv.comp (continuous_apply _)
    · exact continuous_apply _
  unfold edgeDirSym; split_ifs
  · exact cRefl.comp (cPerm.comp cShift)
  · exact cPerm.comp cShift

lemma edgeDirSymInv_continuous (M : ℕ+) (x : Site (evenSide M)) (μ ν : Axis) (negDir : Bool) :
    Continuous (edgeDirSymInv (M := M) x μ ν negDir) := by
  have cShift : Continuous (shiftVec (M := M) (-x)) := continuous_pi fun e => by
    have : (fun U => shiftVec (-x) U e) = fun U => U (e.1 + -x, e.2) := funext fun U => shiftVec_apply (-x) U e.1 e.2
    rw [this]; exact continuous_apply _
  have cPerm : Continuous (permConfig (l := evenSide M) (axisPerm01 μ ν).symm) :=
    continuous_pi fun e => continuous_apply _
  have cRefl : Continuous (reflectConfig (l := evenSide M) 1) := continuous_pi fun e => by
    unfold reflectConfig; split_ifs
    · exact ContinuousInv.continuous_inv.comp (continuous_apply _)
    · exact continuous_apply _
  unfold edgeDirSymInv; split_ifs
  · exact cShift.comp (cPerm.comp cRefl)
  · exact cShift.comp cPerm

lemma edgeDirSym_left_inv {M : ℕ+} (x : Site (evenSide M)) (μ ν : Axis) (negDir : Bool)
    (U : Configuration su3GaugeGroup (evenSide M)) :
    edgeDirSymInv x μ ν negDir (edgeDirSym x μ ν negDir U) = U := by
  have hperm_inv (σ : Equiv.Perm Axis) (V : Configuration su3GaugeGroup (evenSide M)) :
      permConfig σ.symm (permConfig σ V) = V := by
    funext ⟨y, κ⟩; simp only [permConfig, Equiv.apply_symm_apply]
    congr 1; exact Prod.ext (funext fun α => by simp only [permSite, Equiv.symm_apply_apply]) rfl
  have hshift_inv (V : Configuration su3GaugeGroup (evenSide M)) :
      shiftVec (-x) (shiftVec x V) = V := by
    funext ⟨y, κ⟩; rw [shiftVec_apply, shiftVec_apply, neg_add_cancel_right]
  unfold edgeDirSymInv edgeDirSym
  cases negDir
  · simp only [Bool.false_eq_true, ↓reduceIte, hperm_inv, hshift_inv]
  · simp only [↓reduceIte, reflectConfig_involutive, hperm_inv, hshift_inv]

lemma edgeDirSym_right_inv {M : ℕ+} (x : Site (evenSide M)) (μ ν : Axis) (negDir : Bool)
    (U : Configuration su3GaugeGroup (evenSide M)) :
    edgeDirSym x μ ν negDir (edgeDirSymInv x μ ν negDir U) = U := by
  have hperm_inv (σ : Equiv.Perm Axis) (V : Configuration su3GaugeGroup (evenSide M)) :
      permConfig σ (permConfig σ.symm V) = V := by
    funext ⟨y, κ⟩; simp only [permConfig, Equiv.symm_apply_apply]
    congr 1; exact Prod.ext (funext fun α => by simp only [permSite, Equiv.apply_symm_apply]) rfl
  have hshift_inv (V : Configuration su3GaugeGroup (evenSide M)) :
      shiftVec x (shiftVec (-x) V) = V := by
    funext ⟨y, κ⟩; rw [shiftVec_apply, shiftVec_apply, add_neg_cancel_right]
  unfold edgeDirSym edgeDirSymInv
  cases negDir
  · simp only [Bool.false_eq_true, ↓reduceIte, hshift_inv, hperm_inv]
  · simp only [↓reduceIte, hshift_inv, hperm_inv, reflectConfig_involutive]

lemma wilsonInt_edgeDirSym (M : ℕ+) (β : ℝ) (x : Site (evenSide M)) (μ ν : Axis) (negDir : Bool)
    (F : Configuration su3GaugeGroup (evenSide M) → ℝ) :
    wilsonInt M β (fun U => F (edgeDirSym x μ ν negDir U)) = wilsonInt M β F := by
  unfold edgeDirSym; cases negDir
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [wilsonInt_shiftVec M β x (fun U => F (permConfig (axisPerm01 μ ν) U)),
      wilsonInt_permConfig M β (axisPerm01 μ ν) F]
  · simp only [↓reduceIte]
    rw [wilsonInt_shiftVec M β x (fun U => F (reflectConfig 1 (permConfig (axisPerm01 μ ν) U))),
      wilsonInt_permConfig M β (axisPerm01 μ ν) (fun U => F (reflectConfig 1 U)),
      wilsonInt_reflectConfig M β 1 F]

lemma torusExpect_edgeDirSym (M : ℕ+) (β : ℝ) (x : Site (evenSide M)) (μ ν : Axis) (negDir : Bool)
    {F : Configuration su3GaugeGroup (evenSide M) → ℝ} (cF : Continuous F) :
    torusExpect M β (fun U => F (edgeDirSym x μ ν negDir U)) = torusExpect M β F := by
  rw [torusExpect_eq_div M β (F := fun U => F (edgeDirSym x μ ν negDir U))
      (cF.comp (edgeDirSym_continuous M x μ ν negDir)),
    torusExpect_eq_div M β cF, wilsonInt_edgeDirSym]

lemma torusPlaq_zero_edgeDirSym {M : ℕ+} (x : Site (evenSide M)) {μ ν : Axis} (hμν : μ ≠ ν)
    (negDir : Bool) (U : Configuration su3GaugeGroup (evenSide M)) :
    torusPlaq M (edgeDirSym x μ ν negDir U) 0 = plaqAtEdge U x μ ν negDir := by
  let σ := axisPerm01 μ ν
  have hs0 : σ 0 = μ := axisPerm01_zero hμν
  have hs1 : σ 1 = ν := axisPerm01_one hμν
  have hp0 : permSite σ (0 : Site (evenSide M)) = 0 := by funext α; rfl
  have hp_single (k : Axis) : permSite σ (Pi.single k 1 : Site (evenSide M)) = Pi.single (σ k) 1 := by
    simpa only [hp0, zero_add] using permSite_single σ (0 : Site (evenSide M)) k
  have hp_neg (k : Axis) : permSite σ (-Pi.single k 1 : Site (evenSide M)) = -Pi.single (σ k) 1 := by
    funext α; exact congrArg Neg.neg (congrFun (hp_single k) α)
  have hp_sub (k : Axis) : permSite σ (Pi.single 0 1 - Pi.single k 1 : Site (evenSide M)) =
      Pi.single (σ 0) 1 - Pi.single (σ k) 1 := by
    funext α; exact congrArg₂ HSub.hSub (congrFun (hp_single 0) α) (congrFun (hp_single k) α)
  unfold edgeDirSym plaqAtEdge
  cases negDir
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change torusPlaq M (permConfig σ (shiftVec x U)) 0 = _
    simp only [torusPlaq, torusStaple, permConfig, shiftVec_apply,
      hp0, hp_single, hs0, hs1, add_comm _ x, add_zero, mul_assoc]
  · simp only [↓reduceIte]
    change torusPlaq M (reflectConfig 1 (permConfig σ (shiftVec x U))) 0 = _
    rw [(torusPlaq_reflect1 M (permConfig σ (shiftVec x U))).1]
    simp only [torusPlaq, torusStaple, permConfig, shiftVec_apply,
      hp0, hp_neg, hp_sub, hs0, hs1, zero_add, mul_assoc]
    have ha1 : Pi.single μ 1 - Pi.single ν 1 + x = x + Pi.single μ 1 - Pi.single ν 1 := by abel
    have ha2 : -(Pi.single ν 1 : Site (evenSide M)) + x = x - Pi.single ν 1 := by abel
    rw [ha1, ha2]

lemma edgeDirSymInv_update_base {M : ℕ+} (x : Site (evenSide M)) {μ ν : Axis} (hμν : μ ≠ ν)
    (negDir : Bool) (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
    edgeDirSymInv x μ ν negDir (Function.update U (0, 0) u) =
    Function.update (edgeDirSymInv x μ ν negDir U) (x, μ) u := by
  let σ := axisPerm01 μ ν
  have hs0 : σ 0 = μ := axisPerm01_zero hμν
  have hs0s : σ.symm μ = 0 := by rw [← hs0, Equiv.symm_apply_apply]
  funext ⟨y, κ⟩
  have hmap : edgeDirSymInv x μ ν negDir (Function.update U (0, 0) u) (y, κ) =
      (if negDir then
        (if σ.symm κ = 1 then
          (Function.update U (0, 0) u (reflectEdge 1 (permSite σ.symm (y + -x), σ.symm κ)))⁻¹
        else Function.update U (0, 0) u (reflectEdge 1 (permSite σ.symm (y + -x), σ.symm κ)))
      else Function.update U (0, 0) u (permSite σ.symm (y + -x), σ.symm κ)) := by
    unfold edgeDirSymInv; cases negDir <;> simp [σ, shiftVec_apply, permConfig, reflectConfig]
  have hmap0 : edgeDirSymInv x μ ν negDir U (y, κ) =
      (if negDir then
        (if σ.symm κ = 1 then
          (U (reflectEdge 1 (permSite σ.symm (y + -x), σ.symm κ)))⁻¹
        else U (reflectEdge 1 (permSite σ.symm (y + -x), σ.symm κ)))
      else U (permSite σ.symm (y + -x), σ.symm κ)) := by
    unfold edgeDirSymInv; cases negDir <;> simp [σ, shiftVec_apply, permConfig, reflectConfig]
  by_cases he : (y, κ) = (x, μ)
  · rcases Prod.mk.inj he with ⟨hyx, hκμ⟩
    subst hyx; subst hκμ
    have hz : permSite σ.symm (y + -y) = 0 := by
      rw [add_neg_cancel]; funext α; rfl
    have hr0 : reflectEdge 1 ((0 : Site (evenSide M)), (0 : Axis)) = (0, 0) := by
      unfold reflectEdge; simp only [Fin.reduceEq, ↓reduceIte]; congr 1
      funext α; by_cases h : α = 1
      · subst h; simp only [reflectSite, Function.update_self, Pi.zero_apply, neg_zero]
      · simp only [reflectSite, Function.update_of_ne h, Pi.zero_apply]
    rw [Function.update_self, hmap, hs0s, hz, hr0]
    cases negDir <;> simp [Function.update_self]
  · rw [Function.update_of_ne he, hmap, hmap0]
    have hne1 : (permSite σ.symm (y + -x), σ.symm κ) ≠ (0, 0) := by
      intro hc; rcases Prod.mk.inj hc with ⟨hy, hκ⟩
      have hκ' : κ = μ := by rw [← hs0, ← hκ, Equiv.apply_symm_apply]
      have hy' : y = x := by
        have h1 : y + -x = 0 := by
          funext α; have h2 := congrFun hy (σ.symm α)
          simpa only [permSite, Equiv.symm_symm, Equiv.apply_symm_apply, Pi.zero_apply] using h2
        exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
      exact he (Prod.ext hy' hκ')
    have hne2 : reflectEdge 1 (permSite σ.symm (y + -x), σ.symm κ) ≠ (0, 0) := by
      intro hc
      have h2 : (permSite σ.symm (y + -x), σ.symm κ) = reflectEdge 1 (0, 0) := by
        rw [← reflectEdge_involutive 1 (permSite σ.symm (y + -x), σ.symm κ), hc]
      have hr0 : reflectEdge 1 ((0 : Site (evenSide M)), (0 : Axis)) = (0, 0) := by
        unfold reflectEdge; simp only [Fin.reduceEq, ↓reduceIte]; congr 1
        funext α; by_cases h : α = 1
        · subst h; simp only [reflectSite, Function.update_self, Pi.zero_apply, neg_zero]
        · simp only [reflectSite, Function.update_of_ne h, Pi.zero_apply]
      rw [hr0] at h2; exact hne1 h2
    cases negDir <;> simp [Function.update_of_ne hne1, Function.update_of_ne hne2]

/-- The total `6`-plaquette force matrix `K_tot` attached to edge `(x, μ)` in the `(x, μ, ν, negDir)` frame. -/
def edgeStarKtot {M : ℕ+} (U : Configuration su3GaugeGroup (evenSide M))
    (x : Site (evenSide M)) (μ ν : Axis) (negDir : Bool) : M3 :=
  ∑ α : Fin 6, su3K (torusPlaq M (edgeDirSym x μ ν negDir U) α)

lemma torusExpect_edge_force_sq (M : ℕ+) (β : ℝ) (x : Site (evenSide M)) (μ ν : Axis) (negDir : Bool) :
    48 * torusP3 M β =
      β * torusExpect M β (fun U =>
        (edgeStarKtot U x μ ν negDir * edgeStarKtot U x μ ν negDir).trace.re / 3) := by
  have hrew : torusExpect M β (fun U =>
        (edgeStarKtot U x μ ν negDir * edgeStarKtot U x μ ν negDir).trace.re / 3) =
      torusExpect M β (fun U =>
        ((∑ α : Fin 6, su3K (torusPlaq M U α)) * (∑ α : Fin 6, su3K (torusPlaq M U α))).trace.re / 3) := by
    have cKt : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
        ((∑ α : Fin 6, su3K (torusPlaq M U α)) * (∑ α : Fin 6, su3K (torusPlaq M U α))).trace.re / 3) :=
      (Complex.continuous_re.comp (((continuous_finsetSum _ fun α _ => su3K_continuous.comp (torusPlaq_continuous M α)).mul
        (continuous_finsetSum _ fun α _ => su3K_continuous.comp (torusPlaq_continuous M α))).matrix_trace)).div_const 3
    exact torusExpect_edgeDirSym M β x μ ν negDir cKt
  rw [hrew]; exact torusExpect_base_force_sq M β

/-- **Theorem 2.4 (Arbitrary-Edge `k_M` Schwinger–Dyson Identity & Single-SD Bound on `(2M)⁴`):**
For ANY edge `(x, μ)`, ANY perpendicular `ν ≠ μ`, ANY sign `negDir`, and ANY `(x, μ)`-independent Hermitian `M_obs`:
1. `E[su3Km (plaqAtEdge U x μ ν negDir) (M_obs U)] = -(β/8) E[(1/3) Re Tr(su3MatrixSymE (plaqAtEdge ...) M_obs * edgeStarKtot)]`,
2. `E[su3Km (plaqAtEdge U x μ ν negDir) (M_obs U)]² ≤ (3/4) β P_3 E[(1/3) Re Tr(M_obs²)]` (for `β ≥ 0`). -/
theorem torusExpect_edge_kM_sd_and_bound (M : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (x : Site (evenSide M)) {μ ν : Axis} (hμν : μ ≠ ν) (negDir : Bool)
    {M_obs : Configuration su3GaugeGroup (evenSide M) → M3}
    (cM : Continuous M_obs)
    (hM_star : ∀ U, star (M_obs U) = M_obs U)
    (hM_indep : ∀ U u, M_obs (Function.update U (x, μ) u) = M_obs U) :
    torusExpect M β (fun U => su3Km (plaqAtEdge U x μ ν negDir) (M_obs U)) =
      -(β / 8 : ℝ) * torusExpect M β (fun U =>
        (su3MatrixSymE (plaqAtEdge U x μ ν negDir) (M_obs U) * edgeStarKtot U x μ ν negDir).trace.re / 3) ∧
    torusExpect M β (fun U => su3Km (plaqAtEdge U x μ ν negDir) (M_obs U)) ^ 2 ≤
      (3 / 4 : ℝ) * β * torusP3 M β * torusExpect M β (fun U => (M_obs U * M_obs U).trace.re / 3) := by
  let M' : Configuration su3GaugeGroup (evenSide M) → M3 := fun U => M_obs (edgeDirSymInv x μ ν negDir U)
  have cM' : Continuous M' := cM.comp (edgeDirSymInv_continuous M x μ ν negDir)
  have hM'_star (U : Configuration su3GaugeGroup (evenSide M)) : star (M' U) = M' U := hM_star _
  have hM'_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      M' (Function.update U (0, 0) u) = M' U := by
    dsimp only [M']; rw [edgeDirSymInv_update_base x hμν negDir U u, hM_indep]
  have hL_eq : torusExpect M β (fun U => su3Km (plaqAtEdge U x μ ν negDir) (M_obs U)) =
      torusExpect M β (fun U => su3Km (torusPlaq M U 0) (M' U)) := by
    have c1 : Continuous (fun U => su3Km (torusPlaq M U 0) (M' U)) :=
      (Complex.continuous_im.comp (((su3Mat_continuous.comp (torusPlaq_continuous M 0)).mul cM').matrix_trace)).div_const 3
    rw [← torusExpect_edgeDirSym M β x μ ν negDir c1]
    refine congrArg (torusExpect M β) (funext fun U => ?_)
    dsimp only [M']; rw [torusPlaq_zero_edgeDirSym x hμν negDir U, edgeDirSym_left_inv]
  have hR_eq : torusExpect M β (fun U =>
        (su3MatrixSymE (plaqAtEdge U x μ ν negDir) (M_obs U) * edgeStarKtot U x μ ν negDir).trace.re / 3) =
      torusExpect M β (fun U =>
        (su3MatrixSymE (torusPlaq M U 0) (M' U) * ∑ α : Fin 6, su3K (torusPlaq M U α)).trace.re / 3) := by
    have cSym : Continuous (fun U => su3MatrixSymE (torusPlaq M U 0) (M' U)) := by
      unfold su3MatrixSymE su3Em
      have cU := su3Mat_continuous.comp (torusPlaq_continuous M 0)
      exact (((cU.mul cM').add (cM'.mul (continuous_star.comp cU))).const_smul (1 / 2 : ℂ)).sub
        ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp ((cU.mul cM').matrix_trace)).div_const 3)).smul continuous_const)
    have c2 : Continuous (fun U =>
        (su3MatrixSymE (torusPlaq M U 0) (M' U) * ∑ α : Fin 6, su3K (torusPlaq M U α)).trace.re / 3) :=
      (Complex.continuous_re.comp ((cSym.mul (continuous_finsetSum _ fun α _ =>
        su3K_continuous.comp (torusPlaq_continuous M α))).matrix_trace)).div_const 3
    rw [← torusExpect_edgeDirSym M β x μ ν negDir c2]
    refine congrArg (torusExpect M β) (funext fun U => ?_)
    dsimp only [M', edgeStarKtot]; rw [torusPlaq_zero_edgeDirSym x hμν negDir U, edgeDirSym_left_inv]
  have hM2_eq : torusExpect M β (fun U => (M_obs U * M_obs U).trace.re / 3) =
      torusExpect M β (fun U => (M' U * M' U).trace.re / 3) := by
    have c3 : Continuous (fun U => (M' U * M' U).trace.re / 3) :=
      (Complex.continuous_re.comp ((cM'.mul cM').matrix_trace)).div_const 3
    rw [← torusExpect_edgeDirSym M β x μ ν negDir c3]
    refine congrArg (torusExpect M β) (funext fun U => ?_)
    dsimp only [M']; rw [edgeDirSym_left_inv]
  rw [hL_eq, hR_eq, hM2_eq]
  exact ⟨torusExpect_base_kM_sd M β cM' hM'_star hM'_indep,
    torusExpect_base_kM_sq_le M hβ cM' hM'_star hM'_indep⟩

/-- Arbitrary-edge lift of `Φ_R` IBP and `W_{k2}, W_{Ha2}, W_{Ha2,h}` quadratic preimage bounds! -/
theorem torusExpect_edge_PhiR_and_quad_bounds (M : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (x : Site (evenSide M)) {μ ν : Axis} (hμν : μ ≠ ν) (negDir : Bool)
    {M_obs : Configuration su3GaugeGroup (evenSide M) → M3}
    (cM : Continuous M_obs)
    (hM_star : ∀ U, star (M_obs U) = M_obs U)
    (hM_tr : ∀ U, (M_obs U).trace = 0)
    (hM_indep : ∀ U u, M_obs (Function.update U (x, μ) u) = M_obs U) :
    let P (U : Configuration su3GaugeGroup (evenSide M)) : G3 := plaqAtEdge U x μ ν negDir
    let m (U : Configuration su3GaugeGroup (evenSide M)) : ℝ := (M_obs U * M_obs U).trace.re / 3
    torusExpect M β (fun U => (su3DerivK (P U) (Complex.I • su3K (P U)) * M_obs U).trace.re / 3) =
      (1 / 2 : ℝ) * torusExpect M β (fun U =>
        (su3DerivPhiR (P U) ((-(β / 3 : ℝ) : ℂ) • (Complex.I • edgeStarKtot U x μ ν negDir)) * M_obs U).trace.re / 3) ∧
    torusExpect M β (fun U => (su3Km (P U) (M_obs U)) ^ 2) ≤
      (1 / 18 : ℝ) * torusExpect M β m +
        Real.sqrt ((243 / 10000 : ℝ) * torusExpect M β (fun U => m U ^ 2) * (8 * β * torusP3 M β)) ∧
    torusExpect M β (fun U => su3Ha (P U) (M_obs U)) ≤
      (4 / 9 : ℝ) * torusExpect M β m +
        Real.sqrt ((388 / 10000 : ℝ) * torusExpect M β (fun U => m U ^ 2) * (8 * β * torusP3 M β)) ∧
    torusExpect M β (fun U => su3Ha (P U) (M_obs U)) ≤
      (1 / 2 : ℝ) * torusExpect M β m +
        Real.sqrt ((337 / 10000 : ℝ) * torusExpect M β (fun U => m U ^ 2) * (8 * β * torusP3 M β)) := by
  intro P m
  let M' : Configuration su3GaugeGroup (evenSide M) → M3 := fun U => M_obs (edgeDirSymInv x μ ν negDir U)
  have cM' : Continuous M' := cM.comp (edgeDirSymInv_continuous M x μ ν negDir)
  have hM'_star (U : Configuration su3GaugeGroup (evenSide M)) : star (M' U) = M' U := hM_star _
  have hM'_tr (U : Configuration su3GaugeGroup (evenSide M)) : (M' U).trace = 0 := hM_tr _
  have hM'_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      M' (Function.update U (0, 0) u) = M' U := by
    dsimp only [M']; rw [edgeDirSymInv_update_base x hμν negDir U u, hM_indep]
  have cU0 := su3Mat_continuous.comp (torusPlaq_continuous M 0)
  have cUM' := cU0.mul cM'
  have cm' : Continuous (fun U => (M' U * M' U).trace.re / 3) := (Complex.continuous_re.comp ((cM'.mul cM').matrix_trace)).div_const 3
  have hm_eq : torusExpect M β m = torusExpect M β (fun U => (M' U * M' U).trace.re / 3) := by
    rw [← torusExpect_edgeDirSym M β x μ ν negDir cm']
    refine congrArg (torusExpect M β) (funext fun U => ?_); dsimp only [m, M']; rw [edgeDirSym_left_inv]
  have hm2_eq : torusExpect M β (fun U => m U ^ 2) = torusExpect M β (fun U => ((M' U * M' U).trace.re / 3) ^ 2) := by
    rw [← torusExpect_edgeDirSym M β x μ ν negDir (F := fun U => ((M' U * M' U).trace.re / 3) ^ 2) (cm'.pow 2)]
    refine congrArg (torusExpect M β) (funext fun U => ?_); dsimp only [m, M']; rw [edgeDirSym_left_inv]
  have hKm2_eq : torusExpect M β (fun U => (su3Km (P U) (M_obs U)) ^ 2) =
      torusExpect M β (fun U => (su3Km (torusPlaq M U 0) (M' U)) ^ 2) := by
    rw [← torusExpect_edgeDirSym M β x μ ν negDir (F := fun U => (su3Km (torusPlaq M U 0) (M' U)) ^ 2)
      (((Complex.continuous_im.comp cUM'.matrix_trace).div_const 3).pow 2)]
    refine congrArg (torusExpect M β) (funext fun U => ?_)
    dsimp only [P, M']; rw [torusPlaq_zero_edgeDirSym x hμν negDir U, edgeDirSym_left_inv]
  have hHa_eq : torusExpect M β (fun U => su3Ha (P U) (M_obs U)) =
      torusExpect M β (fun U => su3Ha (torusPlaq M U 0) (M' U)) := by
    have cHa' : Continuous (fun U => su3Ha (torusPlaq M U 0) (M' U)) :=
      ((continuous_const.mul cm').add (continuous_const.mul ((Complex.continuous_re.comp ((cUM'.mul cUM').matrix_trace)).div_const 3))).sub
        (((Complex.continuous_re.comp cUM'.matrix_trace).div_const 3).pow 2)
    rw [← torusExpect_edgeDirSym M β x μ ν negDir cHa']
    refine congrArg (torusExpect M β) (funext fun U => ?_)
    dsimp only [P, M']; rw [torusPlaq_zero_edgeDirSym x hμν negDir U, edgeDirSym_left_inv]
  have hPhiL_eq : torusExpect M β (fun U => (su3DerivK (P U) (Complex.I • su3K (P U)) * M_obs U).trace.re / 3) =
      torusExpect M β (fun U => (su3DerivK (torusPlaq M U 0) (Complex.I • su3K (torusPlaq M U 0)) * M' U).trace.re / 3) := by
    have cDK' : Continuous (fun U => su3DerivK (torusPlaq M U 0) (Complex.I • su3K (torusPlaq M U 0))) := by
      have hrew : (fun U => su3DerivK (torusPlaq M U 0) (Complex.I • su3K (torusPlaq M U 0))) =
          fun U => (1 / 2 : ℂ) • (-su3K (torusPlaq M U 0) +
            ((3 * su3X (torusPlaq M U 0) : ℝ) : ℂ) • su3K (torusPlaq M U 0) +
            ((su3Y (torusPlaq M U 0) : ℝ) : ℂ) • su3Etl (torusPlaq M U 0)) :=
        funext fun U => (su3_r2_eq_self_force_sq_and_le_17_100 _).1
      rw [hrew]
      have cK := su3K_continuous.comp (torusPlaq_continuous M 0)
      have cE := su3Etl_continuous.comp (torusPlaq_continuous M 0)
      have cX := su3X_continuous.comp (torusPlaq_continuous M 0)
      have cY := su3Y_continuous.comp (torusPlaq_continuous M 0)
      exact ((cK.neg.add ((Complex.continuous_ofReal.comp (continuous_const.mul cX)).smul cK)).add
        ((Complex.continuous_ofReal.comp cY).smul cE)).const_smul (1 / 2 : ℂ)
    rw [← torusExpect_edgeDirSym M β x μ ν negDir
      (F := fun U => (su3DerivK (torusPlaq M U 0) (Complex.I • su3K (torusPlaq M U 0)) * M' U).trace.re / 3)
      ((Complex.continuous_re.comp ((cDK'.mul cM').matrix_trace)).div_const 3)]
    refine congrArg (torusExpect M β) (funext fun U => ?_)
    dsimp only [P, M']; rw [torusPlaq_zero_edgeDirSym x hμν negDir U, edgeDirSym_left_inv]
  have hPhiR_eq : torusExpect M β (fun U =>
        (su3DerivPhiR (P U) ((-(β / 3 : ℝ) : ℂ) • (Complex.I • edgeStarKtot U x μ ν negDir)) * M_obs U).trace.re / 3) =
      torusExpect M β (fun U =>
        (su3DerivPhiR (torusPlaq M U 0) ((-(β / 3 : ℝ) : ℂ) • (Complex.I • ∑ α : Fin 6, su3K (torusPlaq M U α))) * M' U).trace.re / 3) := by
    have cPhiR' : Continuous (fun U => su3DerivPhiR (torusPlaq M U 0)
        ((-(β / 3 : ℝ) : ℂ) • (Complex.I • ∑ α : Fin 6, su3K (torusPlaq M U α)))) := by
      unfold su3DerivPhiR su3DerivK su3DerivEtl
      let U0 (U : Configuration su3GaugeGroup (evenSide M)) : M3 := su3Mat (torusPlaq M U 0)
      let Xarg (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
        (-(β / 3 : ℝ) : ℂ) • (Complex.I • ∑ α : Fin 6, su3K (torusPlaq M U α))
      have cX := su3X_continuous.comp (torusPlaq_continuous M 0)
      have cY := su3Y_continuous.comp (torusPlaq_continuous M 0)
      have cK := su3K_continuous.comp (torusPlaq_continuous M 0)
      have cE := su3Etl_continuous.comp (torusPlaq_continuous M 0)
      have cXarg : Continuous Xarg :=
        ((continuous_finsetSum (Finset.univ : Finset (Fin 6)) fun α _ =>
          su3K_continuous.comp (torusPlaq_continuous M α)).const_smul Complex.I).const_smul (-(β / 3 : ℝ) : ℂ)
      have cXU : Continuous (fun U => Xarg U * U0 U) := cXarg.mul cU0
      have cUsX : Continuous (fun U => star (U0 U) * Xarg U) := (continuous_star.comp cU0).mul cXarg
      have cdK : Continuous (fun U => (-(1 / 2 : ℂ) * Complex.I) • (Xarg U * U0 U + star (U0 U) * Xarg U) -
          (((Xarg U * U0 U).trace.im / 3 : ℝ) : ℂ) • (1 : M3)) :=
        ((cXU.add cUsX).const_smul (-(1 / 2 : ℂ) * Complex.I)).sub
          ((Complex.continuous_ofReal.comp ((Complex.continuous_im.comp cXU.matrix_trace).div_const 3)).smul continuous_const)
      have cdE : Continuous (fun U => (1 / 2 : ℂ) • (Xarg U * U0 U - star (U0 U) * Xarg U) -
          (((Xarg U * U0 U).trace.re / 3 : ℝ) : ℂ) • (1 : M3)) :=
        ((cXU.sub cUsX).const_smul (1 / 2 : ℂ)).sub
          ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp cXU.matrix_trace).div_const 3)).smul continuous_const)
      exact ((((Complex.continuous_ofReal.comp ((continuous_const.mul cX).sub continuous_const)).smul cdK).add
        ((Complex.continuous_ofReal.comp (continuous_const.mul cY)).smul cdE)).add
        ((Complex.continuous_ofReal.comp (continuous_const.mul ((Complex.continuous_re.comp cXU.matrix_trace).div_const 3))).smul cK)).add
        ((Complex.continuous_ofReal.comp (continuous_const.mul ((Complex.continuous_im.comp cXU.matrix_trace).div_const 3))).smul cE)
    rw [← torusExpect_edgeDirSym M β x μ ν negDir
      (F := fun U => (su3DerivPhiR (torusPlaq M U 0) ((-(β / 3 : ℝ) : ℂ) • (Complex.I • ∑ α : Fin 6, su3K (torusPlaq M U α))) * M' U).trace.re / 3)
      ((Complex.continuous_re.comp ((cPhiR'.mul cM').matrix_trace)).div_const 3)]
    refine congrArg (torusExpect M β) (funext fun U => ?_)
    dsimp only [P, M', edgeStarKtot]; rw [torusPlaq_zero_edgeDirSym x hμν negDir U, edgeDirSym_left_inv]
  rw [hPhiL_eq, hPhiR_eq, hKm2_eq, hHa_eq, hm_eq, hm2_eq]
  obtain ⟨h1, h2, h3⟩ := torusExpect_base_quad_preimage_bounds M hβ cM' hM'_star hM'_indep
  exact ⟨torusExpect_base_PhiR_ibp M β cM' hM'_star hM'_tr hM'_indep, h1, h2, h3⟩

/-- Conjugation/inversion identities for `su3K` and `su3Km` on `G3` (used to pull ANY of the 4 edges of a plaquette to the base slot!). -/
lemma su3K_inv (U : G3) : su3K U⁻¹ = -su3K U := by
  have hinv : su3Mat U⁻¹ = star (su3Mat U) := by
    have h1 := su3Mat_star_mul U
    have h2 : su3Mat U⁻¹ * su3Mat U = 1 := by rw [← su3Mat_mul, inv_mul_cancel]; rfl
    calc su3Mat U⁻¹ = su3Mat U⁻¹ * (su3Mat U * star (su3Mat U)) := by rw [su3Mat_mul_star, Matrix.mul_one]
      _ = (su3Mat U⁻¹ * su3Mat U) * star (su3Mat U) := by simp only [Matrix.mul_assoc]
      _ = star (su3Mat U) := by rw [h2, Matrix.one_mul]
  have hy : su3Y U⁻¹ = -su3Y U := by
    unfold su3Y; rw [hinv, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_im]; ring
  unfold su3K; rw [hinv, star_star, hy]
  ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_neg]; ring

lemma su3K_conj (g U : G3) : su3K (g * U * g⁻¹) = su3Mat g * su3K U * star (su3Mat g) := by
  have hinv : su3Mat g⁻¹ = star (su3Mat g) := by
    have h2 : su3Mat g⁻¹ * su3Mat g = 1 := by rw [← su3Mat_mul, inv_mul_cancel]; rfl
    calc su3Mat g⁻¹ = su3Mat g⁻¹ * (su3Mat g * star (su3Mat g)) := by rw [su3Mat_mul_star, Matrix.mul_one]
      _ = (su3Mat g⁻¹ * su3Mat g) * star (su3Mat g) := by simp only [Matrix.mul_assoc]
      _ = star (su3Mat g) := by rw [h2, Matrix.one_mul]
  have hmat : su3Mat (g * U * g⁻¹) = su3Mat g * su3Mat U * star (su3Mat g) := by
    rw [su3Mat_mul, su3Mat_mul, hinv]
  have hy : su3Y (g * U * g⁻¹) = su3Y U := by
    unfold su3Y; rw [hmat, Matrix.trace_mul_cycle, su3Mat_star_mul, Matrix.one_mul]
  unfold su3K; rw [hmat, star_mul, star_mul, star_star, hy]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, su3Mat_mul_star]
  simp only [Matrix.mul_assoc]

lemma su3Km_conj_inv (g Q : G3) {M : M3} (hMs : star M = M) (hMt : M.trace = 0) :
    (su3K (g * Q⁻¹ * g⁻¹) * M).trace.re / 3 =
      -su3Km Q (star (su3Mat g) * M * su3Mat g) := by
  have hM'_s : star (star (su3Mat g) * M * su3Mat g) = star (su3Mat g) * M * su3Mat g := by
    rw [star_mul, star_mul, star_star, hMs, Matrix.mul_assoc]
  have hM'_t : (star (su3Mat g) * M * su3Mat g).trace = 0 := by
    rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, hMt]
  rw [su3K_conj, su3K_inv, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg,
    Complex.neg_re, neg_div, su3Km_eq_trace_K Q hM'_s hM'_t]
  congr 1; congr 1; congr 1
  calc (su3Mat g * su3K Q * star (su3Mat g) * M).trace
      = (su3K Q * star (su3Mat g) * M * su3Mat g).trace := by
          rw [Matrix.mul_assoc (su3Mat g), Matrix.mul_assoc (su3Mat g), Matrix.trace_mul_comm (su3Mat g)]
    _ = (su3K Q * (star (su3Mat g) * M * su3Mat g)).trace := by simp only [Matrix.mul_assoc]

/-- Exact opposite-edge conjugation identities for all `6` plaquettes `torusPlaq M U α` (`α : Fin 6`)! -/
lemma torusPlaq_opposite_edge {M : ℕ+} (U : Configuration su3GaugeGroup (evenSide M)) :
    torusPlaq M U 0 = U (0, 1) * (plaqAtEdge U (Pi.single 1 1) 0 1 true)⁻¹ * (U (0, 1))⁻¹ ∧
    torusPlaq M U 1 = (U (-Pi.single 1 1, 1))⁻¹ * (plaqAtEdge U (-Pi.single 1 1) 0 1 false)⁻¹ * U (-Pi.single 1 1, 1) ∧
    torusPlaq M U 2 = U (0, 2) * (plaqAtEdge U (Pi.single 2 1) 0 2 true)⁻¹ * (U (0, 2))⁻¹ ∧
    torusPlaq M U 3 = (U (-Pi.single 2 1, 2))⁻¹ * (plaqAtEdge U (-Pi.single 2 1) 0 2 false)⁻¹ * U (-Pi.single 2 1, 2) ∧
    torusPlaq M U 4 = U (0, 3) * (plaqAtEdge U (Pi.single 3 1) 0 3 true)⁻¹ * (U (0, 3))⁻¹ ∧
    torusPlaq M U 5 = (U (-Pi.single 3 1, 3))⁻¹ * (plaqAtEdge U (-Pi.single 3 1) 0 3 false)⁻¹ * U (-Pi.single 3 1, 3) := by
  have hpos (ν : Axis) :
      U (0, 0) * (U (Pi.single 0 1, ν) * (U (Pi.single ν 1, 0))⁻¹ * (U (0, ν))⁻¹) =
      U (0, ν) * (plaqAtEdge U (Pi.single ν 1) 0 ν true)⁻¹ * (U (0, ν))⁻¹ := by
    unfold plaqAtEdge; simp only [↓reduceIte]
    have h1 : (Pi.single ν 1 : Site (evenSide M)) + Pi.single 0 1 - Pi.single ν 1 = Pi.single 0 1 := by abel
    have h2 : (Pi.single ν 1 : Site (evenSide M)) - Pi.single ν 1 = 0 := sub_self _
    rw [h1, h2]; group
  have hneg (ν : Axis) :
      U (0, 0) * ((U (Pi.single 0 1 - Pi.single ν 1, ν))⁻¹ * (U (-Pi.single ν 1, 0))⁻¹ * U (-Pi.single ν 1, ν)) =
      (U (-Pi.single ν 1, ν))⁻¹ * (plaqAtEdge U (-Pi.single ν 1) 0 ν false)⁻¹ * U (-Pi.single ν 1, ν) := by
    unfold plaqAtEdge; simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : -(Pi.single ν 1 : Site (evenSide M)) + Pi.single 0 1 = Pi.single 0 1 - Pi.single ν 1 := by abel
    have h2 : -(Pi.single ν 1 : Site (evenSide M)) + Pi.single ν 1 = 0 := neg_add_cancel _
    rw [h1, h2]; group
  exact ⟨hpos 1, hneg 1, hpos 2, hneg 2, hpos 3, hneg 3⟩

/-! ## Section 3: Unconditional Depth-1 Periodic-Torus `(2M)⁴` (`M ≥ 2`) Canyon Brackets & Tightened `β = 6.0` Ceiling -/

private lemma zmod_ne_of_M_ge_two {M : ℕ+} (hM : 2 ≤ M.val) :
    (1 : ZMod (evenSide M).val) ≠ -1 ∧
    (2 : ZMod (evenSide M).val) ≠ -1 ∧
    (1 : ZMod (evenSide M).val) ≠ 0 ∧
    (2 : ZMod (evenSide M).val) ≠ 0 := by
  have h4 : 4 ≤ (evenSide M).val := by dsimp [evenSide]; omega
  have hv1 : (1 : ZMod (evenSide M).val).val = 1 := ZMod.val_one'' (by omega)
  have hv2 : (2 : ZMod (evenSide M).val).val = 2 := by
    have : (2 : ZMod (evenSide M).val) = ((2 : Nat) : ZMod (evenSide M).val) := rfl
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hvn1 : (-1 : ZMod (evenSide M).val).val = (evenSide M).val - 1 := by
    rw [ZMod.neg_val, if_neg (by intro h; have := congrArg ZMod.val h; rw [hv1, ZMod.val_zero] at this; omega), hv1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg ZMod.val h; rw [hv1, hvn1] at this; omega
  · intro h; have := congrArg ZMod.val h; rw [hv2, hvn1] at this; omega
  · intro h; have := congrArg ZMod.val h; rw [hv1, ZMod.val_zero] at this; omega
  · intro h; have := congrArg ZMod.val h; rw [hv2, ZMod.val_zero] at this; omega

/-- For EVERY `M ≥ 2` (`2M ≥ 4`), the opposite edge `e_1 = (e_1, 0)` of `P_0` is disjoint from ALL `5` external plaquettes `P_1..P_5`,
and each opposite edge `e_α` (`α = 1..5`) is disjoint from `P_0` AND from ALL `6` plaquettes in `star(e_1)`! -/
lemma torusPlaq_zero_indep_opp_edges {M : ℕ+} (hM : 2 ≤ M.val)
    (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
    torusPlaq M (Function.update U (-Pi.single 1 1, 0) u) 0 = torusPlaq M U 0 ∧
    torusPlaq M (Function.update U (Pi.single 2 1, 0) u) 0 = torusPlaq M U 0 ∧
    torusPlaq M (Function.update U (-Pi.single 2 1, 0) u) 0 = torusPlaq M U 0 ∧
    torusPlaq M (Function.update U (Pi.single 3 1, 0) u) 0 = torusPlaq M U 0 ∧
    torusPlaq M (Function.update U (-Pi.single 3 1, 0) u) 0 = torusPlaq M U 0 := by
  obtain ⟨h1n1, _, h10, _⟩ := zmod_ne_of_M_ge_two hM
  have hn10 : (-1 : ZMod (evenSide M).val) ≠ 0 := fun h => h10 (neg_eq_zero.mp h)
  have hne_site (s : Site (evenSide M)) (hs0 : s ≠ 0) (hs1 : s ≠ Pi.single 1 1) :
      torusPlaq M (Function.update U (s, 0) u) 0 = torusPlaq M U 0 := by
    unfold torusPlaq torusStaple
    rw [Function.update_of_ne (fun h => hs0 (Prod.mk.inj h).1.symm),
      Function.update_of_ne (fun h => absurd (Prod.mk.inj h).2 (by decide)),
      Function.update_of_ne (fun h => hs1 (Prod.mk.inj h).1.symm),
      Function.update_of_ne (fun h => absurd (Prod.mk.inj h).2 (by decide))]
  refine ⟨hne_site _ ?_ ?_, hne_site _ ?_ ?_, hne_site _ ?_ ?_, hne_site _ ?_ ?_, hne_site _ ?_ ?_⟩
  · intro h; apply hn10; have h1 := congrFun h 1; simp only [Pi.neg_apply, Pi.single_eq_same, Pi.zero_apply] at h1; exact h1
  · intro h; apply h1n1; have h1 := (congrFun h 1).symm; simp only [Pi.neg_apply, Pi.single_eq_same] at h1; exact h1
  · intro h; apply h10; have h1 := congrFun h 2; simp only [Pi.single_eq_same, Pi.zero_apply] at h1; exact h1
  · intro h; apply h10; have h1 := congrFun h 2; simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 1)] at h1; exact h1
  · intro h; apply hn10; have h1 := congrFun h 2; simp only [Pi.neg_apply, Pi.single_eq_same, Pi.zero_apply] at h1; exact h1
  · intro h; apply hn10; have h1 := congrFun h 2; simp only [Pi.neg_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 1)] at h1; exact h1
  · intro h; apply h10; have h1 := congrFun h 3; simp only [Pi.single_eq_same, Pi.zero_apply] at h1; exact h1
  · intro h; apply h10; have h1 := congrFun h 3; simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (3 : Axis) ≠ 1)] at h1; exact h1
  · intro h; apply hn10; have h1 := congrFun h 3; simp only [Pi.neg_apply, Pi.single_eq_same, Pi.zero_apply] at h1; exact h1
  · intro h; apply hn10; have h1 := congrFun h 3; simp only [Pi.neg_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (3 : Axis) ≠ 1)] at h1; exact h1

/-- **Theorem 3.1 (Unconditional Single-SD `5` Schur Blocks on `(2M)⁴` for ALL `M ≥ 2`, `β ≥ 0`):**
Proves ALL `5` off-diagonal channel bounds:
- `|R_{0, c}|² ≤ ((15/4) E[f_c²]) * ((7/2) β P_3)` for `c ∈ {1, 3, 4}` (`k_0 ≤ 7/10`),
- `|R_{0, c}|² ≤ ((15/4) E[g_c²]) * ((40/9) β P_3)` for `c ∈ {2, 5}` (`e_0 ≤ 8/9`),
- AND `|R_{0, c}|² ≤ ((15/4) E[f_c²]) * ((15/4) B_1)` whenever `(1/5) ∑_{α=1}^5 E[Z_α²] ≤ (9/16) B_1`! -/
theorem wilsonTorus_schur_bounds_depth1 (M : ℕ+) (hM : 2 ≤ M.val) {β : ℝ} (hβ : 0 ≤ β) :
    torusRExt M β 0 1 ^ 2 ≤ ((15 / 4 : ℝ) * torusSysAVec M β 2) * ((7 / 2 : ℝ) * β * torusP3 M β) ∧
    torusRExt M β 0 2 ^ 2 ≤ ((15 / 4 : ℝ) * torusSysAVec M β 3) * ((40 / 9 : ℝ) * β * torusP3 M β) ∧
    torusRExt M β 0 3 ^ 2 ≤ ((15 / 4 : ℝ) * torusSysAVec M β 6) * ((7 / 2 : ℝ) * β * torusP3 M β) ∧
    torusRExt M β 0 4 ^ 2 ≤ ((15 / 4 : ℝ) * torusSysAVec M β 8) * ((7 / 2 : ℝ) * β * torusP3 M β) ∧
    torusRExt M β 0 5 ^ 2 ≤ ((15 / 4 : ℝ) * torusSysAVec M β 7) * ((40 / 9 : ℝ) * β * torusP3 M β) := by
  have hsingle (c : Fin 6) :
      torusRExt M β 0 c ^ 2 ≤
        (75 / 4 : ℝ) * β * torusP3 M β *
          torusExpect M β (fun U => (mmBasis c (torusPlaq M U 0) * mmBasis c (torusPlaq M U 0)).trace.re / 3) := by
    have hsym : torusRExt M β 0 c = torusRSite M β c 0 + 4 * torusRDiag M β c 0 := by
      rw [torusRExt_symm, torusRExt_eq_site_add_four_diag]
    -- Bound `|torusRSite M β c 0|` via Single-SD on opposite edge `(-e_1, 0)` of `P_1`!
    have hSite_sq : torusRSite M β c 0 ^ 2 ≤
        (3 / 4 : ℝ) * β * torusP3 M β *
          torusExpect M β (fun U => (mmBasis c (torusPlaq M U 0) * mmBasis c (torusPlaq M U 0)).trace.re / 3) := by
      let g (U : Configuration su3GaugeGroup (evenSide M)) : G3 := (U (-Pi.single 1 1, 1))⁻¹
      let M_obs (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
        star (su3Mat (g U)) * mmBasis c (torusPlaq M U 0) * su3Mat (g U)
      have cg : Continuous g := ContinuousInv.continuous_inv.comp (continuous_apply (-Pi.single 1 1, 1))
      have cM : Continuous M_obs := ((continuous_star.comp (su3Mat_continuous.comp cg)).mul
        ((mmBasis_continuous c).comp (torusPlaq_continuous M 0))).mul (su3Mat_continuous.comp cg)
      have hM_star (U : Configuration su3GaugeGroup (evenSide M)) : star (M_obs U) = M_obs U := by
        dsimp only [M_obs]; rw [star_mul, star_mul, star_star, mmBasis_star, Matrix.mul_assoc]
      have hM_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
          M_obs (Function.update U (-Pi.single 1 1, 0) u) = M_obs U := by
        dsimp only [M_obs, g]
        rw [(torusPlaq_zero_indep_opp_edges hM U u).1,
          Function.update_of_ne (fun h => absurd (Prod.mk.inj h).2 (by decide))]
      have heq_site : torusRSite M β c 0 =
          -torusExpect M β (fun U => su3Km (plaqAtEdge U (-Pi.single 1 1) 0 1 false) (M_obs U)) := by
        unfold torusRSite
        rw [← neg_one_mul (torusExpect M β _), ← torusExpect_const_mul M β (-1)]
        have h1 : ∀ U, (mmBasis c (torusPlaq M U 0) * mmBasis 0 (torusPlaq M U 1)).trace.re / 3 =
            -1 * su3Km (plaqAtEdge U (-Pi.single 1 1) 0 1 false) (M_obs U) := fun U => by
          change (mmBasis c (torusPlaq M U 0) * su3K (torusPlaq M U 1)).trace.re / 3 = _
          have hinv : torusPlaq M U 1 = g U * (plaqAtEdge U (-Pi.single 1 1) 0 1 false)⁻¹ * (g U)⁻¹ := by
            dsimp only [g]; rw [inv_inv]; exact (torusPlaq_opposite_edge U).2.1
          rw [Matrix.trace_mul_comm, hinv,
            su3Km_conj_inv _ _ (mmBasis_star c _) (mmBasis_trace c _)]
          dsimp only [M_obs]; ring
        exact congrArg (torusExpect M β) (funext h1)
      have hM2_eq (U : Configuration su3GaugeGroup (evenSide M)) :
          (M_obs U * M_obs U).trace.re / 3 = (mmBasis c (torusPlaq M U 0) * mmBasis c (torusPlaq M U 0)).trace.re / 3 := by
        dsimp only [M_obs]
        have hsq : (star (su3Mat (g U)) * mmBasis c (torusPlaq M U 0) * su3Mat (g U) *
            (star (su3Mat (g U)) * mmBasis c (torusPlaq M U 0) * su3Mat (g U))).trace =
            (mmBasis c (torusPlaq M U 0) * mmBasis c (torusPlaq M U 0)).trace := by
          calc _ = (star (su3Mat (g U)) * mmBasis c (torusPlaq M U 0) *
                ((su3Mat (g U) * star (su3Mat (g U))) * mmBasis c (torusPlaq M U 0)) * su3Mat (g U)).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (su3Mat (g U) * (star (su3Mat (g U)) * (mmBasis c (torusPlaq M U 0) * mmBasis c (torusPlaq M U 0)))).trace := by
                  rw [su3Mat_mul_star, Matrix.one_mul, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
            _ = ((su3Mat (g U) * star (su3Mat (g U))) * (mmBasis c (torusPlaq M U 0) * mmBasis c (torusPlaq M U 0))).trace := by
                  simp only [Matrix.mul_assoc]
            _ = _ := by rw [su3Mat_mul_star, Matrix.one_mul]
        rw [hsq]
      rw [heq_site, neg_sq]
      have hbd := (torusExpect_edge_kM_sd_and_bound M hβ (-Pi.single 1 1) (by decide : (0 : Axis) ≠ 1) false cM hM_star hM_indep).2
      simpa only [hM2_eq] using hbd
    -- Bound `|torusRDiag M β c 0|` via Single-SD on opposite edge `(e_2, 0)` of `P_2`!
    have hDiag_sq : torusRDiag M β c 0 ^ 2 ≤
        (3 / 4 : ℝ) * β * torusP3 M β *
          torusExpect M β (fun U => (mmBasis c (torusPlaq M U 0) * mmBasis c (torusPlaq M U 0)).trace.re / 3) := by
      let g (U : Configuration su3GaugeGroup (evenSide M)) : G3 := U (0, 2)
      let M_obs (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
        star (su3Mat (g U)) * mmBasis c (torusPlaq M U 0) * su3Mat (g U)
      have cg : Continuous g := continuous_apply (0, 2)
      have cM : Continuous M_obs := ((continuous_star.comp (su3Mat_continuous.comp cg)).mul
        ((mmBasis_continuous c).comp (torusPlaq_continuous M 0))).mul (su3Mat_continuous.comp cg)
      have hM_star (U : Configuration su3GaugeGroup (evenSide M)) : star (M_obs U) = M_obs U := by
        dsimp only [M_obs]; rw [star_mul, star_mul, star_star, mmBasis_star, Matrix.mul_assoc]
      have hM_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
          M_obs (Function.update U (Pi.single 2 1, 0) u) = M_obs U := by
        dsimp only [M_obs, g]
        rw [(torusPlaq_zero_indep_opp_edges hM U u).2.1,
          Function.update_of_ne (fun h => absurd (Prod.mk.inj h).2 (by decide))]
      have heq_diag : torusRDiag M β c 0 =
          -torusExpect M β (fun U => su3Km (plaqAtEdge U (Pi.single 2 1) 0 2 true) (M_obs U)) := by
        unfold torusRDiag
        rw [← neg_one_mul (torusExpect M β _), ← torusExpect_const_mul M β (-1)]
        have h1 : ∀ U, (mmBasis c (torusPlaq M U 0) * mmBasis 0 (torusPlaq M U 2)).trace.re / 3 =
            -1 * su3Km (plaqAtEdge U (Pi.single 2 1) 0 2 true) (M_obs U) := fun U => by
          change (mmBasis c (torusPlaq M U 0) * su3K (torusPlaq M U 2)).trace.re / 3 = _
          rw [Matrix.trace_mul_comm, (torusPlaq_opposite_edge U).2.2.1,
            su3Km_conj_inv _ _ (mmBasis_star c _) (mmBasis_trace c _)]
          dsimp only [M_obs, g]; ring
        exact congrArg (torusExpect M β) (funext h1)
      have hM2_eq (U : Configuration su3GaugeGroup (evenSide M)) :
          (M_obs U * M_obs U).trace.re / 3 = (mmBasis c (torusPlaq M U 0) * mmBasis c (torusPlaq M U 0)).trace.re / 3 := by
        dsimp only [M_obs]
        have hsq : (star (su3Mat (g U)) * mmBasis c (torusPlaq M U 0) * su3Mat (g U) *
            (star (su3Mat (g U)) * mmBasis c (torusPlaq M U 0) * su3Mat (g U))).trace =
            (mmBasis c (torusPlaq M U 0) * mmBasis c (torusPlaq M U 0)).trace := by
          calc _ = (star (su3Mat (g U)) * mmBasis c (torusPlaq M U 0) *
                ((su3Mat (g U) * star (su3Mat (g U))) * mmBasis c (torusPlaq M U 0)) * su3Mat (g U)).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (su3Mat (g U) * (star (su3Mat (g U)) * (mmBasis c (torusPlaq M U 0) * mmBasis c (torusPlaq M U 0)))).trace := by
                  rw [su3Mat_mul_star, Matrix.one_mul, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
            _ = ((su3Mat (g U) * star (su3Mat (g U))) * (mmBasis c (torusPlaq M U 0) * mmBasis c (torusPlaq M U 0))).trace := by
                  simp only [Matrix.mul_assoc]
            _ = _ := by rw [su3Mat_mul_star, Matrix.one_mul]
        rw [hsq]
      rw [heq_diag, neg_sq]
      have hbd := (torusExpect_edge_kM_sd_and_bound M hβ (Pi.single 2 1) (by decide : (0 : Axis) ≠ 2) true cM hM_star hM_indep).2
      simpa only [hM2_eq] using hbd
    rw [hsym]
    -- `(a + 4 b)² ≤ 5 (a² + 4 b²) ≤ 25 * B`!
    nlinarith [sq_nonneg (2 * torusRSite M β c 0 - 2 * torusRDiag M β c 0)]
  have hP3_nn : 0 ≤ torusP3 M β := (wilsonTorus_osrp_hankel_and_sd_c1_transfer_ratio M hβ).1.1
  -- Bound `E[(mmBasis c)² / 3]` using `su3_k0_le_seven_tenths` (`7/10`) and `su3_e0_le_eight_ninths` (`8/9`)!
  have hnorm_sc (c : Fin 6) (f : G3 → ℝ) (cf : Continuous f) (C : ℝ)
      (hpt : ∀ U, (mmBasis c U * mmBasis c U).trace.re / 3 ≤ C * f U) :
      torusExpect M β (fun U => (mmBasis c (torusPlaq M U 0) * mmBasis c (torusPlaq M U 0)).trace.re / 3) ≤
      C * torusExpect M β (fun U => f (torusPlaq M U 0)) := by
    rw [← torusExpect_const_mul]
    exact torusExpect_mono M β
      ((Complex.continuous_re.comp (((mmBasis_continuous c).comp (torusPlaq_continuous M 0)).mul
        ((mmBasis_continuous c).comp (torusPlaq_continuous M 0))).matrix_trace).div_const 3)
      (continuous_const.mul (cf.comp (torusPlaq_continuous M 0)))
      fun U => hpt (torusPlaq M U 0)
  have hpt_K (U : G3) (a : ℝ) : ((((a : ℂ) • su3K U) * ((a : ℂ) • su3K U)).trace.re / 3) ≤ (7 / 10 : ℝ) * a ^ 2 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h1 := su3_k0_le_seven_tenths U; unfold su3K0 at h1
    nlinarith [sq_nonneg a]
  have hpt_E (U : G3) (a : ℝ) : ((((a : ℂ) • su3Etl U) * ((a : ℂ) • su3Etl U)).trace.re / 3) ≤ (8 / 9 : ℝ) * a ^ 2 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h1 := su3_e0_le_eight_ninths U; unfold su3E0 at h1
    nlinarith [sq_nonneg a]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := hsingle 1
    have h2 := hnorm_sc 1 (fun U => su3X U ^ 2) (su3X_continuous.pow 2) (7 / 10) fun U => hpt_K U (su3X U)
    have h3 : torusExpect M β (fun U => su3X (torusPlaq M U 0) ^ 2) = torusSysAVec M β 2 := rfl
    rw [h3] at h2
    nlinarith [mul_nonneg hβ hP3_nn]
  · have h1 := hsingle 2
    have h2 := hnorm_sc 2 (fun U => su3Y U ^ 2) (su3Y_continuous.pow 2) (8 / 9) fun U => hpt_E U (su3Y U)
    have h3 : torusExpect M β (fun U => su3Y (torusPlaq M U 0) ^ 2) = torusSysAVec M β 3 := rfl
    rw [h3] at h2
    nlinarith [mul_nonneg hβ hP3_nn]
  · have h1 := hsingle 3
    have h2 := hnorm_sc 3 (fun U => su3X U ^ 4) (su3X_continuous.pow 4) (7 / 10) fun U => by
      change ((((su3X U ^ 2 : ℝ) : ℂ) • su3K U) * (((su3X U ^ 2 : ℝ) : ℂ) • su3K U)).trace.re / 3 ≤ (7 / 10 : ℝ) * su3X U ^ 4
      have hpow : (su3X U ^ 2) ^ 2 = su3X U ^ 4 := by ring
      rw [← hpow]; exact hpt_K U (su3X U ^ 2)
    have h3 : torusExpect M β (fun U => su3X (torusPlaq M U 0) ^ 4) = torusSysAVec M β 6 := rfl
    rw [h3] at h2
    nlinarith [mul_nonneg hβ hP3_nn]
  · have h1 := hsingle 4
    have h2 := hnorm_sc 4 (fun U => su3Y U ^ 4) (su3Y_continuous.pow 4) (7 / 10) fun U => by
      change ((((su3Y U ^ 2 : ℝ) : ℂ) • su3K U) * (((su3Y U ^ 2 : ℝ) : ℂ) • su3K U)).trace.re / 3 ≤ (7 / 10 : ℝ) * su3Y U ^ 4
      have hpow : (su3Y U ^ 2) ^ 2 = su3Y U ^ 4 := by ring
      rw [← hpow]; exact hpt_K U (su3Y U ^ 2)
    have h3 : torusExpect M β (fun U => su3Y (torusPlaq M U 0) ^ 4) = torusSysAVec M β 8 := rfl
    rw [h3] at h2
    nlinarith [mul_nonneg hβ hP3_nn]
  · have h1 := hsingle 5
    have h2 := hnorm_sc 5 (fun U => su3X U ^ 2 * su3Y U ^ 2) ((su3X_continuous.pow 2).mul (su3Y_continuous.pow 2))
      (8 / 9) fun U => by
        change ((((su3X U * su3Y U : ℝ) : ℂ) • su3Etl U) * (((su3X U * su3Y U : ℝ) : ℂ) • su3Etl U)).trace.re / 3 ≤
          (8 / 9 : ℝ) * (su3X U ^ 2 * su3Y U ^ 2)
        simpa only [show (su3X U * su3Y U) ^ 2 = su3X U ^ 2 * su3Y U ^ 2 by ring] using hpt_E U (su3X U * su3Y U)
    have h3 : torusExpect M β (fun U => su3X (torusPlaq M U 0) ^ 2 * su3Y (torusPlaq M U 0) ^ 2) = torusSysAVec M β 7 := rfl
    rw [h3] at h2
    nlinarith [mul_nonneg hβ hP3_nn]

/-- **Theorem 3.2 (Unconditional Depth-1 Double-SD Bound `|R_{0, 0}| ≤ (15 / 4) β P_3` on `(2M)⁴` for ALL `M ≥ 2`, `β ≥ 0`):**
Applies Single-SD first at the opposite edge `e_1 = (e_1, 0)` of `P_0` and second at the disjoint opposite edge
`e_α` of `P_1` (`(-e_1, 0)`) and `P_2` (`(e_2, 0)`), giving `|R_opp(0,0)| ≤ (3/4) β P_3` and `|R_orth(0,0)| ≤ (3/4) β P_3`
⇒ `|R_{0, 0}| ≤ (15 / 4) β P_3`! -/
theorem wilsonTorus_r00_depth1_bound (M : ℕ+) (hM : 2 ≤ M.val) {β : ℝ} (hβ : 0 ≤ β) :
    |torusRExt M β 0 0| ≤ (15 / 4 : ℝ) * β * torusP3 M β := by
  obtain ⟨h1n1, h2n1, h10, _⟩ := zmod_ne_of_M_ge_two hM
  have hn10 : (-1 : ZMod (evenSide M).val) ≠ 0 := fun h => h10 (neg_eq_zero.mp h)
  have reflectSite_zero_m3 : reflectSite (1 : Axis) (0 : Site (evenSide M)) = 0 := by
    funext a; by_cases ha : a = 1
    · subst ha; simp only [reflectSite, Function.update_self, Pi.zero_apply, neg_zero]
    · simp only [reflectSite, Function.update_of_ne ha, Pi.zero_apply]
  have reflectSite_invol (z : Site (evenSide M)) : reflectSite (1 : Axis) (reflectSite 1 z) = z := by
    funext a; by_cases ha : a = 1
    · subst ha; simp only [reflectSite, Function.update_self, neg_neg]
    · simp only [reflectSite, Function.update_of_ne ha]
  -- Helper: `star(e_1)` plaquettes at `e_1 = (e_1, 0)` are independent of `(-e_1, 0)` and `(e_2, 0)`!
  have hstar_e1_indep (s : Site (evenSide M))
      (hs_x1 : s ≠ Pi.single 1 1) (hs_2x1 : s ≠ Pi.single 1 1 + Pi.single 1 1)
      (hs_0 : s ≠ 0) (hs_p2 : s ≠ Pi.single 1 1 + Pi.single 2 1)
      (hs_m2 : s ≠ Pi.single 1 1 - Pi.single 2 1) (hs_p3 : s ≠ Pi.single 1 1 + Pi.single 3 1)
      (hs_m3 : s ≠ Pi.single 1 1 - Pi.single 3 1)
      (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
      edgeStarKtot (Function.update U (s, 0) u) (Pi.single 1 1) 0 1 true = edgeStarKtot U (Pi.single 1 1) 0 1 true ∧
      plaqAtEdge (Function.update U (s, 0) u) (Pi.single 1 1) 0 1 true = plaqAtEdge U (Pi.single 1 1) 0 1 true := by
    have hsym_eq (α : Fin 6) :
        torusPlaq M (edgeDirSym (Pi.single 1 1) 0 1 true (Function.update U (s, 0) u)) α =
        torusPlaq M (edgeDirSym (Pi.single 1 1) 0 1 true U) α := by
      have hupd : edgeDirSym (Pi.single 1 1) 0 1 true (Function.update U (s, 0) u) =
          Function.update (edgeDirSym (Pi.single 1 1) 0 1 true U)
            (reflectSite 1 (s - Pi.single 1 1), 0) u := by
        funext ⟨y, κ⟩
        have hperm_id : axisPerm01 (0 : Axis) 1 = 1 := by ext a; fin_cases a <;> decide
        unfold edgeDirSym; simp only [↓reduceIte, hperm_id, reflectConfig, permConfig, shiftVec_apply,
          Equiv.Perm.one_apply]
        have hp_id (z : Site (evenSide M)) : permSite (1 : Equiv.Perm Axis) z = z := by funext a; rfl
        have hr_dir : (reflectEdge 1 (y, κ)).2 = κ := by
          unfold reflectEdge; split_ifs with h
          · exact h.symm
          · rfl
        rw [hp_id, hr_dir]
        by_cases hκ0 : κ = 0
        · subst hκ0
          have hre : reflectEdge 1 (y, (0 : Axis)) = (reflectSite 1 y, 0) := by unfold reflectEdge; simp
          rw [hre]; simp only [Fin.reduceEq, ↓reduceIte]
          by_cases hy : y = reflectSite 1 (s - Pi.single 1 1)
          · subst hy
            have hr_inv : reflectSite 1 (reflectSite 1 (s - Pi.single 1 1)) = s - Pi.single 1 1 :=
              reflectSite_invol (s - Pi.single 1 1)
            rw [Function.update_self, hr_inv, sub_add_cancel, Function.update_self]
          · have hne1 : (y, (0 : Axis)) ≠ (reflectSite 1 (s - Pi.single 1 1), 0) := fun h => hy (Prod.mk.inj h).1
            have hne2 : (reflectSite 1 y + Pi.single 1 1, (0 : Axis)) ≠ (s, 0) := by
              intro h; apply hy
              have h1 := (Prod.mk.inj h).1
              have h2 : reflectSite 1 y = s - Pi.single 1 1 := eq_sub_of_add_eq h1
              rw [← h2]; exact (reflectSite_invol y).symm
            rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
            simp only [reflectConfig, permConfig, shiftVec_apply, Equiv.Perm.one_apply, hp_id, hre, Fin.reduceEq, ↓reduceIte]
        · have hne1 : (y, κ) ≠ (reflectSite 1 (s - Pi.single 1 1), 0) := fun h => hκ0 (Prod.mk.inj h).2
          have hne2 : ((reflectEdge 1 (y, κ)).1 + Pi.single 1 1, κ) ≠ (s, 0) := fun h => hκ0 (Prod.mk.inj h).2
          rw [Function.update_of_ne hne1]
          simp only [reflectConfig, permConfig, shiftVec_apply, Equiv.Perm.one_apply, hp_id, hr_dir]
          split_ifs <;> rw [Function.update_of_ne hne2]
      rw [hupd]
      set t : Site (evenSide M) := reflectSite 1 (s - Pi.single 1 1)
      have ht_ne (z : Site (evenSide M)) (hz : s ≠ reflectSite 1 z + Pi.single 1 1) : t ≠ z := by
        intro h; apply hz
        have h1 : reflectSite 1 t = reflectSite 1 z := congrArg (reflectSite 1) h
        have h2 : reflectSite 1 t = s - Pi.single 1 1 := reflectSite_invol (s - Pi.single 1 1)
        rw [h2] at h1; exact eq_add_of_sub_eq h1
      have hne0 : t ≠ 0 := ht_ne 0 (by simpa only [reflectSite_zero_m3, zero_add] using hs_x1)
      have hne_p1 : t ≠ Pi.single 1 1 := ht_ne (Pi.single 1 1) (by
        have : reflectSite 1 (Pi.single 1 1 : Site (evenSide M)) + Pi.single 1 1 = 0 := by
          funext a; by_cases ha : a = 1
          · subst ha; simp only [Pi.add_apply, reflectSite, Function.update_self, Pi.single_eq_same, neg_add_cancel, Pi.zero_apply]
          · simp only [Pi.add_apply, reflectSite, Function.update_of_ne ha, Pi.single_eq_of_ne ha, add_zero, Pi.zero_apply]
        rwa [this])
      have hne_m1 : t ≠ -Pi.single 1 1 := ht_ne (-Pi.single 1 1) (by
        have : reflectSite 1 (-Pi.single 1 1 : Site (evenSide M)) + Pi.single 1 1 = Pi.single 1 1 + Pi.single 1 1 := by
          funext a; by_cases ha : a = 1
          · subst ha; simp only [Pi.add_apply, reflectSite, Function.update_self, Pi.neg_apply, Pi.single_eq_same, neg_neg]
          · simp only [Pi.add_apply, reflectSite, Function.update_of_ne ha, Pi.neg_apply, Pi.single_eq_of_ne ha, neg_zero]
        rwa [this])
      have hne_p2 : t ≠ Pi.single 2 1 := ht_ne (Pi.single 2 1) (by
        have : reflectSite 1 (Pi.single 2 1 : Site (evenSide M)) + Pi.single 1 1 = Pi.single 1 1 + Pi.single 2 1 := by
          funext a; by_cases ha : a = 1
          · subst ha; simp only [Pi.add_apply, reflectSite, Function.update_self, Pi.single_eq_same,
              Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 2), neg_zero, zero_add, add_zero]
          · simp only [Pi.add_apply, reflectSite, Function.update_of_ne ha, Pi.single_eq_of_ne ha, add_zero, zero_add]
        rwa [this])
      have hne_m2 : t ≠ -Pi.single 2 1 := ht_ne (-Pi.single 2 1) (by
        have : reflectSite 1 (-Pi.single 2 1 : Site (evenSide M)) + Pi.single 1 1 = Pi.single 1 1 - Pi.single 2 1 := by
          funext a; by_cases ha : a = 1
          · subst ha; simp only [Pi.add_apply, Pi.sub_apply, reflectSite, Function.update_self, Pi.neg_apply,
              Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 2), neg_zero, zero_add, sub_zero]
          · simp only [Pi.add_apply, Pi.sub_apply, reflectSite, Function.update_of_ne ha, Pi.neg_apply,
              Pi.single_eq_of_ne ha, add_zero, zero_sub]
        rwa [this])
      have hne_p3 : t ≠ Pi.single 3 1 := ht_ne (Pi.single 3 1) (by
        have : reflectSite 1 (Pi.single 3 1 : Site (evenSide M)) + Pi.single 1 1 = Pi.single 1 1 + Pi.single 3 1 := by
          funext a; by_cases ha : a = 1
          · subst ha; simp only [Pi.add_apply, reflectSite, Function.update_self, Pi.single_eq_same,
              Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 3), neg_zero, zero_add, add_zero]
          · simp only [Pi.add_apply, reflectSite, Function.update_of_ne ha, Pi.single_eq_of_ne ha, add_zero, zero_add]
        rwa [this])
      have hne_m3 : t ≠ -Pi.single 3 1 := ht_ne (-Pi.single 3 1) (by
        have : reflectSite 1 (-Pi.single 3 1 : Site (evenSide M)) + Pi.single 1 1 = Pi.single 1 1 - Pi.single 3 1 := by
          funext a; by_cases ha : a = 1
          · subst ha; simp only [Pi.add_apply, Pi.sub_apply, reflectSite, Function.update_self, Pi.neg_apply,
              Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 3), neg_zero, zero_add, sub_zero]
          · simp only [Pi.add_apply, Pi.sub_apply, reflectSite, Function.update_of_ne ha, Pi.neg_apply,
              Pi.single_eq_of_ne ha, add_zero, zero_sub]
        rwa [this])
      fin_cases α <;>
        simp only [torusPlaq, torusStaple, Function.update_apply, Prod.mk.injEq, Fin.reduceEq, and_false,
          hne0.symm, hne_p1.symm, hne_m1.symm, hne_p2.symm, hne_m2.symm, hne_p3.symm, hne_m3.symm,
          false_and, ↓reduceIte]
    constructor
    · unfold edgeStarKtot; exact Finset.sum_congr rfl fun α _ => by rw [hsym_eq α]
    · rw [← torusPlaq_zero_edgeDirSym (Pi.single 1 1) (by decide : (0 : Axis) ≠ 1) true,
        ← torusPlaq_zero_edgeDirSym (Pi.single 1 1) (by decide : (0 : Axis) ≠ 1) true]
      exact hsym_eq 0
  -- Master Double-SD bound for `α ∈ {1, 2}`: `|E[(1/3) Re Tr(K(P_0) K(P_α))]| ≤ (3/4) β P_3`!
  have hdouble (α : Fin 6) (s_opp : Site (evenSide M)) (ν_opp : Axis) (h0ν : (0 : Axis) ≠ ν_opp)
      (neg_opp : Bool) (g_opp : Configuration su3GaugeGroup (evenSide M) → G3)
      (cg_opp : Continuous g_opp)
      (hg_indep_e1 : ∀ U u, g_opp (Function.update U (Pi.single 1 1, 0) u) = g_opp U)
      (hg_indep_s : ∀ U u, g_opp (Function.update U (s_opp, 0) u) = g_opp U)
      (hPα_indep_e1 : ∀ U u, torusPlaq M (Function.update U (Pi.single 1 1, 0) u) α = torusPlaq M U α)
      (hPα_opp : ∀ U, torusPlaq M U α = g_opp U * (plaqAtEdge U s_opp 0 ν_opp neg_opp)⁻¹ * (g_opp U)⁻¹)
      (hs_indep_e1 : ∀ U u,
        edgeStarKtot (Function.update U (s_opp, 0) u) (Pi.single 1 1) 0 1 true = edgeStarKtot U (Pi.single 1 1) 0 1 true ∧
        plaqAtEdge (Function.update U (s_opp, 0) u) (Pi.single 1 1) 0 1 true = plaqAtEdge U (Pi.single 1 1) 0 1 true)
      (hs_ne_01 : (s_opp, (0 : Axis)) ≠ (0, 1)) :
      |torusExpect M β (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U α)).trace.re / 3)| ≤
        (3 / 4 : ℝ) * β * torusP3 M β := by
    -- Step 1: Single-SD at `e_1 = (e_1, 0) ∈ P_0`!
    let g0 (U : Configuration su3GaugeGroup (evenSide M)) : G3 := U (0, 1)
    let M0 (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
      star (su3Mat (g0 U)) * su3K (torusPlaq M U α) * su3Mat (g0 U)
    have cg0 : Continuous g0 := continuous_apply (0, 1)
    have cM0 : Continuous M0 := ((continuous_star.comp (su3Mat_continuous.comp cg0)).mul
      (su3K_continuous.comp (torusPlaq_continuous M α))).mul (su3Mat_continuous.comp cg0)
    have hM0_star (U : Configuration su3GaugeGroup (evenSide M)) : star (M0 U) = M0 U := by
      dsimp only [M0]; rw [star_mul, star_mul, star_star, su3K_star, Matrix.mul_assoc]
    have hM0_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        M0 (Function.update U (Pi.single 1 1, 0) u) = M0 U := by
      dsimp only [M0, g0]
      rw [hPα_indep_e1 U u, Function.update_of_ne (fun h => absurd (Prod.mk.inj h).2 (by decide))]
    have hstep1 : torusExpect M β (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U α)).trace.re / 3) =
        (β / 8 : ℝ) * torusExpect M β (fun U =>
          (su3MatrixSymE (plaqAtEdge U (Pi.single 1 1) 0 1 true) (M0 U) *
            edgeStarKtot U (Pi.single 1 1) 0 1 true).trace.re / 3) := by
      have h1 : (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U α)).trace.re / 3) =
          fun U => -1 * su3Km (plaqAtEdge U (Pi.single 1 1) 0 1 true) (M0 U) := funext fun U => by
        rw [(torusPlaq_opposite_edge U).1, su3Km_conj_inv _ _ (su3K_star _) (su3K_trace _)]
        dsimp only [M0, g0]; ring
      rw [h1, torusExpect_const_mul,
        (torusExpect_edge_kM_sd_and_bound M hβ (Pi.single 1 1) (by decide : (0 : Axis) ≠ 1) true cM0 hM0_star hM0_indep).1]
      ring
    -- Adjoint rewrite: `Tr(E_{P_0', M0} * Ktot(e_1)) = Tr(su3K(P_α) * B_1)` where `B_1 = g0 * Ẽ_{P_0', Ktot(e_1)} * g0*`!
    let B1 (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
      su3Mat (g0 U) * su3MatrixSymEAdj (plaqAtEdge U (Pi.single 1 1) 0 1 true) (edgeStarKtot U (Pi.single 1 1) 0 1 true) *
        star (su3Mat (g0 U))
    let M1 (U : Configuration su3GaugeGroup (evenSide M)) : M3 :=
      star (su3Mat (g_opp U)) * B1 U * su3Mat (g_opp U)
    have hB1_star (U : Configuration su3GaugeGroup (evenSide M)) : star (B1 U) = B1 U := by
      have hKt_st : star (edgeStarKtot U (Pi.single 1 1) 0 1 true) = edgeStarKtot U (Pi.single 1 1) 0 1 true := by
        unfold edgeStarKtot; rw [star_sum]; exact Finset.sum_congr rfl fun _ _ => su3K_star _
      dsimp only [B1]; rw [star_mul, star_mul, star_star, su3MatrixSymEAdj_star _ hKt_st, Matrix.mul_assoc]
    have hB1_tr (U : Configuration su3GaugeGroup (evenSide M)) : (B1 U).trace = 0 := by
      have hKt_st : star (edgeStarKtot U (Pi.single 1 1) 0 1 true) = edgeStarKtot U (Pi.single 1 1) 0 1 true := by
        unfold edgeStarKtot; rw [star_sum]; exact Finset.sum_congr rfl fun _ _ => su3K_star _
      dsimp only [B1]; rw [Matrix.trace_mul_cycle, su3Mat_star_mul, Matrix.one_mul, su3MatrixSymEAdj_trace _ hKt_st]
    have hadj_pt (U : Configuration su3GaugeGroup (evenSide M)) :
        (su3MatrixSymE (plaqAtEdge U (Pi.single 1 1) 0 1 true) (M0 U) *
          edgeStarKtot U (Pi.single 1 1) 0 1 true).trace.re / 3 =
        -su3Km (plaqAtEdge U s_opp 0 ν_opp neg_opp) (M1 U) := by
      have hM0_tr : (M0 U).trace = 0 := by
        dsimp only [M0]; rw [Matrix.trace_mul_cycle, su3Mat_mul_star, Matrix.one_mul, su3K_trace]
      have hKt_tr : (edgeStarKtot U (Pi.single 1 1) 0 1 true).trace = 0 := by
        unfold edgeStarKtot; rw [Matrix.trace_sum]; exact Finset.sum_eq_zero fun _ _ => su3K_trace _
      rw [su3MatrixSymE_adjoint _ hM0_tr hKt_tr]
      have htr : (M0 U * su3MatrixSymEAdj (plaqAtEdge U (Pi.single 1 1) 0 1 true) (edgeStarKtot U (Pi.single 1 1) 0 1 true)).trace =
          (su3K (torusPlaq M U α) * B1 U).trace := by
        dsimp only [M0, B1]
        calc (star (su3Mat (g0 U)) * su3K (torusPlaq M U α) * su3Mat (g0 U) *
              su3MatrixSymEAdj (plaqAtEdge U (Pi.single 1 1) 0 1 true) (edgeStarKtot U (Pi.single 1 1) 0 1 true)).trace
            = (su3K (torusPlaq M U α) * su3Mat (g0 U) *
                su3MatrixSymEAdj (plaqAtEdge U (Pi.single 1 1) 0 1 true) (edgeStarKtot U (Pi.single 1 1) 0 1 true) *
                star (su3Mat (g0 U))).trace := by
                  rw [Matrix.mul_assoc (star (su3Mat (g0 U))), Matrix.mul_assoc (star (su3Mat (g0 U))),
                    Matrix.trace_mul_comm (star (su3Mat (g0 U)))]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [htr, hPα_opp U, su3Km_conj_inv _ _ (hB1_star U) (hB1_tr U)]
    -- Step 2: Apply Single-SD bound at `s_opp` to `M1`!
    have cKt1 : Continuous (fun U => edgeStarKtot U (Pi.single 1 1) 0 1 true) :=
      continuous_finsetSum _ fun γ _ => su3K_continuous.comp
        ((torusPlaq_continuous M γ).comp (edgeDirSym_continuous M (Pi.single 1 1) 0 1 true))
    have cP1 : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) => plaqAtEdge U (Pi.single 1 1) 0 1 true) := by
      have : (fun U => plaqAtEdge U (Pi.single 1 1) 0 1 true) =
          fun U => torusPlaq M (edgeDirSym (Pi.single 1 1) 0 1 true U) 0 :=
        funext fun U => (torusPlaq_zero_edgeDirSym (Pi.single 1 1) (by decide : (0 : Axis) ≠ 1) true U).symm
      rw [this]; exact (torusPlaq_continuous M 0).comp (edgeDirSym_continuous M (Pi.single 1 1) 0 1 true)
    have cSymAdj : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
        su3MatrixSymEAdj (plaqAtEdge U (Pi.single 1 1) 0 1 true)
          (edgeStarKtot U (Pi.single 1 1) 0 1 true)) := by
      unfold su3MatrixSymEAdj su3Em
      have cU1 := su3Mat_continuous.comp cP1
      exact (((cKt1.mul cU1).add ((continuous_star.comp cU1).mul cKt1)).const_smul (1 / 2 : ℂ)).sub
        ((Complex.continuous_ofReal.comp ((Complex.continuous_re.comp ((cU1.mul cKt1).matrix_trace)).div_const 3)).smul continuous_const)
    have cB1 : Continuous B1 := ((su3Mat_continuous.comp cg0).mul cSymAdj).mul (continuous_star.comp (su3Mat_continuous.comp cg0))
    have cM1 : Continuous M1 := ((continuous_star.comp (su3Mat_continuous.comp cg_opp)).mul cB1).mul (su3Mat_continuous.comp cg_opp)
    have hM1_star (U : Configuration su3GaugeGroup (evenSide M)) : star (M1 U) = M1 U := by
      dsimp only [M1]; rw [star_mul, star_mul, star_star, hB1_star U, ← Matrix.mul_assoc]
    have hM1_indep (U : Configuration su3GaugeGroup (evenSide M)) (u : G3) :
        M1 (Function.update U (s_opp, 0) u) = M1 U := by
      dsimp only [M1, B1, g0]
      rw [hg_indep_s U u, Function.update_of_ne hs_ne_01.symm, (hs_indep_e1 U u).1, (hs_indep_e1 U u).2]
    have hstep2_sq := (torusExpect_edge_kM_sd_and_bound M hβ s_opp h0ν neg_opp cM1 hM1_star hM1_indep).2
    have hM1_le (U : Configuration su3GaugeGroup (evenSide M)) :
        (M1 U * M1 U).trace.re / 3 ≤
          (edgeStarKtot U (Pi.single 1 1) 0 1 true * edgeStarKtot U (Pi.single 1 1) 0 1 true).trace.re / 3 := by
      have hconj_eq (g : G3) (X : M3) :
          (star (su3Mat g) * X * su3Mat g * (star (su3Mat g) * X * su3Mat g)).trace = (X * X).trace := by
        calc _ = (star (su3Mat g) * X * ((su3Mat g * star (su3Mat g)) * X) * su3Mat g).trace := by simp only [Matrix.mul_assoc]
          _ = (su3Mat g * (star (su3Mat g) * (X * X))).trace := by
                rw [su3Mat_mul_star, Matrix.one_mul, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = ((su3Mat g * star (su3Mat g)) * (X * X)).trace := by simp only [Matrix.mul_assoc]
          _ = (X * X).trace := by rw [su3Mat_mul_star, Matrix.one_mul]
      have hconj_eq2 (g : G3) (X : M3) :
          (su3Mat g * X * star (su3Mat g) * (su3Mat g * X * star (su3Mat g))).trace = (X * X).trace := by
        calc _ = (su3Mat g * X * ((star (su3Mat g) * su3Mat g) * X) * star (su3Mat g)).trace := by simp only [Matrix.mul_assoc]
          _ = (star (su3Mat g) * (su3Mat g * (X * X))).trace := by
                rw [su3Mat_star_mul, Matrix.one_mul, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = ((star (su3Mat g) * su3Mat g) * (X * X)).trace := by simp only [Matrix.mul_assoc]
          _ = (X * X).trace := by rw [su3Mat_star_mul, Matrix.one_mul]
      dsimp only [M1, B1]; rw [hconj_eq, hconj_eq2]
      have hKt_st : star (edgeStarKtot U (Pi.single 1 1) 0 1 true) = edgeStarKtot U (Pi.single 1 1) 0 1 true := by
        unfold edgeStarKtot; rw [star_sum]; exact Finset.sum_congr rfl fun _ _ => su3K_star _
      have hbd := su3MatrixSymE_sq_trace_and_le (plaqAtEdge U (Pi.single 1 1) 0 1 true) hKt_st
      linarith [hbd.2.1, hbd.2.2]
    have hM1_E_le : torusExpect M β (fun U => (M1 U * M1 U).trace.re / 3) ≤
        torusExpect M β (fun U => (edgeStarKtot U (Pi.single 1 1) 0 1 true * edgeStarKtot U (Pi.single 1 1) 0 1 true).trace.re / 3) :=
      torusExpect_mono M β
        ((Complex.continuous_re.comp ((cM1.mul cM1).matrix_trace)).div_const 3)
        ((Complex.continuous_re.comp ((cKt1.mul cKt1).matrix_trace)).div_const 3) hM1_le
    have hP3_nn : 0 ≤ torusP3 M β := (wilsonTorus_osrp_hankel_and_sd_c1_transfer_ratio M hβ).1.1
    have hforce := torusExpect_edge_force_sq M β (Pi.single 1 1) 0 1 true
    have hsq_final :
        torusExpect M β (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U α)).trace.re / 3) ^ 2 ≤
        ((3 / 4 : ℝ) * β * torusP3 M β) ^ 2 := by
      rw [hstep1]
      simp_rw [hadj_pt]
      have hneg : torusExpect M β (fun U => -su3Km (plaqAtEdge U s_opp 0 ν_opp neg_opp) (M1 U)) =
          -torusExpect M β (fun U => su3Km (plaqAtEdge U s_opp 0 ν_opp neg_opp) (M1 U)) := by
        rw [← neg_one_mul (torusExpect M β _), ← torusExpect_const_mul M β (-1)]
        congr 1; funext U; ring
      rw [hneg]
      calc ((β / 8 : ℝ) * -torusExpect M β (fun U => su3Km (plaqAtEdge U s_opp 0 ν_opp neg_opp) (M1 U))) ^ 2
          = (β ^ 2 / 64) * torusExpect M β (fun U => su3Km (plaqAtEdge U s_opp 0 ν_opp neg_opp) (M1 U)) ^ 2 := by ring
        _ ≤ (β ^ 2 / 64) * ((3 / 4 : ℝ) * β * torusP3 M β * torusExpect M β (fun U => (M1 U * M1 U).trace.re / 3)) :=
            mul_le_mul_of_nonneg_left hstep2_sq (by positivity)
        _ ≤ (β ^ 2 / 64) * ((3 / 4 : ℝ) * β * torusP3 M β *
              torusExpect M β (fun U => (edgeStarKtot U (Pi.single 1 1) 0 1 true * edgeStarKtot U (Pi.single 1 1) 0 1 true).trace.re / 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM1_E_le (by positivity)) (by positivity)
        _ = (3 / 256 : ℝ) * β ^ 2 * torusP3 M β *
              (β * torusExpect M β (fun U => (edgeStarKtot U (Pi.single 1 1) 0 1 true * edgeStarKtot U (Pi.single 1 1) 0 1 true).trace.re / 3)) := by ring
        _ = (3 / 256 : ℝ) * β ^ 2 * torusP3 M β * (48 * torusP3 M β) := by rw [← hforce]
        _ = ((3 / 4 : ℝ) * β * torusP3 M β) ^ 2 := by ring
    have hR_nn : 0 ≤ (3 / 4 : ℝ) * β * torusP3 M β := by positivity
    rw [← sq_abs] at hsq_final
    nlinarith [abs_nonneg (torusExpect M β (fun U => (su3K (torusPlaq M U 0) * su3K (torusPlaq M U α)).trace.re / 3))]
  -- Instantiate for `α = 1` (`R_opp(0,0)`) and `α = 2` (`R_orth(0,0)`)!
  have hSite_bd : |torusRSite M β 0 0| ≤ (3 / 4 : ℝ) * β * torusP3 M β := by
    apply hdouble 1 (-Pi.single 1 1) 1 (by decide) false (fun U => (U (-Pi.single 1 1, 1))⁻¹)
      (ContinuousInv.continuous_inv.comp (continuous_apply (-Pi.single 1 1, 1)))
    · intro U u; rw [Function.update_of_ne (fun h => absurd (Prod.mk.inj h).2 (by decide))]
    · intro U u; rw [Function.update_of_ne (fun h => absurd (Prod.mk.inj h).2 (by decide))]
    · intro U u; dsimp only [torusPlaq, torusStaple]
      rw [Function.update_of_ne (fun h => by
          have h1 := congrFun (Prod.mk.inj h).1 1; simp only [Pi.zero_apply, Pi.single_eq_same] at h1; exact h10 h1.symm),
        Function.update_of_ne (fun h => absurd (Prod.mk.inj h).2 (by decide)),
        Function.update_of_ne (fun h => by
          have h1 := congrFun (Prod.mk.inj h).1 1; simp only [Pi.neg_apply, Pi.single_eq_same] at h1; exact h1n1 h1.symm),
        Function.update_of_ne (fun h => absurd (Prod.mk.inj h).2 (by decide))]
    · intro U; rw [inv_inv]; exact (torusPlaq_opposite_edge U).2.1
    · intro U u; refine hstar_e1_indep (-Pi.single 1 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ U u
      · intro h; have h1 := congrFun h 1; simp only [Pi.neg_apply, Pi.single_eq_same] at h1; exact h1n1 h1.symm
      · intro h; have h1 := congrFun h 1; simp only [Pi.neg_apply, Pi.add_apply, Pi.single_eq_same] at h1
        exact h2n1 (by linear_combination -h1)
      · intro h; have h1 := congrFun h 1; simp only [Pi.neg_apply, Pi.zero_apply, Pi.single_eq_same] at h1; exact hn10 h1
      · intro h; have h1 := congrFun h 2; simp only [Pi.neg_apply, Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 1), neg_zero, zero_add] at h1; exact h10 h1.symm
      · intro h; have h1 := congrFun h 2; simp only [Pi.neg_apply, Pi.sub_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 1), neg_zero, zero_sub] at h1; exact hn10 h1.symm
      · intro h; have h1 := congrFun h 3; simp only [Pi.neg_apply, Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (3 : Axis) ≠ 1), neg_zero, zero_add] at h1; exact h10 h1.symm
      · intro h; have h1 := congrFun h 3; simp only [Pi.neg_apply, Pi.sub_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (3 : Axis) ≠ 1), neg_zero, zero_sub] at h1; exact hn10 h1.symm
    · intro h; exact absurd (Prod.mk.inj h).2 (by decide)
  have hDiag_bd : |torusRDiag M β 0 0| ≤ (3 / 4 : ℝ) * β * torusP3 M β := by
    apply hdouble 2 (Pi.single 2 1) 2 (by decide) true (fun U => U (0, 2))
      (continuous_apply (0, 2))
    · intro U u; rw [Function.update_of_ne (fun h => absurd (Prod.mk.inj h).2 (by decide))]
    · intro U u; rw [Function.update_of_ne (fun h => absurd (Prod.mk.inj h).2 (by decide))]
    · intro U u; dsimp only [torusPlaq, torusStaple]
      rw [Function.update_of_ne (fun h => by
          have h1 := congrFun (Prod.mk.inj h).1 1; simp only [Pi.zero_apply, Pi.single_eq_same] at h1; exact h10 h1.symm),
        Function.update_of_ne (fun h => absurd (Prod.mk.inj h).2 (by decide)),
        Function.update_of_ne (fun h => by
          have h1 := congrFun (Prod.mk.inj h).1 1; simp only [Pi.single_eq_same,
            Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 2)] at h1; exact h10 h1.symm),
        Function.update_of_ne (fun h => absurd (Prod.mk.inj h).2 (by decide))]
    · intro U; exact (torusPlaq_opposite_edge U).2.2.1
    · intro U u; refine hstar_e1_indep (Pi.single 2 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ U u
      · intro h; have h1 := congrFun h 1; simp only [Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 2)] at h1; exact h10 h1.symm
      · intro h; have h1 := congrFun h 2; simp only [Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 1), add_zero] at h1; exact h10 h1
      · intro h; have h1 := congrFun h 2; simp only [Pi.zero_apply, Pi.single_eq_same] at h1; exact h10 h1
      · intro h; have h1 := congrFun h 1; simp only [Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 2), add_zero] at h1; exact h10 h1.symm
      · intro h; have h1 := congrFun h 1; simp only [Pi.sub_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (1 : Axis) ≠ 2), sub_zero] at h1; exact h10 h1.symm
      · intro h; have h1 := congrFun h 2; simp only [Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 1),
          Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 3), add_zero] at h1; exact h10 h1
      · intro h; have h1 := congrFun h 2; simp only [Pi.sub_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 1),
          Pi.single_eq_of_ne (by decide : (2 : Axis) ≠ 3), sub_zero] at h1; exact h10 h1
    · intro h; exact absurd (Prod.mk.inj h).2 (by decide)
  rw [torusRExt_eq_site_add_four_diag]
  calc |torusRSite M β 0 0 + 4 * torusRDiag M β 0 0|
      ≤ |torusRSite M β 0 0| + |4 * torusRDiag M β 0 0| := abs_add_le _ _
    _ = |torusRSite M β 0 0| + 4 * |torusRDiag M β 0 0| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ ≤ (3 / 4 : ℝ) * β * torusP3 M β + 4 * ((3 / 4 : ℝ) * β * torusP3 M β) := by linarith
    _ = (15 / 4 : ℝ) * β * torusP3 M β := by ring

/-- **Master Feasibility Assembler for `FeasibleSysM3Torus ℝ` (Unconditional Zero-Diagonal-RP!):**
Given ANY verified `R_{0,0}` envelope `|R_{0,0}| ≤ cCst + cSlp * P_3`, optional `B_1` bound (`b1S = 0` or `b1S > 0`),
and optional slice `[aS, bS]`, constructs `M3Dual.FeasibleSysM3Torus ℝ bcent cCstS cSlpS b1S aS bS (torusSysAVec M (bcent / 100))`
directly from `PublicWilson.wilsonLaw su3GaugeGroup (evenSide M) (bcent / 100)` with ZERO Diagonal-RP! -/
theorem wilsonTorus_mk_feasibleSysM3Torus (M : ℕ+) (hM : 2 ≤ M.val)
    (bcent : Nat) (cCstS cSlpS b1S aS bS : Int)
    (hcCst_nn : 0 ≤ cCstS) (_hb1_nn : 0 ≤ b1S)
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
    M3Dual.FeasibleSysM3Torus ℝ bcent cCstS cSlpS b1S aS bS (torusSysAVec M ((bcent : ℝ) / 100)) := by
  set β : ℝ := (bcent : ℝ) / 100
  have hβ : 0 ≤ β := by positivity
  obtain ⟨h0, hBoxMM, hSteinerMM⟩ := wilsonTorus_deltoid_and_localizers_psd M β
  refine ⟨h0, ?_, wilsonTorus_m3_six_eqs M bcent, ?_⟩
  · intro j hj1 hj64
    simp only [m3_le_real, m3_neg_real, m3_ofInt_real, m3_boxBound_eq_mm]
    exact hBoxMM j hj1 hj64
  · intro blk hblk col
    simp only [M3Dual.sysM3TorusBlks, List.mem_append] at hblk
    rcases hblk with (hSt | hRE) | hEx
    · -- All 12 Steiner deltoid & localizer blocks (`1800×` lift from `wilsonTorus_deltoid_and_localizers_psd`)!
      rw [steinerBlksM3_eq_scale, List.mem_map] at hSt
      rcases hSt with ⟨bMM, hbMM, rfl⟩
      rw [evalQuad_m3_scaleBlk]
      exact mul_nonneg (by norm_num) (hSteinerMM bMM hbMM col)
    · -- Both Zero-Diagonal-RP periodic-torus `R_ext` blocks (`M_0 + R_ext ⪰ 0` and `5 M_0 - R_ext ⪰ 0`)!
      exact wilsonTorus_m0_add_rext_psd M β col blk hRE
    · -- Extra M3 blocks: `brp`, `brm`, 5 Schur blocks, and optional slice `[aS, bS]`!
      have hv0 : torusSysAVec M β 0 = 1 := h0
      have hv1 : torusSysAVec M β 1 = torusP3 M β := by
        unfold torusSysAVec torusP3 torusSpatialPlaq
        congr 1; funext U
        simp only [sysAEntry, show (1 : Nat) < 16 by decide, ↓reduceIte, plaqMon, Pi.single_zero]
        rw [← torusPlaq_zero_eq]; rfl
      have hv16 : torusSysAVec M β (M3Dual.rExtVar 0 0) = torusRExt M β 0 0 :=
        torusSysAVec_rExt M β 0 0 (by decide)
      have hv17 : torusSysAVec M β (M3Dual.rExtVar 0 1) = torusRExt M β 0 1 := by
        rw [torusRExt_symm]; exact torusSysAVec_rExt M β 1 0 (by decide)
      have hv18 : torusSysAVec M β (M3Dual.rExtVar 0 2) = torusRExt M β 0 2 := by
        rw [torusRExt_symm]; exact torusSysAVec_rExt M β 2 0 (by decide)
      have hv19 : torusSysAVec M β (M3Dual.rExtVar 0 3) = torusRExt M β 0 3 := by
        rw [torusRExt_symm]; exact torusSysAVec_rExt M β 3 0 (by decide)
      have hv20 : torusSysAVec M β (M3Dual.rExtVar 0 4) = torusRExt M β 0 4 := by
        rw [torusRExt_symm]; exact torusSysAVec_rExt M β 4 0 (by decide)
      have hv21 : torusSysAVec M β (M3Dual.rExtVar 0 5) = torusRExt M β 0 5 := by
        rw [torusRExt_symm]; exact torusSysAVec_rExt M β 5 0 (by decide)
      have hschur_2x2 (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hdet : b ^ 2 ≤ a * c) (u0 u1 : ℝ) :
          0 ≤ u0 * u0 * a + (u0 * u1 * b + u1 * u0 * b) + u1 * u1 * c := by
        by_cases ha0 : a = 0
        · have hb0 : b = 0 := by nlinarith [sq_nonneg b]
          rw [ha0, hb0]; nlinarith [sq_nonneg u1]
        · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 : a * (u0 * u0 * a + (u0 * u1 * b + u1 * u0 * b) + u1 * u1 * c) =
              (a * u0 + b * u1) ^ 2 + (a * c - b ^ 2) * u1 ^ 2 := by ring
          have hnn : 0 ≤ a * (u0 * u0 * a + (u0 * u1 * b + u1 * u0 * b) + u1 * u1 * c) := by
            rw [h1]; nlinarith [sq_nonneg (a * u0 + b * u1), sq_nonneg u1]
          exact nonneg_of_mul_nonneg_right hnn hap
      have hmom_nn (j : Nat) (f : G3 → ℝ) (hf : ∀ U, 0 ≤ f U)
          (hdef : torusSysAVec M β j = torusExpect M β (fun U => f (torusPlaq M U 0))) :
          0 ≤ torusSysAVec M β j := by
        rw [hdef]; exact torusExpect_nonneg M β fun U => hf _
      have hm2_nn : 0 ≤ torusSysAVec M β 2 := hmom_nn 2 (fun U => su3X U ^ 2) (fun _ => sq_nonneg _) rfl
      have hm3_nn : 0 ≤ torusSysAVec M β 3 := hmom_nn 3 (fun U => su3Y U ^ 2) (fun _ => sq_nonneg _) rfl
      have hm6_nn : 0 ≤ torusSysAVec M β 6 := hmom_nn 6 (fun U => su3X U ^ 4) (fun _ => by positivity) rfl
      have hm7_nn : 0 ≤ torusSysAVec M β 7 := hmom_nn 7 (fun U => su3X U ^ 2 * su3Y U ^ 2) (fun _ => by positivity) rfl
      have hm8_nn : 0 ≤ torusSysAVec M β 8 := hmom_nn 8 (fun U => su3Y U ^ 4) (fun _ => by positivity) rfl
      have hP3_nn : 0 ≤ torusP3 M β := (wilsonTorus_osrp_hankel_and_sd_c1_transfer_ratio M hβ).1.1
      have hS1 := wilsonTorus_schur_bounds_depth1 M hM hβ
      have h40_div9 : (40 * ((72000 * Int.ofNat bcent) / 100)) / 9 = 3200 * Int.ofNat bcent := by omega
      have h7_div2 : (7 * ((72000 * Int.ofNat bcent) / 100)) / 2 = 2520 * Int.ofNat bcent := by omega
      have hsym01 (v : Nat) : M3Dual.symTerm 0 1 v M3Dual.SM_INT = [(0, 1, v, 72000), (1, 0, v, 72000)] := rfl
      -- Unpack membership in `sysM3ExtraBlks`!
      unfold M3Dual.sysM3ExtraBlks at hEx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hEx
      rcases hEx with ((rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) | hSl
      · -- `brp`: `cCst + cSlp * P_3 - R_{0,0} ≥ 0`
        have habs := (abs_le.mp hR00).2
        simp only [m3_le_real, evalQuad_m3_real_append, M3Dual.evalQuad, m3_zero_real, m3_add_real, m3_mul_real,
          m3_ofInt_real, hv1, hv16, M3Dual.SM_INT]
        by_cases hc0 : cCstS > 0
        · simp only [hc0, ↓reduceIte, M3Dual.evalQuad, m3_zero_real, m3_add_real, m3_mul_real,
            m3_ofInt_real, hv0]
          push_cast; nlinarith [sq_nonneg (M3Dual.getI col 0 : ℝ)]
        · have hc0_eq : cCstS = 0 := by omega
          simp only [hc0, ↓reduceIte, M3Dual.evalQuad, m3_zero_real]
          rw [hc0_eq] at habs; push_cast at habs ⊢; nlinarith [sq_nonneg (M3Dual.getI col 0 : ℝ)]
      · -- `brm`: `cCst + cSlp * P_3 + R_{0,0} ≥ 0`
        have habs := (abs_le.mp hR00).1
        simp only [m3_le_real, evalQuad_m3_real_append, M3Dual.evalQuad, m3_zero_real, m3_add_real, m3_mul_real,
          m3_ofInt_real, hv1, hv16, M3Dual.SM_INT]
        by_cases hc0 : cCstS > 0
        · simp only [hc0, ↓reduceIte, M3Dual.evalQuad, m3_zero_real, m3_add_real, m3_mul_real,
            m3_ofInt_real, hv0]
          push_cast; nlinarith [sq_nonneg (M3Dual.getI col 0 : ℝ)]
        · have hc0_eq : cCstS = 0 := by omega
          simp only [hc0, ↓reduceIte, M3Dual.evalQuad, m3_zero_real]
          rw [hc0_eq] at habs; push_cast at habs ⊢; nlinarith [sq_nonneg (M3Dual.getI col 0 : ℝ)]
      · -- Schur `c = 1` (`momV = 2`, `isE = false`)
        rw [hsym01]
        by_cases hb : b1S > 0
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, m3_le_real, evalQuad_m3_real_append, M3Dual.evalQuad,
            m3_zero_real, m3_add_real, m3_mul_real, m3_ofInt_real, hv17, M3Dual.SM_INT]
          rw [hv0]
          have hb15_nn : (0 : ℝ) ≤ (((15 * b1S) / 4 : Int) : ℝ) := by exact_mod_cast (by omega : (0 : Int) ≤ (15 * b1S) / 4)
          have hdet : (72000 * torusRExt M β 0 1) ^ 2 ≤
              (270000 * torusSysAVec M β 2) * (((15 * b1S) / 4 : Int) : ℝ) := by
            have h := (hB1 hb).1; dsimp only [β] at h ⊢; nlinarith
          have hs := hschur_2x2 (270000 * torusSysAVec M β 2) (72000 * torusRExt M β 0 1)
            (((15 * b1S) / 4 : Int) : ℝ) (by positivity) hb15_nn hdet
            (M3Dual.getI col 0 : ℝ) (M3Dual.getI col 1 : ℝ)
          push_cast; linarith
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, m3_le_real, evalQuad_m3_real_append, M3Dual.evalQuad,
            m3_zero_real, m3_add_real, m3_mul_real, m3_ofInt_real, hv17, M3Dual.SM_INT]
          rw [hv1, h7_div2]
          have hdet : (72000 * torusRExt M β 0 1) ^ 2 ≤
              (270000 * torusSysAVec M β 2) * (2520 * (bcent : ℝ) * torusP3 M β) := by
            have h := hS1.1; dsimp only [β] at h
            nlinarith
          have hs := hschur_2x2 (270000 * torusSysAVec M β 2) (72000 * torusRExt M β 0 1)
            (2520 * (bcent : ℝ) * torusP3 M β) (by positivity) (by positivity) hdet
            (M3Dual.getI col 0 : ℝ) (M3Dual.getI col 1 : ℝ)
          simp only [Int.ofNat_eq_natCast]; push_cast; linarith
      · -- Schur `c = 2` (`momV = 3`, `isE = true`)
        rw [hsym01]
        simp only [↓reduceIte, m3_le_real, evalQuad_m3_real_append, M3Dual.evalQuad, m3_zero_real, m3_add_real,
          m3_mul_real, m3_ofInt_real, hv18, M3Dual.SM_INT]
        rw [hv1, h40_div9]
        have hdet : (72000 * torusRExt M β 0 2) ^ 2 ≤
            (270000 * torusSysAVec M β 3) * (3200 * (bcent : ℝ) * torusP3 M β) := by
          have h := hS1.2.1; dsimp only [β] at h; nlinarith
        have hs := hschur_2x2 (270000 * torusSysAVec M β 3) (72000 * torusRExt M β 0 2)
          (3200 * (bcent : ℝ) * torusP3 M β) (by positivity) (by positivity) hdet
          (M3Dual.getI col 0 : ℝ) (M3Dual.getI col 1 : ℝ)
        simp only [Int.ofNat_eq_natCast]; push_cast; linarith
      · -- Schur `c = 3` (`momV = 6`, `isE = false`)
        rw [hsym01]
        by_cases hb : b1S > 0
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, m3_le_real, evalQuad_m3_real_append, M3Dual.evalQuad,
            m3_zero_real, m3_add_real, m3_mul_real, m3_ofInt_real, hv19, M3Dual.SM_INT]
          rw [hv0]
          have hb15_nn : (0 : ℝ) ≤ (((15 * b1S) / 4 : Int) : ℝ) := by exact_mod_cast (by omega : (0 : Int) ≤ (15 * b1S) / 4)
          have hdet : (72000 * torusRExt M β 0 3) ^ 2 ≤
              (270000 * torusSysAVec M β 6) * (((15 * b1S) / 4 : Int) : ℝ) := by
            have h := (hB1 hb).2.1; dsimp only [β] at h ⊢; nlinarith
          have hs := hschur_2x2 (270000 * torusSysAVec M β 6) (72000 * torusRExt M β 0 3)
            (((15 * b1S) / 4 : Int) : ℝ) (by positivity) hb15_nn hdet
            (M3Dual.getI col 0 : ℝ) (M3Dual.getI col 1 : ℝ)
          push_cast; linarith
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, m3_le_real, evalQuad_m3_real_append, M3Dual.evalQuad,
            m3_zero_real, m3_add_real, m3_mul_real, m3_ofInt_real, hv19, M3Dual.SM_INT]
          rw [hv1, h7_div2]
          have hdet : (72000 * torusRExt M β 0 3) ^ 2 ≤
              (270000 * torusSysAVec M β 6) * (2520 * (bcent : ℝ) * torusP3 M β) := by
            have h := hS1.2.2.1; dsimp only [β] at h; nlinarith
          have hs := hschur_2x2 (270000 * torusSysAVec M β 6) (72000 * torusRExt M β 0 3)
            (2520 * (bcent : ℝ) * torusP3 M β) (by positivity) (by positivity) hdet
            (M3Dual.getI col 0 : ℝ) (M3Dual.getI col 1 : ℝ)
          simp only [Int.ofNat_eq_natCast]; push_cast; linarith
      · -- Schur `c = 4` (`momV = 8`, `isE = false`)
        rw [hsym01]
        by_cases hb : b1S > 0
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, m3_le_real, evalQuad_m3_real_append, M3Dual.evalQuad,
            m3_zero_real, m3_add_real, m3_mul_real, m3_ofInt_real, hv20, M3Dual.SM_INT]
          rw [hv0]
          have hb15_nn : (0 : ℝ) ≤ (((15 * b1S) / 4 : Int) : ℝ) := by exact_mod_cast (by omega : (0 : Int) ≤ (15 * b1S) / 4)
          have hdet : (72000 * torusRExt M β 0 4) ^ 2 ≤
              (270000 * torusSysAVec M β 8) * (((15 * b1S) / 4 : Int) : ℝ) := by
            have h := (hB1 hb).2.2; dsimp only [β] at h ⊢; nlinarith
          have hs := hschur_2x2 (270000 * torusSysAVec M β 8) (72000 * torusRExt M β 0 4)
            (((15 * b1S) / 4 : Int) : ℝ) (by positivity) hb15_nn hdet
            (M3Dual.getI col 0 : ℝ) (M3Dual.getI col 1 : ℝ)
          push_cast; linarith
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, m3_le_real, evalQuad_m3_real_append, M3Dual.evalQuad,
            m3_zero_real, m3_add_real, m3_mul_real, m3_ofInt_real, hv20, M3Dual.SM_INT]
          rw [hv1, h7_div2]
          have hdet : (72000 * torusRExt M β 0 4) ^ 2 ≤
              (270000 * torusSysAVec M β 8) * (2520 * (bcent : ℝ) * torusP3 M β) := by
            have h := hS1.2.2.2.1; dsimp only [β] at h; nlinarith
          have hs := hschur_2x2 (270000 * torusSysAVec M β 8) (72000 * torusRExt M β 0 4)
            (2520 * (bcent : ℝ) * torusP3 M β) (by positivity) (by positivity) hdet
            (M3Dual.getI col 0 : ℝ) (M3Dual.getI col 1 : ℝ)
          simp only [Int.ofNat_eq_natCast]; push_cast; linarith
      · -- Schur `c = 5` (`momV = 7`, `isE = true`)
        rw [hsym01]
        simp only [↓reduceIte, m3_le_real, evalQuad_m3_real_append, M3Dual.evalQuad, m3_zero_real, m3_add_real,
          m3_mul_real, m3_ofInt_real, hv21, M3Dual.SM_INT]
        rw [hv1, h40_div9]
        have hdet : (72000 * torusRExt M β 0 5) ^ 2 ≤
            (270000 * torusSysAVec M β 7) * (3200 * (bcent : ℝ) * torusP3 M β) := by
          have h := hS1.2.2.2.2; dsimp only [β] at h; nlinarith
        have hs := hschur_2x2 (270000 * torusSysAVec M β 7) (72000 * torusRExt M β 0 5)
          (3200 * (bcent : ℝ) * torusP3 M β) (by positivity) (by positivity) hdet
          (M3Dual.getI col 0 : ℝ) (M3Dual.getI col 1 : ℝ)
        simp only [Int.ofNat_eq_natCast]; push_cast; linarith
      · -- Optional slice `[aS, bS]`
        by_cases hbs : bS > 0
        · simp only [hbs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hSl
          obtain ⟨hlo, hhi⟩ := hSlice hbs
          rcases hSl with rfl | rfl
          · simp only [m3_le_real, M3Dual.evalQuad, m3_zero_real, m3_add_real, m3_mul_real, m3_ofInt_real,
              hv0, hv1, M3Dual.SM_INT]
            push_cast; nlinarith [sq_nonneg (M3Dual.getI col 0 : ℝ)]
          · simp only [m3_le_real, M3Dual.evalQuad, m3_zero_real, m3_add_real, m3_mul_real, m3_ofInt_real,
              hv0, hv1, M3Dual.SM_INT]
            push_cast; nlinarith [sq_nonneg (M3Dual.getI col 0 : ℝ)]
        · simp only [hbs, ↓reduceIte, List.not_mem_nil] at hSl

/-- Unconditional Depth-1 `FeasibleSysM3Torus ℝ` for ANY `M ≥ 2` (`2M ≥ 4`) and ANY `bcent : ℕ` (`β = bcent / 100`)! -/
theorem wilsonTorus_feasibleSysM3Torus_depth1 (M : ℕ+) (hM : 2 ≤ M.val) (bcent : Nat) :
    M3Dual.FeasibleSysM3Torus ℝ bcent 0 (2700 * Int.ofNat bcent) 0 0 0 (torusSysAVec M ((bcent : ℝ) / 100)) := by
  refine wilsonTorus_mk_feasibleSysM3Torus M hM bcent 0 (2700 * Int.ofNat bcent) 0 0 0
    (le_refl 0) (le_refl 0) ?_ (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
  have h1 := wilsonTorus_r00_depth1_bound M hM (by positivity : (0 : ℝ) ≤ (bcent : ℝ) / 100)
  have hrew : (0 : Int) / (72000 : ℝ) + ((2700 * Int.ofNat bcent : Int) : ℝ) / 72000 * torusP3 M ((bcent : ℝ) / 100) =
      (15 / 4 : ℝ) * ((bcent : ℝ) / 100) * torusP3 M ((bcent : ℝ) / 100) := by
    simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_zero]; ring
  simpa only [hrew] using h1

/-- Extract real plaquette bounds `lo / 1.8×10^14 ≤ torusP3 M β ≤ hi / 1.8×10^14` from `objP3Lo` & `objP3Hi` certificates. -/
lemma torusP3_bounds_of_m3_certs {M : ℕ+} {β : ℝ} {loN hiN : Int}
    (h : M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt loN)
          (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
            (M3Dual.evalLin ℝ M3Dual.objP3Lo (torusSysAVec M β))) ∧
         M3Dual.M3Ring.le (M3Dual.M3Ring.ofInt (-hiN))
          (M3Dual.M3Ring.mul (M3Dual.M3Ring.ofInt M3Dual.QL2_INT)
            (M3Dual.evalLin ℝ M3Dual.objP3Hi (torusSysAVec M β)))) :
    (loN : ℝ) / 180000000000000 ≤ torusP3 M β ∧
    torusP3 M β ≤ (hiN : ℝ) / 180000000000000 := by
  have hv1 : torusSysAVec M β 1 = torusP3 M β := by
    unfold torusSysAVec torusP3 torusSpatialPlaq
    congr 1; funext U
    simp only [sysAEntry, show (1 : Nat) < 16 by decide, ↓reduceIte, plaqMon, Pi.single_zero]
    rw [← torusPlaq_zero_eq]; rfl
  obtain ⟨hlo, hhi⟩ := h
  simp only [M3Dual.objP3Lo, M3Dual.objP3Hi, M3Dual.evalLin, M3Dual.QL2_INT, M3Dual.SM_INT,
    m3_le_real, m3_ofInt_real, m3_mul_real, m3_add_real, m3_zero_real, hv1] at hlo hhi
  push_cast at hlo hhi
  constructor <;> linarith

/-- **Theorem 3.3 (Unconditional Periodic-Torus `(2M)⁴` Zero-Diagonal-RP Canyon Brackets & Tightened `β = 6.0` Ceiling):**
Directly from Mathlib `PublicWilson.wilsonLaw su3GaugeGroup (evenSide M) β` (ZERO Diagonal-RP, ZERO `R_ext ⪰ 0`!),
for EVERY periodic even torus `(2M)⁴` with `M ≥ 2` (`2M ≥ 4`), certifies all `6` middle-canyon brackets
`β ∈ {1.50, 2.00, 2.80, 4.00, 5.70, 6.00}`, including the tightened `β = 6.0` ceiling:
`torusP3 M 6 ≤ 160591411608000 / 180000000000000 < 0.892175` (`E[1 - P_3] ≥ 0.107825`, beating Paper `#398`'s `0.892965`!). -/
theorem su3_torus_canyon_brackets_and_beta6_ceiling_unconditional (M : ℕ+) (hM : 2 ≤ M.val) :
    ((6771267393000 : ℝ) / 180000000000000 ≤ torusP3 M (150 / 100) ∧
      torusP3 M (150 / 100) ≤ (105558818040000 : ℝ) / 180000000000000) ∧
    ((6315955336000 : ℝ) / 180000000000000 ≤ torusP3 M (200 / 100) ∧
      torusP3 M (200 / 100) ≤ (122610572560000 : ℝ) / 180000000000000) ∧
    ((5305033614400 : ℝ) / 180000000000000 ≤ torusP3 M (280 / 100) ∧
      torusP3 M (280 / 100) ≤ (138400833496000 : ℝ) / 180000000000000) ∧
    ((4079199934000 : ℝ) / 180000000000000 ≤ torusP3 M (400 / 100) ∧
      torusP3 M (400 / 100) ≤ (150707687578000 : ℝ) / 180000000000000) ∧
    ((2969132235600 : ℝ) / 180000000000000 ≤ torusP3 M (570 / 100) ∧
      torusP3 M (570 / 100) ≤ (159459376220400 : ℝ) / 180000000000000) ∧
    ((2841106830000 : ℝ) / 180000000000000 ≤ torusP3 M 6 ∧
      torusP3 M 6 ≤ (160591411608000 : ℝ) / 180000000000000 ∧
      torusP3 M 6 < (892175 : ℝ) / 1000000) := by
  have h150 := torusP3_bounds_of_m3_certs (M3Dual.torus_bracket_b150 ℝ _ (wilsonTorus_feasibleSysM3Torus_depth1 M hM 150))
  have h200 := torusP3_bounds_of_m3_certs (M3Dual.torus_bracket_b200 ℝ _ (wilsonTorus_feasibleSysM3Torus_depth1 M hM 200))
  have h280 := torusP3_bounds_of_m3_certs (M3Dual.torus_bracket_b280 ℝ _ (wilsonTorus_feasibleSysM3Torus_depth1 M hM 280))
  have h400 := torusP3_bounds_of_m3_certs (M3Dual.torus_bracket_b400 ℝ _ (wilsonTorus_feasibleSysM3Torus_depth1 M hM 400))
  have h570 := torusP3_bounds_of_m3_certs (M3Dual.torus_bracket_b570 ℝ _ (wilsonTorus_feasibleSysM3Torus_depth1 M hM 570))
  have h600 := torusP3_bounds_of_m3_certs (M3Dual.torus_bracket_b600 ℝ _ (wilsonTorus_feasibleSysM3Torus_depth1 M hM 600))
  have h6eq : ((600 : Nat) : ℝ) / 100 = (6 : ℝ) := by norm_num
  rw [h6eq] at h600
  refine ⟨by norm_num at h150 ⊢; exact h150, by norm_num at h200 ⊢; exact h200,
    by norm_num at h280 ⊢; exact h280, by norm_num at h400 ⊢; exact h400,
    by norm_num at h570 ⊢; exact h570, h600.1, h600.2, by linarith [h600.2]⟩

end

end YangMills.SU3MakeenkoMigdalM3
