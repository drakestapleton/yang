-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3CasimirW1TightGap

/-! # Unconditional Full-Hilbert-Space 4D `SU(3)` Spectral Mass Gap at `0 < β ≤ 467 / 1000 = 0.467` via True-Joint 4-Edge Spatial-Plaquette Block Dobrushin–Shlosman Contraction

Pushes the unconditional, volume-uniform, full-Hilbert-space 4D `SU(3)` Wilson spectral mass gap
directly on `SU3Transfer.wilsonOperator` / `PublicWilson.wilsonLaw` for **EVERY** spatial box
`L ≥ 3` (`2 < L.val`) and **EVERY** nonzero vacuum-orthogonal physical eigenstate
`v ∈ excitedSpace (ground L β hβ)` strictly past Milestone 2C's single-link Casimir–Stein barrier
`451 / 1000 = 0.451` — AND strictly past Milestone 2C's proven single-link failure point
`23 / 50 = 0.460` (`neg_ctrl_su3RowW1Tight_gt_one_at_046`) — all the way to
**`0 < β ≤ 467 / 1000 = 0.467`** via a **100% true-joint non-additive** 4-edge spatial-plaquette
block Dobrushin–Shlosman contraction (`B_plaq`).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Real
open scoped BigOperators Matrix.Norms.Frobenius ComplexConjugate InnerProductSpace RealInnerProductSpace

namespace YangMills.SU3BlockDSW1Gap

noncomputable section

open YangMills.FundamentalSU3 YangMills.SU3Weingarten YangMills.SU3Peierls
open YangMills.SU3Transfer YangMills.SU3Clustering YangMills.SU3Gap
open YangMills.SU3SharpGap YangMills.SU3TemporalGap YangMills.SU3WidenedGap
open YangMills.SU3W1Gap YangMills.SU3W1TightGap YangMills.PlaquetteTransfer

/-! ## 0. Local Frobenius, Haar, Derivative, and Integral Utilities -/

private lemma b_cont_int_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma b_cont_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G3 → E} (hf : Continuous f) : Integrable f su3Haar :=
  b_cont_int_of su3Haar hf

private lemma b_integral_exp_pos {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h : Ω → ℝ} (hh : Continuous h) : 0 < ∫ x, Real.exp (h x) ∂μ := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hh.continuousOn
  have hle : Real.exp (h x₀) ≤ ∫ x, Real.exp (h x) ∂μ := by
    calc Real.exp (h x₀) = ∫ _x, Real.exp (h x₀) ∂μ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ x, Real.exp (h x) ∂μ := integral_mono (integrable_const _)
            (b_cont_int_of μ (Real.continuous_exp.comp hh)) fun x => Real.exp_le_exp.mpr (hx₀ (Set.mem_univ x))
  exact lt_of_lt_of_le (Real.exp_pos _) hle

private lemma b_integral_tilted_eq {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h f : Ω → ℝ} (hh : Continuous h) :
    ∫ x, f x ∂μ.tilted h = (∫ x, Real.exp (h x) * f x ∂μ) / (∫ x, Real.exp (h x) ∂μ) := by
  have hZpos : 0 < ∫ y, Real.exp (h y) ∂μ := b_integral_exp_pos hh
  unfold Measure.tilted
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (h x) / ∫ y, Real.exp (h y) ∂μ)) :=
    ((Real.continuous_exp.measurable.comp hh.measurable).div_const _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le), smul_eq_mul,
    div_mul_eq_mul_div, integral_div]

private lemma b_cs_integral {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f g : Ω → ℝ} (cf : Continuous f) (cg : Continuous g) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have hquad (t : ℝ) : 0 ≤ (∫ x, f x ^ 2 ∂μ) * t ^ 2 + 2 * (∫ x, f x * g x ∂μ) * t + (∫ x, g x ^ 2 ∂μ) := by
    have hnn : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp (x : Ω) : (t * f x + g x) ^ 2 = (t ^ 2) * (f x ^ 2) + (2 * t) * (f x * g x) + g x ^ 2 := by ring
    simp_rw [hexp] at hnn
    have hi1 : Integrable (fun x => t ^ 2 * f x ^ 2) μ := b_cont_int_of μ (continuous_const.mul (cf.pow 2))
    have hi2 : Integrable (fun x => 2 * t * (f x * g x)) μ := b_cont_int_of μ (continuous_const.mul (cf.mul cg))
    have hi12 : Integrable (fun x => t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) μ := hi1.add hi2
    have hi3 : Integrable (fun x => g x ^ 2) μ := b_cont_int_of μ (cg.pow 2)
    rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul] at hnn
    linarith
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, g x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  by_cases hA0 : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * B * t + C := fun t => by have := hquad t; rw [hA0, zero_mul, zero_add] at this; exact this
    have hB0 : B = 0 := by
      by_contra hne
      have h1 := hlin (-(C + 1) / (2 * B))
      have h2 : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)
      linarith
    rw [hB0, hA0]; norm_num
  · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h := hquad (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by field_simp [hAp.ne']; ring
    rw [hsimp, div_nonneg_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

private lemma b_abs_int_mul_le_sqrt {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f g : Ω → ℝ} (cf : Continuous f) (cg : Continuous g) :
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hcs := b_cs_integral μ cf cg
  have hA : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hA]
  exact Real.sqrt_le_sqrt hcs

private lemma b_frob_norm_sq_eq (C : M3) : ‖C‖ ^ 2 = (star C * C).trace.re := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖C i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  simp only [Real.rpow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma b_frob_norm_sq_sum (C : M3) :
    ‖C‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, ‖C i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖C i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  simp only [Real.rpow_two]

private lemma b_real_smul_trace_re (r : ℝ) (C : M3) :
    (r • C).trace.re = r * C.trace.re := by
  change ((r : ℂ) • C).trace.re = r * C.trace.re
  rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private lemma b_su3Mat_star_mul (u : G3) : star (su3Mat u) * su3Mat u = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp u.1.2

private lemma b_su3Mat_mul_star (u : G3) : su3Mat u * star (su3Mat u) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp u.1.2

private lemma b_su3Mat_inv (u : G3) : su3Mat u⁻¹ = star (su3Mat u) := rfl

private lemma b_su3Mat_norm (u : G3) : ‖su3Mat u‖ = Real.sqrt 3 := by
  have hsq : ‖su3Mat u‖ ^ 2 = 3 := by
    rw [b_frob_norm_sq_eq, b_su3Mat_star_mul]; simp [Matrix.trace]
  rw [← Real.sqrt_sq (norm_nonneg (su3Mat u)), hsq]

private lemma b_frob_lip_continuous {f : G3 → ℝ} {L : ℝ}
    (hLip : ∀ u v : G3, |f u - f v| ≤ L * ‖su3Mat u - su3Mat v‖) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro u
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous (fun v : G3 => ‖su3Mat v - su3Mat u‖) :=
    (su3Mat_continuous.sub (continuous_const (y := su3Mat u))).norm
  have hmat : Tendsto (fun v : G3 => L * ‖su3Mat v - su3Mat u‖) (𝓝 u) (𝓝 0) := by
    simpa [sub_self, norm_zero, mul_zero] using (hc.continuousAt (x := u)).tendsto.const_mul L
  exact squeeze_zero (fun _ => dist_nonneg) (fun v => by simpa [Real.dist_eq] using hLip v u) hmat

private lemma b_hasDerivAt_trace {f : ℝ → M3} {f' : M3} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun τ => (f τ).trace) f'.trace s :=
  (((Matrix.traceLinearMap (Fin 3) ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hf).congr_deriv rfl

private lemma b_hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun τ => (f τ).re) f'.re s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf

private lemma b_hasDerivAt_su3Mat_left (X : M3) (hX : X ∈ su3LieAlgebra) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => su3Mat (su3Exp X hX τ * v)) (X * su3Mat (su3Exp X hX s * v)) s := by
  have hrew : (fun τ : ℝ => su3Mat (su3Exp X hX τ * v)) = fun τ => su3Mat (su3Exp X hX τ) * su3Mat v := by
    funext τ; exact su3Mat_mul _ _
  rw [hrew]
  have hd := (hasDerivAt_su3Exp X hX s).mul_const (su3Mat v)
  refine hd.congr_deriv ?_
  rw [su3Mat_mul, Matrix.mul_assoc]

private instance : su3Haar.IsMulRightInvariant := ⟨fun g => by
  letI := Measure.isProbabilityMeasure_map (μ := su3Haar) (continuous_mul_const g).measurable.aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

private instance : su3Haar.IsInvInvariant := by
  letI : su3Haar.inv.IsHaarMeasure := {}
  letI : IsProbabilityMeasure su3Haar.inv := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  exact ⟨Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

private lemma b_sqrt_le_of_sq {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2) : Real.sqrt x ≤ c :=
  Real.sqrt_le_iff.mpr ⟨hc, h⟩

private lemma b_qsqrt_le_of_pow4 {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 4) : Real.sqrt (Real.sqrt x) ≤ c :=
  Real.sqrt_le_iff.mpr ⟨hc, Real.sqrt_le_iff.mpr ⟨sq_nonneg c, by nlinarith only [h]⟩⟩

private lemma b_const_g0c_base : Real.sqrt (Real.sqrt (125 / 648 : ℝ)) ≤ 66274 / 100000 :=
  b_qsqrt_le_of_pow4 (by norm_num) (by norm_num)

private lemma b_const_g0c_err : Real.sqrt (Real.sqrt (275 / 26244 : ℝ)) ≤ 31996 / 100000 :=
  b_qsqrt_le_of_pow4 (by norm_num) (by norm_num)

private lemma b_const_im2 : Real.sqrt (Real.sqrt (289 / 648 : ℝ)) ≤ 81722 / 100000 :=
  b_qsqrt_le_of_pow4 (by norm_num) (by norm_num)

private lemma b_const_imtmm : Real.sqrt (Real.sqrt (1 / 9 : ℝ)) ≤ 57736 / 100000 :=
  b_qsqrt_le_of_pow4 (by norm_num) (by norm_num)

private lemma b_const_reim_b : Real.sqrt (Real.sqrt (69 / 128 : ℝ)) ≤ 85687 / 100000 :=
  b_qsqrt_le_of_pow4 (by norm_num) (by norm_num)

private lemma b_const_s29 : Real.sqrt (2 / 9 : ℝ) ≤ 47141 / 100000 :=
  b_sqrt_le_of_sq (by norm_num) (by norm_num)

private lemma b_const_s3 : Real.sqrt 3 ≤ 173206 / 100000 :=
  b_sqrt_le_of_sq (by norm_num) (by norm_num)

private lemma b_const_s2 : Real.sqrt 2 ≤ 141422 / 100000 :=
  b_sqrt_le_of_sq (by norm_num) (by norm_num)

private lemma b_const_s11 : Real.sqrt (11 / 324 : ℝ) ≤ 18426 / 100000 :=
  b_sqrt_le_of_sq (by norm_num) (by norm_num)

/-! ## 1. Exact `SU(3)` Elementary Bounds: Quartic Moment, Casimir Operator Norm `s₁(β)`, and 6th-Order `R₂` -/

/-- Exact quartic moment inequality `∫ (Re Tr(v M))⁴ ∂su3Haar ≤ (1 / 12) * ‖M‖_F⁴`. -/
theorem su3_haar_re_trace_fourth_le (M : M3) :
    (∫ v : G3, ((su3Mat v * M).trace.re) ^ 4 ∂su3Haar) ≤ (1 / 12 : ℝ) * ‖M‖ ^ 4 := by
  rw [su3_haar_re_trace_fourth]
  have hcs : ‖M‖ ^ 4 ≤ 3 * ‖star M * M‖ ^ 2 := by
    have htr : ‖M‖ ^ 2 = ∑ i : Fin 3, ((star M * M) i i).re := by
      rw [b_frob_norm_sq_eq]; simp [Matrix.trace, Complex.re_sum]
    have hdiag : (∑ i : Fin 3, ((star M * M) i i).re) ^ 2 ≤
        3 * ∑ i : Fin 3, (((star M * M) i i).re) ^ 2 := by
      have hsum : (∑ i : Fin 3, ((star M * M) i i).re) =
          ((star M * M) 0 0).re + ((star M * M) 1 1).re + ((star M * M) 2 2).re := by
        simp [Fin.sum_univ_three]
      have hsq : (∑ i : Fin 3, (((star M * M) i i).re) ^ 2) =
          (((star M * M) 0 0).re) ^ 2 + (((star M * M) 1 1).re) ^ 2 + (((star M * M) 2 2).re) ^ 2 := by
        simp [Fin.sum_univ_three]
      rw [hsum, hsq]
      nlinarith [sq_nonneg (((star M * M) 0 0).re - ((star M * M) 1 1).re),
        sq_nonneg (((star M * M) 1 1).re - ((star M * M) 2 2).re),
        sq_nonneg (((star M * M) 2 2).re - ((star M * M) 0 0).re)]
    have hle_frob : (∑ i : Fin 3, (((star M * M) i i).re) ^ 2) ≤ ‖star M * M‖ ^ 2 := by
      rw [b_frob_norm_sq_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hre : (((star M * M) i i).re) ^ 2 ≤ ‖(star M * M) i i‖ ^ 2 := by
        have h1 := Complex.abs_re_le_norm ((star M * M) i i)
        nlinarith [abs_nonneg ((star M * M) i i).re, norm_nonneg ((star M * M) i i), sq_abs ((star M * M) i i).re]
      exact hre.trans (Finset.single_le_sum (fun j _ => sq_nonneg ‖(star M * M) i j‖) (Finset.mem_univ i))
    have hpow4 : ‖M‖ ^ 4 = (‖M‖ ^ 2) ^ 2 := by ring
    rw [hpow4, htr]; linarith
  linarith

/-- For any 5-staple tilted measure `ν = su3Haar.tilted h` (`∑ w_i ≤ 5`) at `0 < β ≤ 1`,
`∫ (Re Tr(v A))² ∂ν ≤ √(Z2JensHi (5 β / 6) / 12) * ‖A‖_F²`. -/
theorem su3_five_staple_re_trace_sq_le {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 5) (S : ι → G3) (A : M3) :
    let M : M3 := ∑ i, w i • su3Mat (S i)
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    let ν : Measure G3 := su3Haar.tilted h
    (∫ v, ((su3Mat v * A).trace.re) ^ 2 ∂ν) ≤ Real.sqrt (Z2JensHi ((5 / 6 : ℝ) * β) / 12) * ‖A‖ ^ 2 := by
  intro M h ν
  have ch : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have cA2 : Continuous (fun v : G3 => ((su3Mat v * A).trace.re) ^ 2) :=
    (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)).pow 2
  have ceh : Continuous (fun v : G3 => Real.exp (h v)) := Real.continuous_exp.comp ch
  let w' : ι → ℝ := fun i => (6 / 5 : ℝ) * w i
  have hw' : ∀ i, 0 ≤ w' i := fun i => mul_nonneg (by norm_num) (hw i)
  have hsum' : ∑ i, w' i ≤ 6 := by dsimp [w']; rw [← Finset.mul_sum]; linarith
  have hβ5 : 0 < (5 / 6 : ℝ) * β := by positivity
  have hM_eq : (fun v : G3 => ((5 / 6 : ℝ) * β / 3) * (su3Mat v * ∑ i, w' i • su3Mat (S i)).trace.re) = h := by
    funext v; dsimp only [h, M, w']
    have hsm : (∑ i, ((6 / 5 : ℝ) * w i) • su3Mat (S i)) = (6 / 5 : ℝ) • ∑ i, w i • su3Mat (S i) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [mul_smul]
    rw [hsm, Matrix.mul_smul, b_real_smul_trace_re]; ring
  have hbd := su3_staple_Z1_Z2_Eh_bounds hβ5 (by linarith) w' hw' hsum' S
  rcases hbd with ⟨_, _, _, hZ1_ge1, _, _, _, hZ2_le, _⟩
  rw [hM_eq] at hZ1_ge1 hZ2_le
  rw [b_integral_tilted_eq ch]
  have hnum_nn : 0 ≤ ∫ v, Real.exp (h v) * ((su3Mat v * A).trace.re) ^ 2 ∂su3Haar :=
    integral_nonneg fun v => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  refine (div_le_self hnum_nn hZ1_ge1).trans ?_
  have hcs : |∫ v, Real.exp (h v) * ((su3Mat v * A).trace.re) ^ 2 ∂su3Haar| ≤
      Real.sqrt (∫ v, (Real.exp (h v)) ^ 2 ∂su3Haar) * Real.sqrt (∫ v, (((su3Mat v * A).trace.re) ^ 2) ^ 2 ∂su3Haar) :=
    b_abs_int_mul_le_sqrt su3Haar ceh cA2
  rw [abs_of_nonneg hnum_nn] at hcs
  have hexp2 : (∫ v, (Real.exp (h v)) ^ 2 ∂su3Haar) = ∫ v, Real.exp (2 * h v) ∂su3Haar :=
    integral_congr_ae (.of_forall fun v => by dsimp only; rw [sq, ← Real.exp_add, ← two_mul])
  have hpow4 : (∫ v, (((su3Mat v * A).trace.re) ^ 2) ^ 2 ∂su3Haar) =
      ∫ v, ((su3Mat v * A).trace.re) ^ 4 ∂su3Haar :=
    integral_congr_ae (.of_forall fun v => by ring)
  rw [hexp2, hpow4] at hcs
  have hs1 : Real.sqrt (∫ v, Real.exp (2 * h v) ∂su3Haar) ≤ Real.sqrt (Z2JensHi ((5 / 6 : ℝ) * β)) :=
    Real.sqrt_le_sqrt hZ2_le
  have hs2 : Real.sqrt (∫ v, ((su3Mat v * A).trace.re) ^ 4 ∂su3Haar) ≤ Real.sqrt ((1 / 12 : ℝ) * ‖A‖ ^ 4) :=
    Real.sqrt_le_sqrt (su3_haar_re_trace_fourth_le A)
  have hs2_eq : Real.sqrt ((1 / 12 : ℝ) * ‖A‖ ^ 4) = Real.sqrt (1 / 12 : ℝ) * ‖A‖ ^ 2 := by
    rw [Real.sqrt_mul (by norm_num), show ‖A‖ ^ 4 = (‖A‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hZ2p : 0 ≤ Z2JensHi ((5 / 6 : ℝ) * β) := (Z2JensHi_ge_one hβ5).trans' zero_le_one
  calc ∫ v, Real.exp (h v) * ((su3Mat v * A).trace.re) ^ 2 ∂su3Haar
      ≤ Real.sqrt (∫ v, Real.exp (2 * h v) ∂su3Haar) * Real.sqrt (∫ v, ((su3Mat v * A).trace.re) ^ 4 ∂su3Haar) := hcs
    _ ≤ Real.sqrt (Z2JensHi ((5 / 6 : ℝ) * β)) * (Real.sqrt (1 / 12 : ℝ) * ‖A‖ ^ 2) := by
          rw [← hs2_eq]; exact mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Z2JensHi ((5 / 6 : ℝ) * β) / 12) * ‖A‖ ^ 2 := by
          rw [← mul_assoc, ← Real.sqrt_mul hZ2p, mul_one_div]

/-- Entrywise real/imaginary expectation matrix `su3MeanMat ν` of `su3Mat v` under `ν`. -/
def su3MeanMat (ν : Measure G3) : M3 :=
  Matrix.of fun i j => ⟨∫ v : G3, (su3Mat v i j).re ∂ν, ∫ v : G3, (su3Mat v i j).im ∂ν⟩

private lemma su3MeanMat_re_trace_mul {ν : Measure G3} [IsFiniteMeasure ν] (A : M3) :
    (su3MeanMat ν * A).trace.re = ∫ v : G3, (su3Mat v * A).trace.re ∂ν := by
  have hent (i j : Fin 3) : Continuous (fun v : G3 => su3Mat v i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp su3Mat_continuous)
  have hpt (v : G3) : (su3Mat v * A).trace.re =
      ∑ i : Fin 3, ∑ j : Fin 3, ((su3Mat v i j).re * (A j i).re - (su3Mat v i j).im * (A j i).im) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, Complex.mul_re]
  simp_rw [hpt]
  have hi_outer (i : Fin 3) : Integrable (fun v : G3 =>
      ∑ j : Fin 3, ((su3Mat v i j).re * (A j i).re - (su3Mat v i j).im * (A j i).im)) ν :=
    b_cont_int_of ν (continuous_finsetSum _ fun j _ =>
      ((Complex.continuous_re.comp (hent i j)).mul continuous_const).sub
        ((Complex.continuous_im.comp (hent i j)).mul continuous_const))
  rw [integral_finsetSum Finset.univ fun i _ => hi_outer i]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, Complex.mul_re, su3MeanMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi_re (j : Fin 3) : Integrable (fun v : G3 => (su3Mat v i j).re * (A j i).re) ν :=
    b_cont_int_of ν ((Complex.continuous_re.comp (hent i j)).mul continuous_const)
  have hi_im (j : Fin 3) : Integrable (fun v : G3 => (su3Mat v i j).im * (A j i).im) ν :=
    b_cont_int_of ν ((Complex.continuous_im.comp (hent i j)).mul continuous_const)
  have hi_sub (j : Fin 3) : Integrable (fun v : G3 => (su3Mat v i j).re * (A j i).re - (su3Mat v i j).im * (A j i).im) ν :=
    (hi_re j).sub (hi_im j)
  rw [integral_finsetSum Finset.univ fun j _ => hi_sub j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sub (hi_re j) (hi_im j), integral_mul_const, integral_mul_const]

/-- Exact Casimir-IBP first-moment identity for any linear trace under `ν = su3Haar.tilted h`:
`∫ Re Tr(v A) ∂ν = (β / 18) Re Tr(M^* A) + (β / 8) ∫ G0c(A, M, v) ∂ν`. -/
theorem su3_casimir_mean_trace_eq {β : ℝ} (M A : M3) :
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    let ν : Measure G3 := su3Haar.tilted h
    (∫ v, (su3Mat v * A).trace.re ∂ν) =
      (β / 18 : ℝ) * (star M * A).trace.re + (β / 8 : ℝ) * (∫ v, G0c A M v ∂ν) := by
  intro h ν
  have ch : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have hZpos : 0 < ∫ v, Real.exp (h v) ∂su3Haar := b_integral_exp_pos ch
  have hibp (a : Fin 8) :
      ∫ v : G3, (((gellMannE a * (gellMannE a * su3Mat v) * A).trace.re) +
          (gellMannE a * su3Mat v * A).trace.re * ((β / 3) * (gellMannE a * su3Mat v * M).trace.re)) *
          Real.exp (h v) ∂su3Haar = 0 := by
    let F : G3 → ℝ := fun v => (gellMannE a * su3Mat v * A).trace.re * Real.exp (h v)
    let F' : G3 → ℝ := fun v =>
      ((gellMannE a * (gellMannE a * su3Mat v) * A).trace.re +
        (gellMannE a * su3Mat v * A).trace.re * ((β / 3) * (gellMannE a * su3Mat v * M).trace.re)) *
        Real.exp (h v)
    have hE := gellMannE_mem_su3 a
    have cF : Continuous F :=
      (Complex.continuous_re.comp (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace)).mul
        (Real.continuous_exp.comp ch)
    have cF' : Continuous F' :=
      ((Complex.continuous_re.comp
          (((continuous_const.mul (continuous_const.mul su3Mat_continuous)).mul continuous_const).matrix_trace)).add
        ((Complex.continuous_re.comp (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace)).mul
          (continuous_const.mul (Complex.continuous_re.comp
            (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace))))).mul
        (Real.continuous_exp.comp ch)
    have hderiv (v : G3) (t : ℝ) : HasDerivAt (fun s => F (su3Exp (gellMannE a) hE s * v))
        (F' (su3Exp (gellMannE a) hE t * v)) t := by
      have hd_mat := b_hasDerivAt_su3Mat_left (gellMannE a) hE v t
      have hd1 : HasDerivAt (fun s => (gellMannE a * su3Mat (su3Exp (gellMannE a) hE s * v) * A).trace.re)
          (gellMannE a * (gellMannE a * su3Mat (su3Exp (gellMannE a) hE t * v)) * A).trace.re t :=
        b_hasDerivAt_re (b_hasDerivAt_trace ((hd_mat.const_mul (gellMannE a)).mul_const A))
      have hdh : HasDerivAt (fun s => h (su3Exp (gellMannE a) hE s * v))
          ((β / 3) * (gellMannE a * su3Mat (su3Exp (gellMannE a) hE t * v) * M).trace.re) t :=
        (b_hasDerivAt_re (b_hasDerivAt_trace (hd_mat.mul_const M))).const_mul (β / 3)
      have hprod := hd1.mul (hdh.exp)
      refine hprod.congr_deriv ?_; dsimp only [F']; ring
    exact su3_haar_ibp (gellMannE a) hE cF cF' hderiv
  have hsum0 : (∑ a : Fin 8, ∫ v : G3,
      (((gellMannE a * (gellMannE a * su3Mat v) * A).trace.re) +
        (gellMannE a * su3Mat v * A).trace.re * ((β / 3) * (gellMannE a * su3Mat v * M).trace.re)) *
        Real.exp (h v) ∂su3Haar) = 0 :=
    Finset.sum_eq_zero fun a _ => hibp a
  have hi_ibp (a : Fin 8) : Integrable (fun v : G3 =>
      (((gellMannE a * (gellMannE a * su3Mat v) * A).trace.re) +
        (gellMannE a * su3Mat v * A).trace.re * ((β / 3) * (gellMannE a * su3Mat v * M).trace.re)) *
        Real.exp (h v)) su3Haar :=
    b_cont_int (((Complex.continuous_re.comp
      (((continuous_const.mul (continuous_const.mul su3Mat_continuous)).mul continuous_const).matrix_trace)).add
    ((Complex.continuous_re.comp (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace)).mul
      (continuous_const.mul (Complex.continuous_re.comp
        (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace))))).mul
    (Real.continuous_exp.comp ch))
  rw [← integral_finsetSum Finset.univ fun a _ => hi_ibp a] at hsum0
  have hpt (v : G3) :
      (∑ a : Fin 8, (((gellMannE a * (gellMannE a * su3Mat v) * A).trace.re) +
        (gellMannE a * su3Mat v * A).trace.re * ((β / 3) * (gellMannE a * su3Mat v * M).trace.re)) *
        Real.exp (h v)) =
      (-(8 / 3 : ℝ) * (su3Mat v * A).trace.re +
        (β / 3) * ((4 / 9 : ℝ) * (star M * A).trace.re + G0c A M v)) * Real.exp (h v) := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib]
    congr 1
    have hcas : (∑ a : Fin 8, (gellMannE a * (gellMannE a * su3Mat v) * A).trace.re) =
        -(8 / 3 : ℝ) * (su3Mat v * A).trace.re := by
      have h1 : (∑ a : Fin 8, (gellMannE a * (gellMannE a * su3Mat v) * A).trace.re) =
          (((∑ a : Fin 8, gellMannE a * gellMannE a) * (su3Mat v * A)).trace).re := by
        rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => by simp only [Matrix.mul_assoc]
      rw [h1, gellMannE_casimir]
      simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_neg, Complex.neg_re,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
      norm_num
    have hgr : (∑ a : Fin 8, (gellMannE a * su3Mat v * A).trace.re * ((β / 3) * (gellMannE a * su3Mat v * M).trace.re)) =
        (β / 3) * ((4 / 9 : ℝ) * (star M * A).trace.re + G0c A M v) := by
      have hpull : (∑ a : Fin 8, (gellMannE a * su3Mat v * A).trace.re * ((β / 3) * (gellMannE a * su3Mat v * M).trace.re)) =
          (β / 3) * ∑ a : Fin 8, (gellMannE a * su3Mat v * A).trace.re * (gellMannE a * su3Mat v * M).trace.re := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hpull, gellMannE_grad_trace_inner]
    rw [hcas, hgr]
  simp_rw [hpt] at hsum0
  rw [b_integral_tilted_eq ch, b_integral_tilted_eq ch]
  have hsplit : (∫ v : G3, (-(8 / 3 : ℝ) * (su3Mat v * A).trace.re +
      (β / 3) * ((4 / 9 : ℝ) * (star M * A).trace.re + G0c A M v)) * Real.exp (h v) ∂su3Haar) =
      -(8 / 3 : ℝ) * (∫ v, Real.exp (h v) * (su3Mat v * A).trace.re ∂su3Haar) +
      (β / 3) * (4 / 9 : ℝ) * (star M * A).trace.re * (∫ v, Real.exp (h v) ∂su3Haar) +
      (β / 3) * (∫ v, Real.exp (h v) * G0c A M v ∂su3Haar) := by
    have hpt2 (v : G3) : (-(8 / 3 : ℝ) * (su3Mat v * A).trace.re +
        (β / 3) * ((4 / 9 : ℝ) * (star M * A).trace.re + G0c A M v)) * Real.exp (h v) =
        (-(8 / 3 : ℝ) * (Real.exp (h v) * (su3Mat v * A).trace.re) +
          ((β / 3) * (4 / 9 : ℝ) * (star M * A).trace.re) * Real.exp (h v)) +
        (β / 3) * (Real.exp (h v) * G0c A M v) := by ring
    simp_rw [hpt2]
    have i1 : Integrable (fun v : G3 => -(8 / 3 : ℝ) * (Real.exp (h v) * (su3Mat v * A).trace.re)) su3Haar :=
      b_cont_int (continuous_const.mul ((Real.continuous_exp.comp ch).mul
        (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))))
    have i2 : Integrable (fun v : G3 => ((β / 3) * (4 / 9 : ℝ) * (star M * A).trace.re) * Real.exp (h v)) su3Haar :=
      b_cont_int (continuous_const.mul (Real.continuous_exp.comp ch))
    have i12 : Integrable (fun v : G3 => -(8 / 3 : ℝ) * (Real.exp (h v) * (su3Mat v * A).trace.re) +
        ((β / 3) * (4 / 9 : ℝ) * (star M * A).trace.re) * Real.exp (h v)) su3Haar := i1.add i2
    have i3 : Integrable (fun v : G3 => (β / 3) * (Real.exp (h v) * G0c A M v)) su3Haar :=
      b_cont_int (continuous_const.mul ((Real.continuous_exp.comp ch).mul (G0c_continuous A M)))
    rw [integral_add i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hsplit] at hsum0
  field_simp [hZpos.ne']
  linarith

/-- Explicit Casimir operator-norm upper bound `blockDSMeanOp β` on `E_{ν₅}[U]` for any 5-staple
measure at `0 < β ≤ 1`. -/
def blockDSMeanOp (β : ℝ) : ℝ :=
  (5 / 18 : ℝ) * β + (β / 8 : ℝ) * (5 * Real.sqrt (11 / 108 : ℝ)) * Real.sqrt (Z2JensHi ((5 / 6 : ℝ) * β) - 1)

lemma blockDSMeanOp_nonneg {β : ℝ} (hβ : 0 < β) : 0 ≤ blockDSMeanOp β := by
  unfold blockDSMeanOp; positivity

/-- **Casimir Operator-Norm Bound (`‖E_{ν₅}[U]‖_op ≤ blockDSMeanOp β`):**
For every 5-staple measure `ν` (`∑ w_i ≤ 5`) at `0 < β ≤ 1` and every `x, y : Fin 3 → ℂ`:
`‖∑ i j, conj (x i) * su3MeanMat ν i j * y j‖ ≤ blockDSMeanOp β * √(∑ |x i|²) * √(∑ |y j|²)`. -/
theorem su3_casimir_mean_op_bound {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 5) (S : ι → G3)
    (x y : Fin 3 → ℂ) :
    let M : M3 := ∑ i, w i • su3Mat (S i)
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    let ν : Measure G3 := su3Haar.tilted h
    ‖∑ i : Fin 3, ∑ j : Fin 3, conj (x i) * su3MeanMat ν i j * y j‖ ≤
      blockDSMeanOp β * Real.sqrt (∑ i : Fin 3, ‖x i‖ ^ 2) * Real.sqrt (∑ j : Fin 3, ‖y j‖ ^ 2) := by
  intro M h ν
  have ch : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (b_cont_int (Real.continuous_exp.comp ch))
  set nx := Real.sqrt (∑ i : Fin 3, ‖x i‖ ^ 2)
  set ny := Real.sqrt (∑ j : Fin 3, ‖y j‖ ^ 2)
  have hnx_nn : 0 ≤ nx := Real.sqrt_nonneg _
  have hny_nn : 0 ≤ ny := Real.sqrt_nonneg _
  have hsx_nn : 0 ≤ ∑ i : Fin 3, ‖x i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsy_nn : 0 ≤ ∑ j : Fin 3, ‖y j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hx0 : nx = 0
  · have hxi : ∀ i : Fin 3, x i = 0 := fun i => by
      have h0 : ∑ k : Fin 3, ‖x k‖ ^ 2 = 0 := by nlinarith [Real.sq_sqrt hsx_nn, hx0]
      have hle : ‖x i‖ ^ 2 ≤ 0 := h0 ▸ Finset.single_le_sum (fun k _ => sq_nonneg ‖x k‖) (Finset.mem_univ i)
      exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x i‖, norm_nonneg (x i)])
    simp [hxi, hx0]
  by_cases hy0 : ny = 0
  · have hyj : ∀ j : Fin 3, y j = 0 := fun j => by
      have h0 : ∑ k : Fin 3, ‖y k‖ ^ 2 = 0 := by nlinarith [Real.sq_sqrt hsy_nn, hy0]
      have hle : ‖y j‖ ^ 2 ≤ 0 := h0 ▸ Finset.single_le_sum (fun k _ => sq_nonneg ‖y k‖) (Finset.mem_univ j)
      exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖y j‖, norm_nonneg (y j)])
    simp [hyj, hy0]
  have hnx_pos : 0 < nx := lt_of_le_of_ne hnx_nn (Ne.symm hx0)
  have hny_pos : 0 < ny := lt_of_le_of_ne hny_nn (Ne.symm hy0)
  set z : ℂ := ∑ i : Fin 3, ∑ j : Fin 3, conj (x i) * su3MeanMat ν i j * y j
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero]; exact mul_nonneg (mul_nonneg (blockDSMeanOp_nonneg hβ) hnx_nn) hny_nn
  let ph : ℂ := conj z / (‖z‖ : ℂ)
  have hph_norm : ‖ph‖ = 1 := by
    dsimp [ph]; rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz0)
  let A : M3 := Matrix.of fun j i => (ph * (y j / (ny : ℂ))) * conj (x i / (nx : ℂ))
  have hA_norm_sq : ‖A‖ ^ 2 = 1 := by
    rw [b_frob_norm_sq_sum]
    have hpt (j i : Fin 3) : ‖A j i‖ ^ 2 = (‖y j‖ ^ 2 / ny ^ 2) * (‖x i‖ ^ 2 / nx ^ 2) := by
      simp only [A, Matrix.of_apply, norm_mul, hph_norm, one_mul, norm_div, Complex.norm_conj,
        Complex.norm_real, Real.norm_of_nonneg hnx_nn, Real.norm_of_nonneg hny_nn, mul_pow, div_pow]
    have hnx_sq : nx ^ 2 = ∑ i : Fin 3, ‖x i‖ ^ 2 := Real.sq_sqrt hsx_nn
    have hny_sq : ny ^ 2 = ∑ j : Fin 3, ‖y j‖ ^ 2 := Real.sq_sqrt hsy_nn
    have hsx_ne : (∑ i : Fin 3, ‖x i‖ ^ 2) ≠ 0 := by nlinarith [hnx_pos, hnx_sq]
    have hsy_ne : (∑ j : Fin 3, ‖y j‖ ^ 2) ≠ 0 := by nlinarith [hny_pos, hny_sq]
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div,
      hnx_sq, hny_sq, div_self hsx_ne, div_self hsy_ne, mul_one]
  have hA_norm : ‖A‖ = 1 := by nlinarith [norm_nonneg A, hA_norm_sq]
  have htr_E : (su3MeanMat ν * A).trace.re = ‖z‖ / (nx * ny) := by
    have htrC : (su3MeanMat ν * A).trace = ((‖z‖ / (nx * ny) : ℝ) : ℂ) := by
      have h1 : (su3MeanMat ν * A).trace = (ph / ((nx : ℂ) * (ny : ℂ))) * z := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, A, Matrix.of_apply, z,
          Finset.mul_sum, map_div₀, Complex.conj_ofReal]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      have hphz : ph * z = (‖z‖ : ℂ) := by
        dsimp [ph]
        rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))]
      push_cast; rw [div_mul_eq_mul_div, hphz]
    rw [htrC, Complex.ofReal_re]
  have hcas := su3_casimir_mean_trace_eq (β := β) M A
  dsimp only at hcas
  change (∫ v, (su3Mat v * A).trace.re ∂ν) = (β / 18 : ℝ) * (star M * A).trace.re + (β / 8 : ℝ) * (∫ v, G0c A M v ∂ν) at hcas
  rw [← su3MeanMat_re_trace_mul A, htr_E] at hcas
  have hlin_bd : |(star M * A).trace.re| ≤ 5 := by
    have hrew : (star M * A).trace = ∑ k : ι, (w k : ℂ) * (star (su3Mat (S k)) * A).trace := by
      dsimp only [M]; rw [star_sum, Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun k _ => by
        have hsm : star (w k • su3Mat (S k)) = (w k : ℂ) • star (su3Mat (S k)) := by
          ext i j; simp [Matrix.star_apply, Complex.real_smul]
        rw [hsm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hrew, Complex.re_sum]
    have hstep (k : ι) : |((w k : ℂ) * (star (su3Mat (S k)) * A).trace).re| ≤ w k := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_mul,
        abs_of_nonneg (hw k)]
      have htrS : ‖(star (su3Mat (S k)) * A).trace‖ ≤ 1 := by
        let u : Fin 3 → ℂ := fun j => ∑ i : Fin 3, su3Mat (S k) j i * (x i / (nx : ℂ))
        let v : Fin 3 → ℂ := fun j => ph * (y j / (ny : ℂ))
        have htr_uv : (star (su3Mat (S k)) * A).trace = ∑ j : Fin 3, conj (u j) * v j := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, A, Matrix.of_apply,
            u, v, map_sum, map_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
            simp only [Complex.star_def]; ring
        rw [htr_uv]
        have hu_norm : ∑ j : Fin 3, ‖u j‖ ^ 2 = 1 := by
          have hC : (∑ j : Fin 3, conj (u j) * u j) = 1 := by
            have h1 : (∑ j : Fin 3, conj (u j) * u j) =
                ∑ a : Fin 3, ∑ b : Fin 3, conj (x a / (nx : ℂ)) * ((star (su3Mat (S k)) * su3Mat (S k)) a b) * (x b / (nx : ℂ)) := by
              simp only [u, map_sum, map_mul, Matrix.mul_apply, Matrix.star_apply, Complex.star_def,
                Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              conv_rhs => rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by
                simp only [map_div₀, Complex.conj_ofReal]; ring
            rw [h1, b_su3Mat_star_mul]
            simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            have hpt (a : Fin 3) : conj (x a / (nx : ℂ)) * (x a / (nx : ℂ)) = ((‖x a‖ ^ 2 / nx ^ 2 : ℝ) : ℂ) := by
              rw [Complex.conj_mul', norm_div, Complex.norm_real, Real.norm_of_nonneg hnx_nn, ← Complex.ofReal_pow, div_pow]
            have hnx_sq : nx ^ 2 = ∑ i : Fin 3, ‖x i‖ ^ 2 := Real.sq_sqrt hsx_nn
            have hsx_ne : (∑ i : Fin 3, ‖x i‖ ^ 2) ≠ 0 := by nlinarith [hnx_pos, hnx_sq]
            simp_rw [hpt, ← Complex.ofReal_sum, ← Finset.sum_div, hnx_sq,
              div_self hsx_ne, Complex.ofReal_one]
          have hre := congrArg Complex.re hC
          simp only [Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
          exact hre
        have hv_norm : ∑ j : Fin 3, ‖v j‖ ^ 2 = 1 := by
          have hpt (j : Fin 3) : ‖v j‖ ^ 2 = ‖y j‖ ^ 2 / ny ^ 2 := by
            simp only [v, norm_mul, hph_norm, one_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hny_nn, div_pow]
          have hny_sq : ny ^ 2 = ∑ j : Fin 3, ‖y j‖ ^ 2 := Real.sq_sqrt hsy_nn
          have hsy_ne : (∑ j : Fin 3, ‖y j‖ ^ 2) ≠ 0 := by nlinarith [hny_pos, hny_sq]
          simp_rw [hpt, ← Finset.sum_div, hny_sq, div_self hsy_ne]
        calc ‖∑ j : Fin 3, conj (u j) * v j‖
            ≤ ∑ j : Fin 3, ‖conj (u j) * v j‖ := norm_sum_le _ _
          _ = ∑ j : Fin 3, ‖u j‖ * ‖v j‖ := Finset.sum_congr rfl fun j _ => by rw [norm_mul, Complex.norm_conj]
          _ ≤ ∑ j : Fin 3, (‖u j‖ ^ 2 + ‖v j‖ ^ 2) / 2 := Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (‖u j‖ - ‖v j‖)]
          _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, hu_norm, hv_norm]; norm_num
      have hre_le := (Complex.abs_re_le_norm _).trans htrS
      nlinarith [hw k]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hstep k).trans hsum)
  have hM_norm : ‖M‖ ≤ 5 * Real.sqrt 3 := by
    calc ‖M‖ ≤ ∑ k : ι, ‖w k • su3Mat (S k)‖ := norm_sum_le _ _
      _ = ∑ k : ι, w k * Real.sqrt 3 := Finset.sum_congr rfl fun k _ => by
            rw [norm_smul, Real.norm_of_nonneg (hw k), b_su3Mat_norm]
      _ = (∑ k : ι, w k) * Real.sqrt 3 := (Finset.sum_mul ..).symm
      _ ≤ 5 * Real.sqrt 3 := mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg _)
  let w' : ι → ℝ := fun i => (6 / 5 : ℝ) * w i
  have hM_eq : (fun v : G3 => ((5 / 6 : ℝ) * β / 3) * (su3Mat v * ∑ i, w' i • su3Mat (S i)).trace.re) = h := by
    funext v; dsimp only [h, M, w']
    have hsm : (∑ i, ((6 / 5 : ℝ) * w i) • su3Mat (S i)) = (6 / 5 : ℝ) • ∑ i, w i • su3Mat (S i) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [mul_smul]
    rw [hsm, Matrix.mul_smul, b_real_smul_trace_re]; ring
  have hbd := su3_staple_Z1_Z2_Eh_bounds (show 0 < (5 / 6 : ℝ) * β by positivity)
    (show (5 / 6 : ℝ) * β ≤ 1 by linarith) w' (fun i => mul_nonneg (by norm_num) (hw i))
    (by dsimp [w']; rw [← Finset.mul_sum]; linarith) S
  rcases hbd with ⟨_, _, _, hZ1_ge1, _, _, _, hZ2_le, _⟩
  rw [hM_eq] at hZ1_ge1 hZ2_le
  set Z1 : ℝ := ∫ v, Real.exp (h v) ∂su3Haar
  set Z2 : ℝ := ∫ v, Real.exp (2 * h v) ∂su3Haar
  have hZ1_pos : 0 < Z1 := lt_of_lt_of_le zero_lt_one hZ1_ge1
  have hG0c_bd : |∫ v, G0c A M v ∂ν| ≤ (5 * Real.sqrt (11 / 108 : ℝ)) * Real.sqrt (Z2JensHi ((5 / 6 : ℝ) * β) - 1) := by
    have hcent : (∫ v, G0c A M v ∂ν) = ∫ v, G0c A M v * (Real.exp (h v) / Z1 - 1) ∂su3Haar := by
      rw [b_integral_tilted_eq ch]
      have hpt (v : G3) : G0c A M v * (Real.exp (h v) / Z1 - 1) =
          (Real.exp (h v) * G0c A M v) / Z1 - G0c A M v := by ring
      simp_rw [hpt]
      have i1 : Integrable (fun v => Real.exp (h v) * G0c A M v / Z1) su3Haar :=
        b_cont_int (((Real.continuous_exp.comp ch).mul (G0c_continuous A M)).div_const Z1)
      have i2 : Integrable (fun v => G0c A M v) su3Haar := b_cont_int (G0c_continuous A M)
      rw [integral_sub i1 i2, integral_div, su3_haar_G0c_zero, sub_zero]
    rw [hcent]
    have hcs := b_abs_int_mul_le_sqrt su3Haar (f := G0c A M) (g := fun v => Real.exp (h v) / Z1 - 1)
      (G0c_continuous A M) (((Real.continuous_exp.comp ch).div_const Z1).sub continuous_const)
    have hvar : (∫ v, (Real.exp (h v) / Z1 - 1) ^ 2 ∂su3Haar) = Z2 / Z1 ^ 2 - 1 := by
      have hpt (v : G3) : (Real.exp (h v) / Z1 - 1) ^ 2 =
          Real.exp (2 * h v) / Z1 ^ 2 - 2 * (Real.exp (h v) / Z1) + 1 := by
        rw [sub_sq, div_pow, sq (Real.exp (h v)), ← Real.exp_add, ← two_mul]; ring
      simp_rw [hpt]
      have i1 : Integrable (fun v => Real.exp (2 * h v) / Z1 ^ 2) su3Haar :=
        b_cont_int ((Real.continuous_exp.comp (continuous_const.mul ch)).div_const _)
      have i2 : Integrable (fun v => 2 * (Real.exp (h v) / Z1)) su3Haar :=
        b_cont_int (continuous_const.mul ((Real.continuous_exp.comp ch).div_const _))
      have i12 : Integrable (fun v => Real.exp (2 * h v) / Z1 ^ 2 - 2 * (Real.exp (h v) / Z1)) su3Haar := i1.sub i2
      have i3 : Integrable (fun _ : G3 => (1 : ℝ)) su3Haar := integrable_const _
      rw [integral_add i12 i3, integral_sub i1 i2,
        integral_div, integral_const_mul, integral_div, integral_const, probReal_univ, one_smul]
      change Z2 / Z1 ^ 2 - 2 * (Z1 / Z1) + 1 = Z2 / Z1 ^ 2 - 1
      rw [div_self hZ1_pos.ne']; ring
    have hvar_le : Z2 / Z1 ^ 2 - 1 ≤ Z2JensHi ((5 / 6 : ℝ) * β) - 1 := by
      have h1 : Z2 / Z1 ^ 2 ≤ Z2 := div_le_self (integral_nonneg fun _ => (Real.exp_pos _).le) (by nlinarith)
      linarith
    have hg2 := su3_haar_G0c_sq_le A M
    rw [hA_norm, one_pow, mul_one] at hg2
    have hg2' : Real.sqrt (∫ v, (G0c A M v) ^ 2 ∂su3Haar) ≤ 5 * Real.sqrt (11 / 108 : ℝ) := by
      have hle : (∫ v, (G0c A M v) ^ 2 ∂su3Haar) ≤ (5 * Real.sqrt (11 / 108 : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have hM2 : ‖M‖ ^ 2 ≤ 75 := by
          have := pow_le_pow_left₀ (norm_nonneg M) hM_norm 2
          rw [mul_pow, Real.sq_sqrt (by norm_num)] at this; linarith
        nlinarith [hg2]
      exact b_sqrt_le_of_sq (by positivity) hle
    rw [hvar] at hcs
    exact hcs.trans (mul_le_mul hg2' (Real.sqrt_le_sqrt hvar_le) (Real.sqrt_nonneg _) (by positivity))
  have htot : ‖z‖ / (nx * ny) ≤ blockDSMeanOp β := by
    have h1 : ‖z‖ / (nx * ny) ≤ (β / 18 : ℝ) * |(star M * A).trace.re| + (β / 8 : ℝ) * |∫ v, G0c A M v ∂ν| := by
      rw [hcas]
      exact (le_abs_self _).trans ((abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul, abs_of_nonneg (by positivity)])
        (by rw [abs_mul, abs_of_nonneg (by positivity)])))
    unfold blockDSMeanOp
    nlinarith [h1, hlin_bd, hG0c_bd]
  have hxy : 0 < nx * ny := mul_pos hnx_pos hny_pos
  have hfin := (div_le_iff₀ hxy).mp htot
  linarith

/-- Matrix-product trace corollary: if three matrices `E₁, E₂, E₃` each satisfy the operator-norm
bound `≤ s` (`s ≥ 0`), then for every `v : G3`, `|(su3Mat v * E₁ * E₂ * E₃).trace.re| ≤ 3 * s ^ 3`. -/
theorem su3_three_op_trace_bound {s : ℝ} (hs : 0 ≤ s) (E₁ E₂ E₃ : M3)
    (h1 : ∀ x y : Fin 3 → ℂ, ‖∑ i, ∑ j, conj (x i) * E₁ i j * y j‖ ≤
      s * Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ j, ‖y j‖ ^ 2))
    (h2 : ∀ x y : Fin 3 → ℂ, ‖∑ i, ∑ j, conj (x i) * E₂ i j * y j‖ ≤
      s * Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ j, ‖y j‖ ^ 2))
    (h3 : ∀ x y : Fin 3 → ℂ, ‖∑ i, ∑ j, conj (x i) * E₃ i j * y j‖ ≤
      s * Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ j, ‖y j‖ ^ 2))
    (v : G3) :
    |(su3Mat v * E₁ * E₂ * E₃).trace.re| ≤ 3 * s ^ 3 := by
  have hvec (E : M3) (hE : ∀ x y : Fin 3 → ℂ, ‖∑ i, ∑ j, conj (x i) * E i j * y j‖ ≤
      s * Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ j, ‖y j‖ ^ 2)) (w : Fin 3 → ℂ) :
      Real.sqrt (∑ i : Fin 3, ‖∑ j : Fin 3, E i j * w j‖ ^ 2) ≤ s * Real.sqrt (∑ j : Fin 3, ‖w j‖ ^ 2) := by
    let u : Fin 3 → ℂ := fun i => ∑ j : Fin 3, E i j * w j
    have hu_nn : 0 ≤ ∑ i : Fin 3, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hu0 : ∑ i : Fin 3, ‖u i‖ ^ 2 = 0
    · rw [hu0, Real.sqrt_zero]; exact mul_nonneg hs (Real.sqrt_nonneg _)
    have hu_pos : 0 < Real.sqrt (∑ i : Fin 3, ‖u i‖ ^ 2) := Real.sqrt_pos.mpr (lt_of_le_of_ne hu_nn (Ne.symm hu0))
    have hEq : ∑ i : Fin 3, ∑ j : Fin 3, conj (u i) * E i j * w j = ((∑ i : Fin 3, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
      have h1' : (∑ i : Fin 3, ∑ j : Fin 3, conj (u i) * E i j * w j) = ∑ i : Fin 3, conj (u i) * u i :=
        Finset.sum_congr rfl fun i _ => by simp only [u, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1']; simp only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_sum]
    have hbd := hE u w
    rw [hEq, Complex.norm_real, Real.norm_of_nonneg hu_nn] at hbd
    have hsq : ∑ i : Fin 3, ‖u i‖ ^ 2 = Real.sqrt (∑ i : Fin 3, ‖u i‖ ^ 2) * Real.sqrt (∑ i : Fin 3, ‖u i‖ ^ 2) :=
      (Real.mul_self_sqrt hu_nn).symm
    have hbd' : Real.sqrt (∑ i : Fin 3, ‖u i‖ ^ 2) * Real.sqrt (∑ i : Fin 3, ‖u i‖ ^ 2) ≤
        (s * Real.sqrt (∑ j : Fin 3, ‖w j‖ ^ 2)) * Real.sqrt (∑ i : Fin 3, ‖u i‖ ^ 2) := by
      linarith [hbd, hsq]
    exact le_of_mul_le_mul_right hbd' hu_pos
  have htr : (su3Mat v * E₁ * E₂ * E₃).trace =
      ∑ k : Fin 3, ∑ i : Fin 3, conj (star (su3Mat v) i k) *
        (∑ j : Fin 3, E₁ i j * (∑ l : Fin 3, E₂ j l * E₃ l k)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.star_def,
      starRingEnd_self_apply, Fin.sum_univ_three]
    ring
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [htr]
  refine (norm_sum_le _ _).trans ?_
  have hterm (k : Fin 3) : ‖∑ i : Fin 3, conj (star (su3Mat v) i k) *
      (∑ j : Fin 3, E₁ i j * (∑ l : Fin 3, E₂ j l * E₃ l k))‖ ≤ s ^ 3 := by
    let e_k : Fin 3 → ℂ := fun m => if m = k then 1 else 0
    have hek_norm : Real.sqrt (∑ m : Fin 3, ‖e_k m‖ ^ 2) = 1 := by
      have h1' : (∑ m : Fin 3, ‖e_k m‖ ^ 2) = 1 := by fin_cases k <;> simp [e_k, Fin.sum_univ_three]
      rw [h1', Real.sqrt_one]
    let w3 : Fin 3 → ℂ := fun l => ∑ m : Fin 3, E₃ l m * e_k m
    have hw3_eq (l : Fin 3) : w3 l = E₃ l k := by simp [w3, e_k]
    let w2 : Fin 3 → ℂ := fun j => ∑ l : Fin 3, E₂ j l * w3 l
    have hw2_eq (j : Fin 3) : w2 j = ∑ l : Fin 3, E₂ j l * E₃ l k := by simp [w2, hw3_eq]
    have hnorm_v : Real.sqrt (∑ i : Fin 3, ‖star (su3Mat v) i k‖ ^ 2) = 1 := by
      have hC : (∑ i : Fin 3, conj (star (su3Mat v) i k) * star (su3Mat v) i k) = 1 := by
        have h1' : (∑ i : Fin 3, conj (star (su3Mat v) i k) * star (su3Mat v) i k) =
            (su3Mat v * star (su3Mat v)) k k := by
          simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, starRingEnd_self_apply]
        rw [h1', b_su3Mat_mul_star]; simp
      have hre := congrArg Complex.re hC
      simp only [Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
      rw [hre, Real.sqrt_one]
    have hnw3 : Real.sqrt (∑ l : Fin 3, ‖w3 l‖ ^ 2) ≤ s := by
      have := hvec E₃ h3 e_k; rwa [hek_norm, mul_one] at this
    have hnw2 : Real.sqrt (∑ j : Fin 3, ‖w2 j‖ ^ 2) ≤ s ^ 2 := by
      calc Real.sqrt (∑ j : Fin 3, ‖w2 j‖ ^ 2)
          ≤ s * Real.sqrt (∑ l : Fin 3, ‖w3 l‖ ^ 2) := hvec E₂ h2 w3
        _ ≤ s * s := mul_le_mul_of_nonneg_left hnw3 hs
        _ = s ^ 2 := (sq s).symm
    have hrew : (∑ i : Fin 3, conj (star (su3Mat v) i k) * (∑ j : Fin 3, E₁ i j * (∑ l : Fin 3, E₂ j l * E₃ l k))) =
        ∑ i : Fin 3, ∑ j : Fin 3, conj (star (su3Mat v) i k) * E₁ i j * w2 j := by
      refine Finset.sum_congr rfl fun i _ => by
        simp_rw [← hw2_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    calc ‖∑ i : Fin 3, ∑ j : Fin 3, conj (star (su3Mat v) i k) * E₁ i j * w2 j‖
        ≤ s * Real.sqrt (∑ i : Fin 3, ‖star (su3Mat v) i k‖ ^ 2) * Real.sqrt (∑ j : Fin 3, ‖w2 j‖ ^ 2) :=
            h1 (fun i => star (su3Mat v) i k) w2
      _ ≤ s * 1 * s ^ 2 := by rw [hnorm_v, mul_one]; exact mul_le_mul_of_nonneg_left hnw2 hs
      _ = s ^ 3 := by ring
  calc ∑ k : Fin 3, ‖∑ i : Fin 3, conj (star (su3Mat v) i k) *
        (∑ j : Fin 3, E₁ i j * (∑ l : Fin 3, E₂ j l * E₃ l k))‖
      ≤ ∑ _k : Fin 3, s ^ 3 := Finset.sum_le_sum fun k _ => hterm k
    _ = 3 * s ^ 3 := by simp

/-- Elementary 6th-order upper bound on `∫ (e^{a Re Tr W} - 1 - a Re Tr W)² ∂su3Haar`
valid for all `0 ≤ a ≤ β / 3` (`0 < β ≤ 1 / 2`). -/
def blockDSER2 (β : ℝ) : ℝ :=
  let a := β / 3
  (3 / 16 : ℝ) * a ^ 4 + (5 / 32 : ℝ) * a ^ 5 + (13 / 72 : ℝ) * Real.exp (2 * β) * a ^ 6

lemma blockDSER2_nonneg {β : ℝ} (hβ : 0 < β) : 0 ≤ blockDSER2 β := by
  unfold blockDSER2; dsimp only; positivity

/-- Pointwise 6th-order Taylor upper bound on `(e^x - 1 - x)²` for `-1 / 2 ≤ x ≤ M` (`0 < M`). -/
theorem psi2_le_taylor6 {M x : ℝ} (hM : 0 < M) (hlo : -(1 / 2 : ℝ) ≤ x) (hhi : x ≤ M) :
    (Real.exp x - 1 - x) ^ 2 ≤ (1 / 4 : ℝ) * x ^ 4 + (1 / 6 : ℝ) * x ^ 5 + (4 / 45 : ℝ) * Real.exp (2 * M) * x ^ 6 := by
  let Ψ : ℝ → ℝ := fun t => Real.exp (2 * t) - 2 * Real.exp t - 2 * t * Real.exp t + t ^ 2 + 2 * t + 1
  have hΨ_eq (t : ℝ) : (Real.exp t - 1 - t) ^ 2 = Ψ t := by
    dsimp only [Ψ]; rw [show Real.exp (2 * t) = Real.exp t * Real.exp t by rw [two_mul, Real.exp_add]]; ring
  rw [hΨ_eq]
  let d1 : ℝ → ℝ := fun t => 2 * Real.exp (2 * t) - 4 * Real.exp t - 2 * t * Real.exp t + 2 * t + 2
  let d2 : ℝ → ℝ := fun t => 4 * Real.exp (2 * t) - 6 * Real.exp t - 2 * t * Real.exp t + 2
  let d3 : ℝ → ℝ := fun t => 8 * Real.exp (2 * t) - 8 * Real.exp t - 2 * t * Real.exp t
  let d4 : ℝ → ℝ := fun t => 16 * Real.exp (2 * t) - 10 * Real.exp t - 2 * t * Real.exp t
  let d5 : ℝ → ℝ := fun t => 32 * Real.exp (2 * t) - 12 * Real.exp t - 2 * t * Real.exp t
  let d6 : ℝ → ℝ := fun t => 64 * Real.exp (2 * t) - 14 * Real.exp t - 2 * t * Real.exp t
  let G : ℝ → ℝ := fun s =>
    Ψ (s * x) + (1 - s) * x * d1 (s * x) + ((1 - s) ^ 2 / 2) * x ^ 2 * d2 (s * x) +
      ((1 - s) ^ 3 / 6) * x ^ 3 * d3 (s * x) + ((1 - s) ^ 4 / 24) * x ^ 4 * d4 (s * x) +
      ((1 - s) ^ 5 / 120) * x ^ 5 * d5 (s * x)
  have hG_deriv (s : ℝ) : HasDerivAt G (((1 - s) ^ 5 / 120) * x ^ 6 * d6 (s * x)) s := by
    have hlin : HasDerivAt (fun s => s * x) x s := by simpa using (hasDerivAt_id s).mul_const x
    have he1 : HasDerivAt (fun s => Real.exp (s * x)) (x * Real.exp (s * x)) s := by
      simpa [mul_comm] using hlin.exp
    have he2 : HasDerivAt (fun s => Real.exp (2 * (s * x))) (2 * x * Real.exp (2 * (s * x))) s := by
      simpa [mul_comm, mul_assoc] using (hlin.const_mul (2 : ℝ)).exp
    have hΨ' : HasDerivAt (fun s => Ψ (s * x)) (x * d1 (s * x)) s :=
      ((((((he2.sub (he1.const_mul 2)).sub ((hlin.const_mul 2).mul he1)).add (hlin.pow 2)).add
        (hlin.const_mul 2)).add (hasDerivAt_const s (1 : ℝ)))).congr_deriv (by dsimp only [d1]; ring)
    have hd1' : HasDerivAt (fun s => d1 (s * x)) (x * d2 (s * x)) s :=
      (((((he2.const_mul 2).sub (he1.const_mul 4)).sub ((hlin.const_mul 2).mul he1)).add
        (hlin.const_mul 2)).add (hasDerivAt_const s (2 : ℝ))).congr_deriv (by dsimp only [d2]; ring)
    have hd2' : HasDerivAt (fun s => d2 (s * x)) (x * d3 (s * x)) s :=
      ((((he2.const_mul 4).sub (he1.const_mul 6)).sub ((hlin.const_mul 2).mul he1)).add
        (hasDerivAt_const s (2 : ℝ))).congr_deriv (by dsimp only [d3]; ring)
    have hd3' : HasDerivAt (fun s => d3 (s * x)) (x * d4 (s * x)) s :=
      (((he2.const_mul 8).sub (he1.const_mul 8)).sub ((hlin.const_mul 2).mul he1)).congr_deriv (by dsimp only [d4]; ring)
    have hd4' : HasDerivAt (fun s => d4 (s * x)) (x * d5 (s * x)) s :=
      (((he2.const_mul 16).sub (he1.const_mul 10)).sub ((hlin.const_mul 2).mul he1)).congr_deriv (by dsimp only [d5]; ring)
    have hd5' : HasDerivAt (fun s => d5 (s * x)) (x * d6 (s * x)) s :=
      (((he2.const_mul 32).sub (he1.const_mul 12)).sub ((hlin.const_mul 2).mul he1)).congr_deriv (by dsimp only [d6]; ring)
    have h1ms : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    have hterm1 := (h1ms.mul_const x).mul hd1'
    have hterm2 := (((h1ms.pow 2).div_const 2).mul_const (x ^ 2)).mul hd2'
    have hterm3 := (((h1ms.pow 3).div_const 6).mul_const (x ^ 3)).mul hd3'
    have hterm4 := (((h1ms.pow 4).div_const 24).mul_const (x ^ 4)).mul hd4'
    have hterm5 := (((h1ms.pow 5).div_const 120).mul_const (x ^ 5)).mul hd5'
    exact (((((hΨ'.add hterm1).add hterm2).add hterm3).add hterm4).add hterm5).congr_deriv (by
      simp only [Pi.pow_apply]; ring)
  have hint : IntervalIntegrable (fun s => ((1 - s) ^ 5 / 120) * x ^ 6 * d6 (s * x)) volume 0 1 := by
    refine (((((continuous_const.sub continuous_id).pow 5).div_const _).mul continuous_const).mul ?_).intervalIntegrable 0 1
    exact ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.mul continuous_const)))).sub
      (continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const)))).sub
      ((continuous_const.mul (continuous_id.mul continuous_const)).mul
        (Real.continuous_exp.comp (continuous_id.mul continuous_const)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hG_deriv s) hint
  have hG1 : G 1 = Ψ x := by simp only [G, sub_self, one_mul, zero_mul, add_zero]; norm_num
  have hG0 : G 0 = (1 / 4 : ℝ) * x ^ 4 + (1 / 6 : ℝ) * x ^ 5 := by
    simp only [G, Ψ, d1, d2, d3, d4, d5, zero_mul, mul_zero, sub_zero, Real.exp_zero]; ring
  rw [hG1, hG0] at hftc
  have hrem_le : (∫ s in (0 : ℝ)..1, ((1 - s) ^ 5 / 120) * x ^ 6 * d6 (s * x)) ≤
      (4 / 45 : ℝ) * Real.exp (2 * M) * x ^ 6 := by
    have hupper : IntervalIntegrable (fun s : ℝ => ((1 - s) ^ 5 / 120) * x ^ 6 * (64 * Real.exp (2 * M))) volume 0 1 :=
      (((((continuous_const.sub continuous_id).pow 5).div_const _).mul continuous_const).mul continuous_const).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint hupper fun s hs => by
      have hsx_lo : -(1 / 2 : ℝ) ≤ s * x := by nlinarith [hs.1, hs.2, hlo, hhi, hM]
      have hsx_hi : s * x ≤ M := by nlinarith [hs.1, hs.2, hlo, hhi, hM]
      have hd6_le : d6 (s * x) ≤ 64 * Real.exp (2 * M) := by
        dsimp only [d6]
        have h1 : Real.exp (2 * (s * x)) ≤ Real.exp (2 * M) := Real.exp_le_exp.mpr (by linarith)
        have h2 : 0 ≤ (14 + 2 * (s * x)) * Real.exp (s * x) := mul_nonneg (by linarith) (Real.exp_pos _).le
        linarith
      exact mul_le_mul_of_nonneg_left hd6_le (mul_nonneg (div_nonneg (pow_nonneg (by linarith [hs.2]) 5) (by norm_num)) (by positivity))
    refine hmono.trans_eq ?_
    have heval : ∫ s in (0 : ℝ)..1, ((1 - s) ^ 5 / 120) * x ^ 6 * (64 * Real.exp (2 * M)) =
        (x ^ 6 * (64 * Real.exp (2 * M)) / 120) * ∫ s in (0 : ℝ)..1, (1 - s) ^ 5 := by
      have hpt' (s : ℝ) : ((1 - s) ^ 5 / 120) * x ^ 6 * (64 * Real.exp (2 * M)) =
          (x ^ 6 * (64 * Real.exp (2 * M)) / 120) * (1 - s) ^ 5 := by ring
      simp_rw [hpt', intervalIntegral.integral_const_mul]
    rw [heval]
    have hpow5 : ∫ s in (0 : ℝ)..1, (1 - s) ^ 5 = 1 / 6 := by
      have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => -((1 - t) ^ 6 / 6)) ((1 - s) ^ 5) s := fun s _ => by
        have h1ms : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
        exact (((h1ms.pow 6).div_const 6).neg).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (((continuous_const.sub continuous_id).pow 5).intervalIntegrable 0 1)]
      norm_num
    rw [hpow5]; ring
  linarith

/-- Uniform 6th-order `L²` bound on `R₂(W) = e^{a Re Tr W} - 1 - a Re Tr W` for all `0 ≤ a ≤ β / 3`
(`0 < β ≤ 1 / 2`). -/
theorem su3_haar_R2_sq_bound {β a : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2)
    (ha0 : 0 ≤ a) (ha : a ≤ β / 3) :
    (∫ W : G3, (Real.exp (a * (su3Mat W).trace.re) - 1 - a * (su3Mat W).trace.re) ^ 2 ∂su3Haar) ≤
      blockDSER2 β := by
  have cW : Continuous (fun W : G3 => (su3Mat W).trace.re) :=
    Complex.continuous_re.comp su3Mat_continuous.matrix_trace
  have cLHS : Continuous (fun W : G3 => (Real.exp (a * (su3Mat W).trace.re) - 1 - a * (su3Mat W).trace.re) ^ 2) :=
    (((Real.continuous_exp.comp (continuous_const.mul cW)).sub continuous_const).sub (continuous_const.mul cW)).pow 2
  have cRHS : Continuous (fun W : G3 =>
      (1 / 4 : ℝ) * (a * (su3Mat W).trace.re) ^ 4 + (1 / 6 : ℝ) * (a * (su3Mat W).trace.re) ^ 5 +
      (4 / 45 : ℝ) * Real.exp (2 * β) * (a * (su3Mat W).trace.re) ^ 6) :=
    ((continuous_const.mul ((continuous_const.mul cW).pow 4)).add
      (continuous_const.mul ((continuous_const.mul cW).pow 5))).add
      (continuous_const.mul ((continuous_const.mul cW).pow 6))
  have hmono : (∫ W : G3, (Real.exp (a * (su3Mat W).trace.re) - 1 - a * (su3Mat W).trace.re) ^ 2 ∂su3Haar) ≤
      ∫ W : G3, ((1 / 4 : ℝ) * (a * (su3Mat W).trace.re) ^ 4 + (1 / 6 : ℝ) * (a * (su3Mat W).trace.re) ^ 5 +
        (4 / 45 : ℝ) * Real.exp (2 * β) * (a * (su3Mat W).trace.re) ^ 6) ∂su3Haar := by
    refine integral_mono (b_cont_int cLHS) (b_cont_int cRHS) fun W => ?_
    have hloW := YangMills.SU3W1TightGap.su3_re_trace_ge_neg_three_halves W
    have hhiW : (su3Mat W).trace.re ≤ 3 := by
      have h1 : |(su3Mat W).trace.re| ≤ 3 := by
        calc |(su3Mat W).trace.re| ≤ ‖(su3Mat W).trace‖ := Complex.abs_re_le_norm _
          _ ≤ ∑ i : Fin 3, ‖su3Mat W i i‖ := by simp only [Matrix.trace, Matrix.diag_apply]; exact norm_sum_le _ _
          _ ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
                have hcol : ∑ j : Fin 3, ‖su3Mat W j i‖ ^ 2 = 1 := by
                  have hC : (∑ j : Fin 3, conj (su3Mat W j i) * su3Mat W j i) = 1 := by
                    have h1' : (∑ j : Fin 3, conj (su3Mat W j i) * su3Mat W j i) = (star (su3Mat W) * su3Mat W) i i := by
                      simp [Matrix.mul_apply, Matrix.star_apply]
                    rw [h1', b_su3Mat_star_mul]; simp
                  have hre := congrArg Complex.re hC
                  simp only [Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
                  exact hre
                have hle : ‖su3Mat W i i‖ ^ 2 ≤ 1 := by
                  rw [← hcol]
                  exact Finset.single_le_sum (f := fun j => ‖su3Mat W j i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
                nlinarith [norm_nonneg (su3Mat W i i)]
          _ = 3 := by simp
      exact (le_abs_self _).trans h1
    exact psi2_le_taylor6 hβ (by nlinarith) (by nlinarith)
  refine hmono.trans ?_
  have hmom := su3ReMom_table
  have hm4 : ∫ W : G3, ((su3Mat W).trace.re) ^ 4 ∂su3Haar = 3 / 4 := hmom.2.2.2.2.1
  have hm5 : ∫ W : G3, ((su3Mat W).trace.re) ^ 5 ∂su3Haar = 15 / 16 := hmom.2.2.2.2.2.1
  have hm6 : ∫ W : G3, ((su3Mat W).trace.re) ^ 6 ∂su3Haar = 65 / 32 := hmom.2.2.2.2.2.2.1
  have heval : (∫ W : G3, ((1 / 4 : ℝ) * (a * (su3Mat W).trace.re) ^ 4 +
      (1 / 6 : ℝ) * (a * (su3Mat W).trace.re) ^ 5 +
      (4 / 45 : ℝ) * Real.exp (2 * β) * (a * (su3Mat W).trace.re) ^ 6) ∂su3Haar) =
      (3 / 16 : ℝ) * a ^ 4 + (5 / 32 : ℝ) * a ^ 5 + (13 / 72 : ℝ) * Real.exp (2 * β) * a ^ 6 := by
    have hpt (W : G3) : (1 / 4 : ℝ) * (a * (su3Mat W).trace.re) ^ 4 +
        (1 / 6 : ℝ) * (a * (su3Mat W).trace.re) ^ 5 +
        (4 / 45 : ℝ) * Real.exp (2 * β) * (a * (su3Mat W).trace.re) ^ 6 =
        ((1 / 4 : ℝ) * a ^ 4) * ((su3Mat W).trace.re) ^ 4 +
        ((1 / 6 : ℝ) * a ^ 5) * ((su3Mat W).trace.re) ^ 5 +
        ((4 / 45 : ℝ) * Real.exp (2 * β) * a ^ 6) * ((su3Mat W).trace.re) ^ 6 := by ring
    simp_rw [hpt]
    have i4 : Integrable (fun W : G3 => ((1 / 4 : ℝ) * a ^ 4) * ((su3Mat W).trace.re) ^ 4) su3Haar :=
      b_cont_int (continuous_const.mul (cW.pow 4))
    have i5 : Integrable (fun W : G3 => ((1 / 6 : ℝ) * a ^ 5) * ((su3Mat W).trace.re) ^ 5) su3Haar :=
      b_cont_int (continuous_const.mul (cW.pow 5))
    have i45 : Integrable (fun W : G3 => ((1 / 4 : ℝ) * a ^ 4) * ((su3Mat W).trace.re) ^ 4 +
        ((1 / 6 : ℝ) * a ^ 5) * ((su3Mat W).trace.re) ^ 5) su3Haar := i4.add i5
    have i6 : Integrable (fun W : G3 => ((4 / 45 : ℝ) * Real.exp (2 * β) * a ^ 6) * ((su3Mat W).trace.re) ^ 6) su3Haar :=
      b_cont_int (continuous_const.mul (cW.pow 6))
    rw [integral_add i45 i6, integral_add i4 i5,
      integral_const_mul, integral_const_mul, integral_const_mul, hm4, hm5, hm6]; ring
  rw [heval]; unfold blockDSER2; dsimp only
  have hp4 : a ^ 4 ≤ (β / 3) ^ 4 := pow_le_pow_left₀ ha0 ha 4
  have hp5 : a ^ 5 ≤ (β / 3) ^ 5 := pow_le_pow_left₀ ha0 ha 5
  have hp6 : a ^ 6 ≤ (β / 3) ^ 6 := pow_le_pow_left₀ ha0 ha 6
  have hexp_pos : 0 ≤ Real.exp (2 * β) := (Real.exp_pos _).le
  nlinarith

/-! ## 2. Exact Triple-Product Haar-Cancellation Lemma (`Z₃(v)` on `SU(3)³`) -/

/-- Exact triple-product Haar-cancellation perturbation amplitude `blockDSEps3 β`. -/
def blockDSEps3 (β : ℝ) : ℝ :=
  β * (blockDSMeanOp β) ^ 3 +
    Real.sqrt (blockDSER2 β) * (Real.sqrt (Z2JensHi ((5 / 6 : ℝ) * β) - 1)) ^ 3

lemma blockDSEps3_nonneg {β : ℝ} (hβ : 0 < β) : 0 ≤ blockDSEps3 β := by
  unfold blockDSEps3
  exact add_nonneg (mul_nonneg hβ.le (pow_nonneg (blockDSMeanOp_nonneg hβ) 3))
    (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) 3))

private lemma b_haar_mul_left_right (f : G3 → ℝ) (a b : G3) :
    ∫ u : G3, f (a * u * b) ∂su3Haar = ∫ w : G3, f w ∂su3Haar := by
  have h1 : (∫ u : G3, f (a * u * b) ∂su3Haar) = ∫ u : G3, f (a * (u * b)) ∂su3Haar := by simp_rw [mul_assoc]
  rw [h1, integral_mul_right_eq_self (fun u => f (a * u)) b, integral_mul_left_eq_self f a]

private lemma b_haar_inv_left_right (f : G3 → ℝ) (a b : G3) :
    ∫ u : G3, f (a * u⁻¹ * b) ∂su3Haar = ∫ w : G3, f w ∂su3Haar := by
  rw [integral_inv_eq_self (fun u => f (a * u * b)), b_haar_mul_left_right]

private lemma b_haar_op_left_right (b : Bool) (f : G3 → ℝ) (gL gR : G3) :
    ∫ u : G3, f (gL * (if b then u⁻¹ else u) * gR) ∂su3Haar = ∫ g : G3, f g ∂su3Haar := by
  cases b
  · simpa using b_haar_mul_left_right f gL gR
  · simpa using b_haar_inv_left_right f gL gR

private lemma b_haar_re_trace_zero : ∫ W : G3, (su3Mat W).trace.re ∂su3Haar = 0 := by
  simpa [su3ReMom] using su3ReMom_table.2.1

theorem su3_haar_exp_re_trace_ge_one (a : ℝ) :
    1 ≤ ∫ W : G3, Real.exp (a * (su3Mat W).trace.re) ∂su3Haar := by
  have cW : Continuous (fun W : G3 => (su3Mat W).trace.re) :=
    Complex.continuous_re.comp su3Mat_continuous.matrix_trace
  have i1 : Integrable (fun _ : G3 => (1 : ℝ)) su3Haar := integrable_const _
  have i2 : Integrable (fun W : G3 => a * (su3Mat W).trace.re) su3Haar := b_cont_int (continuous_const.mul cW)
  calc (1 : ℝ) = ∫ W : G3, (1 + a * (su3Mat W).trace.re) ∂su3Haar := by
        rw [integral_add i1 i2, integral_const, probReal_univ, one_smul, integral_const_mul,
          b_haar_re_trace_zero, mul_zero, add_zero]
    _ ≤ ∫ W : G3, Real.exp (a * (su3Mat W).trace.re) ∂su3Haar :=
        integral_mono (i1.add i2) (b_cont_int (Real.continuous_exp.comp (continuous_const.mul cW)))
          fun W => by linarith [Real.add_one_le_exp (a * (su3Mat W).trace.re)]

private lemma b_op_bound_star {s : ℝ} (E : M3)
    (hE : ∀ x y : Fin 3 → ℂ, ‖∑ i, ∑ j, conj (x i) * E i j * y j‖ ≤
      s * Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ j, ‖y j‖ ^ 2)) :
    ∀ x y : Fin 3 → ℂ, ‖∑ i, ∑ j, conj (x i) * (star E) i j * y j‖ ≤
      s * Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ j, ‖y j‖ ^ 2) := by
  intro x y
  have hconj : (∑ i : Fin 3, ∑ j : Fin 3, conj (x i) * (star E) i j * y j) =
      conj (∑ j : Fin 3, ∑ i : Fin 3, conj (y j) * E j i * x i) := by
    simp only [map_sum, map_mul, starRingEnd_self_apply, Matrix.star_apply, Complex.star_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hconj, Complex.norm_conj]
  linarith [hE y x]

private lemma b_lin_eq_mat (b : Bool) (ν : Measure G3) [IsFiniteMeasure ν] (L R : M3) :
    (∫ u : G3, (L * su3Mat (if b then u⁻¹ else u) * R).trace.re ∂ν) =
      (L * (if b then star (su3MeanMat ν) else su3MeanMat ν) * R).trace.re := by
  have hcy (X : M3) : (L * X * R).trace.re = (X * (R * L)).trace.re := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp_rw [hcy]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact (su3MeanMat_re_trace_mul (R * L)).symm
  · simp only [↓reduceIte]
    have htr_star (Y : M3) : (star Y).trace = conj Y.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.star_apply, map_sum, Complex.star_def]
    have hpt (u : G3) : (su3Mat u⁻¹ * (R * L)).trace.re = (su3Mat u * star (R * L)).trace.re := by
      rw [b_su3Mat_inv]
      have hst : star (star (su3Mat u) * (R * L)) = star (R * L) * su3Mat u := by simp [star_mul]
      have hre := congrArg Complex.re (htr_star (star (su3Mat u) * (R * L)))
      rw [hst, Complex.conj_re, Matrix.trace_mul_comm] at hre
      exact hre.symm
    simp_rw [hpt, ← su3MeanMat_re_trace_mul]
    have hst : star (star (su3MeanMat ν) * (R * L)) = star (R * L) * su3MeanMat ν := by simp [star_mul]
    have hre := congrArg Complex.re (htr_star (star (su3MeanMat ν) * (R * L)))
    rw [hst, Complex.conj_re, Matrix.trace_mul_comm] at hre
    exact hre

private lemma b_rho_sq_bound {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 5) (S : ι → G3) :
    let hh : G3 → ℝ := fun u => (β / 3) * (su3Mat u * ∑ i, w i • su3Mat (S i)).trace.re
    let ZZ : ℝ := ∫ u, Real.exp (hh u) ∂su3Haar
    (∫ u, (Real.exp (hh u) / ZZ - 1) ^ 2 ∂su3Haar) ≤ Z2JensHi ((5 / 6 : ℝ) * β) - 1 := by
  intro hh ZZ
  have chh : Continuous hh :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  let w' : ι → ℝ := fun i => (6 / 5 : ℝ) * w i
  have hM_eq : (fun u : G3 => ((5 / 6 : ℝ) * β / 3) * (su3Mat u * ∑ i, w' i • su3Mat (S i)).trace.re) = hh := by
    funext u; dsimp only [hh, w']
    have hsm : (∑ i, ((6 / 5 : ℝ) * w i) • su3Mat (S i)) = (6 / 5 : ℝ) • ∑ i, w i • su3Mat (S i) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [mul_smul]
    rw [hsm, Matrix.mul_smul, b_real_smul_trace_re]; ring
  have hbd := su3_staple_Z1_Z2_Eh_bounds (show 0 < (5 / 6 : ℝ) * β by positivity)
    (show (5 / 6 : ℝ) * β ≤ 1 by linarith) w' (fun i => mul_nonneg (by norm_num) (hw i))
    (by dsimp [w']; rw [← Finset.mul_sum]; linarith) S
  rcases hbd with ⟨_, _, _, hZ1g, _, _, _, hZ2l, _⟩
  rw [hM_eq] at hZ1g hZ2l
  have hZp : 0 < ZZ := lt_of_lt_of_le zero_lt_one hZ1g
  have hpt (u : G3) : (Real.exp (hh u) / ZZ - 1) ^ 2 =
      Real.exp (2 * hh u) / ZZ ^ 2 - 2 * (Real.exp (hh u) / ZZ) + 1 := by
    rw [sub_sq, div_pow, sq (Real.exp (hh u)), ← Real.exp_add, ← two_mul]; ring
  simp_rw [hpt]
  have i1 : Integrable (fun u => Real.exp (2 * hh u) / ZZ ^ 2) su3Haar :=
    b_cont_int ((Real.continuous_exp.comp (continuous_const.mul chh)).div_const _)
  have i2 : Integrable (fun u => 2 * (Real.exp (hh u) / ZZ)) su3Haar :=
    b_cont_int (continuous_const.mul ((Real.continuous_exp.comp chh).div_const _))
  have i12 : Integrable (fun u => Real.exp (2 * hh u) / ZZ ^ 2 - 2 * (Real.exp (hh u) / ZZ)) su3Haar := i1.sub i2
  have i3 : Integrable (fun _ : G3 => (1 : ℝ)) su3Haar := integrable_const _
  rw [integral_add i12 i3, integral_sub i1 i2,
    integral_div, integral_const_mul, integral_div, integral_const, probReal_univ, one_smul]
  change (∫ u, Real.exp (2 * hh u) ∂su3Haar) / ZZ ^ 2 - 2 * (ZZ / ZZ) + 1 ≤ _
  rw [div_self hZp.ne']
  have hdiv : (∫ u, Real.exp (2 * hh u) ∂su3Haar) / ZZ ^ 2 ≤ ∫ u, Real.exp (2 * hh u) ∂su3Haar :=
    div_le_self (integral_nonneg fun _ => (Real.exp_pos _).le) (by nlinarith)
  linarith

set_option maxHeartbeats 800000 in
/-- Helper: triple-product Haar cancellation for ANY continuous function `R₂ : G3 → ℝ` under three
tilted measures `su3Haar.tilted h₁, h₂, h₃`. -/
private lemma b_triple_R2_cancel
    {h₁ h₂ h₃ R₂ : G3 → ℝ} (ch₁ : Continuous h₁) (ch₂ : Continuous h₂) (ch₃ : Continuous h₃)
    (cR₂ : Continuous R₂) (inv₁ inv₂ inv₃ : Bool) (v : G3) :
    let ν₁ := su3Haar.tilted h₁
    let ν₂ := su3Haar.tilted h₂
    let ν₃ := su3Haar.tilted h₃
    let op : Bool → G3 → G3 := fun b u => if b then u⁻¹ else u
    let W : G3 → G3 → G3 → G3 := fun u₁ u₂ u₃ => v * op inv₁ u₁ * op inv₂ u₂ * op inv₃ u₃
    let Z1 := ∫ u, Real.exp (h₁ u) ∂su3Haar
    let Z2 := ∫ u, Real.exp (h₂ u) ∂su3Haar
    let Z3 := ∫ u, Real.exp (h₃ u) ∂su3Haar
    |(∫ u₁, ∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) ∂ν₃ ∂ν₂ ∂ν₁) - (∫ g : G3, R₂ g ∂su3Haar)| ≤
      Real.sqrt (∫ g : G3, (R₂ g) ^ 2 ∂su3Haar) *
      Real.sqrt ((∫ u₁, (Real.exp (h₁ u₁) / Z1 - 1) ^ 2 ∂su3Haar) *
        (∫ u₂, (Real.exp (h₂ u₂) / Z2 - 1) ^ 2 ∂su3Haar) *
        (∫ u₃, (Real.exp (h₃ u₃) / Z3 - 1) ^ 2 ∂su3Haar)) := by
  intro ν₁ ν₂ ν₃ op W Z1 Z2 Z3
  haveI : IsProbabilityMeasure ν₁ := isProbabilityMeasure_tilted (b_cont_int (Real.continuous_exp.comp ch₁))
  haveI : IsProbabilityMeasure ν₂ := isProbabilityMeasure_tilted (b_cont_int (Real.continuous_exp.comp ch₂))
  haveI : IsProbabilityMeasure ν₃ := isProbabilityMeasure_tilted (b_cont_int (Real.continuous_exp.comp ch₃))
  have cop (b : Bool) : Continuous (op b) := by cases b <;> [exact continuous_id; exact continuous_inv]
  have cW3 : Continuous (fun p : G3 × G3 × G3 => W p.1 p.2.1 p.2.2) :=
    (((continuous_const.mul ((cop inv₁).comp continuous_fst)).mul
      ((cop inv₂).comp (continuous_fst.comp continuous_snd))).mul
      ((cop inv₃).comp (continuous_snd.comp continuous_snd)))
  have hZ1p : 0 < Z1 := b_integral_exp_pos ch₁
  have hZ2p : 0 < Z2 := b_integral_exp_pos ch₂
  have hZ3p : 0 < Z3 := b_integral_exp_pos ch₃
  let ρ₁ : G3 → ℝ := fun u => Real.exp (h₁ u) / Z1 - 1
  let ρ₂ : G3 → ℝ := fun u => Real.exp (h₂ u) / Z2 - 1
  let ρ₃ : G3 → ℝ := fun u => Real.exp (h₃ u) / Z3 - 1
  have cρ₁ : Continuous ρ₁ := ((Real.continuous_exp.comp ch₁).div_const Z1).sub continuous_const
  have cρ₂ : Continuous ρ₂ := ((Real.continuous_exp.comp ch₂).div_const Z2).sub continuous_const
  have cρ₃ : Continuous ρ₃ := ((Real.continuous_exp.comp ch₃).div_const Z3).sub continuous_const
  have hρ3_0 : ∫ u, ρ₃ u ∂su3Haar = 0 := by
    have i1 : Integrable (fun u => Real.exp (h₃ u) / Z3) su3Haar := b_cont_int ((Real.continuous_exp.comp ch₃).div_const Z3)
    dsimp only [ρ₃]; rw [integral_sub i1 (integrable_const _), integral_div, integral_const, probReal_univ, one_smul, div_self hZ3p.ne', sub_self]
  let cR : ℝ := ∫ g : G3, R₂ g ∂su3Haar
  have cW2 (u₁ : G3) : Continuous (fun p : G3 × G3 => W u₁ p.1 p.2) :=
    (continuous_const.mul ((cop inv₂).comp continuous_fst)).mul ((cop inv₃).comp continuous_snd)
  have hpeel3 (u₁ u₂ : G3) :
      (∫ u₃, R₂ (W u₁ u₂ u₃) ∂ν₃) = cR + ∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ ∂su3Haar := by
    rw [b_integral_tilted_eq ch₃, ← integral_div]
    change (∫ u₃, Real.exp (h₃ u₃) * R₂ (W u₁ u₂ u₃) / Z3 ∂su3Haar) = _
    have hpt (u₃ : G3) : Real.exp (h₃ u₃) * R₂ (W u₁ u₂ u₃) / Z3 =
        R₂ (W u₁ u₂ u₃) + R₂ (W u₁ u₂ u₃) * ρ₃ u₃ := by dsimp only [ρ₃]; ring
    simp_rw [hpt]
    have cR3 : Continuous (fun u₃ => R₂ (W u₁ u₂ u₃)) := cR₂.comp (continuous_const.mul (cop inv₃))
    have hi_mul : Integrable (fun u₃ => R₂ (W u₁ u₂ u₃) * ρ₃ u₃) su3Haar := b_cont_int (cR3.mul cρ₃)
    rw [integral_add (b_cont_int cR3) hi_mul]
    congr 1
    simpa [W, op, mul_one] using b_haar_op_left_right inv₃ R₂ (v * op inv₁ u₁ * op inv₂ u₂) 1
  have hpeel2 (u₁ : G3) :
      (∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) ∂ν₃ ∂ν₂) =
        cR + ∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ * ρ₂ u₂ ∂su3Haar ∂su3Haar := by
    simp_rw [hpeel3]
    have cI3 : Continuous (fun u₂ => ∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ ∂su3Haar) := by
      have hunc : Continuous (Function.uncurry fun u₂ u₃ : G3 => R₂ (W u₁ u₂ u₃) * ρ₃ u₃) :=
        (cR₂.comp (cW2 u₁)).mul (cρ₃.comp continuous_snd)
      simpa only [MeasureTheory.setIntegral_univ] using continuous_parametric_integral_of_continuous hunc isCompact_univ
    rw [integral_add (integrable_const _) (b_cont_int_of ν₂ cI3), integral_const, probReal_univ, one_smul]
    congr 1
    rw [b_integral_tilted_eq ch₂, ← integral_div]
    change (∫ u₂, Real.exp (h₂ u₂) * (∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ ∂su3Haar) / Z2 ∂su3Haar) = _
    have hpt (u₂ : G3) : Real.exp (h₂ u₂) * (∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ ∂su3Haar) / Z2 =
        (∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ ∂su3Haar) +
        (∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ ∂su3Haar) * ρ₂ u₂ := by dsimp only [ρ₂]; ring
    simp_rw [hpt]
    have hi_mul2 : Integrable (fun u₂ => (∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ ∂su3Haar) * ρ₂ u₂) su3Haar :=
      b_cont_int (cI3.mul cρ₂)
    rw [integral_add (b_cont_int cI3) hi_mul2]
    have hvan2 : (∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ ∂su3Haar ∂su3Haar) = 0 := by
      have hunc : Continuous (Function.uncurry fun u₂ u₃ : G3 => R₂ (W u₁ u₂ u₃) * ρ₃ u₃) :=
        (cR₂.comp (cW2 u₁)).mul (cρ₃.comp continuous_snd)
      rw [integral_integral_swap (b_cont_int_of (su3Haar.prod su3Haar) hunc)]
      have hin (u₃ : G3) : (∫ u₂, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ ∂su3Haar) = cR * ρ₃ u₃ := by
        rw [integral_mul_const]; congr 1
        simpa [W, op] using b_haar_op_left_right inv₂ R₂ (v * op inv₁ u₁) (op inv₃ u₃)
      simp_rw [hin, integral_const_mul, hρ3_0, mul_zero]
    rw [hvan2, zero_add]
    exact integral_congr_ae (.of_forall fun u₂ => (integral_mul_const _ _).symm)
  have hpeel1 :
      (∫ u₁, ∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) ∂ν₃ ∂ν₂ ∂ν₁) - cR =
        ∫ u₁, ∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ * ρ₂ u₂ * ρ₁ u₁ ∂su3Haar ∂su3Haar ∂su3Haar := by
    simp_rw [hpeel2]
    have cI2 : Continuous (fun u₁ => ∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ * ρ₂ u₂ ∂su3Haar ∂su3Haar) := by
      have hunc23 : Continuous (Function.uncurry fun (u₁ : G3) (p : G3 × G3) => R₂ (W u₁ p.1 p.2) * ρ₃ p.2 * ρ₂ p.1) :=
        ((cR₂.comp cW3).mul (cρ₃.comp (continuous_snd.comp continuous_snd))).mul
          (cρ₂.comp (continuous_fst.comp continuous_snd))
      have hrew : (fun u₁ => ∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ * ρ₂ u₂ ∂su3Haar ∂su3Haar) =
          fun u₁ => ∫ p : G3 × G3, R₂ (W u₁ p.1 p.2) * ρ₃ p.2 * ρ₂ p.1 ∂(su3Haar.prod su3Haar) :=
        funext fun u₁ => (integral_prod _ (b_cont_int_of (su3Haar.prod su3Haar)
          (((cR₂.comp (cW2 u₁)).mul (cρ₃.comp continuous_snd)).mul (cρ₂.comp continuous_fst)))).symm
      rw [hrew]
      simpa only [MeasureTheory.setIntegral_univ] using continuous_parametric_integral_of_continuous hunc23 isCompact_univ
    rw [integral_add (integrable_const _) (b_cont_int_of ν₁ cI2), integral_const, probReal_univ, one_smul, add_sub_cancel_left]
    rw [b_integral_tilted_eq ch₁, ← integral_div]
    change (∫ u₁, Real.exp (h₁ u₁) * (∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ * ρ₂ u₂ ∂su3Haar ∂su3Haar) / Z1 ∂su3Haar) = _
    have hpt (u₁ : G3) : Real.exp (h₁ u₁) * (∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ * ρ₂ u₂ ∂su3Haar ∂su3Haar) / Z1 =
        (∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ * ρ₂ u₂ ∂su3Haar ∂su3Haar) +
        (∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ * ρ₂ u₂ ∂su3Haar ∂su3Haar) * ρ₁ u₁ := by dsimp only [ρ₁]; ring
    simp_rw [hpt]
    have hi_mul1 : Integrable (fun u₁ => (∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ * ρ₂ u₂ ∂su3Haar ∂su3Haar) * ρ₁ u₁) su3Haar :=
      b_cont_int (cI2.mul cρ₁)
    rw [integral_add (b_cont_int cI2) hi_mul1]
    have hvan1 : (∫ u₁, ∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ * ρ₂ u₂ ∂su3Haar ∂su3Haar ∂su3Haar) = 0 := by
      have hunc12 : Continuous (fun p : G3 × G3 => ∫ u₃, R₂ (W p.1 p.2 u₃) * ρ₃ u₃ * ρ₂ p.2 ∂su3Haar) := by
        have hunc3 : Continuous (Function.uncurry fun (p : G3 × G3) (u₃ : G3) => R₂ (W p.1 p.2 u₃) * ρ₃ u₃ * ρ₂ p.2) :=
          ((cR₂.comp (((continuous_const.mul ((cop inv₁).comp (continuous_fst.comp continuous_fst))).mul
            ((cop inv₂).comp (continuous_snd.comp continuous_fst))).mul ((cop inv₃).comp continuous_snd))).mul
            (cρ₃.comp continuous_snd)).mul (cρ₂.comp (continuous_snd.comp continuous_fst))
        simpa only [MeasureTheory.setIntegral_univ] using continuous_parametric_integral_of_continuous hunc3 isCompact_univ
      rw [integral_integral_swap (b_cont_int_of (su3Haar.prod su3Haar)
        (show Continuous (Function.uncurry fun u₁ u₂ : G3 => ∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ * ρ₂ u₂ ∂su3Haar) from hunc12))]
      have hin (u₂ : G3) : (∫ u₁, ∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ * ρ₂ u₂ ∂su3Haar ∂su3Haar) = 0 := by
        have hunc13 : Continuous (Function.uncurry fun u₁ u₃ : G3 => R₂ (W u₁ u₂ u₃) * ρ₃ u₃ * ρ₂ u₂) :=
          ((cR₂.comp (((continuous_const.mul ((cop inv₁).comp continuous_fst)).mul continuous_const).mul
            ((cop inv₃).comp continuous_snd))).mul (cρ₃.comp continuous_snd)).mul continuous_const
        rw [integral_integral_swap (b_cont_int_of (su3Haar.prod su3Haar) hunc13)]
        have hin3 (u₃ : G3) : (∫ u₁, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ * ρ₂ u₂ ∂su3Haar) = cR * (ρ₃ u₃ * ρ₂ u₂) := by
          have hpt3 (u₁ : G3) : R₂ (W u₁ u₂ u₃) * ρ₃ u₃ * ρ₂ u₂ = R₂ (W u₁ u₂ u₃) * (ρ₃ u₃ * ρ₂ u₂) := by ring
          simp_rw [hpt3, integral_mul_const]; congr 1
          simpa [W, op, mul_assoc] using b_haar_op_left_right inv₁ R₂ v (op inv₂ u₂ * op inv₃ u₃)
        simp_rw [hin3, integral_const_mul, integral_mul_const, hρ3_0, zero_mul, mul_zero]
      simp_rw [hin, integral_zero]
    rw [hvan1, zero_add]
    refine integral_congr_ae (.of_forall fun u₁ => ?_)
    dsimp only; rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun u₂ => (integral_mul_const _ _).symm)
  rw [hpeel1]
  let μ3 : Measure (G3 × G3 × G3) := su3Haar.prod (su3Haar.prod su3Haar)
  have cF3 : Continuous (fun p : G3 × G3 × G3 => R₂ (W p.1 p.2.1 p.2.2)) := cR₂.comp cW3
  have cG3 : Continuous (fun p : G3 × G3 × G3 => ρ₃ p.2.2 * ρ₂ p.2.1 * ρ₁ p.1) :=
    ((cρ₃.comp (continuous_snd.comp continuous_snd)).mul
      (cρ₂.comp (continuous_fst.comp continuous_snd))).mul (cρ₁.comp continuous_fst)
  have hprod_eq : (∫ u₁, ∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) * ρ₃ u₃ * ρ₂ u₂ * ρ₁ u₁ ∂su3Haar ∂su3Haar ∂su3Haar) =
      ∫ p : G3 × G3 × G3, R₂ (W p.1 p.2.1 p.2.2) * (ρ₃ p.2.2 * ρ₂ p.2.1 * ρ₁ p.1) ∂μ3 := by
    have hi3 : Integrable (fun p : G3 × G3 × G3 => R₂ (W p.1 p.2.1 p.2.2) * (ρ₃ p.2.2 * ρ₂ p.2.1 * ρ₁ p.1)) μ3 :=
      b_cont_int_of μ3 (cF3.mul cG3)
    rw [integral_prod _ hi3]
    refine integral_congr_ae (.of_forall fun u₁ => ?_)
    dsimp only
    have hi2 : Integrable (fun p : G3 × G3 => R₂ (W u₁ p.1 p.2) * (ρ₃ p.2 * ρ₂ p.1 * ρ₁ u₁)) (su3Haar.prod su3Haar) :=
      b_cont_int_of (su3Haar.prod su3Haar)
        ((cR₂.comp (cW2 u₁)).mul (((cρ₃.comp continuous_snd).mul (cρ₂.comp continuous_fst)).mul continuous_const))
    rw [integral_prod _ hi2]
    exact integral_congr_ae (.of_forall fun u₂ => integral_congr_ae (.of_forall fun u₃ => by ring))
  rw [hprod_eq]
  have hcs := b_abs_int_mul_le_sqrt μ3 cF3 cG3
  have hF3_sq : (∫ p : G3 × G3 × G3, (R₂ (W p.1 p.2.1 p.2.2)) ^ 2 ∂μ3) = ∫ g : G3, (R₂ g) ^ 2 ∂su3Haar := by
    have hiF3 : Integrable (fun p : G3 × G3 × G3 => (R₂ (W p.1 p.2.1 p.2.2)) ^ 2) μ3 :=
      b_cont_int_of μ3 (cF3.pow 2)
    rw [integral_prod _ hiF3]
    have hin1 (u₁ : G3) : (∫ p : G3 × G3, (R₂ (W u₁ p.1 p.2)) ^ 2 ∂(su3Haar.prod su3Haar)) =
        ∫ g : G3, (R₂ g) ^ 2 ∂su3Haar := by
      have hiF2 : Integrable (fun p : G3 × G3 => (R₂ (W u₁ p.1 p.2)) ^ 2) (su3Haar.prod su3Haar) :=
        b_cont_int_of (su3Haar.prod su3Haar) ((cR₂.comp (cW2 u₁)).pow 2)
      rw [integral_prod _ hiF2]
      have hin2 (u₂ : G3) : (∫ u₃, (R₂ (W u₁ u₂ u₃)) ^ 2 ∂su3Haar) = ∫ g : G3, (R₂ g) ^ 2 ∂su3Haar := by
        simpa [W, op, mul_one] using b_haar_op_left_right inv₃ (fun g => (R₂ g) ^ 2) (v * op inv₁ u₁ * op inv₂ u₂) 1
      simp_rw [hin2, integral_const, probReal_univ, one_smul]
    simp_rw [hin1, integral_const, probReal_univ, one_smul]
  have hG3_sq : (∫ p : G3 × G3 × G3, (ρ₃ p.2.2 * ρ₂ p.2.1 * ρ₁ p.1) ^ 2 ∂μ3) =
      (∫ u₁, (ρ₁ u₁) ^ 2 ∂su3Haar) * (∫ u₂, (ρ₂ u₂) ^ 2 ∂su3Haar) * (∫ u₃, (ρ₃ u₃) ^ 2 ∂su3Haar) := by
    have hiG3 : Integrable (fun p : G3 × G3 × G3 => (ρ₃ p.2.2 * ρ₂ p.2.1 * ρ₁ p.1) ^ 2) μ3 :=
      b_cont_int_of μ3 (cG3.pow 2)
    rw [integral_prod _ hiG3]
    have hin1 (u₁ : G3) : (∫ p : G3 × G3, (ρ₃ p.2 * ρ₂ p.1 * ρ₁ u₁) ^ 2 ∂(su3Haar.prod su3Haar)) =
        (ρ₁ u₁) ^ 2 * ((∫ u₂, (ρ₂ u₂) ^ 2 ∂su3Haar) * (∫ u₃, (ρ₃ u₃) ^ 2 ∂su3Haar)) := by
      have hiG2 : Integrable (fun p : G3 × G3 => (ρ₃ p.2 * ρ₂ p.1 * ρ₁ u₁) ^ 2) (su3Haar.prod su3Haar) :=
        b_cont_int_of (su3Haar.prod su3Haar) ((((cρ₃.comp continuous_snd).mul (cρ₂.comp continuous_fst)).mul continuous_const).pow 2)
      rw [integral_prod _ hiG2]
      have hpt (u₂ u₃ : G3) : (ρ₃ u₃ * ρ₂ u₂ * ρ₁ u₁) ^ 2 = (ρ₁ u₁) ^ 2 * ((ρ₂ u₂) ^ 2 * (ρ₃ u₃) ^ 2) := by ring
      simp_rw [hpt, integral_const_mul, integral_mul_const]
    simp_rw [hin1, integral_mul_const]; ring
  rw [hF3_sq, hG3_sq] at hcs
  exact hcs

set_option maxHeartbeats 1200000 in
/-- **THEOREM 2.1 (EXACT TRIPLE-PRODUCT HAAR-CANCELLATION LEMMA ON `SU(3)³`):**
For ANY three 5-staple tilted measures `ν₁, ν₂, ν₃` at `0 < β ≤ 1 / 2`, ANY orientations
`inv₁ inv₂ inv₃ : Bool`, ANY plaquette coupling `0 ≤ a ≤ β / 3`, and ANY `v : G3`:
  `|Z₃(v) - Z_Haar(a)| ≤ blockDSEps3 β`! -/
theorem su3_triple_product_haar_cancel
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {β a : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2) (ha0 : 0 ≤ a) (ha : a ≤ β / 3)
    (w₁ : ι₁ → ℝ) (hw₁ : ∀ i, 0 ≤ w₁ i) (hs₁ : ∑ i, w₁ i ≤ 5) (S₁ : ι₁ → G3)
    (w₂ : ι₂ → ℝ) (hw₂ : ∀ i, 0 ≤ w₂ i) (hs₂ : ∑ i, w₂ i ≤ 5) (S₂ : ι₂ → G3)
    (w₃ : ι₃ → ℝ) (hw₃ : ∀ i, 0 ≤ w₃ i) (hs₃ : ∑ i, w₃ i ≤ 5) (S₃ : ι₃ → G3)
    (inv₁ inv₂ inv₃ : Bool) (v : G3) :
    let h₁ : G3 → ℝ := fun u => (β / 3) * (su3Mat u * ∑ i, w₁ i • su3Mat (S₁ i)).trace.re
    let h₂ : G3 → ℝ := fun u => (β / 3) * (su3Mat u * ∑ i, w₂ i • su3Mat (S₂ i)).trace.re
    let h₃ : G3 → ℝ := fun u => (β / 3) * (su3Mat u * ∑ i, w₃ i • su3Mat (S₃ i)).trace.re
    let ν₁ : Measure G3 := su3Haar.tilted h₁
    let ν₂ : Measure G3 := su3Haar.tilted h₂
    let ν₃ : Measure G3 := su3Haar.tilted h₃
    let op : Bool → G3 → G3 := fun b u => if b then u⁻¹ else u
    |(∫ u₁, ∫ u₂, ∫ u₃, Real.exp (a * (su3Mat (v * op inv₁ u₁ * op inv₂ u₂ * op inv₃ u₃)).trace.re) ∂ν₃ ∂ν₂ ∂ν₁) -
      (∫ W : G3, Real.exp (a * (su3Mat W).trace.re) ∂su3Haar)| ≤ blockDSEps3 β := by
  intro h₁ h₂ h₃ ν₁ ν₂ ν₃ op
  have ch₁ : Continuous h₁ :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have ch₂ : Continuous h₂ :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have ch₃ : Continuous h₃ :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  haveI : IsProbabilityMeasure ν₁ := isProbabilityMeasure_tilted (b_cont_int (Real.continuous_exp.comp ch₁))
  haveI : IsProbabilityMeasure ν₂ := isProbabilityMeasure_tilted (b_cont_int (Real.continuous_exp.comp ch₂))
  haveI : IsProbabilityMeasure ν₃ := isProbabilityMeasure_tilted (b_cont_int (Real.continuous_exp.comp ch₃))
  have cop (b : Bool) : Continuous (op b) := by cases b <;> [exact continuous_id; exact continuous_inv]
  let W : G3 → G3 → G3 → G3 := fun u₁ u₂ u₃ => v * op inv₁ u₁ * op inv₂ u₂ * op inv₃ u₃
  let R₂ : G3 → ℝ := fun g => Real.exp (a * (su3Mat g).trace.re) - 1 - a * (su3Mat g).trace.re
  have cR₂ : Continuous R₂ :=
    ((Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp su3Mat_continuous.matrix_trace))).sub
      continuous_const).sub (continuous_const.mul (Complex.continuous_re.comp su3Mat_continuous.matrix_trace))
  have cW3 : Continuous (fun p : G3 × G3 × G3 => W p.1 p.2.1 p.2.2) :=
    (((continuous_const.mul ((cop inv₁).comp continuous_fst)).mul
      ((cop inv₂).comp (continuous_fst.comp continuous_snd))).mul
      ((cop inv₃).comp (continuous_snd.comp continuous_snd)))
  have hsplit_int :
      (∫ u₁, ∫ u₂, ∫ u₃, Real.exp (a * (su3Mat (W u₁ u₂ u₃)).trace.re) ∂ν₃ ∂ν₂ ∂ν₁) -
        (∫ g : G3, Real.exp (a * (su3Mat g).trace.re) ∂su3Haar) =
      (∫ u₁, ∫ u₂, ∫ u₃, a * (su3Mat (W u₁ u₂ u₃)).trace.re ∂ν₃ ∂ν₂ ∂ν₁) +
      ((∫ u₁, ∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) ∂ν₃ ∂ν₂ ∂ν₁) - (∫ g : G3, R₂ g ∂su3Haar)) := by
    have hZ_R2 : (∫ g : G3, Real.exp (a * (su3Mat g).trace.re) ∂su3Haar) = 1 + ∫ g : G3, R₂ g ∂su3Haar := by
      have hpt (g : G3) : Real.exp (a * (su3Mat g).trace.re) = (1 + a * (su3Mat g).trace.re) + R₂ g := by
        dsimp only [R₂]; ring
      simp_rw [hpt]
      have i1 : Integrable (fun _ : G3 => (1 : ℝ)) su3Haar := integrable_const _
      have i2 : Integrable (fun g : G3 => a * (su3Mat g).trace.re) su3Haar :=
        b_cont_int (continuous_const.mul (Complex.continuous_re.comp su3Mat_continuous.matrix_trace))
      have i12 : Integrable (fun g : G3 => 1 + a * (su3Mat g).trace.re) su3Haar := i1.add i2
      rw [integral_add i12 (b_cont_int cR₂), integral_add i1 i2,
        integral_const, probReal_univ, one_smul, integral_const_mul, b_haar_re_trace_zero, mul_zero, add_zero]
    have hpt3 (u₁ u₂ u₃ : G3) : Real.exp (a * (su3Mat (W u₁ u₂ u₃)).trace.re) =
        (1 + a * (su3Mat (W u₁ u₂ u₃)).trace.re) + R₂ (W u₁ u₂ u₃) := by dsimp only [R₂]; ring
    have cW2 (u₁ : G3) : Continuous (fun p : G3 × G3 => W u₁ p.1 p.2) :=
      (continuous_const.mul ((cop inv₂).comp continuous_fst)).mul ((cop inv₃).comp continuous_snd)
    have cInt3_lin (u₁ : G3) : Continuous (fun u₂ => ∫ u₃, a * (su3Mat (W u₁ u₂ u₃)).trace.re ∂ν₃) := by
      have hunc : Continuous (Function.uncurry fun u₂ u₃ : G3 => a * (su3Mat (W u₁ u₂ u₃)).trace.re) :=
        continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.comp (cW2 u₁)).matrix_trace))
      simpa only [MeasureTheory.setIntegral_univ] using continuous_parametric_integral_of_continuous hunc isCompact_univ
    have cInt3_R (u₁ : G3) : Continuous (fun u₂ => ∫ u₃, R₂ (W u₁ u₂ u₃) ∂ν₃) := by
      have hunc : Continuous (Function.uncurry fun u₂ u₃ : G3 => R₂ (W u₁ u₂ u₃)) :=
        cR₂.comp (cW2 u₁)
      simpa only [MeasureTheory.setIntegral_univ] using continuous_parametric_integral_of_continuous hunc isCompact_univ
    have cInt2_lin : Continuous (fun u₁ => ∫ u₂, ∫ u₃, a * (su3Mat (W u₁ u₂ u₃)).trace.re ∂ν₃ ∂ν₂) := by
      have hunc : Continuous (Function.uncurry fun (u₁ : G3) (p : G3 × G3) => a * (su3Mat (W u₁ p.1 p.2)).trace.re) :=
        continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.comp cW3).matrix_trace))
      have hrew : (fun u₁ => ∫ u₂, ∫ u₃, a * (su3Mat (W u₁ u₂ u₃)).trace.re ∂ν₃ ∂ν₂) =
          fun u₁ => ∫ p : G3 × G3, a * (su3Mat (W u₁ p.1 p.2)).trace.re ∂(ν₂.prod ν₃) :=
        funext fun u₁ => (integral_prod _ (b_cont_int_of (ν₂.prod ν₃)
          (continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.comp (cW2 u₁)).matrix_trace))))).symm
      rw [hrew]
      simpa only [MeasureTheory.setIntegral_univ] using continuous_parametric_integral_of_continuous hunc isCompact_univ
    have cInt2_R : Continuous (fun u₁ => ∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) ∂ν₃ ∂ν₂) := by
      have hunc : Continuous (Function.uncurry fun (u₁ : G3) (p : G3 × G3) => R₂ (W u₁ p.1 p.2)) :=
        cR₂.comp cW3
      have hrew : (fun u₁ => ∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) ∂ν₃ ∂ν₂) =
          fun u₁ => ∫ p : G3 × G3, R₂ (W u₁ p.1 p.2) ∂(ν₂.prod ν₃) :=
        funext fun u₁ => (integral_prod _ (b_cont_int_of (ν₂.prod ν₃) (cR₂.comp (cW2 u₁)))).symm
      rw [hrew]
      simpa only [MeasureTheory.setIntegral_univ] using continuous_parametric_integral_of_continuous hunc isCompact_univ
    have hstep3 (u₁ u₂ : G3) :
        (∫ u₃, Real.exp (a * (su3Mat (W u₁ u₂ u₃)).trace.re) ∂ν₃) =
          1 + (∫ u₃, a * (su3Mat (W u₁ u₂ u₃)).trace.re ∂ν₃) + (∫ u₃, R₂ (W u₁ u₂ u₃) ∂ν₃) := by
      simp_rw [hpt3]
      have il : Integrable (fun u₃ => a * (su3Mat (W u₁ u₂ u₃)).trace.re) ν₃ :=
        b_cont_int_of ν₃ (continuous_const.mul (Complex.continuous_re.comp
          ((su3Mat_continuous.comp (continuous_const.mul (cop inv₃))).matrix_trace)))
      have i1l : Integrable (fun u₃ => 1 + a * (su3Mat (W u₁ u₂ u₃)).trace.re) ν₃ := (integrable_const _).add il
      have ir : Integrable (fun u₃ => R₂ (W u₁ u₂ u₃)) ν₃ := b_cont_int_of ν₃ (cR₂.comp (continuous_const.mul (cop inv₃)))
      rw [integral_add i1l ir, integral_add (integrable_const _) il,
        integral_const, probReal_univ, one_smul]
    have hstep2 (u₁ : G3) :
        (∫ u₂, ∫ u₃, Real.exp (a * (su3Mat (W u₁ u₂ u₃)).trace.re) ∂ν₃ ∂ν₂) =
          1 + (∫ u₂, ∫ u₃, a * (su3Mat (W u₁ u₂ u₃)).trace.re ∂ν₃ ∂ν₂) +
            (∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) ∂ν₃ ∂ν₂) := by
      simp_rw [hstep3]
      have il2 : Integrable (fun u₂ => ∫ u₃, a * (su3Mat (W u₁ u₂ u₃)).trace.re ∂ν₃) ν₂ := b_cont_int_of ν₂ (cInt3_lin u₁)
      have i1l2 : Integrable (fun u₂ => 1 + ∫ u₃, a * (su3Mat (W u₁ u₂ u₃)).trace.re ∂ν₃) ν₂ := (integrable_const _).add il2
      have ir2 : Integrable (fun u₂ => ∫ u₃, R₂ (W u₁ u₂ u₃) ∂ν₃) ν₂ := b_cont_int_of ν₂ (cInt3_R u₁)
      rw [integral_add i1l2 ir2, integral_add (integrable_const _) il2, integral_const, probReal_univ, one_smul]
    simp_rw [hstep2]
    have il1 : Integrable (fun u₁ => ∫ u₂, ∫ u₃, a * (su3Mat (W u₁ u₂ u₃)).trace.re ∂ν₃ ∂ν₂) ν₁ := b_cont_int_of ν₁ cInt2_lin
    have i1l1 : Integrable (fun u₁ => 1 + ∫ u₂, ∫ u₃, a * (su3Mat (W u₁ u₂ u₃)).trace.re ∂ν₃ ∂ν₂) ν₁ := (integrable_const _).add il1
    have ir1 : Integrable (fun u₁ => ∫ u₂, ∫ u₃, R₂ (W u₁ u₂ u₃) ∂ν₃ ∂ν₂) ν₁ := b_cont_int_of ν₁ cInt2_R
    rw [integral_add i1l1 ir1, integral_add (integrable_const _) il1, integral_const, probReal_univ, one_smul, hZ_R2]
    ring
  rw [hsplit_int]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · let E₁ : M3 := if inv₁ then star (su3MeanMat ν₁) else su3MeanMat ν₁
    let E₂ : M3 := if inv₂ then star (su3MeanMat ν₂) else su3MeanMat ν₂
    let E₃ : M3 := if inv₃ then star (su3MeanMat ν₃) else su3MeanMat ν₃
    have heval_lin : (∫ u₁, ∫ u₂, ∫ u₃, a * (su3Mat (W u₁ u₂ u₃)).trace.re ∂ν₃ ∂ν₂ ∂ν₁) =
        a * (su3Mat v * E₁ * E₂ * E₃).trace.re := by
      have hmatW (u₁ u₂ u₃ : G3) : su3Mat (W u₁ u₂ u₃) =
          su3Mat v * su3Mat (op inv₁ u₁) * su3Mat (op inv₂ u₂) * su3Mat (op inv₃ u₃) := rfl
      simp_rw [hmatW, integral_const_mul]
      have h3 (u₁ u₂ : G3) : (∫ u₃, (su3Mat v * su3Mat (op inv₁ u₁) * su3Mat (op inv₂ u₂) * su3Mat (op inv₃ u₃)).trace.re ∂ν₃) =
          (su3Mat v * su3Mat (op inv₁ u₁) * su3Mat (op inv₂ u₂) * E₃).trace.re := by
        simpa [Matrix.mul_one, op, E₃] using b_lin_eq_mat inv₃ ν₃ (su3Mat v * su3Mat (op inv₁ u₁) * su3Mat (op inv₂ u₂)) (1 : M3)
      simp_rw [h3]
      have h2 (u₁ : G3) : (∫ u₂, (su3Mat v * su3Mat (op inv₁ u₁) * su3Mat (op inv₂ u₂) * E₃).trace.re ∂ν₂) =
          (su3Mat v * su3Mat (op inv₁ u₁) * E₂ * E₃).trace.re :=
        b_lin_eq_mat inv₂ ν₂ (su3Mat v * su3Mat (op inv₁ u₁)) E₃
      simp_rw [h2]
      congr 1
      simpa [Matrix.mul_assoc, op, E₁] using b_lin_eq_mat inv₁ ν₁ (su3Mat v) (E₂ * E₃)
    rw [heval_lin, abs_mul, abs_of_nonneg ha0]
    have hE1 : ∀ x y : Fin 3 → ℂ, ‖∑ i, ∑ j, conj (x i) * E₁ i j * y j‖ ≤
        blockDSMeanOp β * Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ j, ‖y j‖ ^ 2) := by
      dsimp only [E₁]; split_ifs
      · exact b_op_bound_star _ (su3_casimir_mean_op_bound hβ (by linarith) w₁ hw₁ hs₁ S₁)
      · exact su3_casimir_mean_op_bound hβ (by linarith) w₁ hw₁ hs₁ S₁
    have hE2 : ∀ x y : Fin 3 → ℂ, ‖∑ i, ∑ j, conj (x i) * E₂ i j * y j‖ ≤
        blockDSMeanOp β * Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ j, ‖y j‖ ^ 2) := by
      dsimp only [E₂]; split_ifs
      · exact b_op_bound_star _ (su3_casimir_mean_op_bound hβ (by linarith) w₂ hw₂ hs₂ S₂)
      · exact su3_casimir_mean_op_bound hβ (by linarith) w₂ hw₂ hs₂ S₂
    have hE3 : ∀ x y : Fin 3 → ℂ, ‖∑ i, ∑ j, conj (x i) * E₃ i j * y j‖ ≤
        blockDSMeanOp β * Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ j, ‖y j‖ ^ 2) := by
      dsimp only [E₃]; split_ifs
      · exact b_op_bound_star _ (su3_casimir_mean_op_bound hβ (by linarith) w₃ hw₃ hs₃ S₃)
      · exact su3_casimir_mean_op_bound hβ (by linarith) w₃ hw₃ hs₃ S₃
    have htr3 := su3_three_op_trace_bound (blockDSMeanOp_nonneg hβ) E₁ E₂ E₃ hE1 hE2 hE3 v
    calc a * |(su3Mat v * E₁ * E₂ * E₃).trace.re|
        ≤ (β / 3) * (3 * (blockDSMeanOp β) ^ 3) := mul_le_mul ha htr3 (abs_nonneg _) (by positivity)
      _ = β * (blockDSMeanOp β) ^ 3 := by ring
  · have hrc := b_triple_R2_cancel ch₁ ch₂ ch₃ cR₂ inv₁ inv₂ inv₃ v
    have hρ1 := b_rho_sq_bound hβ hβhalf w₁ hw₁ hs₁ S₁
    have hρ2 := b_rho_sq_bound hβ hβhalf w₂ hw₂ hs₂ S₂
    have hρ3 := b_rho_sq_bound hβ hβhalf w₃ hw₃ hs₃ S₃
    have hR2_le := su3_haar_R2_sq_bound hβ hβhalf ha0 ha
    have hD_nn : 0 ≤ Z2JensHi ((5 / 6 : ℝ) * β) - 1 := sub_nonneg.mpr (Z2JensHi_ge_one (by positivity))
    have hG3_le : (∫ u₁, (Real.exp (h₁ u₁) / (∫ u, Real.exp (h₁ u) ∂su3Haar) - 1) ^ 2 ∂su3Haar) *
        (∫ u₂, (Real.exp (h₂ u₂) / (∫ u, Real.exp (h₂ u) ∂su3Haar) - 1) ^ 2 ∂su3Haar) *
        (∫ u₃, (Real.exp (h₃ u₃) / (∫ u, Real.exp (h₃ u) ∂su3Haar) - 1) ^ 2 ∂su3Haar) ≤
        (Z2JensHi ((5 / 6 : ℝ) * β) - 1) ^ 3 := by
      have h12 := mul_le_mul hρ1 hρ2 (integral_nonneg fun _ => sq_nonneg _) hD_nn
      have h123 := mul_le_mul h12 hρ3 (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg hD_nn hD_nn)
      linarith [show (Z2JensHi ((5 / 6 : ℝ) * β) - 1) * (Z2JensHi ((5 / 6 : ℝ) * β) - 1) *
          (Z2JensHi ((5 / 6 : ℝ) * β) - 1) = (Z2JensHi ((5 / 6 : ℝ) * β) - 1) ^ 3 by ring]
    have hsqrt_pow3 : Real.sqrt ((Z2JensHi ((5 / 6 : ℝ) * β) - 1) ^ 3) =
        (Real.sqrt (Z2JensHi ((5 / 6 : ℝ) * β) - 1)) ^ 3 := by
      rw [show (Z2JensHi ((5 / 6 : ℝ) * β) - 1) ^ 3 =
          ((Real.sqrt (Z2JensHi ((5 / 6 : ℝ) * β) - 1)) ^ 3) ^ 2 by
        rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hD_nn],
        Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) 3)]
    exact hrc.trans (mul_le_mul (Real.sqrt_le_sqrt hR2_le)
      ((Real.sqrt_le_sqrt hG3_le).trans_eq hsqrt_pow3) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-! ## 3. Exact Marginal `W₁` Perturbation Bound (`c_marg(β)`) -/

/-- Exact 5-staple single-slot coupling `c₅(β) := (6 / 5) * (su3RowW1Tight (5 β / 6) / 14)`. -/
def blockDSC5 (β : ℝ) : ℝ :=
  (6 / 5 : ℝ) * (su3RowW1Tight ((5 / 6 : ℝ) * β) / 14)

/-- Exact 6-staple single-slot coupling `c₆(β) := su3RowW1Tight β / 14`. -/
def blockDSC6 (β : ℝ) : ℝ :=
  su3RowW1Tight β / 14

/-- Exact `L²` standard-deviation envelope `sd_Δ(β)` on 5-staple linear perturbations. -/
def blockDSSDDelta (β : ℝ) : ℝ :=
  (β / 3 : ℝ) * Real.sqrt (Real.sqrt (Z2JensHi ((5 / 6 : ℝ) * β) / 12))

/-- Exact marginal single-slot `W₁` coupling `c_marg(β)` incorporating the `Z₃(v)` tilt! -/
def blockDSCMarg (β : ℝ) : ℝ :=
  blockDSC5 β + 3 * (blockDSEps3 β / (1 - blockDSEps3 β)) * blockDSSDDelta β

/-- Exact 4-edge spatial-plaquette true-joint Block-DS contraction constant `blockDSPlaqAlpha β`! -/
def blockDSPlaqAlpha (β : ℝ) : ℝ :=
  11 * blockDSCMarg β * (1 + 3 * blockDSC6 β / (1 - 2 * blockDSC6 β))

/-- **THEOREM 3.1 (EXACT MARGINAL COVARIANCE BOUND UNDER `h₅ + log Z₃`):**
For `μ = su3Haar.tilted (h₅ + log Z₃)` where `h₅` has `∑ w_i ≤ 5` external staples and
`|Z₃(v) - Z₀| ≤ blockDSEps3 β < 1 ≤ Z₀`, every `L`-Frobenius-Lipschitz `f : G3 → ℝ` satisfies
  `|Cov_μ(f, Δ_A)| ≤ L * ‖A‖_F * blockDSCMarg β`! -/
theorem su3_plaq_marginal_cov_bound {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2)
    (heps : blockDSEps3 β < 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 5) (S : ι → G3)
    {Z₃ : G3 → ℝ} (cZ₃ : Continuous Z₃) {Z₀ : ℝ} (hZ₀ : 1 ≤ Z₀)
    (hZ₃_bd : ∀ v : G3, |Z₃ v - Z₀| ≤ blockDSEps3 β)
    (A : M3) {L : ℝ} (hL : 0 ≤ L)
    {f : G3 → ℝ} (hLip : ∀ u v : G3, |f u - f v| ≤ L * ‖su3Mat u - su3Mat v‖) :
    let M : M3 := ∑ i, w i • su3Mat (S i)
    let h₅ : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    let Δ : G3 → ℝ := fun v => (β / 3) * (su3Mat v * A).trace.re
    let μ : Measure G3 := su3Haar.tilted (fun v => h₅ v + Real.log (Z₃ v))
    |(∫ v, f v * Δ v ∂μ) - (∫ v, f v ∂μ) * (∫ v, Δ v ∂μ)| ≤ L * ‖A‖ * blockDSCMarg β := by
  intro M h₅ Δ μ
  have cf : Continuous f := b_frob_lip_continuous hLip
  have ch₅ : Continuous h₅ :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have cΔ : Continuous Δ :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have hZ₃_pos (v : G3) : 0 < Z₃ v := by linarith [(abs_le.mp (hZ₃_bd v)).1]
  have clogZ : Continuous (fun v => Real.log (Z₃ v)) := cZ₃.log fun v => (hZ₃_pos v).ne'
  have ch₅Z : Continuous (fun v => h₅ v + Real.log (Z₃ v)) := ch₅.add clogZ
  let ν₅ : Measure G3 := su3Haar.tilted h₅
  haveI : IsProbabilityMeasure ν₅ := isProbabilityMeasure_tilted (b_cont_int (Real.continuous_exp.comp ch₅))
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_tilted (b_cont_int (Real.continuous_exp.comp ch₅Z))
  set mZ : ℝ := ∫ v, Z₃ v ∂ν₅
  have hmZ_lo : Z₀ - blockDSEps3 β ≤ mZ := by
    calc Z₀ - blockDSEps3 β = ∫ _v, (Z₀ - blockDSEps3 β) ∂ν₅ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ v, Z₃ v ∂ν₅ := integral_mono (integrable_const _) (b_cont_int_of ν₅ cZ₃)
            fun v => by linarith [(abs_le.mp (hZ₃_bd v)).1]
  have hmZ_pos : 0 < mZ := by linarith
  let g : G3 → ℝ := fun v => Z₃ v / mZ
  have cg : Continuous g := cZ₃.div_const mZ
  have hμ_eq (φ : G3 → ℝ) : ∫ v, φ v ∂μ = ∫ v, g v * φ v ∂ν₅ := by
    dsimp only [μ, ν₅]
    rw [b_integral_tilted_eq ch₅Z, b_integral_tilted_eq ch₅]
    have hexp (v : G3) : Real.exp (h₅ v + Real.log (Z₃ v)) = Real.exp (h₅ v) * Z₃ v := by
      rw [Real.exp_add, Real.exp_log (hZ₃_pos v)]
    simp_rw [hexp]
    have hZ5_pos : 0 < ∫ v, Real.exp (h₅ v) ∂su3Haar := b_integral_exp_pos ch₅
    have hmZ_eq : mZ = (∫ v, Real.exp (h₅ v) * Z₃ v ∂su3Haar) / (∫ v, Real.exp (h₅ v) ∂su3Haar) :=
      b_integral_tilted_eq ch₅
    have hpt (v : G3) : Real.exp (h₅ v) * (g v * φ v) = (Real.exp (h₅ v) * Z₃ v * φ v) / mZ := by
      dsimp only [g]; ring
    simp_rw [hpt, integral_div]
    have hnum_ne : (∫ v, Real.exp (h₅ v) * Z₃ v ∂su3Haar) ≠ 0 := by
      have hpos := mul_pos hmZ_pos hZ5_pos
      rw [hmZ_eq, div_mul_cancel₀ _ hZ5_pos.ne'] at hpos; exact hpos.ne'
    rw [hmZ_eq]; field_simp [hZ5_pos.ne', hnum_ne]
  have hg_int : ∫ v, g v ∂ν₅ = 1 := by dsimp only [g]; rw [integral_div, div_self hmZ_pos.ne']
  obtain ⟨u_min, _, hu_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cf.continuousOn
  obtain ⟨u_max, _, hu_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cf.continuousOn
  set M_f : ℝ := (f u_min + f u_max) / 2
  have hf_mid (v : G3) : |f v - M_f| ≤ (3 / 2 : ℝ) * L := by
    have hlo : f u_min ≤ f v := hu_min (Set.mem_univ v)
    have hhi : f v ≤ f u_max := hu_max (Set.mem_univ v)
    have hosc : f u_max - f u_min ≤ 3 * L :=
      ((le_abs_self _).trans (hLip u_max u_min)).trans (by nlinarith [su3_frobenius_diam_le_three u_max u_min, hL])
    rw [abs_le]; constructor <;> dsimp only [M_f] <;> linarith
  set m_μ : ℝ := ∫ v, f v ∂μ
  have hm_mid : |M_f - m_μ| ≤ (3 / 2 : ℝ) * L := by
    have hsub : M_f - m_μ = ∫ v, (M_f - f v) ∂μ := by
      rw [integral_sub (integrable_const _) (b_cont_int_of μ cf), integral_const, probReal_univ, one_smul]
    rw [hsub]
    calc |∫ v, (M_f - f v) ∂μ| ≤ ∫ v, |M_f - f v| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _v, (3 / 2 : ℝ) * L ∂μ := integral_mono (b_cont_int_of μ (continuous_const.sub cf).abs)
            (integrable_const _) fun v => by rw [abs_sub_comm]; exact hf_mid v
      _ = (3 / 2 : ℝ) * L := by rw [integral_const, probReal_univ, one_smul]
  set mΔ : ℝ := ∫ v, Δ v ∂ν₅
  have hcov_id :
      (∫ v, f v * Δ v ∂μ) - m_μ * (∫ v, Δ v ∂μ) =
        ((∫ v, f v * Δ v ∂ν₅) - (∫ v, f v ∂ν₅) * mΔ) +
        (∫ v, (f v - M_f) * (g v - 1) * (Δ v - mΔ) ∂ν₅) +
        (M_f - m_μ) * (∫ v, (g v - 1) * (Δ v - mΔ) ∂ν₅) := by
    have h0 : ∫ v, (f v - m_μ) * g v ∂ν₅ = 0 := by
      have hrew : (∫ v, (f v - m_μ) * g v ∂ν₅) = (∫ v, g v * f v ∂ν₅) - m_μ * (∫ v, g v ∂ν₅) := by
        have hpt (v : G3) : (f v - m_μ) * g v = g v * f v - m_μ * g v := by ring
        simp_rw [hpt]
        have i1 : Integrable (fun v => g v * f v) ν₅ := b_cont_int_of ν₅ (cg.mul cf)
        have i2 : Integrable (fun v => m_μ * g v) ν₅ := b_cont_int_of ν₅ (continuous_const.mul cg)
        rw [integral_sub i1 i2, integral_const_mul]
      rw [hrew, ← hμ_eq f, hg_int, mul_one, sub_self]
    have hL_eq : (∫ v, f v * Δ v ∂μ) - m_μ * (∫ v, Δ v ∂μ) = ∫ v, (f v - m_μ) * g v * (Δ v - mΔ) ∂ν₅ := by
      rw [hμ_eq (fun v => f v * Δ v), hμ_eq Δ]
      have hpt (v : G3) : (f v - m_μ) * g v * (Δ v - mΔ) =
          (g v * (f v * Δ v) - m_μ * (g v * Δ v)) - mΔ * ((f v - m_μ) * g v) := by ring
      simp_rw [hpt]
      have i1 : Integrable (fun v => g v * (f v * Δ v)) ν₅ := b_cont_int_of ν₅ (cg.mul (cf.mul cΔ))
      have i2 : Integrable (fun v => m_μ * (g v * Δ v)) ν₅ := b_cont_int_of ν₅ (continuous_const.mul (cg.mul cΔ))
      have i12 : Integrable (fun v => g v * (f v * Δ v) - m_μ * (g v * Δ v)) ν₅ := i1.sub i2
      have i3 : Integrable (fun v => mΔ * ((f v - m_μ) * g v)) ν₅ :=
        b_cont_int_of ν₅ (continuous_const.mul ((cf.sub continuous_const).mul cg))
      rw [integral_sub i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul, h0, mul_zero, sub_zero]
    have hR1 : (∫ v, f v * Δ v ∂ν₅) - (∫ v, f v ∂ν₅) * mΔ = ∫ v, (f v - m_μ) * (Δ v - mΔ) ∂ν₅ := by
      have hpt (v : G3) : (f v - m_μ) * (Δ v - mΔ) =
          (f v * Δ v - mΔ * f v) - m_μ * (Δ v - mΔ) := by ring
      simp_rw [hpt]
      have hd0 : ∫ v, (Δ v - mΔ) ∂ν₅ = 0 := by
        rw [integral_sub (b_cont_int_of ν₅ cΔ) (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
      have i1 : Integrable (fun v => f v * Δ v) ν₅ := b_cont_int_of ν₅ (cf.mul cΔ)
      have i2 : Integrable (fun v => mΔ * f v) ν₅ := b_cont_int_of ν₅ (continuous_const.mul cf)
      have i12 : Integrable (fun v => f v * Δ v - mΔ * f v) ν₅ := i1.sub i2
      have i3 : Integrable (fun v => m_μ * (Δ v - mΔ)) ν₅ := b_cont_int_of ν₅ (continuous_const.mul (cΔ.sub continuous_const))
      rw [integral_sub i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul, hd0, mul_zero, sub_zero]; ring
    rw [hL_eq, hR1, ← integral_const_mul]
    have j1 : Integrable (fun v => (f v - m_μ) * (Δ v - mΔ)) ν₅ :=
      b_cont_int_of ν₅ ((cf.sub continuous_const).mul (cΔ.sub continuous_const))
    have j2 : Integrable (fun v => (f v - M_f) * (g v - 1) * (Δ v - mΔ)) ν₅ :=
      b_cont_int_of ν₅ (((cf.sub continuous_const).mul (cg.sub continuous_const)).mul (cΔ.sub continuous_const))
    have j12 : Integrable (fun v => (f v - m_μ) * (Δ v - mΔ) + (f v - M_f) * (g v - 1) * (Δ v - mΔ)) ν₅ := j1.add j2
    have j3 : Integrable (fun v => (M_f - m_μ) * ((g v - 1) * (Δ v - mΔ))) ν₅ :=
      b_cont_int_of ν₅ (continuous_const.mul ((cg.sub continuous_const).mul (cΔ.sub continuous_const)))
    rw [← integral_add j1 j2, ← integral_add j12 j3]
    exact integral_congr_ae (.of_forall fun v => by ring)
  rw [hcov_id]
  have hT1 : |(∫ v, f v * Δ v ∂ν₅) - (∫ v, f v ∂ν₅) * mΔ| ≤ L * ‖A‖ * blockDSC5 β := by
    let w' : ι → ℝ := fun i => (6 / 5 : ℝ) * w i
    let A' : M3 := (6 / 5 : ℝ) • A
    have hβ5 : 0 < (5 / 6 : ℝ) * β := by positivity
    have hβ5_half : (5 / 6 : ℝ) * β ≤ 1 / 2 := by linarith
    have hw' : ∀ i, 0 ≤ w' i := fun i => mul_nonneg (by norm_num) (hw i)
    have hsum' : ∑ i, w' i ≤ 6 := by dsimp [w']; rw [← Finset.mul_sum]; linarith
    have h5_eq : (fun v : G3 => ((5 / 6 : ℝ) * β / 3) * (su3Mat v * ∑ i, w' i • su3Mat (S i)).trace.re) = h₅ := by
      funext v; dsimp only [h₅, M, w']
      have hsm : (∑ i, ((6 / 5 : ℝ) * w i) • su3Mat (S i)) = (6 / 5 : ℝ) • ∑ i, w i • su3Mat (S i) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [mul_smul]
      rw [hsm, Matrix.mul_smul, b_real_smul_trace_re]; ring
    have hΔ_pt (v : G3) : ((5 / 6 : ℝ) * β / 3) * (su3Mat v * A').trace.re = Δ v := by
      dsimp only [Δ, A']; rw [Matrix.mul_smul, b_real_smul_trace_re]; ring
    have hcov5 := su3_w1_tight_cov_bound hβ5 hβ5_half w' hw' hsum' S A' hL hLip
    dsimp only at hcov5
    rw [h5_eq] at hcov5
    simp_rw [hΔ_pt] at hcov5
    have hM'u : 0 ≤ ‖∑ i, w' i • su3Mat (S i)‖ ^ 2 / 36 ∧ ‖∑ i, w' i • su3Mat (S i)‖ ^ 2 / 36 ≤ 3 := by
      constructor
      · positivity
      · have hMn : ‖∑ i, w' i • su3Mat (S i)‖ ≤ 6 * Real.sqrt 3 := by
          calc ‖∑ i, w' i • su3Mat (S i)‖ ≤ ∑ i, ‖w' i • su3Mat (S i)‖ := norm_sum_le _ _
            _ = (∑ i, w' i) * Real.sqrt 3 := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by
                    rw [norm_smul, Real.norm_of_nonneg (hw' i), b_su3Mat_norm]
            _ ≤ 6 * Real.sqrt 3 := mul_le_mul_of_nonneg_right hsum' (Real.sqrt_nonneg _)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hMn 2
        rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith
    have hsup := su3RowW1TightAt_le_su3RowW1Tight hβ5 hβ5_half hM'u.1 hM'u.2
    have hA'_norm : ‖A'‖ = (6 / 5 : ℝ) * ‖A‖ := by
      dsimp only [A']; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    rw [hA'_norm] at hcov5
    refine hcov5.trans ?_
    unfold blockDSC5
    have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsup (by norm_num : (0 : ℝ) ≤ 14))
      (mul_nonneg hL (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5) (norm_nonneg A)))
    linarith
  have hg_l2 : Real.sqrt (∫ v, (g v - 1) ^ 2 ∂ν₅) ≤ blockDSEps3 β / (1 - blockDSEps3 β) := by
    have hvar : ∫ v, (g v - 1) ^ 2 ∂ν₅ ≤ (blockDSEps3 β / mZ) ^ 2 := by
      have h1 : ∫ v, (Z₃ v - mZ) ^ 2 ∂ν₅ ≤ ∫ v, (Z₃ v - Z₀) ^ 2 ∂ν₅ := by
        have hid : ∫ v, (Z₃ v - Z₀) ^ 2 ∂ν₅ = (∫ v, (Z₃ v - mZ) ^ 2 ∂ν₅) + (mZ - Z₀) ^ 2 := by
          have hpt (v : G3) : (Z₃ v - Z₀) ^ 2 = (Z₃ v - mZ) ^ 2 + 2 * (mZ - Z₀) * (Z₃ v - mZ) + (mZ - Z₀) ^ 2 := by ring
          simp_rw [hpt]
          have h0 : ∫ v, (Z₃ v - mZ) ∂ν₅ = 0 := by
            rw [integral_sub (b_cont_int_of ν₅ cZ₃) (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
          have i1 : Integrable (fun v => (Z₃ v - mZ) ^ 2) ν₅ := b_cont_int_of ν₅ ((cZ₃.sub continuous_const).pow 2)
          have i2 : Integrable (fun v => 2 * (mZ - Z₀) * (Z₃ v - mZ)) ν₅ :=
            b_cont_int_of ν₅ (continuous_const.mul (cZ₃.sub continuous_const))
          have i12 : Integrable (fun v => (Z₃ v - mZ) ^ 2 + 2 * (mZ - Z₀) * (Z₃ v - mZ)) ν₅ := i1.add i2
          rw [integral_add i12 (integrable_const _), integral_add i1 i2,
            integral_const_mul, h0, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
        linarith [sq_nonneg (mZ - Z₀)]
      have h2 : ∫ v, (Z₃ v - Z₀) ^ 2 ∂ν₅ ≤ (blockDSEps3 β) ^ 2 := by
        calc ∫ v, (Z₃ v - Z₀) ^ 2 ∂ν₅
            ≤ ∫ _v, (blockDSEps3 β) ^ 2 ∂ν₅ := integral_mono (b_cont_int_of ν₅ ((cZ₃.sub continuous_const).pow 2))
                (integrable_const _) fun v => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ₃_bd v) 2
          _ = (blockDSEps3 β) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
      have hdiv : ∫ v, (g v - 1) ^ 2 ∂ν₅ = (∫ v, (Z₃ v - mZ) ^ 2 ∂ν₅) / mZ ^ 2 := by
        rw [← integral_div]; refine integral_congr_ae (.of_forall fun v => by dsimp only [g]; field_simp [hmZ_pos.ne'])
      rw [hdiv, div_pow]; exact div_le_div_of_nonneg_right (h1.trans h2) (sq_nonneg mZ)
    have hle : blockDSEps3 β / mZ ≤ blockDSEps3 β / (1 - blockDSEps3 β) :=
      div_le_div_of_nonneg_left (blockDSEps3_nonneg hβ) (by linarith) (by linarith)
    exact (b_sqrt_le_of_sq (div_nonneg (blockDSEps3_nonneg hβ) hmZ_pos.le) hvar).trans hle
  have hΔ_l2 : Real.sqrt (∫ v, (Δ v - mΔ) ^ 2 ∂ν₅) ≤ ‖A‖ * blockDSSDDelta β := by
    have hvar : ∫ v, (Δ v - mΔ) ^ 2 ∂ν₅ ≤ ∫ v, (Δ v) ^ 2 ∂ν₅ := by
      have hid : ∫ v, (Δ v) ^ 2 ∂ν₅ = (∫ v, (Δ v - mΔ) ^ 2 ∂ν₅) + mΔ ^ 2 := by
        have hpt (v : G3) : (Δ v) ^ 2 = (Δ v - mΔ) ^ 2 + 2 * mΔ * (Δ v - mΔ) + mΔ ^ 2 := by ring
        simp_rw [hpt]
        have h0 : ∫ v, (Δ v - mΔ) ∂ν₅ = 0 := by
          rw [integral_sub (b_cont_int_of ν₅ cΔ) (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
        have i1 : Integrable (fun v => (Δ v - mΔ) ^ 2) ν₅ := b_cont_int_of ν₅ ((cΔ.sub continuous_const).pow 2)
        have i2 : Integrable (fun v => 2 * mΔ * (Δ v - mΔ)) ν₅ :=
          b_cont_int_of ν₅ (continuous_const.mul (cΔ.sub continuous_const))
        have i12 : Integrable (fun v => (Δ v - mΔ) ^ 2 + 2 * mΔ * (Δ v - mΔ)) ν₅ := i1.add i2
        rw [integral_add i12 (integrable_const _), integral_add i1 i2,
          integral_const_mul, h0, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
      linarith [sq_nonneg mΔ]
    have hsq := su3_five_staple_re_trace_sq_le hβ (by linarith) w hw hsum S A
    have hΔ2 : ∫ v, (Δ v) ^ 2 ∂ν₅ ≤ (‖A‖ * blockDSSDDelta β) ^ 2 := by
      have hrew : ∫ v, (Δ v) ^ 2 ∂ν₅ = (β / 3) ^ 2 * ∫ v, ((su3Mat v * A).trace.re) ^ 2 ∂ν₅ := by
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun v => by dsimp only [Δ]; ring)
      rw [hrew]; unfold blockDSSDDelta
      rw [mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      nlinarith [hsq, sq_nonneg (β / 3)]
    exact b_sqrt_le_of_sq (mul_nonneg (norm_nonneg A) (by unfold blockDSSDDelta; positivity)) (hvar.trans hΔ2)
  have hT2 : |∫ v, (f v - M_f) * (g v - 1) * (Δ v - mΔ) ∂ν₅| ≤
      (3 / 2 : ℝ) * L * (blockDSEps3 β / (1 - blockDSEps3 β)) * (‖A‖ * blockDSSDDelta β) := by
    calc |∫ v, (f v - M_f) * (g v - 1) * (Δ v - mΔ) ∂ν₅|
        ≤ ∫ v, |(f v - M_f) * (g v - 1) * (Δ v - mΔ)| ∂ν₅ := abs_integral_le_integral_abs
      _ ≤ ∫ v, ((3 / 2 : ℝ) * L) * (|g v - 1| * |Δ v - mΔ|) ∂ν₅ := by
            refine integral_mono (b_cont_int_of ν₅ ((((cf.sub continuous_const).mul (cg.sub continuous_const)).mul
                (cΔ.sub continuous_const)).abs))
              (b_cont_int_of ν₅ (continuous_const.mul ((cg.sub continuous_const).abs.mul (cΔ.sub continuous_const).abs)))
              fun v => by
                rw [abs_mul, abs_mul, mul_assoc]
                exact mul_le_mul_of_nonneg_right (hf_mid v) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = ((3 / 2 : ℝ) * L) * ∫ v, |g v - 1| * |Δ v - mΔ| ∂ν₅ := integral_const_mul _ _
      _ ≤ ((3 / 2 : ℝ) * L) * (Real.sqrt (∫ v, (g v - 1) ^ 2 ∂ν₅) * Real.sqrt (∫ v, (Δ v - mΔ) ^ 2 ∂ν₅)) := by
            have hcs : |∫ v, |g v - 1| * |Δ v - mΔ| ∂ν₅| ≤
                Real.sqrt (∫ v, |g v - 1| ^ 2 ∂ν₅) * Real.sqrt (∫ v, |Δ v - mΔ| ^ 2 ∂ν₅) :=
              b_abs_int_mul_le_sqrt ν₅ (cg.sub continuous_const).abs (cΔ.sub continuous_const).abs
            rw [abs_of_nonneg (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hcs
            simp_rw [sq_abs] at hcs
            exact mul_le_mul_of_nonneg_left hcs (by linarith)
      _ ≤ ((3 / 2 : ℝ) * L) * ((blockDSEps3 β / (1 - blockDSEps3 β)) * (‖A‖ * blockDSSDDelta β)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hg_l2 hΔ_l2 (Real.sqrt_nonneg _)
              (div_nonneg (blockDSEps3_nonneg hβ) (by linarith))) (by linarith)
      _ = (3 / 2 : ℝ) * L * (blockDSEps3 β / (1 - blockDSEps3 β)) * (‖A‖ * blockDSSDDelta β) := by ring
  have hT3 : |(M_f - m_μ) * ∫ v, (g v - 1) * (Δ v - mΔ) ∂ν₅| ≤
      (3 / 2 : ℝ) * L * (blockDSEps3 β / (1 - blockDSEps3 β)) * (‖A‖ * blockDSSDDelta β) := by
    rw [abs_mul]
    have hcs : |∫ v, (g v - 1) * (Δ v - mΔ) ∂ν₅| ≤ (blockDSEps3 β / (1 - blockDSEps3 β)) * (‖A‖ * blockDSSDDelta β) :=
      (b_abs_int_mul_le_sqrt ν₅ (cg.sub continuous_const) (cΔ.sub continuous_const)).trans
        (mul_le_mul hg_l2 hΔ_l2 (Real.sqrt_nonneg _) (div_nonneg (blockDSEps3_nonneg hβ) (by linarith)))
    have hmul := mul_le_mul hm_mid hcs (abs_nonneg _) (by linarith)
    linarith
  have htot := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hT1 hT2)) hT3)
  unfold blockDSCMarg
  have hsum_eq : L * ‖A‖ * blockDSC5 β +
      (3 / 2 : ℝ) * L * (blockDSEps3 β / (1 - blockDSEps3 β)) * (‖A‖ * blockDSSDDelta β) +
      (3 / 2 : ℝ) * L * (blockDSEps3 β / (1 - blockDSEps3 β)) * (‖A‖ * blockDSSDDelta β) =
      L * ‖A‖ * (blockDSC5 β + 3 * (blockDSEps3 β / (1 - blockDSEps3 β)) * blockDSSDDelta β) := by ring
  linarith

/-- **THEOREM 3.2 (SINGLE-SLOT MARGINAL `W₁` INTEGRATED DIFFERENCE BOUND):**
Replacing one external staple `S k₀` by `S'` (weight `w k₀ ≥ 0`, total external weight `≤ 5`) under
`μ = su3Haar.tilted (h₅ + log Z₃)` shifts `∫ f ∂μ` by at most `L * blockDSCMarg β * w k₀ * ‖S' - S k₀‖_F`. -/
theorem su3_plaq_marginal_single_slot_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2) (heps : blockDSEps3 β < 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 5) (S : ι → G3) (k₀ : ι) (S' : G3)
    {Z₃ : G3 → ℝ} (cZ₃ : Continuous Z₃) {Z₀ : ℝ} (hZ₀ : 1 ≤ Z₀)
    (hZ₃_bd : ∀ v : G3, |Z₃ v - Z₀| ≤ blockDSEps3 β)
    {L : ℝ} (hL : 0 ≤ L) {f : G3 → ℝ} (hLip : ∀ u v : G3, |f u - f v| ≤ L * ‖su3Mat u - su3Mat v‖) :
    let hU : G3 → ℝ := fun v => (β / 3) * (su3Mat v * ∑ i, w i • su3Mat (S i)).trace.re + Real.log (Z₃ v)
    let hV : G3 → ℝ := fun v => (β / 3) * (su3Mat v * ∑ i, w i • su3Mat (Function.update S k₀ S' i)).trace.re + Real.log (Z₃ v)
    |(∫ v, f v ∂su3Haar.tilted hV) - (∫ v, f v ∂su3Haar.tilted hU)| ≤
      L * blockDSCMarg β * (w k₀ * ‖su3Mat S' - su3Mat (S k₀)‖) := by
  intro hU hV
  have cf : Continuous f := b_frob_lip_continuous hLip
  have hZ₃_pos (v : G3) : 0 < Z₃ v := by linarith [(abs_le.mp (hZ₃_bd v)).1]
  have clogZ : Continuous (fun v => Real.log (Z₃ v)) := cZ₃.log fun v => (hZ₃_pos v).ne'
  let A : M3 := w k₀ • (su3Mat S' - su3Mat (S k₀))
  let Δ : G3 → ℝ := fun v => (β / 3) * (su3Mat v * A).trace.re
  have cΔ : Continuous Δ :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  let M_base : M3 := ∑ i, (if i = k₀ then (0 : ℝ) else w i) • su3Mat (S i)
  have hM_split : (∑ i, w i • su3Mat (S i)) = M_base + w k₀ • su3Mat (S k₀) := by
    dsimp only [M_base]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), add_comm]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), if_pos rfl, zero_smul, zero_add]
    exact Finset.sum_congr rfl fun i hi => by rw [if_neg (Finset.mem_erase.mp hi).1]
  have hU_eq (v : G3) : hU v = (β / 3) * (su3Mat v * (M_base + w k₀ • su3Mat (S k₀))).trace.re + Real.log (Z₃ v) := by
    dsimp only [hU]; rw [hM_split]
  have hV_eq (v : G3) : hV v = hU v + Δ v := by
    have hdiff : (∑ i, w i • su3Mat (Function.update S k₀ S' i)) - (∑ i, w i • su3Mat (S i)) = A := by
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      have h0 : ∑ i ∈ Finset.univ.erase k₀, (w i • su3Mat (Function.update S k₀ S' i) - w i • su3Mat (S i)) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1, sub_self]
      rw [h0, add_zero, Function.update_self, ← smul_sub]
    dsimp only [hV, hU, Δ]
    have hadd : (∑ i, w i • su3Mat (Function.update S k₀ S' i)) = (∑ i, w i • su3Mat (S i)) + A := eq_add_of_sub_eq' hdiff
    rw [hadd, Matrix.mul_add, Matrix.trace_add, Complex.add_re]; ring
  let hs (s : ℝ) : G3 → ℝ := fun v => hU v + s * Δ v
  have chU : Continuous hU :=
    (continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))).add clogZ
  have chs (s : ℝ) : Continuous (hs s) := chU.add (continuous_const.mul cΔ)
  let N (s : ℝ) : ℝ := ∫ v, Real.exp (hs s v) * f v ∂su3Haar
  let D (s : ℝ) : ℝ := ∫ v, Real.exp (hs s v) ∂su3Haar
  have hD_pos (s : ℝ) : 0 < D s := b_integral_exp_pos (chs s)
  have hN_deriv (s : ℝ) : HasDerivAt N (∫ v, Real.exp (hs s v) * Δ v * f v ∂su3Haar) s := by
    let F : ℝ → G3 → ℝ := fun t v => Real.exp (hs t v) * f v
    let F' : ℝ → G3 → ℝ := fun t v => Real.exp (hs t v) * Δ v * f v
    obtain ⟨B_Δ, hB_Δ⟩ := isCompact_univ.exists_bound_of_continuousOn cΔ.continuousOn
    obtain ⟨B_f, hB_f⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
    obtain ⟨B_U, hB_U⟩ := isCompact_univ.exists_bound_of_continuousOn chU.continuousOn
    let K : ℝ := Real.exp (B_U + (|s| + 1) * B_Δ) * B_Δ * B_f
    have hF_meas (t : ℝ) : AEStronglyMeasurable (F t) su3Haar :=
      ((Real.continuous_exp.comp (chs t)).mul cf).aestronglyMeasurable
    have hF_int : Integrable (F s) su3Haar := b_cont_int ((Real.continuous_exp.comp (chs s)).mul cf)
    have hF'_meas : AEStronglyMeasurable (F' s) su3Haar :=
      (((Real.continuous_exp.comp (chs s)).mul cΔ).mul cf).aestronglyMeasurable
    have hbound : ∀ᵐ v ∂su3Haar, ∀ t ∈ Metric.ball s 1, ‖F' t v‖ ≤ K := ae_of_all _ fun v t ht => by
      have hts : |t| ≤ |s| + 1 := by
        have := Metric.mem_ball.mp ht; rw [Real.dist_eq] at this
        have := abs_sub_abs_le_abs_sub t s; linarith
      have hΔv : |Δ v| ≤ B_Δ := by simpa [Real.norm_eq_abs] using hB_Δ v (Set.mem_univ v)
      have hfv : |f v| ≤ B_f := by simpa [Real.norm_eq_abs] using hB_f v (Set.mem_univ v)
      have hUv : |hU v| ≤ B_U := by simpa [Real.norm_eq_abs] using hB_U v (Set.mem_univ v)
      have hΔ_nn : 0 ≤ B_Δ := (abs_nonneg _).trans hΔv
      have hhs_le : hs t v ≤ B_U + (|s| + 1) * B_Δ := by
        dsimp only [hs]
        have h1 : hU v ≤ B_U := (le_abs_self _).trans hUv
        have h2 : t * Δ v ≤ |t| * |Δ v| := (le_abs_self _).trans_eq (abs_mul t (Δ v))
        have h3 : |t| * |Δ v| ≤ (|s| + 1) * B_Δ := mul_le_mul hts hΔv (abs_nonneg _) (by positivity)
        linarith
      rw [Real.norm_eq_abs, show F' t v = Real.exp (hs t v) * Δ v * f v from rfl, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hhs_le) hΔv (abs_nonneg _) (Real.exp_pos _).le)
        hfv (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hΔ_nn)
    have hderiv_pt : ∀ᵐ v ∂su3Haar, ∀ t ∈ Metric.ball s 1, HasDerivAt (fun x => F x v) (F' t v) t :=
      ae_of_all _ fun v t _ => by
        have hd1 : HasDerivAt (fun x => hs x v) (Δ v) t := by
          simpa only [hs, id_eq, one_mul] using ((hasDerivAt_id t).mul_const (Δ v)).const_add (hU v)
        exact (hd1.exp).mul_const (f v)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s zero_lt_one)
      (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound (integrable_const K) hderiv_pt).2
  have hD_deriv (s : ℝ) : HasDerivAt D (∫ v, Real.exp (hs s v) * Δ v ∂su3Haar) s := by
    let F : ℝ → G3 → ℝ := fun t v => Real.exp (hs t v)
    let F' : ℝ → G3 → ℝ := fun t v => Real.exp (hs t v) * Δ v
    obtain ⟨B_Δ, hB_Δ⟩ := isCompact_univ.exists_bound_of_continuousOn cΔ.continuousOn
    obtain ⟨B_U, hB_U⟩ := isCompact_univ.exists_bound_of_continuousOn chU.continuousOn
    let K : ℝ := Real.exp (B_U + (|s| + 1) * B_Δ) * B_Δ
    have hF_meas (t : ℝ) : AEStronglyMeasurable (F t) su3Haar := (Real.continuous_exp.comp (chs t)).aestronglyMeasurable
    have hF_int : Integrable (F s) su3Haar := b_cont_int (Real.continuous_exp.comp (chs s))
    have hF'_meas : AEStronglyMeasurable (F' s) su3Haar := ((Real.continuous_exp.comp (chs s)).mul cΔ).aestronglyMeasurable
    have hbound : ∀ᵐ v ∂su3Haar, ∀ t ∈ Metric.ball s 1, ‖F' t v‖ ≤ K := ae_of_all _ fun v t ht => by
      have hts : |t| ≤ |s| + 1 := by
        have := Metric.mem_ball.mp ht; rw [Real.dist_eq] at this
        have := abs_sub_abs_le_abs_sub t s; linarith
      have hΔv : |Δ v| ≤ B_Δ := by simpa [Real.norm_eq_abs] using hB_Δ v (Set.mem_univ v)
      have hUv : |hU v| ≤ B_U := by simpa [Real.norm_eq_abs] using hB_U v (Set.mem_univ v)
      have hhs_le : hs t v ≤ B_U + (|s| + 1) * B_Δ := by
        dsimp only [hs]
        have h1 : hU v ≤ B_U := (le_abs_self _).trans hUv
        have h2 : t * Δ v ≤ |t| * |Δ v| := (le_abs_self _).trans_eq (abs_mul t (Δ v))
        have h3 : |t| * |Δ v| ≤ (|s| + 1) * B_Δ := mul_le_mul hts hΔv (abs_nonneg _) (by positivity)
        linarith
      rw [Real.norm_eq_abs, show F' t v = Real.exp (hs t v) * Δ v from rfl, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr hhs_le) hΔv (abs_nonneg _) (Real.exp_pos _).le
    have hderiv_pt : ∀ᵐ v ∂su3Haar, ∀ t ∈ Metric.ball s 1, HasDerivAt (fun x => F x v) (F' t v) t :=
      ae_of_all _ fun v t _ => by
        have hd1 : HasDerivAt (fun x => hs x v) (Δ v) t := by
          simpa only [hs, id_eq, one_mul] using ((hasDerivAt_id t).mul_const (Δ v)).const_add (hU v)
        exact hd1.exp
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s zero_lt_one)
      (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound (integrable_const K) hderiv_pt).2
  let Φ (s : ℝ) : ℝ := N s / D s
  have hΦ_deriv (s : ℝ) :
      HasDerivAt Φ ((∫ v, f v * Δ v ∂su3Haar.tilted (hs s)) -
        (∫ v, f v ∂su3Haar.tilted (hs s)) * (∫ v, Δ v ∂su3Haar.tilted (hs s))) s := by
    have hd := (hN_deriv s).div (hD_deriv s) (hD_pos s).ne'
    refine hd.congr_deriv ?_
    rw [b_integral_tilted_eq (chs s), b_integral_tilted_eq (chs s), b_integral_tilted_eq (chs s)]
    have hrew : (∫ v, Real.exp (hs s v) * (f v * Δ v) ∂su3Haar) = ∫ v, Real.exp (hs s v) * Δ v * f v ∂su3Haar :=
      integral_congr_ae (.of_forall fun v => by ring)
    rw [hrew]; dsimp only [N, D]; field_simp [(hD_pos s).ne']
  have hcov_bd (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      |(∫ v, f v * Δ v ∂su3Haar.tilted (hs s)) -
        (∫ v, f v ∂su3Haar.tilted (hs s)) * (∫ v, Δ v ∂su3Haar.tilted (hs s))| ≤
      L * ‖A‖ * blockDSCMarg β := by
    let w_s : Option ι → ℝ := fun o => match o with
      | none => s * w k₀
      | some i => if i = k₀ then (1 - s) * w k₀ else w i
    let S_s : Option ι → G3 := fun o => match o with
      | none => S'
      | some i => S i
    have hw_s : ∀ o, 0 ≤ w_s o := fun o => by
      cases o with
      | none => exact mul_nonneg hs0 (hw k₀)
      | some i => dsimp [w_s]; split_ifs; exact mul_nonneg (by linarith) (hw k₀); exact hw i
    have hsum_s : ∑ o : Option ι, w_s o ≤ 5 := by
      rw [Fintype.sum_option]; dsimp [w_s]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), if_pos rfl]
      have hrest : ∑ i ∈ Finset.univ.erase k₀, (if i = k₀ then (1 - s) * w k₀ else w i) =
          ∑ i ∈ Finset.univ.erase k₀, w i :=
        Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
      rw [hrest]
      have htot : w k₀ + ∑ i ∈ Finset.univ.erase k₀, w i = ∑ i, w i := Finset.add_sum_erase _ _ (Finset.mem_univ k₀)
      linarith
    have hhs_eq : (fun v : G3 => (β / 3) * (su3Mat v * ∑ o : Option ι, w_s o • su3Mat (S_s o)).trace.re + Real.log (Z₃ v)) = hs s := by
      funext v; dsimp only [hs, Δ]; rw [hU_eq v]
      have hMs : (∑ o : Option ι, w_s o • su3Mat (S_s o)) =
          (M_base + w k₀ • su3Mat (S k₀)) + s • A := by
        rw [Fintype.sum_option]; dsimp only [w_s, S_s, M_base, A]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), if_pos rfl]
        have hrest : ∑ i ∈ Finset.univ.erase k₀, (if i = k₀ then (1 - s) * w k₀ else w i) • su3Mat (S i) =
            ∑ i, (if i = k₀ then (0 : ℝ) else w i) • su3Mat (S i) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), if_pos rfl, zero_smul, zero_add]
          exact Finset.sum_congr rfl fun i hi => by
            have hne := (Finset.mem_erase.mp hi).1
            rw [if_neg hne, if_neg hne]
        rw [hrest]
        have hsub : ((1 - s) * w k₀) • su3Mat (S k₀) = w k₀ • su3Mat (S k₀) - (s * w k₀) • su3Mat (S k₀) := by
          rw [sub_mul, one_mul, sub_smul]
        rw [hsub, smul_sub, smul_sub, smul_smul, smul_smul]; abel
      rw [hMs, Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, b_real_smul_trace_re]; ring
    have hbd := su3_plaq_marginal_cov_bound hβ hβhalf heps w_s hw_s hsum_s S_s cZ₃ hZ₀ hZ₃_bd A hL hLip
    dsimp only at hbd
    rwa [hhs_eq] at hbd
  have hdiff_eq : (∫ v, f v ∂su3Haar.tilted hV) - (∫ v, f v ∂su3Haar.tilted hU) = Φ 1 - Φ 0 := by
    have h1 : hs 1 = hV := funext fun v => by simp [hs, hV_eq]
    have h0 : hs 0 = hU := funext fun v => by simp [hs]
    dsimp only [Φ, N, D]; rw [b_integral_tilted_eq (h1 ▸ chs 1), b_integral_tilted_eq chU, h1, h0]
  rw [hdiff_eq]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Φ)
    (f' := fun s => (∫ v, f v * Δ v ∂su3Haar.tilted (hs s)) -
      (∫ v, f v ∂su3Haar.tilted (hs s)) * (∫ v, Δ v ∂su3Haar.tilted (hs s)))
    (s := Set.Icc (0 : ℝ) 1) (C := L * ‖A‖ * blockDSCMarg β)
    (fun s _ => (hΦ_deriv s).hasDerivWithinAt)
    (fun s hs_mem => by simpa [Real.norm_eq_abs] using hcov_bd s hs_mem.1 hs_mem.2)
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  have hAnorm : ‖A‖ = w k₀ * ‖su3Mat S' - su3Mat (S k₀)‖ := by
    dsimp only [A]; rw [norm_smul, Real.norm_of_nonneg (hw k₀)]
  rw [hAnorm] at hmvt; linarith

/-! ## 5. Exact Rational 3-Band × 7-Box Certificate on `[451 / 1000, 467 / 1000]` -/

private structure BDSBandCert (bl bh z2h z1h gzh f0h p1h z1b c4_3 c4_6 g4_3 s_z2h3 s_z2h s_f0h β : ℝ) : Prop where
  hβ : 0 < β
  hbl0 : 0 ≤ bl
  hbl : bl ≤ β
  hbh : β ≤ bh
  hbh_half : bh ≤ 1 / 2
  hz2h : Z2JensHi β ≤ z2h
  hz1h : Z2JensHi (β / 2) ≤ z1h
  hgzh : GZeroJensHi β ≤ gzh
  hf0h : F0JensHi β ≤ f0h
  hp1h : Phi1JensHi β ≤ p1h
  hz1b : z1b ≤ Z1BaseLo β
  hc4_3 : c4_3 ≤ c4Low (3 * β)
  hc4_6 : c4_6 ≤ c4Low (6 * β)
  hg4_3 : g4_3 ≤ g4Low (3 * β)
  hs_z2h3 : 0 ≤ s_z2h3 ∧ z2h / 3 ≤ s_z2h3 ^ 2
  hs_z2h : 0 ≤ s_z2h ∧ z2h ≤ s_z2h ^ 2
  hs_f0h : 0 ≤ s_f0h ∧ f0h ≤ s_f0h ^ 2

set_option maxHeartbeats 800000 in
private lemma bds_band_transcendental_cert
    {bl bh z2h z1h gzh f0h p1h z1b c4_3 c4_6 g4_3 s_z2h3 s_z2h s_f0h β : ℝ}
    (r_lo r_hi : ℝ)
    (hβ : 0 < β) (hbl : bl ≤ β) (hbh : β ≤ bh)
    (hbl0 : 0 ≤ bl) (hbh_half : bh ≤ 1 / 2) (hrlo_pos : 0 < r_lo)
    (hrlo_bd : r_lo ≤ (1 + (3 / 4 : ℝ) * bh + ((3 / 4 : ℝ) * bh) ^ 2 / 2 +
      ((3 / 4 : ℝ) * bh) ^ 3 / 6 + ((3 / 4 : ℝ) * bh) ^ 4 / 24 +
      ((3 / 4 : ℝ) * bh) ^ 5 / 120 + ((3 / 4 : ℝ) * bh) ^ 6 / 720) -
      ((3 / 4 : ℝ) * bh) ^ 7 * (8 / (5040 * 7 : ℝ)))
    (hrhi_bd : (1 + (3 / 4 : ℝ) * bh + ((3 / 4 : ℝ) * bh) ^ 2 / 2 +
      ((3 / 4 : ℝ) * bh) ^ 3 / 6 + ((3 / 4 : ℝ) * bh) ^ 4 / 24 +
      ((3 / 4 : ℝ) * bh) ^ 5 / 120 + ((3 / 4 : ℝ) * bh) ^ 6 / 720) +
      ((3 / 4 : ℝ) * bh) ^ 7 * (8 / (5040 * 7 : ℝ)) ≤ r_hi)
    (hz2h_bd :
      let M12 := 12 * bh
      let f10h := (r_hi ^ 16 - (1 + M12 + M12 ^ 2 / 2 + M12 ^ 3 / 6 + M12 ^ 4 / 24 +
        M12 ^ 5 / 120 + M12 ^ 6 / 720 + M12 ^ 7 / 5040 + M12 ^ 8 / 40320 + M12 ^ 9 / 362880)) / M12 ^ 10
      1 + 4 * bh ^ 2 + (8 / 3 : ℝ) * bh ^ 3 + 8 * bh ^ 4 + 8 * bh ^ 5 +
        (104 / 9 : ℝ) * bh ^ 6 + (176 / 15 : ℝ) * bh ^ 7 + (556 / 45 : ℝ) * bh ^ 8 +
        (304 / 27 : ℝ) * bh ^ 9 + (4347 / 128 : ℝ) * (4 * bh) ^ 10 * f10h ≤ z2h)
    (hz1h_bd :
      let M6 := 6 * bh
      let f10hh := (r_hi ^ 8 - (1 + M6 + M6 ^ 2 / 2 + M6 ^ 3 / 6 + M6 ^ 4 / 24 +
        M6 ^ 5 / 120 + M6 ^ 6 / 720 + M6 ^ 7 / 5040 + M6 ^ 8 / 40320 + M6 ^ 9 / 362880)) / M6 ^ 10
      1 + bh ^ 2 + (1 / 3 : ℝ) * bh ^ 3 + (1 / 2 : ℝ) * bh ^ 4 + (1 / 4 : ℝ) * bh ^ 5 +
        (13 / 72 : ℝ) * bh ^ 6 + (11 / 120 : ℝ) * bh ^ 7 + (139 / 2880 : ℝ) * bh ^ 8 +
        (19 / 864 : ℝ) * bh ^ 9 + (34776 : ℝ) * bh ^ 10 * f10hh ≤ z1h)
    (hgzh_bd :
      let M12 := 12 * bh
      let g10h := (M12 * r_hi ^ 16 - (M12 + M12 ^ 2 + M12 ^ 3 / 2 + M12 ^ 4 / 6 +
        M12 ^ 5 / 24 + M12 ^ 6 / 120 + M12 ^ 7 / 720 + M12 ^ 8 / 5040 + M12 ^ 9 / 40320)) / M12 ^ 10
      4 * bh ^ 2 + 4 * bh ^ 3 + 16 * bh ^ 4 + 20 * bh ^ 5 +
        (104 / 3 : ℝ) * bh ^ 6 + (616 / 15 : ℝ) * bh ^ 7 + (2224 / 45 : ℝ) * bh ^ 8 +
        (152 / 3 : ℝ) * bh ^ 9 + (4347 / 256 : ℝ) * (4 * bh) ^ 10 * g10h ≤ gzh)
    (hf0h_bd :
      let M6 := 6 * bh
      let P9 := (8 / 9 : ℝ) * M6 ^ 4 + (2 / 3 : ℝ) * M6 ^ 5 + (14 / 45 : ℝ) * M6 ^ 6 +
        (1 / 9 : ℝ) * M6 ^ 7 + (31 / 945 : ℝ) * M6 ^ 8 + (1 / 120 : ℝ) * M6 ^ 9
      let f0r := ((4 / 3 : ℝ) * M6 * r_hi ^ 16 - (16 / 3 : ℝ) * M6 * r_lo ^ 8 +
        (8 / 3 : ℝ) * M6 ^ 2 + 4 * M6 - P9) / M6 ^ 10
      (32 / 3 : ℝ) * bh ^ 4 + 20 * bh ^ 5 + (364 / 9 : ℝ) * bh ^ 6 +
        (154 / 3 : ℝ) * bh ^ 7 + (8618 / 135 : ℝ) * bh ^ 8 +
        (133 / 2 : ℝ) * bh ^ 9 + (34776 : ℝ) * bh ^ 10 * f0r ≤ f0h)
    (hp1h_bd :
      let M6 := 6 * bh
      let P9 := 1 + 3 * M6 + (7 / 2 : ℝ) * M6 ^ 2 + (13 / 6 : ℝ) * M6 ^ 3 +
        (7 / 8 : ℝ) * M6 ^ 4 + (31 / 120 : ℝ) * M6 ^ 5 + (43 / 720 : ℝ) * M6 ^ 6 +
        (19 / 1680 : ℝ) * M6 ^ 7 + (73 / 40320 : ℝ) * M6 ^ 8 + (91 / 362880 : ℝ) * M6 ^ 9
      let p1r := ((M6 ^ 2 + 2 * M6 + 1) * r_hi ^ 8 - P9) / M6 ^ 10
      1 + 7 * bh ^ 2 + (13 / 3 : ℝ) * bh ^ 3 + (21 / 2 : ℝ) * bh ^ 4 +
        (31 / 4 : ℝ) * bh ^ 5 + (559 / 72 : ℝ) * bh ^ 6 + (627 / 120 : ℝ) * bh ^ 7 +
        (10147 / 2880 : ℝ) * bh ^ 8 + (1729 / 864 : ℝ) * bh ^ 9 +
        (34776 : ℝ) * bh ^ 10 * p1r ≤ p1h)
    (hz1b_bd :
      let A3 := 3 * bh
      let f10l := (1 / r_hi ^ 4 - (1 - A3 + A3 ^ 2 / 2 - A3 ^ 3 / 6 + A3 ^ 4 / 24 -
        A3 ^ 5 / 120 + A3 ^ 6 / 720 - A3 ^ 7 / 5040 + A3 ^ 8 / 40320 - A3 ^ 9 / 362880)) / A3 ^ 10
      z1b ≤ 1 + bl ^ 2 + (1 / 3 : ℝ) * bl ^ 3 + (1 / 2 : ℝ) * bl ^ 4 + (1 / 4 : ℝ) * bl ^ 5 +
        (13 / 72 : ℝ) * bl ^ 6 + (11 / 120 : ℝ) * bl ^ 7 + (139 / 2880 : ℝ) * bl ^ 8 +
        (19 / 864 : ℝ) * bl ^ 9 + (34776 : ℝ) * bl ^ 10 * f10l)
    (hc4_3_bd :
      let A3 := 3 * bh
      c4_3 ≤ (1 / r_hi ^ 4 - (1 - A3 + A3 ^ 2 / 2 - A3 ^ 3 / 6)) / A3 ^ 4)
    (hc4_6_bd :
      let A6 := 6 * bh
      c4_6 ≤ (1 / r_hi ^ 8 - (1 - A6 + A6 ^ 2 / 2 - A6 ^ 3 / 6)) / A6 ^ 4)
    (hg4_3_bd :
      let A3 := 3 * bh
      g4_3 ≤ (-A3 * (1 / r_lo ^ 4) + A3 - A3 ^ 2 + A3 ^ 3 / 2) / A3 ^ 4)
    (hs_z2h3_bd : 0 ≤ s_z2h3 ∧ z2h / 3 ≤ s_z2h3 ^ 2)
    (hs_z2h_bd : 0 ≤ s_z2h ∧ z2h ≤ s_z2h ^ 2)
    (hs_f0h_bd : 0 ≤ s_f0h ∧ f0h ≤ s_f0h ^ 2) :
    BDSBandCert bl bh z2h z1h gzh f0h p1h z1b c4_3 c4_6 g4_3 s_z2h3 s_z2h s_f0h β := by
  have hbh_pos : 0 < bh := lt_of_lt_of_le hβ hbh
  have hx_nn : 0 ≤ (3 / 4 : ℝ) * bh := by linarith
  have hx_le1 : |(3 / 4 : ℝ) * bh| ≤ 1 := by rw [abs_of_nonneg hx_nn]; linarith
  have heb := Real.exp_bound hx_le1 (n := 7) (by norm_num)
  rw [abs_of_nonneg hx_nn] at heb
  have hsum7 : (∑ m ∈ Finset.range 7, ((3 / 4 : ℝ) * bh) ^ m / (Nat.factorial m : ℝ)) =
      1 + (3 / 4 : ℝ) * bh + ((3 / 4 : ℝ) * bh) ^ 2 / 2 + ((3 / 4 : ℝ) * bh) ^ 3 / 6 +
      ((3 / 4 : ℝ) * bh) ^ 4 / 24 + ((3 / 4 : ℝ) * bh) ^ 5 / 120 + ((3 / 4 : ℝ) * bh) ^ 6 / 720 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have herr7 : ((Nat.succ 7 : ℕ) : ℝ) / ((Nat.factorial 7 : ℝ) * (7 : ℕ)) = 8 / (5040 * 7 : ℝ) := by
    norm_num [Nat.factorial]
  rw [hsum7, herr7] at heb
  have hrb := abs_le.mp heb
  have hr_lo_le : r_lo ≤ Real.exp ((3 / 4 : ℝ) * bh) := by linarith [hrb.1, hrlo_bd]
  have hr_hi_ge : Real.exp ((3 / 4 : ℝ) * bh) ≤ r_hi := by linarith [hrb.2, hrhi_bd]
  have hrhi_pos : 0 < r_hi := lt_of_lt_of_le (Real.exp_pos _) hr_hi_ge
  have hexp12_hi : Real.exp (12 * bh) ≤ r_hi ^ 16 := by
    have h1 : Real.exp (12 * bh) = Real.exp ((3 / 4 : ℝ) * bh) ^ 16 := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h1]; exact pow_le_pow_left₀ (Real.exp_pos _).le hr_hi_ge 16
  have hexp6_hi : Real.exp (6 * bh) ≤ r_hi ^ 8 := by
    have h1 : Real.exp (6 * bh) = Real.exp ((3 / 4 : ℝ) * bh) ^ 8 := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h1]; exact pow_le_pow_left₀ (Real.exp_pos _).le hr_hi_ge 8
  have hexp6_lo : r_lo ^ 8 ≤ Real.exp (6 * bh) := by
    have h1 : Real.exp (6 * bh) = Real.exp ((3 / 4 : ℝ) * bh) ^ 8 := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h1]; exact pow_le_pow_left₀ hrlo_pos.le hr_lo_le 8
  have hexp_m3_lo : 1 / r_hi ^ 4 ≤ Real.exp (-(3 * bh)) := by
    rw [Real.exp_neg, show Real.exp (3 * bh) = Real.exp ((3 / 4 : ℝ) * bh) ^ 4 by
      rw [← Real.exp_nat_mul]; congr 1; ring, one_div]
    exact inv_anti₀ (pow_pos (Real.exp_pos _) 4) (pow_le_pow_left₀ (Real.exp_pos _).le hr_hi_ge 4)
  have hexp_m3_hi : Real.exp (-(3 * bh)) ≤ 1 / r_lo ^ 4 := by
    rw [Real.exp_neg, show Real.exp (3 * bh) = Real.exp ((3 / 4 : ℝ) * bh) ^ 4 by
      rw [← Real.exp_nat_mul]; congr 1; ring, one_div]
    exact inv_anti₀ (pow_pos hrlo_pos 4) (pow_le_pow_left₀ hrlo_pos.le hr_lo_le 4)
  have hexp_m6_lo : 1 / r_hi ^ 8 ≤ Real.exp (-(6 * bh)) := by
    rw [Real.exp_neg, show Real.exp (6 * bh) = Real.exp ((3 / 4 : ℝ) * bh) ^ 8 by
      rw [← Real.exp_nat_mul]; congr 1; ring, one_div]
    exact inv_anti₀ (pow_pos (Real.exp_pos _) 8) (pow_le_pow_left₀ (Real.exp_pos _).le hr_hi_ge 8)
  have hsum10 (R : ℝ) : (∑ k ∈ Finset.range 10, R ^ k / (Nat.factorial k : ℝ)) =
      1 + R + R ^ 2 / 2 + R ^ 3 / 6 + R ^ 4 / 24 + R ^ 5 / 120 +
      R ^ 6 / 720 + R ^ 7 / 5040 + R ^ 8 / 40320 + R ^ 9 / 362880 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have hsum10_alt (A : ℝ) : (∑ k ∈ Finset.range 10, (-A) ^ k / (Nat.factorial k : ℝ)) =
      1 - A + A ^ 2 / 2 - A ^ 3 / 6 + A ^ 4 / 24 - A ^ 5 / 120 +
      A ^ 6 / 720 - A ^ 7 / 5040 + A ^ 8 / 40320 - A ^ 9 / 362880 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num; ring
  have hsum10_g (R : ℝ) : (∑ k ∈ Finset.range 10, (k : ℝ) * R ^ k / (Nat.factorial k : ℝ)) =
      R + R ^ 2 + R ^ 3 / 2 + R ^ 4 / 6 + R ^ 5 / 24 +
      R ^ 6 / 120 + R ^ 7 / 720 + R ^ 8 / 5040 + R ^ 9 / 40320 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num; ring
  have hsum_f0 (M : ℝ) :
      (∑ k ∈ Finset.range 6, (4 / 3 : ℝ) * ((2 : ℝ) ^ (k + 3) - 4) / (Nat.factorial (k + 3) : ℝ) * M ^ (k + 4)) =
      (8 / 9 : ℝ) * M ^ 4 + (2 / 3 : ℝ) * M ^ 5 + (14 / 45 : ℝ) * M ^ 6 +
      (1 / 9 : ℝ) * M ^ 7 + (31 / 945 : ℝ) * M ^ 8 + (1 / 120 : ℝ) * M ^ 9 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have hsum_p1 (M : ℝ) :
      (∑ k ∈ Finset.range 10, ((k * k + k + 1 : ℕ) : ℝ) / (Nat.factorial k : ℝ) * M ^ k) =
      1 + 3 * M + (7 / 2 : ℝ) * M ^ 2 + (13 / 6 : ℝ) * M ^ 3 +
      (7 / 8 : ℝ) * M ^ 4 + (31 / 120 : ℝ) * M ^ 5 + (43 / 720 : ℝ) * M ^ 6 +
      (19 / 1680 : ℝ) * M ^ 7 + (73 / 40320 : ℝ) * M ^ 8 + (91 / 362880 : ℝ) * M ^ 9 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  refine ⟨hβ, hbl0, hbl, hbh, hbh_half, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs_z2h3_bd, hs_z2h_bd, hs_f0h_bd⟩
  · refine (Z2JensHi_mono hβ hbh).trans ?_; rw [Z2JensHi_eq_poly bh]
    have hf : f10High (12 * bh) ≤ (r_hi ^ 16 - (1 + 12 * bh + (12 * bh) ^ 2 / 2 + (12 * bh) ^ 3 / 6 +
        (12 * bh) ^ 4 / 24 + (12 * bh) ^ 5 / 120 + (12 * bh) ^ 6 / 720 + (12 * bh) ^ 7 / 5040 +
        (12 * bh) ^ 8 / 40320 + (12 * bh) ^ 9 / 362880)) / (12 * bh) ^ 10 := by
      unfold f10High; rw [hsum10]; exact div_le_div_of_nonneg_right (by linarith [hexp12_hi]) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hf (show (0 : ℝ) ≤ (4347 / 128 : ℝ) * (4 * bh) ^ 10 by positivity)
    dsimp only at hz2h_bd; linarith
  · refine (Z2JensHi_mono (show (0 : ℝ) < β / 2 by linarith) (show β / 2 ≤ bh / 2 by linarith)).trans ?_
    have hpoly : Z2JensHi (bh / 2) = 1 + bh ^ 2 + (1 / 3 : ℝ) * bh ^ 3 + (1 / 2 : ℝ) * bh ^ 4 +
        (1 / 4 : ℝ) * bh ^ 5 + (13 / 72 : ℝ) * bh ^ 6 + (11 / 120 : ℝ) * bh ^ 7 +
        (139 / 2880 : ℝ) * bh ^ 8 + (19 / 864 : ℝ) * bh ^ 9 + (34776 : ℝ) * bh ^ 10 * f10High (6 * bh) := by
      rw [Z2JensHi_eq_poly (bh / 2), show 12 * (bh / 2) = 6 * bh by ring]; ring
    rw [hpoly]
    have hf : f10High (6 * bh) ≤ (r_hi ^ 8 - (1 + 6 * bh + (6 * bh) ^ 2 / 2 + (6 * bh) ^ 3 / 6 +
        (6 * bh) ^ 4 / 24 + (6 * bh) ^ 5 / 120 + (6 * bh) ^ 6 / 720 + (6 * bh) ^ 7 / 5040 +
        (6 * bh) ^ 8 / 40320 + (6 * bh) ^ 9 / 362880)) / (6 * bh) ^ 10 := by
      unfold f10High; rw [hsum10]; exact div_le_div_of_nonneg_right (by linarith [hexp6_hi]) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hf (show (0 : ℝ) ≤ (34776 : ℝ) * bh ^ 10 by positivity)
    dsimp only at hz1h_bd; linarith
  · refine (GZeroJensHi_mono hβ hbh).trans ?_; rw [GZeroJensHi_eq_poly bh]
    have hg : g10Zero (12 * bh) ≤ ((12 * bh) * r_hi ^ 16 - (12 * bh + (12 * bh) ^ 2 + (12 * bh) ^ 3 / 2 +
        (12 * bh) ^ 4 / 6 + (12 * bh) ^ 5 / 24 + (12 * bh) ^ 6 / 120 + (12 * bh) ^ 7 / 720 +
        (12 * bh) ^ 8 / 5040 + (12 * bh) ^ 9 / 40320)) / (12 * bh) ^ 10 := by
      unfold g10Zero; rw [hsum10_g]; exact div_le_div_of_nonneg_right (by nlinarith only [hexp12_hi, hbh_pos]) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hg (show (0 : ℝ) ≤ (4347 / 256 : ℝ) * (4 * bh) ^ 10 by positivity)
    dsimp only at hgzh_bd; linarith
  · refine (F0JensHi_mono hβ hbh).trans ?_; rw [F0JensHi_eq_poly bh]
    have hf0 : F0Rem10 (6 * bh) ≤ ((4 / 3 : ℝ) * (6 * bh) * r_hi ^ 16 - (16 / 3 : ℝ) * (6 * bh) * r_lo ^ 8 +
        (8 / 3 : ℝ) * (6 * bh) ^ 2 + 4 * (6 * bh) -
        ((8 / 9 : ℝ) * (6 * bh) ^ 4 + (2 / 3 : ℝ) * (6 * bh) ^ 5 + (14 / 45 : ℝ) * (6 * bh) ^ 6 +
          (1 / 9 : ℝ) * (6 * bh) ^ 7 + (31 / 945 : ℝ) * (6 * bh) ^ 8 + (1 / 120 : ℝ) * (6 * bh) ^ 9)) / (6 * bh) ^ 10 := by
      unfold F0Rem10 F0Func; rw [hsum_f0, show 2 * (6 * bh) = 12 * bh by ring]
      exact div_le_div_of_nonneg_right (by nlinarith only [hexp12_hi, hexp6_lo, hbh_pos]) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hf0 (show (0 : ℝ) ≤ (34776 : ℝ) * bh ^ 10 by positivity)
    dsimp only at hf0h_bd; linarith
  · refine (Phi1JensHi_mono hβ hbh).trans ?_; rw [Phi1JensHi_eq_poly bh]
    have hp1 : Phi1Rem10 (6 * bh) ≤ (((6 * bh) ^ 2 + 2 * (6 * bh) + 1) * r_hi ^ 8 -
        (1 + 3 * (6 * bh) + (7 / 2 : ℝ) * (6 * bh) ^ 2 + (13 / 6 : ℝ) * (6 * bh) ^ 3 +
          (7 / 8 : ℝ) * (6 * bh) ^ 4 + (31 / 120 : ℝ) * (6 * bh) ^ 5 + (43 / 720 : ℝ) * (6 * bh) ^ 6 +
          (19 / 1680 : ℝ) * (6 * bh) ^ 7 + (73 / 40320 : ℝ) * (6 * bh) ^ 8 + (91 / 362880 : ℝ) * (6 * bh) ^ 9)) /
        (6 * bh) ^ 10 := by
      unfold Phi1Rem10 Phi1Func; rw [hsum_p1, show ((6 * bh) + 1) ^ 2 = (6 * bh) ^ 2 + 2 * (6 * bh) + 1 by ring]
      exact div_le_div_of_nonneg_right (by nlinarith only [hexp6_hi, hbh_pos]) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hp1 (show (0 : ℝ) ≤ (34776 : ℝ) * bh ^ 10 by positivity)
    dsimp only at hp1h_bd; linarith
  · rw [Z1BaseLo_eq_poly β]
    have hf10l_le : (1 / r_hi ^ 4 - (1 - 3 * bh + (3 * bh) ^ 2 / 2 - (3 * bh) ^ 3 / 6 + (3 * bh) ^ 4 / 24 -
        (3 * bh) ^ 5 / 120 + (3 * bh) ^ 6 / 720 - (3 * bh) ^ 7 / 5040 + (3 * bh) ^ 8 / 40320 -
        (3 * bh) ^ 9 / 362880)) / (3 * bh) ^ 10 ≤ f10Low (3 * β) := by
      refine le_trans ?_ (f10Low_anti (by positivity) (by linarith : 3 * β ≤ 3 * bh))
      unfold f10Low; rw [hsum10_alt]; exact div_le_div_of_nonneg_right (by linarith [hexp_m3_lo]) (by positivity)
    have hp : ∀ n : ℕ, bl ^ n ≤ β ^ n := fun n => pow_le_pow_left₀ hbl0 hbl n
    have hrem : (34776 : ℝ) * bl ^ 10 * ((1 / r_hi ^ 4 - (1 - 3 * bh + (3 * bh) ^ 2 / 2 - (3 * bh) ^ 3 / 6 +
        (3 * bh) ^ 4 / 24 - (3 * bh) ^ 5 / 120 + (3 * bh) ^ 6 / 720 - (3 * bh) ^ 7 / 5040 +
        (3 * bh) ^ 8 / 40320 - (3 * bh) ^ 9 / 362880)) / (3 * bh) ^ 10) ≤
        (34776 : ℝ) * β ^ 10 * f10Low (3 * β) :=
      (mul_le_mul_of_nonneg_left hf10l_le (show (0 : ℝ) ≤ (34776 : ℝ) * bl ^ 10 by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp 10) (by norm_num : (0 : ℝ) ≤ 34776))
          (f10Low_pos (show (0 : ℝ) < 3 * β by positivity)).le)
    dsimp only at hz1b_bd; linarith [hp 2, hp 3, hp 4, hp 5, hp 6, hp 7, hp 8, hp 9, hrem]
  · refine hc4_3_bd.trans (le_trans ?_ (c4Low_anti (by positivity) (by linarith : 3 * β ≤ 3 * bh)))
    unfold c4Low; exact div_le_div_of_nonneg_right (by linarith [hexp_m3_lo]) (by positivity)
  · refine hc4_6_bd.trans (le_trans ?_ (c4Low_anti (by positivity) (by linarith : 6 * β ≤ 6 * bh)))
    unfold c4Low; exact div_le_div_of_nonneg_right (by linarith [hexp_m6_lo]) (by positivity)
  · refine hg4_3_bd.trans (le_trans ?_ (g4Low_anti (by positivity) (by linarith : 3 * β ≤ 3 * bh)))
    unfold g4Low; exact div_le_div_of_nonneg_right (by nlinarith only [hexp_m3_hi, hbh_pos]) (by positivity)

set_option maxHeartbeats 1400000 in
private lemma bds_box_cert
    {bl bh z2h z1h gzh f0h p1h z1b c4_3 c4_6 g4_3 s_z2h3 s_z2h s_f0h β u : ℝ}
    (hbc : BDSBandCert bl bh z2h z1h gzh f0h p1h z1b c4_3 c4_6 g4_3 s_z2h3 s_z2h s_f0h β)
    (cap ul uh s_dsq s_t1 s_t2a s_qG s_gph s_eh s_g0ca s_g3 s_u s_rem s_b2 s_b3 : ℝ)
    (hul : ul ≤ u) (huh : u ≤ uh)
    (hul0 : 0 ≤ ul) (hulh : ul ≤ uh) (huh3 : uh ≤ 3)
    (hs_dsq :
      let c_z1 := s_z2h3 * bh ^ 2
      let z1_q := if (1 / 3 : ℝ) ≤ ul then
        max 1 (1 + ul / 3 * bl ^ 2 + (ul - 1) / 6 * (if 1 ≤ ul then bl ^ 3 else bh ^ 3) +
          c4_3 * (3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4)
        else 1
      let z1 := max z1_q (z1b - c_z1 * (3 - ul))
      let dsq := z2h / z1 ^ 2 - 1
      0 ≤ s_dsq ∧ (11 / 324 : ℝ) * dsq ≤ s_dsq ^ 2)
    (hs_t1 : 0 ≤ s_t1 ∧ (4 / 9 : ℝ) + s_dsq ≤ s_t1 ^ 2)
    (hs_t2a : 0 ≤ s_t2a ∧ (52 / 135 : ℝ) * uh * z2h ≤ s_t2a ^ 2)
    (hs_qG : 0 ≤ s_qG ∧ 3 * uh ≤ s_qG ^ 2)
    (hs_gph : 0 ≤ s_gph ∧ (47 / 1080 : ℝ) * uh + 1 / 40 ≤ s_gph ^ 2)
    (hs_eh :
      let z2_lo := if (1 / 3 : ℝ) ≤ ul then
        max 1 (1 + 4 * ul / 3 * bl ^ 2 + 4 * (ul - 1) / 3 * (if 1 ≤ ul then bl ^ 3 else bh ^ 3) +
          16 * c4_6 * (3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4)
        else 1
      let csh := max 0 (3 * bh - 1)
      let eh := gzh + csh * (z2h - z2_lo)
      0 ≤ s_eh ∧ (4 / 3 : ℝ) * eh ≤ s_eh ^ 2)
    (hs_g0ca : 0 ≤ s_g0ca ∧ (20 * uh) * (36 * uh) * (18426 / 100000 : ℝ) ≤ s_g0ca ^ 2)
    (hs_g3 :
      let g0c_b := 36 * (66274 / 100000 : ℝ) + 36 * (31996 / 100000 : ℝ) * (3 - ul)
      let g0c := min s_g0ca g0c_b
      let im2 := (81722 / 100000 : ℝ) * (36 * uh)
      let imtmm := (57736 / 100000 : ℝ) * (36 * uh)
      let reim := min (18 * uh) (36 * (85687 / 100000 : ℝ) + 18 * (3 - ul))
      let hre4 := (19 / 360 : ℝ) * g0c + (1 / 1080 : ℝ) * im2
      let him4 := (1 / 720 : ℝ) * imtmm + (1 / 60 : ℝ) * reim
      0 ≤ s_g3 ∧ (47141 / 100000 : ℝ) * (hre4 ^ 2 + him4 ^ 2) ≤ s_g3 ^ 2)
    (hs_u : 0 ≤ s_u ∧ uh ≤ s_u ^ 2)
    (hs_rem :
      let c_z1 := s_z2h3 * bh ^ 2
      let z1_q := if (1 / 3 : ℝ) ≤ ul then
        max 1 (1 + ul / 3 * bl ^ 2 + (ul - 1) / 6 * (if 1 ≤ ul then bl ^ 3 else bh ^ 3) +
          c4_3 * (3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4)
        else 1
      let z1 := max z1_q (z1b - c_z1 * (3 - ul))
      let e_heh_lo := if (1 / 3 : ℝ) ≤ ul then
        max 0 (2 / 3 * ul * bl ^ 2 + 1 / 2 * (ul - 1) * (if 1 ≤ ul then bl ^ 3 else bh ^ 3) +
          g4_3 * (3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4)
        else 0
      let rem_im := max 0 (z2h - z1 ^ 2 - 3 * e_heh_lo + (3 / 2 : ℝ) * uh * bh ^ 2)
      0 ≤ s_rem ∧ rem_im ≤ s_rem ^ 2)
    (hs_b2 :
      let c_z1 := s_z2h3 * bh ^ 2
      let z1_q := if (1 / 3 : ℝ) ≤ ul then
        max 1 (1 + ul / 3 * bl ^ 2 + (ul - 1) / 6 * (if 1 ≤ ul then bl ^ 3 else bh ^ 3) +
          c4_3 * (3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4)
        else 1
      let z1 := max z1_q (z1b - c_z1 * (3 - ul))
      let e_heh_lo := if (1 / 3 : ℝ) ≤ ul then
        max 0 (2 / 3 * ul * bl ^ 2 + 1 / 2 * (ul - 1) * (if 1 ≤ ul then bl ^ 3 else bh ^ 3) +
          g4_3 * (3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4)
        else 0
      let e_retm2_base := 6 * (173206 / 100000 : ℝ) * uh * s_z2h / z1
      let e_retm2 := if 0 < bl then min e_retm2_base ((9 / bl ^ 2) * max 0 (p1h - 2 * e_heh_lo - z1) / z1) else e_retm2_base
      let e_imtm2 := if 1 ≤ ul then
        min e_retm2_base (max 0 (6 * uh - ((27 / 2 : ℝ) * bl / z1h) * (ul - 1) +
          (6 * (141422 / 100000 : ℝ) * uh / z1) * s_rem))
        else e_retm2_base
      0 ≤ s_b2 ∧ 36 * uh * ((19 / 720 : ℝ) ^ 2 * e_retm2 + (13 / 720 : ℝ) ^ 2 * e_imtm2) ≤ s_b2 ^ 2)
    (hs_b3 :
      let c_z1 := s_z2h3 * bh ^ 2
      let z1_q := if (1 / 3 : ℝ) ≤ ul then
        max 1 (1 + ul / 3 * bl ^ 2 + (ul - 1) / 6 * (if 1 ≤ ul then bl ^ 3 else bh ^ 3) +
          c4_3 * (3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4)
        else 1
      let z1 := max z1_q (z1b - c_z1 * (3 - ul))
      let dsq := z2h / z1 ^ 2 - 1
      0 ≤ s_b3 ∧ (1 + dsq) * z2h ≤ s_b3 ^ 2)
    (hval :
      let c_z1 := s_z2h3 * bh ^ 2
      let z1_q := if (1 / 3 : ℝ) ≤ ul then
        max 1 (1 + ul / 3 * bl ^ 2 + (ul - 1) / 6 * (if 1 ≤ ul then bl ^ 3 else bh ^ 3) +
          c4_3 * (3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4)
        else 1
      let z1 := max z1_q (z1b - c_z1 * (3 - ul))
      let T1 := (bh / 8) * s_t1
      let T2a := s_t2a / z1
      let qG := (bh / 6) * s_qG
      let T2b := (3 / 2 : ℝ) * (s_eh + s_f0h) * s_gph / z1
      let LamG := (T2a + T2b) / (1 - qG)
      let c0_m_r0 := (4 / 5 : ℝ) * ul + if 2 ≤ ul then (9 / 10 : ℝ) * (ul - 2) else 0
      let lhs := 1 + (bl ^ 2 / 24) * c0_m_r0
      let B1 := (9 / 10 : ℝ) * s_u
      let B3 := s_g3 * s_b3 / z1
      let nl := (bh / 2) * (B1 + s_b2 + B3)
      qG < 1 ∧ 14 * (T1 + (bh ^ 2 / 24) * (T2a + qG * LamG + nl)) / lhs ≤ cap) :
    su3RowW1TightAt β u ≤ cap := by
  have hβ : 0 < β := hbc.hβ
  have hbl0 : 0 ≤ bl := hbc.hbl0
  have hbl : bl ≤ β := hbc.hbl
  have hbh : β ≤ bh := hbc.hbh
  have hbh_half : bh ≤ 1 / 2 := hbc.hbh_half
  have hbh_pos : 0 < bh := lt_of_lt_of_le hβ hbh
  have hu0 : 0 ≤ u := hul0.trans hul
  have hu3 : u ≤ 3 := huh.trans huh3
  have hβ2_le : β ^ 2 ≤ bh ^ 2 := pow_le_pow_left₀ hβ.le hbh 2
  have hbl2_le : bl ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hbl0 hbl 2
  have hbl3_le : bl ^ 3 ≤ β ^ 3 := pow_le_pow_left₀ hbl0 hbl 3
  have hβ3_le : β ^ 3 ≤ bh ^ 3 := pow_le_pow_left₀ hβ.le hbh 3
  have hbl4_le : bl ^ 4 ≤ β ^ 4 := pow_le_pow_left₀ hbl0 hbl 4
  have hZ2_ge1 : 1 ≤ Z2JensHi β := Z2JensHi_ge_one hβ
  have hZ2_pos : 0 < Z2JensHi β := lt_of_lt_of_le zero_lt_one hZ2_ge1
  have hz2h_pos : 0 < z2h := lt_of_lt_of_le hZ2_pos hbc.hz2h
  have hZ1h_pos : 0 < Z2JensHi (β / 2) := lt_of_lt_of_le zero_lt_one (Z2JensHi_ge_one (by linarith))
  have hz1h_pos : 0 < z1h := lt_of_lt_of_le hZ1h_pos hbc.hz1h
  -- Name the rational box quantities
  let c_z1 : ℝ := s_z2h3 * bh ^ 2
  let z1_q : ℝ := if (1 / 3 : ℝ) ≤ ul then
    max 1 (1 + ul / 3 * bl ^ 2 + (ul - 1) / 6 * (if 1 ≤ ul then bl ^ 3 else bh ^ 3) +
      c4_3 * (3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4)
    else 1
  let z1_b : ℝ := max z1_q (z1b - c_z1 * (3 - ul))
  let z2_lo_b : ℝ := if (1 / 3 : ℝ) ≤ ul then
    max 1 (1 + 4 * ul / 3 * bl ^ 2 + 4 * (ul - 1) / 3 * (if 1 ≤ ul then bl ^ 3 else bh ^ 3) +
      16 * c4_6 * (3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4)
    else 1
  let e_heh_b : ℝ := if (1 / 3 : ℝ) ≤ ul then
    max 0 (2 / 3 * ul * bl ^ 2 + 1 / 2 * (ul - 1) * (if 1 ≤ ul then bl ^ 3 else bh ^ 3) +
      g4_3 * (3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4)
    else 0
  have hz1q_ge1 : 1 ≤ z1_q := by
    dsimp only [z1_q]; by_cases h13 : (1 / 3 : ℝ) ≤ ul
    · rw [if_pos h13]; exact le_max_left 1 _
    · rw [if_neg h13]
  have hz1b_ge1 : 1 ≤ z1_b := le_max_of_le_left hz1q_ge1
  have hz1b_pos : 0 < z1_b := lt_of_lt_of_le zero_lt_one hz1b_ge1
  have hz2lo_b_ge1 : 1 ≤ z2_lo_b := by
    dsimp only [z2_lo_b]; by_cases h13 : (1 / 3 : ℝ) ≤ ul
    · rw [if_pos h13]; exact le_max_left 1 _
    · rw [if_neg h13]
  have heh_b_nn : 0 ≤ e_heh_b := by
    dsimp only [e_heh_b]; by_cases h13 : (1 / 3 : ℝ) ≤ ul
    · rw [if_pos h13]; exact le_max_left 0 _
    · rw [if_neg h13]
  -- Helper: `(ul - 1) * (if 1 ≤ ul then bl^3 else bh^3) ≤ (u - 1) * β^3`
  have ht3_le : (ul - 1) * (if 1 ≤ ul then bl ^ 3 else bh ^ 3) ≤ (u - 1) * β ^ 3 := by
    have hstep1 : (ul - 1) * β ^ 3 ≤ (u - 1) * β ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hβ.le 3)
    refine le_trans ?_ hstep1
    split_ifs with h1
    · exact mul_le_mul_of_nonneg_left hbl3_le (by linarith)
    · push Not at h1; nlinarith only [h1, hβ3_le]
  -- Helper: when `1 / 3 ≤ ul`, `0 ≤ 3/2 * ul^2 - 1/2 * ul ≤ 3/2 * u^2 - 1/2 * u`
  have hq4_mono (h13 : (1 / 3 : ℝ) ≤ ul) :
      0 ≤ 3 / 2 * ul ^ 2 - 1 / 2 * ul ∧ 3 / 2 * ul ^ 2 - 1 / 2 * ul ≤ 3 / 2 * u ^ 2 - 1 / 2 * u :=
    ⟨by nlinarith only [h13], by nlinarith only [h13, hul]⟩
  -- Compare `z1_b ≤ w1TightZ1 β u`, `z2_lo_b ≤ w1TightZ2Lo β u`, `e_heh_b ≤ w1TightEHehLo β u`
  have hz1_le : z1_b ≤ w1TightZ1 β u := by
    unfold w1TightZ1; dsimp only [z1_b]
    refine max_le_max ?_ ?_
    · dsimp only [z1_q]
      by_cases h13 : (1 / 3 : ℝ) ≤ ul
      · have hu13 : (1 / 3 : ℝ) ≤ u := h13.trans hul
        rw [if_pos h13, if_pos hu13]
        refine max_le_max le_rfl ?_
        obtain ⟨hq0, hqm⟩ := hq4_mono h13
        have h2 : ul / 3 * bl ^ 2 ≤ u / 3 * β ^ 2 :=
          mul_le_mul (by linarith) hbl2_le (sq_nonneg bl) (by linarith)
        have h3 : (ul - 1) / 6 * (if 1 ≤ ul then bl ^ 3 else bh ^ 3) ≤ (u - 1) / 6 * β ^ 3 := by
          linarith [ht3_le]
        have h4 : c4_3 * (3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4 ≤
            c4Low (3 * β) * (3 / 2 * u ^ 2 - 1 / 2 * u) * β ^ 4 := by
          have hc4p : 0 < c4Low (3 * β) := c4Low_pos (by positivity)
          have ha : c4_3 * ((3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4) ≤
              c4Low (3 * β) * ((3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4) :=
            mul_le_mul_of_nonneg_right hbc.hc4_3 (mul_nonneg hq0 (pow_nonneg hbl0 4))
          have hb : c4Low (3 * β) * ((3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4) ≤
              c4Low (3 * β) * ((3 / 2 * u ^ 2 - 1 / 2 * u) * β ^ 4) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hqm hbl4_le (pow_nonneg hbl0 4) (hq0.trans hqm)) hc4p.le
          linarith [ha.trans hb]
        linarith
      · rw [if_neg h13]
        split_ifs
        · exact le_max_left 1 _
        · exact le_rfl
    · have hsq3 : Real.sqrt (Z2JensHi β / 3) ≤ s_z2h3 :=
        b_sqrt_le_of_sq hbc.hs_z2h3.1 ((div_le_div_of_nonneg_right hbc.hz2h (by norm_num)).trans hbc.hs_z2h3.2)
      have hterm : Real.sqrt (Z2JensHi β / 3) * β ^ 2 * (3 - u) ≤ c_z1 * (3 - ul) := by
        dsimp only [c_z1]
        have h1 : Real.sqrt (Z2JensHi β / 3) * β ^ 2 ≤ s_z2h3 * bh ^ 2 :=
          mul_le_mul hsq3 hβ2_le (sq_nonneg β) hbc.hs_z2h3.1
        exact mul_le_mul h1 (by linarith) (by linarith) (mul_nonneg hbc.hs_z2h3.1 (sq_nonneg bh))
      linarith [hbc.hz1b]
  have hz2lo_le : z2_lo_b ≤ w1TightZ2Lo β u := by
    unfold w1TightZ2Lo; dsimp only [z2_lo_b]
    by_cases h13 : (1 / 3 : ℝ) ≤ ul
    · have hu13 : (1 / 3 : ℝ) ≤ u := h13.trans hul
      rw [if_pos h13, if_pos hu13]
      refine max_le_max le_rfl ?_
      obtain ⟨hq0, hqm⟩ := hq4_mono h13
      have h2 : 4 * ul / 3 * bl ^ 2 ≤ 4 * u / 3 * β ^ 2 :=
        mul_le_mul (by linarith) hbl2_le (sq_nonneg bl) (by linarith)
      have h3 : 4 * (ul - 1) / 3 * (if 1 ≤ ul then bl ^ 3 else bh ^ 3) ≤ 4 * (u - 1) / 3 * β ^ 3 := by
        linarith [ht3_le]
      have h4 : 16 * c4_6 * (3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4 ≤
          16 * c4Low (6 * β) * (3 / 2 * u ^ 2 - 1 / 2 * u) * β ^ 4 := by
        have hc4p : 0 < c4Low (6 * β) := c4Low_pos (by positivity)
        have ha : c4_6 * ((3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4) ≤
            c4Low (6 * β) * ((3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4) :=
          mul_le_mul_of_nonneg_right hbc.hc4_6 (mul_nonneg hq0 (pow_nonneg hbl0 4))
        have hb : c4Low (6 * β) * ((3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4) ≤
            c4Low (6 * β) * ((3 / 2 * u ^ 2 - 1 / 2 * u) * β ^ 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hqm hbl4_le (pow_nonneg hbl0 4) (hq0.trans hqm)) hc4p.le
        linarith [ha.trans hb]
      linarith
    · rw [if_neg h13]
      split_ifs
      · exact le_max_left 1 _
      · exact le_rfl
  have heh_le : e_heh_b ≤ w1TightEHehLo β u := by
    unfold w1TightEHehLo; dsimp only [e_heh_b]
    by_cases h13 : (1 / 3 : ℝ) ≤ ul
    · have hu13 : (1 / 3 : ℝ) ≤ u := h13.trans hul
      rw [if_pos h13, if_pos hu13]
      refine max_le_max le_rfl ?_
      obtain ⟨hq0, hqm⟩ := hq4_mono h13
      have h2 : 2 / 3 * ul * bl ^ 2 ≤ 2 / 3 * u * β ^ 2 :=
        mul_le_mul (by linarith) hbl2_le (sq_nonneg bl) (by linarith)
      have h3 : 1 / 2 * (ul - 1) * (if 1 ≤ ul then bl ^ 3 else bh ^ 3) ≤ 1 / 2 * (u - 1) * β ^ 3 := by
        linarith [ht3_le]
      have h4 : g4_3 * (3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4 ≤
          g4Low (3 * β) * (3 / 2 * u ^ 2 - 1 / 2 * u) * β ^ 4 := by
        have hg4p : 0 < g4Low (3 * β) := g4Low_pos (by positivity)
        have ha : g4_3 * ((3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4) ≤
            g4Low (3 * β) * ((3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4) :=
          mul_le_mul_of_nonneg_right hbc.hg4_3 (mul_nonneg hq0 (pow_nonneg hbl0 4))
        have hb : g4Low (3 * β) * ((3 / 2 * ul ^ 2 - 1 / 2 * ul) * bl ^ 4) ≤
            g4Low (3 * β) * ((3 / 2 * u ^ 2 - 1 / 2 * u) * β ^ 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hqm hbl4_le (pow_nonneg hbl0 4) (hq0.trans hqm)) hg4p.le
        linarith [ha.trans hb]
      linarith
    · rw [if_neg h13]
      split_ifs
      · exact le_max_left 0 _
      · exact le_rfl
  -- Realize `u` by the 1-element staple `M_u = (6 * √(u / 3)) • I₃` to get `z2_lo_b ≤ z2h` and `z1_b^2 ≤ z2h` for FREE!
  have hrealize : z2_lo_b ≤ z2h ∧ z1_b ^ 2 ≤ z2h := by
    let w1 : Fin 1 → ℝ := fun _ => 6 * Real.sqrt (u / 3)
    let S1 : Fin 1 → G3 := fun _ => 1
    have hw1 : ∀ i : Fin 1, 0 ≤ w1 i := fun _ => mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hsum1 : ∑ i : Fin 1, w1 i ≤ 6 := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, w1]
      have hs1 : Real.sqrt (u / 3) ≤ 1 := b_sqrt_le_of_sq zero_le_one (by linarith)
      linarith
    have hu_eq : ‖∑ i : Fin 1, w1 i • su3Mat (S1 i)‖ ^ 2 / 36 = u := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, w1, S1]
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)),
        b_su3Mat_norm, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num)]
      ring
    have hm := su3_staple_Z1_Z2_Eh_bounds hβ (by linarith) w1 hw1 hsum1 S1
    have hx := su3_staple_extra_bounds hβ (by linarith) w1 hw1 hsum1 S1
    rcases hm with ⟨_, _, _, hZ1g1, hZ1p, hZ2g1, hZ2p, hZ2hi, _⟩
    rcases hx with ⟨_, _, _, hZ1n3⟩
    rw [hu_eq] at hZ1p hZ2p hZ1n3
    let h_u : G3 → ℝ := fun v => (β / 3) * (su3Mat v * ∑ i : Fin 1, w1 i • su3Mat (S1 i)).trace.re
    have chu : Continuous h_u :=
      continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
    have hz1_act_le : w1TightZ1 β u ≤ ∫ v : G3, Real.exp (h_u v) ∂su3Haar := by
      unfold w1TightZ1; refine max_le ?_ hZ1n3
      split_ifs
      · exact max_le hZ1g1 hZ1p
      · exact hZ1g1
    have hz2_act_le : w1TightZ2Lo β u ≤ ∫ v : G3, Real.exp (2 * h_u v) ∂su3Haar := by
      unfold w1TightZ2Lo
      split_ifs
      · exact max_le hZ2g1 hZ2p
      · exact hZ2g1
    have hZ1sq_le : (∫ v : G3, Real.exp (h_u v) ∂su3Haar) ^ 2 ≤ ∫ v : G3, Real.exp (2 * h_u v) ∂su3Haar := by
      have hcs := b_cs_integral su3Haar (f := fun _ => (1 : ℝ)) (g := fun v => Real.exp (h_u v))
        continuous_const (Real.continuous_exp.comp chu)
      simp only [one_mul, one_pow, integral_const, probReal_univ, one_smul] at hcs
      have hsq : (∫ v : G3, Real.exp (h_u v) ^ 2 ∂su3Haar) = ∫ v : G3, Real.exp (2 * h_u v) ∂su3Haar :=
        integral_congr_ae (.of_forall fun v => by dsimp only; rw [sq, ← Real.exp_add, ← two_mul])
      rwa [hsq] at hcs
    exact ⟨hz2lo_le.trans (hz2_act_le.trans (hZ2hi.trans hbc.hz2h)),
      (pow_le_pow_left₀ hz1b_pos.le (hz1_le.trans hz1_act_le) 2).trans (hZ1sq_le.trans (hZ2hi.trans hbc.hz2h))⟩
  -- Unfold `su3RowW1TightAt β u` and compare component-by-component
  unfold su3RowW1TightAt
  dsimp only
  let z1_act := w1TightZ1 β u
  let z2lo_act := w1TightZ2Lo β u
  let csh_act := max 0 (3 * β - 1)
  let eh_act := GZeroJensHi β + csh_act * (Z2JensHi β - z2lo_act)
  let dsq_act := max 0 (Z2JensHi β / z1_act ^ 2 - 1)
  let dsq_b := z2h / z1_b ^ 2 - 1
  have hz1_act_pos : 0 < z1_act := lt_of_lt_of_le hz1b_pos hz1_le
  have hdsq_b_nn : 0 ≤ dsq_b := by
    dsimp only [dsq_b]; rw [sub_nonneg, one_le_div (sq_pos_of_pos hz1b_pos)]; exact hrealize.2
  have hdsq_le : dsq_act ≤ dsq_b := by
    refine max_le hdsq_b_nn ?_
    have h1 : Z2JensHi β / z1_act ^ 2 ≤ z2h / z1_b ^ 2 :=
      (div_le_div_of_nonneg_right hbc.hz2h (sq_nonneg z1_act)).trans
        (div_le_div_of_nonneg_left hz2h_pos.le (sq_pos_of_pos hz1b_pos) (pow_le_pow_left₀ hz1b_pos.le hz1_le 2))
    linarith
  have hcsh_le : csh_act ≤ max 0 (3 * bh - 1) := max_le_max le_rfl (by linarith)
  have heh_act_le : eh_act ≤ gzh + max 0 (3 * bh - 1) * (z2h - z2_lo_b) := by
    dsimp only [eh_act]
    have hdiff : Z2JensHi β - z2lo_act ≤ z2h - z2_lo_b := by linarith [hbc.hz2h, hz2lo_le]
    have hterm : csh_act * (Z2JensHi β - z2lo_act) ≤ max 0 (3 * bh - 1) * (z2h - z2_lo_b) := by
      by_cases hd : 0 ≤ Z2JensHi β - z2lo_act
      · exact mul_le_mul hcsh_le hdiff hd (le_max_left 0 _)
      · push Not at hd
        have hl : csh_act * (Z2JensHi β - z2lo_act) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_max_left 0 _) hd.le
        have hr : 0 ≤ max 0 (3 * bh - 1) * (z2h - z2_lo_b) :=
          mul_nonneg (le_max_left 0 _) (by linarith [hrealize.1])
        linarith
    linarith [hbc.hgzh]
  -- Component bounds: `T1`, `T2a`, `qG`, `T2b`, `LamG`, `B1`, `B2`, `B3`, `nl`, `lhs`
  have hs_dsq_act : Real.sqrt ((11 / 324 : ℝ) * dsq_act) ≤ s_dsq :=
    b_sqrt_le_of_sq hs_dsq.1 ((mul_le_mul_of_nonneg_left hdsq_le (by norm_num)).trans hs_dsq.2)
  have hs_t1_act : Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq_act)) ≤ s_t1 :=
    b_sqrt_le_of_sq hs_t1.1 (by linarith [hs_dsq_act, hs_t1.2])
  have hT1_le : (β / 8) * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq_act)) ≤ (bh / 8) * s_t1 :=
    mul_le_mul (by linarith) hs_t1_act (Real.sqrt_nonneg _) (by linarith)
  have hs_t2a_act : Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) ≤ s_t2a :=
    b_sqrt_le_of_sq hs_t2a.1 ((mul_le_mul (mul_le_mul_of_nonneg_left huh (by norm_num)) hbc.hz2h
      hZ2_pos.le (mul_nonneg (by norm_num) (hul0.trans hulh))).trans hs_t2a.2)
  have hT2a_le : Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) / z1_act ≤ s_t2a / z1_b :=
    (div_le_div_of_nonneg_right hs_t2a_act hz1_act_pos.le).trans
      (div_le_div_of_nonneg_left hs_t2a.1 hz1b_pos hz1_le)
  have hs_qG_act : Real.sqrt (3 * u) ≤ s_qG :=
    b_sqrt_le_of_sq hs_qG.1 (by linarith [hs_qG.2])
  have hqG_le : (β / 6) * Real.sqrt (3 * u) ≤ (bh / 6) * s_qG :=
    mul_le_mul (by linarith) hs_qG_act (Real.sqrt_nonneg _) (by linarith)
  have hqG_lt1 : (bh / 6) * s_qG < 1 := hval.1
  have hs_eh_act : Real.sqrt ((4 / 3 : ℝ) * eh_act) ≤ s_eh :=
    b_sqrt_le_of_sq hs_eh.1 ((mul_le_mul_of_nonneg_left heh_act_le (by norm_num)).trans hs_eh.2)
  have hs_f0_act : Real.sqrt (F0JensHi β) ≤ s_f0h :=
    b_sqrt_le_of_sq hbc.hs_f0h.1 (hbc.hf0h.trans hbc.hs_f0h.2)
  have hs_gph_act : Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) ≤ s_gph :=
    b_sqrt_le_of_sq hs_gph.1 (by linarith [hs_gph.2])
  have hT2b_le : (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * eh_act) + Real.sqrt (F0JensHi β)) *
      Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / z1_act ≤
      (3 / 2 : ℝ) * (s_eh + s_f0h) * s_gph / z1_b := by
    have hnum : (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * eh_act) + Real.sqrt (F0JensHi β)) *
        Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) ≤ (3 / 2 : ℝ) * (s_eh + s_f0h) * s_gph :=
      mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hs_eh_act hs_f0_act) (by norm_num))
        hs_gph_act (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (add_nonneg hs_eh.1 hbc.hs_f0h.1))
    exact (div_le_div_of_nonneg_right hnum hz1_act_pos.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hs_eh.1 hbc.hs_f0h.1)) hs_gph.1)
        hz1b_pos hz1_le)
  have hLamG_le :
      (Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) / z1_act +
        (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * eh_act) + Real.sqrt (F0JensHi β)) *
          Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / z1_act) / (1 - (β / 6) * Real.sqrt (3 * u)) ≤
      (s_t2a / z1_b + (3 / 2 : ℝ) * (s_eh + s_f0h) * s_gph / z1_b) / (1 - (bh / 6) * s_qG) := by
    have h1q_pos : 0 < 1 - (bh / 6) * s_qG := sub_pos.mpr hqG_lt1
    have hnum_nn : 0 ≤ s_t2a / z1_b + (3 / 2 : ℝ) * (s_eh + s_f0h) * s_gph / z1_b :=
      add_nonneg (div_nonneg hs_t2a.1 hz1b_pos.le)
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hs_eh.1 hbc.hs_f0h.1)) hs_gph.1) hz1b_pos.le)
    exact (div_le_div_of_nonneg_right (add_le_add hT2a_le hT2b_le) (by linarith)).trans
      (div_le_div_of_nonneg_left hnum_nn h1q_pos (by linarith))
  have hqLam_le :
      ((β / 6) * Real.sqrt (3 * u)) *
        ((Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) / z1_act +
          (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * eh_act) + Real.sqrt (F0JensHi β)) *
            Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / z1_act) / (1 - (β / 6) * Real.sqrt (3 * u))) ≤
      ((bh / 6) * s_qG) *
        ((s_t2a / z1_b + (3 / 2 : ℝ) * (s_eh + s_f0h) * s_gph / z1_b) / (1 - (bh / 6) * s_qG)) :=
    mul_le_mul hqG_le hLamG_le
      (div_nonneg (add_nonneg (div_nonneg (Real.sqrt_nonneg _) hz1_act_pos.le)
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _)) hz1_act_pos.le)) (by linarith))
      (mul_nonneg (by linarith) hs_qG.1)
  have hB1_le : (9 / 10 : ℝ) * Real.sqrt u ≤ (9 / 10 : ℝ) * s_u :=
    mul_le_mul_of_nonneg_left (b_sqrt_le_of_sq hs_u.1 (huh.trans hs_u.2)) (by norm_num)
  have hG3_le : w1TightG3L2 u ≤ s_g3 := by
    unfold w1TightG3L2
    dsimp only
    have hg0c_a : Real.sqrt (20 * u * (36 * u) * Real.sqrt (11 / 324)) ≤ s_g0ca :=
      b_sqrt_le_of_sq hs_g0ca.1 ((mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
        b_const_s11 (Real.sqrt_nonneg _) (by nlinarith only [hul0, hulh])).trans hs_g0ca.2)
    have hg0c_b : 36 * Real.sqrt (Real.sqrt (125 / 648)) + 36 * Real.sqrt (Real.sqrt (275 / 26244)) * (3 - u) ≤
        36 * (66274 / 100000 : ℝ) + 36 * (31996 / 100000 : ℝ) * (3 - ul) := by
      have h1 : 36 * Real.sqrt (Real.sqrt (125 / 648)) ≤ 36 * (66274 / 100000 : ℝ) :=
        mul_le_mul_of_nonneg_left b_const_g0c_base (by norm_num)
      have h2 : 36 * Real.sqrt (Real.sqrt (275 / 26244)) * (3 - u) ≤ 36 * (31996 / 100000 : ℝ) * (3 - ul) :=
        mul_le_mul (mul_le_mul_of_nonneg_left b_const_g0c_err (by norm_num)) (by linarith)
          (by linarith) (by norm_num)
      linarith
    have hg0c : min (Real.sqrt (20 * u * (36 * u) * Real.sqrt (11 / 324)))
        (36 * Real.sqrt (Real.sqrt (125 / 648)) + 36 * Real.sqrt (Real.sqrt (275 / 26244)) * (3 - u)) ≤
        min s_g0ca (36 * (66274 / 100000 : ℝ) + 36 * (31996 / 100000 : ℝ) * (3 - ul)) :=
      min_le_min hg0c_a hg0c_b
    have hg0c_nn : 0 ≤ min (Real.sqrt (20 * u * (36 * u) * Real.sqrt (11 / 324)))
        (36 * Real.sqrt (Real.sqrt (125 / 648)) + 36 * Real.sqrt (Real.sqrt (275 / 26244)) * (3 - u)) :=
      le_min (Real.sqrt_nonneg _) (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)))
    have him2 : Real.sqrt (Real.sqrt (289 / 648)) * (36 * u) ≤ (81722 / 100000 : ℝ) * (36 * uh) :=
      mul_le_mul b_const_im2 (by linarith) (by linarith) (by norm_num)
    have himt : Real.sqrt (Real.sqrt (1 / 9)) * (36 * u) ≤ (57736 / 100000 : ℝ) * (36 * uh) :=
      mul_le_mul b_const_imtmm (by linarith) (by linarith) (by norm_num)
    have hreim : min (18 * u) (36 * Real.sqrt (Real.sqrt (69 / 128)) + 18 * (3 - u)) ≤
        min (18 * uh) (36 * (85687 / 100000 : ℝ) + 18 * (3 - ul)) :=
      min_le_min (by linarith) (by linarith [mul_le_mul_of_nonneg_left b_const_reim_b (by norm_num : (0 : ℝ) ≤ 36)])
    have hreim_nn : 0 ≤ min (18 * u) (36 * Real.sqrt (Real.sqrt (69 / 128)) + 18 * (3 - u)) :=
      le_min (by linarith) (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith))
    have hhre : (19 / 360 : ℝ) * min (Real.sqrt (20 * u * (36 * u) * Real.sqrt (11 / 324)))
          (36 * Real.sqrt (Real.sqrt (125 / 648)) + 36 * Real.sqrt (Real.sqrt (275 / 26244)) * (3 - u)) +
        (1 / 1080 : ℝ) * (Real.sqrt (Real.sqrt (289 / 648)) * (36 * u)) ≤
        (19 / 360 : ℝ) * min s_g0ca (36 * (66274 / 100000 : ℝ) + 36 * (31996 / 100000 : ℝ) * (3 - ul)) +
        (1 / 1080 : ℝ) * ((81722 / 100000 : ℝ) * (36 * uh)) := by linarith
    have hhre_nn : 0 ≤ (19 / 360 : ℝ) * min (Real.sqrt (20 * u * (36 * u) * Real.sqrt (11 / 324)))
          (36 * Real.sqrt (Real.sqrt (125 / 648)) + 36 * Real.sqrt (Real.sqrt (275 / 26244)) * (3 - u)) +
        (1 / 1080 : ℝ) * (Real.sqrt (Real.sqrt (289 / 648)) * (36 * u)) :=
      add_nonneg (mul_nonneg (by norm_num) hg0c_nn)
        (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (by linarith)))
    have hhim : (1 / 720 : ℝ) * (Real.sqrt (Real.sqrt (1 / 9)) * (36 * u)) +
        (1 / 60 : ℝ) * min (18 * u) (36 * Real.sqrt (Real.sqrt (69 / 128)) + 18 * (3 - u)) ≤
        (1 / 720 : ℝ) * ((57736 / 100000 : ℝ) * (36 * uh)) +
        (1 / 60 : ℝ) * min (18 * uh) (36 * (85687 / 100000 : ℝ) + 18 * (3 - ul)) := by linarith
    have hhim_nn : 0 ≤ (1 / 720 : ℝ) * (Real.sqrt (Real.sqrt (1 / 9)) * (36 * u)) +
        (1 / 60 : ℝ) * min (18 * u) (36 * Real.sqrt (Real.sqrt (69 / 128)) + 18 * (3 - u)) :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (by linarith)))
        (mul_nonneg (by norm_num) hreim_nn)
    refine b_sqrt_le_of_sq hs_g3.1 ?_
    refine le_trans (mul_le_mul b_const_s29
      (add_le_add (pow_le_pow_left₀ hhre_nn hhre 2) (pow_le_pow_left₀ hhim_nn hhim 2))
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)) hs_g3.2
  have hs_b3_act : Real.sqrt ((1 + dsq_act) * Z2JensHi β) ≤ s_b3 :=
    b_sqrt_le_of_sq hs_b3.1 ((mul_le_mul (by linarith [hdsq_le]) hbc.hz2h hZ2_pos.le (by linarith [hdsq_b_nn])).trans hs_b3.2)
  have hB3_le : w1TightG3L2 u * Real.sqrt ((1 + dsq_act) * Z2JensHi β) / z1_act ≤ s_g3 * s_b3 / z1_b :=
    (div_le_div_of_nonneg_right (mul_le_mul hG3_le hs_b3_act (Real.sqrt_nonneg _) hs_g3.1) hz1_act_pos.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hs_g3.1 hs_b3.1) hz1b_pos hz1_le)
  have hB2_le : Real.sqrt (36 * u * ((19 / 720 : ℝ) ^ 2 * w1TightERetm2 β u +
      (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β u)) ≤ s_b2 := by
    have hs_z2h_act : Real.sqrt (Z2JensHi β) ≤ s_z2h :=
      b_sqrt_le_of_sq hbc.hs_z2h.1 (hbc.hz2h.trans hbc.hs_z2h.2)
    have hbase_le : 6 * Real.sqrt 3 * u * Real.sqrt (Z2JensHi β) / z1_act ≤
        6 * (173206 / 100000 : ℝ) * uh * s_z2h / z1_b := by
      have hnum : 6 * Real.sqrt 3 * u * Real.sqrt (Z2JensHi β) ≤ 6 * (173206 / 100000 : ℝ) * uh * s_z2h :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left b_const_s3 (by norm_num)) huh hu0 (by norm_num))
          hs_z2h_act (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (hul0.trans hulh))
      exact (div_le_div_of_nonneg_right hnum hz1_act_pos.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (hul0.trans hulh)) hbc.hs_z2h.1)
          hz1b_pos hz1_le)
    have heret_le : w1TightERetm2 β u ≤
        (if 0 < bl then min (6 * (173206 / 100000 : ℝ) * uh * s_z2h / z1_b)
          ((9 / bl ^ 2) * max 0 (p1h - 2 * e_heh_b - z1_b) / z1_b)
        else 6 * (173206 / 100000 : ℝ) * uh * s_z2h / z1_b) := by
      unfold w1TightERetm2; dsimp only
      split_ifs with hblp
      · refine min_le_min hbase_le ?_
        have h9 : 9 / β ^ 2 ≤ 9 / bl ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hblp) hbl2_le
        have hm : max 0 (Phi1JensHi β - 2 * w1TightEHehLo β u - w1TightZ1 β u) ≤
            max 0 (p1h - 2 * e_heh_b - z1_b) :=
          max_le_max le_rfl (by linarith [hbc.hp1h, heh_le, hz1_le])
        have hnum : (9 / β ^ 2) * max 0 (Phi1JensHi β - 2 * w1TightEHehLo β u - w1TightZ1 β u) ≤
            (9 / bl ^ 2) * max 0 (p1h - 2 * e_heh_b - z1_b) :=
          mul_le_mul h9 hm (le_max_left 0 _) (div_nonneg (by norm_num) (sq_nonneg bl))
        exact (div_le_div_of_nonneg_right hnum hz1_act_pos.le).trans
          (div_le_div_of_nonneg_left (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg bl)) (le_max_left 0 _))
            hz1b_pos hz1_le)
      · exact min_le_of_left_le hbase_le
    have heim_le : w1TightEImtm2 β u ≤
        (if 1 ≤ ul then
          min (6 * (173206 / 100000 : ℝ) * uh * s_z2h / z1_b)
            (max 0 (6 * uh - ((27 / 2 : ℝ) * bl / z1h) * (ul - 1) +
              (6 * (141422 / 100000 : ℝ) * uh / z1_b) * s_rem))
        else 6 * (173206 / 100000 : ℝ) * uh * s_z2h / z1_b) := by
      unfold w1TightEImtm2; dsimp only
      split_ifs with hu1 hul1
      · refine min_le_min hbase_le (max_le_max le_rfl ?_)
        have hneg : ((27 / 2 : ℝ) * bl / z1h) * (ul - 1) ≤ ((27 / 2 : ℝ) * β / Z2JensHi (β / 2)) * (u - 1) := by
          have hf : (27 / 2 : ℝ) * bl / z1h ≤ (27 / 2 : ℝ) * β / Z2JensHi (β / 2) :=
            (div_le_div_of_nonneg_right (by linarith) hz1h_pos.le).trans
              (div_le_div_of_nonneg_left (by linarith) hZ1h_pos hbc.hz1h)
          exact mul_le_mul hf (by linarith) (by linarith) (div_nonneg (by linarith) hZ1h_pos.le)
        have hrem_le : Real.sqrt (max 0 (Z2JensHi β - z1_act ^ 2 - 3 * w1TightEHehLo β u + (3 / 2 : ℝ) * u * β ^ 2)) ≤ s_rem := by
          refine b_sqrt_le_of_sq hs_rem.1 (le_trans (max_le_max le_rfl ?_) hs_rem.2)
          have h1 : z1_b ^ 2 ≤ z1_act ^ 2 := pow_le_pow_left₀ hz1b_pos.le hz1_le 2
          have h2 : (3 / 2 : ℝ) * u * β ^ 2 ≤ (3 / 2 : ℝ) * uh * bh ^ 2 :=
            mul_le_mul (by linarith) hβ2_le (sq_nonneg β) (by linarith)
          linarith [hbc.hz2h, heh_le]
        have hpos : (6 * Real.sqrt 2 * u / z1_act) *
            Real.sqrt (max 0 (Z2JensHi β - z1_act ^ 2 - 3 * w1TightEHehLo β u + (3 / 2 : ℝ) * u * β ^ 2)) ≤
            (6 * (141422 / 100000 : ℝ) * uh / z1_b) * s_rem := by
          have hc : 6 * Real.sqrt 2 * u / z1_act ≤ 6 * (141422 / 100000 : ℝ) * uh / z1_b :=
            (div_le_div_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left b_const_s2 (by norm_num)) huh hu0 (by norm_num))
              hz1_act_pos.le).trans
              (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (hul0.trans hulh)) hz1b_pos hz1_le)
          exact mul_le_mul hc hrem_le (Real.sqrt_nonneg _)
            (div_nonneg (mul_nonneg (by norm_num) (hul0.trans hulh)) hz1b_pos.le)
        linarith
      · exact min_le_of_left_le hbase_le
      · exfalso; linarith
      · exact hbase_le
    have heret_nn : 0 ≤ w1TightERetm2 β u := by
      unfold w1TightERetm2; dsimp only
      exact le_min (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hu0) (Real.sqrt_nonneg _)) hz1_act_pos.le)
        (div_nonneg (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg β)) (le_max_left 0 _)) hz1_act_pos.le)
    have heim_nn : 0 ≤ w1TightEImtm2 β u := by
      unfold w1TightEImtm2; dsimp only
      have hbn : 0 ≤ 6 * Real.sqrt 3 * u * Real.sqrt (Z2JensHi β) / z1_act :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hu0) (Real.sqrt_nonneg _)) hz1_act_pos.le
      split_ifs
      · exact le_min hbn (le_max_left 0 _)
      · exact hbn
    refine b_sqrt_le_of_sq hs_b2.1 ?_
    have hcomb : (19 / 720 : ℝ) ^ 2 * w1TightERetm2 β u + (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β u ≤
        (19 / 720 : ℝ) ^ 2 * (if 0 < bl then min (6 * (173206 / 100000 : ℝ) * uh * s_z2h / z1_b)
          ((9 / bl ^ 2) * max 0 (p1h - 2 * e_heh_b - z1_b) / z1_b)
          else 6 * (173206 / 100000 : ℝ) * uh * s_z2h / z1_b) +
        (13 / 720 : ℝ) ^ 2 * (if 1 ≤ ul then min (6 * (173206 / 100000 : ℝ) * uh * s_z2h / z1_b)
          (max 0 (6 * uh - ((27 / 2 : ℝ) * bl / z1h) * (ul - 1) +
            (6 * (141422 / 100000 : ℝ) * uh / z1_b) * s_rem))
          else 6 * (173206 / 100000 : ℝ) * uh * s_z2h / z1_b) :=
      add_le_add (mul_le_mul_of_nonneg_left heret_le (sq_nonneg _))
        (mul_le_mul_of_nonneg_left heim_le (sq_nonneg _))
    exact (mul_le_mul (by linarith) hcomb
      (add_nonneg (mul_nonneg (sq_nonneg _) heret_nn) (mul_nonneg (sq_nonneg _) heim_nn))
      (by linarith)).trans hs_b2.2
  have hnl_le : (β / 2) * ((9 / 10 : ℝ) * Real.sqrt u +
      Real.sqrt (36 * u * ((19 / 720 : ℝ) ^ 2 * w1TightERetm2 β u + (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β u)) +
      w1TightG3L2 u * Real.sqrt ((1 + dsq_act) * Z2JensHi β) / z1_act) ≤
      (bh / 2) * ((9 / 10 : ℝ) * s_u + s_b2 + s_g3 * s_b3 / z1_b) :=
    mul_le_mul (by linarith) (add_le_add (add_le_add hB1_le hB2_le) hB3_le)
      (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hz1_act_pos.le))
      (by linarith)
  have hnum_le :
      (β / 8) * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq_act)) +
      (β ^ 2 / 24) * (Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) / z1_act +
        ((β / 6) * Real.sqrt (3 * u)) *
          ((Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) / z1_act +
            (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * eh_act) + Real.sqrt (F0JensHi β)) *
              Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / z1_act) / (1 - (β / 6) * Real.sqrt (3 * u))) +
        (β / 2) * ((9 / 10 : ℝ) * Real.sqrt u +
          Real.sqrt (36 * u * ((19 / 720 : ℝ) ^ 2 * w1TightERetm2 β u + (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β u)) +
          w1TightG3L2 u * Real.sqrt ((1 + dsq_act) * Z2JensHi β) / z1_act)) ≤
      (bh / 8) * s_t1 + (bh ^ 2 / 24) * (s_t2a / z1_b +
        ((bh / 6) * s_qG) *
          ((s_t2a / z1_b + (3 / 2 : ℝ) * (s_eh + s_f0h) * s_gph / z1_b) / (1 - (bh / 6) * s_qG)) +
        (bh / 2) * ((9 / 10 : ℝ) * s_u + s_b2 + s_g3 * s_b3 / z1_b)) := by
    have hbr_nn : 0 ≤ Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) / z1_act +
        ((β / 6) * Real.sqrt (3 * u)) *
          ((Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) / z1_act +
            (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * eh_act) + Real.sqrt (F0JensHi β)) *
              Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / z1_act) / (1 - (β / 6) * Real.sqrt (3 * u))) +
        (β / 2) * ((9 / 10 : ℝ) * Real.sqrt u +
          Real.sqrt (36 * u * ((19 / 720 : ℝ) ^ 2 * w1TightERetm2 β u + (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β u)) +
          w1TightG3L2 u * Real.sqrt ((1 + dsq_act) * Z2JensHi β) / z1_act) :=
      add_nonneg (add_nonneg (div_nonneg (Real.sqrt_nonneg _) hz1_act_pos.le)
        (mul_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
          (div_nonneg (add_nonneg (div_nonneg (Real.sqrt_nonneg _) hz1_act_pos.le)
            (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
              (Real.sqrt_nonneg _)) hz1_act_pos.le)) (by linarith))))
        (mul_nonneg (by linarith) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)) (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hz1_act_pos.le)))
    exact add_le_add hT1_le (mul_le_mul (div_le_div_of_nonneg_right hβ2_le (by norm_num))
      (add_le_add (add_le_add hT2a_le hqLam_le) hnl_le) hbr_nn (div_nonneg (sq_nonneg bh) (by norm_num)))
  have hc0_le : (4 / 5 : ℝ) * ul + (if 2 ≤ ul then (9 / 10 : ℝ) * (ul - 2) else 0) ≤
      (4 / 5 : ℝ) * u + max 0 ((9 / 10 : ℝ) * (u - 2)) := by
    split_ifs with h2
    · exact add_le_add (by linarith) (le_max_of_le_right (by linarith))
    · exact add_le_add (by linarith) (le_max_left 0 _)
  have hc0_b_nn : 0 ≤ (4 / 5 : ℝ) * ul + (if 2 ≤ ul then (9 / 10 : ℝ) * (ul - 2) else 0) := by
    split_ifs with h2 <;> linarith
  have hlhs_le : 1 + (bl ^ 2 / 24) * ((4 / 5 : ℝ) * ul + (if 2 ≤ ul then (9 / 10 : ℝ) * (ul - 2) else 0)) ≤
      1 + (β ^ 2 / 24) * ((4 / 5 : ℝ) * u + max 0 ((9 / 10 : ℝ) * (u - 2))) :=
    add_le_add le_rfl (mul_le_mul (div_le_div_of_nonneg_right hbl2_le (by norm_num)) hc0_le hc0_b_nn
      (div_nonneg (sq_nonneg β) (by norm_num)))
  have hlhs_b_pos : 0 < 1 + (bl ^ 2 / 24) * ((4 / 5 : ℝ) * ul + (if 2 ≤ ul then (9 / 10 : ℝ) * (ul - 2) else 0)) := by
    have hsq24 : 0 ≤ bl ^ 2 / 24 := div_nonneg (sq_nonneg bl) (by norm_num)
    linarith [mul_nonneg hsq24 hc0_b_nn]
  have hrhs_num_nn : 0 ≤ 14 * ((bh / 8) * s_t1 + (bh ^ 2 / 24) * (s_t2a / z1_b +
      ((bh / 6) * s_qG) *
        ((s_t2a / z1_b + (3 / 2 : ℝ) * (s_eh + s_f0h) * s_gph / z1_b) / (1 - (bh / 6) * s_qG)) +
      (bh / 2) * ((9 / 10 : ℝ) * s_u + s_b2 + s_g3 * s_b3 / z1_b))) :=
    mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by linarith) hs_t1.1)
      (mul_nonneg (div_nonneg (sq_nonneg bh) (by norm_num))
        (add_nonneg (add_nonneg (div_nonneg hs_t2a.1 hz1b_pos.le)
          (mul_nonneg (mul_nonneg (by linarith) hs_qG.1)
            (div_nonneg (add_nonneg (div_nonneg hs_t2a.1 hz1b_pos.le)
              (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hs_eh.1 hbc.hs_f0h.1)) hs_gph.1)
                hz1b_pos.le)) (sub_pos.mpr hqG_lt1).le)))
          (mul_nonneg (by linarith) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hs_u.1) hs_b2.1)
            (div_nonneg (mul_nonneg hs_g3.1 hs_b3.1) hz1b_pos.le))))))
  refine le_trans ?_ hval.2
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le (by norm_num))
    (hlhs_b_pos.trans_le hlhs_le).le).trans
    (div_le_div_of_nonneg_left hrhs_num_nn hlhs_b_pos hlhs_le)

-- b1_6: bl=451/1000, bh=23/50, cap=53/50
private lemma bds_band_b1_6 {β : ℝ} (hβ : 0 < β) (hbl : (451 / 1000 : ℝ) ≤ β) (hbh : β ≤ (23 / 50 : ℝ)) :
    su3RowW1Tight β ≤ (53 / 50 : ℝ) := by
  have hbc := bds_band_transcendental_cert
    (bl := (451 / 1000 : ℝ)) (bh := (23 / 50 : ℝ))
    (z2h := (141629 / 50000 : ℝ)) (z1h := (63691 / 50000 : ℝ)) (gzh := (305983 / 100000 : ℝ))
    (f0h := (34843 / 20000 : ℝ)) (p1h := (181931 / 50000 : ℝ)) (z1b := (126129 / 100000 : ℝ))
    (c4_3 := (809 / 25000 : ℝ)) (c4_6 := (327 / 12500 : ℝ)) (g4_3 := (12199 / 100000 : ℝ))
    (s_z2h3 := (9717 / 10000 : ℝ)) (s_z2h := (168303 / 100000 : ℝ)) (s_f0h := (131991 / 100000 : ℝ))
    (1411989 / 1000000 : ℝ) (141199 / 100000 : ℝ) hβ hbl hbh
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  unfold su3RowW1Tight; rw [if_neg (not_le.mpr hβ)]
  refine csSup_le ⟨su3RowW1TightAt β 0, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
  rintro _ ⟨u, ⟨hu0, hu3⟩, rfl⟩
  have hpoint : ∀ u : ℝ, 0 ≤ u → u ≤ 3 → su3RowW1TightAt β u ≤ (53 / 50 : ℝ) := by
    intro u hu0 hu3
    by_cases h0 : u ≤ (1 : ℝ)
    · exact bds_box_cert hbc (53 / 50 : ℝ) (0 : ℝ) (1 : ℝ) (1559 / 6250 : ℝ) (833 / 1000 : ℝ) (20891 / 20000 : ℝ) (86603 / 50000 : ℝ) (26177 / 100000 : ℝ) (13987 / 6250 : ℝ) (1151813 / 100000 : ℝ) (12277 / 25000 : ℝ) (1 : ℝ) (146629 / 100000 : ℝ) (16047 / 20000 : ℝ) (141629 / 50000 : ℝ) (by linarith) h0 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h1 : u ≤ (9 / 5 : ℝ)
    · exact bds_box_cert hbc (53 / 50 : ℝ) (1 : ℝ) (9 / 5 : ℝ) (11201 / 50000 : ℝ) (511 / 625 : ℝ) (140141 / 100000 : ℝ) (11619 / 5000 : ℝ) (16073 / 50000 : ℝ) (110251 / 50000 : ℝ) (2073263 / 100000 : ℝ) (44197 / 50000 : ℝ) (26833 / 20000 : ℝ) (67803 / 50000 : ℝ) (69837 / 50000 : ℝ) (264941 / 100000 : ℝ) (by linarith) h1 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h2 : u ≤ (23 / 10 : ℝ)
    · exact bds_box_cert hbc (53 / 50 : ℝ) (9 / 5 : ℝ) (23 / 10 : ℝ) (10013 / 50000 : ℝ) (40147 / 50000 : ℝ) (158413 / 100000 : ℝ) (262679 / 100000 : ℝ) (35369 / 100000 : ℝ) (6758 / 3125 : ℝ) (2649169 / 100000 : ℝ) (28237 / 25000 : ℝ) (75829 / 50000 : ℝ) (29173 / 25000 : ℝ) (21081 / 12500 : ℝ) (49713 / 20000 : ℝ) (by linarith) h2 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h3 : u ≤ (51 / 20 : ℝ)
    · exact bds_box_cert hbc (53 / 50 : ℝ) (23 / 10 : ℝ) (51 / 20 : ℝ) (18587 / 100000 : ℝ) (79393 / 100000 : ℝ) (417 / 250 : ℝ) (276587 / 100000 : ℝ) (59 / 160 : ℝ) (106679 / 50000 : ℝ) (1468561 / 50000 : ℝ) (123959 / 100000 : ℝ) (19961 / 12500 : ℝ) (10103 / 10000 : ℝ) (44933 / 25000 : ℝ) (239057 / 100000 : ℝ) (by linarith) h3 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h4 : u ≤ (11 / 4 : ℝ)
    · exact bds_box_cert hbc (53 / 50 : ℝ) (51 / 20 : ℝ) (11 / 4 : ℝ) (17877 / 100000 : ℝ) (2467 / 3125 : ℝ) (86609 / 50000 : ℝ) (287229 / 100000 : ℝ) (38037 / 100000 : ℝ) (52959 / 25000 : ℝ) (633497 / 20000 : ℝ) (121187 / 100000 : ℝ) (20729 / 12500 : ℝ) (9313 / 10000 : ℝ) (190243 / 100000 : ℝ) (234497 / 100000 : ℝ) (by linarith) h4 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h5 : u ≤ (29 / 10 : ℝ)
    · exact bds_box_cert hbc (53 / 50 : ℝ) (11 / 4 : ℝ) (29 / 10 : ℝ) (17313 / 100000 : ℝ) (39293 / 50000 : ℝ) (4447 / 2500 : ℝ) (147479 / 50000 : ℝ) (7777 / 20000 : ℝ) (210583 / 100000 : ℝ) (3340257 / 100000 : ℝ) (112261 / 100000 : ℝ) (85147 / 50000 : ℝ) (85917 / 100000 : ℝ) (98751 / 50000 : ℝ) (230939 / 100000 : ℝ) (by linarith) h5 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    · exact bds_box_cert hbc (53 / 50 : ℝ) (29 / 10 : ℝ) (3 : ℝ) (2111 / 12500 : ℝ) (19579 / 25000 : ℝ) (4523 / 2500 : ℝ) (3 : ℝ) (39441 / 100000 : ℝ) (209621 / 100000 : ℝ) (1727719 / 50000 : ℝ) (3298 / 3125 : ℝ) (86603 / 50000 : ℝ) (79697 / 100000 : ℝ) (25219 / 12500 : ℝ) (2283 / 1000 : ℝ) (by linarith) hu3 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  exact hpoint u hu0 hu3

-- b1_5: bl=451/1200, bh=23/60, cap=93/125
private lemma bds_band_b1_5 {β : ℝ} (hβ : 0 < β) (hbl : (451 / 1200 : ℝ) ≤ β) (hbh : β ≤ (23 / 60 : ℝ)) :
    su3RowW1Tight β ≤ (93 / 125 : ℝ) ∧ Z2JensHi β ≤ (101839 / 50000 : ℝ) := by
  have hbc := bds_band_transcendental_cert
    (bl := (451 / 1200 : ℝ)) (bh := (23 / 60 : ℝ))
    (z2h := (101839 / 50000 : ℝ)) (z1h := (11793 / 10000 : ℝ)) (gzh := (15221 / 10000 : ℝ))
    (f0h := (12723 / 20000 : ℝ)) (p1h := (129833 / 50000 : ℝ)) (z1b := (58571 / 50000 : ℝ))
    (c4_3 := (673 / 20000 : ℝ)) (c4_6 := (1399 / 50000 : ℝ)) (g4_3 := (3199 / 25000 : ℝ))
    (s_z2h3 := (41199 / 50000 : ℝ)) (s_z2h := (35679 / 25000 : ℝ)) (s_f0h := (997 / 1250 : ℝ))
    (133309 / 100000 : ℝ) (1333091 / 1000000 : ℝ) hβ hbl hbh
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  refine ⟨?_, hbc.hz2h⟩
  unfold su3RowW1Tight; rw [if_neg (not_le.mpr hβ)]
  refine csSup_le ⟨su3RowW1TightAt β 0, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
  rintro _ ⟨u, ⟨hu0, hu3⟩, rfl⟩
  have hpoint : ∀ u : ℝ, 0 ≤ u → u ≤ 3 → su3RowW1TightAt β u ≤ (93 / 125 : ℝ) := by
    intro u hu0 hu3
    by_cases h0 : u ≤ (1 : ℝ)
    · exact bds_box_cert hbc (93 / 125 : ℝ) (0 : ℝ) (1 : ℝ) (9381 / 50000 : ℝ) (79503 / 100000 : ℝ) (3543 / 4000 : ℝ) (86603 / 50000 : ℝ) (26177 / 100000 : ℝ) (149561 / 100000 : ℝ) (1151813 / 100000 : ℝ) (12277 / 25000 : ℝ) (1 : ℝ) (897 / 800 : ℝ) (18471 / 25000 : ℝ) (101839 / 50000 : ℝ) (by linarith) h0 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h1 : u ≤ (9 / 5 : ℝ)
    · exact bds_box_cert hbc (93 / 125 : ℝ) (1 : ℝ) (9 / 5 : ℝ) (17041 / 100000 : ℝ) (78413 / 100000 : ℝ) (23767 / 20000 : ℝ) (11619 / 5000 : ℝ) (16073 / 50000 : ℝ) (37059 / 25000 : ℝ) (2073263 / 100000 : ℝ) (44197 / 50000 : ℝ) (26833 / 20000 : ℝ) (51127 / 50000 : ℝ) (64963 / 50000 : ℝ) (38879 / 20000 : ℝ) (by linarith) h1 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h2 : u ≤ (23 / 10 : ℝ)
    · exact bds_box_cert hbc (93 / 125 : ℝ) (9 / 5 : ℝ) (23 / 10 : ℝ) (771 / 5000 : ℝ) (77373 / 100000 : ℝ) (13433 / 10000 : ℝ) (262679 / 100000 : ℝ) (35369 / 100000 : ℝ) (146651 / 100000 : ℝ) (2649169 / 100000 : ℝ) (28237 / 25000 : ℝ) (75829 / 50000 : ℝ) (17243 / 20000 : ℝ) (157851 / 100000 : ℝ) (37219 / 20000 : ℝ) (by linarith) h2 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h3 : u ≤ (51 / 20 : ℝ)
    · exact bds_box_cert hbc (93 / 125 : ℝ) (23 / 10 : ℝ) (51 / 20 : ℝ) (2881 / 20000 : ℝ) (38357 / 50000 : ℝ) (70721 / 50000 : ℝ) (276587 / 100000 : ℝ) (59 / 160 : ℝ) (145591 / 100000 : ℝ) (1468561 / 50000 : ℝ) (123959 / 100000 : ℝ) (19961 / 12500 : ℝ) (72763 / 100000 : ℝ) (84557 / 50000 : ℝ) (5661 / 3125 : ℝ) (by linarith) h3 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h4 : u ≤ (11 / 4 : ℝ)
    · exact bds_box_cert hbc (93 / 125 : ℝ) (51 / 20 : ℝ) (11 / 4 : ℝ) (1737 / 12500 : ℝ) (76381 / 100000 : ℝ) (36721 / 25000 : ℝ) (287229 / 100000 : ℝ) (38037 / 100000 : ℝ) (145041 / 100000 : ℝ) (633497 / 20000 : ℝ) (121187 / 100000 : ℝ) (20729 / 12500 : ℝ) (13203 / 20000 : ℝ) (179481 / 100000 : ℝ) (178749 / 100000 : ℝ) (by linarith) h4 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h5 : u ≤ (29 / 10 : ℝ)
    · exact bds_box_cert hbc (93 / 125 : ℝ) (11 / 4 : ℝ) (29 / 10 : ℝ) (6743 / 50000 : ℝ) (76113 / 100000 : ℝ) (150837 / 100000 : ℝ) (147479 / 50000 : ℝ) (7777 / 20000 : ℝ) (9037 / 6250 : ℝ) (3340257 / 100000 : ℝ) (112261 / 100000 : ℝ) (85147 / 50000 : ℝ) (29879 / 50000 : ℝ) (93351 / 50000 : ℝ) (176857 / 100000 : ℝ) (by linarith) h5 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    · exact bds_box_cert hbc (93 / 125 : ℝ) (29 / 10 : ℝ) (3 : ℝ) (6589 / 50000 : ℝ) (7591 / 10000 : ℝ) (30683 / 20000 : ℝ) (3 : ℝ) (39441 / 100000 : ℝ) (18031 / 12500 : ℝ) (1727719 / 50000 : ℝ) (3298 / 3125 : ℝ) (86603 / 50000 : ℝ) (54259 / 100000 : ℝ) (95493 / 50000 : ℝ) (175457 / 100000 : ℝ) (by linarith) hu3 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  exact hpoint u hu0 hu3

-- b2_6: bl=23/50, bh=93/200, cap=541/500
private lemma bds_band_b2_6 {β : ℝ} (hβ : 0 < β) (hbl : (23 / 50 : ℝ) ≤ β) (hbh : β ≤ (93 / 200 : ℝ)) :
    su3RowW1Tight β ≤ (541 / 500 : ℝ) := by
  have hbc := bds_band_transcendental_cert
    (bl := (23 / 50 : ℝ)) (bh := (93 / 200 : ℝ))
    (z2h := (36253 / 12500 : ℝ)) (z1h := (25619 / 20000 : ℝ)) (gzh := (80021 / 25000 : ℝ))
    (f0h := (23179 / 12500 : ℝ)) (p1h := (46527 / 12500 : ℝ)) (z1b := (127381 / 100000 : ℝ))
    (c4_3 := (807 / 25000 : ℝ)) (c4_6 := (521 / 20000 : ℝ)) (g4_3 := (6081 / 50000 : ℝ))
    (s_z2h3 := (24581 / 25000 : ℝ)) (s_z2h := (170301 / 100000 : ℝ)) (s_f0h := (68087 / 50000 : ℝ))
    (708647 / 500000 : ℝ) (283459 / 200000 : ℝ) hβ hbl hbh
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  unfold su3RowW1Tight; rw [if_neg (not_le.mpr hβ)]
  refine csSup_le ⟨su3RowW1TightAt β 0, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
  rintro _ ⟨u, ⟨hu0, hu3⟩, rfl⟩
  have hpoint : ∀ u : ℝ, 0 ≤ u → u ≤ 3 → su3RowW1TightAt β u ≤ (541 / 500 : ℝ) := by
    intro u hu0 hu3
    by_cases h0 : u ≤ (1 : ℝ)
    · exact bds_box_cert hbc (541 / 500 : ℝ) (0 : ℝ) (1 : ℝ) (127 / 500 : ℝ) (83573 / 100000 : ℝ) (21139 / 20000 : ℝ) (86603 / 50000 : ℝ) (26177 / 100000 : ℝ) (114767 / 50000 : ℝ) (1151813 / 100000 : ℝ) (12277 / 25000 : ℝ) (1 : ℝ) (149151 / 100000 : ℝ) (8071 / 10000 : ℝ) (36253 / 12500 : ℝ) (by linarith) h0 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h1 : u ≤ (9 / 5 : ℝ)
    · exact bds_box_cert hbc (541 / 500 : ℝ) (1 : ℝ) (9 / 5 : ℝ) (11373 / 50000 : ℝ) (8197 / 10000 : ℝ) (35451 / 25000 : ℝ) (11619 / 5000 : ℝ) (16073 / 50000 : ℝ) (226057 / 100000 : ℝ) (2073263 / 100000 : ℝ) (44197 / 50000 : ℝ) (26833 / 20000 : ℝ) (137673 / 100000 : ℝ) (28063 / 20000 : ℝ) (270551 / 100000 : ℝ) (by linarith) h1 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h2 : u ≤ (23 / 10 : ℝ)
    · exact bds_box_cert hbc (541 / 500 : ℝ) (9 / 5 : ℝ) (23 / 10 : ℝ) (10133 / 50000 : ℝ) (80443 / 100000 : ℝ) (80147 / 50000 : ℝ) (262679 / 100000 : ℝ) (35369 / 100000 : ℝ) (22153 / 10000 : ℝ) (2649169 / 100000 : ℝ) (28237 / 25000 : ℝ) (75829 / 50000 : ℝ) (117917 / 100000 : ℝ) (84539 / 50000 : ℝ) (5063 / 2000 : ℝ) (by linarith) h2 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h3 : u ≤ (51 / 20 : ℝ)
    · exact bds_box_cert hbc (541 / 500 : ℝ) (23 / 10 : ℝ) (51 / 20 : ℝ) (18767 / 100000 : ℝ) (39753 / 50000 : ℝ) (168781 / 100000 : ℝ) (276587 / 100000 : ℝ) (59 / 160 : ℝ) (218433 / 100000 : ℝ) (1468561 / 50000 : ℝ) (123959 / 100000 : ℝ) (19961 / 12500 : ℝ) (101477 / 100000 : ℝ) (44987 / 25000 : ℝ) (6077 / 2500 : ℝ) (by linarith) h3 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h4 : u ≤ (11 / 4 : ℝ)
    · exact bds_box_cert hbc (541 / 500 : ℝ) (51 / 20 : ℝ) (11 / 4 : ℝ) (18029 / 100000 : ℝ) (79041 / 100000 : ℝ) (7011 / 4000 : ℝ) (287229 / 100000 : ℝ) (38037 / 100000 : ℝ) (54201 / 25000 : ℝ) (633497 / 20000 : ℝ) (121187 / 100000 : ℝ) (20729 / 12500 : ℝ) (18617 / 20000 : ℝ) (190327 / 100000 : ℝ) (11913 / 5000 : ℝ) (by linarith) h4 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h5 : u ≤ (29 / 10 : ℝ)
    · exact bds_box_cert hbc (541 / 500 : ℝ) (11 / 4 : ℝ) (29 / 10 : ℝ) (17443 / 100000 : ℝ) (78669 / 100000 : ℝ) (179991 / 100000 : ℝ) (147479 / 50000 : ℝ) (7777 / 20000 : ℝ) (107731 / 50000 : ℝ) (3340257 / 100000 : ℝ) (112261 / 100000 : ℝ) (85147 / 50000 : ℝ) (42693 / 50000 : ℝ) (197453 / 100000 : ℝ) (234503 / 100000 : ℝ) (by linarith) h5 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    · exact bds_box_cert hbc (541 / 500 : ℝ) (29 / 10 : ℝ) (3 : ℝ) (8487 / 50000 : ℝ) (7837 / 10000 : ℝ) (45767 / 25000 : ℝ) (3 : ℝ) (39441 / 100000 : ℝ) (214431 / 100000 : ℝ) (1727719 / 50000 : ℝ) (3298 / 3125 : ℝ) (86603 / 50000 : ℝ) (9821 / 12500 : ℝ) (201487 / 100000 : ℝ) (231547 / 100000 : ℝ) (by linarith) hu3 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  exact hpoint u hu0 hu3

-- b2_5: bl=23/60, bh=31/80, cap=757/1000
private lemma bds_band_b2_5 {β : ℝ} (hβ : 0 < β) (hbl : (23 / 60 : ℝ) ≤ β) (hbh : β ≤ (31 / 80 : ℝ)) :
    su3RowW1Tight β ≤ (757 / 1000 : ℝ) ∧ Z2JensHi β ≤ (207033 / 100000 : ℝ) := by
  have hbc := bds_band_transcendental_cert
    (bl := (23 / 60 : ℝ)) (bh := (31 / 80 : ℝ))
    (z2h := (207033 / 100000 : ℝ)) (z1h := (59189 / 50000 : ℝ)) (gzh := (158187 / 100000 : ℝ))
    (f0h := (6739 / 10000 : ℝ)) (p1h := (33039 / 12500 : ℝ)) (z1b := (117929 / 100000 : ℝ))
    (c4_3 := (1679 / 50000 : ℝ)) (c4_6 := (2787 / 100000 : ℝ)) (g4_3 := (6381 / 50000 : ℝ))
    (s_z2h3 := (83073 / 100000 : ℝ)) (s_z2h := (143887 / 100000 : ℝ)) (s_f0h := (20523 / 25000 : ℝ))
    (668631 / 500000 : ℝ) (83579 / 62500 : ℝ) hβ hbl hbh
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  refine ⟨?_, hbc.hz2h⟩
  unfold su3RowW1Tight; rw [if_neg (not_le.mpr hβ)]
  refine csSup_le ⟨su3RowW1TightAt β 0, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
  rintro _ ⟨u, ⟨hu0, hu3⟩, rfl⟩
  have hpoint : ∀ u : ℝ, 0 ≤ u → u ≤ 3 → su3RowW1TightAt β u ≤ (757 / 1000 : ℝ) := by
    intro u hu0 hu3
    by_cases h0 : u ≤ (1 : ℝ)
    · exact bds_box_cert hbc (757 / 1000 : ℝ) (0 : ℝ) (1 : ℝ) (19063 / 100000 : ℝ) (19923 / 25000 : ℝ) (89301 / 100000 : ℝ) (86603 / 50000 : ℝ) (26177 / 100000 : ℝ) (76503 / 50000 : ℝ) (1151813 / 100000 : ℝ) (12277 / 25000 : ℝ) (1 : ℝ) (113823 / 100000 : ℝ) (74187 / 100000 : ℝ) (103517 / 50000 : ℝ) (by linarith) h0 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h1 : u ≤ (9 / 5 : ℝ)
    · exact bds_box_cert hbc (757 / 1000 : ℝ) (1 : ℝ) (9 / 5 : ℝ) (691 / 4000 : ℝ) (39281 / 50000 : ℝ) (11981 / 10000 : ℝ) (11619 / 5000 : ℝ) (16073 / 50000 : ℝ) (151543 / 100000 : ℝ) (2073263 / 100000 : ℝ) (44197 / 50000 : ℝ) (26833 / 20000 : ℝ) (25881 / 25000 : ℝ) (4073 / 3125 : ℝ) (19723 / 10000 : ℝ) (by linarith) h1 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h2 : u ≤ (23 / 10 : ℝ)
    · exact bds_box_cert hbc (757 / 1000 : ℝ) (9 / 5 : ℝ) (23 / 10 : ℝ) (15587 / 100000 : ℝ) (1937 / 2500 : ℝ) (16929 / 12500 : ℝ) (262679 / 100000 : ℝ) (35369 / 100000 : ℝ) (149779 / 100000 : ℝ) (2649169 / 100000 : ℝ) (28237 / 25000 : ℝ) (75829 / 50000 : ℝ) (21683 / 25000 : ℝ) (158089 / 100000 : ℝ) (188461 / 100000 : ℝ) (by linarith) h2 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h3 : u ≤ (51 / 20 : ℝ)
    · exact bds_box_cert hbc (757 / 1000 : ℝ) (23 / 10 : ℝ) (51 / 20 : ℝ) (3633 / 25000 : ℝ) (76797 / 100000 : ℝ) (71301 / 50000 : ℝ) (276587 / 100000 : ℝ) (59 / 160 : ℝ) (74299 / 50000 : ℝ) (1468561 / 50000 : ℝ) (123959 / 100000 : ℝ) (19961 / 12500 : ℝ) (36277 / 50000 : ℝ) (5286 / 3125 : ℝ) (183251 / 100000 : ℝ) (by linarith) h3 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h4 : u ≤ (11 / 4 : ℝ)
    · exact bds_box_cert hbc (757 / 1000 : ℝ) (51 / 20 : ℝ) (11 / 4 : ℝ) (14003 / 100000 : ℝ) (76451 / 100000 : ℝ) (148089 / 100000 : ℝ) (287229 / 100000 : ℝ) (38037 / 100000 : ℝ) (9249 / 6250 : ℝ) (633497 / 20000 : ℝ) (121187 / 100000 : ℝ) (20729 / 12500 : ℝ) (32667 / 50000 : ℝ) (44847 / 25000 : ℝ) (2259 / 1250 : ℝ) (by linarith) h4 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h5 : u ≤ (29 / 10 : ℝ)
    · exact bds_box_cert hbc (757 / 1000 : ℝ) (11 / 4 : ℝ) (29 / 10 : ℝ) (6789 / 50000 : ℝ) (76173 / 100000 : ℝ) (76037 / 50000 : ℝ) (147479 / 50000 : ℝ) (7777 / 20000 : ℝ) (147481 / 100000 : ℝ) (3340257 / 100000 : ℝ) (112261 / 100000 : ℝ) (85147 / 50000 : ℝ) (14647 / 25000 : ℝ) (18647 / 10000 : ℝ) (17873 / 10000 : ℝ) (by linarith) h5 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    · exact bds_box_cert hbc (757 / 1000 : ℝ) (29 / 10 : ℝ) (3 : ℝ) (13257 / 100000 : ℝ) (37981 / 50000 : ℝ) (77337 / 50000 : ℝ) (3 : ℝ) (39441 / 100000 : ℝ) (147097 / 100000 : ℝ) (1727719 / 50000 : ℝ) (3298 / 3125 : ℝ) (86603 / 50000 : ℝ) (52607 / 100000 : ℝ) (9531 / 5000 : ℝ) (88629 / 50000 : ℝ) (by linarith) hu3 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  exact hpoint u hu0 hu3

-- b3_6: bl=93/200, bh=467/1000, cap=109/100
private lemma bds_band_b3_6 {β : ℝ} (hβ : 0 < β) (hbl : (93 / 200 : ℝ) ≤ β) (hbh : β ≤ (467 / 1000 : ℝ)) :
    su3RowW1Tight β ≤ (109 / 100 : ℝ) := by
  have hbc := bds_band_transcendental_cert
    (bl := (93 / 200 : ℝ)) (bh := (467 / 1000 : ℝ))
    (z2h := (292797 / 100000 : ℝ)) (z1h := (128383 / 100000 : ℝ)) (gzh := (325903 / 100000 : ℝ))
    (f0h := (1901 / 1000 : ℝ)) (p1h := (375619 / 100000 : ℝ)) (z1b := (128093 / 100000 : ℝ))
    (c4_3 := (129 / 4000 : ℝ)) (c4_6 := (2601 / 100000 : ℝ)) (g4_3 := (12147 / 100000 : ℝ))
    (s_z2h3 := (98793 / 100000 : ℝ)) (s_z2h := (85557 / 50000 : ℝ)) (s_f0h := (137877 / 100000 : ℝ))
    (709711 / 500000 : ℝ) (1419423 / 1000000 : ℝ) hβ hbl hbh
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  unfold su3RowW1Tight; rw [if_neg (not_le.mpr hβ)]
  refine csSup_le ⟨su3RowW1TightAt β 0, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
  rintro _ ⟨u, ⟨hu0, hu3⟩, rfl⟩
  have hpoint : ∀ u : ℝ, 0 ≤ u → u ≤ 3 → su3RowW1TightAt β u ≤ (109 / 100 : ℝ) := by
    intro u hu0 hu3
    by_cases h0 : u ≤ (1 : ℝ)
    · exact bds_box_cert hbc (109 / 100 : ℝ) (0 : ℝ) (1 : ℝ) (5117 / 20000 : ℝ) (20921 / 25000 : ℝ) (106199 / 100000 : ℝ) (86603 / 50000 : ℝ) (26177 / 100000 : ℝ) (231867 / 100000 : ℝ) (1151813 / 100000 : ℝ) (12277 / 25000 : ℝ) (1 : ℝ) (150171 / 100000 : ℝ) (40451 / 50000 : ℝ) (292797 / 100000 : ℝ) (by linarith) h0 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h1 : u ≤ (9 / 5 : ℝ)
    · exact bds_box_cert hbc (109 / 100 : ℝ) (1 : ℝ) (9 / 5 : ℝ) (22869 / 100000 : ℝ) (16409 / 20000 : ℝ) (142481 / 100000 : ℝ) (11619 / 5000 : ℝ) (16073 / 50000 : ℝ) (228291 / 100000 : ℝ) (2073263 / 100000 : ℝ) (44197 / 50000 : ℝ) (26833 / 20000 : ℝ) (1107 / 800 : ℝ) (4392 / 3125 : ℝ) (272729 / 100000 : ℝ) (by linarith) h1 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h2 : u ≤ (23 / 10 : ℝ)
    · exact bds_box_cert hbc (109 / 100 : ℝ) (9 / 5 : ℝ) (23 / 10 : ℝ) (20331 / 100000 : ℝ) (20121 / 25000 : ℝ) (80529 / 50000 : ℝ) (262679 / 100000 : ℝ) (35369 / 100000 : ℝ) (55903 / 25000 : ℝ) (2649169 / 100000 : ℝ) (28237 / 25000 : ℝ) (75829 / 50000 : ℝ) (59021 / 50000 : ℝ) (84563 / 50000 : ℝ) (254803 / 100000 : ℝ) (by linarith) h2 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h3 : u ≤ (51 / 20 : ℝ)
    · exact bds_box_cert hbc (109 / 100 : ℝ) (23 / 10 : ℝ) (51 / 20 : ℝ) (18799 / 100000 : ℝ) (39763 / 50000 : ℝ) (84793 / 50000 : ℝ) (276587 / 100000 : ℝ) (59 / 160 : ℝ) (220407 / 100000 : ℝ) (1468561 / 50000 : ℝ) (123959 / 100000 : ℝ) (19961 / 12500 : ℝ) (101053 / 100000 : ℝ) (179837 / 100000 : ℝ) (244449 / 100000 : ℝ) (by linarith) h3 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h4 : u ≤ (11 / 4 : ℝ)
    · exact bds_box_cert hbc (109 / 100 : ℝ) (51 / 20 : ℝ) (11 / 4 : ℝ) (4511 / 25000 : ℝ) (1581 / 2000 : ℝ) (176111 / 100000 : ℝ) (287229 / 100000 : ℝ) (38037 / 100000 : ℝ) (1367 / 625 : ℝ) (633497 / 20000 : ℝ) (121187 / 100000 : ℝ) (20729 / 12500 : ℝ) (5769 / 6250 : ℝ) (190111 / 100000 : ℝ) (119749 / 50000 : ℝ) (by linarith) h4 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h5 : u ≤ (29 / 10 : ℝ)
    · exact bds_box_cert hbc (109 / 100 : ℝ) (11 / 4 : ℝ) (29 / 10 : ℝ) (8723 / 50000 : ℝ) (78671 / 100000 : ℝ) (3617 / 2000 : ℝ) (147479 / 50000 : ℝ) (7777 / 20000 : ℝ) (217329 / 100000 : ℝ) (3340257 / 100000 : ℝ) (112261 / 100000 : ℝ) (85147 / 50000 : ℝ) (84243 / 100000 : ℝ) (197133 / 100000 : ℝ) (5891 / 2500 : ℝ) (by linarith) h5 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    · exact bds_box_cert hbc (109 / 100 : ℝ) (29 / 10 : ℝ) (3 : ℝ) (16949 / 100000 : ℝ) (39177 / 50000 : ℝ) (91971 / 50000 : ℝ) (3 : ℝ) (39441 / 100000 : ℝ) (216261 / 100000 : ℝ) (1727719 / 50000 : ℝ) (3298 / 3125 : ℝ) (86603 / 50000 : ℝ) (76971 / 100000 : ℝ) (100503 / 50000 : ℝ) (232493 / 100000 : ℝ) (by linarith) hu3 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  exact hpoint u hu0 hu3

-- b3_5: bl=31/80, bh=467/1200, cap=381/500
private lemma bds_band_b3_5 {β : ℝ} (hβ : 0 < β) (hbl : (31 / 80 : ℝ) ≤ β) (hbh : β ≤ (467 / 1200 : ℝ)) :
    su3RowW1Tight β ≤ (381 / 500 : ℝ) ∧ Z2JensHi β ≤ (208401 / 100000 : ℝ) := by
  have hbc := bds_band_transcendental_cert
    (bl := (31 / 80 : ℝ)) (bh := (467 / 1200 : ℝ))
    (z2h := (208401 / 100000 : ℝ)) (z1h := (59279 / 50000 : ℝ)) (gzh := (160639 / 100000 : ℝ))
    (f0h := (34477 / 50000 : ℝ)) (p1h := (1331 / 500 : ℝ)) (z1b := (14797 / 12500 : ℝ))
    (c4_3 := (671 / 20000 : ℝ)) (c4_6 := (2783 / 100000 : ℝ)) (g4_3 := (12749 / 100000 : ℝ))
    (s_z2h3 := (83347 / 100000 : ℝ)) (s_z2h := (72181 / 50000 : ℝ)) (s_f0h := (83039 / 100000 : ℝ))
    (267787 / 200000 : ℝ) (167367 / 125000 : ℝ) hβ hbl hbh
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  refine ⟨?_, hbc.hz2h⟩
  unfold su3RowW1Tight; rw [if_neg (not_le.mpr hβ)]
  refine csSup_le ⟨su3RowW1TightAt β 0, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
  rintro _ ⟨u, ⟨hu0, hu3⟩, rfl⟩
  have hpoint : ∀ u : ℝ, 0 ≤ u → u ≤ 3 → su3RowW1TightAt β u ≤ (381 / 500 : ℝ) := by
    intro u hu0 hu3
    by_cases h0 : u ≤ (1 : ℝ)
    · exact bds_box_cert hbc (381 / 500 : ℝ) (0 : ℝ) (1 : ℝ) (3837 / 20000 : ℝ) (79769 / 100000 : ℝ) (22399 / 25000 : ℝ) (86603 / 50000 : ℝ) (26177 / 100000 : ℝ) (154401 / 100000 : ℝ) (1151813 / 100000 : ℝ) (12277 / 25000 : ℝ) (1 : ℝ) (28627 / 25000 : ℝ) (74309 / 100000 : ℝ) (208401 / 100000 : ℝ) (by linarith) h0 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h1 : u ≤ (9 / 5 : ℝ)
    · exact bds_box_cert hbc (381 / 500 : ℝ) (1 : ℝ) (9 / 5 : ℝ) (17357 / 100000 : ℝ) (39307 / 50000 : ℝ) (24041 / 20000 : ℝ) (11619 / 5000 : ℝ) (16073 / 50000 : ℝ) (152873 / 100000 : ℝ) (2073263 / 100000 : ℝ) (44197 / 50000 : ℝ) (26833 / 20000 : ℝ) (51957 / 50000 : ℝ) (130483 / 100000 : ℝ) (7933 / 4000 : ℝ) (by linarith) h1 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h2 : u ≤ (23 / 10 : ℝ)
    · exact bds_box_cert hbc (381 / 500 : ℝ) (9 / 5 : ℝ) (23 / 10 : ℝ) (977 / 6250 : ℝ) (77509 / 100000 : ℝ) (67939 / 50000 : ℝ) (262679 / 100000 : ℝ) (35369 / 100000 : ℝ) (151021 / 100000 : ℝ) (2649169 / 100000 : ℝ) (28237 / 25000 : ℝ) (75829 / 50000 : ℝ) (8661 / 10000 : ℝ) (39521 / 25000 : ℝ) (18931 / 10000 : ℝ) (by linarith) h2 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h3 : u ≤ (51 / 20 : ℝ)
    · exact bds_box_cert hbc (381 / 500 : ℝ) (23 / 10 : ℝ) (51 / 20 : ℝ) (7277 / 50000 : ℝ) (76811 / 100000 : ℝ) (143073 / 100000 : ℝ) (276587 / 100000 : ℝ) (59 / 160 : ℝ) (149779 / 100000 : ℝ) (1468561 / 50000 : ℝ) (123959 / 100000 : ℝ) (19961 / 12500 : ℝ) (899 / 1250 : ℝ) (84501 / 50000 : ℝ) (183961 / 100000 : ℝ) (by linarith) h3 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h4 : u ≤ (11 / 4 : ℝ)
    · exact bds_box_cert hbc (381 / 500 : ℝ) (51 / 20 : ℝ) (11 / 4 : ℝ) (14013 / 100000 : ℝ) (38229 / 50000 : ℝ) (148577 / 100000 : ℝ) (287229 / 100000 : ℝ) (38037 / 100000 : ℝ) (149133 / 100000 : ℝ) (633497 / 20000 : ℝ) (121187 / 100000 : ℝ) (20729 / 12500 : ℝ) (16089 / 25000 : ℝ) (89567 / 50000 : ℝ) (45341 / 25000 : ℝ) (by linarith) h4 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    by_cases h5 : u ≤ (29 / 10 : ℝ)
    · exact bds_box_cert hbc (381 / 500 : ℝ) (11 / 4 : ℝ) (29 / 10 : ℝ) (6789 / 50000 : ℝ) (76173 / 100000 : ℝ) (4768 / 3125 : ℝ) (147479 / 50000 : ℝ) (7777 / 20000 : ℝ) (37151 / 25000 : ℝ) (3340257 / 100000 : ℝ) (112261 / 100000 : ℝ) (85147 / 50000 : ℝ) (28621 / 50000 : ℝ) (186109 / 100000 : ℝ) (179323 / 100000 : ℝ) (by linarith) h5 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    · exact bds_box_cert hbc (381 / 500 : ℝ) (29 / 10 : ℝ) (3 : ℝ) (13251 / 100000 : ℝ) (37979 / 50000 : ℝ) (9699 / 6250 : ℝ) (3 : ℝ) (39441 / 100000 : ℝ) (148201 / 100000 : ℝ) (1727719 / 50000 : ℝ) (3298 / 3125 : ℝ) (86603 / 50000 : ℝ) (50881 / 100000 : ℝ) (377 / 200 : ℝ) (88907 / 50000 : ℝ) (by linarith) hu3 (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  exact hpoint u hu0 hu3

private lemma bds_band_alpha_cert
    {bl bh m6 m5 z2_5 s_z2m1 s_er2 s_sd cap_alpha β : ℝ}
    (hβ : 0 < β) (_hbl : bl ≤ β) (hbh : β ≤ bh) (_hbl0 : 0 ≤ bl) (hbh_half : bh ≤ 1 / 2)
    (hm6 : su3RowW1Tight β ≤ m6)
    (hm5 : su3RowW1Tight ((5 / 6 : ℝ) * β) ≤ m5)
    (hz2_5 : Z2JensHi ((5 / 6 : ℝ) * β) ≤ z2_5)
    (hs_z2m1 : 0 ≤ s_z2m1 ∧ z2_5 - 1 ≤ s_z2m1 ^ 2)
    (hs_er2 : 0 ≤ s_er2 ∧
      (3 / 16 : ℝ) * (bh / 3) ^ 4 + (5 / 32 : ℝ) * (bh / 3) ^ 5 +
        (13 / 72 : ℝ) * (272 / 100 : ℝ) * (bh / 3) ^ 6 ≤ s_er2 ^ 2)
    (hs_sd : 0 ≤ s_sd ∧ z2_5 / 12 ≤ s_sd ^ 4)
    (hval :
      let op_hi := (5 / 18 : ℝ) * bh + (bh / 8 : ℝ) * (5 * (6383 / 20000 : ℝ)) * s_z2m1
      let eps3_hi := bh * op_hi ^ 3 + s_er2 * s_z2m1 ^ 3
      let c5_hi := (6 / 5 : ℝ) * (m5 / 14)
      let c6_hi := m6 / 14
      let sd_hi := (bh / 3 : ℝ) * s_sd
      eps3_hi < 1 ∧ 2 * c6_hi < 1 ∧
      11 * (c5_hi + 3 * (eps3_hi / (1 - eps3_hi)) * sd_hi) *
        (1 + 3 * c6_hi / (1 - 2 * c6_hi)) ≤ cap_alpha ∧
      cap_alpha < 1) :
    blockDSEps3 β < 1 ∧ 2 * blockDSC6 β < 1 ∧ blockDSPlaqAlpha β ≤ cap_alpha ∧ blockDSPlaqAlpha β < 1 := by
  dsimp only at hval
  have hβ5 : 0 < (5 / 6 : ℝ) * β := by positivity
  have hβhalf : β ≤ 1 / 2 := hbh.trans hbh_half
  have hβ5half : (5 / 6 : ℝ) * β ≤ 1 / 2 := by linarith
  have hbh_pos : 0 < bh := lt_of_lt_of_le hβ hbh
  have hs11 : Real.sqrt (11 / 108 : ℝ) ≤ 6383 / 20000 :=
    b_sqrt_le_of_sq (by norm_num) (by norm_num)
  have hsz2 : Real.sqrt (Z2JensHi ((5 / 6 : ℝ) * β) - 1) ≤ s_z2m1 :=
    b_sqrt_le_of_sq hs_z2m1.1 (by linarith)
  have hop_le : blockDSMeanOp β ≤ (5 / 18 : ℝ) * bh + (bh / 8 : ℝ) * (5 * (6383 / 20000 : ℝ)) * s_z2m1 := by
    unfold blockDSMeanOp
    have h1 : (5 / 18 : ℝ) * β ≤ (5 / 18 : ℝ) * bh := by linarith
    have h2 : (β / 8 : ℝ) * (5 * Real.sqrt (11 / 108 : ℝ)) ≤ (bh / 8 : ℝ) * (5 * (6383 / 20000 : ℝ)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h3 : (β / 8 : ℝ) * (5 * Real.sqrt (11 / 108 : ℝ)) * Real.sqrt (Z2JensHi ((5 / 6 : ℝ) * β) - 1) ≤
        (bh / 8 : ℝ) * (5 * (6383 / 20000 : ℝ)) * s_z2m1 :=
      mul_le_mul h2 hsz2 (Real.sqrt_nonneg _) (by positivity)
    linarith
  have hexp2 : Real.exp (2 * β) ≤ 272 / 100 := by
    have h1 : Real.exp (2 * β) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_one_lt_d9]
  have hser2 : Real.sqrt (blockDSER2 β) ≤ s_er2 := by
    refine b_sqrt_le_of_sq hs_er2.1 ?_
    unfold blockDSER2; dsimp only
    have hp4 : (β / 3) ^ 4 ≤ (bh / 3) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hp5 : (β / 3) ^ 5 ≤ (bh / 3) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
    have hp6 : (β / 3) ^ 6 ≤ (bh / 3) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have hm6' : Real.exp (2 * β) * (β / 3) ^ 6 ≤ (272 / 100 : ℝ) * (bh / 3) ^ 6 :=
      mul_le_mul hexp2 hp6 (by positivity) (by norm_num)
    linarith [hs_er2.2]
  have hop_nn : 0 ≤ blockDSMeanOp β := blockDSMeanOp_nonneg hβ
  have heps_le : blockDSEps3 β ≤
      bh * ((5 / 18 : ℝ) * bh + (bh / 8 : ℝ) * (5 * (6383 / 20000 : ℝ)) * s_z2m1) ^ 3 + s_er2 * s_z2m1 ^ 3 := by
    unfold blockDSEps3
    have h1 : β * (blockDSMeanOp β) ^ 3 ≤
        bh * ((5 / 18 : ℝ) * bh + (bh / 8 : ℝ) * (5 * (6383 / 20000 : ℝ)) * s_z2m1) ^ 3 :=
      mul_le_mul hbh (pow_le_pow_left₀ hop_nn hop_le 3) (pow_nonneg hop_nn 3) hbh_pos.le
    have h2 : Real.sqrt (blockDSER2 β) * (Real.sqrt (Z2JensHi ((5 / 6 : ℝ) * β) - 1)) ^ 3 ≤
        s_er2 * s_z2m1 ^ 3 :=
      mul_le_mul hser2 (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsz2 3)
        (pow_nonneg (Real.sqrt_nonneg _) 3) hs_er2.1
    linarith
  have heps_lt1 : blockDSEps3 β < 1 := lt_of_le_of_lt heps_le hval.1
  have hsd_le : blockDSSDDelta β ≤ (bh / 3 : ℝ) * s_sd := by
    unfold blockDSSDDelta
    have hq : Real.sqrt (Real.sqrt (Z2JensHi ((5 / 6 : ℝ) * β) / 12)) ≤ s_sd :=
      b_qsqrt_le_of_pow4 hs_sd.1 (by linarith)
    exact mul_le_mul (by linarith) hq (Real.sqrt_nonneg _) (by positivity)
  have hc5_nn : 0 ≤ blockDSC5 β := by
    unfold blockDSC5; have := (su3RowW1Tight_pos hβ5 hβ5half).le; positivity
  have hc6_nn : 0 ≤ blockDSC6 β := by
    unfold blockDSC6; have := (su3RowW1Tight_pos hβ hβhalf).le; positivity
  have hc5_le : blockDSC5 β ≤ (6 / 5 : ℝ) * (m5 / 14) := by unfold blockDSC5; linarith
  have hc6_le : blockDSC6 β ≤ m6 / 14 := by unfold blockDSC6; linarith
  have hc6_2_lt1 : 2 * blockDSC6 β < 1 := by linarith [hval.2.1]
  have heps_div : blockDSEps3 β / (1 - blockDSEps3 β) ≤
      (bh * ((5 / 18 : ℝ) * bh + (bh / 8 : ℝ) * (5 * (6383 / 20000 : ℝ)) * s_z2m1) ^ 3 + s_er2 * s_z2m1 ^ 3) /
        (1 - (bh * ((5 / 18 : ℝ) * bh + (bh / 8 : ℝ) * (5 * (6383 / 20000 : ℝ)) * s_z2m1) ^ 3 + s_er2 * s_z2m1 ^ 3)) := by
    rw [div_le_div_iff₀ (sub_pos.mpr heps_lt1) (sub_pos.mpr hval.1)]; nlinarith [heps_le]
  have hcmarg_le : blockDSCMarg β ≤
      (6 / 5 : ℝ) * (m5 / 14) +
        3 * ((bh * ((5 / 18 : ℝ) * bh + (bh / 8 : ℝ) * (5 * (6383 / 20000 : ℝ)) * s_z2m1) ^ 3 + s_er2 * s_z2m1 ^ 3) /
          (1 - (bh * ((5 / 18 : ℝ) * bh + (bh / 8 : ℝ) * (5 * (6383 / 20000 : ℝ)) * s_z2m1) ^ 3 + s_er2 * s_z2m1 ^ 3))) *
          ((bh / 3 : ℝ) * s_sd) := by
    unfold blockDSCMarg
    have hprod : (blockDSEps3 β / (1 - blockDSEps3 β)) * blockDSSDDelta β ≤
        ((bh * ((5 / 18 : ℝ) * bh + (bh / 8 : ℝ) * (5 * (6383 / 20000 : ℝ)) * s_z2m1) ^ 3 + s_er2 * s_z2m1 ^ 3) /
          (1 - (bh * ((5 / 18 : ℝ) * bh + (bh / 8 : ℝ) * (5 * (6383 / 20000 : ℝ)) * s_z2m1) ^ 3 + s_er2 * s_z2m1 ^ 3))) *
          ((bh / 3 : ℝ) * s_sd) := by
      have hsd_nn : 0 ≤ blockDSSDDelta β := by unfold blockDSSDDelta; positivity
      have heps_hi_nn : 0 ≤ bh * ((5 / 18 : ℝ) * bh + (bh / 8 : ℝ) * (5 * (6383 / 20000 : ℝ)) * s_z2m1) ^ 3 + s_er2 * s_z2m1 ^ 3 :=
        (blockDSEps3_nonneg hβ).trans heps_le
      exact mul_le_mul heps_div hsd_le hsd_nn (div_nonneg heps_hi_nn (sub_pos.mpr hval.1).le)
    linarith
  have hc6_div : 3 * blockDSC6 β / (1 - 2 * blockDSC6 β) ≤ 3 * (m6 / 14) / (1 - 2 * (m6 / 14)) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hc6_2_lt1) (sub_pos.mpr hval.2.1)]; nlinarith [hc6_le]
  have hcmarg_nn : 0 ≤ blockDSCMarg β := by
    unfold blockDSCMarg
    have h1 := blockDSEps3_nonneg hβ
    have h2 : 0 < 1 - blockDSEps3 β := sub_pos.mpr heps_lt1
    have h3 : 0 ≤ blockDSSDDelta β := by unfold blockDSSDDelta; positivity
    positivity
  have hfac_nn : 0 ≤ 1 + 3 * blockDSC6 β / (1 - 2 * blockDSC6 β) := by
    have h1 : 0 < 1 - 2 * blockDSC6 β := sub_pos.mpr hc6_2_lt1
    positivity
  have halpha_le : blockDSPlaqAlpha β ≤ cap_alpha := by
    unfold blockDSPlaqAlpha
    have hmul : 11 * blockDSCMarg β * (1 + 3 * blockDSC6 β / (1 - 2 * blockDSC6 β)) ≤
        11 * ((6 / 5 : ℝ) * (m5 / 14) +
          3 * ((bh * ((5 / 18 : ℝ) * bh + (bh / 8 : ℝ) * (5 * (6383 / 20000 : ℝ)) * s_z2m1) ^ 3 + s_er2 * s_z2m1 ^ 3) /
            (1 - (bh * ((5 / 18 : ℝ) * bh + (bh / 8 : ℝ) * (5 * (6383 / 20000 : ℝ)) * s_z2m1) ^ 3 + s_er2 * s_z2m1 ^ 3))) *
            ((bh / 3 : ℝ) * s_sd)) *
          (1 + 3 * (m6 / 14) / (1 - 2 * (m6 / 14))) :=
      mul_le_mul (by linarith) (by linarith) hfac_nn (by linarith)
    exact hmul.trans hval.2.2.1
  exact ⟨heps_lt1, hc6_2_lt1, halpha_le, lt_of_le_of_lt halpha_le hval.2.2.2⟩

/-- **EXACT TRUE-JOINT BLOCK-DS CONTRACTION CERTIFICATE (`451 / 1000 ≤ β ≤ 467 / 1000`):**
For EVERY `β ∈ [451 / 1000, 467 / 1000]`:
`blockDSEps3 β < 1`, `2 * blockDSC6 β < 1`, and `blockDSPlaqAlpha β ≤ 9966 / 10000 < 1`! -/
theorem blockDSPlaqAlpha_lt_one_on_0451_0467 {β : ℝ}
    (hbl : (451 / 1000 : ℝ) ≤ β) (hbh : β ≤ (467 / 1000 : ℝ)) :
    blockDSEps3 β < 1 ∧ 2 * blockDSC6 β < 1 ∧ blockDSPlaqAlpha β ≤ 9966 / 10000 ∧ blockDSPlaqAlpha β < 1 := by
  have hβ : 0 < β := by linarith
  have hβ5 : 0 < (5 / 6 : ℝ) * β := by positivity
  by_cases h1 : β ≤ (23 / 50 : ℝ)
  · have hm6 := bds_band_b1_6 hβ hbl h1
    obtain ⟨hm5, hz2⟩ := bds_band_b1_5 hβ5 (by linarith) (by linarith)
    have hres := bds_band_alpha_cert (bl := (451 / 1000 : ℝ)) (bh := (23 / 50 : ℝ))
      (m6 := (53 / 50 : ℝ)) (m5 := (93 / 125 : ℝ)) (z2_5 := (101839 / 50000 : ℝ))
      (s_z2m1 := (101823 / 100000 : ℝ)) (s_er2 := (139 / 12500 : ℝ)) (s_sd := (64187 / 100000 : ℝ))
      (cap_alpha := (9593 / 10000 : ℝ)) hβ hbl h1 (by norm_num) (by norm_num) hm6 hm5 hz2
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    exact ⟨hres.1, hres.2.1, hres.2.2.1.trans (by norm_num), hres.2.2.2⟩
  by_cases h2 : β ≤ (93 / 200 : ℝ)
  · have hm6 := bds_band_b2_6 hβ (by linarith) h2
    obtain ⟨hm5, hz2⟩ := bds_band_b2_5 hβ5 (by linarith) (by linarith)
    have hres := bds_band_alpha_cert (bl := (23 / 50 : ℝ)) (bh := (93 / 200 : ℝ))
      (m6 := (541 / 500 : ℝ)) (m5 := (757 / 1000 : ℝ)) (z2_5 := (207033 / 100000 : ℝ))
      (s_z2m1 := (103457 / 100000 : ℝ)) (s_er2 := (569 / 50000 : ℝ)) (s_sd := (64449 / 100000 : ℝ))
      (cap_alpha := (9861 / 10000 : ℝ)) hβ (by linarith) h2 (by norm_num) (by norm_num) hm6 hm5 hz2
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    exact ⟨hres.1, hres.2.1, hres.2.2.1.trans (by norm_num), hres.2.2.2⟩
  · have hm6 := bds_band_b3_6 hβ (by linarith) hbh
    obtain ⟨hm5, hz2⟩ := bds_band_b3_5 hβ5 (by linarith) (by linarith)
    exact bds_band_alpha_cert (bl := (93 / 200 : ℝ)) (bh := (467 / 1000 : ℝ))
      (m6 := (109 / 100 : ℝ)) (m5 := (381 / 500 : ℝ)) (z2_5 := (208401 / 100000 : ℝ))
      (s_z2m1 := (26029 / 25000 : ℝ)) (s_er2 := (287 / 25000 : ℝ)) (s_sd := (12911 / 20000 : ℝ))
      (cap_alpha := (9966 / 10000 : ℝ)) hβ (by linarith) hbh (by norm_num) (by norm_num) hm6 hm5 hz2
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma blockDSPlaqAlpha_pos_on_0451_0467 {β : ℝ}
    (hbl : (451 / 1000 : ℝ) ≤ β) (hbh : β ≤ (467 / 1000 : ℝ)) :
    0 < blockDSPlaqAlpha β := by
  obtain ⟨heps, hc6, _, _⟩ := blockDSPlaqAlpha_lt_one_on_0451_0467 hbl hbh
  have hβ : 0 < β := by linarith
  have hβ5 : 0 < (5 / 6 : ℝ) * β := by positivity
  have hc5_pos : 0 < blockDSC5 β := by
    unfold blockDSC5; have := su3RowW1Tight_pos hβ5 (by linarith); positivity
  have hc6_pos : 0 < blockDSC6 β := by
    unfold blockDSC6; have := su3RowW1Tight_pos hβ (by linarith); positivity
  have heps_nn := blockDSEps3_nonneg hβ
  have hsd_nn : 0 ≤ blockDSSDDelta β := by unfold blockDSSDDelta; positivity
  have hcmarg_pos : 0 < blockDSCMarg β := by
    unfold blockDSCMarg
    have h1 : 0 ≤ 3 * (blockDSEps3 β / (1 - blockDSEps3 β)) * blockDSSDDelta β :=
      mul_nonneg (mul_nonneg (by norm_num) (div_nonneg heps_nn (sub_pos.mpr heps).le)) hsd_nn
    linarith
  have hfac_pos : 0 < 1 + 3 * blockDSC6 β / (1 - 2 * blockDSC6 β) := by
    have h1 : 0 ≤ 3 * blockDSC6 β / (1 - 2 * blockDSC6 β) :=
      div_nonneg (by linarith) (sub_pos.mpr hc6).le
    linarith
  unfold blockDSPlaqAlpha; positivity

/-! ## 4. Exact True-Joint 4-Edge Spatial-Plaquette Block-DS Contraction (`L ≥ 3`, `0 < β ≤ 467 / 1000`) -/

/-- A spatial plaquette `p = (t, x, k)` on the open temporal-gauge cylinder:
time slice `t : Fin (N + 1)`, base spatial site `x : Space L`, and plane orientation `k : Fin 3`
(`0 ↦ xy`, `1 ↦ xz`, `2 ↦ yz`). -/
abbrev CylPlaq (L : ℕ+) (N : ℕ) := Fin (N + 1) × SU3Transfer.Space L × Fin 3

/-- First spatial axis of plane `k : Fin 3`. -/
def plaqDir1 : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 1

/-- Second spatial axis of plane `k : Fin 3`. -/
def plaqDir2 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 2

lemma plaqDir_ne (k : Fin 3) : plaqDir1 k ≠ plaqDir2 k := by
  fin_cases k <;> decide

/-- The 4 edges of spatial plaquette `p = (t, x, k)` in counter-clockwise boundary order:
`0 ↦ (x, i)`, `1 ↦ (x + e_i, j)`, `2 ↦ (x + e_j, i)`, `3 ↦ (x, j)`. -/
def plaqEdge {L : ℕ+} {N : ℕ} (p : CylPlaq L N) (m : Fin 4) : CylEdge L N :=
  let (t, x, k) := p
  let i := plaqDir1 k
  let j := plaqDir2 k
  match m with
  | 0 => (t, (x, i))
  | 1 => (t, (SU3Transfer.shift x i, j))
  | 2 => (t, (SU3Transfer.shift x j, i))
  | 3 => (t, (x, j))

lemma plaqEdge_time {L : ℕ+} {N : ℕ} (p : CylPlaq L N) (m : Fin 4) :
    (plaqEdge p m).1 = p.1 := by
  rcases p with ⟨t, x, k⟩; fin_cases m <;> rfl

/-- The unique spatial face slot `q : Fin 2 × Bool` on edge `plaqEdge p m` that points INTO
plaquette `p` itself (so the remaining 3 spatial slots are strictly external to `p`!). -/
def plaqIntSlot : Fin 3 → Fin 4 → Fin 2 × Bool
  | 0, 0 => (0, false)
  | 0, 1 => (0, true)
  | 0, 2 => (0, true)
  | 0, 3 => (0, false)
  | 1, 0 => (1, false)
  | 1, 1 => (0, true)
  | 1, 2 => (1, true)
  | 1, 3 => (0, false)
  | 2, 0 => (1, false)
  | 2, 1 => (1, true)
  | 2, 2 => (1, true)
  | 2, 3 => (1, false)

/-- Inverse incidence map: the 4 spatial plaquettes (and local edge positions `m : Fin 4`)
containing spatial link `e : CylEdge L N`, indexed by `q : Fin 2 × Bool`. -/
def incPlaq {L : ℕ+} {N : ℕ} (e : CylEdge L N) (q : Fin 2 × Bool) : CylPlaq L N × Fin 4 :=
  let (t, (x, d)) := e
  match d, q with
  | 0, (0, false) => ((t, x, 0), 0)
  | 0, (0, true)  => ((t, spShiftBack x 1, 0), 2)
  | 0, (1, false) => ((t, x, 1), 0)
  | 0, (1, true)  => ((t, spShiftBack x 2, 1), 2)
  | 1, (0, false) => ((t, x, 0), 3)
  | 1, (0, true)  => ((t, spShiftBack x 0, 0), 1)
  | 1, (1, false) => ((t, x, 2), 0)
  | 1, (1, true)  => ((t, spShiftBack x 2, 2), 2)
  | 2, (0, false) => ((t, x, 1), 3)
  | 2, (0, true)  => ((t, spShiftBack x 0, 1), 1)
  | 2, (1, false) => ((t, x, 2), 3)
  | 2, (1, true)  => ((t, spShiftBack x 1, 2), 1)

lemma plaqEdge_incPlaq {L : ℕ+} {N : ℕ} (e : CylEdge L N) (q : Fin 2 × Bool) :
    plaqEdge (incPlaq e q).1 (incPlaq e q).2 = e := by
  rcases e with ⟨t, x, d⟩; rcases q with ⟨a, b⟩
  fin_cases d <;> fin_cases a <;> cases b <;>
    simp [incPlaq, plaqEdge, plaqDir1, plaqDir2, shift_spShiftBack]

lemma incPlaq_plaqEdge {L : ℕ+} {N : ℕ} (p : CylPlaq L N) (m : Fin 4) :
    incPlaq (plaqEdge p m) (plaqIntSlot p.2.2 m) = (p, m) := by
  rcases p with ⟨t, x, k⟩
  fin_cases k <;> fin_cases m <;>
    simp [incPlaq, plaqEdge, plaqIntSlot, plaqDir1, plaqDir2, spShiftBack_shift]

lemma incPlaq_injective {L : ℕ+} {N : ℕ} (e : CylEdge L N) :
    Function.Injective (incPlaq e) := by
  intro q₁ q₂ h
  rcases e with ⟨t, x, d⟩; rcases q₁ with ⟨a₁, b₁⟩; rcases q₂ with ⟨a₂, b₂⟩
  fin_cases d <;> fin_cases a₁ <;> cases b₁ <;> fin_cases a₂ <;> cases b₂ <;>
    simp only [incPlaq, Prod.mk.injEq, Fin.mk.injEq, and_true, true_and, Bool.false_eq_true,
      Bool.true_eq_false] at h ⊢ <;>
    try contradiction
  all_goals try exact absurd h.2 (by decide)

lemma plaqEdge_injective {L : ℕ+} (hL : 1 < L.val) {N : ℕ} (p : CylPlaq L N) :
    Function.Injective (plaqEdge p) := by
  intro m₁ m₂ h
  rcases p with ⟨t, x, k⟩
  fin_cases m₁ <;> fin_cases m₂ <;>
    simp only [plaqEdge, Prod.mk.injEq, true_and] at h <;> try rfl
  all_goals first
    | exact absurd h (plaqDir_ne k)
    | exact absurd h (plaqDir_ne k).symm
    | exact absurd h.2 (plaqDir_ne k)
    | exact absurd h.2 (plaqDir_ne k).symm
    | exact absurd h.1 (shift_ne_self hL x _).symm
    | exact absurd h.1 (shift_ne_self hL x _)

/-- Exact 4-fold plaquette covering identity: every edge `e : CylEdge L N` belongs to
EXACTLY 4 spatial plaquettes (`∀ f : CylPlaq L N → Fin 4 → ℝ`)! -/
lemma plaq_sum_incident {L : ℕ+} {N : ℕ} (e : CylEdge L N)
    (f : CylPlaq L N → Fin 4 → ℝ) :
    (∑ p : CylPlaq L N, ∑ m : Fin 4, if plaqEdge p m = e then f p m else 0) =
      ∑ q : Fin 2 × Bool, f (incPlaq e q).1 (incPlaq e q).2 := by
  rw [← Fintype.sum_prod_type']
  let S : Finset (CylPlaq L N × Fin 4) := Finset.univ.filter (fun pm => plaqEdge pm.1 pm.2 = e)
  have h1 : (∑ pm : CylPlaq L N × Fin 4, if plaqEdge pm.1 pm.2 = e then f pm.1 pm.2 else 0) =
      ∑ pm ∈ S, f pm.1 pm.2 := by
    rw [Finset.sum_filter]
  rw [h1]
  refine (Finset.sum_nbij (fun q => incPlaq e q)
    (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, plaqEdge_incPlaq e q⟩)
    (fun q₁ _ q₂ _ h => incPlaq_injective e h)
    (fun pm hpm => ?_) (fun _ _ => rfl)).symm
  have heq : plaqEdge pm.1 pm.2 = e := (Finset.mem_filter.mp hpm).2
  refine ⟨plaqIntSlot pm.1.2.2 pm.2, Finset.mem_univ _, ?_⟩
  dsimp only; rw [← heq, incPlaq_plaqEdge]

lemma plaq_cover_four {L : ℕ+} {N : ℕ} (e : CylEdge L N) :
    (∑ p : CylPlaq L N, ∑ m : Fin 4, if plaqEdge p m = e then (1 : ℝ) else 0) = 4 := by
  rw [plaq_sum_incident e (fun _ _ => (1 : ℝ))]; norm_num

/-- Integer-coordinate offset on the 3D spatial torus `Space L`. -/
private def bOffsetSite {L : ℕ+} (x : SU3Transfer.Space L) (c : Fin 3 → ℤ) : SU3Transfer.Space L :=
  fun d => x d + (c d : ZMod L.val)

private lemma bOffsetSite_ne_of_diff {L : ℕ+} (hL : 2 < L.val) (x : SU3Transfer.Space L)
    (c₁ c₂ : Fin 3 → ℤ) (h : ∃ d : Fin 3, |c₁ d - c₂ d| = 1 ∨ |c₁ d - c₂ d| = 2) :
    bOffsetSite x c₁ ≠ bOffsetSite x c₂ := by
  rcases h with ⟨d, hd⟩
  intro heq
  have hcd := congrFun heq d
  dsimp only [bOffsetSite] at hcd
  have hzero : ((c₁ d - c₂ d : ℤ) : ZMod L.val) = 0 := by
    push_cast; exact sub_eq_zero.mpr (add_left_cancel hcd)
  have hdvd : (L.val : ℤ) ∣ (c₁ d - c₂ d) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  have habs_dvd : L.val ∣ Int.natAbs (c₁ d - c₂ d) :=
    Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hdvd)
  have hnat : Int.natAbs (c₁ d - c₂ d) = 1 ∨ Int.natAbs (c₁ d - c₂ d) = 2 := by
    have habs : (Int.natAbs (c₁ d - c₂ d) : ℤ) = |c₁ d - c₂ d| := Int.natCast_natAbs _
    rcases hd with h1 | h2
    · left; omega
    · right; omega
  rcases hnat with h1 | h2
  · rw [h1] at habs_dvd; exact Nat.not_lt.mpr (Nat.le_of_dvd (by decide) habs_dvd) (by omega)
  · rw [h2] at habs_dvd; exact Nat.not_lt.mpr (Nat.le_of_dvd (by decide) habs_dvd) hL

private def bUnitVec (d : Fin 3) : Fin 3 → ℤ := fun i => if i = d then 1 else 0
private def bAddVec (a b : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => a i + b i
private def bSubVec (a b : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => a i - b i

private lemma bShift_eq_offset {L : ℕ+} (x : SU3Transfer.Space L) (c : Fin 3 → ℤ) (d : Fin 3) :
    SU3Transfer.shift (bOffsetSite x c) d = bOffsetSite x (bAddVec c (bUnitVec d)) := by
  funext i; dsimp [SU3Transfer.shift, bOffsetSite, bAddVec, bUnitVec]
  by_cases hi : i = d
  · subst hi; simp [add_assoc]
  · simp [hi]

private lemma bBack_eq_offset {L : ℕ+} (x : SU3Transfer.Space L) (c : Fin 3 → ℤ) (d : Fin 3) :
    spShiftBack (bOffsetSite x c) d = bOffsetSite x (bSubVec c (bUnitVec d)) := by
  funext i; dsimp [spShiftBack, bOffsetSite, bSubVec, bUnitVec]
  by_cases hi : i = d
  · subst hi; simp [sub_eq_add_neg, add_assoc]
  · simp [hi]

private lemma bZero_eq_offset {L : ℕ+} (x : SU3Transfer.Space L) :
    x = bOffsetSite x (fun _ => 0) := by
  funext i; simp [bOffsetSite]

private def bPlaqEdgeOffset (k : Fin 3) (m : Fin 4) : (Fin 3 → ℤ) × Fin 3 :=
  let i := plaqDir1 k; let j := plaqDir2 k
  match m with
  | 0 => (fun _ => 0, i)
  | 1 => (bUnitVec i, j)
  | 2 => (bUnitVec j, i)
  | 3 => (fun _ => 0, j)

private def bSpNeighborOffset (c : Fin 3 → ℤ) (i : Fin 3) (q : Fin 2 × Bool) (r : Fin 3) : (Fin 3 → ℤ) × Fin 3 :=
  let j := perpAxis i q.1
  if !q.2 then
    match r with
    | 0 => (bAddVec c (bUnitVec i), j)
    | 1 => (bAddVec c (bUnitVec j), i)
    | 2 => (c, j)
  else
    let y := bSubVec c (bUnitVec j)
    match r with
    | 0 => (bAddVec y (bUnitVec i), j)
    | 1 => (y, i)
    | 2 => (y, j)

private lemma bPlaqEdge_eq_offset {L : ℕ+} {N : ℕ} (p : CylPlaq L N) (m : Fin 4) :
    (plaqEdge p m).2 = (bOffsetSite p.2.1 (bPlaqEdgeOffset p.2.2 m).1, (bPlaqEdgeOffset p.2.2 m).2) := by
  rcases p with ⟨t, x, k⟩
  fin_cases m <;>
    simp only [plaqEdge, bPlaqEdgeOffset, Prod.mk.injEq, and_true]
  · exact bZero_eq_offset x
  · conv_lhs => rw [bZero_eq_offset x]
    rw [bShift_eq_offset]; congr 1; funext d; exact zero_add _
  · conv_lhs => rw [bZero_eq_offset x]
    rw [bShift_eq_offset]; congr 1; funext d; exact zero_add _
  · exact bZero_eq_offset x

private lemma bSpFaceNeighbor_eq_offset {L : ℕ+} (x : SU3Transfer.Space L) (c : Fin 3 → ℤ)
    (i : Fin 3) (q : Fin 2 × Bool) (r : Fin 3) :
    spFaceNeighbor (bOffsetSite x c, i) q r =
      (bOffsetSite x (bSpNeighborOffset c i q r).1, (bSpNeighborOffset c i q r).2) := by
  rcases q with ⟨a, b⟩
  cases b <;> fin_cases r <;>
    simp only [spFaceNeighbor, bSpNeighborOffset, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, bShift_eq_offset, bBack_eq_offset]

private lemma bPlaqExtSlot_offset_disjoint :
    ∀ (k : Fin 3) (m : Fin 4) (q : Fin 2 × Bool) (r : Fin 3) (m' : Fin 4),
      q ≠ plaqIntSlot k m →
      let p1 := bSpNeighborOffset (bPlaqEdgeOffset k m).1 (bPlaqEdgeOffset k m).2 q r
      let p2 := bPlaqEdgeOffset k m'
      p1.2 ≠ p2.2 ∨ ∃ d : Fin 3, |p1.1 d - p2.1 d| = 1 ∨ |p1.1 d - p2.1 d| = 2 := by
  decide

/-- **EXACT `L ≥ 3` EXTERNAL-STAPLE DISJOINTNESS LEMMA:**
For EVERY `L ≥ 3`, EVERY spatial plaquette `p`, EVERY edge `m : Fin 4`, EVERY external spatial face
slot `q ≠ plaqIntSlot p.2.2 m`, EVERY neighbor `r : Fin 3`, and EVERY edge `m' : Fin 4` of `p`:
`spFaceNeighbor (plaqEdge p m).2 q r ≠ (plaqEdge p m').2`!
(Sharp: broken at `L = 2` by `neg_ctrl_04_L2_torus_breaks_plaquette_independence`!) -/
lemma plaq_ext_slot_disjoint {L : ℕ+} (hL : 2 < L.val) {N : ℕ} (p : CylPlaq L N)
    (m : Fin 4) (q : Fin 2 × Bool) (hq : q ≠ plaqIntSlot p.2.2 m) (r : Fin 3) (m' : Fin 4) :
    spFaceNeighbor (plaqEdge p m).2 q r ≠ (plaqEdge p m').2 := by
  rw [bPlaqEdge_eq_offset p m, bSpFaceNeighbor_eq_offset, bPlaqEdge_eq_offset p m']
  intro h
  have hdis := bPlaqExtSlot_offset_disjoint p.2.2 m q r m' hq
  rcases hdis with hdir | hoff
  · have h2 := congrArg Prod.snd h; exact hdir h2
  · have h1 := congrArg Prod.fst h; exact bOffsetSite_ne_of_diff hL p.2.1 _ _ hoff h1

/-- Simultaneous 4-edge update of a cylinder configuration on spatial plaquette `p`. -/
def plaqUpdate {L : ℕ+} {N : ℕ} (U : CylConfig L N) (p : CylPlaq L N) (v : Fin 4 → G3) : CylConfig L N :=
  Function.update
    (Function.update
      (Function.update
        (Function.update U (plaqEdge p 0) (v 0))
        (plaqEdge p 1) (v 1))
      (plaqEdge p 2) (v 2))
    (plaqEdge p 3) (v 3)

lemma plaqUpdate_at_edge {L : ℕ+} (hL : 1 < L.val) {N : ℕ} (U : CylConfig L N)
    (p : CylPlaq L N) (v : Fin 4 → G3) (m : Fin 4) :
    plaqUpdate U p v (plaqEdge p m) = v m := by
  have hinj := plaqEdge_injective hL p
  unfold plaqUpdate
  match m with
  | 0 =>
    rw [Function.update_of_ne (hinj.ne (by decide)), Function.update_of_ne (hinj.ne (by decide)),
      Function.update_of_ne (hinj.ne (by decide)), Function.update_self]
  | 1 =>
    rw [Function.update_of_ne (hinj.ne (by decide)), Function.update_of_ne (hinj.ne (by decide)),
      Function.update_self]
  | 2 =>
    rw [Function.update_of_ne (hinj.ne (by decide)), Function.update_self]
  | 3 =>
    rw [Function.update_self]

lemma plaqUpdate_of_ne {L : ℕ+} {N : ℕ} (U : CylConfig L N) (p : CylPlaq L N) (v : Fin 4 → G3)
    {a : CylEdge L N} (ha : ∀ m : Fin 4, a ≠ plaqEdge p m) :
    plaqUpdate U p v a = U a := by
  unfold plaqUpdate
  rw [Function.update_of_ne (ha 3), Function.update_of_ne (ha 2),
    Function.update_of_ne (ha 1), Function.update_of_ne (ha 0)]

lemma plaqUpdate_idem {L : ℕ+} (hL : 1 < L.val) {N : ℕ} (U : CylConfig L N)
    (p : CylPlaq L N) (v w : Fin 4 → G3) :
    plaqUpdate (plaqUpdate U p v) p w = plaqUpdate U p w := by
  funext a
  by_cases h : ∃ m : Fin 4, a = plaqEdge p m
  · rcases h with ⟨m, rfl⟩; rw [plaqUpdate_at_edge hL, plaqUpdate_at_edge hL]
  · push Not at h; rw [plaqUpdate_of_ne _ _ _ h, plaqUpdate_of_ne _ _ _ h, plaqUpdate_of_ne _ _ _ h]

lemma plaqUpdate_continuous {L : ℕ+} {N : ℕ} (p : CylPlaq L N) :
    Continuous (fun q : CylConfig L N × (Fin 4 → G3) => plaqUpdate q.1 p q.2) := by
  refine continuous_pi fun a => ?_
  unfold plaqUpdate
  by_cases h3 : a = plaqEdge p 3
  · subst h3; simp only [Function.update_self]; exact (continuous_apply 3).comp continuous_snd
  · simp_rw [Function.update_of_ne h3]
    by_cases h2 : a = plaqEdge p 2
    · subst h2; simp only [Function.update_self]; exact (continuous_apply 2).comp continuous_snd
    · simp_rw [Function.update_of_ne h2]
      by_cases h1 : a = plaqEdge p 1
      · subst h1; simp only [Function.update_self]; exact (continuous_apply 1).comp continuous_snd
      · simp_rw [Function.update_of_ne h1]
        by_cases h0 : a = plaqEdge p 0
        · subst h0; simp only [Function.update_self]; exact (continuous_apply 0).comp continuous_snd
        · simp_rw [Function.update_of_ne h0]; exact (continuous_apply a).comp continuous_fst

lemma plaqUpdate_continuous_right {L : ℕ+} {N : ℕ} (U : CylConfig L N) (p : CylPlaq L N) :
    Continuous (fun v : Fin 4 → G3 => plaqUpdate U p v) :=
  (plaqUpdate_continuous p).comp (continuous_const.prodMk continuous_id)

/-- Exact 4-edge product Haar measure `su3Haar4` on `Fin 4 → G3`. -/
noncomputable def su3Haar4 : Measure (Fin 4 → G3) :=
  Measure.pi fun _ : Fin 4 => su3Haar

instance : IsProbabilityMeasure su3Haar4 := by
  unfold su3Haar4; infer_instance

/-- Exact 4-edge spatial-plaquette Gibbs heat-bath kernel `cylPlaqHeatBath β U p` on `Fin 4 → G3`. -/
noncomputable def cylPlaqHeatBath {L : ℕ+} {N : ℕ} (β : ℝ) (U : CylConfig L N) (p : CylPlaq L N) :
    Measure (Fin 4 → G3) :=
  su3Haar4.tilted (fun v => -cylEnergy L N β (plaqUpdate U p v))

instance cylPlaqHeatBath_probability {L : ℕ+} {N : ℕ} (β : ℝ) (U : CylConfig L N) (p : CylPlaq L N) :
    IsProbabilityMeasure (cylPlaqHeatBath β U p) := by
  unfold cylPlaqHeatBath
  exact isProbabilityMeasure_tilted (b_cont_int_of su3Haar4
    (Real.continuous_exp.comp ((cylEnergy_continuous L N β).comp
      ((plaqUpdate_continuous p).comp (continuous_const.prodMk continuous_id))).neg))

/-- Exact 4-edge spatial-plaquette conditional expectation operator `P_p H`. -/
noncomputable def cylPlaqHeatBathUpdate {L : ℕ+} {N : ℕ} (β : ℝ) (p : CylPlaq L N)
    (H : CylConfig L N → ℝ) (U : CylConfig L N) : ℝ :=
  ∫ v : Fin 4 → G3, H (plaqUpdate U p v) ∂cylPlaqHeatBath β U p

lemma cylPlaqHeatBathUpdate_continuous {L : ℕ+} {N : ℕ} (β : ℝ) (p : CylPlaq L N)
    {F : CylConfig L N → ℝ} (cF : Continuous F) : Continuous (cylPlaqHeatBathUpdate β p F) := by
  have hrew : cylPlaqHeatBathUpdate β p F = fun U =>
      (∫ v, Real.exp (-cylEnergy L N β (plaqUpdate U p v)) * F (plaqUpdate U p v) ∂su3Haar4) /
        (∫ v, Real.exp (-cylEnergy L N β (plaqUpdate U p v)) ∂su3Haar4) := by
    funext U; unfold cylPlaqHeatBathUpdate cylPlaqHeatBath
    exact b_integral_tilted_eq
      ((cylEnergy_continuous L N β).comp ((plaqUpdate_continuous p).comp (continuous_const.prodMk continuous_id))).neg
  rw [hrew]
  have c1 : Continuous (fun U => ∫ v, Real.exp (-cylEnergy L N β (plaqUpdate U p v)) *
      F (plaqUpdate U p v) ∂su3Haar4) := by
    have hunc : Continuous (Function.uncurry fun (U : CylConfig L N) (v : Fin 4 → G3) =>
        Real.exp (-cylEnergy L N β (plaqUpdate U p v)) * F (plaqUpdate U p v)) :=
      (Real.continuous_exp.comp ((cylEnergy_continuous L N β).comp (plaqUpdate_continuous p)).neg).mul
        (cF.comp (plaqUpdate_continuous p))
    simpa only [MeasureTheory.setIntegral_univ] using continuous_parametric_integral_of_continuous hunc isCompact_univ
  have c2 : Continuous (fun U => ∫ v, Real.exp (-cylEnergy L N β (plaqUpdate U p v)) ∂su3Haar4) := by
    have hunc : Continuous (Function.uncurry fun (U : CylConfig L N) (v : Fin 4 → G3) =>
        Real.exp (-cylEnergy L N β (plaqUpdate U p v))) :=
      Real.continuous_exp.comp ((cylEnergy_continuous L N β).comp (plaqUpdate_continuous p)).neg
    simpa only [MeasureTheory.setIntegral_univ] using continuous_parametric_integral_of_continuous hunc isCompact_univ
  exact c1.div c2 fun U => (b_integral_exp_pos
    ((cylEnergy_continuous L N β).comp ((plaqUpdate_continuous p).comp (continuous_const.prodMk continuous_id))).neg).ne'

/-- Exact stationarity of the 4-edge spatial-plaquette heat-bath update under `cylLaw L N β`! -/
lemma cylPlaqHeatBathUpdate_stationary {L : ℕ+} (hL : 1 < L.val) {N : ℕ} (β : ℝ) (p : CylPlaq L N)
    {F : CylConfig L N → ℝ} (cF : Continuous F) :
    ∫ U, cylPlaqHeatBathUpdate β p F U ∂cylLaw L N β = ∫ U, F U ∂cylLaw L N β := by
  let inP : CylEdge L N → Prop := fun a => ∃ m : Fin 4, plaqEdge p m = a
  letI : DecidablePred inP := fun a => Fintype.decidableExistsFintype
  letI : Fintype { a : CylEdge L N // inP a } := Subtype.fintype _
  letI : Fintype { a : CylEdge L N // ¬ inP a } := Subtype.fintype _
  let e4 : Fin 4 ≃ { a : CylEdge L N // inP a } :=
    Equiv.ofBijective (fun m => ⟨plaqEdge p m, m, rfl⟩)
      ⟨fun m₁ m₂ h => plaqEdge_injective hL p (congrArg Subtype.val h),
       fun ⟨a, m, hm⟩ => ⟨m, Subtype.ext hm⟩⟩
  let rest := { a : CylEdge L N // ¬ inP a }
  let splitP : CylConfig L N ≃ᵐ (Fin 4 → G3) × (rest → G3) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : CylEdge L N => G3) inP).trans
      ((MeasurableEquiv.piCongrLeft (fun _ => G3) e4).symm.prodCongr (MeasurableEquiv.refl _))
  have hmp : MeasurePreserving splitP (cylPrior L N)
      (su3Haar4.prod (Measure.pi fun _ : rest => su3Haar)) := by
    have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : CylEdge L N => su3Haar) inP
    have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => G3) e4).symm
        (Measure.pi fun _ : { a : CylEdge L N // inP a } => su3Haar) su3Haar4 :=
      (measurePreserving_piCongrLeft (fun _ : { a : CylEdge L N // inP a } => su3Haar) e4).symm
    exact (h2.prod (MeasurePreserving.id _)).comp h1
  let merge (v : Fin 4 → G3) (r : rest → G3) : CylConfig L N := splitP.symm (v, r)
  have hmerge_in (v : Fin 4 → G3) (r : rest → G3) (m : Fin 4) :
      merge v r (plaqEdge p m) = v m :=
    congrFun (congrArg Prod.fst (splitP.apply_symm_apply (v, r))) m
  have hmerge_out (v : Fin 4 → G3) (r : rest → G3) (a : rest) :
      merge v r a.1 = r a :=
    congrFun (congrArg Prod.snd (splitP.apply_symm_apply (v, r))) a
  have hmerge_upd (v w : Fin 4 → G3) (r : rest → G3) :
      plaqUpdate (merge v r) p w = merge w r := by
    funext a
    by_cases ha : inP a
    · rcases ha with ⟨m, rfl⟩
      rw [plaqUpdate_at_edge hL, hmerge_in]
    · have hne : ∀ m : Fin 4, a ≠ plaqEdge p m := fun m hm => ha ⟨m, hm.symm⟩
      rw [plaqUpdate_of_ne _ _ _ hne, hmerge_out v r ⟨a, ha⟩, hmerge_out w r ⟨a, ha⟩]
  have hmerge_cont : Continuous (fun q : (Fin 4 → G3) × (rest → G3) => merge q.1 q.2) := by
    refine continuous_pi fun a => ?_
    by_cases ha : inP a
    · rcases ha with ⟨m, rfl⟩
      have h : (fun q : (Fin 4 → G3) × (rest → G3) => merge q.1 q.2 (plaqEdge p m)) = fun q => q.1 m :=
        funext fun q => hmerge_in q.1 q.2 m
      rw [h]; exact (continuous_apply m).comp continuous_fst
    · have h : (fun q : (Fin 4 → G3) × (rest → G3) => merge q.1 q.2 a) = fun q => q.2 ⟨a, ha⟩ :=
        funext fun q => hmerge_out q.1 q.2 ⟨a, ha⟩
      rw [h]; exact (continuous_apply (⟨a, ha⟩ : rest)).comp continuous_snd
  unfold cylLaw
  have hneg : Continuous (fun U => -cylEnergy L N β U) := (cylEnergy_continuous L N β).neg
  rw [b_integral_tilted_eq hneg, b_integral_tilted_eq hneg]
  congr 1
  simp_rw [← cylBondWeight_eq_exp_neg_energy]
  rw [← hmp.symm.integral_comp' (g := fun U => cylBondWeight L N β U * cylPlaqHeatBathUpdate β p F U),
      ← hmp.symm.integral_comp' (g := fun U => cylBondWeight L N β U * F U)]
  have hi1 : Integrable (fun q : (Fin 4 → G3) × (rest → G3) =>
      cylBondWeight L N β (splitP.symm q) * cylPlaqHeatBathUpdate β p F (splitP.symm q))
      (su3Haar4.prod (Measure.pi fun _ : rest => su3Haar)) :=
    b_cont_int_of _ (((cylBondWeight_continuous L N β).comp hmerge_cont).mul
      ((cylPlaqHeatBathUpdate_continuous β p cF).comp hmerge_cont))
  have hi2 : Integrable (fun q : (Fin 4 → G3) × (rest → G3) =>
      cylBondWeight L N β (splitP.symm q) * F (splitP.symm q))
      (su3Haar4.prod (Measure.pi fun _ : rest => su3Haar)) :=
    b_cont_int_of _ (((cylBondWeight_continuous L N β).comp hmerge_cont).mul (cF.comp hmerge_cont))
  rw [integral_prod_symm _ hi1, integral_prod_symm _ hi2]
  refine integral_congr_ae (.of_forall fun r => ?_)
  have hconst_upd (v : Fin 4 → G3) : cylPlaqHeatBathUpdate β p F (merge v r) =
      (∫ w, cylBondWeight L N β (merge w r) * F (merge w r) ∂su3Haar4) /
        (∫ w, cylBondWeight L N β (merge w r) ∂su3Haar4) := by
    unfold cylPlaqHeatBathUpdate cylPlaqHeatBath
    have hc_u : Continuous (fun w : Fin 4 → G3 => -cylEnergy L N β (plaqUpdate (merge v r) p w)) :=
      ((cylEnergy_continuous L N β).comp ((plaqUpdate_continuous p).comp (continuous_const.prodMk continuous_id))).neg
    rw [b_integral_tilted_eq hc_u]
    simp_rw [hmerge_upd, ← cylBondWeight_eq_exp_neg_energy]
  change (∫ v, cylBondWeight L N β (merge v r) * cylPlaqHeatBathUpdate β p F (merge v r) ∂su3Haar4) =
      ∫ v, cylBondWeight L N β (merge v r) * F (merge v r) ∂su3Haar4
  simp_rw [hconst_upd, integral_mul_const]
  have hZr_pos : 0 < ∫ w, cylBondWeight L N β (merge w r) ∂su3Haar4 := by
    simp_rw [cylBondWeight_eq_exp_neg_energy]
    exact b_integral_exp_pos
      ((cylEnergy_continuous L N β).comp (hmerge_cont.comp (continuous_id.prodMk continuous_const))).neg
  exact mul_div_cancel₀ _ hZr_pos.ne'

/-! ### 4.2 External Staple Decomposition & Exact 4-Step Energy Telescoping -/

private def bSlotOfQ : Fin 2 × Bool → Fin 6
  | (0, false) => 0
  | (0, true)  => 1
  | (1, false) => 2
  | (1, true)  => 3

private def bQOfFin4 : Fin 4 → Fin 2 × Bool
  | 0 => (0, false)
  | 1 => (0, true)
  | 2 => (1, false)
  | 3 => (1, true)

/-- The 6 staple weights on edge `plaqEdge p m` with the internal face slot of `p` zeroed out
(so the 5 remaining external slots have total weight `≤ 3 * wSp N p.1 + 2 ≤ 5`!). -/
def plaqExtWeight6 {L : ℕ+} {N : ℕ} (p : CylPlaq L N) (m : Fin 4) : Fin 6 → ℝ
  | ⟨0, _⟩ => if (0, false) = plaqIntSlot p.2.2 m then 0 else wSp N p.1
  | ⟨1, _⟩ => if (0, true)  = plaqIntSlot p.2.2 m then 0 else wSp N p.1
  | ⟨2, _⟩ => if (1, false) = plaqIntSlot p.2.2 m then 0 else wSp N p.1
  | ⟨3, _⟩ => if (1, true)  = plaqIntSlot p.2.2 m then 0 else wSp N p.1
  | ⟨4, _⟩ => if p.1.val < N then 1 else 0
  | ⟨5, _⟩ => if 0 < p.1.val then 1 else 0

/-- The 6 staple matrices around edge `plaqEdge p m` (identical to the single-link slots). -/
def plaqExtStaple6 {L : ℕ+} {N : ℕ} (U : CylConfig L N) (p : CylPlaq L N) (m : Fin 4) : Fin 6 → G3
  | ⟨0, _⟩ => spStaple (cylSlice U p.1) (plaqEdge p m).2 (0, false)
  | ⟨1, _⟩ => spStaple (cylSlice U p.1) (plaqEdge p m).2 (0, true)
  | ⟨2, _⟩ => spStaple (cylSlice U p.1) (plaqEdge p m).2 (1, false)
  | ⟨3, _⟩ => spStaple (cylSlice U p.1) (plaqEdge p m).2 (1, true)
  | ⟨4, _⟩ => if ht : p.1.val < N then (U (⟨p.1.val + 1, by omega⟩, (plaqEdge p m).2))⁻¹ else 1
  | ⟨5, _⟩ => if ht : 0 < p.1.val then (U (⟨p.1.val - 1, by omega⟩, (plaqEdge p m).2))⁻¹ else 1

lemma plaqExtWeight6_nonneg {L : ℕ+} {N : ℕ} (p : CylPlaq L N) (m : Fin 4) (j : Fin 6) :
    0 ≤ plaqExtWeight6 p m j := by
  fin_cases j <;> dsimp [plaqExtWeight6] <;> split_ifs <;> first | exact le_rfl | exact wSp_nonneg N p.1 | norm_num

lemma plaqExtWeight6_sum_le_five {L : ℕ+} {N : ℕ} (p : CylPlaq L N) (m : Fin 4) :
    (∑ j : Fin 6, plaqExtWeight6 p m j) ≤ 5 := by
  rw [Fin.sum_univ_six]; dsimp only [plaqExtWeight6]
  have hw0 := wSp_nonneg N p.1; have hw1 := wSp_le_one N p.1
  have hsp : (if (0, false) = plaqIntSlot p.2.2 m then (0 : ℝ) else wSp N p.1) +
      (if (0, true) = plaqIntSlot p.2.2 m then (0 : ℝ) else wSp N p.1) +
      (if (1, false) = plaqIntSlot p.2.2 m then (0 : ℝ) else wSp N p.1) +
      (if (1, true) = plaqIntSlot p.2.2 m then (0 : ℝ) else wSp N p.1) = 3 * wSp N p.1 := by
    rcases h : plaqIntSlot p.2.2 m with ⟨a, b⟩
    fin_cases a <;> cases b <;> simp <;> ring
  have ht1 : (if p.1.val < N then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have ht2 : (if 0 < p.1.val then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  linarith

/-- External field acting on edge `m : Fin 4` of spatial plaquette `p` from links outside `p`. -/
def plaqExtField {L : ℕ+} {N : ℕ} (β : ℝ) (U : CylConfig L N) (p : CylPlaq L N) (m : Fin 4) (vm : G3) : ℝ :=
  (β / 3) * (su3Mat vm * ∑ j : Fin 6, plaqExtWeight6 p m j • su3Mat (plaqExtStaple6 U p m j)).trace.re

/-- External neighbor weight `plaqExtWeight p m a`: total weight of external link `a` inside
the 5 external staples of `plaqEdge p m` (`0` for all `a ∈ p`, row sum `≤ 11`)! -/
def plaqExtWeight {L : ℕ+} {N : ℕ} (p : CylPlaq L N) (m : Fin 4) (a : CylEdge L N) : ℝ :=
  (if a.1 = p.1 then
    wSp N p.1 * ∑ q : Fin 2 × Bool,
      if q = plaqIntSlot p.2.2 m then (0 : ℝ)
      else ∑ r : Fin 3, if spFaceNeighbor (plaqEdge p m).2 q r = a.2 then (1 : ℝ) else 0
   else 0) +
  (if ht : p.1.val < N then if a = (⟨p.1.val + 1, by omega⟩, (plaqEdge p m).2) then (1 : ℝ) else 0 else 0) +
  (if ht : 0 < p.1.val then if a = (⟨p.1.val - 1, by omega⟩, (plaqEdge p m).2) then (1 : ℝ) else 0 else 0)

lemma plaqExtWeight_nonneg {L : ℕ+} {N : ℕ} (p : CylPlaq L N) (m : Fin 4) (a : CylEdge L N) :
    0 ≤ plaqExtWeight p m a := by
  unfold plaqExtWeight
  have h1 : 0 ≤ if a.1 = p.1 then
      wSp N p.1 * ∑ q : Fin 2 × Bool,
        if q = plaqIntSlot p.2.2 m then (0 : ℝ)
        else ∑ r : Fin 3, if spFaceNeighbor (plaqEdge p m).2 q r = a.2 then (1 : ℝ) else 0
      else 0 := by
    split_ifs
    · exact mul_nonneg (wSp_nonneg N p.1) (Finset.sum_nonneg fun q _ => by
        split_ifs; exact le_rfl; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    · exact le_rfl
  have h2 : 0 ≤ if ht : p.1.val < N then if a = (⟨p.1.val + 1, by omega⟩, (plaqEdge p m).2) then (1 : ℝ) else 0 else 0 := by
    split_ifs <;> norm_num
  have h3 : 0 ≤ if ht : 0 < p.1.val then if a = (⟨p.1.val - 1, by omega⟩, (plaqEdge p m).2) then (1 : ℝ) else 0 else 0 := by
    split_ifs <;> norm_num
  linarith

lemma plaqExtWeight_eq_zero_of_mem {L : ℕ+} (hL : 2 < L.val) {N : ℕ} (p : CylPlaq L N)
    (m m' : Fin 4) : plaqExtWeight p m (plaqEdge p m') = 0 := by
  unfold plaqExtWeight
  have ht1 : (if ht : p.1.val < N then if plaqEdge p m' = (⟨p.1.val + 1, by omega⟩, (plaqEdge p m).2) then (1 : ℝ) else 0 else 0) = 0 := by
    split_ifs with h1 h2
    · exfalso; have := congrArg Prod.fst h2; rw [plaqEdge_time] at this
      have := congrArg Fin.val this; simp at this
    · rfl
    · rfl
  have ht2 : (if ht : 0 < p.1.val then if plaqEdge p m' = (⟨p.1.val - 1, by omega⟩, (plaqEdge p m).2) then (1 : ℝ) else 0 else 0) = 0 := by
    split_ifs with h1 h2
    · exfalso; have := congrArg Prod.fst h2; rw [plaqEdge_time] at this
      have := congrArg Fin.val this; simp at this; omega
    · rfl
    · rfl
  have hsp : (∑ q : Fin 2 × Bool,
      if q = plaqIntSlot p.2.2 m then (0 : ℝ)
      else ∑ r : Fin 3, if spFaceNeighbor (plaqEdge p m).2 q r = (plaqEdge p m').2 then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : q = plaqIntSlot p.2.2 m
    · rw [if_pos hq]
    · rw [if_neg hq]; refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg (plaq_ext_slot_disjoint hL p m q hq r m')]
  rw [ht1, ht2, if_pos (plaqEdge_time p m'), hsp]; ring

lemma plaqExtWeight_step_time {L : ℕ+} {N : ℕ} {p : CylPlaq L N} {m : Fin 4} {a : CylEdge L N}
    (hpos : 0 < plaqExtWeight p m a) :
    Int.natAbs ((p.1.val : ℤ) - (a.1.val : ℤ)) ≤ 1 := by
  by_contra hgt; push Not at hgt
  have hz : plaqExtWeight p m a = 0 := by
    unfold plaqExtWeight
    have h1 : a.1 ≠ p.1 := fun h => by rw [h] at hgt; simp at hgt
    have ht1 : (if ht : p.1.val < N then if a = (⟨p.1.val + 1, by omega⟩, (plaqEdge p m).2) then (1 : ℝ) else 0 else 0) = 0 := by
      split_ifs with hlt heq
      · exfalso; have : a.1.val = p.1.val + 1 := congrArg (fun x => x.1.val) heq; omega
      · rfl
      · rfl
    have ht2 : (if ht : 0 < p.1.val then if a = (⟨p.1.val - 1, by omega⟩, (plaqEdge p m).2) then (1 : ℝ) else 0 else 0) = 0 := by
      split_ifs with hgt0 heq
      · exfalso; have : a.1.val = p.1.val - 1 := congrArg (fun x => x.1.val) heq; omega
      · rfl
      · rfl
    rw [if_neg h1, ht1, ht2]; norm_num
  linarith

lemma plaqExtWeight_row_le_eleven {L : ℕ+} {N : ℕ} (p : CylPlaq L N) (m : Fin 4) :
    (∑ a : CylEdge L N, plaqExtWeight p m a) ≤ 11 := by
  unfold plaqExtWeight
  simp_rw [Finset.sum_add_distrib]
  have h1 : (∑ a : CylEdge L N, if a.1 = p.1 then
      wSp N p.1 * ∑ q : Fin 2 × Bool,
        if q = plaqIntSlot p.2.2 m then (0 : ℝ)
        else ∑ r : Fin 3, if spFaceNeighbor (plaqEdge p m).2 q r = a.2 then (1 : ℝ) else 0
      else 0) = 9 * wSp N p.1 := by
    rw [Fintype.sum_prod_type]
    have hslice (t : Fin (N + 1)) :
        (∑ xi : SU3Transfer.Space L × Fin 3, if t = p.1 then
          wSp N p.1 * ∑ q : Fin 2 × Bool,
            if q = plaqIntSlot p.2.2 m then (0 : ℝ)
            else ∑ r : Fin 3, if spFaceNeighbor (plaqEdge p m).2 q r = xi then (1 : ℝ) else 0
          else 0) = if t = p.1 then 9 * wSp N p.1 else 0 := by
      by_cases ht : t = p.1
      · simp only [if_pos ht, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hq_sum (q : Fin 2 × Bool) :
            (∑ xi : SU3Transfer.Space L × Fin 3,
              if q = plaqIntSlot p.2.2 m then (0 : ℝ)
              else ∑ r : Fin 3, if spFaceNeighbor (plaqEdge p m).2 q r = xi then (1 : ℝ) else 0) =
            if q = plaqIntSlot p.2.2 m then 0 else 3 := by
          by_cases hq : q = plaqIntSlot p.2.2 m
          · simp [hq]
          · simp only [if_neg hq]
            rw [Finset.sum_comm]
            have hr (r : Fin 3) : (∑ xi : SU3Transfer.Space L × Fin 3,
                if spFaceNeighbor (plaqEdge p m).2 q r = xi then (1 : ℝ) else 0) = 1 := by simp
            simp_rw [hr]; norm_num
        simp_rw [hq_sum]
        have htot : (∑ q : Fin 2 × Bool, if q = plaqIntSlot p.2.2 m then (0 : ℝ) else (3 : ℝ)) = 9 := by
          rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool]
          rcases h : plaqIntSlot p.2.2 m with ⟨a, b⟩
          fin_cases a <;> cases b <;> norm_num
        rw [htot]; ring
      · simp [ht]
    simp_rw [hslice]; simp
  have h2 : (∑ a : CylEdge L N, if ht : p.1.val < N then
      if a = (⟨p.1.val + 1, by omega⟩, (plaqEdge p m).2) then (1 : ℝ) else 0 else 0) ≤ 1 := by
    by_cases ht : p.1.val < N <;> simp [ht]
  have h3 : (∑ a : CylEdge L N, if ht : 0 < p.1.val then
      if a = (⟨p.1.val - 1, by omega⟩, (plaqEdge p m).2) then (1 : ℝ) else 0 else 0) ≤ 1 := by
    by_cases ht : 0 < p.1.val <;> simp [ht]
  linarith [wSp_le_one N p.1]

/-- Helper: invariance of `plaqExtField` when updating any edge inside `p` (`hL : 2 < L.val`). -/
lemma plaqExtField_update_in_plaq {L : ℕ+} (hL : 2 < L.val) {N : ℕ} (β : ℝ)
    (U : CylConfig L N) (p : CylPlaq L N) (m m' : Fin 4) (g vm : G3) :
    plaqExtField β (Function.update U (plaqEdge p m') g) p m vm = plaqExtField β U p m vm := by
  unfold plaqExtField
  congr 4; refine Finset.sum_congr rfl fun j _ => ?_
  have hsl : cylSlice (Function.update U (plaqEdge p m') g) p.1 =
      Function.update (cylSlice U p.1) (plaqEdge p m').2 g := by
    funext xi
    by_cases hx : xi = (plaqEdge p m').2
    · subst hx; have hEq : (p.1, (plaqEdge p m').2) = plaqEdge p m' :=
        Prod.ext (plaqEdge_time p m').symm rfl
      simp [cylSlice, hEq]
    · have hne : (p.1, xi) ≠ plaqEdge p m' := fun h => hx (congrArg Prod.snd h)
      simp [cylSlice, Function.update_of_ne hne, hx]
  fin_cases j
  · dsimp only [plaqExtWeight6, plaqExtStaple6]
    by_cases hq : (0, false) = plaqIntSlot p.2.2 m
    · simp [hq]
    · rw [if_neg hq, hsl, spStaple_update_other_eq _ _ _ _ _ fun r => plaq_ext_slot_disjoint hL p m (0, false) hq r m']
  · dsimp only [plaqExtWeight6, plaqExtStaple6]
    by_cases hq : (0, true) = plaqIntSlot p.2.2 m
    · simp [hq]
    · rw [if_neg hq, hsl, spStaple_update_other_eq _ _ _ _ _ fun r => plaq_ext_slot_disjoint hL p m (0, true) hq r m']
  · dsimp only [plaqExtWeight6, plaqExtStaple6]
    by_cases hq : (1, false) = plaqIntSlot p.2.2 m
    · simp [hq]
    · rw [if_neg hq, hsl, spStaple_update_other_eq _ _ _ _ _ fun r => plaq_ext_slot_disjoint hL p m (1, false) hq r m']
  · dsimp only [plaqExtWeight6, plaqExtStaple6]
    by_cases hq : (1, true) = plaqIntSlot p.2.2 m
    · simp [hq]
    · rw [if_neg hq, hsl, spStaple_update_other_eq _ _ _ _ _ fun r => plaq_ext_slot_disjoint hL p m (1, true) hq r m']
  · dsimp only [plaqExtWeight6, plaqExtStaple6]
    split_ifs with ht
    · have hne : (⟨p.1.val + 1, by omega⟩, (plaqEdge p m).2) ≠ plaqEdge p m' := fun h => by
        have := congrArg (fun z => z.1.val) h; rw [plaqEdge_time] at this; simp at this
      rw [Function.update_of_ne hne]
    · rfl
  · dsimp only [plaqExtWeight6, plaqExtStaple6]
    split_ifs with ht
    · have hne : (⟨p.1.val - 1, by omega⟩, (plaqEdge p m).2) ≠ plaqEdge p m' := fun h => by
        have := congrArg (fun z => z.1.val) h; rw [plaqEdge_time] at this; simp at this; omega
      rw [Function.update_of_ne hne]
    · rfl

lemma plaqExtField_plaqUpdate {L : ℕ+} (hL : 2 < L.val) {N : ℕ} (β : ℝ)
    (U : CylConfig L N) (p : CylPlaq L N) (v : Fin 4 → G3) (m : Fin 4) (vm : G3) :
    plaqExtField β (plaqUpdate U p v) p m vm = plaqExtField β U p m vm := by
  unfold plaqUpdate
  rw [plaqExtField_update_in_plaq hL, plaqExtField_update_in_plaq hL,
    plaqExtField_update_in_plaq hL, plaqExtField_update_in_plaq hL]

/-- Exact split of `β * cylFieldProjection U (plaqEdge p m) vm` into external 5-staple field
plus internal plaquette staple! -/
lemma cylFieldProjection_plaq_split {L : ℕ+} {N : ℕ} (β : ℝ) (U : CylConfig L N)
    (p : CylPlaq L N) (m : Fin 4) (vm : G3) :
    β * cylFieldProjection U (plaqEdge p m) vm =
      plaqExtField β U p m vm +
      wSp N p.1 * (β / 3) * (su3Mat (vm * spStaple (cylSlice U p.1) (plaqEdge p m).2 (plaqIntSlot p.2.2 m))).trace.re := by
  have heq_e : plaqEdge p m = (p.1, (plaqEdge p m).2) := Prod.ext (plaqEdge_time p m) rfl
  conv_lhs => rw [heq_e]
  rw [cylFieldProjection_eq_sum]
  unfold plaqExtField
  rw [Fin.sum_univ_six]; dsimp only [plaqExtWeight6, plaqExtStaple6]
  have hsp : (∑ q : Fin 2 × Bool, SU3Transfer.normalizedTrace (vm * spStaple (cylSlice U p.1) (plaqEdge p m).2 q)) =
      SU3Transfer.normalizedTrace (vm * spStaple (cylSlice U p.1) (plaqEdge p m).2 (0, false)) +
      SU3Transfer.normalizedTrace (vm * spStaple (cylSlice U p.1) (plaqEdge p m).2 (0, true)) +
      SU3Transfer.normalizedTrace (vm * spStaple (cylSlice U p.1) (plaqEdge p m).2 (1, false)) +
      SU3Transfer.normalizedTrace (vm * spStaple (cylSlice U p.1) (plaqEdge p m).2 (1, true)) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool]; ring
  rw [hsp]
  simp only [Matrix.mul_add, mul_smul_comm, Matrix.trace_add, Complex.add_re, b_real_smul_trace_re]
  have htr (g : G3) : SU3Transfer.normalizedTrace (vm * g) = (su3Mat vm * su3Mat g).trace.re / 3 := rfl
  have hmat (g : G3) : su3Mat (vm * g) = su3Mat vm * su3Mat g := rfl
  rw [htr, htr, htr, htr, hmat]
  have hq_cases : plaqIntSlot p.2.2 m = (0, false) ∨ plaqIntSlot p.2.2 m = (0, true) ∨
      plaqIntSlot p.2.2 m = (1, false) ∨ plaqIntSlot p.2.2 m = (1, true) := by
    rcases plaqIntSlot p.2.2 m with ⟨⟨_ | _ | _, _⟩, _ | _⟩ <;> first | (simp; done) | omega
  rcases hq_cases with hq | hq | hq | hq <;> rw [hq] <;>
    by_cases h1 : p.1.val < N <;> by_cases h2 : 0 < p.1.val <;>
    simp only [h1, h2, ↓reduceDIte, ↓reduceIte, htr, zero_mul, Prod.mk.injEq,
      Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, Fin.reduceEq] <;> ring

/-- Exact internal staple of each edge `m : Fin 4` inside plaquette `p`! -/
lemma plaq_internal_staple_eq {L : ℕ+} {N : ℕ} (U : CylConfig L N) (p : CylPlaq L N) (m : Fin 4) :
    spStaple (cylSlice U p.1) (plaqEdge p m).2 (plaqIntSlot p.2.2 m) =
      match m with
      | 0 => U (plaqEdge p 1) * (U (plaqEdge p 2))⁻¹ * (U (plaqEdge p 3))⁻¹
      | 1 => (U (plaqEdge p 2))⁻¹ * (U (plaqEdge p 3))⁻¹ * U (plaqEdge p 0)
      | 2 => (U (plaqEdge p 1))⁻¹ * (U (plaqEdge p 0))⁻¹ * U (plaqEdge p 3)
      | 3 => U (plaqEdge p 2) * (U (plaqEdge p 1))⁻¹ * (U (plaqEdge p 0))⁻¹ := by
  rcases p with ⟨t, x, k⟩
  fin_cases k <;> fin_cases m <;>
    simp [spStaple, spFaceNeighbor, plaqEdge, plaqIntSlot, plaqDir1, plaqDir2, perpAxis,
      cylSlice, spShiftBack_shift]

/-- Helper: cyclic/inverse real trace invariance on `SU(3)`! -/
private lemma b_re_trace_inv (g : G3) : (su3Mat g⁻¹).trace.re = (su3Mat g).trace.re := by
  have := SU3Transfer.trace_inv g
  change (su3Mat g⁻¹).trace.re / 3 = (su3Mat g).trace.re / 3 at this; linarith

private lemma b_re_trace_mul_comm (g₁ g₂ : G3) :
    (su3Mat (g₁ * g₂)).trace.re = (su3Mat (g₂ * g₁)).trace.re := by
  change (su3Mat g₁ * su3Mat g₂).trace.re = (su3Mat g₂ * su3Mat g₁).trace.re
  rw [Matrix.trace_mul_comm]

/-- **EXACT 4-EDGE BOLTZMANN POTENTIAL DECOMPOSITION (`cylPlaqHeatBath_eq_tilt`):**
For EVERY `L ≥ 3`, EVERY spatial plaquette `p : CylPlaq L N`, and EVERY boundary configuration `U`,
the 4-edge Gibbs heat-bath measure `cylPlaqHeatBath β U p` is EXACTLY `su3Haar4.tilted Φ` with
  `Φ v = wSp N p.1 * (β / 3) * Re Tr(v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹) + ∑ m : Fin 4, plaqExtField β U p m (v m)`! -/
theorem cylPlaqHeatBath_eq_tilt {L : ℕ+} (hL : 2 < L.val) {N : ℕ} (β : ℝ)
    (U : CylConfig L N) (p : CylPlaq L N) :
    cylPlaqHeatBath β U p =
      su3Haar4.tilted (fun v : Fin 4 → G3 =>
        wSp N p.1 * (β / 3) * (su3Mat (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹)).trace.re +
        ∑ m : Fin 4, plaqExtField β U p m (v m)) := by
  have hL1 : 1 < L.val := by omega
  let Φ : (Fin 4 → G3) → ℝ := fun v =>
    wSp N p.1 * (β / 3) * (su3Mat (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹)).trace.re +
    ∑ m : Fin 4, plaqExtField β U p m (v m)
  let c₀ : ℝ := -cylEnergy L N β (plaqUpdate U p (fun _ => 1)) -
    (∑ m : Fin 4, plaqExtField β U p m 1) - wSp N p.1 * β
  have hdiff (v : Fin 4 → G3) : -cylEnergy L N β (plaqUpdate U p v) = c₀ + Φ v := by
    let U0 : CylConfig L N := plaqUpdate U p (fun _ => 1)
    let U1 : CylConfig L N := Function.update U0 (plaqEdge p 0) (v 0)
    let U2 : CylConfig L N := Function.update U1 (plaqEdge p 1) (v 1)
    let U3 : CylConfig L N := Function.update U2 (plaqEdge p 2) (v 2)
    let U4 : CylConfig L N := Function.update U3 (plaqEdge p 3) (v 3)
    have hU4_eq : U4 = plaqUpdate U p v := by
      funext a
      by_cases h : ∃ m : Fin 4, a = plaqEdge p m
      · rcases h with ⟨m, rfl⟩
        have hinj := plaqEdge_injective hL1 p
        rw [plaqUpdate_at_edge hL1]
        dsimp only [U4, U3, U2, U1]
        match m with
        | 0 =>
          rw [Function.update_of_ne (hinj.ne (by decide)), Function.update_of_ne (hinj.ne (by decide)),
            Function.update_of_ne (hinj.ne (by decide)), Function.update_self]
        | 1 =>
          rw [Function.update_of_ne (hinj.ne (by decide)), Function.update_of_ne (hinj.ne (by decide)),
            Function.update_self]
        | 2 =>
          rw [Function.update_of_ne (hinj.ne (by decide)), Function.update_self]
        | 3 =>
          rw [Function.update_self]
      · push Not at h
        rw [plaqUpdate_of_ne _ _ _ h]
        dsimp only [U4, U3, U2, U1, U0]
        rw [Function.update_of_ne (h 3), Function.update_of_ne (h 2),
          Function.update_of_ne (h 1), Function.update_of_ne (h 0), plaqUpdate_of_ne _ _ _ h]
    have hinj := plaqEdge_injective hL1 p
    have hU0_1 (m : Fin 4) : Function.update U0 (plaqEdge p m) 1 = U0 := by
      funext a; by_cases ha : a = plaqEdge p m
      · subst ha; rw [Function.update_self]; dsimp only [U0]; rw [plaqUpdate_at_edge hL1]
      · rw [Function.update_of_ne ha]
    have hd0 := cylEnergy_update_diff hL1 β U0 (plaqEdge p 0) (v 0)
    rw [hU0_1 0] at hd0
    have hd1 := cylEnergy_update_diff hL1 β U1 (plaqEdge p 1) (v 1)
    have hU1_1 : Function.update U1 (plaqEdge p 1) 1 = U1 := by
      funext a; by_cases ha : a = plaqEdge p 1
      · subst ha; rw [Function.update_self]; dsimp only [U1, U0]
        rw [Function.update_of_ne (hinj.ne (by decide)), plaqUpdate_at_edge hL1]
      · rw [Function.update_of_ne ha]
    rw [hU1_1] at hd1
    have hd2 := cylEnergy_update_diff hL1 β U2 (plaqEdge p 2) (v 2)
    have hU2_1 : Function.update U2 (plaqEdge p 2) 1 = U2 := by
      funext a; by_cases ha : a = plaqEdge p 2
      · subst ha; rw [Function.update_self]; dsimp only [U2, U1, U0]
        rw [Function.update_of_ne (hinj.ne (by decide)), Function.update_of_ne (hinj.ne (by decide)),
          plaqUpdate_at_edge hL1]
      · rw [Function.update_of_ne ha]
    rw [hU2_1] at hd2
    have hd3 := cylEnergy_update_diff hL1 β U3 (plaqEdge p 3) (v 3)
    have hU3_1 : Function.update U3 (plaqEdge p 3) 1 = U3 := by
      funext a; by_cases ha : a = plaqEdge p 3
      · subst ha; rw [Function.update_self]; dsimp only [U3, U2, U1, U0]
        rw [Function.update_of_ne (hinj.ne (by decide)), Function.update_of_ne (hinj.ne (by decide)),
          Function.update_of_ne (hinj.ne (by decide)), plaqUpdate_at_edge hL1]
      · rw [Function.update_of_ne ha]
    rw [hU3_1] at hd3
    have hext0 (g : G3) : plaqExtField β U0 p 0 g = plaqExtField β U p 0 g :=
      plaqExtField_plaqUpdate hL β U p (fun _ => 1) 0 g
    have hext1 (g : G3) : plaqExtField β U1 p 1 g = plaqExtField β U p 1 g := by
      dsimp only [U1]; rw [plaqExtField_update_in_plaq hL, plaqExtField_plaqUpdate hL]
    have hext2 (g : G3) : plaqExtField β U2 p 2 g = plaqExtField β U p 2 g := by
      dsimp only [U2, U1]; rw [plaqExtField_update_in_plaq hL, plaqExtField_update_in_plaq hL, plaqExtField_plaqUpdate hL]
    have hext3 (g : G3) : plaqExtField β U3 p 3 g = plaqExtField β U p 3 g := by
      dsimp only [U3, U2, U1]; rw [plaqExtField_update_in_plaq hL, plaqExtField_update_in_plaq hL,
        plaqExtField_update_in_plaq hL, plaqExtField_plaqUpdate hL]
    have hst0 : spStaple (cylSlice U0 p.1) (plaqEdge p 0).2 (plaqIntSlot p.2.2 0) = 1 := by
      rw [plaq_internal_staple_eq]; dsimp only [U0]
      rw [plaqUpdate_at_edge hL1, plaqUpdate_at_edge hL1, plaqUpdate_at_edge hL1]; group
    have hst1 : spStaple (cylSlice U1 p.1) (plaqEdge p 1).2 (plaqIntSlot p.2.2 1) = v 0 := by
      rw [plaq_internal_staple_eq]; dsimp only [U1, U0]
      rw [Function.update_of_ne (hinj.ne (by decide)), Function.update_of_ne (hinj.ne (by decide)),
        Function.update_self, plaqUpdate_at_edge hL1, plaqUpdate_at_edge hL1]; group
    have hst2 : spStaple (cylSlice U2 p.1) (plaqEdge p 2).2 (plaqIntSlot p.2.2 2) = (v 1)⁻¹ * (v 0)⁻¹ := by
      rw [plaq_internal_staple_eq]; dsimp only [U2, U1, U0]
      rw [Function.update_self, Function.update_of_ne (hinj.ne (by decide)), Function.update_self,
        Function.update_of_ne (hinj.ne (by decide)), Function.update_of_ne (hinj.ne (by decide)),
        plaqUpdate_at_edge hL1]; group
    have hst3 : spStaple (cylSlice U3 p.1) (plaqEdge p 3).2 (plaqIntSlot p.2.2 3) = v 2 * (v 1)⁻¹ * (v 0)⁻¹ := by
      rw [plaq_internal_staple_eq]; dsimp only [U3, U2, U1, U0]
      rw [Function.update_self, Function.update_of_ne (hinj.ne (by decide)), Function.update_self,
        Function.update_of_ne (hinj.ne (by decide)), Function.update_of_ne (hinj.ne (by decide)),
        Function.update_self]
    rw [cylFieldProjection_plaq_split, cylFieldProjection_plaq_split, hext0, hext0, hst0] at hd0
    rw [cylFieldProjection_plaq_split, cylFieldProjection_plaq_split, hext1, hext1, hst1] at hd1
    rw [cylFieldProjection_plaq_split, cylFieldProjection_plaq_split, hext2, hext2, hst2] at hd2
    rw [cylFieldProjection_plaq_split, cylFieldProjection_plaq_split, hext3, hext3, hst3] at hd3
    have htr1 : (su3Mat (1 * (1 : G3))).trace.re = 3 := by
      rw [mul_one]; change (1 : M3).trace.re = 3; simp [Matrix.trace]
    have htr01 : (su3Mat (v 0 * 1)).trace.re = (su3Mat (1 * v 0)).trace.re := by simp
    have htr12 : (su3Mat (v 1 * v 0)).trace.re = (su3Mat (1 * ((v 1)⁻¹ * (v 0)⁻¹))).trace.re := by
      rw [one_mul, b_re_trace_mul_comm (v 1) (v 0), ← b_re_trace_inv (v 0 * v 1)]
      congr 2; group
    have htr23 : (su3Mat (v 2 * ((v 1)⁻¹ * (v 0)⁻¹))).trace.re =
        (su3Mat (1 * (v 2 * (v 1)⁻¹ * (v 0)⁻¹))).trace.re := by
      rw [one_mul, mul_assoc]
    have htr34 : (su3Mat (v 3 * (v 2 * (v 1)⁻¹ * (v 0)⁻¹))).trace.re =
        (su3Mat (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹)).trace.re := by
      rw [← b_re_trace_inv (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹)]
      congr 2; group
    rw [htr1] at hd0
    rw [← htr01] at hd1
    rw [← htr12] at hd2
    rw [← htr23, htr34] at hd3
    rw [← hU4_eq]
    dsimp only [c₀, Φ]
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    linarith [hd0, hd1, hd2, hd3]
  let C : ℝ := Real.exp c₀
  have hw : (fun v : Fin 4 → G3 => Real.exp (-cylEnergy L N β (plaqUpdate U p v))) = fun v => C * Real.exp (Φ v) := by
    funext v; dsimp [C]; rw [← Real.exp_add, hdiff v]
  unfold cylPlaqHeatBath Measure.tilted
  rw [hw, integral_const_mul]
  congr 1; funext v; apply congrArg ENNReal.ofReal
  change Real.exp (-cylEnergy L N β (plaqUpdate U p v)) / (C * ∫ a, Real.exp (Φ a) ∂su3Haar4) =
    Real.exp (Φ v) / ∫ a, Real.exp (Φ a) ∂su3Haar4
  rw [show Real.exp (-cylEnergy L N β (plaqUpdate U p v)) = C * Real.exp (Φ v) from congrFun hw v]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-! ### 4.3 Exact 3-Edge Dobrushin Conditioned Lipschitz Theorem (`su3_plaq_three_edge_conditioned_lip`) -/

/-- Exact 3-edge product Haar measure `su3Haar3` on `Fin 3 → G3`. -/
noncomputable def su3Haar3 : Measure (Fin 3 → G3) :=
  Measure.pi fun _ : Fin 3 => su3Haar

instance : IsProbabilityMeasure su3Haar3 := by
  unfold su3Haar3; infer_instance

private lemma b_frob_mul_left (A B C : G3) :
    ‖su3Mat (A * B) - su3Mat (A * C)‖ = ‖su3Mat B - su3Mat C‖ := by
  have hsq : ‖su3Mat (A * B) - su3Mat (A * C)‖ ^ 2 = ‖su3Mat B - su3Mat C‖ ^ 2 := by
    rw [b_frob_norm_sq_eq, b_frob_norm_sq_eq]
    have h1 : su3Mat (A * B) - su3Mat (A * C) = su3Mat A * (su3Mat B - su3Mat C) := by
      change su3Mat A * su3Mat B - su3Mat A * su3Mat C = _; rw [← Matrix.mul_sub]
    rw [h1, star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star (su3Mat A)), b_su3Mat_star_mul, Matrix.one_mul]
  nlinarith [norm_nonneg (su3Mat (A * B) - su3Mat (A * C)), norm_nonneg (su3Mat B - su3Mat C)]

private lemma b_frob_mul_right (A B C : G3) :
    ‖su3Mat (B * A) - su3Mat (C * A)‖ = ‖su3Mat B - su3Mat C‖ := by
  have hsq : ‖su3Mat (B * A) - su3Mat (C * A)‖ ^ 2 = ‖su3Mat B - su3Mat C‖ ^ 2 := by
    rw [b_frob_norm_sq_eq, b_frob_norm_sq_eq]
    have h1 : su3Mat (B * A) - su3Mat (C * A) = (su3Mat B - su3Mat C) * su3Mat A := by
      change su3Mat B * su3Mat A - su3Mat C * su3Mat A = _; rw [← Matrix.sub_mul]
    rw [h1, star_mul, Matrix.mul_assoc, Matrix.trace_mul_comm (star (su3Mat A)),
      Matrix.mul_assoc (star (su3Mat B - su3Mat C)), Matrix.mul_assoc (su3Mat B - su3Mat C),
      b_su3Mat_mul_star, Matrix.mul_one]
  nlinarith [norm_nonneg (su3Mat (B * A) - su3Mat (C * A)), norm_nonneg (su3Mat B - su3Mat C)]

private lemma b_frob_inv (A B : G3) :
    ‖su3Mat A⁻¹ - su3Mat B⁻¹‖ = ‖su3Mat A - su3Mat B‖ := by
  have h1 : ‖su3Mat (A * A⁻¹) - su3Mat (A * B⁻¹)‖ = ‖su3Mat A⁻¹ - su3Mat B⁻¹‖ := b_frob_mul_left A A⁻¹ B⁻¹
  have h2 : ‖su3Mat (A * A⁻¹ * B) - su3Mat (A * B⁻¹ * B)‖ = ‖su3Mat (A * A⁻¹) - su3Mat (A * B⁻¹)‖ :=
    b_frob_mul_right B (A * A⁻¹) (A * B⁻¹)
  rw [← h1, ← h2]
  have ha : A * A⁻¹ * B = B := by group
  have hb : A * B⁻¹ * B = A := by group
  rw [ha, hb, norm_sub_rev]

private def bGOp (b : Bool) (u : G3) : G3 := if b then u⁻¹ else u

private lemma b_frob_op (b : Bool) (A B : G3) :
    ‖su3Mat (bGOp b A) - su3Mat (bGOp b B)‖ = ‖su3Mat A - su3Mat B‖ := by
  cases b <;> simp only [bGOp, Bool.false_eq_true, ↓reduceIte, b_frob_inv]

private lemma b_re_trace_isolate (b : Bool) (g L R : G3) :
    (su3Mat (L * bGOp b g * R)).trace.re =
      (su3Mat g * su3Mat (if b then (R * L)⁻¹ else R * L)).trace.re := by
  cases b
  · simp only [bGOp, Bool.false_eq_true, ↓reduceIte]
    have h1 : (su3Mat (L * g * R)).trace.re = (su3Mat (g * (R * L))).trace.re := by
      rw [b_re_trace_mul_comm, ← mul_assoc, b_re_trace_mul_comm]
    exact h1
  · simp only [bGOp, ↓reduceIte]
    have h1 : (su3Mat (L * g⁻¹ * R)).trace.re = (su3Mat (g⁻¹ * (R * L))).trace.re := by
      rw [b_re_trace_mul_comm, ← mul_assoc, b_re_trace_mul_comm]
    rw [h1, ← b_re_trace_inv]
    have hinv : (g⁻¹ * (R * L))⁻¹ = (R * L)⁻¹ * g := by group
    rw [hinv, b_re_trace_mul_comm]
    rfl

private def bPlaqCycleOrder : Fin 4 → Fin 3 → Fin 4
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
  | 1, 0 => 2 | 1, 1 => 3 | 1, 2 => 0
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 3
  | 3, 0 => 2 | 3, 1 => 1 | 3, 2 => 0

private def bPlaqCycleInv : Fin 4 → Fin 3 → Bool
  | 0, 0 => false | 0, 1 => true  | 0, 2 => true
  | 1, 0 => true  | 1, 1 => true  | 1, 2 => false
  | 2, 0 => true  | 2, 1 => true  | 2, 2 => false
  | 3, 0 => false | 3, 1 => true  | 3, 2 => true

private lemma bPlaqCycleOrder_ne (k : Fin 4) (r : Fin 3) : bPlaqCycleOrder k r ≠ k := by
  fin_cases k <;> fin_cases r <;> decide

private lemma bPlaqCycleOrder_injective (k : Fin 4) : Function.Injective (bPlaqCycleOrder k) := by
  intro r₁ r₂ h; fin_cases k <;> fin_cases r₁ <;> fin_cases r₂ <;> simp [bPlaqCycleOrder] at h ⊢

private lemma bPlaqCycle_holonomy_re_trace (k : Fin 4) (v : Fin 4 → G3) :
    (su3Mat (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹)).trace.re =
      (su3Mat (v k * bGOp (bPlaqCycleInv k 0) (v (bPlaqCycleOrder k 0)) *
        bGOp (bPlaqCycleInv k 1) (v (bPlaqCycleOrder k 1)) *
        bGOp (bPlaqCycleInv k 2) (v (bPlaqCycleOrder k 2)))).trace.re := by
  match k with
  | 0 => simp [bPlaqCycleOrder, bPlaqCycleInv, bGOp]
  | 1 =>
    simp only [bPlaqCycleOrder, bPlaqCycleInv, bGOp, ↓reduceIte, Bool.false_eq_true]
    rw [show v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹ = v 0 * (v 1 * (v 2)⁻¹ * (v 3)⁻¹) by group,
      b_re_trace_mul_comm]
  | 2 =>
    simp only [bPlaqCycleOrder, bPlaqCycleInv, bGOp, ↓reduceIte, Bool.false_eq_true]
    rw [← b_re_trace_inv (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹)]
    rw [show (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹)⁻¹ = v 3 * (v 2 * (v 1)⁻¹ * (v 0)⁻¹) by group,
      b_re_trace_mul_comm]
  | 3 =>
    simp only [bPlaqCycleOrder, bPlaqCycleInv, bGOp, ↓reduceIte, Bool.false_eq_true]
    rw [← b_re_trace_inv (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹)]
    congr 2; group

set_option maxHeartbeats 1400000 in
/-- **THEOREM 4.1 (EXACT 3-EDGE DOBRUSHIN CONDITIONED LIPSCHITZ BOUND ON `SU(3)³`):**
Conditioning a 4-edge spatial plaquette on any single link `v : G3`, the remaining 3 links
`w : Fin 3 → G3` form a 3-variable Gibbs measure `π(v) = su3Haar3.tilted (ψ v)` where each link
has `≤ 5` external staples plus `1` internal plaquette staple (total weight `≤ 6`), giving 3-edge
Dobrushin contraction `2 * blockDSC6 β < 1`!
For ANY arbitrary (NOT assumed additive!) continuous observable `F : G3 → (Fin 3 → G3) → ℝ` with
Frobenius-Lipschitz constants `(L_v, u3)`:
  `|(∫ w, F v₂ w ∂π(v₂)) - (∫ w, F v₁ w ∂π(v₁))| ≤ (L_v + (blockDSC6 β / (1 - 2 * blockDSC6 β)) * ∑ r, u3 r) * ‖v₂ - v₁‖`! -/
theorem su3_plaq_three_edge_conditioned_lip
    {β w_int : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2)
    (hc6_lt : 2 * blockDSC6 β < 1) (hw0 : 0 ≤ w_int) (hw1 : w_int ≤ 1)
    (b : Fin 3 → Bool)
    (c5 : Fin 3 → Fin 5 → ℝ) (hc5_nn : ∀ r i, 0 ≤ c5 r i) (hc5_sum : ∀ r, ∑ i : Fin 5, c5 r i ≤ 5)
    (S5 : Fin 3 → Fin 5 → G3)
    {F : G3 → (Fin 3 → G3) → ℝ} (cF : ∀ v, Continuous (F v))
    {Lv : ℝ} (_hLv : 0 ≤ Lv)
    (hLip_v : ∀ v₁ v₂ w, |F v₁ w - F v₂ w| ≤ Lv * ‖su3Mat v₁ - su3Mat v₂‖)
    {u3 : Fin 3 → ℝ} (hu3 : ∀ r, 0 ≤ u3 r)
    (hLip_w : ∀ v r w g, |F v (Function.update w r g) - F v w| ≤ u3 r * ‖su3Mat g - su3Mat (w r)‖)
    (v₁ v₂ : G3) :
    let ψ : G3 → (Fin 3 → G3) → ℝ := fun v w =>
      w_int * (β / 3) * (su3Mat (v * bGOp (b 0) (w 0) * bGOp (b 1) (w 1) * bGOp (b 2) (w 2))).trace.re +
      ∑ r : Fin 3, (β / 3) * (su3Mat (w r) * ∑ i : Fin 5, c5 r i • su3Mat (S5 r i)).trace.re
    |(∫ w, F v₂ w ∂su3Haar3.tilted (ψ v₂)) - (∫ w, F v₁ w ∂su3Haar3.tilted (ψ v₁))| ≤
      (Lv + (blockDSC6 β / (1 - 2 * blockDSC6 β)) * ∑ r : Fin 3, u3 r) * ‖su3Mat v₂ - su3Mat v₁‖ := by
  intro ψ
  have cop (bb : Bool) : Continuous (bGOp bb) := by cases bb <;> [exact continuous_id; exact continuous_inv]
  have cψ (v : G3) : Continuous (ψ v) := by
    refine (continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.comp ?_).matrix_trace))).add
      (continuous_finsetSum _ fun r _ => continuous_const.mul (Complex.continuous_re.comp
        (((su3Mat_continuous.comp (continuous_apply r)).mul continuous_const).matrix_trace)))
    exact (((continuous_const.mul ((cop (b 0)).comp (continuous_apply 0))).mul
      ((cop (b 1)).comp (continuous_apply 1))).mul ((cop (b 2)).comp (continuous_apply 2)))
  let piM : G3 → Measure (Fin 3 → G3) := fun v => su3Haar3.tilted (ψ v)
  have hpiM_prob (v : G3) : IsProbabilityMeasure (piM v) :=
    isProbabilityMeasure_tilted (b_cont_int_of su3Haar3 (Real.continuous_exp.comp (cψ v)))
  haveI : IsProbabilityMeasure (piM v₁) := hpiM_prob v₁
  haveI : IsProbabilityMeasure (piM v₂) := hpiM_prob v₂
  -- Step 1: split |E_{piM(v₂)}[F v₂] - E_{piM(v₁)}[F v₁]| via triangle inequality
  have htri : |(∫ w, F v₂ w ∂piM v₂) - (∫ w, F v₁ w ∂piM v₁)| ≤
      |(∫ w, F v₂ w ∂piM v₂) - (∫ w, F v₁ w ∂piM v₂)| + |(∫ w, F v₁ w ∂piM v₂) - (∫ w, F v₁ w ∂piM v₁)| :=
    abs_sub_le _ _ _
  have hpart1 : |(∫ w, F v₂ w ∂piM v₂) - (∫ w, F v₁ w ∂piM v₂)| ≤ Lv * ‖su3Mat v₂ - su3Mat v₁‖ := by
    rw [← integral_sub (b_cont_int_of (piM v₂) (cF v₂)) (b_cont_int_of (piM v₂) (cF v₁))]
    calc |∫ w, (F v₂ w - F v₁ w) ∂piM v₂|
        ≤ ∫ w, |F v₂ w - F v₁ w| ∂piM v₂ := abs_integral_le_integral_abs
      _ ≤ ∫ _w, Lv * ‖su3Mat v₂ - su3Mat v₁‖ ∂piM v₂ := integral_mono
            (b_cont_int_of (piM v₂) ((cF v₂).sub (cF v₁)).abs) (integrable_const _) fun w => hLip_v v₂ v₁ w
      _ = Lv * ‖su3Mat v₂ - su3Mat v₁‖ := by rw [integral_const, probReal_univ, one_smul]
  -- Step 2: 3-edge Glauber heat-bath on `Fin 3 → G3`
  let st3 (v : G3) (r : Fin 3) (w : Fin 3 → G3) : G3 :=
    match r with
    | 0 => let S := bGOp (b 1) (w 1) * bGOp (b 2) (w 2) * v; if b 0 then S⁻¹ else S
    | 1 => let S := bGOp (b 2) (w 2) * v * bGOp (b 0) (w 0); if b 1 then S⁻¹ else S
    | 2 => let S := v * bGOp (b 0) (w 0) * bGOp (b 1) (w 1); if b 2 then S⁻¹ else S
  have cst3 (v : G3) (r : Fin 3) : Continuous (st3 v r) := by
    fin_cases r <;> dsimp only [st3] <;> split_ifs
    · exact ((((cop (b 1)).comp (continuous_apply 1)).mul ((cop (b 2)).comp (continuous_apply 2))).mul continuous_const).inv
    · exact (((cop (b 1)).comp (continuous_apply 1)).mul ((cop (b 2)).comp (continuous_apply 2))).mul continuous_const
    · exact ((((cop (b 2)).comp (continuous_apply 2)).mul continuous_const).mul ((cop (b 0)).comp (continuous_apply 0))).inv
    · exact (((cop (b 2)).comp (continuous_apply 2)).mul continuous_const).mul ((cop (b 0)).comp (continuous_apply 0))
    · exact ((continuous_const.mul ((cop (b 0)).comp (continuous_apply 0))).mul ((cop (b 1)).comp (continuous_apply 1))).inv
    · exact (continuous_const.mul ((cop (b 0)).comp (continuous_apply 0))).mul ((cop (b 1)).comp (continuous_apply 1))
  let hloc (v : G3) (r : Fin 3) (w : Fin 3 → G3) (x : G3) : ℝ :=
    (β / 3) * (su3Mat x * ((∑ i : Fin 5, c5 r i • su3Mat (S5 r i)) + w_int • su3Mat (st3 v r w))).trace.re
  have chloc (v : G3) (r : Fin 3) (w : Fin 3 → G3) : Continuous (hloc v r w) :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have hψ_split (v : G3) (r : Fin 3) (w : Fin 3 → G3) (x : G3) :
      ψ v (Function.update w r x) =
        (∑ s : Fin 3, if s = r then (0 : ℝ) else (β / 3) * (su3Mat (w s) * ∑ i : Fin 5, c5 s i • su3Mat (S5 s i)).trace.re) +
        hloc v r w x := by
    dsimp only [ψ, hloc]
    have hsum_upd : (∑ s : Fin 3, (β / 3) * (su3Mat (Function.update w r x s) * ∑ i : Fin 5, c5 s i • su3Mat (S5 s i)).trace.re) =
        (∑ s : Fin 3, if s = r then (0 : ℝ) else (β / 3) * (su3Mat (w s) * ∑ i : Fin 5, c5 s i • su3Mat (S5 s i)).trace.re) +
        (β / 3) * (su3Mat x * ∑ i : Fin 5, c5 r i • su3Mat (S5 r i)).trace.re := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), Function.update_self]
      rw [← Finset.add_sum_erase (f := fun s : Fin 3 => if s = r then (0 : ℝ) else _) _ (Finset.mem_univ r),
        if_pos rfl, zero_add, add_comm]
      refine congrArg (fun z : ℝ => z + (β / 3) * (su3Mat x * ∑ i : Fin 5, c5 r i • su3Mat (S5 r i)).trace.re)
        (Finset.sum_congr rfl fun s hs => ?_)
      have hne := (Finset.mem_erase.mp hs).1
      rw [Function.update_of_ne hne, if_neg hne]
    have hhol : (su3Mat (v * bGOp (b 0) (Function.update w r x 0) *
        bGOp (b 1) (Function.update w r x 1) * bGOp (b 2) (Function.update w r x 2))).trace.re =
        (su3Mat x * su3Mat (st3 v r w)).trace.re := by
      match r with
      | 0 =>
        simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), st3]
        have := b_re_trace_isolate (b 0) x v (bGOp (b 1) (w 1) * bGOp (b 2) (w 2))
        simpa [mul_assoc] using this
      | 1 =>
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), st3]
        have := b_re_trace_isolate (b 1) x (v * bGOp (b 0) (w 0)) (bGOp (b 2) (w 2))
        simpa [mul_assoc] using this
      | 2 =>
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), st3]
        have := b_re_trace_isolate (b 2) x (v * bGOp (b 0) (w 0) * bGOp (b 1) (w 1)) 1
        simpa [mul_assoc] using this
    rw [hsum_upd, hhol, Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, b_real_smul_trace_re]
    ring
  have hst3_indep (v : G3) (r : Fin 3) (w : Fin 3 → G3) (x : G3) :
      st3 v r (Function.update w r x) = st3 v r w := by
    match r with
    | 0 => simp [st3]
    | 1 => simp [st3]
    | 2 => simp [st3]
  have hst3_dist_w (v : G3) (r s : Fin 3) (hrs : s ≠ r) (w : Fin 3 → G3) (g : G3) :
      ‖su3Mat (st3 v r (Function.update w s g)) - su3Mat (st3 v r w)‖ = ‖su3Mat g - su3Mat (w s)‖ := by
    match r, s with
    | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hrs
    | 0, 1 =>
      dsimp only [st3]
      simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      split_ifs <;> first | rw [b_frob_inv, b_frob_mul_right, b_frob_mul_right, b_frob_op] | rw [b_frob_mul_right, b_frob_mul_right, b_frob_op]
    | 0, 2 =>
      dsimp only [st3]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      split_ifs <;> first | rw [b_frob_inv, b_frob_mul_right, b_frob_mul_left, b_frob_op] | rw [b_frob_mul_right, b_frob_mul_left, b_frob_op]
    | 1, 0 =>
      dsimp only [st3]
      simp only [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      split_ifs <;> first | rw [b_frob_inv, b_frob_mul_left, b_frob_op] | rw [b_frob_mul_left, b_frob_op]
    | 1, 2 =>
      dsimp only [st3]
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      split_ifs <;> first | rw [b_frob_inv, b_frob_mul_right, b_frob_mul_right, b_frob_op] | rw [b_frob_mul_right, b_frob_mul_right, b_frob_op]
    | 2, 0 =>
      dsimp only [st3]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      split_ifs <;> first | rw [b_frob_inv, b_frob_mul_right, b_frob_mul_left, b_frob_op] | rw [b_frob_mul_right, b_frob_mul_left, b_frob_op]
    | 2, 1 =>
      dsimp only [st3]
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      split_ifs <;> first | rw [b_frob_inv, b_frob_mul_left, b_frob_op] | rw [b_frob_mul_left, b_frob_op]
  have hst3_dist_v (v v' : G3) (r : Fin 3) (w : Fin 3 → G3) :
      ‖su3Mat (st3 v' r w) - su3Mat (st3 v r w)‖ = ‖su3Mat v' - su3Mat v‖ := by
    fin_cases r <;> dsimp only [st3] <;> split_ifs
    · rw [b_frob_inv, b_frob_mul_left]
    · rw [b_frob_mul_left]
    · rw [b_frob_inv, b_frob_mul_right, b_frob_mul_left]
    · rw [b_frob_mul_right, b_frob_mul_left]
    · rw [b_frob_inv, b_frob_mul_right, b_frob_mul_right]
    · rw [b_frob_mul_right, b_frob_mul_right]
  let Qr (v : G3) (r : Fin 3) (h : (Fin 3 → G3) → ℝ) (w : Fin 3 → G3) : ℝ :=
    ∫ x : G3, h (Function.update w r x) ∂su3Haar.tilted (hloc v r w)
  let Q (v : G3) (h : (Fin 3 → G3) → ℝ) (w : Fin 3 → G3) : ℝ :=
    (1 / 3 : ℝ) * ∑ r : Fin 3, Qr v r h w
  have cQr (v : G3) (r : Fin 3) {h : (Fin 3 → G3) → ℝ} (ch : Continuous h) : Continuous (Qr v r h) := by
    have hrew : Qr v r h = fun w =>
        (∫ x, Real.exp (hloc v r w x) * h (Function.update w r x) ∂su3Haar) /
          (∫ x, Real.exp (hloc v r w x) ∂su3Haar) :=
      funext fun w => b_integral_tilted_eq (chloc v r w)
    rw [hrew]
    have hc_upd : Continuous (fun p : (Fin 3 → G3) × G3 => Function.update p.1 r p.2) :=
      continuous_pi fun s => by
        by_cases hs : s = r
        · subst hs; simpa using continuous_snd
        · simp_rw [Function.update_of_ne hs]; exact (continuous_apply s).comp continuous_fst
    have hc_hl : Continuous (Function.uncurry fun (w : Fin 3 → G3) (x : G3) => hloc v r w x) :=
      continuous_const.mul (Complex.continuous_re.comp
        (((su3Mat_continuous.comp continuous_snd).mul
          (continuous_const.add ((su3Mat_continuous.comp ((cst3 v r).comp continuous_fst)).const_smul w_int))).matrix_trace))
    have c1 : Continuous (fun w => ∫ x, Real.exp (hloc v r w x) * h (Function.update w r x) ∂su3Haar) := by
      have hunc : Continuous (Function.uncurry fun (w : Fin 3 → G3) (x : G3) =>
          Real.exp (hloc v r w x) * h (Function.update w r x)) :=
        (Real.continuous_exp.comp hc_hl).mul (ch.comp hc_upd)
      simpa only [MeasureTheory.setIntegral_univ] using continuous_parametric_integral_of_continuous hunc isCompact_univ
    have c2 : Continuous (fun w => ∫ x, Real.exp (hloc v r w x) ∂su3Haar) := by
      have hunc2 : Continuous (Function.uncurry fun (w : Fin 3 → G3) (x : G3) => Real.exp (hloc v r w x)) :=
        Real.continuous_exp.comp hc_hl
      simpa only [MeasureTheory.setIntegral_univ] using continuous_parametric_integral_of_continuous hunc2 isCompact_univ
    exact c1.div c2 fun w => (b_integral_exp_pos (chloc v r w)).ne'
  have hQr_stat (v : G3) (r : Fin 3) {h : (Fin 3 → G3) → ℝ} (ch : Continuous h) :
      ∫ w, Qr v r h w ∂piM v = ∫ w, h w ∂piM v := by
    let rest3 := { s : Fin 3 // s ≠ r }
    letI : Fintype { s : Fin 3 // s = r } := Subtype.fintype _
    letI : Fintype rest3 := Subtype.fintype _
    let split3 : (Fin 3 → G3) ≃ᵐ G3 × (rest3 → G3) :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 3 => G3) (· = r)).trans
        ((MeasurableEquiv.piUnique (fun _ : { s : Fin 3 // s = r } => G3)).prodCongr (MeasurableEquiv.refl _))
    have hmp : MeasurePreserving split3 su3Haar3 (su3Haar.prod (Measure.pi fun _ : rest3 => su3Haar)) :=
      ((measurePreserving_piUnique (fun _ : { s : Fin 3 // s = r } => su3Haar)).prod (MeasurePreserving.id _)).comp
        (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin 3 => su3Haar) (· = r))
    let merge3 (x : G3) (q : rest3 → G3) : Fin 3 → G3 := split3.symm (x, q)
    have hmerge3_r (x : G3) (q : rest3 → G3) : merge3 x q r = x :=
      congrArg Prod.fst (split3.apply_symm_apply (x, q))
    have hmerge3_ne (x : G3) (q : rest3 → G3) {s : Fin 3} (hs : s ≠ r) : merge3 x q s = q ⟨s, hs⟩ :=
      congrFun (congrArg Prod.snd (split3.apply_symm_apply (x, q))) ⟨s, hs⟩
    have hmerge_upd (x y : G3) (q : rest3 → G3) : Function.update (merge3 x q) r y = merge3 y q := by
      funext s; by_cases hs : s = r
      · subst hs; rw [Function.update_self, hmerge3_r]
      · rw [Function.update_of_ne hs, hmerge3_ne x q hs, hmerge3_ne y q hs]
    have hmerge_cont : Continuous (fun p : G3 × (rest3 → G3) => merge3 p.1 p.2) := by
      refine continuous_pi fun s => ?_
      by_cases hs : s = r
      · subst hs
        have heq : (fun p : G3 × (rest3 → G3) => merge3 p.1 p.2 s) = Prod.fst :=
          funext fun p => hmerge3_r p.1 p.2
        rw [heq]; exact continuous_fst
      · have heq : (fun p : G3 × (rest3 → G3) => merge3 p.1 p.2 s) = fun p => p.2 ⟨s, hs⟩ :=
          funext fun p => hmerge3_ne p.1 p.2 hs
        rw [heq]; exact (continuous_apply (⟨s, hs⟩ : rest3)).comp continuous_snd
    haveI : IsProbabilityMeasure (piM v) := hpiM_prob v
    dsimp only [piM]
    rw [b_integral_tilted_eq (cψ v), b_integral_tilted_eq (cψ v)]
    refine congrArg (· / _) ?_
    rw [← hmp.symm.integral_comp' (g := fun w => Real.exp (ψ v w) * Qr v r h w),
        ← hmp.symm.integral_comp' (g := fun w => Real.exp (ψ v w) * h w)]
    have hi1 : Integrable (fun p : G3 × (rest3 → G3) => Real.exp (ψ v (split3.symm p)) * Qr v r h (split3.symm p))
        (su3Haar.prod (Measure.pi fun _ : rest3 => su3Haar)) :=
      b_cont_int_of _ ((Real.continuous_exp.comp ((cψ v).comp hmerge_cont)).mul ((cQr v r ch).comp hmerge_cont))
    have hi2 : Integrable (fun p : G3 × (rest3 → G3) => Real.exp (ψ v (split3.symm p)) * h (split3.symm p))
        (su3Haar.prod (Measure.pi fun _ : rest3 => su3Haar)) :=
      b_cont_int_of _ ((Real.continuous_exp.comp ((cψ v).comp hmerge_cont)).mul (ch.comp hmerge_cont))
    rw [integral_prod_symm _ hi1, integral_prod_symm _ hi2]
    refine integral_congr_ae (.of_forall fun q => ?_)
    have hQr_eq (x : G3) : Qr v r h (merge3 x q) =
        (∫ y, Real.exp (ψ v (merge3 y q)) * h (merge3 y q) ∂su3Haar) /
          (∫ y, Real.exp (ψ v (merge3 y q)) ∂su3Haar) := by
      dsimp only [Qr]
      rw [b_integral_tilted_eq (chloc v r (merge3 x q))]
      let Cq : ℝ := Real.exp (∑ s : Fin 3, if s = r then (0 : ℝ) else
        (β / 3) * (su3Mat (merge3 x q s) * ∑ i : Fin 5, c5 s i • su3Mat (S5 s i)).trace.re)
      have hCq_pos : 0 < Cq := Real.exp_pos _
      have hrew_y (y : G3) : Real.exp (ψ v (merge3 y q)) = Cq * Real.exp (hloc v r (merge3 x q) y) := by
        rw [← hmerge_upd x y q, hψ_split v r (merge3 x q) y, Real.exp_add]
      simp_rw [hrew_y, mul_assoc, integral_const_mul, hmerge_upd]
      rw [mul_div_mul_left _ _ hCq_pos.ne']
    change (∫ x, Real.exp (ψ v (merge3 x q)) * Qr v r h (merge3 x q) ∂su3Haar) =
        ∫ x, Real.exp (ψ v (merge3 x q)) * h (merge3 x q) ∂su3Haar
    simp_rw [hQr_eq, integral_mul_const]
    have hZq_pos : 0 < ∫ y, Real.exp (ψ v (merge3 y q)) ∂su3Haar := by
      have c_mx : Continuous (fun y : G3 => merge3 y q) := continuous_pi fun s => by
        by_cases hs : s = r
        · subst hs; simp_rw [hmerge3_r]; exact continuous_id
        · simp_rw [hmerge3_ne _ _ hs]; exact continuous_const
      exact b_integral_exp_pos ((cψ v).comp c_mx)
    exact mul_div_cancel₀ _ hZq_pos.ne'
  have hQ_stat (v : G3) {h : (Fin 3 → G3) → ℝ} (ch : Continuous h) :
      ∫ w, Q v h w ∂piM v = ∫ w, h w ∂piM v := by
    haveI : IsProbabilityMeasure (piM v) := hpiM_prob v
    dsimp only [Q]
    rw [integral_const_mul, integral_finsetSum _ fun r _ => b_cont_int_of (piM v) (cQr v r ch)]
    simp_rw [hQr_stat v _ ch, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Single-step bounds for `Qr` using `su3_single_slot_w1_tight_bound` as a black box!
  let c6 : ℝ := blockDSC6 β
  have hc6_nn : 0 ≤ c6 := div_nonneg (su3RowW1Tight_pos hβ hβhalf).le (by norm_num)
  have hQr_diff_v {h : (Fin 3 → G3) → ℝ} {u : Fin 3 → ℝ} (hu : ∀ r, 0 ≤ u r)
      (hh : ∀ r w g, |h (Function.update w r g) - h w| ≤ u r * ‖su3Mat g - su3Mat (w r)‖)
      (r : Fin 3) (w : Fin 3 → G3) :
      |Qr v₂ r h w - Qr v₁ r h w| ≤ u r * c6 * ‖su3Mat v₂ - su3Mat v₁‖ := by
    dsimp only [Qr, hloc]
    have hbd := su3_single_slot_w1_tight_bound hβ hβhalf (c5 r) (hc5_nn r) w_int hw0
      (by linarith [hc5_sum r]) (S5 r) (st3 v₁ r w) (st3 v₂ r w) (hu r)
      (f := fun x => h (Function.update w r x)) (fun x y => by
        have := hh r (Function.update w r y) x
        simpa only [Function.update_idem, Function.update_self] using this)
    dsimp only at hbd
    rw [hst3_dist_v v₁ v₂ r w] at hbd
    have hle : u r * w_int * c6 * ‖su3Mat v₂ - su3Mat v₁‖ ≤ u r * c6 * ‖su3Mat v₂ - su3Mat v₁‖ := by
      have h1 : u r * w_int ≤ u r := by nlinarith [hu r, hw1]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hc6_nn) (norm_nonneg (su3Mat v₂ - su3Mat v₁))
      linarith
    exact hbd.trans hle
  have hQr_lip {h : (Fin 3 → G3) → ℝ} (ch : Continuous h) {u : Fin 3 → ℝ} (hu : ∀ r, 0 ≤ u r)
      (hh : ∀ r w g, |h (Function.update w r g) - h w| ≤ u r * ‖su3Mat g - su3Mat (w r)‖)
      (r s : Fin 3) (w : Fin 3 → G3) (g : G3) :
      |Qr v₁ r h (Function.update w s g) - Qr v₁ r h w| ≤
        (if s = r then 0 else u s + u r * c6) * ‖su3Mat g - su3Mat (w s)‖ := by
    by_cases hsr : s = r
    · subst hsr; rw [if_pos rfl, zero_mul]
      have hsame : Qr v₁ s h (Function.update w s g) = Qr v₁ s h w := by
        dsimp only [Qr, hloc]; simp only [Function.update_idem, hst3_indep]
      rw [hsame, sub_self, abs_zero]
    · rw [if_neg hsr]
      let μw := su3Haar.tilted (hloc v₁ r w)
      let μw' := su3Haar.tilted (hloc v₁ r (Function.update w s g))
      haveI : IsProbabilityMeasure μw := isProbabilityMeasure_tilted (b_cont_int (Real.continuous_exp.comp (chloc v₁ r w)))
      haveI : IsProbabilityMeasure μw' := isProbabilityMeasure_tilted (b_cont_int (Real.continuous_exp.comp (chloc v₁ r (Function.update w s g))))
      have htri' : |Qr v₁ r h (Function.update w s g) - Qr v₁ r h w| ≤
          |(∫ x, h (Function.update (Function.update w s g) r x) ∂μw') - (∫ x, h (Function.update w r x) ∂μw')| +
          |(∫ x, h (Function.update w r x) ∂μw') - (∫ x, h (Function.update w r x) ∂μw)| := abs_sub_le _ _ _
      have ha1 : |(∫ x, h (Function.update (Function.update w s g) r x) ∂μw') - (∫ x, h (Function.update w r x) ∂μw')| ≤
          u s * ‖su3Mat g - su3Mat (w s)‖ := by
        have hc_upd_w (w0 : Fin 3 → G3) : Continuous (fun x : G3 => Function.update w0 r x) :=
          continuous_pi fun t => by
            by_cases ht : t = r
            · subst ht; simp only [Function.update_self]; exact continuous_id
            · simp_rw [Function.update_of_ne ht]; exact continuous_const
        have hi_a1 : Integrable (fun x : G3 => h (Function.update (Function.update w s g) r x)) μw' :=
          b_cont_int_of μw' (ch.comp (hc_upd_w _))
        have hi_a2 : Integrable (fun x : G3 => h (Function.update w r x)) μw' :=
          b_cont_int_of μw' (ch.comp (hc_upd_w _))
        rw [← integral_sub hi_a1 hi_a2]
        calc |∫ x, (h (Function.update (Function.update w s g) r x) - h (Function.update w r x)) ∂μw'|
            ≤ ∫ x, |h (Function.update (Function.update w s g) r x) - h (Function.update w r x)| ∂μw' := abs_integral_le_integral_abs
          _ ≤ ∫ _x, u s * ‖su3Mat g - su3Mat (w s)‖ ∂μw' := integral_mono
                (b_cont_int_of μw' (((ch.comp (hc_upd_w _)).sub (ch.comp (hc_upd_w _))).abs)) (integrable_const _) fun x => by
                  rw [Function.update_comm hsr]
                  have := hh s (Function.update w r x) g
                  rwa [Function.update_of_ne hsr] at this
          _ = u s * ‖su3Mat g - su3Mat (w s)‖ := by rw [integral_const, probReal_univ, one_smul]
      have ha2 : |(∫ x, h (Function.update w r x) ∂μw') - (∫ x, h (Function.update w r x) ∂μw)| ≤
          u r * c6 * ‖su3Mat g - su3Mat (w s)‖ := by
        have hbd := su3_single_slot_w1_tight_bound hβ hβhalf (c5 r) (hc5_nn r) w_int hw0
          (by linarith [hc5_sum r]) (S5 r) (st3 v₁ r w) (st3 v₁ r (Function.update w s g)) (hu r)
          (f := fun x => h (Function.update w r x)) (fun x y => by
            have := hh r (Function.update w r y) x
            simpa only [Function.update_idem, Function.update_self] using this)
        dsimp only at hbd
        rw [hst3_dist_w v₁ r s hsr w g] at hbd
        have hle : u r * w_int * c6 * ‖su3Mat g - su3Mat (w s)‖ ≤ u r * c6 * ‖su3Mat g - su3Mat (w s)‖ := by
          have h1 : u r * w_int ≤ u r := by nlinarith [hu r, hw1]
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hc6_nn) (norm_nonneg (su3Mat g - su3Mat (w s)))
          linarith
        exact hbd.trans hle
      linarith
  -- Step 3: Iterate `Q v₁` on `F v₁` and telescope under `piM v₂`!
  let Qwt (u : Fin 3 → ℝ) (s : Fin 3) : ℝ :=
    (2 / 3 : ℝ) * u s + (1 / 3 : ℝ) * c6 * ∑ r : Fin 3, if r = s then (0 : ℝ) else u r
  have hQwt_nn {u : Fin 3 → ℝ} (hu : ∀ r, 0 ≤ u r) (s : Fin 3) : 0 ≤ Qwt u s := by
    dsimp only [Qwt]
    have hsum_nn : 0 ≤ ∑ r : Fin 3, if r = s then (0 : ℝ) else u r :=
      Finset.sum_nonneg fun r _ => by split_ifs; exact le_rfl; exact hu r
    nlinarith [hu s, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) hc6_nn) hsum_nn]
  let θ : ℝ := 1 - (1 / 3 : ℝ) * (1 - 2 * c6)
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  have hQwt_sum {u : Fin 3 → ℝ} : ∑ s : Fin 3, Qwt u s = θ * ∑ r : Fin 3, u r := by
    dsimp only [Qwt, θ]
    simp only [Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte]; ring
  have hQ_lip {h : (Fin 3 → G3) → ℝ} (ch : Continuous h) {u : Fin 3 → ℝ} (hu : ∀ r, 0 ≤ u r)
      (hh : ∀ r w g, |h (Function.update w r g) - h w| ≤ u r * ‖su3Mat g - su3Mat (w r)‖)
      (s : Fin 3) (w : Fin 3 → G3) (g : G3) :
      |Q v₁ h (Function.update w s g) - Q v₁ h w| ≤ Qwt u s * ‖su3Mat g - su3Mat (w s)‖ := by
    dsimp only [Q]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    calc (1 / 3 : ℝ) * |∑ r : Fin 3, (Qr v₁ r h (Function.update w s g) - Qr v₁ r h w)|
        ≤ (1 / 3 : ℝ) * ∑ r : Fin 3, |Qr v₁ r h (Function.update w s g) - Qr v₁ r h w| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ (1 / 3 : ℝ) * ∑ r : Fin 3, (if s = r then (0 : ℝ) else u s + u r * c6) * ‖su3Mat g - su3Mat (w s)‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hQr_lip ch hu hh r s w g) (by norm_num)
      _ = Qwt u s * ‖su3Mat g - su3Mat (w s)‖ := by
            rw [← Finset.sum_mul, ← mul_assoc]; congr 1
            dsimp only [Qwt]; fin_cases s <;> simp [Fin.sum_univ_three] <;> ring
  let f_it (n : ℕ) : (Fin 3 → G3) → ℝ := (Q v₁)^[n] (F v₁)
  let u_it (n : ℕ) : Fin 3 → ℝ := Qwt^[n] u3
  have hit_props (n : ℕ) :
      Continuous (f_it n) ∧ (∀ r, 0 ≤ u_it n r) ∧
      (∀ r w g, |f_it n (Function.update w r g) - f_it n w| ≤ u_it n r * ‖su3Mat g - su3Mat (w r)‖) ∧
      (∑ r : Fin 3, u_it n r) = θ ^ n * ∑ r : Fin 3, u3 r := by
    induction n with
    | zero => exact ⟨cF v₁, hu3, hLip_w v₁, by simp [u_it]⟩
    | succ n ih =>
      obtain ⟨cfn, hun, hlipn, hsumn⟩ := ih
      rw [show f_it (n + 1) = Q v₁ (f_it n) from Function.iterate_succ_apply' ..,
          show u_it (n + 1) = Qwt (u_it n) from Function.iterate_succ_apply' ..]
      refine ⟨continuous_const.mul (continuous_finsetSum _ fun r _ => cQr v₁ r cfn),
        hQwt_nn hun, hQ_lip cfn hun hlipn, ?_⟩
      rw [hQwt_sum, hsumn, pow_succ']; ring
  have hmean_f (n : ℕ) : ∫ w, f_it n w ∂piM v₁ = ∫ w, F v₁ w ∂piM v₁ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show f_it (n + 1) = Q v₁ (f_it n) from Function.iterate_succ_apply' ..,
          hQ_stat v₁ (hit_props n).1, ih]
  have hstep_tel (n : ℕ) :
      |(∫ w, f_it n w ∂piM v₂) - (∫ w, f_it (n + 1) w ∂piM v₂)| ≤
        ((1 / 3 : ℝ) * c6 * (θ ^ n * ∑ r : Fin 3, u3 r)) * ‖su3Mat v₂ - su3Mat v₁‖ := by
    obtain ⟨cfn, hun, hlipn, hsumn⟩ := hit_props n
    rw [show f_it (n + 1) = Q v₁ (f_it n) from Function.iterate_succ_apply' ..]
    rw [← hQ_stat v₂ cfn]
    have hiQ2 : Integrable (fun w => Q v₂ (f_it n) w) (piM v₂) :=
      b_cont_int_of (piM v₂) (continuous_const.mul (continuous_finsetSum _ fun r _ => cQr v₂ r cfn))
    have hiQ1 : Integrable (fun w => Q v₁ (f_it n) w) (piM v₂) :=
      b_cont_int_of (piM v₂) (continuous_const.mul (continuous_finsetSum _ fun r _ => cQr v₁ r cfn))
    rw [← integral_sub hiQ2 hiQ1]
    calc |∫ w, (Q v₂ (f_it n) w - Q v₁ (f_it n) w) ∂piM v₂|
        ≤ ∫ w, |Q v₂ (f_it n) w - Q v₁ (f_it n) w| ∂piM v₂ := abs_integral_le_integral_abs
      _ ≤ ∫ _w, ((1 / 3 : ℝ) * c6 * (θ ^ n * ∑ r : Fin 3, u3 r)) * ‖su3Mat v₂ - su3Mat v₁‖ ∂piM v₂ := by
            refine integral_mono (b_cont_int_of (piM v₂) (((continuous_const.mul (continuous_finsetSum _ fun r _ => cQr v₂ r cfn)).sub
              (continuous_const.mul (continuous_finsetSum _ fun r _ => cQr v₁ r cfn))).abs))
              (integrable_const _) fun w => ?_
            dsimp only [Q]
            rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
            calc (1 / 3 : ℝ) * |∑ r : Fin 3, (Qr v₂ r (f_it n) w - Qr v₁ r (f_it n) w)|
                ≤ (1 / 3 : ℝ) * ∑ r : Fin 3, (u_it n r * c6 * ‖su3Mat v₂ - su3Mat v₁‖) :=
                    mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                      (Finset.sum_le_sum fun r _ => hQr_diff_v hun hlipn r w)) (by norm_num)
              _ = ((1 / 3 : ℝ) * c6 * (∑ r : Fin 3, u_it n r)) * ‖su3Mat v₂ - su3Mat v₁‖ := by
                    rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
              _ = ((1 / 3 : ℝ) * c6 * (θ ^ n * ∑ r : Fin 3, u3 r)) * ‖su3Mat v₂ - su3Mat v₁‖ := by rw [hsumn]
      _ = ((1 / 3 : ℝ) * c6 * (θ ^ n * ∑ r : Fin 3, u3 r)) * ‖su3Mat v₂ - su3Mat v₁‖ := by
            rw [integral_const, probReal_univ, one_smul]
  have htel_n (n : ℕ) :
      |(∫ w, F v₁ w ∂piM v₂) - (∫ w, f_it n w ∂piM v₂)| ≤
        (c6 / (1 - 2 * c6)) * (∑ r : Fin 3, u3 r) * ‖su3Mat v₂ - su3Mat v₁‖ := by
    have hsum_tel : (∫ w, F v₁ w ∂piM v₂) - (∫ w, f_it n w ∂piM v₂) =
        ∑ j ∈ Finset.range n, ((∫ w, f_it j w ∂piM v₂) - (∫ w, f_it (j + 1) w ∂piM v₂)) := by
      induction n with
      | zero => simp [f_it]
      | succ n ih => rw [Finset.sum_range_succ, ← ih]; ring
    rw [hsum_tel]
    have hgeom : ∑ j ∈ Finset.range n, θ ^ j ≤ 1 / (1 - θ) := by
      rw [geom_sum_eq hθ1.ne]
      have h1 : 1 - θ ^ n ≤ 1 := by linarith [pow_nonneg hθ0 n]
      have hpos : 0 < 1 - θ := sub_pos.mpr hθ1
      rw [show (θ ^ n - 1) / (θ - 1) = (1 - θ ^ n) / (1 - θ) by field_simp [(sub_ne_zero.mpr hθ1.ne), hpos.ne']; ring]
      exact div_le_div_of_nonneg_right h1 hpos.le
    calc |∑ j ∈ Finset.range n, ((∫ w, f_it j w ∂piM v₂) - (∫ w, f_it (j + 1) w ∂piM v₂))|
        ≤ ∑ j ∈ Finset.range n, (((1 / 3 : ℝ) * c6 * (θ ^ j * ∑ r : Fin 3, u3 r)) * ‖su3Mat v₂ - su3Mat v₁‖) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hstep_tel j)
      _ = (∑ j ∈ Finset.range n, θ ^ j) * (((1 / 3 : ℝ) * c6 * ∑ r : Fin 3, u3 r) * ‖su3Mat v₂ - su3Mat v₁‖) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (1 / (1 - θ)) * (((1 / 3 : ℝ) * c6 * ∑ r : Fin 3, u3 r) * ‖su3Mat v₂ - su3Mat v₁‖) :=
            mul_le_mul_of_nonneg_right hgeom (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc6_nn)
              (Finset.sum_nonneg fun r _ => hu3 r)) (norm_nonneg _))
      _ = (c6 / (1 - 2 * c6)) * (∑ r : Fin 3, u3 r) * ‖su3Mat v₂ - su3Mat v₁‖ := by
            have h1θ : 1 - θ = (1 / 3 : ℝ) * (1 - 2 * c6) := by dsimp [θ]; ring
            rw [h1θ]; field_simp [(sub_pos.mpr hc6_lt).ne']
  -- Oscillation of `f_it n` vanishes as `n → ∞`, so `∫ f_it n ∂piM v₂ → ∫ F v₁ ∂piM v₁`!
  have hosc (n : ℕ) (w w' : Fin 3 → G3) : |f_it n w - f_it n w'| ≤ 3 * (θ ^ n * ∑ r : Fin 3, u3 r) := by
    obtain ⟨_, hun, hlipn, hsumn⟩ := hit_props n
    let w1 := Function.update w' 0 (w 0)
    let w2 := Function.update w1 1 (w 1)
    have hw3 : Function.update w2 2 (w 2) = w := by
      funext r
      match r with
      | 0 => simp [w2, w1]
      | 1 => simp [w2, w1]
      | 2 => simp [w2, w1]
    have h0 : |f_it n w1 - f_it n w'| ≤ 3 * u_it n 0 :=
      (hlipn 0 w' (w 0)).trans (by nlinarith [su3_frobenius_diam_le_three (w 0) (w' 0), hun 0])
    have h1 : |f_it n w2 - f_it n w1| ≤ 3 * u_it n 1 :=
      (hlipn 1 w1 (w 1)).trans (by nlinarith [su3_frobenius_diam_le_three (w 1) (w1 1), hun 1])
    have h2 : |f_it n w - f_it n w2| ≤ 3 * u_it n 2 := by
      rw [← hw3]
      exact (hlipn 2 w2 (w 2)).trans (by nlinarith [su3_frobenius_diam_le_three (w 2) (w2 2), hun 2])
    have htri3 : |f_it n w - f_it n w'| ≤ |f_it n w - f_it n w2| + |f_it n w2 - f_it n w1| + |f_it n w1 - f_it n w'| := by
      linarith [abs_sub_le (f_it n w) (f_it n w2) (f_it n w'), abs_sub_le (f_it n w2) (f_it n w1) (f_it n w')]
    rw [← hsumn, Fin.sum_univ_three]; linarith
  have hlim_diff (n : ℕ) : |(∫ w, f_it n w ∂piM v₂) - (∫ w, F v₁ w ∂piM v₁)| ≤ 3 * (θ ^ n * ∑ r : Fin 3, u3 r) := by
    rw [← hmean_f n]
    have hsub : (∫ w, f_it n w ∂piM v₂) - (∫ w', f_it n w' ∂piM v₁) =
        ∫ w, (f_it n w - ∫ w', f_it n w' ∂piM v₁) ∂piM v₂ := by
      rw [integral_sub (b_cont_int_of (piM v₂) (hit_props n).1) (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [hsub]
    calc |∫ w, (f_it n w - ∫ w', f_it n w' ∂piM v₁) ∂piM v₂|
        ≤ ∫ w, |f_it n w - ∫ w', f_it n w' ∂piM v₁| ∂piM v₂ := abs_integral_le_integral_abs
      _ ≤ ∫ _w, 3 * (θ ^ n * ∑ r : Fin 3, u3 r) ∂piM v₂ := by
            refine integral_mono (b_cont_int_of (piM v₂) ((hit_props n).1.sub continuous_const).abs) (integrable_const _) fun w => ?_
            have hsub2 : f_it n w - ∫ w', f_it n w' ∂piM v₁ = ∫ w', (f_it n w - f_it n w') ∂piM v₁ := by
              rw [integral_sub (integrable_const _) (b_cont_int_of (piM v₁) (hit_props n).1), integral_const, probReal_univ, one_smul]
            rw [hsub2]
            calc |∫ w', (f_it n w - f_it n w') ∂piM v₁|
                ≤ ∫ w', |f_it n w - f_it n w'| ∂piM v₁ := abs_integral_le_integral_abs
              _ ≤ ∫ _w', 3 * (θ ^ n * ∑ r : Fin 3, u3 r) ∂piM v₁ := integral_mono
                    (b_cont_int_of (piM v₁) (continuous_const.sub (hit_props n).1).abs) (integrable_const _) fun w' => hosc n w w'
              _ = 3 * (θ ^ n * ∑ r : Fin 3, u3 r) := by rw [integral_const, probReal_univ, one_smul]
      _ = 3 * (θ ^ n * ∑ r : Fin 3, u3 r) := by rw [integral_const, probReal_univ, one_smul]
  have hpart2 : |(∫ w, F v₁ w ∂piM v₂) - (∫ w, F v₁ w ∂piM v₁)| ≤
      (c6 / (1 - 2 * c6)) * (∑ r : Fin 3, u3 r) * ‖su3Mat v₂ - su3Mat v₁‖ := by
    have hstep (n : ℕ) : |(∫ w, F v₁ w ∂piM v₂) - (∫ w, F v₁ w ∂piM v₁)| ≤
        (c6 / (1 - 2 * c6)) * (∑ r : Fin 3, u3 r) * ‖su3Mat v₂ - su3Mat v₁‖ + 3 * (θ ^ n * ∑ r : Fin 3, u3 r) := by
      linarith [abs_sub_le (∫ w, F v₁ w ∂piM v₂) (∫ w, f_it n w ∂piM v₂) (∫ w, F v₁ w ∂piM v₁), htel_n n, hlim_diff n]
    have hten : Tendsto (fun n : ℕ =>
        (c6 / (1 - 2 * c6)) * (∑ r : Fin 3, u3 r) * ‖su3Mat v₂ - su3Mat v₁‖ + 3 * (θ ^ n * ∑ r : Fin 3, u3 r))
        atTop (𝓝 ((c6 / (1 - 2 * c6)) * (∑ r : Fin 3, u3 r) * ‖su3Mat v₂ - su3Mat v₁‖)) := by
      have h0 : Tendsto (fun n : ℕ => 3 * (θ ^ n * ∑ r : Fin 3, u3 r)) atTop (𝓝 0) := by
        simpa only [zero_mul, mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const (∑ r : Fin 3, u3 r)).const_mul 3
      simpa only [add_zero] using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hten hstep
  linarith

/-! ### 4.4 Exact Tower-Property True-Joint 4-Edge Plaquette Flip Bound (`su3_block_ds_plaq_flip_diff`) -/

/-- The 5 non-internal staple slots around edge `plaqEdge p m` (`Fin 5`, dropping the zero-weight
internal spatial face slot of `p` so total weight is `≤ 5` and plugs directly into
`su3_single_slot_w1_tight_bound`). -/
private def bDropIntSlot (q_int : Fin 2 × Bool) : Fin 5 → Fin 6 :=
  (bSlotOfQ q_int).succAbove

private lemma bDropIntSlot_ne (q_int : Fin 2 × Bool) (i : Fin 5) :
    bDropIntSlot q_int i ≠ bSlotOfQ q_int :=
  Fin.succAbove_ne (bSlotOfQ q_int) i

private lemma bDropIntSlot_injective (q_int : Fin 2 × Bool) :
    Function.Injective (bDropIntSlot q_int) :=
  Fin.succAbove_right_injective

private def plaqExtWeight5 {L : ℕ+} {N : ℕ} (p : CylPlaq L N) (m : Fin 4) (i : Fin 5) : ℝ :=
  plaqExtWeight6 p m (bDropIntSlot (plaqIntSlot p.2.2 m) i)

private def plaqExtStaple5 {L : ℕ+} {N : ℕ} (U : CylConfig L N) (p : CylPlaq L N) (m : Fin 4) (i : Fin 5) : G3 :=
  plaqExtStaple6 U p m (bDropIntSlot (plaqIntSlot p.2.2 m) i)

private lemma plaqExtWeight5_nonneg {L : ℕ+} {N : ℕ} (p : CylPlaq L N) (m : Fin 4) (i : Fin 5) :
    0 ≤ plaqExtWeight5 p m i := plaqExtWeight6_nonneg p m _

private lemma plaqExtWeight6_at_int {L : ℕ+} {N : ℕ} (p : CylPlaq L N) (m : Fin 4) :
    plaqExtWeight6 p m (bSlotOfQ (plaqIntSlot p.2.2 m)) = 0 := by
  rcases h : plaqIntSlot p.2.2 m with ⟨a, b⟩
  fin_cases a <;> cases b <;> simp [plaqExtWeight6, bSlotOfQ, h]

private lemma plaqExtWeight5_sum_eq {L : ℕ+} {N : ℕ} (p : CylPlaq L N) (m : Fin 4) :
    (∑ i : Fin 5, plaqExtWeight5 p m i) = ∑ j : Fin 6, plaqExtWeight6 p m j := by
  unfold plaqExtWeight5 bDropIntSlot
  rw [Fin.sum_univ_succAbove (fun j : Fin 6 => plaqExtWeight6 p m j) (bSlotOfQ (plaqIntSlot p.2.2 m)),
    plaqExtWeight6_at_int, zero_add]

private lemma plaqExtWeight5_sum_le_five {L : ℕ+} {N : ℕ} (p : CylPlaq L N) (m : Fin 4) :
    (∑ i : Fin 5, plaqExtWeight5 p m i) ≤ 5 := by
  rw [plaqExtWeight5_sum_eq]; exact plaqExtWeight6_sum_le_five p m

private lemma plaqExtField_eq_fin5 {L : ℕ+} {N : ℕ} (β : ℝ) (U : CylConfig L N)
    (p : CylPlaq L N) (m : Fin 4) (vm : G3) :
    plaqExtField β U p m vm =
      (β / 3) * (su3Mat vm * ∑ i : Fin 5, plaqExtWeight5 p m i • su3Mat (plaqExtStaple5 U p m i)).trace.re := by
  unfold plaqExtField plaqExtWeight5 plaqExtStaple5 bDropIntSlot
  congr 4
  rw [Fin.sum_univ_succAbove (fun j : Fin 6 => plaqExtWeight6 p m j • su3Mat (plaqExtStaple6 U p m j))
    (bSlotOfQ (plaqIntSlot p.2.2 m)), plaqExtWeight6_at_int, zero_smul, zero_add]

/-- Helper: constant-shift invariance of `Measure.tilted` on a finite-measure space. -/
private lemma b_tilted_add_const {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (_cf : Continuous f) (c : ℝ) :
    μ.tilted (fun x => f x + c) = μ.tilted f := by
  unfold Measure.tilted
  have hrew : (fun x => Real.exp (f x + c)) = fun x => Real.exp c * Real.exp (f x) :=
    funext fun x => by rw [Real.exp_add, mul_comm]
  rw [hrew, integral_const_mul]
  congr 1; funext x; apply congrArg ENNReal.ofReal
  dsimp only; rw [Real.exp_add, mul_comm (Real.exp (f x))]
  exact mul_div_mul_left _ _ (Real.exp_pos c).ne'

/-- Exact Fubini tower-property identity on `G3 × (Fin 3 → G3)`:
integrating `F(v, w)` under `tilted(h(v) + ψ(v, w))` equals integrating the conditional expectation
`H̃(v) = ∫ F(v, w) ∂tilted(ψ(v, ·))` under the exact marginal `tilted(h(v) + log Z₃(v))`! -/
private lemma b_tower_tilted_eq
    {h : G3 → ℝ} (ch : Continuous h)
    {ψ : G3 → (Fin 3 → G3) → ℝ} (cψ : Continuous (Function.uncurry ψ))
    {F : G3 → (Fin 3 → G3) → ℝ} (cF : Continuous (Function.uncurry F)) :
    (∫ q : G3 × (Fin 3 → G3), F q.1 q.2 ∂(su3Haar.prod su3Haar3).tilted (fun q => h q.1 + ψ q.1 q.2)) =
      ∫ v : G3, (∫ w : Fin 3 → G3, F v w ∂su3Haar3.tilted (ψ v))
        ∂su3Haar.tilted (fun v => h v + Real.log (∫ w, Real.exp (ψ v w) ∂su3Haar3)) := by
  let Z3 (v : G3) : ℝ := ∫ w : Fin 3 → G3, Real.exp (ψ v w) ∂su3Haar3
  have cψ_v (v : G3) : Continuous (ψ v) := cψ.comp (continuous_const.prodMk continuous_id)
  have hZ3_pos (v : G3) : 0 < Z3 v := b_integral_exp_pos (cψ_v v)
  have cZ3 : Continuous Z3 := by
    have hcexp : Continuous (Function.uncurry fun (v : G3) (w : Fin 3 → G3) => Real.exp (ψ v w)) :=
      Real.continuous_exp.comp cψ
    simpa only [MeasureTheory.setIntegral_univ] using
      continuous_parametric_integral_of_continuous hcexp isCompact_univ
  have ch_log : Continuous (fun v : G3 => h v + Real.log (Z3 v)) :=
    ch.add (cZ3.log fun v => (hZ3_pos v).ne')
  have ch_prod : Continuous (fun q : G3 × (Fin 3 → G3) => h q.1 + ψ q.1 q.2) :=
    (ch.comp continuous_fst).add cψ
  rw [b_integral_tilted_eq ch_prod, b_integral_tilted_eq ch_log]
  have hexp_log (v : G3) : Real.exp (h v + Real.log (Z3 v)) = Real.exp (h v) * Z3 v := by
    rw [Real.exp_add, Real.exp_log (hZ3_pos v)]
  have hnum : (∫ q : G3 × (Fin 3 → G3), Real.exp (h q.1 + ψ q.1 q.2) * F q.1 q.2 ∂(su3Haar.prod su3Haar3)) =
      ∫ v : G3, Real.exp (h v + Real.log (Z3 v)) * (∫ w, F v w ∂su3Haar3.tilted (ψ v)) ∂su3Haar := by
    have hi_num : Integrable (fun q : G3 × (Fin 3 → G3) => Real.exp (h q.1 + ψ q.1 q.2) * F q.1 q.2) (su3Haar.prod su3Haar3) :=
      b_cont_int_of (su3Haar.prod su3Haar3) ((Real.continuous_exp.comp ch_prod).mul cF)
    rw [integral_prod _ hi_num]
    refine integral_congr_ae (.of_forall fun v => ?_)
    dsimp only; rw [hexp_log v, b_integral_tilted_eq (cψ_v v)]
    have hpt (w : Fin 3 → G3) : Real.exp (h v + ψ v w) * F v w =
        Real.exp (h v) * (Real.exp (ψ v w) * F v w) := by rw [Real.exp_add]; ring
    simp_rw [hpt, integral_const_mul]
    rw [mul_assoc, mul_div_cancel₀ _ (hZ3_pos v).ne']
  have hden : (∫ q : G3 × (Fin 3 → G3), Real.exp (h q.1 + ψ q.1 q.2) ∂(su3Haar.prod su3Haar3)) =
      ∫ v : G3, Real.exp (h v + Real.log (Z3 v)) ∂su3Haar := by
    have hi_den : Integrable (fun q : G3 × (Fin 3 → G3) => Real.exp (h q.1 + ψ q.1 q.2)) (su3Haar.prod su3Haar3) :=
      b_cont_int_of (su3Haar.prod su3Haar3) (Real.continuous_exp.comp ch_prod)
    rw [integral_prod _ hi_den]
    refine integral_congr_ae (.of_forall fun v => ?_)
    dsimp only; rw [hexp_log v]
    have hpt (w : Fin 3 → G3) : Real.exp (h v + ψ v w) = Real.exp (h v) * Real.exp (ψ v w) := Real.exp_add _ _
    simp_rw [hpt, integral_const_mul]; rfl
  rw [hnum, hden]

/-- Exact Fubini evaluation of a 3-edge integral on `su3Haar3` into iterated integrals on `su3Haar`. -/
private lemma b_integral_haar3_eq_iter {g : (Fin 3 → G3) → ℝ} (cg : Continuous g) :
    (∫ w : Fin 3 → G3, g w ∂su3Haar3) =
      ∫ u0 : G3, ∫ u1 : G3, ∫ u2 : G3, g ![u0, u1, u2] ∂su3Haar ∂su3Haar ∂su3Haar := by
  let rest0 := { r : Fin 3 // r ≠ 0 }
  letI : Fintype { r : Fin 3 // r = 0 } := Subtype.fintype _
  letI : Fintype rest0 := Subtype.fintype _
  let e12 : Fin 2 ≃ rest0 :=
    { toFun := fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
      invFun := fun r => if r.1 = 1 then 0 else 1
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨r, hr⟩ => by fin_cases r <;> first | contradiction | rfl }
  let split0 : (Fin 3 → G3) ≃ᵐ G3 × (Fin 2 → G3) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 3 => G3) (· = 0)).trans
      ((MeasurableEquiv.piUnique (fun _ : { r : Fin 3 // r = 0 } => G3)).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ => G3) e12).symm)
  have hmp0 : MeasurePreserving split0 su3Haar3 (su3Haar.prod (Measure.pi fun _ : Fin 2 => su3Haar)) :=
    ((measurePreserving_piUnique (fun _ : { r : Fin 3 // r = 0 } => su3Haar)).prod
      (measurePreserving_piCongrLeft (fun _ : rest0 => su3Haar) e12).symm).comp
        (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin 3 => su3Haar) (· = 0))
  letI : Unique { i : Fin 2 // i ≠ 0 } :=
    { default := ⟨1, by decide⟩, uniq := fun ⟨i, hi⟩ => by fin_cases i; exact absurd rfl hi; rfl }
  letI : Fintype { i : Fin 2 // i = 0 } := Subtype.fintype _
  letI : Fintype { i : Fin 2 // i ≠ 0 } := Subtype.fintype _
  let split1 : (Fin 2 → G3) ≃ᵐ G3 × G3 :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 2 => G3) (· = 0)).trans
      ((MeasurableEquiv.piUnique (fun _ : { i : Fin 2 // i = 0 } => G3)).prodCongr
        (MeasurableEquiv.piUnique (fun _ : { i : Fin 2 // i ≠ 0 } => G3)))
  have hmp1 : MeasurePreserving split1 (Measure.pi fun _ : Fin 2 => su3Haar) (su3Haar.prod su3Haar) :=
    ((measurePreserving_piUnique (fun _ : { i : Fin 2 // i = 0 } => su3Haar)).prod
      (measurePreserving_piUnique (fun _ : { i : Fin 2 // i ≠ 0 } => su3Haar))).comp
        (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin 2 => su3Haar) (· = 0))
  let splitAll : (Fin 3 → G3) ≃ᵐ G3 × (G3 × G3) := split0.trans ((MeasurableEquiv.refl _).prodCongr split1)
  have hmpAll : MeasurePreserving splitAll su3Haar3 (su3Haar.prod (su3Haar.prod su3Haar)) :=
    ((MeasurePreserving.id _).prod hmp1).comp hmp0
  have hsymm_eq (u0 u1 u2 : G3) : splitAll.symm (u0, (u1, u2)) = ![u0, u1, u2] := by
    have h0 : splitAll.symm (u0, (u1, u2)) 0 = u0 := congrArg Prod.fst (splitAll.apply_symm_apply (u0, (u1, u2)))
    have h1 : splitAll.symm (u0, (u1, u2)) 1 = u1 := congrArg (fun p => p.2.1) (splitAll.apply_symm_apply (u0, (u1, u2)))
    have h2 : splitAll.symm (u0, (u1, u2)) 2 = u2 := congrArg (fun p => p.2.2) (splitAll.apply_symm_apply (u0, (u1, u2)))
    funext r
    match r with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
  have c_vec : Continuous (fun p : G3 × G3 × G3 => ![p.1, p.2.1, p.2.2]) :=
    continuous_pi fun r => by fin_cases r; exact continuous_fst; exact continuous_fst.comp continuous_snd; exact continuous_snd.comp continuous_snd
  rw [← hmpAll.symm.integral_comp' (g := g)]
  have hrew : (fun p : G3 × G3 × G3 => g (splitAll.symm p)) = fun p => g ![p.1, p.2.1, p.2.2] :=
    funext fun ⟨u0, u1, u2⟩ => congrArg g (hsymm_eq u0 u1 u2)
  rw [hrew]
  have hi_h3 : Integrable (fun p : G3 × G3 × G3 => g ![p.1, p.2.1, p.2.2]) (su3Haar.prod (su3Haar.prod su3Haar)) :=
    b_cont_int_of (su3Haar.prod (su3Haar.prod su3Haar)) (cg.comp c_vec)
  rw [integral_prod _ hi_h3]
  refine integral_congr_ae (.of_forall fun u0 => ?_)
  have c_vec2 : Continuous (fun p : G3 × G3 => ![u0, p.1, p.2]) :=
    continuous_pi fun r => by fin_cases r; exact continuous_const; exact continuous_fst; exact continuous_snd
  have hi_h2 : Integrable (fun p : G3 × G3 => g ![u0, p.1, p.2]) (su3Haar.prod su3Haar) :=
    b_cont_int_of (su3Haar.prod su3Haar) (cg.comp c_vec2)
  exact integral_prod _ hi_h2

/-- Exact true-joint 4-edge spatial-plaquette influence weight `cylPlaqInfluence L N β p m a`!
Notice:
- `cylPlaqInfluence L N β p m (plaqEdge p m') = 0` for ALL `m, m' : Fin 4` (`hL : 2 < L.val`)!
- `∑ a : CylEdge L N, cylPlaqInfluence L N β p m a ≤ blockDSPlaqAlpha β < 1` for EVERY `p, m`! -/
def cylPlaqInfluence (L : ℕ+) (N : ℕ) (β : ℝ) (p : CylPlaq L N) (m : Fin 4) (a : CylEdge L N) : ℝ :=
  blockDSCMarg β * (plaqExtWeight p m a +
    (blockDSC6 β / (1 - 2 * blockDSC6 β)) * ∑ k : Fin 4, if k = m then 0 else plaqExtWeight p k a)

lemma cylPlaqInfluence_nonneg {L : ℕ+} {N : ℕ} {β : ℝ}
    (hβ : 0 < β) (hβhalf : β ≤ 1 / 2) (heps : blockDSEps3 β < 1) (hc6 : 2 * blockDSC6 β < 1)
    (p : CylPlaq L N) (m : Fin 4) (a : CylEdge L N) :
    0 ≤ cylPlaqInfluence L N β p m a := by
  unfold cylPlaqInfluence
  have hcm : 0 ≤ blockDSCMarg β := by
    unfold blockDSCMarg blockDSC5 blockDSSDDelta
    have := (su3RowW1Tight_pos (show 0 < (5 / 6 : ℝ) * β by positivity) (by linarith)).le
    have := blockDSEps3_nonneg hβ; have := sub_pos.mpr heps; positivity
  have hc6_nn : 0 ≤ blockDSC6 β := div_nonneg (su3RowW1Tight_pos hβ hβhalf).le (by norm_num)
  have hsum : 0 ≤ ∑ k : Fin 4, if k = m then (0 : ℝ) else plaqExtWeight p k a :=
    Finset.sum_nonneg fun k _ => by split_ifs; exact le_rfl; exact plaqExtWeight_nonneg p k a
  exact mul_nonneg hcm (add_nonneg (plaqExtWeight_nonneg p m a)
    (mul_nonneg (div_nonneg hc6_nn (sub_pos.mpr hc6).le) hsum))

lemma cylPlaqInfluence_row_le {L : ℕ+} {N : ℕ} {β : ℝ}
    (hβ : 0 < β) (hβhalf : β ≤ 1 / 2) (heps : blockDSEps3 β < 1) (hc6 : 2 * blockDSC6 β < 1)
    (p : CylPlaq L N) (m : Fin 4) :
    (∑ a : CylEdge L N, cylPlaqInfluence L N β p m a) ≤ blockDSPlaqAlpha β := by
  unfold cylPlaqInfluence blockDSPlaqAlpha
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have hcm : 0 ≤ blockDSCMarg β := by
    unfold blockDSCMarg blockDSC5 blockDSSDDelta
    have := (su3RowW1Tight_pos (show 0 < (5 / 6 : ℝ) * β by positivity) (by linarith)).le
    have := blockDSEps3_nonneg hβ; have := sub_pos.mpr heps; positivity
  have hc6_nn : 0 ≤ blockDSC6 β := div_nonneg (su3RowW1Tight_pos hβ hβhalf).le (by norm_num)
  have hmain : (∑ a : CylEdge L N, plaqExtWeight p m a) ≤ 11 := plaqExtWeight_row_le_eleven p m
  have hother : (∑ k : Fin 4, ∑ a : CylEdge L N, if k = m then (0 : ℝ) else plaqExtWeight p k a) ≤ 33 := by
    have hterm (k : Fin 4) : (∑ a : CylEdge L N, if k = m then (0 : ℝ) else plaqExtWeight p k a) ≤
        if k = m then 0 else 11 := by
      by_cases hk : k = m
      · simp [hk]
      · simp only [if_neg hk]; exact plaqExtWeight_row_le_eleven p k
    calc _ ≤ ∑ k : Fin 4, if k = m then (0 : ℝ) else (11 : ℝ) := Finset.sum_le_sum fun k _ => hterm k
      _ = 33 := by fin_cases m <;> simp [Fin.sum_univ_four] <;> norm_num
  have hbr : (∑ a : CylEdge L N, plaqExtWeight p m a) +
      (blockDSC6 β / (1 - 2 * blockDSC6 β)) * ∑ k : Fin 4, ∑ a : CylEdge L N,
        (if k = m then (0 : ℝ) else plaqExtWeight p k a) ≤
      11 * (1 + 3 * blockDSC6 β / (1 - 2 * blockDSC6 β)) := by
    have hmul := mul_le_mul_of_nonneg_left hother (div_nonneg hc6_nn (sub_pos.mpr hc6).le)
    linarith [show (11 : ℝ) + (blockDSC6 β / (1 - 2 * blockDSC6 β)) * 33 =
      11 * (1 + 3 * blockDSC6 β / (1 - 2 * blockDSC6 β)) by ring]
  have := mul_le_mul_of_nonneg_left hbr hcm
  linarith

lemma cylPlaqInfluence_eq_zero_of_mem {L : ℕ+} (hL : 2 < L.val) {N : ℕ} (β : ℝ)
    (p : CylPlaq L N) (m m' : Fin 4) :
    cylPlaqInfluence L N β p m (plaqEdge p m') = 0 := by
  unfold cylPlaqInfluence
  simp [plaqExtWeight_eq_zero_of_mem hL]

lemma cylPlaqInfluence_step_time {L : ℕ+} {N : ℕ} {β : ℝ}
    {p : CylPlaq L N} {m : Fin 4} {a : CylEdge L N}
    (hpos : 0 < cylPlaqInfluence L N β p m a) :
    Int.natAbs ((p.1.val : ℤ) - (a.1.val : ℤ)) ≤ 1 := by
  by_contra hgt
  have hzero (k : Fin 4) : plaqExtWeight p k a = 0 := by
    by_contra hne
    have hp : 0 < plaqExtWeight p k a := lt_of_le_of_ne (plaqExtWeight_nonneg p k a) (Ne.symm hne)
    exact hgt (plaqExtWeight_step_time hp)
  have hz : cylPlaqInfluence L N β p m a = 0 := by unfold cylPlaqInfluence; simp [hzero]
  linarith

private lemma b_spStaple_diff_le {L : ℕ+} (U : SU3Transfer.Slice L)
    (xi a : SU3Transfer.Space L × Fin 3) (g' : G3) (q : Fin 2 × Bool) :
    ‖su3Mat (spStaple (Function.update U a g') xi q) - su3Mat (spStaple U xi q)‖ ≤
      (∑ r : Fin 3, if spFaceNeighbor xi q r = a then (1 : ℝ) else 0) * ‖su3Mat g' - su3Mat (U a)‖ := by
  let V := Function.update U a g'
  let e0 := spFaceNeighbor xi q 0
  let e1 := spFaceNeighbor xi q 1
  let e2 := spFaceNeighbor xi q 2
  have h0 : ‖su3Mat (V e0) - su3Mat (U e0)‖ ≤ (if e0 = a then (1 : ℝ) else 0) * ‖su3Mat g' - su3Mat (U a)‖ := by
    by_cases h : e0 = a
    · subst h; simp [V]
    · simp [V, h]
  have h1 : ‖su3Mat (V e1) - su3Mat (U e1)‖ ≤ (if e1 = a then (1 : ℝ) else 0) * ‖su3Mat g' - su3Mat (U a)‖ := by
    by_cases h : e1 = a
    · subst h; simp [V]
    · simp [V, h]
  have h2 : ‖su3Mat (V e2) - su3Mat (U e2)‖ ≤ (if e2 = a then (1 : ℝ) else 0) * ‖su3Mat g' - su3Mat (U a)‖ := by
    by_cases h : e2 = a
    · subst h; simp [V]
    · simp [V, h]
  have hprod3 (A₁ B₁ C₁ A₂ B₂ C₂ : G3) :
      ‖su3Mat (A₁ * B₁ * C₁) - su3Mat (A₂ * B₂ * C₂)‖ ≤
        ‖su3Mat A₁ - su3Mat A₂‖ + ‖su3Mat B₁ - su3Mat B₂‖ + ‖su3Mat C₁ - su3Mat C₂‖ := by
    have t1 : ‖su3Mat (A₁ * B₁ * C₁) - su3Mat (A₂ * B₁ * C₁)‖ = ‖su3Mat A₁ - su3Mat A₂‖ := by
      rw [b_frob_mul_right, b_frob_mul_right]
    have t2 : ‖su3Mat (A₂ * B₁ * C₁) - su3Mat (A₂ * B₂ * C₁)‖ = ‖su3Mat B₁ - su3Mat B₂‖ := by
      rw [b_frob_mul_right, b_frob_mul_left]
    have t3 : ‖su3Mat (A₂ * B₂ * C₁) - su3Mat (A₂ * B₂ * C₂)‖ = ‖su3Mat C₁ - su3Mat C₂‖ := by
      rw [b_frob_mul_left]
    calc ‖su3Mat (A₁ * B₁ * C₁) - su3Mat (A₂ * B₂ * C₂)‖
        ≤ ‖su3Mat (A₁ * B₁ * C₁) - su3Mat (A₂ * B₁ * C₁)‖ + ‖su3Mat (A₂ * B₁ * C₁) - su3Mat (A₂ * B₂ * C₂)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖su3Mat (A₁ * B₁ * C₁) - su3Mat (A₂ * B₁ * C₁)‖ +
            (‖su3Mat (A₂ * B₁ * C₁) - su3Mat (A₂ * B₂ * C₁)‖ + ‖su3Mat (A₂ * B₂ * C₁) - su3Mat (A₂ * B₂ * C₂)‖) :=
            add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ = _ := by rw [t1, t2, t3]; ring
  rw [Fin.sum_univ_three]
  unfold spStaple; rcases q with ⟨k, b⟩; cases b
  · simp only [Bool.not_false, ↓reduceIte]
    have h := hprod3 (V e0) (V e1)⁻¹ (V e2)⁻¹ (U e0) (U e1)⁻¹ (U e2)⁻¹
    rw [b_frob_inv, b_frob_inv] at h
    dsimp only [e0, e1, e2] at h h0 h1 h2; linarith
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h := hprod3 (V e0)⁻¹ (V e1)⁻¹ (V e2) (U e0)⁻¹ (U e1)⁻¹ (U e2)
    rw [b_frob_inv, b_frob_inv] at h
    dsimp only [e0, e1, e2] at h h0 h1 h2; linarith

private lemma b_sum_cycleOrder (f : Fin 4 → ℝ) (k : Fin 4) :
    (∑ r : Fin 3, f (bPlaqCycleOrder k r)) = ∑ m : Fin 4, if m = k then 0 else f m := by
  match k with
  | 0 => simp [bPlaqCycleOrder, Fin.sum_univ_three, Fin.sum_univ_four]
  | 1 => simp [bPlaqCycleOrder, Fin.sum_univ_three, Fin.sum_univ_four]; ring
  | 2 => simp [bPlaqCycleOrder, Fin.sum_univ_three, Fin.sum_univ_four]; ring
  | 3 => simp [bPlaqCycleOrder, Fin.sum_univ_three, Fin.sum_univ_four]; ring

set_option maxHeartbeats 1600000 in
/-- **THEOREM 4.2 (EXACT TOWER-PROPERTY TRUE-JOINT 4-EDGE PLAQUETTE FLIP CONTRACTION):**
For EVERY `L ≥ 3`, EVERY `0 < β ≤ 1 / 2` with `blockDSEps3 β < 1` and `2 * blockDSC6 β < 1`,
EVERY spatial plaquette `p : CylPlaq L N`, EVERY external edge `a : CylEdge L N`, EVERY `U, g'`,
and EVERY **ARBITRARY NON-ADDITIVE** continuous observable `H : CylConfig L N → ℝ` with `CylFrobLip u H`:
  `|(∫ v, H (plaqUpdate U p v) ∂cylPlaqHeatBath β (Function.update U a g') p) -
    (∫ v, H (plaqUpdate U p v) ∂cylPlaqHeatBath β U p)| ≤
    (∑ m : Fin 4, u (plaqEdge p m) * cylPlaqInfluence L N β p m a) * ‖su3Mat g' - su3Mat (U a)‖`! -/
theorem su3_block_ds_plaq_flip_diff {L : ℕ+} (hL : 2 < L.val) {N : ℕ}
    {β : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2)
    (heps : blockDSEps3 β < 1) (hc6 : 2 * blockDSC6 β < 1)
    (p : CylPlaq L N) (a : CylEdge L N) (U : CylConfig L N) (g' : G3)
    {u : CylEdge L N → ℝ} (hu : ∀ e, 0 ≤ u e)
    {H : CylConfig L N → ℝ} (cH : Continuous H) (hH : CylFrobLip u H) :
    |(∫ v, H (plaqUpdate U p v) ∂cylPlaqHeatBath β (Function.update U a g') p) -
      (∫ v, H (plaqUpdate U p v) ∂cylPlaqHeatBath β U p)| ≤
      (∑ m : Fin 4, u (plaqEdge p m) * cylPlaqInfluence L N β p m a) * ‖su3Mat g' - su3Mat (U a)‖ := by
  have hL1 : 1 < L.val := by omega
  let V : CylConfig L N := Function.update U a g'
  -- If `a ∈ p`, both heat-bath measures are identical!
  by_cases ha_in : ∃ m : Fin 4, a = plaqEdge p m
  · rcases ha_in with ⟨m', rfl⟩
    have hsame : cylPlaqHeatBath β V p = cylPlaqHeatBath β U p := by
      rw [cylPlaqHeatBath_eq_tilt hL β V p, cylPlaqHeatBath_eq_tilt hL β U p]
      exact congrArg su3Haar4.tilted (funext fun v => congrArg (_ + ·)
        (Finset.sum_congr rfl fun m _ => plaqExtField_update_in_plaq hL β U p m m' g' (v m)))
    rw [hsame, sub_self, abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun m _ => mul_nonneg (hu _)
      (cylPlaqInfluence_nonneg hβ hβhalf heps hc6 p m (plaqEdge p m'))) (norm_nonneg _)
  push Not at ha_in
  rw [cylPlaqHeatBath_eq_tilt hL β V p, cylPlaqHeatBath_eq_tilt hL β U p]
  let F4 : (Fin 4 → G3) → ℝ := fun v => H (plaqUpdate U p v)
  have cF4 : Continuous F4 := cH.comp (plaqUpdate_continuous_right U p)
  let stepU (s : ℕ) (m : Fin 4) : CylConfig L N := if m.val < s then V else U
  let Φ (s : ℕ) (v : Fin 4 → G3) : ℝ :=
    wSp N p.1 * (β / 3) * (su3Mat (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹)).trace.re +
    ∑ m : Fin 4, plaqExtField β (stepU s m) p m (v m)
  let I (s : ℕ) : ℝ := ∫ v : Fin 4 → G3, F4 v ∂su3Haar4.tilted (Φ s)
  have hI0 : (∫ v, F4 v ∂su3Haar4.tilted (fun v =>
      wSp N p.1 * (β / 3) * (su3Mat (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹)).trace.re +
      ∑ m : Fin 4, plaqExtField β U p m (v m))) = I 0 := by
    dsimp only [I, Φ, stepU]; simp
  have hI4 : (∫ v, F4 v ∂su3Haar4.tilted (fun v =>
      wSp N p.1 * (β / 3) * (su3Mat (v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹)).trace.re +
      ∑ m : Fin 4, plaqExtField β V p m (v m))) = I 4 := by
    dsimp only [I, Φ, stepU]
    have h4 : ∀ m : Fin 4, m.val < 4 := fun m => m.isLt
    simp only [h4, ↓reduceIte]
  rw [hI4, hI0]
  have htel : |I 4 - I 0| ≤ ∑ k : Fin 4, |I (k.val + 1) - I k.val| := by
    have hsub : I 4 - I 0 = ∑ k : Fin 4, (I (k.val + 1) - I k.val) := by
      simp [Fin.sum_univ_four]; ring
    rw [hsub]; exact Finset.abs_sum_le_sum_abs _ _
  -- Step `k : Fin 4`: Tower Property splits `Fin 4 → G3` into `v_k × (w : Fin 3 → G3)`!
  have hstep_k (k : Fin 4) :
      |I (k.val + 1) - I k.val| ≤
        (u (plaqEdge p k) + (blockDSC6 β / (1 - 2 * blockDSC6 β)) *
          ∑ m : Fin 4, if m = k then 0 else u (plaqEdge p m)) *
        blockDSCMarg β * plaqExtWeight p k a * ‖su3Mat g' - su3Mat (U a)‖ := by
    let e3 : Fin 3 ≃ { m : Fin 4 // m ≠ k } :=
      Equiv.ofBijective (fun r => ⟨bPlaqCycleOrder k r, bPlaqCycleOrder_ne k r⟩)
        ⟨fun r₁ r₂ h => bPlaqCycleOrder_injective k (congrArg Subtype.val h),
         fun ⟨m, hm⟩ => by
           fin_cases k <;> fin_cases m <;> first
             | contradiction
             | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩⟩
    letI : Fintype { m : Fin 4 // m = k } := Subtype.fintype _
    letI : Fintype { m : Fin 4 // m ≠ k } := Subtype.fintype _
    let split4 : (Fin 4 → G3) ≃ᵐ G3 × (Fin 3 → G3) :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 4 => G3) (· = k)).trans
        ((MeasurableEquiv.piUnique (fun _ : { m : Fin 4 // m = k } => G3)).prodCongr
          (MeasurableEquiv.piCongrLeft (fun _ => G3) e3).symm)
    have hmp4 : MeasurePreserving split4 su3Haar4 (su3Haar.prod su3Haar3) :=
      ((measurePreserving_piUnique (fun _ : { m : Fin 4 // m = k } => su3Haar)).prod
        (measurePreserving_piCongrLeft (fun _ : { m : Fin 4 // m ≠ k } => su3Haar) e3).symm).comp
          (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin 4 => su3Haar) (· = k))
    let merge4 (vk : G3) (w : Fin 3 → G3) : Fin 4 → G3 := split4.symm (vk, w)
    have hmerge_k (vk : G3) (w : Fin 3 → G3) : merge4 vk w k = vk :=
      congrArg Prod.fst (split4.apply_symm_apply (vk, w))
    have hmerge_r (vk : G3) (w : Fin 3 → G3) (r : Fin 3) :
        merge4 vk w (bPlaqCycleOrder k r) = w r :=
      congrFun (congrArg Prod.snd (split4.apply_symm_apply (vk, w))) r
    have cmerge4 : Continuous (fun q : G3 × (Fin 3 → G3) => merge4 q.1 q.2) := by
      refine continuous_pi fun m => ?_
      by_cases hm : m = k
      · subst hm; simp_rw [hmerge_k]; exact continuous_fst
      · obtain ⟨r, hr⟩ := e3.surjective ⟨m, hm⟩
        have hm_eq : bPlaqCycleOrder k r = m := congrArg Subtype.val hr
        subst hm_eq; simp_rw [hmerge_r]; exact (continuous_apply r).comp continuous_snd
    -- Shared 3-edge potential `ψ_k` (identical in `Φ k` and `Φ (k + 1)`)!
    let Ur (r : Fin 3) : CylConfig L N := stepU k.val (bPlaqCycleOrder k r)
    have hUr_succ (r : Fin 3) : stepU (k.val + 1) (bPlaqCycleOrder k r) = Ur r := by
      dsimp only [Ur, stepU]
      have hne : (bPlaqCycleOrder k r).val ≠ k.val := fun h => bPlaqCycleOrder_ne k r (Fin.ext h)
      by_cases hlt : (bPlaqCycleOrder k r).val < k.val
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]
    let ψk (vk : G3) (w : Fin 3 → G3) : ℝ :=
      wSp N p.1 * (β / 3) * (su3Mat (vk * bGOp (bPlaqCycleInv k 0) (w 0) *
        bGOp (bPlaqCycleInv k 1) (w 1) * bGOp (bPlaqCycleInv k 2) (w 2))).trace.re +
      ∑ r : Fin 3, plaqExtField β (Ur r) p (bPlaqCycleOrder k r) (w r)
    have hΦ_eq_split (s : ℕ) (hs : s = k.val ∨ s = k.val + 1) (vk : G3) (w : Fin 3 → G3) :
        Φ s (merge4 vk w) =
          plaqExtField β (if s = k.val then U else V) p k vk + ψk vk w := by
      dsimp only [Φ, ψk]
      rw [bPlaqCycle_holonomy_re_trace k (merge4 vk w), hmerge_k, hmerge_r, hmerge_r, hmerge_r]
      have hsum4 : (∑ m : Fin 4, plaqExtField β (stepU s m) p m (merge4 vk w m)) =
          plaqExtField β (if s = k.val then U else V) p k vk +
          ∑ r : Fin 3, plaqExtField β (Ur r) p (bPlaqCycleOrder k r) (w r) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hmerge_k]
        refine congrArg₂ (· + ·) ?_ ?_
        · rcases hs with rfl | rfl
          · simp [stepU]
          · simp [stepU]
        · let eErase : Fin 3 ≃ { m // m ∈ Finset.univ.erase k } :=
            e3.trans
              { toFun := fun ⟨m, hm⟩ => ⟨m, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩⟩
                invFun := fun ⟨m, hm⟩ => ⟨m, (Finset.mem_erase.mp hm).1⟩
                left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          have heErase_val (r : Fin 3) : (eErase r).1 = bPlaqCycleOrder k r := rfl
          rw [← Finset.sum_coe_sort (Finset.univ.erase k)]
          refine (Fintype.sum_equiv eErase _ _ fun r => ?_).symm
          rw [heErase_val r, hmerge_r]
          rcases hs with rfl | rfl
          · rfl
          · rw [hUr_succ]
      rw [hsum4]; ring
    have cop (bb : Bool) : Continuous (bGOp bb) := by cases bb <;> [exact continuous_id; exact continuous_inv]
    have cψk : Continuous (Function.uncurry ψk) := by
      refine (continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.comp ?_).matrix_trace))).add
        (continuous_finsetSum _ fun r _ => continuous_const.mul (Complex.continuous_re.comp
          (((su3Mat_continuous.comp ((continuous_apply r).comp continuous_snd)).mul continuous_const).matrix_trace)))
      exact (((continuous_fst.mul ((cop _).comp ((continuous_apply 0).comp continuous_snd))).mul
        ((cop _).comp ((continuous_apply 1).comp continuous_snd))).mul
        ((cop _).comp ((continuous_apply 2).comp continuous_snd)))
    have cFk : Continuous (Function.uncurry fun (vk : G3) (w : Fin 3 → G3) => F4 (merge4 vk w)) :=
      cF4.comp cmerge4
    have cExt (W : CylConfig L N) : Continuous (plaqExtField β W p k) :=
      continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
    -- Pull `I k` and `I (k + 1)` across `hmp4` and apply `b_tower_tilted_eq`!
    let Z3 (vk : G3) : ℝ := ∫ w : Fin 3 → G3, Real.exp (ψk vk w) ∂su3Haar3
    let Htilde (vk : G3) : ℝ := ∫ w : Fin 3 → G3, F4 (merge4 vk w) ∂su3Haar3.tilted (ψk vk)
    have hI_tower (s : ℕ) (hs : s = k.val ∨ s = k.val + 1) :
        I s = ∫ vk : G3, Htilde vk ∂su3Haar.tilted
          (fun vk => plaqExtField β (if s = k.val then U else V) p k vk + Real.log (Z3 vk)) := by
      have cΦs : Continuous (Φ s) := by
        refine (continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.comp ?_).matrix_trace))).add
          (continuous_finsetSum _ fun m _ => continuous_const.mul (Complex.continuous_re.comp
            (((su3Mat_continuous.comp (continuous_apply m)).mul continuous_const).matrix_trace)))
        exact ((((continuous_apply 0).mul (continuous_apply 1)).mul (continuous_apply 2).inv).mul (continuous_apply 3).inv)
      have hmp_tilted :
          I s = ∫ q : G3 × (Fin 3 → G3), F4 (merge4 q.1 q.2)
            ∂(su3Haar.prod su3Haar3).tilted (fun q => plaqExtField β (if s = k.val then U else V) p k q.1 + ψk q.1 q.2) := by
        dsimp only [I]
        have cRHS : Continuous (fun q : G3 × (Fin 3 → G3) =>
            plaqExtField β (if s = k.val then U else V) p k q.1 + ψk q.1 q.2) :=
          ((cExt _).comp continuous_fst).add cψk
        rw [b_integral_tilted_eq cΦs,
            b_integral_tilted_eq cRHS,
            ← hmp4.symm.integral_comp' (g := fun v => Real.exp (Φ s v) * F4 v),
            ← hmp4.symm.integral_comp' (g := fun v => Real.exp (Φ s v))]
        refine congrArg₂ (· / ·) ?_ ?_ <;> exact integral_congr_ae (.of_forall fun ⟨vk, w⟩ => by
          dsimp only; rw [show split4.symm (vk, w) = merge4 vk w from rfl, hΦ_eq_split s hs])
      rw [hmp_tilted]
      exact b_tower_tilted_eq (cExt _) cψk cFk
    rw [hI_tower (k.val + 1) (Or.inr rfl), hI_tower k.val (Or.inl rfl)]
    simp only [Nat.add_eq_left, one_ne_zero, ↓reduceIte]
    -- Step A: Normalize `Z3` by the constant `Z_ext = Z_0 * Z_1 * Z_2` and verify `su3_triple_product_haar_cancel`!
    let hr (r : Fin 3) : G3 → ℝ := plaqExtField β (Ur r) p (bPlaqCycleOrder k r)
    have chr (r : Fin 3) : Continuous (hr r) :=
      continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
    let Zr (r : Fin 3) : ℝ := ∫ x : G3, Real.exp (hr r x) ∂su3Haar
    have hZr_pos (r : Fin 3) : 0 < Zr r := b_integral_exp_pos (chr r)
    let Cext : ℝ := Zr 0 * Zr 1 * Zr 2
    have hCext_pos : 0 < Cext := mul_pos (mul_pos (hZr_pos 0) (hZr_pos 1)) (hZr_pos 2)
    let Z3n (vk : G3) : ℝ := Z3 vk / Cext
    have cψk_v (vk : G3) : Continuous (ψk vk) := by
      refine (continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.comp ?_).matrix_trace))).add
        (continuous_finsetSum _ fun r _ => continuous_const.mul (Complex.continuous_re.comp
          (((su3Mat_continuous.comp (continuous_apply r)).mul continuous_const).matrix_trace)))
      exact (((continuous_const.mul ((cop _).comp (continuous_apply 0))).mul
        ((cop _).comp (continuous_apply 1))).mul ((cop _).comp (continuous_apply 2)))
    have cZ3n : Continuous Z3n := by
      have cZ3 : Continuous Z3 := by
        have hcexp : Continuous (Function.uncurry fun (vk : G3) (w : Fin 3 → G3) => Real.exp (ψk vk w)) :=
          Real.continuous_exp.comp cψk
        simpa only [MeasureTheory.setIntegral_univ] using
          continuous_parametric_integral_of_continuous hcexp isCompact_univ
      exact cZ3.div_const Cext
    have hZ3_pos (vk : G3) : 0 < Z3 vk :=
      b_integral_exp_pos (cψk_v vk)
    have hlog_shift (W : CylConfig L N) :
        su3Haar.tilted (fun vk => plaqExtField β W p k vk + Real.log (Z3 vk)) =
        su3Haar.tilted (fun vk => plaqExtField β W p k vk + Real.log (Z3n vk)) := by
      have hpt : (fun vk => plaqExtField β W p k vk + Real.log (Z3 vk)) =
          fun vk => (plaqExtField β W p k vk + Real.log (Z3n vk)) + Real.log Cext := funext fun vk => by
        dsimp only [Z3n]
        rw [Real.log_div (hZ3_pos vk).ne' hCext_pos.ne']; ring
      rw [hpt]
      exact b_tilted_add_const su3Haar
        ((cExt W).add (cZ3n.log fun vk => (div_pos (hZ3_pos vk) hCext_pos).ne')) (Real.log Cext)
    rw [hlog_shift V, hlog_shift U]
    let a_p : ℝ := wSp N p.1 * (β / 3)
    have ha_p0 : 0 ≤ a_p := mul_nonneg (wSp_nonneg N p.1) (by positivity)
    have ha_p_le : a_p ≤ β / 3 := by
      dsimp only [a_p]; nlinarith [wSp_le_one N p.1]
    let Z0 : ℝ := ∫ g : G3, Real.exp (a_p * (su3Mat g).trace.re) ∂su3Haar
    have hZ0_ge1 : 1 ≤ Z0 := su3_haar_exp_re_trace_ge_one a_p
    have hZ3n_bd (vk : G3) : |Z3n vk - Z0| ≤ blockDSEps3 β := by
      have hZ3n_eq : Z3n vk =
          ∫ u0, ∫ u1, ∫ u2, Real.exp (a_p * (su3Mat (vk * bGOp (bPlaqCycleInv k 0) u0 *
            bGOp (bPlaqCycleInv k 1) u1 * bGOp (bPlaqCycleInv k 2) u2)).trace.re)
            ∂su3Haar.tilted (hr 2) ∂su3Haar.tilted (hr 1) ∂su3Haar.tilted (hr 0) := by
        dsimp only [Z3n, Z3]
        have cExp_v : Continuous (fun w : Fin 3 → G3 => Real.exp (ψk vk w)) :=
          Real.continuous_exp.comp (cψk_v vk)
        rw [b_integral_haar3_eq_iter cExp_v]
        have hpt (u0 u1 u2 : G3) :
            Real.exp (ψk vk ![u0, u1, u2]) =
              Real.exp (hr 0 u0) * (Real.exp (hr 1 u1) * (Real.exp (hr 2 u2) *
                Real.exp (a_p * (su3Mat (vk * bGOp (bPlaqCycleInv k 0) u0 *
                  bGOp (bPlaqCycleInv k 1) u1 * bGOp (bPlaqCycleInv k 2) u2)).trace.re))) := by
          dsimp only [ψk, hr, a_p]; rw [Fin.sum_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
        simp_rw [hpt, integral_const_mul]
        rw [b_integral_tilted_eq (chr 0)]
        have hs1 (u0 : G3) :
            (∫ u1, ∫ u2, Real.exp (a_p * (su3Mat (vk * bGOp (bPlaqCycleInv k 0) u0 *
              bGOp (bPlaqCycleInv k 1) u1 * bGOp (bPlaqCycleInv k 2) u2)).trace.re)
              ∂su3Haar.tilted (hr 2) ∂su3Haar.tilted (hr 1)) =
            (∫ u1, Real.exp (hr 1 u1) * (∫ u2, Real.exp (hr 2 u2) *
              Real.exp (a_p * (su3Mat (vk * bGOp (bPlaqCycleInv k 0) u0 *
                bGOp (bPlaqCycleInv k 1) u1 * bGOp (bPlaqCycleInv k 2) u2)).trace.re) ∂su3Haar) ∂su3Haar) / (Zr 1 * Zr 2) := by
          rw [b_integral_tilted_eq (chr 1)]
          have hs2 (u1 : G3) :
              (∫ u2, Real.exp (a_p * (su3Mat (vk * bGOp (bPlaqCycleInv k 0) u0 *
                bGOp (bPlaqCycleInv k 1) u1 * bGOp (bPlaqCycleInv k 2) u2)).trace.re) ∂su3Haar.tilted (hr 2)) =
              (∫ u2, Real.exp (hr 2 u2) * Real.exp (a_p * (su3Mat (vk * bGOp (bPlaqCycleInv k 0) u0 *
                bGOp (bPlaqCycleInv k 1) u1 * bGOp (bPlaqCycleInv k 2) u2)).trace.re) ∂su3Haar) / Zr 2 :=
            b_integral_tilted_eq (chr 2)
          simp_rw [hs2, ← mul_div_assoc, integral_div]
          change (_ / Zr 2) / Zr 1 = _; rw [div_div, mul_comm (Zr 2)]
        simp_rw [hs1, ← mul_div_assoc, integral_div]
        change _ / Cext = (_ / (Zr 1 * Zr 2)) / Zr 0
        rw [div_div]; dsimp only [Cext]; congr 1; ring
      rw [hZ3n_eq]
      exact su3_triple_product_haar_cancel hβ hβhalf ha_p0 ha_p_le
        (plaqExtWeight6 p (bPlaqCycleOrder k 0)) (plaqExtWeight6_nonneg p _) (plaqExtWeight6_sum_le_five p _) (plaqExtStaple6 (Ur 0) p _)
        (plaqExtWeight6 p (bPlaqCycleOrder k 1)) (plaqExtWeight6_nonneg p _) (plaqExtWeight6_sum_le_five p _) (plaqExtStaple6 (Ur 1) p _)
        (plaqExtWeight6 p (bPlaqCycleOrder k 2)) (plaqExtWeight6_nonneg p _) (plaqExtWeight6_sum_le_five p _) (plaqExtStaple6 (Ur 2) p _)
        (bPlaqCycleInv k 0) (bPlaqCycleInv k 1) (bPlaqCycleInv k 2) vk
    -- Step B: Exact 3-edge Dobrushin Lipschitz constant of `Htilde`!
    let Lk : ℝ := u (plaqEdge p k) + (blockDSC6 β / (1 - 2 * blockDSC6 β)) *
      ∑ m : Fin 4, if m = k then 0 else u (plaqEdge p m)
    have hLk_nn : 0 ≤ Lk := by
      dsimp only [Lk]
      have hc6_nn : 0 ≤ blockDSC6 β := div_nonneg (su3RowW1Tight_pos hβ hβhalf).le (by norm_num)
      have hsum_nn : 0 ≤ ∑ m : Fin 4, if m = k then (0 : ℝ) else u (plaqEdge p m) :=
        Finset.sum_nonneg fun m _ => by split_ifs; exact le_rfl; exact hu _
      exact add_nonneg (hu _) (mul_nonneg (div_nonneg hc6_nn (sub_pos.mpr hc6).le) hsum_nn)
    have hHtilde_lip (v₁ v₂ : G3) : |Htilde v₁ - Htilde v₂| ≤ Lk * ‖su3Mat v₁ - su3Mat v₂‖ := by
      have hsum3_eq : (∑ r : Fin 3, u (plaqEdge p (bPlaqCycleOrder k r))) =
          ∑ m : Fin 4, if m = k then 0 else u (plaqEdge p m) :=
        b_sum_cycleOrder (fun m => u (plaqEdge p m)) k
      have hψk_eq (vk : G3) (w : Fin 3 → G3) :
          ψk vk w = wSp N p.1 * (β / 3) * (su3Mat (vk * bGOp (bPlaqCycleInv k 0) (w 0) *
            bGOp (bPlaqCycleInv k 1) (w 1) * bGOp (bPlaqCycleInv k 2) (w 2))).trace.re +
            ∑ r : Fin 3, (β / 3) * (su3Mat (w r) * ∑ i : Fin 5, plaqExtWeight5 p (bPlaqCycleOrder k r) i •
              su3Mat (plaqExtStaple5 (Ur r) p (bPlaqCycleOrder k r) i)).trace.re := by
        dsimp only [ψk]; refine congrArg (_ + ·) (Finset.sum_congr rfl fun r _ => plaqExtField_eq_fin5 β (Ur r) p _ (w r))
      have hLip_v (x₁ x₂ : G3) (w : Fin 3 → G3) :
          |F4 (merge4 x₁ w) - F4 (merge4 x₂ w)| ≤ u (plaqEdge p k) * ‖su3Mat x₁ - su3Mat x₂‖ := by
        have hupd : plaqUpdate U p (merge4 x₁ w) = Function.update (plaqUpdate U p (merge4 x₂ w)) (plaqEdge p k) x₁ := by
          funext e
          by_cases he : ∃ m : Fin 4, e = plaqEdge p m
          · rcases he with ⟨m, rfl⟩
            by_cases hm : m = k
            · subst hm; rw [Function.update_self, plaqUpdate_at_edge hL1, hmerge_k]
            · rw [Function.update_of_ne ((plaqEdge_injective hL1 p).ne hm), plaqUpdate_at_edge hL1, plaqUpdate_at_edge hL1]
              obtain ⟨r, hr⟩ := e3.surjective ⟨m, hm⟩
              have hm_eq : bPlaqCycleOrder k r = m := congrArg Subtype.val hr
              subst hm_eq; rw [hmerge_r, hmerge_r]
          · push Not at he
            rw [Function.update_of_ne (he k), plaqUpdate_of_ne _ _ _ he, plaqUpdate_of_ne _ _ _ he]
        dsimp only [F4]; rw [hupd]
        have := hH (plaqEdge p k) (plaqUpdate U p (merge4 x₂ w)) x₁
        rwa [plaqUpdate_at_edge hL1, hmerge_k] at this
      have hLip_w (vk : G3) (r : Fin 3) (w : Fin 3 → G3) (g : G3) :
          |F4 (merge4 vk (Function.update w r g)) - F4 (merge4 vk w)| ≤
            u (plaqEdge p (bPlaqCycleOrder k r)) * ‖su3Mat g - su3Mat (w r)‖ := by
        have hupd : plaqUpdate U p (merge4 vk (Function.update w r g)) =
            Function.update (plaqUpdate U p (merge4 vk w)) (plaqEdge p (bPlaqCycleOrder k r)) g := by
          funext e
          by_cases he : ∃ m : Fin 4, e = plaqEdge p m
          · rcases he with ⟨m, rfl⟩
            by_cases hm : m = bPlaqCycleOrder k r
            · subst hm; rw [Function.update_self, plaqUpdate_at_edge hL1, hmerge_r, Function.update_self]
            · rw [Function.update_of_ne ((plaqEdge_injective hL1 p).ne hm), plaqUpdate_at_edge hL1, plaqUpdate_at_edge hL1]
              by_cases hmk : m = k
              · subst hmk; rw [hmerge_k, hmerge_k]
              · obtain ⟨r', hr'⟩ := e3.surjective ⟨m, hmk⟩
                have hm_eq : bPlaqCycleOrder k r' = m := congrArg Subtype.val hr'
                subst hm_eq
                have hrr : r' ≠ r := fun h => hm (by rw [h])
                rw [hmerge_r, hmerge_r, Function.update_of_ne hrr]
          · push Not at he
            rw [Function.update_of_ne (he _), plaqUpdate_of_ne _ _ _ he, plaqUpdate_of_ne _ _ _ he]
        dsimp only [F4]; rw [hupd]
        have := hH (plaqEdge p (bPlaqCycleOrder k r)) (plaqUpdate U p (merge4 vk w)) g
        rwa [plaqUpdate_at_edge hL1, hmerge_r] at this
      have cmerge4_v (vk : G3) : Continuous (fun w : Fin 3 → G3 => merge4 vk w) :=
        continuous_pi fun m => by
          by_cases hm : m = k
          · subst hm; simp_rw [hmerge_k]; exact continuous_const
          · obtain ⟨r, hr⟩ := e3.surjective ⟨m, hm⟩
            have hm_eq : bPlaqCycleOrder k r = m := congrArg Subtype.val hr
            subst hm_eq; simp_rw [hmerge_r]; exact continuous_apply r
      have hbd := su3_plaq_three_edge_conditioned_lip hβ hβhalf hc6 (wSp_nonneg N p.1) (wSp_le_one N p.1)
        (bPlaqCycleInv k)
        (fun r => plaqExtWeight5 p (bPlaqCycleOrder k r))
        (fun r i => plaqExtWeight5_nonneg p _ i)
        (fun r => plaqExtWeight5_sum_le_five p _)
        (fun r => plaqExtStaple5 (Ur r) p (bPlaqCycleOrder k r))
        (F := fun vk w => F4 (merge4 vk w))
        (fun vk => cF4.comp (cmerge4_v vk))
        (hu (plaqEdge p k)) hLip_v
        (fun r => hu (plaqEdge p (bPlaqCycleOrder k r))) hLip_w v₂ v₁
      dsimp only at hbd
      have hrew_ψ (vk : G3) : ψk vk = fun w =>
          wSp N p.1 * (β / 3) * (su3Mat (vk * bGOp (bPlaqCycleInv k 0) (w 0) *
            bGOp (bPlaqCycleInv k 1) (w 1) * bGOp (bPlaqCycleInv k 2) (w 2))).trace.re +
            ∑ r : Fin 3, (β / 3) * (su3Mat (w r) * ∑ i : Fin 5, plaqExtWeight5 p (bPlaqCycleOrder k r) i •
              su3Mat (plaqExtStaple5 (Ur r) p (bPlaqCycleOrder k r) i)).trace.re := funext (hψk_eq vk)
      dsimp only [Htilde, Lk]
      rw [hrew_ψ v₁, hrew_ψ v₂, ← hsum3_eq]
      exact hbd
    -- Step C: Telescope the 6 external staple slots of `plaqEdge p k` using `su3_plaq_marginal_single_slot_bound`!
    let slotSt (t : ℕ) (j : Fin 6) : G3 :=
      if j.val < t then plaqExtStaple6 V p k j else plaqExtStaple6 U p k j
    let slotH (t : ℕ) (vk : G3) : ℝ :=
      (β / 3) * (su3Mat vk * ∑ j : Fin 6, plaqExtWeight6 p k j • su3Mat (slotSt t j)).trace.re + Real.log (Z3n vk)
    let J (t : ℕ) : ℝ := ∫ vk : G3, Htilde vk ∂su3Haar.tilted (slotH t)
    have hJ0 : (∫ vk, Htilde vk ∂su3Haar.tilted (fun vk => plaqExtField β U p k vk + Real.log (Z3n vk))) = J 0 := by
      dsimp only [J, slotH, slotSt, plaqExtField]; simp
    have hJ6 : (∫ vk, Htilde vk ∂su3Haar.tilted (fun vk => plaqExtField β V p k vk + Real.log (Z3n vk))) = J 6 := by
      dsimp only [J, slotH, slotSt, plaqExtField]
      have h6 : ∀ j : Fin 6, j.val < 6 := fun j => j.isLt
      simp only [h6, ↓reduceIte]
    rw [hJ6, hJ0]
    have hJtel : |J 6 - J 0| ≤ ∑ j : Fin 6, |J (j.val + 1) - J j.val| := by
      have hsub : J 6 - J 0 = ∑ j : Fin 6, (J (j.val + 1) - J j.val) := by
        simp [Fin.sum_univ_six]; ring
      rw [hsub]; exact Finset.abs_sum_le_sum_abs _ _
    have hJstep (j : Fin 6) :
        |J (j.val + 1) - J j.val| ≤
          Lk * plaqExtWeight6 p k j * blockDSCMarg β *
            ‖su3Mat (plaqExtStaple6 V p k j) - su3Mat (plaqExtStaple6 U p k j)‖ := by
      have hupd_st : slotSt (j.val + 1) = Function.update (slotSt j.val) j (plaqExtStaple6 V p k j) := by
        funext i; dsimp only [slotSt]
        by_cases hi : i = j
        · subst hi; simp
        · rw [Function.update_of_ne hi]
          have hne : i.val ≠ j.val := fun h => hi (Fin.ext h)
          by_cases hlt : i.val < j.val
          · rw [if_pos (by omega), if_pos hlt]
          · rw [if_neg (by omega), if_neg hlt]
      have hbd := su3_plaq_marginal_single_slot_bound hβ hβhalf heps
        (plaqExtWeight6 p k) (plaqExtWeight6_nonneg p k) (plaqExtWeight6_sum_le_five p k)
        (slotSt j.val) j (plaqExtStaple6 V p k j) cZ3n hZ0_ge1 hZ3n_bd hLk_nn hHtilde_lip
      dsimp only at hbd
      have hst_j : slotSt j.val j = plaqExtStaple6 U p k j := by simp [slotSt]
      rw [← hupd_st, hst_j] at hbd
      exact hbd.trans_eq (by ring)
    have hsum6 : (∑ j : Fin 6, plaqExtWeight6 p k j * ‖su3Mat (plaqExtStaple6 V p k j) - su3Mat (plaqExtStaple6 U p k j)‖) ≤
        plaqExtWeight p k a * ‖su3Mat g' - su3Mat (U a)‖ := by
      have hsp_le (q : Fin 2 × Bool) :
          (if q = plaqIntSlot p.2.2 k then (0 : ℝ) else wSp N p.1) *
            ‖su3Mat (spStaple (cylSlice V p.1) (plaqEdge p k).2 q) - su3Mat (spStaple (cylSlice U p.1) (plaqEdge p k).2 q)‖ ≤
          (if a.1 = p.1 then wSp N p.1 * (if q = plaqIntSlot p.2.2 k then 0 else
            ∑ r : Fin 3, if spFaceNeighbor (plaqEdge p k).2 q r = a.2 then (1 : ℝ) else 0) else 0) *
            ‖su3Mat g' - su3Mat (U a)‖ := by
        by_cases hq : q = plaqIntSlot p.2.2 k
        · simp [hq]
        · simp only [if_neg hq]
          by_cases ha1 : a.1 = p.1
          · simp only [if_pos ha1]
            have hsl : cylSlice V p.1 = Function.update (cylSlice U p.1) a.2 g' := by
              funext xi; dsimp only [cylSlice, V]
              by_cases hx : xi = a.2
              · subst hx; rw [Function.update_self, show (p.1, a.2) = a from Prod.ext ha1.symm rfl, Function.update_self]
              · rw [Function.update_of_ne hx, Function.update_of_ne (fun h => hx (congrArg Prod.snd h))]; rfl
            rw [hsl]
            have h1 := b_spStaple_diff_le (cylSlice U p.1) (plaqEdge p k).2 a.2 g' q
            have hu_eq : cylSlice U p.1 a.2 = U a := by dsimp [cylSlice]; rw [← ha1]
            rw [hu_eq] at h1
            have := mul_le_mul_of_nonneg_left h1 (wSp_nonneg N p.1)
            linarith
          · simp only [if_neg ha1, zero_mul]
            have hsl : cylSlice V p.1 = cylSlice U p.1 := by
              funext xi; exact Function.update_of_ne (show (p.1, xi) ≠ a from fun h => ha1 (congrArg Prod.fst h).symm) g' U
            rw [hsl, sub_self, norm_zero, mul_zero]
      have ht1_le : plaqExtWeight6 p k ⟨4, by decide⟩ *
          ‖su3Mat (plaqExtStaple6 V p k ⟨4, by decide⟩) - su3Mat (plaqExtStaple6 U p k ⟨4, by decide⟩)‖ ≤
          (if ht : p.1.val < N then if a = (⟨p.1.val + 1, by omega⟩, (plaqEdge p k).2) then (1 : ℝ) else 0 else 0) *
            ‖su3Mat g' - su3Mat (U a)‖ := by
        dsimp only [plaqExtWeight6, plaqExtStaple6]
        split_ifs with ht heq
        · subst heq; rw [one_mul, one_mul, b_frob_inv]; simp [V]
        · rw [zero_mul, one_mul]; dsimp [V]
          rw [Function.update_of_ne (Ne.symm heq), sub_self, norm_zero]
        · simp
      have ht2_le : plaqExtWeight6 p k ⟨5, by decide⟩ *
          ‖su3Mat (plaqExtStaple6 V p k ⟨5, by decide⟩) - su3Mat (plaqExtStaple6 U p k ⟨5, by decide⟩)‖ ≤
          (if ht : 0 < p.1.val then if a = (⟨p.1.val - 1, by omega⟩, (plaqEdge p k).2) then (1 : ℝ) else 0 else 0) *
            ‖su3Mat g' - su3Mat (U a)‖ := by
        dsimp only [plaqExtWeight6, plaqExtStaple6]
        split_ifs with ht heq
        · subst heq; rw [one_mul, one_mul, b_frob_inv]; simp [V]
        · rw [zero_mul, one_mul]; dsimp [V]
          rw [Function.update_of_ne (Ne.symm heq), sub_self, norm_zero]
        · simp
      rw [Fin.sum_univ_six]
      have hs0 := hsp_le (0, false); have hs1 := hsp_le (0, true)
      have hs2 := hsp_le (1, false); have hs3 := hsp_le (1, true)
      unfold plaqExtWeight
      have h4sum : (∑ q : Fin 2 × Bool, if q = plaqIntSlot p.2.2 k then (0 : ℝ) else
          ∑ r : Fin 3, if spFaceNeighbor (plaqEdge p k).2 q r = a.2 then (1 : ℝ) else 0) =
          (if (0, false) = plaqIntSlot p.2.2 k then 0 else ∑ r : Fin 3, if spFaceNeighbor (plaqEdge p k).2 (0, false) r = a.2 then 1 else 0) +
          (if (0, true) = plaqIntSlot p.2.2 k then 0 else ∑ r : Fin 3, if spFaceNeighbor (plaqEdge p k).2 (0, true) r = a.2 then 1 else 0) +
          (if (1, false) = plaqIntSlot p.2.2 k then 0 else ∑ r : Fin 3, if spFaceNeighbor (plaqEdge p k).2 (1, false) r = a.2 then 1 else 0) +
          (if (1, true) = plaqIntSlot p.2.2 k then 0 else ∑ r : Fin 3, if spFaceNeighbor (plaqEdge p k).2 (1, true) r = a.2 then 1 else 0) := by
        rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool]; ring
      change plaqExtWeight6 p k ⟨0, by decide⟩ * _ + plaqExtWeight6 p k ⟨1, by decide⟩ * _ +
        plaqExtWeight6 p k ⟨2, by decide⟩ * _ + plaqExtWeight6 p k ⟨3, by decide⟩ * _ +
        plaqExtWeight6 p k ⟨4, by decide⟩ * _ + plaqExtWeight6 p k ⟨5, by decide⟩ * _ ≤ _
      dsimp only [plaqExtWeight6, plaqExtStaple6] at hs0 hs1 hs2 hs3 ht1_le ht2_le ⊢
      by_cases ha1 : a.1 = p.1
      · simp only [if_pos ha1] at hs0 hs1 hs2 hs3 ⊢; rw [h4sum]; linarith [ht1_le, ht2_le]
      · simp only [if_neg ha1, zero_mul] at hs0 hs1 hs2 hs3 ⊢; linarith [ht1_le, ht2_le]
    have hcm_nn : 0 ≤ blockDSCMarg β := by
      unfold blockDSCMarg blockDSC5 blockDSSDDelta
      have := (su3RowW1Tight_pos (show 0 < (5 / 6 : ℝ) * β by positivity) (by linarith)).le
      have := blockDSEps3_nonneg hβ; have := sub_pos.mpr heps; positivity
    calc |J 6 - J 0|
        ≤ ∑ j : Fin 6, Lk * plaqExtWeight6 p k j * blockDSCMarg β *
            ‖su3Mat (plaqExtStaple6 V p k j) - su3Mat (plaqExtStaple6 U p k j)‖ :=
            hJtel.trans (Finset.sum_le_sum fun j _ => hJstep j)
      _ = (Lk * blockDSCMarg β) * ∑ j : Fin 6, plaqExtWeight6 p k j *
            ‖su3Mat (plaqExtStaple6 V p k j) - su3Mat (plaqExtStaple6 U p k j)‖ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (Lk * blockDSCMarg β) * (plaqExtWeight p k a * ‖su3Mat g' - su3Mat (U a)‖) :=
            mul_le_mul_of_nonneg_left hsum6 (mul_nonneg hLk_nn hcm_nn)
      _ = Lk * blockDSCMarg β * plaqExtWeight p k a * ‖su3Mat g' - su3Mat (U a)‖ := by ring
  -- Combine all 4 steps `k : Fin 4` and regroup by `u (plaqEdge p m)`!
  have hregroup :
      (∑ k : Fin 4, (u (plaqEdge p k) + (blockDSC6 β / (1 - 2 * blockDSC6 β)) *
        ∑ m : Fin 4, if m = k then 0 else u (plaqEdge p m)) *
        blockDSCMarg β * plaqExtWeight p k a * ‖su3Mat g' - su3Mat (U a)‖) =
      (∑ m : Fin 4, u (plaqEdge p m) * cylPlaqInfluence L N β p m a) * ‖su3Mat g' - su3Mat (U a)‖ := by
    unfold cylPlaqInfluence
    simp only [Fin.sum_univ_four, Fin.reduceEq, ↓reduceIte]; ring
  exact htel.trans ((Finset.sum_le_sum fun k _ => hstep_k k).trans_eq hregroup)

/-! ### 4.5 Uniform-in-`N`, Uniform-in-`L ≥ 3` Block Random-Scan Clustering & Unconditional Spectral Mass Gap -/

/-- Exact plaquette-averaged edge-to-edge Block-DS influence matrix `cylBlockEdgeInfluence`.
Row sum `≤ blockDSPlaqAlpha β < 1` on EVERY edge `e : CylEdge L N`! -/
def cylBlockEdgeInfluence (L : ℕ+) (N : ℕ) (β : ℝ) (e a : CylEdge L N) : ℝ :=
  (1 / 4 : ℝ) * ∑ p : CylPlaq L N, ∑ m : Fin 4,
    if plaqEdge p m = e then cylPlaqInfluence L N β p m a else 0

lemma cylBlockEdgeInfluence_nonneg {L : ℕ+} {N : ℕ} {β : ℝ}
    (hβ : 0 < β) (hβhalf : β ≤ 1 / 2) (heps : blockDSEps3 β < 1) (hc6 : 2 * blockDSC6 β < 1)
    (e a : CylEdge L N) : 0 ≤ cylBlockEdgeInfluence L N β e a :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun m _ => by
    split_ifs; exact cylPlaqInfluence_nonneg hβ hβhalf heps hc6 p m a; exact le_rfl)

lemma cylBlockEdgeInfluence_row_le {L : ℕ+} {N : ℕ} {β : ℝ}
    (hβ : 0 < β) (hβhalf : β ≤ 1 / 2) (heps : blockDSEps3 β < 1) (hc6 : 2 * blockDSC6 β < 1)
    (e : CylEdge L N) :
    (∑ a : CylEdge L N, cylBlockEdgeInfluence L N β e a) ≤ blockDSPlaqAlpha β := by
  unfold cylBlockEdgeInfluence
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h1 : (∑ p : CylPlaq L N, ∑ a : CylEdge L N, ∑ m : Fin 4,
      if plaqEdge p m = e then cylPlaqInfluence L N β p m a else 0) =
      ∑ p : CylPlaq L N, ∑ m : Fin 4,
        if plaqEdge p m = e then (∑ a : CylEdge L N, cylPlaqInfluence L N β p m a) else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => by by_cases h : plaqEdge p m = e <;> simp [h]
  rw [h1]
  have h2 : (∑ p : CylPlaq L N, ∑ m : Fin 4,
      if plaqEdge p m = e then (∑ a : CylEdge L N, cylPlaqInfluence L N β p m a) else 0) ≤
      ∑ p : CylPlaq L N, ∑ m : Fin 4, if plaqEdge p m = e then blockDSPlaqAlpha β else 0 :=
    Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun m _ => by
      split_ifs; exact cylPlaqInfluence_row_le hβ hβhalf heps hc6 p m; exact le_rfl
  have h3 : (∑ p : CylPlaq L N, ∑ m : Fin 4, if plaqEdge p m = e then blockDSPlaqAlpha β else 0) =
      4 * blockDSPlaqAlpha β := by
    have hpt (p : CylPlaq L N) (m : Fin 4) :
        (if plaqEdge p m = e then blockDSPlaqAlpha β else 0) =
          (if plaqEdge p m = e then (1 : ℝ) else 0) * blockDSPlaqAlpha β := by split_ifs <;> ring
    simp_rw [hpt, ← Finset.sum_mul, plaq_cover_four e]
  linarith

lemma cylBlockEdgeInfluence_step_time {L : ℕ+} {N : ℕ} {β : ℝ}
    (hβ : 0 < β) (hβhalf : β ≤ 1 / 2) (heps : blockDSEps3 β < 1) (hc6 : 2 * blockDSC6 β < 1)
    {e a : CylEdge L N} (hpos : 0 < cylBlockEdgeInfluence L N β e a) :
    Int.natAbs ((e.1.val : ℤ) - (a.1.val : ℤ)) ≤ 1 := by
  by_contra hgt
  have hzero (p : CylPlaq L N) (m : Fin 4) :
      (if plaqEdge p m = e then cylPlaqInfluence L N β p m a else 0) = 0 := by
    by_cases h : plaqEdge p m = e
    · rw [if_pos h]
      by_contra hne
      have hp : 0 < cylPlaqInfluence L N β p m a :=
        lt_of_le_of_ne (cylPlaqInfluence_nonneg hβ hβhalf heps hc6 p m a) (Ne.symm hne)
      have hst := cylPlaqInfluence_step_time hp
      rw [← h, plaqEdge_time] at hgt
      exact hgt hst
    · rw [if_neg h]
  have hz : cylBlockEdgeInfluence L N β e a = 0 := by unfold cylBlockEdgeInfluence; simp [hzero]
  linarith

/-- Uniform random-plaquette 4-edge Block-DS scan operator `cylPlaqScan β`. -/
noncomputable def cylPlaqScan {L : ℕ+} {N : ℕ} (β : ℝ)
    (H : CylConfig L N → ℝ) (U : CylConfig L N) : ℝ :=
  ((Fintype.card (CylPlaq L N) : ℝ))⁻¹ * ∑ p : CylPlaq L N, cylPlaqHeatBathUpdate β p H U

private def b_plaqUpdateWeight {L : ℕ+} {N : ℕ} (β : ℝ) (p : CylPlaq L N) (u : CylEdge L N → ℝ)
    (a : CylEdge L N) : ℝ :=
  if (∃ m : Fin 4, a = plaqEdge p m) then 0
  else u a + ∑ m : Fin 4, u (plaqEdge p m) * cylPlaqInfluence L N β p m a

private def b_plaqScanWeight {L : ℕ+} {N : ℕ} (β : ℝ) (u : CylEdge L N → ℝ) (a : CylEdge L N) : ℝ :=
  let lam : ℝ := 4 * ((Fintype.card (CylPlaq L N) : ℝ))⁻¹
  (1 - lam) * u a + lam * ∑ e : CylEdge L N, u e * cylBlockEdgeInfluence L N β e a

private def b_plaqDomProfile {L : ℕ+} {N : ℕ} (β B : ℝ) (w : CylEdge L N → ℝ) :
    ℕ → CylEdge L N → ℝ
  | 0, _ => B / (1 - blockDSPlaqAlpha β)
  | k + 1, e => w e + ∑ a : CylEdge L N, cylBlockEdgeInfluence L N β e a * b_plaqDomProfile β B w k a

set_option maxHeartbeats 1600000 in
/-- **THEOREM 4.3 (UNIFORM-IN-`N`, UNIFORM-IN-`L ≥ 3` TRUE-JOINT BLOCK-DS TEMPORAL CLUSTERING ON `[0.451, 0.467]`):**
For EVERY `L ≥ 3`, EVERY cylinder height `N ≥ 0`, EVERY `451 / 1000 ≤ β ≤ 467 / 1000`, and EVERY pair
of Frobenius-Lipschitz observables `F, G` where `G`'s Lipschitz weight `w` is slice-constant
(`∀ p m₁ m₂, w (plaqEdge p m₁) = w (plaqEdge p m₂)`) and temporally separated by `d`:
  `|cylCov L N β F G| ≤ 36 * (∑ e, v e) * (B / (1 - blockDSPlaqAlpha β)) * (blockDSPlaqAlpha β) ^ d`! -/
theorem su3_block_ds_cyl_temporal_clustering {L : ℕ+} (hL : 2 < L.val) {N : ℕ}
    {β B : ℝ} (hbl : (451 / 1000 : ℝ) ≤ β) (hbh : β ≤ (467 / 1000 : ℝ)) (hB : 0 ≤ B)
    {v w : CylEdge L N → ℝ} (hv : ∀ e, 0 ≤ v e) (hw : ∀ e, 0 ≤ w e) (hwB : ∀ e, w e ≤ B)
    (hw_slice : ∀ (p : CylPlaq L N) (m₁ m₂ : Fin 4), w (plaqEdge p m₁) = w (plaqEdge p m₂))
    {F G : CylConfig L N → ℝ} (cF : Continuous F) (cG : Continuous G)
    (hf : CylFrobLip v F) (hg : CylFrobLip w G)
    (d : ℕ) (hsep : ∀ e a, v e ≠ 0 → w a ≠ 0 → d ≤ Int.natAbs ((e.1.val : ℤ) - (a.1.val : ℤ))) :
    |cylCov L N β F G| ≤
      36 * (∑ e : CylEdge L N, v e) * (B / (1 - blockDSPlaqAlpha β)) * (blockDSPlaqAlpha β) ^ d := by
  have hL1 : 1 < L.val := by omega
  have hβ : 0 < β := by linarith
  have hβhalf : β ≤ 1 / 2 := by linarith
  obtain ⟨heps, hc6, _, hrow⟩ := blockDSPlaqAlpha_lt_one_on_0451_0467 hbl hbh
  let q := blockDSPlaqAlpha β
  have hq0 : 0 ≤ q := (blockDSPlaqAlpha_pos_on_0451_0467 hbl hbh).le
  have h1q : 0 < 1 - q := sub_pos.mpr hrow
  let MP : ℝ := Fintype.card (CylPlaq L N)
  have hMP_ge4 : (4 : ℝ) ≤ MP := by
    have hcard : Fintype.card (CylPlaq L N) = (N + 1) * (L.val ^ 3) * 3 := by
      simp [CylPlaq, SU3Transfer.Space, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, ZMod.card]
      ring
    have h1 : 4 ≤ (N + 1) * L.val ^ 3 * 3 := by
      have : 27 ≤ L.val ^ 3 := by
        have h3 : 3 ≤ L.val := hL
        calc 27 = 3 ^ 3 := by norm_num
          _ ≤ L.val ^ 3 := Nat.pow_le_pow_left h3 3
      nlinarith
    dsimp only [MP]; rw [hcard]; exact_mod_cast h1
  have hMP_pos : 0 < MP := by linarith
  let lam : ℝ := 4 * MP⁻¹
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hlam_le1 : lam ≤ 1 := by
    dsimp only [lam]; rw [mul_inv_le_iff₀ hMP_pos]; linarith
  have hupd_lip (p : CylPlaq L N) {u : CylEdge L N → ℝ} (hu : ∀ a, 0 ≤ u a)
      {H : CylConfig L N → ℝ} (cH : Continuous H) (hh : CylFrobLip u H) :
      CylFrobLip (b_plaqUpdateWeight β p u) (cylPlaqHeatBathUpdate β p H) := by
    intro a U g
    by_cases ha_in : ∃ m : Fin 4, a = plaqEdge p m
    · rcases ha_in with ⟨m', rfl⟩
      simp only [b_plaqUpdateWeight, if_pos (⟨m', rfl⟩ : ∃ m : Fin 4, plaqEdge p m' = plaqEdge p m)]
      rw [zero_mul]
      have hsame_upd (v : Fin 4 → G3) :
          plaqUpdate (Function.update U (plaqEdge p m') g) p v = plaqUpdate U p v := by
        funext e
        by_cases he : ∃ m : Fin 4, e = plaqEdge p m
        · rcases he with ⟨m, rfl⟩; rw [plaqUpdate_at_edge hL1, plaqUpdate_at_edge hL1]
        · push Not at he
          rw [plaqUpdate_of_ne _ _ _ he, plaqUpdate_of_ne _ _ _ he, Function.update_of_ne (he m')]
      have hsame_meas : cylPlaqHeatBath β (Function.update U (plaqEdge p m') g) p = cylPlaqHeatBath β U p := by
        unfold cylPlaqHeatBath; simp_rw [hsame_upd]
      unfold cylPlaqHeatBathUpdate
      rw [hsame_meas]; simp_rw [hsame_upd]; rw [sub_self, abs_zero]
    · simp only [b_plaqUpdateWeight, if_neg ha_in]
      push Not at ha_in
      let μU := cylPlaqHeatBath β U p
      let μV := cylPlaqHeatBath β (Function.update U a g) p
      have htri : |cylPlaqHeatBathUpdate β p H (Function.update U a g) - cylPlaqHeatBathUpdate β p H U| ≤
          |(∫ v, H (plaqUpdate (Function.update U a g) p v) ∂μV) - (∫ v, H (plaqUpdate U p v) ∂μV)| +
          |(∫ v, H (plaqUpdate U p v) ∂μV) - (∫ v, H (plaqUpdate U p v) ∂μU)| := abs_sub_le _ _ _
      have h1 : |(∫ v, H (plaqUpdate (Function.update U a g) p v) ∂μV) - (∫ v, H (plaqUpdate U p v) ∂μV)| ≤
          u a * ‖su3Mat g - su3Mat (U a)‖ := by
        have hcomm (v : Fin 4 → G3) :
            plaqUpdate (Function.update U a g) p v = Function.update (plaqUpdate U p v) a g := by
          funext e
          by_cases hea : e = a
          · subst hea; rw [Function.update_self, plaqUpdate_of_ne _ _ _ ha_in, Function.update_self]
          · rw [Function.update_of_ne hea]
            by_cases he : ∃ m : Fin 4, e = plaqEdge p m
            · rcases he with ⟨m, rfl⟩; rw [plaqUpdate_at_edge hL1, plaqUpdate_at_edge hL1]
            · push Not at he
              rw [plaqUpdate_of_ne _ _ _ he, plaqUpdate_of_ne _ _ _ he, Function.update_of_ne hea]
        have hi_v1 : Integrable (fun v : Fin 4 → G3 => H (plaqUpdate (Function.update U a g) p v)) μV :=
          b_cont_int_of μV (cH.comp (plaqUpdate_continuous_right (Function.update U a g) p))
        have hi_v2 : Integrable (fun v : Fin 4 → G3 => H (plaqUpdate U p v)) μV :=
          b_cont_int_of μV (cH.comp (plaqUpdate_continuous_right U p))
        rw [← integral_sub hi_v1 hi_v2]
        calc |∫ v, (H (plaqUpdate (Function.update U a g) p v) - H (plaqUpdate U p v)) ∂μV|
            ≤ ∫ v, |H (plaqUpdate (Function.update U a g) p v) - H (plaqUpdate U p v)| ∂μV := abs_integral_le_integral_abs
          _ ≤ ∫ _v, u a * ‖su3Mat g - su3Mat (U a)‖ ∂μV := integral_mono
                (b_cont_int_of μV (((cH.comp (plaqUpdate_continuous_right (Function.update U a g) p)).sub
                  (cH.comp (plaqUpdate_continuous_right U p))).abs))
                (integrable_const _) fun v => by
                  rw [hcomm v]
                  have := hh a (plaqUpdate U p v) g
                  rwa [plaqUpdate_of_ne _ _ _ ha_in] at this
          _ = u a * ‖su3Mat g - su3Mat (U a)‖ := by rw [integral_const, probReal_univ, one_smul]
      have h2 := su3_block_ds_plaq_flip_diff hL hβ hβhalf heps hc6 p a U g hu cH hh
      calc _ ≤ u a * ‖su3Mat g - su3Mat (U a)‖ +
            (∑ m : Fin 4, u (plaqEdge p m) * cylPlaqInfluence L N β p m a) * ‖su3Mat g - su3Mat (U a)‖ := by linarith
        _ = (u a + ∑ m : Fin 4, u (plaqEdge p m) * cylPlaqInfluence L N β p m a) * ‖su3Mat g - su3Mat (U a)‖ := by ring
  have hscan_lip {u : CylEdge L N → ℝ} (hu : ∀ a, 0 ≤ u a)
      {H : CylConfig L N → ℝ} (cH : Continuous H) (hh : CylFrobLip u H) :
      CylFrobLip (b_plaqScanWeight β u) (cylPlaqScan β H) := by
    intro a U g
    unfold cylPlaqScan
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hMP_pos.le)]
    calc MP⁻¹ * |∑ p : CylPlaq L N, (cylPlaqHeatBathUpdate β p H (Function.update U a g) - cylPlaqHeatBathUpdate β p H U)|
        ≤ MP⁻¹ * ∑ p : CylPlaq L N, |cylPlaqHeatBathUpdate β p H (Function.update U a g) - cylPlaqHeatBathUpdate β p H U| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hMP_pos.le)
      _ ≤ MP⁻¹ * ∑ p : CylPlaq L N, b_plaqUpdateWeight β p u a * ‖su3Mat g - su3Mat (U a)‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hupd_lip p hu cH hh a U g) (inv_nonneg.mpr hMP_pos.le)
      _ = b_plaqScanWeight β u a * ‖su3Mat g - su3Mat (U a)‖ := by
          rw [← Finset.sum_mul, ← mul_assoc]; congr 1
          have hsum : (∑ p : CylPlaq L N, b_plaqUpdateWeight β p u a) =
              (MP - 4) * u a + ∑ p : CylPlaq L N, ∑ m : Fin 4, u (plaqEdge p m) * cylPlaqInfluence L N β p m a := by
            have hpt (p : CylPlaq L N) : b_plaqUpdateWeight β p u a =
                (if (∃ m : Fin 4, a = plaqEdge p m) then 0 else u a) +
                (∑ m : Fin 4, u (plaqEdge p m) * cylPlaqInfluence L N β p m a) := by
              unfold b_plaqUpdateWeight
              by_cases h : ∃ m : Fin 4, a = plaqEdge p m
              · rcases h with ⟨m', hm'⟩
                rw [if_pos ⟨m', hm'⟩, if_pos ⟨m', hm'⟩, zero_add]
                exact (Finset.sum_eq_zero fun m _ => by rw [hm', cylPlaqInfluence_eq_zero_of_mem hL, mul_zero]).symm
              · rw [if_neg h, if_neg h]
            simp_rw [hpt, Finset.sum_add_distrib]
            congr 1
            have hinc : (∑ p : CylPlaq L N, if (∃ m : Fin 4, a = plaqEdge p m) then u a else 0) = 4 * u a := by
              have hpt2 (p : CylPlaq L N) : (if (∃ m : Fin 4, a = plaqEdge p m) then u a else 0) =
                  (∑ m : Fin 4, if plaqEdge p m = a then (1 : ℝ) else 0) * u a := by
                by_cases h : ∃ m : Fin 4, a = plaqEdge p m
                · rcases h with ⟨m₀, hm₀⟩
                  rw [if_pos ⟨m₀, hm₀⟩]
                  have h1 : (∑ m : Fin 4, if plaqEdge p m = a then (1 : ℝ) else 0) = 1 := by
                    rw [Finset.sum_eq_single m₀]
                    · rw [if_pos hm₀.symm]
                    · intro m _ hm; rw [if_neg (fun h => hm (plaqEdge_injective hL1 p (h.trans hm₀)))]
                    · intro h; exact absurd (Finset.mem_univ m₀) h
                  rw [h1, one_mul]
                · rw [if_neg h]; push Not at h
                  have h0 : (∑ m : Fin 4, if plaqEdge p m = a then (1 : ℝ) else 0) = 0 :=
                    Finset.sum_eq_zero fun m _ => if_neg (Ne.symm (h m))
                  rw [h0, zero_mul]
              simp_rw [hpt2, ← Finset.sum_mul, plaq_cover_four a]
            have htot : (∑ p : CylPlaq L N, if (∃ m : Fin 4, a = plaqEdge p m) then (0 : ℝ) else u a) +
                (∑ p : CylPlaq L N, if (∃ m : Fin 4, a = plaqEdge p m) then u a else 0) = MP * u a := by
              rw [← Finset.sum_add_distrib]
              have hpt' (p : CylPlaq L N) : (if (∃ m : Fin 4, a = plaqEdge p m) then (0 : ℝ) else u a) +
                  (if (∃ m : Fin 4, a = plaqEdge p m) then u a else 0) = u a := by split_ifs <;> ring
              simp_rw [hpt', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
            linarith
          have hinf : (∑ p : CylPlaq L N, ∑ m : Fin 4, u (plaqEdge p m) * cylPlaqInfluence L N β p m a) =
              4 * ∑ e : CylEdge L N, u e * cylBlockEdgeInfluence L N β e a := by
            have hrhs : (4 : ℝ) * ∑ e : CylEdge L N, u e * cylBlockEdgeInfluence L N β e a =
                ∑ e : CylEdge L N, ∑ p : CylPlaq L N, ∑ m : Fin 4,
                  if plaqEdge p m = e then u e * cylPlaqInfluence L N β p m a else 0 := by
              unfold cylBlockEdgeInfluence
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
            rw [hrhs]; symm; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hpt (e : CylEdge L N) : (if plaqEdge p m = e then u e * cylPlaqInfluence L N β p m a else 0) =
                if e = plaqEdge p m then u (plaqEdge p m) * cylPlaqInfluence L N β p m a else 0 := by
              by_cases h : e = plaqEdge p m
              · subst h; simp
              · rw [if_neg (Ne.symm h), if_neg h]
            simp_rw [hpt]; simp
          rw [hsum, hinf]; dsimp only [b_plaqScanWeight, MP, lam]; field_simp [hMP_pos.ne']
  have hscan_sum {u : CylEdge L N → ℝ} (hu : ∀ a, 0 ≤ u a) :
      (∑ a : CylEdge L N, b_plaqScanWeight β u a) ≤ (1 - lam * (1 - q)) * ∑ a : CylEdge L N, u a := by
    unfold b_plaqScanWeight
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have hinner (e : CylEdge L N) : (∑ a : CylEdge L N, u e * cylBlockEdgeInfluence L N β e a) ≤ u e * q := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (cylBlockEdgeInfluence_row_le hβ hβhalf heps hc6 e) (hu e)
    have hsum_le : (∑ e : CylEdge L N, ∑ a : CylEdge L N, u e * cylBlockEdgeInfluence L N β e a) ≤ (∑ e, u e) * q :=
      (Finset.sum_le_sum fun e _ => hinner e).trans_eq (Finset.sum_mul ..).symm
    have := mul_le_mul_of_nonneg_left hsum_le hlam_pos.le
    dsimp [lam, MP]; linarith
  let P := b_plaqDomProfile β B w
  have hP_bounds : ∀ k e, 0 ≤ P k e ∧ P (k + 1) e ≤ P k e := by
    intro k; induction k with
    | zero =>
      intro e; dsimp only [P, b_plaqDomProfile]; rw [← Finset.sum_mul]
      refine ⟨div_nonneg hB h1q.le, ?_⟩
      have hrow_e := cylBlockEdgeInfluence_row_le (L := L) (N := N) hβ hβhalf heps hc6 e
      have hmul := mul_le_mul_of_nonneg_right hrow_e (div_nonneg hB h1q.le)
      have hid : B + q * (B / (1 - q)) = B / (1 - q) := by field_simp [h1q.ne']; ring
      change w e + (∑ a, cylBlockEdgeInfluence L N β e a) * (B / (1 - q)) ≤ B / (1 - q)
      linarith [hwB e, hmul, hid]
    | succ k ih =>
      intro e; dsimp only [P, b_plaqDomProfile]
      refine ⟨add_nonneg (hw e) (Finset.sum_nonneg fun a _ => mul_nonneg (cylBlockEdgeInfluence_nonneg hβ hβhalf heps hc6 e a) (ih a).1),
        add_le_add le_rfl (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih a).2 (cylBlockEdgeInfluence_nonneg hβ hβhalf heps hc6 e a))⟩
  have hP_decay : ∀ k e,
      (∀ a, w a ≠ 0 → k ≤ Int.natAbs ((e.1.val : ℤ) - (a.1.val : ℤ))) → P k e ≤ q ^ k * (B / (1 - q)) := by
    intro k; induction k with
    | zero => intro e _; dsimp only [P, b_plaqDomProfile, q]; simp
    | succ k ih =>
      intro e hdist
      have hwe : w e = 0 := by by_contra hne; have := hdist e hne; simp at this
      dsimp only [P, b_plaqDomProfile]; rw [hwe, zero_add]
      have hterm (a : CylEdge L N) :
          cylBlockEdgeInfluence L N β e a * b_plaqDomProfile β B w k a ≤
            cylBlockEdgeInfluence L N β e a * (q ^ k * (B / (1 - q))) := by
        by_cases hpos : 0 < cylBlockEdgeInfluence L N β e a
        · have hstep := cylBlockEdgeInfluence_step_time hβ hβhalf heps hc6 hpos
          refine mul_le_mul_of_nonneg_left (ih a fun b hwb => ?_) hpos.le
          have h1 := hdist b hwb; omega
        · have hz : cylBlockEdgeInfluence L N β e a = 0 :=
            le_antisymm (not_lt.mp hpos) (cylBlockEdgeInfluence_nonneg hβ hβhalf heps hc6 e a)
          simp [hz]
      calc ∑ a, cylBlockEdgeInfluence L N β e a * b_plaqDomProfile β B w k a
          ≤ ∑ a, cylBlockEdgeInfluence L N β e a * (q ^ k * (B / (1 - q))) := Finset.sum_le_sum fun a _ => hterm a
        _ = (∑ a, cylBlockEdgeInfluence L N β e a) * (q ^ k * (B / (1 - q))) := (Finset.sum_mul ..).symm
        _ ≤ q * (q ^ k * (B / (1 - q))) :=
              mul_le_mul_of_nonneg_right (cylBlockEdgeInfluence_row_le hβ hβhalf heps hc6 e)
                (mul_nonneg (pow_nonneg hq0 k) (div_nonneg hB h1q.le))
        _ = q ^ (k + 1) * (B / (1 - q)) := by rw [pow_succ']; ring
  -- Single-step block covariance bound (`36 * (lam * ∑ u e * w e)` exact cancellation!)
  have hpair_scan {u : CylEdge L N → ℝ} (hu : ∀ e, 0 ≤ u e) {H : CylConfig L N → ℝ}
      (cH : Continuous H) (hh : CylFrobLip u H) :
      |(∫ U, H U * G U ∂cylLaw L N β) - (∫ U, cylPlaqScan β H U * G U ∂cylLaw L N β)| ≤
        36 * (lam * ∑ e : CylEdge L N, u e * w e) := by
    let μ := cylLaw L N β
    haveI : IsProbabilityMeasure μ := cylLaw_probability L N β
    have h4diff {u0 : CylEdge L N → ℝ} (hu0 : ∀ e, 0 ≤ u0 e) {H0 : CylConfig L N → ℝ}
        (hh0 : CylFrobLip u0 H0) (p : CylPlaq L N) (U : CylConfig L N) (v1 v2 : Fin 4 → G3) :
        |H0 (plaqUpdate U p v1) - H0 (plaqUpdate U p v2)| ≤ 3 * ∑ m : Fin 4, u0 (plaqEdge p m) := by
      let W0 := plaqUpdate U p v2
      let W1 := Function.update W0 (plaqEdge p 0) (v1 0)
      let W2 := Function.update W1 (plaqEdge p 1) (v1 1)
      let W3 := Function.update W2 (plaqEdge p 2) (v1 2)
      let W4 := Function.update W3 (plaqEdge p 3) (v1 3)
      have hW4 : W4 = plaqUpdate U p v1 := by
        funext e
        by_cases he : ∃ m : Fin 4, e = plaqEdge p m
        · rcases he with ⟨m, rfl⟩
          have hinj := plaqEdge_injective hL1 p
          rw [plaqUpdate_at_edge hL1]; dsimp only [W4, W3, W2, W1]
          match m with
          | 0 =>
            rw [Function.update_of_ne (hinj.ne (by decide)), Function.update_of_ne (hinj.ne (by decide)),
              Function.update_of_ne (hinj.ne (by decide)), Function.update_self]
          | 1 =>
            rw [Function.update_of_ne (hinj.ne (by decide)), Function.update_of_ne (hinj.ne (by decide)),
              Function.update_self]
          | 2 =>
            rw [Function.update_of_ne (hinj.ne (by decide)), Function.update_self]
          | 3 =>
            rw [Function.update_self]
        · push Not at he
          rw [plaqUpdate_of_ne _ _ _ he]; dsimp [W4, W3, W2, W1, W0]
          rw [Function.update_of_ne (he 3), Function.update_of_ne (he 2),
            Function.update_of_ne (he 1), Function.update_of_ne (he 0), plaqUpdate_of_ne _ _ _ he]
      have d0 : |H0 W1 - H0 W0| ≤ 3 * u0 (plaqEdge p 0) :=
        (hh0 _ W0 (v1 0)).trans (by nlinarith [su3_frobenius_diam_le_three (v1 0) (W0 (plaqEdge p 0)), hu0 (plaqEdge p 0)])
      have d1 : |H0 W2 - H0 W1| ≤ 3 * u0 (plaqEdge p 1) :=
        (hh0 _ W1 (v1 1)).trans (by nlinarith [su3_frobenius_diam_le_three (v1 1) (W1 (plaqEdge p 1)), hu0 (plaqEdge p 1)])
      have d2 : |H0 W3 - H0 W2| ≤ 3 * u0 (plaqEdge p 2) :=
        (hh0 _ W2 (v1 2)).trans (by nlinarith [su3_frobenius_diam_le_three (v1 2) (W2 (plaqEdge p 2)), hu0 (plaqEdge p 2)])
      have d3 : |H0 W4 - H0 W3| ≤ 3 * u0 (plaqEdge p 3) :=
        (hh0 _ W3 (v1 3)).trans (by nlinarith [su3_frobenius_diam_le_three (v1 3) (W3 (plaqEdge p 3)), hu0 (plaqEdge p 3)])
      rw [← hW4, Fin.sum_univ_four]
      linarith [abs_sub_le (H0 W4) (H0 W3) (H0 W0), abs_sub_le (H0 W3) (H0 W2) (H0 W0), abs_sub_le (H0 W2) (H0 W1) (H0 W0)]
    have hstep (p : CylPlaq L N) :
        |(∫ U, H U * G U ∂μ) - (∫ U, cylPlaqHeatBathUpdate β p H U * G U ∂μ)| ≤
          36 * ∑ m : Fin 4, u (plaqEdge p m) * w (plaqEdge p m) := by
      have hstat : ∫ U, cylPlaqHeatBathUpdate β p (fun W => H W * G W) U ∂μ = ∫ U, H U * G U ∂μ :=
        cylPlaqHeatBathUpdate_stationary hL1 β p (show Continuous (fun W => H W * G W) from cH.mul cG)
      have hstat2 : ∫ U, cylPlaqHeatBathUpdate β p H U * G U ∂μ =
          ∫ U, cylPlaqHeatBathUpdate β p H U * cylPlaqHeatBathUpdate β p G U ∂μ := by
        have hconst (U : CylConfig L N) :
            cylPlaqHeatBathUpdate β p (fun W => cylPlaqHeatBathUpdate β p H W * G W) U =
              cylPlaqHeatBathUpdate β p H U * cylPlaqHeatBathUpdate β p G U := by
          have hfix (x : Fin 4 → G3) : cylPlaqHeatBathUpdate β p H (plaqUpdate U p x) = cylPlaqHeatBathUpdate β p H U := by
            unfold cylPlaqHeatBathUpdate cylPlaqHeatBath; simp_rw [plaqUpdate_idem hL1]
          change (∫ x, cylPlaqHeatBathUpdate β p H (plaqUpdate U p x) * G (plaqUpdate U p x) ∂cylPlaqHeatBath β U p) = _
          simp_rw [hfix, integral_const_mul]; rfl
        have hst := cylPlaqHeatBathUpdate_stationary hL1 β p
          (show Continuous (fun W => cylPlaqHeatBathUpdate β p H W * G W) from (cylPlaqHeatBathUpdate_continuous β p cH).mul cG)
        simp_rw [hconst] at hst; exact hst.symm
      have hiA : Integrable (fun U => cylPlaqHeatBathUpdate β p (fun W => H W * G W) U) μ :=
        b_cont_int_of μ (cylPlaqHeatBathUpdate_continuous β p (cH.mul cG))
      have hiB : Integrable (fun U => cylPlaqHeatBathUpdate β p H U * cylPlaqHeatBathUpdate β p G U) μ :=
        b_cont_int_of μ ((cylPlaqHeatBathUpdate_continuous β p cH).mul (cylPlaqHeatBathUpdate_continuous β p cG))
      rw [← hstat, hstat2, ← integral_sub hiA hiB]
      calc |∫ U, (cylPlaqHeatBathUpdate β p (fun W => H W * G W) U - cylPlaqHeatBathUpdate β p H U * cylPlaqHeatBathUpdate β p G U) ∂μ|
          ≤ ∫ U, |cylPlaqHeatBathUpdate β p (fun W => H W * G W) U - cylPlaqHeatBathUpdate β p H U * cylPlaqHeatBathUpdate β p G U| ∂μ :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _U, 36 * ∑ m : Fin 4, u (plaqEdge p m) * w (plaqEdge p m) ∂μ := by
              refine integral_mono (b_cont_int_of μ (((cylPlaqHeatBathUpdate_continuous β p (cH.mul cG)).sub
                ((cylPlaqHeatBathUpdate_continuous β p cH).mul (cylPlaqHeatBathUpdate_continuous β p cG))).abs))
                (integrable_const _) fun U => ?_
              let ν := cylPlaqHeatBath β U p
              let f1 : (Fin 4 → G3) → ℝ := fun x => H (plaqUpdate U p x)
              let g1 : (Fin 4 → G3) → ℝ := fun x => G (plaqUpdate U p x)
              have cf1 : Continuous f1 := cH.comp (plaqUpdate_continuous_right U p)
              have cg1 : Continuous g1 := cG.comp (plaqUpdate_continuous_right U p)
              have hcov_id : (∫ x, f1 x * g1 x ∂ν) - (∫ x, f1 x ∂ν) * (∫ x, g1 x ∂ν) =
                  ∫ x, (f1 x - H U) * (g1 x - ∫ y, g1 y ∂ν) ∂ν := by
                have hpt (x : Fin 4 → G3) : (f1 x - H U) * (g1 x - ∫ y, g1 y ∂ν) =
                    ((f1 x * g1 x - (∫ y, g1 y ∂ν) * f1 x) - H U * g1 x) + H U * (∫ y, g1 y ∂ν) := by ring
                simp_rw [hpt]
                have j1 : Integrable (fun x => f1 x * g1 x) ν := b_cont_int_of ν (cf1.mul cg1)
                have j2 : Integrable (fun x => (∫ y, g1 y ∂ν) * f1 x) ν := b_cont_int_of ν (continuous_const.mul cf1)
                have j12 : Integrable (fun x => f1 x * g1 x - (∫ y, g1 y ∂ν) * f1 x) ν := j1.sub j2
                have j3 : Integrable (fun x => H U * g1 x) ν := b_cont_int_of ν (continuous_const.mul cg1)
                have j123 : Integrable (fun x => (f1 x * g1 x - (∫ y, g1 y ∂ν) * f1 x) - H U * g1 x) ν := j12.sub j3
                rw [integral_add j123 (integrable_const _), integral_sub j12 j3, integral_sub j1 j2,
                  integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]; ring
              change |(∫ x, f1 x * g1 x ∂ν) - (∫ x, f1 x ∂ν) * (∫ x, g1 x ∂ν)| ≤ _
              rw [hcov_id]
              have hU_eq : plaqUpdate U p (fun m => U (plaqEdge p m)) = U := by
                funext e
                by_cases he : ∃ m : Fin 4, e = plaqEdge p m
                · rcases he with ⟨m, rfl⟩; rw [plaqUpdate_at_edge hL1]
                · push Not at he; rw [plaqUpdate_of_ne _ _ _ he]
              calc |∫ x, (f1 x - H U) * (g1 x - ∫ y, g1 y ∂ν) ∂ν|
                  ≤ ∫ x, |(f1 x - H U) * (g1 x - ∫ y, g1 y ∂ν)| ∂ν := abs_integral_le_integral_abs
                _ ≤ ∫ _x, 36 * ∑ m : Fin 4, u (plaqEdge p m) * w (plaqEdge p m) ∂ν := integral_mono
                      (b_cont_int_of ν (((cf1.sub continuous_const).mul (cg1.sub continuous_const)).abs))
                      (integrable_const _) fun x => by
                        rw [abs_mul]
                        have hf1 : |f1 x - H U| ≤ 3 * ∑ m : Fin 4, u (plaqEdge p m) := by
                          dsimp only [f1]
                          conv_lhs => arg 1; arg 2; rw [← hU_eq]
                          exact h4diff hu hh p U x (fun m => U (plaqEdge p m))
                        have hg1 : |g1 x - ∫ y, g1 y ∂ν| ≤ 12 * w (plaqEdge p 0) := by
                          have hsub : g1 x - ∫ y, g1 y ∂ν = ∫ y, (g1 x - g1 y) ∂ν := by
                            rw [integral_sub (integrable_const _) (b_cont_int_of ν cg1), integral_const, probReal_univ, one_smul]
                          rw [hsub]
                          have hsum_w : (3 * ∑ m : Fin 4, w (plaqEdge p m)) = 12 * w (plaqEdge p 0) := by
                            rw [Fin.sum_univ_four, hw_slice p 1 0, hw_slice p 2 0, hw_slice p 3 0]; ring
                          calc |∫ y, (g1 x - g1 y) ∂ν| ≤ ∫ y, |g1 x - g1 y| ∂ν := abs_integral_le_integral_abs
                            _ ≤ ∫ _y, 12 * w (plaqEdge p 0) ∂ν := integral_mono
                                  (b_cont_int_of ν ((continuous_const.sub cg1).abs)) (integrable_const _) fun y => by
                                    rw [← hsum_w]; exact h4diff hw hg p U x y
                            _ = 12 * w (plaqEdge p 0) := by rw [integral_const, probReal_univ, one_smul]
                        have hprod_eq : (3 * ∑ m : Fin 4, u (plaqEdge p m)) * (12 * w (plaqEdge p 0)) =
                            36 * ∑ m : Fin 4, u (plaqEdge p m) * w (plaqEdge p m) := by
                          rw [Fin.sum_univ_four, Fin.sum_univ_four, hw_slice p 1 0, hw_slice p 2 0, hw_slice p 3 0]; ring
                        calc |f1 x - H U| * |g1 x - ∫ y, g1 y ∂ν|
                            ≤ (3 * ∑ m : Fin 4, u (plaqEdge p m)) * (12 * w (plaqEdge p 0)) :=
                                mul_le_mul hf1 hg1 (abs_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ => hu _))
                          _ = 36 * ∑ m : Fin 4, u (plaqEdge p m) * w (plaqEdge p m) := hprod_eq
                _ = 36 * ∑ m : Fin 4, u (plaqEdge p m) * w (plaqEdge p m) := by rw [integral_const, probReal_univ, one_smul]
        _ = 36 * ∑ m : Fin 4, u (plaqEdge p m) * w (plaqEdge p m) := by rw [integral_const, probReal_univ, one_smul]
    have havg : (∫ U, H U * G U ∂μ) - (∫ U, cylPlaqScan β H U * G U ∂μ) =
        MP⁻¹ * ∑ p : CylPlaq L N, ((∫ U, H U * G U ∂μ) - (∫ U, cylPlaqHeatBathUpdate β p H U * G U ∂μ)) := by
      have hrhs : (∫ U, cylPlaqScan β H U * G U ∂μ) =
          MP⁻¹ * ∑ p : CylPlaq L N, ∫ U, cylPlaqHeatBathUpdate β p H U * G U ∂μ := by
        have hpt (U : CylConfig L N) : cylPlaqScan β H U * G U =
            MP⁻¹ * ∑ p : CylPlaq L N, cylPlaqHeatBathUpdate β p H U * G U := by unfold cylPlaqScan; rw [mul_assoc, Finset.sum_mul]
        simp_rw [hpt]
        have hi (p : CylPlaq L N) : Integrable (fun U => cylPlaqHeatBathUpdate β p H U * G U) μ :=
          b_cont_int_of μ ((cylPlaqHeatBathUpdate_continuous β p cH).mul cG)
        rw [integral_const_mul, integral_finsetSum Finset.univ fun p _ => hi p]
      rw [hrhs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hMP_pos.ne']
    have hcov4 : (∑ p : CylPlaq L N, ∑ m : Fin 4, u (plaqEdge p m) * w (plaqEdge p m)) =
        4 * ∑ e : CylEdge L N, u e * w e := by
      have h1 : (∑ e : CylEdge L N, (4 : ℝ) * (u e * w e)) =
          ∑ e : CylEdge L N, ∑ p : CylPlaq L N, ∑ m : Fin 4,
            if plaqEdge p m = e then u e * w e else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        have hpt (p : CylPlaq L N) (m : Fin 4) : (if plaqEdge p m = e then u e * w e else 0) =
            (if plaqEdge p m = e then (1 : ℝ) else 0) * (u e * w e) := by split_ifs <;> ring
        simp_rw [hpt, ← Finset.sum_mul, plaq_cover_four e]
      rw [Finset.mul_sum, h1]; symm; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hpt (e : CylEdge L N) : (if plaqEdge p m = e then u e * w e else 0) =
          if e = plaqEdge p m then u (plaqEdge p m) * w (plaqEdge p m) else 0 := by
        by_cases h : e = plaqEdge p m
        · subst h; simp
        · rw [if_neg (Ne.symm h), if_neg h]
      simp_rw [hpt]; simp
    rw [havg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hMP_pos.le)]
    calc MP⁻¹ * |∑ p : CylPlaq L N, ((∫ U, H U * G U ∂μ) - (∫ U, cylPlaqHeatBathUpdate β p H U * G U ∂μ))|
        ≤ MP⁻¹ * ∑ p : CylPlaq L N, (36 * ∑ m : Fin 4, u (plaqEdge p m) * w (plaqEdge p m)) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => hstep p))
              (inv_nonneg.mpr hMP_pos.le)
      _ = 36 * (lam * ∑ e : CylEdge L N, u e * w e) := by
            rw [← Finset.mul_sum, hcov4]; dsimp only [lam]; ring
  let pr := P d
  have hpr_nn : ∀ e, 0 ≤ pr e := fun e => (hP_bounds d e).1
  have hcomp : ∀ e, w e + ∑ a : CylEdge L N, cylBlockEdgeInfluence L N β e a * pr a ≤ pr e := fun e => (hP_bounds d e).2
  have hscan_budget (u : CylEdge L N → ℝ) (hu : ∀ e, 0 ≤ u e) :
      lam * (∑ e, u e * w e) ≤ (∑ e, u e * pr e) - (∑ e, b_plaqScanWeight β u e * pr e) := by
    have hexp : (∑ e, b_plaqScanWeight β u e * pr e) =
        (1 - lam) * (∑ e, u e * pr e) + lam * ∑ e, u e * (∑ a, cylBlockEdgeInfluence L N β e a * pr a) := by
      unfold b_plaqScanWeight
      change (∑ e, ((1 - lam) * u e + lam * ∑ a, u a * cylBlockEdgeInfluence L N β a e) * pr e) = _
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      congr 1; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [hexp]
    have hdiff : (∑ e, u e * pr e) - ((1 - lam) * (∑ e, u e * pr e) +
        lam * ∑ e, u e * (∑ a, cylBlockEdgeInfluence L N β e a * pr a)) =
        lam * ∑ e, u e * (pr e - ∑ a, cylBlockEdgeInfluence L N β e a * pr a) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hdiff]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (by linarith [hcomp e]) (hu e)) hlam_pos.le
  let T := fun n : ℕ => (cylPlaqScan β)^[n] F
  let ρ : ℝ := 1 - lam * (1 - q)
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; nlinarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith [mul_pos hlam_pos h1q]
  have hscan_nn (u : CylEdge L N → ℝ) (hu : ∀ e, 0 ≤ u e) (a : CylEdge L N) : 0 ≤ b_plaqScanWeight β u a := by
    unfold b_plaqScanWeight
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hlam_le1) (hu a))
      (mul_nonneg hlam_pos.le (Finset.sum_nonneg fun e _ => mul_nonneg (hu e) (cylBlockEdgeInfluence_nonneg hβ hβhalf heps hc6 e a)))
  have htel (n : ℕ) : ∃ u : CylEdge L N → ℝ, (∀ e, 0 ≤ u e) ∧
      (∑ e, u e) ≤ ρ ^ n * (∑ e, v e) ∧ Continuous (T n) ∧ CylFrobLip u (T n) ∧
      |(∫ U, F U * G U ∂cylLaw L N β) - (∫ U, T n U * G U ∂cylLaw L N β)| ≤
        36 * ((∑ e, v e * pr e) - (∑ e, u e * pr e)) := by
    induction n with
    | zero => exact ⟨v, hv, by simp, cF, hf, by simp [T]⟩
    | succ n ih =>
      obtain ⟨u, hu, hsum_u, cTn, hlip_u, hpair_u⟩ := ih
      rw [show T (n + 1) = cylPlaqScan β (T n) from Function.iterate_succ_apply' ..]
      refine ⟨b_plaqScanWeight β u, hscan_nn u hu, ?_,
        continuous_const.mul (continuous_finsetSum _ fun p _ => cylPlaqHeatBathUpdate_continuous β p cTn),
        hscan_lip hu cTn hlip_u, ?_⟩
      · calc ∑ e, b_plaqScanWeight β u e ≤ ρ * ∑ e, u e := hscan_sum hu
          _ ≤ ρ * (ρ ^ n * ∑ e, v e) := mul_le_mul_of_nonneg_left hsum_u hρ0
          _ = ρ ^ (n + 1) * ∑ e, v e := by rw [pow_succ']; ring
      · linarith [hpair_scan hu cTn hlip_u, hscan_budget u hu,
          abs_sub_le (∫ U, F U * G U ∂cylLaw L N β) (∫ U, T n U * G U ∂cylLaw L N β)
            (∫ U, cylPlaqScan β (T n) U * G U ∂cylLaw L N β)]
  have hstat_scan (H : CylConfig L N → ℝ) (cH : Continuous H) :
      ∫ U, cylPlaqScan β H U ∂cylLaw L N β = ∫ U, H U ∂cylLaw L N β := by
    unfold cylPlaqScan
    rw [integral_const_mul, integral_finsetSum _ fun p _ => b_cont_int_of _ (cylPlaqHeatBathUpdate_continuous β p cH)]
    simp_rw [cylPlaqHeatBathUpdate_stationary hL1 β _ cH, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hMP_pos.ne' _
  have hmean_T (n : ℕ) : ∫ U, T n U ∂cylLaw L N β = ∫ U, F U ∂cylLaw L N β := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨_, _, _, cTn, _, _⟩ := htel n
      rw [show T (n + 1) = cylPlaqScan β (T n) from Function.iterate_succ_apply' .., hstat_scan (T n) cTn, ih]
  have hosc_bound {u : CylEdge L N → ℝ} (hu : ∀ e, 0 ≤ u e) {H : CylConfig L N → ℝ} (hh : CylFrobLip u H)
      (U W : CylConfig L N) : |H U - H W| ≤ 3 * ∑ e : CylEdge L N, u e := by
    classical
    have hfin (s : Finset (CylEdge L N)) : ∀ U₁ U₂ : CylConfig L N, (∀ e, e ∉ s → U₁ e = U₂ e) →
        |H U₁ - H U₂| ≤ 3 * ∑ e ∈ s, u e := by
      induction s using Finset.induction_on with
      | empty => intro U₁ U₂ heq; rw [show U₁ = U₂ from funext fun e => heq e (Finset.notMem_empty e), sub_self, abs_zero, Finset.sum_empty, mul_zero]
      | insert a s ha ih =>
        intro U₁ U₂ heq
        let Umid := Function.update U₁ a (U₂ a)
        have h1 : |H U₁ - H Umid| ≤ 3 * u a := by
          rw [abs_sub_comm]
          exact (hh a U₁ (U₂ a)).trans (by nlinarith [su3_frobenius_diam_le_three (U₂ a) (U₁ a), hu a])
        have h2 : |H Umid - H U₂| ≤ 3 * ∑ e ∈ s, u e := ih Umid U₂ fun e he => by
          by_cases hae : e = a
          · subst hae; simp [Umid]
          · rw [show Umid e = U₁ e from Function.update_of_ne hae _ _]; exact heq e (by simp [hae, he])
        rw [Finset.sum_insert ha, mul_add]
        exact (abs_sub_le (H U₁) (H Umid) (H U₂)).trans (add_le_add h1 h2)
    exact hfin Finset.univ U W fun e he => absurd (Finset.mem_univ e) he
  let meanF := ∫ U, F U ∂cylLaw L N β
  have hdiff_mean (n : ℕ) (U : CylConfig L N) : |T n U - meanF| ≤ 3 * (ρ ^ n * ∑ e, v e) := by
    obtain ⟨u, hu, hsum_u, cTn, hlip_u, _⟩ := htel n
    have hsub : T n U - meanF = ∫ W, (T n U - T n W) ∂cylLaw L N β := by
      rw [integral_sub (integrable_const _) (b_cont_int_of _ cTn), integral_const, probReal_univ, one_smul, hmean_T n]
    rw [hsub]
    calc |∫ W, (T n U - T n W) ∂cylLaw L N β|
        ≤ ∫ W, |T n U - T n W| ∂cylLaw L N β := abs_integral_le_integral_abs
      _ ≤ ∫ _W, 3 * ∑ e, u e ∂cylLaw L N β :=
            integral_mono (b_cont_int_of _ ((continuous_const.sub cTn).abs)) (integrable_const _) fun W => hosc_bound hu hlip_u U W
      _ = 3 * ∑ e, u e := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ 3 * (ρ ^ n * ∑ e, v e) := mul_le_mul_of_nonneg_left hsum_u (by norm_num)
  have hlim : Tendsto (fun n => ∫ U, T n U * G U ∂cylLaw L N β) atTop (𝓝 (meanF * ∫ U, G U ∂cylLaw L N β)) := by
    rw [← integral_const_mul]
    let B_dom := |meanF| + 3 * ∑ e, v e
    refine tendsto_integral_of_dominated_convergence (fun U => B_dom * |G U|)
      (fun n => by obtain ⟨_, _, _, cTn, _, _⟩ := htel n; exact (cTn.mul cG).aestronglyMeasurable)
      ((b_cont_int_of _ cG.abs).const_mul B_dom)
      (fun n => ae_of_all _ fun U => by
        have h1 := hdiff_mean n U
        have hp1 : ρ ^ n ≤ 1 := pow_le_one₀ hρ0 hρ1.le
        have hsum_nn : 0 ≤ ∑ e, v e := Finset.sum_nonneg fun e _ => hv e
        have hT_le : |T n U| ≤ B_dom := by have := abs_add_le (T n U - meanF) meanF; rw [sub_add_cancel] at this; dsimp [B_dom]; nlinarith
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right hT_le (abs_nonneg _))
      (ae_of_all _ fun U => by
        have hten : Tendsto (fun n => T n U) atTop (𝓝 meanF) := by
          rw [tendsto_iff_dist_tendsto_zero]
          refine squeeze_zero (fun _ => dist_nonneg) (fun n => by simpa [Real.dist_eq] using hdiff_mean n U) ?_
          simpa only [zero_mul, mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (∑ e, v e)).const_mul 3
        exact hten.mul_const (G U))
  have hcov_le : |cylCov L N β F G| ≤ 36 * ∑ e : CylEdge L N, v e * pr e := by
    unfold cylCov
    refine le_of_tendsto (((tendsto_const_nhds (x := ∫ U, F U * G U ∂cylLaw L N β)).sub hlim).abs) ?_
    filter_upwards with n
    obtain ⟨u, hu, _, _, _, hpair_u⟩ := htel n
    exact hpair_u.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Finset.sum_nonneg fun e _ => mul_nonneg (hu e) (hpr_nn e))) (by norm_num))
  calc |cylCov L N β F G|
      ≤ 36 * ∑ e : CylEdge L N, v e * pr e := hcov_le
    _ ≤ 36 * ∑ e : CylEdge L N, v e * (q ^ d * (B / (1 - q))) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => by
          by_cases hve : v e = 0
          · simp [hve]
          · exact mul_le_mul_of_nonneg_left (hP_decay d e fun a hwa => hsep e a hve hwa) (hv e)) (by norm_num)
    _ = 36 * (∑ e : CylEdge L N, v e) * (B / (1 - q)) * q ^ d := by rw [← Finset.sum_mul]; ring

/-- Uniform-in-`L ≥ 3` exponential decay of centered autocorrelations at rate `blockDSPlaqAlpha β`
for every Frobenius-Lipschitz physical slice observable (`451 / 1000 ≤ β ≤ 467 / 1000`). -/
theorem su3_block_ds_slice_autocorr_decay_of_lip {L : ℕ+} (hL : 2 < L.val)
    {β : ℝ} (hbl : (451 / 1000 : ℝ) ≤ β) (hbh : β ≤ (467 / 1000 : ℝ))
    (a : V (SU3Transfer.Slice L)) (ha : a ∈ SU3Transfer.physicalSlices L)
    {B : ℝ} (hB : 0 ≤ B)
    (hLip : ∀ (xi : SU3Transfer.Space L × Fin 3) (U : SU3Transfer.Slice L) (g : G3),
      |a (Function.update U xi g) - a U| ≤ B * ‖su3Mat g - su3Mat (U xi)‖) :
    let Ω := ground L β (by linarith)
    ∃ C : ℝ, ∀ d : ℕ,
      ⟪centeredSliceVector a Ω, ((normalizedHilbert L β) ^ d) (centeredSliceVector a Ω)⟫_ℝ ≤
        C * (blockDSPlaqAlpha β) ^ d := by
  intro Ω
  have hβ : 0 < β := by linarith
  let C : ℝ := 36 * ((Fintype.card (SU3Transfer.Space L × Fin 3) : ℝ) * B) * (B / (1 - blockDSPlaqAlpha β))
  refine ⟨C, fun d => ?_⟩
  refine le_of_tendsto (cyl_cov_tendsto_spectral β hβ a ha d) ?_
  filter_upwards with m
  let N := 2 * (m + 1) + d
  let t1 : Fin (N + 1) := ⟨m + 1, by omega⟩
  let t2 : Fin (N + 1) := ⟨m + 1 + d, by omega⟩
  let v : CylEdge L N → ℝ := fun e => if e.1 = t1 then B else 0
  let w : CylEdge L N → ℝ := fun e => if e.1 = t2 then B else 0
  have hF_lip : CylFrobLip v (fun U : CylConfig L N => a (cylSlice U t1)) := fun e U g => by
    by_cases he : e.1 = t1
    · simp only [v, if_pos he]
      have hsl : cylSlice (Function.update U e g) t1 = Function.update (cylSlice U t1) e.2 g := by
        funext yi; by_cases hy : yi = e.2
        · subst hy; have hEq : (t1, e.2) = e := Prod.ext he.symm rfl; simp [cylSlice, hEq]
        · have hne : (t1, yi) ≠ e := fun h => hy (congrArg Prod.snd h)
          simp [cylSlice, Function.update_of_ne hne, hy]
      rw [hsl]
      have := hLip e.2 (cylSlice U t1) g
      have heqU : cylSlice U t1 e.2 = U e := by dsimp [cylSlice]; rw [← he]
      rwa [heqU] at this
    · simp only [v, if_neg he, zero_mul]
      have hsame : cylSlice (Function.update U e g) t1 = cylSlice U t1 := by
        funext xi; exact Function.update_of_ne (fun h : (t1, xi) = e => he (congrArg Prod.fst h).symm) _ _
      rw [hsame, sub_self, abs_zero]
  have hG_lip : CylFrobLip w (fun U : CylConfig L N => a (cylSlice U t2)) := fun e U g => by
    by_cases he : e.1 = t2
    · simp only [w, if_pos he]
      have hsl : cylSlice (Function.update U e g) t2 = Function.update (cylSlice U t2) e.2 g := by
        funext yi; by_cases hy : yi = e.2
        · subst hy; have hEq : (t2, e.2) = e := Prod.ext he.symm rfl; simp [cylSlice, hEq]
        · have hne : (t2, yi) ≠ e := fun h => hy (congrArg Prod.snd h)
          simp [cylSlice, Function.update_of_ne hne, hy]
      rw [hsl]
      have := hLip e.2 (cylSlice U t2) g
      have heqU : cylSlice U t2 e.2 = U e := by dsimp [cylSlice]; rw [← he]
      rwa [heqU] at this
    · simp only [w, if_neg he, zero_mul]
      have hsame : cylSlice (Function.update U e g) t2 = cylSlice U t2 := by
        funext xi; exact Function.update_of_ne (fun h : (t2, xi) = e => he (congrArg Prod.fst h).symm) _ _
      rw [hsame, sub_self, abs_zero]
  have hcl := su3_block_ds_cyl_temporal_clustering hL hbl hbh hB
    (fun e => by dsimp [v]; split_ifs <;> linarith)
    (fun e => by dsimp [w]; split_ifs <;> linarith)
    (fun e => by dsimp [w]; split_ifs <;> linarith)
    (fun p m₁ m₂ => by dsimp only [w]; rw [plaqEdge_time, plaqEdge_time])
    (a.continuous.comp (cylSlice_continuous L N t1))
    (a.continuous.comp (cylSlice_continuous L N t2))
    hF_lip hG_lip d fun e a' hve hwa' => by
      have he1 : e.1 = t1 := by by_contra h; exact hve (by simp [v, h])
      have ha2 : a'.1 = t2 := by by_contra h; exact hwa' (by simp [w, h])
      rw [he1, ha2]; dsimp [t1, t2]; omega
  have hsum_v : (∑ e : CylEdge L N, v e) = (Fintype.card (SU3Transfer.Space L × Fin 3) : ℝ) * B := by
    rw [Fintype.sum_prod_type]
    have hinner (t : Fin (N + 1)) : (∑ xi : SU3Transfer.Space L × Fin 3, v (t, xi)) =
        if t = t1 then (Fintype.card (SU3Transfer.Space L × Fin 3) : ℝ) * B else 0 := by
      by_cases ht : t = t1 <;> simp [v, ht, Finset.sum_const]
    simp_rw [hinner]; simp
  rw [hsum_v] at hcl
  exact (le_abs_self _).trans hcl

/-- Combined unified contraction rate on `0 < β ≤ 467 / 1000`:
uses single-link `su3RowW1Tight β` on `0 < β ≤ 451 / 1000` and true-joint 4-edge spatial-plaquette
`blockDSPlaqAlpha β` on `451 / 1000 < β ≤ 467 / 1000`! -/
noncomputable def blockDSContractionRate (β : ℝ) : ℝ :=
  if β ≤ 451 / 1000 then su3RowW1Tight β else blockDSPlaqAlpha β

private theorem b_invisible_above_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H) (hs : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ) (v z : H) (r q C : ℝ)
    (hq : 0 < q) (hr : q < r) (eigen : S v = r • v)
    (decay : ∀ n : ℕ, ⟪z, (S ^ (n + n)) z⟫_ℝ ≤ C * q ^ (n + n)) : ⟪v, z⟫_ℝ = 0 := by
  have hr₀ := hq.trans hr
  have hmul_app (A B : H →L[ℝ] H) (x : H) : (A * B) x = A (B x) := rfl
  have eigpow : ∀ n : ℕ, (S ^ n) v = r ^ n • v := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', hmul_app, ih, map_smul, eigen, smul_smul, mul_comm, pow_succ']
  have sym : ∀ n (x y : H), ⟪(S ^ n) x, y⟫_ℝ = ⟪x, (S ^ n) y⟫_ℝ := by
    intro n; induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      calc ⟪(S ^ (n + 1)) x, y⟫_ℝ
          = ⟪(S * S ^ n) x, y⟫_ℝ := by rw [pow_succ']
        _ = ⟪S ((S ^ n) x), y⟫_ℝ := rfl
        _ = ⟪(S ^ n) x, S y⟫_ℝ := hs _ _
        _ = ⟪x, (S ^ n) (S y)⟫_ℝ := ih _ _
        _ = ⟪x, (S ^ n * S) y⟫_ℝ := rfl
        _ = ⟪x, (S ^ (n + 1)) y⟫_ℝ := by rw [← pow_succ]
  have small (n : ℕ) : ⟪v, z⟫_ℝ ^ 2 ≤ (‖v‖ ^ 2 * C) * ((q / r) ^ 2) ^ n := by
    have h := norm_inner_le_norm (𝕜 := ℝ) v ((S ^ n) z)
    have overlap : ⟪v, (S ^ n) z⟫_ℝ = r ^ n * ⟪v, z⟫_ℝ := calc
      _ = ⟪(S ^ n) v, z⟫_ℝ := (sym n v z).symm
      _ = _ := by rw [eigpow, real_inner_smul_left]
    rw [overlap, Real.norm_eq_abs] at h
    have hsq := mul_self_le_mul_self (abs_nonneg _) h
    have autocorr : ‖(S ^ n) z‖ ^ 2 = ⟪z, (S ^ (n + n)) z⟫_ℝ := calc
      _ = ⟪(S ^ n) z, (S ^ n) z⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪z, (S ^ n) ((S ^ n) z)⟫_ℝ := sym n _ _
      _ = _ := by rw [← hmul_app, ← pow_add]
    rw [← sq, ← sq, sq_abs, mul_pow, mul_pow, autocorr] at hsq
    have ht := hsq.trans (mul_le_mul_of_nonneg_left (decay n) (sq_nonneg ‖v‖))
    rw [pow_add, ← sq] at ht
    rw [← pow_mul, Nat.mul_comm 2 n, pow_mul, div_pow, div_pow, ← mul_div_assoc,
      le_div_iff₀ (sq_pos_of_pos (pow_pos hr₀ n))]
    nlinarith only [ht]
  have ratio : (q / r) ^ 2 < 1 := by
    have h₁ := (div_lt_one hr₀).mpr hr
    nlinarith [div_pos hq hr₀, mul_pos (sub_pos.mpr h₁) (show 0 < 1 + q / r by positivity)]
  have hz := le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) ratio).const_mul (‖v‖ ^ 2 * C)) small
  simpa using (show ⟪v, z⟫_ℝ = 0 by nlinarith [sq_nonneg ⟪v, z⟫_ℝ])

/-- **HEADLINE THEOREM A — UNCONDITIONAL PLAQUETTE SPECTRAL MEASURE EDGE FOR ALL `0 < β ≤ 467 / 1000 = 0.467` (`∀ L ≥ 3`):**
Directly on `SU3Transfer.wilsonOperator` / `PublicWilson.wilsonLaw` for EVERY spatial box `L ≥ 3`
and EVERY `0 < β ≤ 467 / 1000` (strictly past Milestone 2C's `0.451` AND strictly past its proven
single-link failure point `23 / 50 = 0.460`!):
  `0 < -Real.log (blockDSContractionRate β) ∧ ν (Set.Iio (-Real.log (blockDSContractionRate β))) = 0`! -/
theorem su3_block_ds_plaquette_spectral_edge_at_0467 {L : ℕ+} (hL : 2 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 467 / 1000) :
    let Ω := ground L β hβ
    let ν := latticeEnergyMeasure β (centeredSliceVector (observable L) Ω)
    0 < -Real.log (blockDSContractionRate β) ∧ ν (Set.Iio (-Real.log (blockDSContractionRate β))) = 0 := by
  intro Ω ν
  unfold blockDSContractionRate
  by_cases hle : β ≤ 451 / 1000
  · rw [if_pos hle]
    exact su3_w1_tight_plaquette_spectral_edge_at_0451 (by omega) hβ hle
  · rw [if_neg hle]
    have hbl : (451 / 1000 : ℝ) ≤ β := le_of_not_ge hle
    have hrow := (blockDSPlaqAlpha_lt_one_on_0451_0467 hbl hβmax).2.2.2
    have hq0 := blockDSPlaqAlpha_pos_on_0451_0467 hbl hβmax
    obtain ⟨C, hdec⟩ := su3_block_ds_slice_autocorr_decay_of_lip hL hbl hβmax
      (observable L) observable_physical (by norm_num : (0 : ℝ) ≤ 4) (observable_frobLip L)
    exact ⟨neg_pos.mpr (Real.log_neg hq0 hrow),
      spectral_measure_edge_of_decay (observable L) observable_physical β hβ hq0 hrow hdec⟩

set_option maxHeartbeats 1200000 in
/-- **HEADLINE THEOREM B — UNCONDITIONAL FULL-HILBERT-SPACE 4D `SU(3)` SPECTRAL MASS GAP FOR ALL `0 < β ≤ 467 / 1000 = 0.467` (`∀ L ≥ 3`):**
Directly on `SU3Transfer.wilsonOperator` / `PublicWilson.wilsonLaw` via true-joint non-additive
4-edge spatial-plaquette Block Dobrushin–Shlosman contraction (`B_plaq`) for **EVERY** spatial
box `L ≥ 3`, **EVERY** `0 < β ≤ 467 / 1000 = 0.467` (strictly past Milestone 2C's `0.451` AND
strictly past single-link `W₁` breakdown at `0.460`!), and **EVERY** nonzero vacuum-orthogonal
physical eigenstate `v ∈ excitedSpace (ground L β hβ)` with `normalizedHilbert L β v = r • v` (`r > 0`):
  `0 < -Real.log (blockDSContractionRate β) ∧ -Real.log (blockDSContractionRate β) ≤ -Real.log r`! -/
theorem su3_block_ds_unconditional_spectral_mass_gap_at_0467 {L : ℕ+} (hL : 2 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 467 / 1000)
    (v : SliceHilbert L) (hv : v ∈ excitedSpace (ground L β hβ)) (hne : v ≠ 0)
    (r : ℝ) (hr : 0 < r) (eig : normalizedHilbert L β v = r • v) :
    0 < -Real.log (blockDSContractionRate β) ∧ -Real.log (blockDSContractionRate β) ≤ -Real.log r := by
  unfold blockDSContractionRate
  by_cases hle : β ≤ 451 / 1000
  · rw [if_pos hle]
    exact su3_w1_tight_unconditional_spectral_mass_gap_at_0451 (by omega) hβ hle v hv hne r hr eig
  · rw [if_neg hle]
    have hbl : (451 / 1000 : ℝ) ≤ β := le_of_not_ge hle
    let Ω := ground L β hβ
    let q := blockDSPlaqAlpha β
    have hrow : q < 1 := (blockDSPlaqAlpha_lt_one_on_0451_0467 hbl hβmax).2.2.2
    have hq0 : 0 < q := blockDSPlaqAlpha_pos_on_0451_0467 hbl hβmax
    have hmass_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hrow)
    suffices hle' : -Real.log q ≤ -Real.log r from ⟨hmass_pos, hle'⟩
    by_contra hbad; push Not at hbad
    have habove : q < r := (Real.log_lt_log_iff hq0 hr).mp (by linarith)
    let S := normalizedHilbert L β
    have hsym (x y : SliceHilbert L) : ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ := by
      change ⟪‖hilbertTransfer L β‖⁻¹ • hilbertTransfer L β x, y⟫_ℝ =
        ⟪x, ‖hilbertTransfer L β‖⁻¹ • hilbertTransfer L β y⟫_ℝ
      rw [real_inner_smul_left, real_inner_smul_right]
      exact congrArg (‖hilbertTransfer L β‖⁻¹ * ·) (hilbertTransfer_symmetric β x y)
    have hprod_phys : ∀ a ∈ loopProducts L, a ∈ SU3Transfer.physicalSlices L := by
      intro a ha
      induction ha using Submonoid.closure_induction with
      | mem f hf => obtain ⟨q, rfl⟩ := hf; exact loopObs_physical q.1 q.2
      | one => exact fun _ _ => rfl
      | mul _ _ _ _ ih jh => exact SU3Transfer.mul_physical ih jh
    have hzero : ∀ a ∈ loopProducts L, ⟪v, centeredSliceVector a Ω⟫_ℝ = 0 := by
      intro a ha
      obtain ⟨B, hB, _, hLip⟩ := loopProducts_frobLip a ha
      obtain ⟨C, hdec⟩ := su3_block_ds_slice_autocorr_decay_of_lip hL hbl hβmax a (hprod_phys a ha) hB hLip
      exact b_invisible_above_rate S hsym v (centeredSliceVector a Ω) r q C hq0 habove eig fun n => hdec (n + n)
    have htotal : excitedSpace Ω ≤ LinearMap.ker (innerSL ℝ v).toLinearMap := by
      rw [← su3_centered_located_loops_dense Ω]
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr; rintro _ ⟨a, ha, rfl⟩; exact hzero a ha
      · exact (innerSL ℝ v).isClosed_ker
    exact hne (inner_self_eq_zero.mp (htotal hv))

/-! ## 6. Broken-Model Negative Controls (`neg_ctrl_01` – `neg_ctrl_05`) -/

/-- **Negative Control 1 (Pair-Ising Counterexample to 1-Site-Marginal Block-DS):**
For two spins `(a, b) ∈ {±1}²` with `H(a, b; s) = J * s * a * b` (`J > 0`, external spin `s ∈ {±1}`):
both 1-site marginals `E[a | s] = E[b | s] = 0` are identically invariant under `s = +1 ↔ -1`
(zero marginal shift!), yet the non-additive `2`-Lipschitz observable `a * b` has expectation
`+tanh J` at `s = +1` and `-tanh J` at `s = -1`, shifting by `2 * tanh J > 0`! -/
theorem neg_ctrl_01_one_site_marginal_ds_fails_on_pair_ising (J : ℝ) (hJ : 0 < J) :
    let w : ℝ → Bool → Bool → ℝ := fun s a b =>
      Real.exp (J * s * ((if a then (1 : ℝ) else -1) * (if b then (1 : ℝ) else -1)))
    let Z : ℝ → ℝ := fun s => ∑ a : Bool, ∑ b : Bool, w s a b
    let Ea : ℝ → ℝ := fun s => (∑ a : Bool, ∑ b : Bool, (if a then (1 : ℝ) else -1) * w s a b) / Z s
    let Eb : ℝ → ℝ := fun s => (∑ a : Bool, ∑ b : Bool, (if b then (1 : ℝ) else -1) * w s a b) / Z s
    let Eab : ℝ → ℝ := fun s =>
      (∑ a : Bool, ∑ b : Bool, ((if a then (1 : ℝ) else -1) * (if b then (1 : ℝ) else -1)) * w s a b) / Z s
    (|Ea 1 - Ea (-1)| + |Eb 1 - Eb (-1)| = 0) ∧
    (Eab 1 - Eab (-1) = 2 * Real.tanh J) ∧
    (0 < Eab 1 - Eab (-1)) := by
  intro w Z Ea Eb Eab
  have hZ1 : Z 1 = 2 * Real.exp J + 2 * Real.exp (-J) := by
    simp only [Z, w, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring_nf
  have hZm1 : Z (-1) = 2 * Real.exp J + 2 * Real.exp (-J) := by
    simp only [Z, w, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring_nf
  have hZpos : 0 < 2 * Real.exp J + 2 * Real.exp (-J) := by positivity
  have hEa1 : Ea 1 = 0 := by
    dsimp only [Ea]; rw [hZ1]; simp only [w, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring_nf
  have hEam1 : Ea (-1) = 0 := by
    dsimp only [Ea]; rw [hZm1]; simp only [w, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring_nf
  have hEb1 : Eb 1 = 0 := by
    dsimp only [Eb]; rw [hZ1]; simp only [w, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring_nf
  have hEbm1 : Eb (-1) = 0 := by
    dsimp only [Eb]; rw [hZm1]; simp only [w, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring_nf
  have hEab1 : Eab 1 = (2 * Real.exp J - 2 * Real.exp (-J)) / (2 * Real.exp J + 2 * Real.exp (-J)) := by
    dsimp only [Eab]; rw [hZ1]; simp only [w, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; congr 1; ring_nf
  have hEabm1 : Eab (-1) = -(2 * Real.exp J - 2 * Real.exp (-J)) / (2 * Real.exp J + 2 * Real.exp (-J)) := by
    dsimp only [Eab]; rw [hZm1]; simp only [w, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; congr 1; ring_nf
  have htanh : Real.tanh J = (Real.exp J - Real.exp (-J)) / (Real.exp J + Real.exp (-J)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]; field_simp
  have hdiff : Eab 1 - Eab (-1) = 2 * Real.tanh J := by
    rw [hEab1, hEabm1, htanh]
    have hdp : Real.exp J + Real.exp (-J) ≠ 0 := by positivity
    field_simp [hZpos.ne', hdp]; ring
  have htanh_pos : 0 < Real.tanh J := by
    rw [htanh]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by positivity)
  exact ⟨by rw [hEa1, hEam1, hEb1, hEbm1]; norm_num, hdiff, by linarith⟩

/-- **Negative Control 2 (3-Spin Even-Parity Counterexample: Non-Additive `1`-Lip Covariance = `2×` Marginal Sum):**
Under uniform measure on the 4 even-parity bitstrings `{(0,0,0), (0,1,1), (1,0,1), (1,1,0)}` with
`Δ(x) = x₀`:
- The 3 single-coordinate marginal covariances with `x₀` are `1/4, 0, 0` (sum `= 1/4`).
- The non-additive `1`-Lipschitz observable `H(x₀, x₁, x₂) = x₀ + |x₁ - x₂|` has exact covariance
  `Cov(H, x₀) = 1 / 2 = 2 * (1 / 4) > 1 / 4`! -/
theorem neg_ctrl_02_three_spin_non_additive_exceeds_marginal_sum :
    let Ω : Fin 4 → ℝ × ℝ × ℝ := ![((0 : ℝ), 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]
    let cov (f g : (ℝ × ℝ × ℝ) → ℝ) : ℝ :=
      (∑ i : Fin 4, f (Ω i) * g (Ω i)) / 4 - ((∑ i : Fin 4, f (Ω i)) / 4) * ((∑ i : Fin 4, g (Ω i)) / 4)
    let x0 : (ℝ × ℝ × ℝ) → ℝ := fun p => p.1
    let x1 : (ℝ × ℝ × ℝ) → ℝ := fun p => p.2.1
    let x2 : (ℝ × ℝ × ℝ) → ℝ := fun p => p.2.2
    let H : (ℝ × ℝ × ℝ) → ℝ := fun p => p.1 + |p.2.1 - p.2.2|
    (|cov x0 x0| + |cov x1 x0| + |cov x2 x0| = 1 / 4) ∧
    (cov H x0 = 1 / 2) ∧
    (|cov x0 x0| + |cov x1 x0| + |cov x2 x0| < cov H x0) := by
  intro Ω cov x0 x1 x2 H
  have h0 : cov x0 x0 = 1 / 4 := by simp [cov, Ω, x0, Fin.sum_univ_four]; norm_num
  have h1 : cov x1 x0 = 0 := by simp [cov, Ω, x0, x1, Fin.sum_univ_four]; norm_num
  have h2 : cov x2 x0 = 0 := by simp [cov, Ω, x0, x2, Fin.sum_univ_four]; norm_num
  have hH : cov H x0 = 1 / 2 := by simp [cov, Ω, x0, H, Fin.sum_univ_four]; norm_num
  rw [h0, h1, h2, hH]; norm_num

/-- **Negative Control 3 (Single-Link `W₁` Fails at `β = 23 / 50 = 0.460` Where Block-DS Strictly Contracts):**
Direct separation between Milestone 2C (`SU3CasimirW1TightGap`) and this true-joint 4-edge spatial-plaquette
Block-DS contraction: at `β = 23 / 50`, single-link `su3RowW1Tight (23 / 50) > 1`, whereas
`blockDSPlaqAlpha (23 / 50) < 1`! -/
theorem neg_ctrl_03_single_link_w1_fails_where_block_ds_contracts :
    1 < su3RowW1Tight (23 / 50) ∧ blockDSPlaqAlpha (23 / 50) < 1 :=
  ⟨neg_ctrl_su3RowW1Tight_gt_one_at_046,
    (blockDSPlaqAlpha_lt_one_on_0451_0467 (by norm_num) (by norm_num)).2.2.2⟩

/-- **Negative Control 4 (`L = 2` Torus Wrap-Around Breaks Plaquette Independence):**
At `L = 2`, `spShiftBack (0 : Space 2) 1 = shift (0 : Space 2) 1`, so the `+y` and `-y` spatial
plaquettes incident to `(0, 0)` share TWO links (`(0, 0)` and `((0, 1, 0), 0)`), proving `2 < L.val`
is strictly required for the 4-edge spatial-plaquette decoupling theorem! -/
theorem neg_ctrl_04_L2_torus_breaks_plaquette_independence :
    spShiftBack (0 : SU3Transfer.Space ⟨2, by decide⟩) 1 =
      SU3Transfer.shift (0 : SU3Transfer.Space ⟨2, by decide⟩) 1 := by
  funext i; fin_cases i <;> decide

private lemma b_f10Low_le {A : ℝ} (hA : 0 < A) : f10Low A ≤ 1 / 3628800 := by
  have heq : f10Low A = ∫ s in (0 : ℝ)..1, (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (s * (-A)) := by
    have hrem := exp_eq_taylor_integral_rem 9 (-A)
    have hA10 : 0 < A ^ 10 := pow_pos hA 10
    unfold f10Low
    have hsub : Real.exp (-A) - ∑ k ∈ Finset.range 10, (-A) ^ k / (Nat.factorial k : ℝ) =
        (-A) ^ 10 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (s * (-A)) := by
      linarith [hrem]
    have hpow : (-A) ^ 10 = A ^ 10 := by ring
    rw [hsub, hpow, mul_div_cancel_left₀ _ hA10.ne']
  rw [heq]
  have hint1 : IntervalIntegrable
      (fun s : ℝ => (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (s * (-A))) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 9).div_const _ |>.mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 9 / (Nat.factorial 9 : ℝ)) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 9).div_const _).intervalIntegrable 0 1
  have hmono : (∫ s in (0 : ℝ)..1, (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (s * (-A))) ≤
      ∫ s in (0 : ℝ)..1, (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1 hint2 fun s hs => by
      have h1 : Real.exp (s * (-A)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hs.1, hA])
      have hnn : 0 ≤ (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) :=
        div_nonneg (pow_nonneg (by linarith [hs.2]) 9) (by positivity)
      nlinarith only [h1, hnn]
  have heval : (∫ s in (0 : ℝ)..1, (1 - s) ^ 9 / (Nat.factorial 9 : ℝ)) = 1 / 3628800 := by
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => -((1 - t) ^ 10 / (Nat.factorial 10 : ℝ)))
          ((1 - s) ^ 9 / (Nat.factorial 9 : ℝ)) s := by
      intro s _
      have hd := ((((hasDerivAt_id s).const_sub 1).pow 10).div_const (Nat.factorial 10 : ℝ)).neg
      refine hd.congr_deriv ?_
      have hfac : (Nat.factorial 10 : ℝ) = 10 * (Nat.factorial 9 : ℝ) := by norm_num [Nat.factorial]
      simp only [id_eq]; rw [hfac]; field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint2]; norm_num [Nat.factorial]
  linarith

private lemma b_c4Low_le {A : ℝ} (hA : 0 < A) : c4Low A ≤ 1 / 24 := by
  rw [c4Low_eq_integral hA]
  have hint1 : IntervalIntegrable
      (fun s : ℝ => (1 - s) ^ 3 / (Nat.factorial 3 : ℝ) * Real.exp (s * (-A))) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 3).div_const _ |>.mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 3 / (Nat.factorial 3 : ℝ)) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 3).div_const _).intervalIntegrable 0 1
  have hmono : (∫ s in (0 : ℝ)..1, (1 - s) ^ 3 / (Nat.factorial 3 : ℝ) * Real.exp (s * (-A))) ≤
      ∫ s in (0 : ℝ)..1, (1 - s) ^ 3 / (Nat.factorial 3 : ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1 hint2 fun s hs => by
      have h1 : Real.exp (s * (-A)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hs.1, hA])
      have hnn : 0 ≤ (1 - s) ^ 3 / (Nat.factorial 3 : ℝ) :=
        div_nonneg (pow_nonneg (by linarith [hs.2]) 3) (by positivity)
      nlinarith only [h1, hnn]
  have heval : (∫ s in (0 : ℝ)..1, (1 - s) ^ 3 / (Nat.factorial 3 : ℝ)) = 1 / 24 := by
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => -((1 - t) ^ 4 / 24)) ((1 - s) ^ 3 / (Nat.factorial 3 : ℝ)) s := by
      intro s _
      have hd := ((((hasDerivAt_id s).const_sub 1).pow 4).div_const 24).neg
      refine hd.congr_deriv ?_; simp only [id_eq]; norm_num [Nat.factorial]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint2]; norm_num
  linarith

private lemma b_rowW1Tight_lo_at_u3 {x z2_lo g0_lo f0_lo z1_hi dsq_lo t1_lo t2a_lo eh_lo f0s_lo qg_lo b1_lo m_lo : ℝ}
    (hx : 0 < x) (hxhalf : x ≤ 1 / 2)
    (hz2 : z2_lo ≤ Z2JensHi x) (hg0 : g0_lo ≤ GZeroJensHi x) (hf0 : f0_lo ≤ F0JensHi x)
    (hz1 : w1TightZ1 x 3 ≤ z1_hi) (hz1_hi_pos : 0 < z1_hi)
    (hdsq : 0 ≤ dsq_lo ∧ dsq_lo ≤ z2_lo / z1_hi ^ 2 - 1)
    (ht1 : 0 ≤ t1_lo ∧ t1_lo ^ 2 ≤ (x / 8) ^ 2 * (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq_lo)))
    (ht2a : 0 ≤ t2a_lo ∧ (t2a_lo * z1_hi) ^ 2 ≤ (52 / 135 : ℝ) * 3 * z2_lo)
    (heh : 0 ≤ eh_lo ∧ eh_lo ^ 2 ≤ (4 / 3 : ℝ) * g0_lo)
    (hf0s : 0 ≤ f0s_lo ∧ f0s_lo ^ 2 ≤ f0_lo)
    (hqg : 0 ≤ qg_lo ∧ qg_lo ^ 2 ≤ (x / 6) ^ 2 * 9 ∧ qg_lo < 1)
    (hb1 : 0 ≤ b1_lo ∧ b1_lo ^ 2 ≤ (9 / 10 : ℝ) ^ 2 * 3)
    (hval :
      let t2b_lo := (3 / 2 : ℝ) * (eh_lo + f0s_lo) * (155 / 400 : ℝ) / z1_hi
      let lam_lo := (t2a_lo + t2b_lo) / (1 - qg_lo)
      let lhs := 1 + (x ^ 2 / 24) * ((4 / 5 : ℝ) * 3 + (9 / 10 : ℝ) * (3 - 2))
      m_lo ≤ 14 * (t1_lo + (x ^ 2 / 24) * (t2a_lo + qg_lo * lam_lo + (x / 2) * b1_lo)) / lhs) :
    m_lo ≤ su3RowW1Tight x := by
  refine le_trans ?_ (su3RowW1TightAt_le_su3RowW1Tight hx hxhalf (by norm_num : (0 : ℝ) ≤ 3) le_rfl)
  unfold su3RowW1TightAt; dsimp only at hval ⊢
  have hz1_pos : 0 < w1TightZ1 x 3 := by
    unfold w1TightZ1; refine lt_of_lt_of_le zero_lt_one (le_max_of_le_left ?_)
    rw [if_pos (by norm_num : (1 / 3 : ℝ) ≤ 3)]; exact le_max_left 1 _
  have hdsq_le : dsq_lo ≤ max 0 (Z2JensHi x / (w1TightZ1 x 3) ^ 2 - 1) := by
    refine le_max_of_le_right ?_
    have hdiv : z2_lo / z1_hi ^ 2 ≤ Z2JensHi x / (w1TightZ1 x 3) ^ 2 := by
      have hz2_nn : 0 ≤ z2_lo := by
        have h1 : 0 ≤ z2_lo / z1_hi ^ 2 := by linarith [hdsq.1, hdsq.2]
        nlinarith [sq_pos_of_pos hz1_hi_pos, div_mul_cancel₀ z2_lo (sq_pos_of_pos hz1_hi_pos).ne']
      exact div_le_div₀ (hz2_nn.trans hz2) hz2 (sq_pos_of_pos hz1_pos)
        (pow_le_pow_left₀ hz1_pos.le hz1 2)
    linarith [hdsq.2]
  have hT1 : t1_lo ≤ (x / 8) * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * max 0 (Z2JensHi x / (w1TightZ1 x 3) ^ 2 - 1))) := by
    have hsq : t1_lo ^ 2 ≤ ((x / 8) * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * max 0 (Z2JensHi x / (w1TightZ1 x 3) ^ 2 - 1)))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact ht1.2.trans (mul_le_mul_of_nonneg_left (by
        have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdsq_le (by norm_num : (0 : ℝ) ≤ 11 / 324))
        linarith) (sq_nonneg _))
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hT2a : t2a_lo ≤ Real.sqrt ((52 / 135 : ℝ) * 3 * Z2JensHi x) / w1TightZ1 x 3 := by
    have hs : t2a_lo * z1_hi ≤ Real.sqrt ((52 / 135 : ℝ) * 3 * Z2JensHi x) :=
      Real.le_sqrt_of_sq_le (ht2a.2.trans (by linarith))
    rw [le_div_iff₀ hz1_pos]
    exact (mul_le_mul_of_nonneg_left hz1 ht2a.1).trans hs
  have hqG_eq : (x / 6) * Real.sqrt (3 * 3) = (x / 2) := by
    rw [show (3 * 3 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have hqG_le : qg_lo ≤ (x / 6) * Real.sqrt (3 * 3) := by
    have hsq : qg_lo ^ 2 ≤ ((x / 6) * Real.sqrt (3 * 3)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith [hqg.2.1]
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hqG_lt1 : (x / 6) * Real.sqrt (3 * 3) < 1 := by rw [hqG_eq]; linarith
  have heh_le : GZeroJensHi x ≤ GZeroJensHi x + max 0 (3 * x - 1) * (Z2JensHi x - w1TightZ2Lo x 3) := by
    have hsub : 0 ≤ Z2JensHi x - w1TightZ2Lo x 3 := by
      have h1 : w1TightZ2Lo x 3 ≤ Z2JensHi x := by
        unfold w1TightZ2Lo; rw [if_pos (by norm_num : (1 / 3 : ℝ) ≤ 3)]
        refine max_le ?_ ?_
        · rw [Z2JensHi_eq_poly x]
          have := (f10High_pos (show (0 : ℝ) < 12 * x by positivity)).le
          have hrem : 0 ≤ (4347 / 128 : ℝ) * (4 * x) ^ 10 * f10High (12 * x) := by positivity
          have : 0 ≤ 4 * x ^ 2 + (8 / 3 : ℝ) * x ^ 3 + 8 * x ^ 4 + 8 * x ^ 5 +
              (104 / 9 : ℝ) * x ^ 6 + (176 / 15 : ℝ) * x ^ 7 + (556 / 45 : ℝ) * x ^ 8 +
              (304 / 27 : ℝ) * x ^ 9 := by positivity
          linarith
        · have hc4 := b_c4Low_le (show (0 : ℝ) < 6 * x by positivity)
          rw [Z2JensHi_eq_poly x]
          have := (f10High_pos (show (0 : ℝ) < 12 * x by positivity)).le
          have hrem : 0 ≤ (4347 / 128 : ℝ) * (4 * x) ^ 10 * f10High (12 * x) := by positivity
          have hhi : 0 ≤ 8 * x ^ 5 + (104 / 9 : ℝ) * x ^ 6 + (176 / 15 : ℝ) * x ^ 7 +
              (556 / 45 : ℝ) * x ^ 8 + (304 / 27 : ℝ) * x ^ 9 := by positivity
          nlinarith [pow_pos hx 4]
      linarith
    have := mul_nonneg (le_max_left (0 : ℝ) (3 * x - 1)) hsub
    linarith
  have hT2b : (3 / 2 : ℝ) * (eh_lo + f0s_lo) * (155 / 400 : ℝ) / z1_hi ≤
      (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * (GZeroJensHi x + max 0 (3 * x - 1) * (Z2JensHi x - w1TightZ2Lo x 3))) +
        Real.sqrt (F0JensHi x)) * Real.sqrt ((47 / 1080 : ℝ) * 3 + 1 / 40) / w1TightZ1 x 3 := by
    have h1 : eh_lo ≤ Real.sqrt ((4 / 3 : ℝ) * (GZeroJensHi x + max 0 (3 * x - 1) * (Z2JensHi x - w1TightZ2Lo x 3))) :=
      Real.le_sqrt_of_sq_le (heh.2.trans (by linarith))
    have h2 : f0s_lo ≤ Real.sqrt (F0JensHi x) := Real.le_sqrt_of_sq_le (hf0s.2.trans hf0)
    have h3 : (155 / 400 : ℝ) ≤ Real.sqrt ((47 / 1080 : ℝ) * 3 + 1 / 40) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hnum : (3 / 2 : ℝ) * (eh_lo + f0s_lo) * (155 / 400 : ℝ) ≤
        (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * (GZeroJensHi x + max 0 (3 * x - 1) * (Z2JensHi x - w1TightZ2Lo x 3))) +
          Real.sqrt (F0JensHi x)) * Real.sqrt ((47 / 1080 : ℝ) * 3 + 1 / 40) := by
      have hp1 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0 : ℝ) ≤ 3 / 2)
      exact mul_le_mul hp1 h3 (by norm_num) (by positivity)
    exact div_le_div₀ (by positivity) hnum hz1_pos hz1
  have hLam : (t2a_lo + (3 / 2 : ℝ) * (eh_lo + f0s_lo) * (155 / 400 : ℝ) / z1_hi) / (1 - qg_lo) ≤
      (Real.sqrt ((52 / 135 : ℝ) * 3 * Z2JensHi x) / w1TightZ1 x 3 +
        (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * (GZeroJensHi x + max 0 (3 * x - 1) * (Z2JensHi x - w1TightZ2Lo x 3))) +
          Real.sqrt (F0JensHi x)) * Real.sqrt ((47 / 1080 : ℝ) * 3 + 1 / 40) / w1TightZ1 x 3) /
        (1 - (x / 6) * Real.sqrt (3 * 3)) :=
    div_le_div₀ (by positivity) (add_le_add hT2a hT2b) (sub_pos.mpr hqG_lt1) (by linarith)
  have hB1 : b1_lo ≤ (9 / 10 : ℝ) * Real.sqrt 3 := by
    have hsq : b1_lo ^ 2 ≤ ((9 / 10 : ℝ) * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hb1.2
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hB2_nn : 0 ≤ Real.sqrt (36 * 3 * ((19 / 720 : ℝ) ^ 2 * w1TightERetm2 x 3 +
      (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 x 3)) := Real.sqrt_nonneg _
  have hB3_nn : 0 ≤ w1TightG3L2 3 * Real.sqrt ((1 + max 0 (Z2JensHi x / (w1TightZ1 x 3) ^ 2 - 1)) * Z2JensHi x) / w1TightZ1 x 3 := by
    have hg3 : 0 ≤ w1TightG3L2 3 := by unfold w1TightG3L2; positivity
    positivity
  have hmax_eq : max (0 : ℝ) ((9 / 10 : ℝ) * (3 - 2)) = (9 / 10 : ℝ) * (3 - 2) :=
    max_eq_right (by norm_num)
  rw [hmax_eq]
  have hlhs_pos : 0 < 1 + (x ^ 2 / 24) * ((4 / 5 : ℝ) * 3 + (9 / 10 : ℝ) * (3 - 2)) := by positivity
  refine hval.trans (div_le_div_of_nonneg_right ?_ hlhs_pos.le)
  have hprod_q : qg_lo * ((t2a_lo + (3 / 2 : ℝ) * (eh_lo + f0s_lo) * (155 / 400 : ℝ) / z1_hi) / (1 - qg_lo)) ≤
      (x / 6) * Real.sqrt (3 * 3) *
        ((Real.sqrt ((52 / 135 : ℝ) * 3 * Z2JensHi x) / w1TightZ1 x 3 +
          (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * (GZeroJensHi x + max 0 (3 * x - 1) * (Z2JensHi x - w1TightZ2Lo x 3))) +
            Real.sqrt (F0JensHi x)) * Real.sqrt ((47 / 1080 : ℝ) * 3 + 1 / 40) / w1TightZ1 x 3) /
          (1 - (x / 6) * Real.sqrt (3 * 3))) :=
    mul_le_mul hqG_le hLam
      (div_nonneg (add_nonneg ht2a.1 (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg heh.1 hf0s.1)) (by norm_num)) hz1_hi_pos.le))
        (sub_pos.mpr hqg.2.2).le)
      (by positivity)
  have hnl : (x / 2) * b1_lo ≤ (x / 2) * ((9 / 10 : ℝ) * Real.sqrt 3 +
      Real.sqrt (36 * 3 * ((19 / 720 : ℝ) ^ 2 * w1TightERetm2 x 3 + (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 x 3)) +
      w1TightG3L2 3 * Real.sqrt ((1 + max 0 (Z2JensHi x / (w1TightZ1 x 3) ^ 2 - 1)) * Z2JensHi x) / w1TightZ1 x 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hx2 : 0 ≤ x ^ 2 / 24 := by positivity
  nlinarith

/-- **Negative Control 5 (4-Edge Spatial-Plaquette Block-DS Criterion Fails at `β = 1 / 2 = 0.500`):**
Proves the contraction criterion `(blockDSPlaqAlpha β < 1 ∧ blockDSEps3 β < 1 ∧ 2 * blockDSC6 β < 1)`
is strictly FALSE at `β = 1 / 2`, demonstrating that the envelope honestly breaks down past its
certified contraction radius! -/
theorem neg_ctrl_05_block_ds_plaquette_criterion_fails_at_half :
    ¬ (blockDSPlaqAlpha (1 / 2) < 1 ∧ blockDSEps3 (1 / 2) < 1 ∧ 2 * blockDSC6 (1 / 2) < 1) := by
  rintro ⟨halpha_lt1, heps_lt1, hc6_lt1⟩
  have h6_z2 : (3425 / 1000 : ℝ) ≤ Z2JensHi (1 / 2) := by
    rw [Z2JensHi_eq_poly (1 / 2)]
    have := (f10High_pos (by norm_num : (0 : ℝ) < 12 * (1 / 2))).le
    have hrem : 0 ≤ (4347 / 128 : ℝ) * (4 * (1 / 2 : ℝ)) ^ 10 * f10High (12 * (1 / 2)) := by positivity
    norm_num at hrem ⊢; linarith
  have h6_g0 : (4279 / 1000 : ℝ) ≤ GZeroJensHi (1 / 2) := by
    rw [GZeroJensHi_eq_poly (1 / 2)]
    have := (g10Zero_pos (by norm_num : (0 : ℝ) < 12 * (1 / 2))).le
    have hrem : 0 ≤ (4347 / 256 : ℝ) * (4 * (1 / 2 : ℝ)) ^ 10 * g10Zero (12 * (1 / 2)) := by positivity
    norm_num at hrem ⊢; linarith
  have h6_f0 : (2703 / 1000 : ℝ) ≤ F0JensHi (1 / 2) := by
    rw [F0JensHi_eq_poly (1 / 2)]
    have := (F0Rem10_pos (by norm_num : (0 : ℝ) < 6 * (1 / 2))).le
    have hrem : 0 ≤ (34776 : ℝ) * (1 / 2 : ℝ) ^ 10 * F0Rem10 (6 * (1 / 2)) := by positivity
    norm_num at hrem ⊢; linarith
  have h6_z1 : w1TightZ1 (1 / 2) 3 ≤ 1338 / 1000 := by
    unfold w1TightZ1; rw [if_pos (by norm_num : (1 / 3 : ℝ) ≤ 3)]
    have hc4 := b_c4Low_le (by norm_num : (0 : ℝ) < 3 * (1 / 2))
    have hf10 := b_f10Low_le (by norm_num : (0 : ℝ) < 3 * (1 / 2))
    refine max_le (max_le (by norm_num) ?_) ?_
    · norm_num at hc4 ⊢; linarith
    · rw [sub_self, mul_zero, sub_zero, Z1BaseLo_eq_poly (1 / 2)]; norm_num at hf10 ⊢; linarith
  have hm6_lo : (541 / 500 : ℝ) ≤ su3RowW1Tight (1 / 2) := by
    refine b_rowW1Tight_lo_at_u3 (x := 1 / 2) (z2_lo := 3425 / 1000) (g0_lo := 4279 / 1000)
      (f0_lo := 2703 / 1000) (z1_hi := 1338 / 1000) (dsq_lo := 913 / 1000)
      (t1_lo := 123 / 2500) (t2a_lo := 743 / 500) (eh_lo := 597 / 250) (f0s_lo := 411 / 250)
      (qg_lo := 1 / 4) (b1_lo := 155 / 100) (m_lo := 541 / 500)
      (by norm_num) (by norm_num) h6_z2 h6_g0 h6_f0 h6_z1 (by norm_num)
      ⟨by norm_num, by norm_num⟩ ?_ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num)
    refine ⟨by norm_num, ?_⟩
    have hs : (22 / 125 : ℝ) ≤ Real.sqrt ((11 / 324 : ℝ) * (913 / 1000)) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith
  have h5_z2 : (2330 / 1000 : ℝ) ≤ Z2JensHi (5 / 12) := by
    rw [Z2JensHi_eq_poly (5 / 12)]
    have := (f10High_pos (by norm_num : (0 : ℝ) < 12 * (5 / 12))).le
    have hrem : 0 ≤ (4347 / 128 : ℝ) * (4 * (5 / 12 : ℝ)) ^ 10 * f10High (12 * (5 / 12)) := by positivity
    norm_num at hrem ⊢; linarith
  have h5_g0 : (2052 / 1000 : ℝ) ≤ GZeroJensHi (5 / 12) := by
    rw [GZeroJensHi_eq_poly (5 / 12)]
    have := (g10Zero_pos (by norm_num : (0 : ℝ) < 12 * (5 / 12))).le
    have hrem : 0 ≤ (4347 / 256 : ℝ) * (4 * (5 / 12 : ℝ)) ^ 10 * g10Zero (12 * (5 / 12)) := by positivity
    norm_num at hrem ⊢; linarith
  have h5_f0 : (979 / 1000 : ℝ) ≤ F0JensHi (5 / 12) := by
    rw [F0JensHi_eq_poly (5 / 12)]
    have := (F0Rem10_pos (by norm_num : (0 : ℝ) < 6 * (5 / 12))).le
    have hrem : 0 ≤ (34776 : ℝ) * (5 / 12 : ℝ) ^ 10 * F0Rem10 (6 * (5 / 12)) := by positivity
    norm_num at hrem ⊢; linarith
  have h5_z1 : w1TightZ1 (5 / 12) 3 ≤ 1218 / 1000 := by
    unfold w1TightZ1; rw [if_pos (by norm_num : (1 / 3 : ℝ) ≤ 3)]
    have hc4 := b_c4Low_le (by norm_num : (0 : ℝ) < 3 * (5 / 12))
    have hf10 := b_f10Low_le (by norm_num : (0 : ℝ) < 3 * (5 / 12))
    refine max_le (max_le (by norm_num) ?_) ?_
    · norm_num at hc4 ⊢; linarith
    · rw [sub_self, mul_zero, sub_zero, Z1BaseLo_eq_poly (5 / 12)]; norm_num at hf10 ⊢; linarith
  have hm5_lo : (31 / 40 : ℝ) ≤ su3RowW1Tight (5 / 12) := by
    refine b_rowW1Tight_lo_at_u3 (x := 5 / 12) (z2_lo := 2330 / 1000) (g0_lo := 2052 / 1000)
      (f0_lo := 979 / 1000) (z1_hi := 1218 / 1000) (dsq_lo := 57 / 100)
      (t1_lo := 397 / 10000) (t2a_lo := 1347 / 1000) (eh_lo := 827 / 500) (f0s_lo := 989 / 1000)
      (qg_lo := 5 / 24) (b1_lo := 155 / 100) (m_lo := 31 / 40)
      (by norm_num) (by norm_num) h5_z2 h5_g0 h5_f0 h5_z1 (by norm_num)
      ⟨by norm_num, by norm_num⟩ ?_ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num)
    refine ⟨by norm_num, ?_⟩
    have hs : (139 / 1000 : ℝ) ≤ Real.sqrt ((11 / 324 : ℝ) * (57 / 100)) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith
  have h5eq : (5 / 6 : ℝ) * (1 / 2) = 5 / 12 := by norm_num
  have hc5_lo : (6 / 5 : ℝ) * ((31 / 40 : ℝ) / 14) ≤ blockDSC5 (1 / 2) := by
    unfold blockDSC5; rw [h5eq]; linarith
  have hc6_lo : (541 / 500 : ℝ) / 14 ≤ blockDSC6 (1 / 2) := by
    unfold blockDSC6; linarith
  have hsz2_lo : (115 / 100 : ℝ) ≤ Real.sqrt (Z2JensHi (5 / 12) - 1) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hs11_lo : (319 / 1000 : ℝ) ≤ Real.sqrt (11 / 108 : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hop_lo : (253 / 1000 : ℝ) ≤ blockDSMeanOp (1 / 2) := by
    unfold blockDSMeanOp; rw [h5eq]
    have hmul : (1 / 2 / 8 : ℝ) * (5 * (319 / 1000 : ℝ)) * (115 / 100 : ℝ) ≤
        (1 / 2 / 8 : ℝ) * (5 * Real.sqrt (11 / 108 : ℝ)) * Real.sqrt (Z2JensHi (5 / 12) - 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hsz2_lo (by norm_num) (by positivity)
    linarith
  have her2_lo : (131 / 10000 : ℝ) ≤ Real.sqrt (blockDSER2 (1 / 2)) := by
    refine Real.le_sqrt_of_sq_le ?_
    unfold blockDSER2; dsimp only
    have hexp2 : (2 : ℝ) ≤ Real.exp (2 * (1 / 2)) := by
      have := Real.add_one_le_exp (1 : ℝ); norm_num at this ⊢; exact this
    nlinarith
  have heps_lo : (7 / 250 : ℝ) ≤ blockDSEps3 (1 / 2) := by
    unfold blockDSEps3; rw [h5eq]
    have h1 : (253 / 1000 : ℝ) ^ 3 ≤ (blockDSMeanOp (1 / 2)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hop_lo 3
    have h2 : (131 / 10000 : ℝ) * (115 / 100 : ℝ) ^ 3 ≤
        Real.sqrt (blockDSER2 (1 / 2)) * (Real.sqrt (Z2JensHi (5 / 12) - 1)) ^ 3 :=
      mul_le_mul her2_lo (pow_le_pow_left₀ (by norm_num) hsz2_lo 3) (by norm_num) (Real.sqrt_nonneg _)
    nlinarith
  have hsd_lo : (11 / 100 : ℝ) ≤ blockDSSDDelta (1 / 2) := by
    unfold blockDSSDDelta; rw [h5eq]
    have h1 : (66 / 100 : ℝ) ≤ Real.sqrt (Real.sqrt (Z2JensHi (5 / 12) / 12)) := by
      refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
      linarith
    linarith
  have heps_div_lo : (7 / 250 : ℝ) ≤ blockDSEps3 (1 / 2) / (1 - blockDSEps3 (1 / 2)) := by
    have hden_pos : 0 < 1 - blockDSEps3 (1 / 2) := sub_pos.mpr heps_lt1
    have hden_le1 : 1 - blockDSEps3 (1 / 2) ≤ 1 := by linarith [blockDSEps3_nonneg (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [le_div_iff₀ hden_pos]; nlinarith
  have hcmarg_lo : (6 / 5 : ℝ) * ((31 / 40 : ℝ) / 14) + 3 * (7 / 250 : ℝ) * (11 / 100 : ℝ) ≤
      blockDSCMarg (1 / 2) := by
    unfold blockDSCMarg
    have hmul : (7 / 250 : ℝ) * (11 / 100 : ℝ) ≤
        (blockDSEps3 (1 / 2) / (1 - blockDSEps3 (1 / 2))) * blockDSSDDelta (1 / 2) :=
      mul_le_mul heps_div_lo hsd_lo (by norm_num) (div_nonneg (blockDSEps3_nonneg (by norm_num)) (sub_pos.mpr heps_lt1).le)
    linarith
  have hc6_div_lo : 3 * ((541 / 500 : ℝ) / 14) / (1 - 2 * ((541 / 500 : ℝ) / 14)) ≤
      3 * blockDSC6 (1 / 2) / (1 - 2 * blockDSC6 (1 / 2)) := by
    rw [div_le_div_iff₀ (by norm_num) (sub_pos.mpr hc6_lt1)]; nlinarith [hc6_lo]
  have halpha_ge : 1 < blockDSPlaqAlpha (1 / 2) := by
    unfold blockDSPlaqAlpha
    have hmul := mul_le_mul (show 11 * ((6 / 5 : ℝ) * ((31 / 40 : ℝ) / 14) + 3 * (7 / 250 : ℝ) * (11 / 100 : ℝ)) ≤
        11 * blockDSCMarg (1 / 2) by linarith)
      (show 1 + 3 * ((541 / 500 : ℝ) / 14) / (1 - 2 * ((541 / 500 : ℝ) / 14)) ≤
        1 + 3 * blockDSC6 (1 / 2) / (1 - 2 * blockDSC6 (1 / 2)) by linarith)
      (by norm_num) (by linarith)
    linarith [show (1 : ℝ) < 11 * ((6 / 5 : ℝ) * ((31 / 40 : ℝ) / 14) + 3 * (7 / 250 : ℝ) * (11 / 100 : ℝ)) *
      (1 + 3 * ((541 / 500 : ℝ) / 14) / (1 - 2 * ((541 / 500 : ℝ) / 14))) by norm_num]
  linarith

end

#print axioms su3_haar_re_trace_fourth_le
#print axioms su3_five_staple_re_trace_sq_le
#print axioms su3_casimir_mean_trace_eq
#print axioms su3_casimir_mean_op_bound
#print axioms su3_three_op_trace_bound
#print axioms psi2_le_taylor6
#print axioms su3_haar_R2_sq_bound
#print axioms su3_haar_exp_re_trace_ge_one
#print axioms su3_triple_product_haar_cancel
#print axioms su3_plaq_marginal_cov_bound
#print axioms su3_plaq_marginal_single_slot_bound
#print axioms blockDSPlaqAlpha_lt_one_on_0451_0467
#print axioms cylPlaqHeatBath_eq_tilt
#print axioms su3_plaq_three_edge_conditioned_lip
#print axioms su3_block_ds_plaq_flip_diff
#print axioms su3_block_ds_cyl_temporal_clustering
#print axioms su3_block_ds_slice_autocorr_decay_of_lip
#print axioms su3_block_ds_plaquette_spectral_edge_at_0467
#print axioms su3_block_ds_unconditional_spectral_mass_gap_at_0467
#print axioms neg_ctrl_01_one_site_marginal_ds_fails_on_pair_ising
#print axioms neg_ctrl_02_three_spin_non_additive_exceeds_marginal_sum
#print axioms neg_ctrl_03_single_link_w1_fails_where_block_ds_contracts
#print axioms neg_ctrl_04_L2_torus_breaks_plaquette_independence
#print axioms neg_ctrl_05_block_ds_plaquette_criterion_fails_at_half

end YangMills.SU3BlockDSW1Gap
