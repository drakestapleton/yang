-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3WidenedTemporalGap
import SU3LargeFieldPeierls

/-! # Unconditional Full-Hilbert-Space 4D `SU(3)` Spectral Mass Gap at `0 < β ≤ 77 / 200 = 0.385` via Casimir Integration-by-Parts Frobenius-`W₁` Path Coupling

Pushes the unconditional, volume-uniform, full-Hilbert-space 4D `SU(3)` Wilson spectral mass gap
directly on `SU3Transfer.wilsonOperator` / `PublicWilson.wilsonLaw` for **EVERY** spatial box
`L ≥ 2` and **EVERY** nonzero vacuum-orthogonal physical eigenstate `v ∈ excitedSpace (ground L β hβ)`
strictly past Wave 16's TV barrier `3 / 10 = 0.300` (`SU3WidenedTemporalGap.lean`) all the way to
**`0 < β ≤ 77 / 200 = 0.385`** (`+28.33%` over Wave 16 `0.300`, `+35.56%` over Wave 15 `0.284`,
`+63.83%` over Wave 7 `0.235`, `+133.33%` over Wave 2 `0.165`, and `+65.24%` over Paper #341 `0.233`),
while slashing the contraction factor at `β = 0.300` from `0.99716` down to `0.59815` (`> 180×` larger
certified mass-gap lower bound `-log(su3RowW1 (3 / 10)) > 0.51` vs `0.0028`!).

## Proof Architecture (Zero Riemannian Charts, Zero Peter–Weyl, Zero Grid Search)
1. **Orthonormal Gell-Mann Basis & Exact `su(3)` Casimir Projection (`gellMannE`):**
   - Constructs the 8 explicit traceless skew-Hermitian matrices `E_a = i λ_a / √2 ∈ su3LieAlgebra`
     with `(E_a^* E_b).trace.re = δ_{ab}` and exact Casimir `∑_a E_a^2 = -(8 / 3) I_3`.
   - Proves the exact 9-entry orthogonal projection identity for ALL `X, Y ∈ M₃(ℂ)`:
       `∑_a Re Tr(E_a X) Re Tr(E_a Y) = (1/2) Re Tr(X^* Y) - (1/2) Re Tr(X Y) - (1/3) Im Tr(X) Im Tr(Y)`.
2. **Exact Sharp `(2, 2)` Weingarten Variance Bound (`su3_haar_G0c_sq_le`):**
   - For the centered Casimir-projection fluctuation
       `G0c A M v := -(1/2) Re Tr(v A v M) - (1/3) (Im Tr(v A) Im Tr(v M) - (1/6) Re Tr(M^* A))`,
     proves `∫ G0c A M ∂su3Haar = 0`, `qFunc A v = (4/9) ‖A‖_F^2 + G0c A A v`, and the exact sharp bound
       `∫ (G0c A M v)^2 ∂su3Haar ≤ (11 / 324) * ‖A‖_F^2 * ‖M‖_F^2`
     (attained with exact equality `11 / 36` at `A = M = I_3`!).
3. **Left-Convolution `C^1` Mollifier & Exact `su3Haar` Casimir Integration by Parts (`su3_w1_cov_bound`):**
   - Convolving any `L`-Frobenius-Lipschitz `f : G3 → ℝ` against the explicit `C^1` bump kernel
     `bump ε w := (max 0 (ε² - ‖w - 1‖_F²))²` yields `f_ε` preserving `L`-Lipschitz, satisfying
     `|f_ε - f| ≤ L ε`, having explicitly `ℝ`-linear left-invariant directional derivatives `D_X f_ε`
     along `su3Exp X hX s`, and obeying `∑_a (D_{E_a} f_ε v)² ≤ L²` without Rademacher's theorem.
   - Exact `su3Haar` integration by parts with `Δ = -(3 / 8) ∑_a D_{E_a}^2 Δ`, sharp `SU(3)` Frobenius
     diameter `‖u - v‖_F ≤ 3`, and Cauchy–Schwarz against `exp(h)` yields, as `ε → 0⁺`, an exact
     `‖A‖_F`-linear covariance bound `|Cov_ν(f, Δ)| ≤ L * ‖A‖_F * ...` cutting the leading
     strong-coupling factor by `2.45×` (`(7/6) β` vs `(7/√6) β` in TV).
4. **Unified Single-Slot `W₁` Telescoping, `CylFrobLip` Open-Cylinder Contraction & Full-Hilbert-Space Gap:**
   - One unified single-slot theorem covers ALL weights `w ∈ [0, 1]` (`w = 1` interior and `w = 1/2`
     free end-slices simultaneously) with exact rational certificate `su3RowW1 (77 / 200) < 1`.
   - Proves every finite product of located spatial Wilson loops `a ∈ loopProducts L` (and the
     plaquette `observable L`) is Frobenius-Lipschitz, closing the unconditional full-Hilbert-space
     spectral mass gap for ALL `L ≥ 2`, ALL `0 < β ≤ 77 / 200`, and ALL nonzero `v ∈ excitedSpace Ω`.
5. **Broken-Model Negative Controls (`neg_ctrl_*`):**
   - `neg_ctrl_su3RowW1_gt_one_at_039`: `1 < su3RowW1 (39 / 100)` (`≈ 1.027 > 1`, sharp boundary).
   - `neg_ctrl_wave16_tv_fails_where_w1_succeeds`: Wave 16 TV (`su3RowWidened`) already fails at `0.31`
     while Frobenius-`W₁` succeeds at `0.31` and all the way through `77 / 200 = 0.385`.
   - `neg_ctrl_u3_breaks_casimir_and_frob_diam`: adding `E_8 = (i / √3) I_3 ∈ u(3) \ su(3)` changes the
     Casimir from `-(8/3) I_3` to `-3 I_3` and `-I_3 ∈ U(3) \ SU(3)` breaks `‖u - v‖_F ≤ 3`.
   - `neg_ctrl_G0c_sq_constant_11_over_324_sharp`: no constant `c < 11 / 324` bounds `E[G0c(A, M)²] / (‖A‖² ‖M‖²)`
     (equality `11 / 36` holds at `A = M = I_3`).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Real
open scoped BigOperators Matrix.Norms.Frobenius ComplexConjugate InnerProductSpace RealInnerProductSpace

namespace YangMills.SU3W1Gap

noncomputable section

open YangMills.FundamentalSU3 YangMills.SU3Weingarten YangMills.SU3Peierls
open YangMills.SU3Transfer YangMills.SU3Clustering YangMills.SU3Gap
open YangMills.SU3SharpGap YangMills.SU3TemporalGap YangMills.SU3WidenedGap
open YangMills.PlaquetteTransfer

/-! ## 0. Local Frobenius, Haar, and Integral Utilities -/

private lemma w1_cont_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma w1_int_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f g : X → E} (hf : Continuous f) (hg : Continuous g) :
    ∫ x, (f x + g x) ∂μ = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) :=
  integral_add (w1_cont_int hf) (w1_cont_int hg)

private lemma w1_int_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f g : X → E} (hf : Continuous f) (hg : Continuous g) :
    ∫ x, (f x - g x) ∂μ = (∫ x, f x ∂μ) - (∫ x, g x ∂μ) :=
  integral_sub (w1_cont_int hf) (w1_cont_int hg)

private lemma w1_int_finsetSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {ι : Type*} (s : Finset ι) {f : ι → X → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ v : X, ∑ i ∈ s, f i v ∂μ) = ∑ i ∈ s, ∫ v : X, f i v ∂μ :=
  integral_finsetSum s fun i hi => w1_cont_int (hf i hi)

private lemma w1_int_re {f : G3 → ℂ} (hf : Continuous f) :
    (∫ v : G3, (f v).re ∂su3Haar) = (∫ v : G3, f v ∂su3Haar).re :=
  Complex.reCLM.integral_comp_comm (w1_cont_int hf)

private lemma frob_lip_continuous {f : G3 → ℝ} {L : ℝ}
    (hLip : ∀ u v : G3, |f u - f v| ≤ L * ‖su3Mat u - su3Mat v‖) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro u
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous (fun v : G3 => ‖su3Mat v - su3Mat u‖) :=
    (su3Mat_continuous.sub (continuous_const (y := su3Mat u))).norm
  have hmat : Tendsto (fun v : G3 => L * ‖su3Mat v - su3Mat u‖) (𝓝 u) (𝓝 0) := by
    simpa [sub_self, norm_zero, mul_zero] using (hc.continuousAt (x := u)).tendsto.const_mul L
  exact squeeze_zero (fun _ => dist_nonneg) (fun v => by simpa [Real.dist_eq] using hLip v u) hmat

private lemma w1_integral_exp_pos {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h : Ω → ℝ} (hh : Continuous h) : 0 < ∫ x, Real.exp (h x) ∂μ := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hh.continuousOn
  have hle : Real.exp (h x₀) ≤ ∫ x, Real.exp (h x) ∂μ := by
    calc Real.exp (h x₀) = ∫ _x, Real.exp (h x₀) ∂μ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ x, Real.exp (h x) ∂μ := integral_mono (integrable_const _)
            (w1_cont_int (Real.continuous_exp.comp hh)) fun x => Real.exp_le_exp.mpr (hx₀ (Set.mem_univ x))
  exact lt_of_lt_of_le (Real.exp_pos _) hle

private lemma w1_integral_tilted_eq {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h f : Ω → ℝ} (hh : Continuous h) :
    (∫ x, f x ∂(μ.tilted h)) =
      (∫ x, Real.exp (h x) * f x ∂μ) / (∫ y, Real.exp (h y) ∂μ) := by
  have hZpos : 0 < ∫ y, Real.exp (h y) ∂μ := w1_integral_exp_pos hh
  unfold Measure.tilted
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (h x) / ∫ y, Real.exp (h y) ∂μ)) :=
    ((Real.continuous_exp.measurable.comp hh.measurable).div_const _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le), smul_eq_mul,
    div_mul_eq_mul_div, integral_div]

private lemma w1_cs_integral {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g : Ω → ℝ} (cf : Continuous f) (cg : Continuous g) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  have hquad (t : ℝ) :
      0 ≤ (∫ x, (f x) ^ 2 ∂μ) * t ^ 2 + 2 * (∫ x, f x * g x ∂μ) * t + (∫ x, (g x) ^ 2 ∂μ) := by
    have hpt (x : Ω) : 0 ≤ (t * f x + g x) ^ 2 := sq_nonneg _
    have hexp (x : Ω) : (t * f x + g x) ^ 2 = (t ^ 2 * (f x) ^ 2 + (2 * t) * (f x * g x)) + (g x) ^ 2 := by ring
    have hnn : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg hpt
    simp_rw [hexp] at hnn
    rw [w1_int_add (by fun_prop) (by fun_prop),
        w1_int_add (by fun_prop) (by fun_prop),
        integral_const_mul, integral_const_mul] at hnn
    linarith
  set A := ∫ x, (f x) ^ 2 ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, (g x) ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg (f x)
  have hC : 0 ≤ C := integral_nonneg fun x => sq_nonneg (g x)
  by_cases hA0 : A = 0
  · have hlin (t : ℝ) : 0 ≤ 2 * B * t + C := by simpa [hA0] using hquad t
    have hB0 : B = 0 := by
      by_contra hne
      have hbad := hlin (-(C + 1) / (2 * B))
      have h2B : 2 * B ≠ 0 := mul_ne_zero (by norm_num) hne
      have hsimp : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by field_simp [h2B]; ring
      linarith
    rw [hB0, hA0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hmin := hquad (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

private lemma w1_frob_norm_sq_eq (A : M3) :
    ‖A‖ ^ 2 = (star A * A).trace.re := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  simp only [Real.rpow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Complex.re_sum, Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma w1_frob_inner_le (A B : M3) :
    ‖(star A * B).trace‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  have hsum : (star A * B).trace = ∑ p : Fin 3 × Fin 3, conj (A p.1 p.2) * B p.1 p.2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
      Complex.star_def, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hsum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p => ‖conj (A p.1 p.2)‖) (fun p => ‖B p.1 p.2‖)
  have htri : ‖∑ p : Fin 3 × Fin 3, conj (A p.1 p.2) * B p.1 p.2‖ ≤
      ∑ p : Fin 3 × Fin 3, ‖conj (A p.1 p.2)‖ * ‖B p.1 p.2‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
  have hA : ∑ p : Fin 3 × Fin 3, ‖conj (A p.1 p.2)‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [w1_frob_norm_sq_eq, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
      Complex.re_sum, Complex.star_def, Complex.norm_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hB : ∑ p : Fin 3 × Fin 3, ‖B p.1 p.2‖ ^ 2 = ‖B‖ ^ 2 := by
    rw [w1_frob_norm_sq_eq, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
      Complex.re_sum, Complex.star_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hA, hB] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

private lemma w1_frob_trace_sq_le (A : M3) :
    ‖A.trace‖ ^ 2 ≤ 3 * ‖A‖ ^ 2 := by
  have h1 : (star (1 : M3) * A).trace = A.trace := by rw [star_one, Matrix.one_mul]
  have h2 := w1_frob_inner_le (1 : M3) A
  rw [h1] at h2
  have hI : ‖(1 : M3)‖ ^ 2 = 3 := by
    rw [w1_frob_norm_sq_eq, star_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  rwa [hI] at h2

private lemma w1_su3Mat_norm (u : G3) : ‖su3Mat u‖ = Real.sqrt 3 := by
  have hsq : ‖su3Mat u‖ ^ 2 = 3 := by
    rw [w1_frob_norm_sq_eq, (su3Mat_unitary u).1, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hnn : 0 ≤ ‖su3Mat u‖ := norm_nonneg _
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

private lemma w1_frob_norm_star (A : M3) : ‖star A‖ = ‖A‖ := by
  have hsq : ‖star A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [w1_frob_norm_sq_eq, w1_frob_norm_sq_eq, star_star, Matrix.trace_mul_comm]
  nlinarith [norm_nonneg (star A), norm_nonneg A]

private lemma w1_frob_inv_sub (u v : G3) :
    ‖su3Mat u⁻¹ - su3Mat v⁻¹‖ = ‖su3Mat u - su3Mat v‖ := by
  have h : su3Mat u⁻¹ - su3Mat v⁻¹ = star (su3Mat u - su3Mat v) := by
    rw [su3Mat_inv, su3Mat_inv, star_sub]
  rw [h, w1_frob_norm_star]

private lemma w1_frob_mul_sub_le (a₁ a₂ b₁ b₂ : G3) :
    ‖su3Mat (a₁ * a₂) - su3Mat (b₁ * b₂)‖ ≤
      ‖su3Mat a₁ - su3Mat b₁‖ + ‖su3Mat a₂ - su3Mat b₂‖ := by
  have h : su3Mat (a₁ * a₂) - su3Mat (b₁ * b₂) =
      (su3Mat a₁ - su3Mat b₁) * su3Mat a₂ + su3Mat b₁ * (su3Mat a₂ - su3Mat b₂) := by
    simp only [su3Mat_mul, sub_mul, mul_sub]; abel
  rw [h]
  exact (norm_add_le _ _).trans (by
    rw [(frobenius_norm_mul_unitary _ a₂).1, (frobenius_norm_mul_unitary _ b₁).2])

private lemma w1_real_smul_trace_re (c : ℝ) (A : M3) :
    (c • A).trace.re = c * A.trace.re := by
  rw [Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

private lemma w1_su3_haar_mul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : G3 → E) (hf : Continuous f) (g : G3) :
    (∫ v, f (v * g) ∂su3Haar) = ∫ v, f v ∂su3Haar := by
  have mp : MeasurePreserving (fun v : G3 => v * g) su3Haar su3Haar :=
    ⟨(continuous_mul_const g).measurable, PhaseFour.gaugeImage_haar_map_mul_right su3Haar g⟩
  have h := integral_map mp.measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := su3Haar.map (fun v => v * g)))
  rw [mp.map_eq] at h
  exact h.symm

private lemma w1_entry_cont (a b : Fin 3) : Continuous (fun v : G3 => su3Mat v a b) :=
  (continuous_apply b).comp ((continuous_apply a).comp su3Mat_continuous)

/-! ## 1. Orthonormal Gell-Mann Basis, Exact Casimir `-(8/3) I₃` & Projection Identity -/

private def invS2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
private def invS6 : ℂ := ((Real.sqrt 6)⁻¹ : ℝ)

private lemma invS2_sq : invS2 * invS2 = (1 / 2 : ℂ) := by
  dsimp [invS2]
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

private lemma invS6_sq : invS6 * invS6 = (1 / 6 : ℂ) := by
  dsimp [invS6]
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

private lemma invS2_real_sq : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; ring

private lemma invS6_real_sq : ((Real.sqrt 6)⁻¹ : ℝ) * (Real.sqrt 6)⁻¹ = 1 / 6 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; ring

/-- Explicit Frobenius-orthonormal basis `E₀, ..., E₇` of `su(3)` (`E_a = i λ_a / √2`, `‖E_a‖_F = 1`). -/
def gellMannE : Fin 8 → M3
  | ⟨0, _⟩ => invS2 • !![0, 1, 0; -1, 0, 0; 0, 0, 0]
  | ⟨1, _⟩ => invS2 • !![0, Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]
  | ⟨2, _⟩ => invS2 • !![0, 0, 1; 0, 0, 0; -1, 0, 0]
  | ⟨3, _⟩ => invS2 • !![0, 0, Complex.I; 0, 0, 0; Complex.I, 0, 0]
  | ⟨4, _⟩ => invS2 • !![0, 0, 0; 0, 0, 1; 0, -1, 0]
  | ⟨5, _⟩ => invS2 • !![0, 0, 0; 0, 0, Complex.I; 0, Complex.I, 0]
  | ⟨6, _⟩ => invS2 • Matrix.diagonal ![Complex.I, -Complex.I, 0]
  | ⟨7, _⟩ => invS6 • Matrix.diagonal ![Complex.I, Complex.I, (-2 : ℂ) * Complex.I]

/-- Every orthonormal Gell-Mann generator lies in `su3LieAlgebra` (skew-Hermitian and traceless). -/
theorem gellMannE_mem_su3 (a : Fin 8) : gellMannE a ∈ su3LieAlgebra := by
  have hc2 : star invS2 = invS2 := by simp [invS2]
  have hc6 : star invS6 = invS6 := by simp [invS6]
  fin_cases a <;> constructor <;>
    first
    | (ext i j; fin_cases i <;> fin_cases j <;>
        simp [gellMannE, Matrix.star_apply, hc2, hc6])
    | (simp [gellMannE, Matrix.trace, Fin.sum_univ_three] <;> try ring)

/-- Exact Frobenius orthonormality: `Re Tr(E_a^* E_b) = δ_{ab}` for all `a, b : Fin 8`. -/
theorem gellMannE_orthonormal (a b : Fin 8) :
    (star (gellMannE a) * gellMannE b).trace.re = if a = b then 1 else 0 := by
  have hc2 : star invS2 = invS2 := by simp [invS2]
  have hc6 : star invS6 = invS6 := by simp [invS6]
  have hi2 : invS2.im = 0 := by simp [invS2]
  have hi6 : invS6.im = 0 := by simp [invS6]
  have h2p : invS2.re ^ 2 = 1 / 2 := by rw [invS2, Complex.ofReal_re, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h6p : invS6.re ^ 2 = 1 / 6 := by rw [invS6, Complex.ofReal_re, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  fin_cases a <;> fin_cases b <;>
    simp [gellMannE, Matrix.trace, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three,
      hc2, hc6, hi2, hi6] <;>
    ring_nf <;>
    simp [h2p, h6p]

/-- **Exact `su(3)` Fundamental Casimir Identity:** `∑_{a : Fin 8} E_a² = -(8 / 3) I₃`. -/
theorem gellMannE_casimir :
    ∑ a : Fin 8, gellMannE a * gellMannE a = -((8 / 3 : ℂ) • (1 : M3)) := by
  have h2p : invS2 ^ 2 = (1 / 2 : ℂ) := by rw [pow_two, invS2_sq]
  rw [Fin.sum_univ_eight]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gellMannE, ← mul_assoc, invS2_sq, invS6_sq] <;>
    (ring_nf; simp [h2p, Complex.I_sq]; norm_num)

/-- Real linear combination of the 8 Gell-Mann generators has Frobenius norm squared `∑ c_a²`. -/
theorem gellMannE_lincomb_norm_sq (c : Fin 8 → ℝ) :
    ‖∑ a : Fin 8, c a • gellMannE a‖ ^ 2 = ∑ a : Fin 8, (c a) ^ 2 := by
  rw [w1_frob_norm_sq_eq]
  have hst : star (∑ a : Fin 8, c a • gellMannE a) = ∑ a : Fin 8, c a • star (gellMannE a) := by
    rw [star_sum]; refine Finset.sum_congr rfl fun a _ => by rw [star_smul, star_trivial]
  rw [hst, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hterm (b : Fin 8) :
      ((c a • star (gellMannE a)) * (c b • gellMannE b)).trace.re =
        c a * c b * (star (gellMannE a) * gellMannE b).trace.re := by
    rw [smul_mul_smul_comm, w1_real_smul_trace_re]
  simp_rw [hterm, gellMannE_orthonormal]
  rw [Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba]) (by simp)]
  simp [sq]

/-- Every real linear combination of `gellMannE` lies in `su3LieAlgebra`. -/
theorem gellMannE_lincomb_mem_su3 (c : Fin 8 → ℝ) :
    (∑ a : Fin 8, c a • gellMannE a) ∈ su3LieAlgebra :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ (c a) (gellMannE_mem_su3 a)

private lemma gellMannE_trace_re_0 (X : M3) :
    (gellMannE 0 * X).trace.re = (Real.sqrt 2)⁻¹ * ((X 1 0).re - (X 0 1).re) := by
  change (invS2 • !![0, 1, 0; -1, 0, 0; 0, 0, 0] * X).trace.re = _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, invS2, Complex.re_ofReal_mul]
  congr 1
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.vecMul, dotProduct]; ring

private lemma gellMannE_trace_re_1 (X : M3) :
    (gellMannE 1 * X).trace.re = -((Real.sqrt 2)⁻¹ * ((X 1 0).im + (X 0 1).im)) := by
  change (invS2 • !![0, Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] * X).trace.re = _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, invS2, Complex.re_ofReal_mul]
  have h : (!![(0 : ℂ), Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] * X).trace.re = -((X 1 0).im + (X 0 1).im) := by
    simp [Matrix.trace, Fin.sum_univ_three, Matrix.vecMul, dotProduct]; ring
  rw [h]; ring

private lemma gellMannE_trace_re_2 (X : M3) :
    (gellMannE 2 * X).trace.re = (Real.sqrt 2)⁻¹ * ((X 2 0).re - (X 0 2).re) := by
  change (invS2 • !![0, 0, 1; 0, 0, 0; -1, 0, 0] * X).trace.re = _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, invS2, Complex.re_ofReal_mul]
  congr 1
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.vecMul, dotProduct]; ring

private lemma gellMannE_trace_re_3 (X : M3) :
    (gellMannE 3 * X).trace.re = -((Real.sqrt 2)⁻¹ * ((X 2 0).im + (X 0 2).im)) := by
  change (invS2 • !![0, 0, Complex.I; 0, 0, 0; Complex.I, 0, 0] * X).trace.re = _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, invS2, Complex.re_ofReal_mul]
  have h : (!![(0 : ℂ), 0, Complex.I; 0, 0, 0; Complex.I, 0, 0] * X).trace.re = -((X 2 0).im + (X 0 2).im) := by
    simp [Matrix.trace, Fin.sum_univ_three, Matrix.vecMul, dotProduct]; ring
  rw [h]; ring

private lemma gellMannE_trace_re_4 (X : M3) :
    (gellMannE 4 * X).trace.re = (Real.sqrt 2)⁻¹ * ((X 2 1).re - (X 1 2).re) := by
  change (invS2 • !![0, 0, 0; 0, 0, 1; 0, -1, 0] * X).trace.re = _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, invS2, Complex.re_ofReal_mul]
  congr 1
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.vecMul, dotProduct]; ring

private lemma gellMannE_trace_re_5 (X : M3) :
    (gellMannE 5 * X).trace.re = -((Real.sqrt 2)⁻¹ * ((X 2 1).im + (X 1 2).im)) := by
  change (invS2 • !![0, 0, 0; 0, 0, Complex.I; 0, Complex.I, 0] * X).trace.re = _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, invS2, Complex.re_ofReal_mul]
  have h : (!![(0 : ℂ), 0, 0; 0, 0, Complex.I; 0, Complex.I, 0] * X).trace.re = -((X 2 1).im + (X 1 2).im) := by
    simp [Matrix.trace, Fin.sum_univ_three, Matrix.vecMul, dotProduct]; ring
  rw [h]; ring

private lemma gellMannE_trace_re_6 (X : M3) :
    (gellMannE 6 * X).trace.re = -((Real.sqrt 2)⁻¹ * ((X 0 0).im - (X 1 1).im)) := by
  change (invS2 • Matrix.diagonal ![Complex.I, -Complex.I, 0] * X).trace.re = _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, invS2, Complex.re_ofReal_mul]
  have h : (Matrix.diagonal ![Complex.I, -Complex.I, 0] * X).trace.re = -((X 0 0).im - (X 1 1).im) := by
    simp [Matrix.trace, Fin.sum_univ_three]; ring
  rw [h]; ring

private lemma gellMannE_trace_re_7 (X : M3) :
    (gellMannE 7 * X).trace.re = -((Real.sqrt 6)⁻¹ * ((X 0 0).im + (X 1 1).im - 2 * (X 2 2).im)) := by
  change (invS6 • Matrix.diagonal ![Complex.I, Complex.I, (-2 : ℂ) * Complex.I] * X).trace.re = _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, invS6, Complex.re_ofReal_mul]
  have h : (Matrix.diagonal ![Complex.I, Complex.I, (-2 : ℂ) * Complex.I] * X).trace.re =
      -((X 0 0).im + (X 1 1).im - 2 * (X 2 2).im) := by
    simp [Matrix.trace, Fin.sum_univ_three]; ring
  rw [h]; ring

/-- **Exact `su(3)` Orthogonal Projection Identity:**
For EVERY `X, Y ∈ M₃(ℂ)`,
  `∑_{a : Fin 8} Re Tr(E_a X) * Re Tr(E_a Y) = (1/2) Re Tr(X^* Y) - (1/2) Re Tr(X Y) - (1/3) Im Tr(X) Im Tr(Y)`. -/
theorem gellMannE_proj_inner (X Y : M3) :
    ∑ a : Fin 8, (gellMannE a * X).trace.re * (gellMannE a * Y).trace.re =
      (1 / 2 : ℝ) * (star X * Y).trace.re - (1 / 2 : ℝ) * (X * Y).trace.re -
        (1 / 3 : ℝ) * (X.trace.im * Y.trace.im) := by
  rw [Fin.sum_univ_eight,
    gellMannE_trace_re_0, gellMannE_trace_re_0,
    gellMannE_trace_re_1, gellMannE_trace_re_1,
    gellMannE_trace_re_2, gellMannE_trace_re_2,
    gellMannE_trace_re_3, gellMannE_trace_re_3,
    gellMannE_trace_re_4, gellMannE_trace_re_4,
    gellMannE_trace_re_5, gellMannE_trace_re_5,
    gellMannE_trace_re_6, gellMannE_trace_re_6,
    gellMannE_trace_re_7, gellMannE_trace_re_7]
  have hpair (a b c d : ℂ) :
      ((Real.sqrt 2)⁻¹ * (a.re - b.re)) * ((Real.sqrt 2)⁻¹ * (c.re - d.re)) +
      (-((Real.sqrt 2)⁻¹ * (a.im + b.im))) * (-((Real.sqrt 2)⁻¹ * (c.im + d.im))) =
      (1 / 2 : ℝ) * ((conj a * c + conj b * d).re - (a * d + b * c).re) := by
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := invS2_real_sq
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    calc _ = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) *
            ((a.re - b.re) * (c.re - d.re) + (a.im + b.im) * (c.im + d.im)) := by ring
      _ = (1 / 2 : ℝ) * ((a.re - b.re) * (c.re - d.re) + (a.im + b.im) * (c.im + d.im)) := by rw [h2]
      _ = _ := by ring
  have hdiag (x0 x1 x2 y0 y1 y2 : ℝ) :
      (-((Real.sqrt 2)⁻¹ * (x0 - x1))) * (-((Real.sqrt 2)⁻¹ * (y0 - y1))) +
      (-((Real.sqrt 6)⁻¹ * (x0 + x1 - 2 * x2))) * (-((Real.sqrt 6)⁻¹ * (y0 + y1 - 2 * y2))) =
      (x0 * y0 + x1 * y1 + x2 * y2) - (1 / 3 : ℝ) * ((x0 + x1 + x2) * (y0 + y1 + y2)) := by
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := invS2_real_sq
    have h6 : (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = 1 / 6 := invS6_real_sq
    calc _ = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * ((x0 - x1) * (y0 - y1)) +
             ((Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹) * ((x0 + x1 - 2 * x2) * (y0 + y1 - 2 * y2)) := by ring
      _ = (1 / 2 : ℝ) * ((x0 - x1) * (y0 - y1)) +
          (1 / 6 : ℝ) * ((x0 + x1 - 2 * x2) * (y0 + y1 - 2 * y2)) := by rw [h2, h6]
      _ = _ := by ring
  have hp01 := hpair (X 1 0) (X 0 1) (Y 1 0) (Y 0 1)
  have hp02 := hpair (X 2 0) (X 0 2) (Y 2 0) (Y 0 2)
  have hp12 := hpair (X 2 1) (X 1 2) (Y 2 1) (Y 1 2)
  have hdg := hdiag (X 0 0).im (X 1 1).im (X 2 2).im (Y 0 0).im (Y 1 1).im (Y 2 2).im
  have hstar_tr : (star X * Y).trace.re =
      (conj (X 0 0) * Y 0 0).re + (conj (X 1 1) * Y 1 1).re + (conj (X 2 2) * Y 2 2).re +
      (conj (X 1 0) * Y 1 0 + conj (X 0 1) * Y 0 1).re +
      (conj (X 2 0) * Y 2 0 + conj (X 0 2) * Y 0 2).re +
      (conj (X 2 1) * Y 2 1 + conj (X 1 2) * Y 1 2).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
      Complex.star_def, Fin.sum_univ_three, Complex.add_re]
    ring
  have hmul_tr : (X * Y).trace.re =
      (X 0 0 * Y 0 0).re + (X 1 1 * Y 1 1).re + (X 2 2 * Y 2 2).re +
      (X 1 0 * Y 0 1 + X 0 1 * Y 1 0).re +
      (X 2 0 * Y 0 2 + X 0 2 * Y 2 0).re +
      (X 2 1 * Y 1 2 + X 1 2 * Y 2 1).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, Complex.add_re]
    ring
  have htr_im_X : X.trace.im = (X 0 0).im + (X 1 1).im + (X 2 2).im := by
    simp [Matrix.trace, Fin.sum_univ_three]
  have htr_im_Y : Y.trace.im = (Y 0 0).im + (Y 1 1).im + (Y 2 2).im := by
    simp [Matrix.trace, Fin.sum_univ_three]
  have hdiag_re (z w : ℂ) : (1 / 2 : ℝ) * ((conj z * w).re - (z * w).re) = z.im * w.im := by
    simp [Complex.mul_re]; ring
  have hd0 := hdiag_re (X 0 0) (Y 0 0)
  have hd1 := hdiag_re (X 1 1) (Y 1 1)
  have hd2 := hdiag_re (X 2 2) (Y 2 2)
  rw [hstar_tr, hmul_tr, htr_im_X, htr_im_Y]
  linarith

/-! ## 2. Centered Casimir Fluctuation `G0c`, Quadratic Form `qFunc`, and Sharp `(2, 2)` Weingarten Bound `11 / 324` -/

/-- Centered Casimir-projection fluctuation appearing in `⟨∇ h, ∇ Δ⟩` on `SU(3)`. -/
def G0c (A M : M3) (v : G3) : ℝ :=
  -(1 / 2 : ℝ) * (su3Mat v * A * su3Mat v * M).trace.re -
    (1 / 3 : ℝ) * ((su3Mat v * A).trace.im * (su3Mat v * M).trace.im -
      (1 / 6 : ℝ) * (star M * A).trace.re)

/-- Nonnegative Casimir gradient norm squared `∑_a (Re Tr(E_a v A))²` on `SU(3)`. -/
def qFunc (A : M3) (v : G3) : ℝ :=
  (1 / 2 : ℝ) * ‖A‖ ^ 2 - (1 / 2 : ℝ) * (su3Mat v * A * su3Mat v * A).trace.re -
    (1 / 3 : ℝ) * ((su3Mat v * A).trace.im) ^ 2

lemma G0c_continuous (A M : M3) : Continuous (G0c A M) := by
  unfold G0c
  have h1 : Continuous (fun v : G3 => (su3Mat v * A * su3Mat v * M).trace.re) :=
    Complex.continuous_re.comp ((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace)
  have h2 : Continuous (fun v : G3 => (su3Mat v * A).trace.im) :=
    Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)
  have h3 : Continuous (fun v : G3 => (su3Mat v * M).trace.im) :=
    Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)
  exact (continuous_const.mul h1).sub (continuous_const.mul ((h2.mul h3).sub continuous_const))

lemma qFunc_continuous (A : M3) : Continuous (qFunc A) := by
  unfold qFunc
  have h1 : Continuous (fun v : G3 => (su3Mat v * A * su3Mat v * A).trace.re) :=
    Complex.continuous_re.comp ((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace)
  have h2 : Continuous (fun v : G3 => (su3Mat v * A).trace.im) :=
    Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)
  exact (continuous_const.sub (continuous_const.mul h1)).sub (continuous_const.mul (h2.pow 2))

/-- Exact Casimir inner product of directional derivatives of linear traces on `SU(3)`. -/
theorem gellMannE_grad_trace_inner (A M : M3) (v : G3) :
    ∑ a : Fin 8, (gellMannE a * su3Mat v * A).trace.re * (gellMannE a * su3Mat v * M).trace.re =
      (4 / 9 : ℝ) * (star M * A).trace.re + G0c A M v := by
  have hmul (B : M3) (a : Fin 8) : gellMannE a * su3Mat v * B = gellMannE a * (su3Mat v * B) :=
    Matrix.mul_assoc _ _ _
  simp_rw [hmul]
  rw [gellMannE_proj_inner]
  have hstar : (star (su3Mat v * A) * (su3Mat v * M)).trace.re = (star M * A).trace.re := by
    have h1 : star (su3Mat v * A) * (su3Mat v * M) = star A * M := by
      rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star (su3Mat v)), (su3Mat_unitary v).1, Matrix.one_mul]
    rw [h1]
    have h2 : star (star A * M) = star M * A := by simp [star_mul]
    have htr : (star (star A * M)).trace = conj (star A * M).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.star_apply, map_sum, Complex.star_def]
    rw [← h2, htr, Complex.conj_re]
  have hassoc : (su3Mat v * A * (su3Mat v * M)).trace.re = (su3Mat v * A * su3Mat v * M).trace.re := by
    rw [Matrix.mul_assoc (su3Mat v * A)]
  rw [hstar, hassoc]
  unfold G0c; ring

/-- Exact identity `∑_a (Re Tr(E_a v A))² = qFunc A v = (4/9) ‖A‖_F² + G0c A A v ≥ 0`. -/
theorem qFunc_eq_sum_sq (A : M3) (v : G3) :
    qFunc A v = ∑ a : Fin 8, ((gellMannE a * su3Mat v * A).trace.re) ^ 2 := by
  have h := gellMannE_grad_trace_inner A A v
  simp_rw [← sq] at h
  rw [h, ← w1_frob_norm_sq_eq A]
  unfold qFunc G0c
  rw [w1_frob_norm_sq_eq A]; ring

theorem qFunc_nonneg (A : M3) (v : G3) : 0 ≤ qFunc A v := by
  rw [qFunc_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem qFunc_eq_const_add_G0c (A : M3) (v : G3) :
    qFunc A v = (4 / 9 : ℝ) * ‖A‖ ^ 2 + G0c A A v := by
  unfold qFunc G0c; rw [w1_frob_norm_sq_eq A]; ring

private lemma w1_trace_as_prod_sum (v : G3) (C : M3) :
    (su3Mat v * C).trace = ∑ p : Fin 3 × Fin 3, su3Mat v p.1 p.2 * C p.2 p.1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]

private lemma w1_trace2_as_prod_sum (v : G3) (A M : M3) :
    (su3Mat v * A * su3Mat v * M).trace =
      ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
        (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1 p.2.2) * (A p.1.2 p.2.1 * M p.2.2 p.1.1) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  trans ∑ a₁ : Fin 3, ∑ b₂ : Fin 3, ∑ a₂ : Fin 3, ∑ b₁ : Fin 3,
      (su3Mat v a₁ b₁ * su3Mat v a₂ b₂) * (A b₁ a₂ * M b₂ a₁)
  · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun b₁ _ => by ring
  · refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    trans ∑ a₂ : Fin 3, ∑ b₁ : Fin 3, ∑ b₂ : Fin 3,
        (su3Mat v a₁ b₁ * su3Mat v a₂ b₂) * (A b₁ a₂ * M b₂ a₁)
    · refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_comm
    · exact Finset.sum_comm

private lemma w1_sum_mul_two {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → ℂ) (g : κ → ℂ) :
    (∑ a, f a) * (∑ b, g b) = ∑ p : ι × κ, f p.1 * g p.2 := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.mul_sum ..

private lemma w1_sum_mul_three {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (f₁ : ι₁ → ℂ) (f₂ : ι₂ → ℂ) (f₃ : ι₃ → ℂ) :
    (∑ a, f₁ a) * (∑ b, f₂ b) * (∑ c, f₃ c) = ∑ p : ι₁ × ι₂ × ι₃, f₁ p.1 * f₂ p.2.1 * f₃ p.2.2 := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum (s := Finset.univ) (a := f₁ a), Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.mul_sum ..

private lemma w1_sum_mul_four {ι : Type*} [Fintype ι] (f₁ f₂ f₃ f₄ : ι → ℂ) :
    (∑ a, f₁ a) * (∑ b, f₂ b) * (∑ c, f₃ c) * (∑ d, f₄ d) =
      ∑ p : ι × ι × ι × ι, f₁ p.1 * f₂ p.2.1 * f₃ p.2.2.1 * f₄ p.2.2.2 := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum (s := Finset.univ) (a := f₁ a), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum (s := Finset.univ) (a := f₁ a * f₂ b), Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.mul_sum ..

/-- Exact Haar vanishing of `Tr(v A v M)`. -/
theorem su3_haar_trace2_zero (A M : M3) :
    (∫ v : G3, (su3Mat v * A * su3Mat v * M).trace ∂su3Haar) = 0 := by
  simp_rw [w1_trace2_as_prod_sum]
  rw [w1_int_finsetSum Finset.univ fun p _ => by exact ((w1_entry_cont _ _).mul (w1_entry_cont _ _)).mul continuous_const]
  refine Finset.sum_eq_zero fun p _ => by rw [integral_mul_const, su3_haar_entry_mul_zero, zero_mul]

/-- Exact Haar second moment of imaginary traces:
`∫ Im Tr(v A) Im Tr(v M) dμ = (1 / 6) Re Tr(M^* A)`. -/
theorem su3_haar_im_trace_mul (A M : M3) :
    (∫ v : G3, (su3Mat v * A).trace.im * (su3Mat v * M).trace.im ∂su3Haar) =
      (1 / 6 : ℝ) * (star M * A).trace.re := by
  have htrA : Continuous (fun v : G3 => (su3Mat v * A).trace) :=
    (su3Mat_continuous.mul continuous_const).matrix_trace
  have htrM : Continuous (fun v : G3 => (su3Mat v * M).trace) :=
    (su3Mat_continuous.mul continuous_const).matrix_trace
  have halg (z w : ℂ) : z.im * w.im = ((z * conj w).re - (z * w).re) / 2 := by
    simp [Complex.mul_re]
  have hzw : (∫ v : G3, (su3Mat v * A).trace * (su3Mat v * M).trace ∂su3Haar) = 0 := by
    have hexp (v : G3) : (su3Mat v * A).trace * (su3Mat v * M).trace =
        ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1 p.2.2) * (A p.1.2 p.1.1 * M p.2.2 p.2.1) := by
      rw [w1_trace_as_prod_sum, w1_trace_as_prod_sum, w1_sum_mul_two]
      refine Finset.sum_congr rfl fun p _ => by ring
    simp_rw [hexp]
    rw [w1_int_finsetSum Finset.univ fun p _ => by exact ((w1_entry_cont _ _).mul (w1_entry_cont _ _)).mul continuous_const]
    refine Finset.sum_eq_zero fun p _ => by rw [integral_mul_const, su3_haar_entry_mul_zero, zero_mul]
  have hzcw : (∫ v : G3, (su3Mat v * A).trace * conj ((su3Mat v * M).trace) ∂su3Haar) =
      (1 / 3 : ℂ) * (star M * A).trace := by
    have hexp (v : G3) : (su3Mat v * A).trace * conj ((su3Mat v * M).trace) =
        ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (su3Mat v p.1.1 p.1.2 * conj (su3Mat v p.2.1 p.2.2)) * (A p.1.2 p.1.1 * conj (M p.2.2 p.2.1)) := by
      rw [w1_trace_as_prod_sum, w1_trace_as_prod_sum, map_sum, w1_sum_mul_two]
      refine Finset.sum_congr rfl fun p _ => by rw [map_mul]; ring
    simp_rw [hexp]
    rw [w1_int_finsetSum Finset.univ fun p _ => by exact ((w1_entry_cont _ _).mul
      (Complex.continuous_conj.comp (w1_entry_cont _ _))).mul continuous_const]
    simp_rw [integral_mul_const, su3_haar_entry_conj_mul, Fintype.sum_prod_type, ite_mul, zero_mul]
    trans ∑ a : Fin 3, ∑ b : Fin 3, (1 / 3 : ℂ) * (A b a * conj (M b a))
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
      rw [Finset.sum_eq_single b (fun d _ hd => by simp [Ne.symm hd]) (by simp)]; simp
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
        Complex.star_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hre1 : (∫ v : G3, ((su3Mat v * A).trace * (su3Mat v * M).trace).re ∂su3Haar) = 0 := by
    rw [w1_int_re (by exact htrA.mul htrM), hzw]; simp
  have hre2 : (∫ v : G3, ((su3Mat v * A).trace * conj ((su3Mat v * M).trace)).re ∂su3Haar) =
      (1 / 3 : ℝ) * (star M * A).trace.re := by
    rw [w1_int_re (by exact htrA.mul (Complex.continuous_conj.comp htrM)), hzcw]
    simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.one_im,
      Complex.div_ofNat_im, zero_div, zero_mul, sub_zero]
  simp_rw [halg]
  rw [integral_div, w1_int_sub (by fun_prop) (by fun_prop), hre2, hre1]
  ring

/-- Exact zero Haar expectation of `G0c A M` (`∫ G0c A M ∂su3Haar = 0`). -/
theorem su3_haar_G0c_zero (A M : M3) :
    (∫ v : G3, G0c A M v ∂su3Haar) = 0 := by
  unfold G0c
  have h1 : Continuous (fun v : G3 => (su3Mat v * A * su3Mat v * M).trace.re) :=
    Complex.continuous_re.comp ((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace)
  have h2 : Continuous (fun v : G3 => (su3Mat v * A).trace.im * (su3Mat v * M).trace.im) :=
    (Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)).mul
      (Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have hre0 : (∫ v : G3, (su3Mat v * A * su3Mat v * M).trace.re ∂su3Haar) = 0 := by
    rw [w1_int_re (by exact (((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace),
      su3_haar_trace2_zero]; simp
  rw [w1_int_sub (by fun_prop) (by fun_prop),
      integral_const_mul, hre0, mul_zero, zero_sub, integral_const_mul,
      w1_int_sub h2 continuous_const, su3_haar_im_trace_mul,
      integral_const, probReal_univ, one_smul]
  ring

/-- Exact Haar expectation of `qFunc A`: `∫ qFunc A ∂su3Haar = (4 / 9) ‖A‖_F²`. -/
theorem su3_haar_qFunc_eq (A : M3) :
    (∫ v : G3, qFunc A v ∂su3Haar) = (4 / 9 : ℝ) * ‖A‖ ^ 2 := by
  simp_rw [qFunc_eq_const_add_G0c]
  rw [integral_add (integrable_const _) (w1_cont_int (G0c_continuous A A)),
      integral_const, probReal_univ, one_smul, su3_haar_G0c_zero, add_zero]

set_option maxHeartbeats 1800000 in
/-- **Exact Sharp `(2, 2)` Weingarten Formula for `E_Haar[G0c(A, M)²]`:**
Expresses `∫ (G0c A M v)² ∂su3Haar` in closed form in terms of `‖A‖² ‖M‖²`, `‖X.trace‖²`, `(X.trace.re)²`,
`‖X‖² + ‖Y‖²`, and `(X * X).trace.re` (`X = M^* A`, `Y = A M^*`). -/
theorem su3_haar_G0c_sq_exact (A M : M3) :
    let X : M3 := star M * A
    let Y : M3 := A * star M
    (∫ v : G3, (G0c A M v) ^ 2 ∂su3Haar) =
      (13 / 576 : ℝ) * ‖A‖ ^ 2 * ‖M‖ ^ 2 + (11 / 576 : ℝ) * ‖X.trace‖ ^ 2 +
      (5 / 1296 : ℝ) * (X.trace.re) ^ 2 - (29 / 1728 : ℝ) * (‖X‖ ^ 2 + ‖Y‖ ^ 2) -
      (2 / 1728 : ℝ) * (X * X).trace.re := by
  intro X Y
  let pFn : G3 → ℂ := fun v => (su3Mat v * A * su3Mat v * M).trace
  let zFn : G3 → ℂ := fun v => (su3Mat v * A).trace
  let wFn : G3 → ℂ := fun v => (su3Mat v * M).trace
  have cp : Continuous pFn :=
    ((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace)
  have cz : Continuous zFn := (su3Mat_continuous.mul continuous_const).matrix_trace
  have cw : Continuous wFn := (su3Mat_continuous.mul continuous_const).matrix_trace
  have htrace_star (Z : M3) : (star Z).trace = conj Z.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.star_apply, map_sum, Complex.star_def]
  have htr_self (C : M3) : (star C * C).trace = ((‖C‖ ^ 2 : ℝ) : ℂ) := by
    have him : (star C * C).trace.im = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
    apply Complex.ext
    · rw [w1_frob_norm_sq_eq C, Complex.ofReal_re]
    · rw [him, Complex.ofReal_im]
  have hMA_conj : (star A * M).trace = conj X.trace := by
    have hst : star X = star A * M := by dsimp [X]; simp [star_mul]
    rw [← hst, htrace_star]
  have htrY_norm : (A * star M * M * star A).trace.re = ‖Y‖ ^ 2 := by
    rw [w1_frob_norm_sq_eq Y]
    have hst : star Y * Y = M * star A * A * star M := by dsimp [Y]; simp [star_mul, Matrix.mul_assoc]
    rw [hst]
    have hcyc : (A * star M * M * star A).trace = (M * star A * A * star M).trace := by
      calc (A * star M * M * star A).trace
          = (star A * (A * star M * M)).trace := Matrix.trace_mul_comm _ _
        _ = ((star A * A) * (star M * M)).trace := by simp [Matrix.mul_assoc]
        _ = ((star M * M) * (star A * A)).trace := Matrix.trace_mul_comm _ _
        _ = (star M * (M * star A * A)).trace := by simp [Matrix.mul_assoc]
        _ = (M * star A * A * star M).trace := Matrix.trace_mul_comm _ _
    rw [hcyc]
  have htrX_norm : (A * star A * M * star M).trace.re = ‖X‖ ^ 2 := by
    rw [w1_frob_norm_sq_eq X]
    have hst : star X * X = star A * M * star M * A := by dsimp [X]; simp [star_mul, Matrix.mul_assoc]
    rw [hst]
    calc (A * star A * M * star M).trace.re
        = (A * (star A * M * star M)).trace.re := by simp [Matrix.mul_assoc]
      _ = (star A * M * star M * A).trace.re := by rw [Matrix.trace_mul_comm]
  -- 1. Vanishing `(4, 0)` and `(3, 1)` integrals
  have hp_sq_zero : (∫ v : G3, pFn v * pFn v ∂su3Haar) = 0 := by
    have hexp (v : G3) : pFn v * pFn v =
        ∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)),
          (su3Mat v q.1.1.1 q.1.1.2 * su3Mat v q.1.2.1 q.1.2.2 *
           su3Mat v q.2.1.1 q.2.1.2 * su3Mat v q.2.2.1 q.2.2.2) *
          (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * A q.2.1.2 q.2.2.1 * M q.2.2.2 q.2.1.1) := by
      dsimp only [pFn]; rw [w1_trace2_as_prod_sum, w1_sum_mul_two]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hexp]
    rw [w1_int_finsetSum Finset.univ fun q _ => by exact ((((w1_entry_cont _ _).mul (w1_entry_cont _ _)).mul
      (w1_entry_cont _ _)).mul (w1_entry_cont _ _)).mul continuous_const]
    refine Finset.sum_eq_zero fun q _ => by rw [integral_mul_const, su3_haar_entry_four_zero, zero_mul]
  have hpzw_zero : (∫ v : G3, pFn v * zFn v * wFn v ∂su3Haar) = 0 := by
    have hexp (v : G3) : pFn v * zFn v * wFn v =
        ∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (su3Mat v q.1.1.1 q.1.1.2 * su3Mat v q.1.2.1 q.1.2.2 *
           su3Mat v q.2.1.1 q.2.1.2 * su3Mat v q.2.2.1 q.2.2.2) *
          (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * A q.2.1.2 q.2.1.1 * M q.2.2.2 q.2.2.1) := by
      dsimp only [pFn, zFn, wFn]; rw [w1_trace2_as_prod_sum, w1_trace_as_prod_sum, w1_trace_as_prod_sum, w1_sum_mul_three]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hexp]
    rw [w1_int_finsetSum Finset.univ fun q _ => by exact ((((w1_entry_cont _ _).mul (w1_entry_cont _ _)).mul
      (w1_entry_cont _ _)).mul (w1_entry_cont _ _)).mul continuous_const]
    refine Finset.sum_eq_zero fun q _ => by rw [integral_mul_const, su3_haar_entry_four_zero, zero_mul]
  have hpzcw_zero (C₁ C₂ : M3) :
      (∫ v : G3, pFn v * (su3Mat v * C₁).trace * conj ((su3Mat v * C₂).trace) ∂su3Haar) = 0 := by
    have hexp (v : G3) : pFn v * (su3Mat v * C₁).trace * conj ((su3Mat v * C₂).trace) =
        ∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (su3Mat v q.1.1.1 q.1.1.2 * su3Mat v q.1.2.1 q.1.2.2 *
           su3Mat v q.2.1.1 q.2.1.2 * conj (su3Mat v q.2.2.1 q.2.2.2)) *
          (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * C₁ q.2.1.2 q.2.1.1 * conj (C₂ q.2.2.2 q.2.2.1)) := by
      dsimp only [pFn]; rw [w1_trace2_as_prod_sum, w1_trace_as_prod_sum, w1_trace_as_prod_sum, map_sum, w1_sum_mul_three]
      refine Finset.sum_congr rfl fun q _ => by rw [map_mul]; ring
    simp_rw [hexp]
    rw [w1_int_finsetSum Finset.univ fun q _ => by exact ((((w1_entry_cont _ _).mul (w1_entry_cont _ _)).mul
      (w1_entry_cont _ _)).mul (Complex.continuous_conj.comp (w1_entry_cont _ _))).mul continuous_const]
    refine Finset.sum_eq_zero fun q _ => by
      rw [integral_mul_const, su3_haar_entry_three_conj_one_zero, zero_mul]
  -- 2. Exact `T1 = ∫ (pFn * conj pFn).re`
  have hT1 : (∫ v : G3, (pFn v * conj (pFn v)).re ∂su3Haar) =
      (1 / 8 : ℝ) * (‖A‖ ^ 2 * ‖M‖ ^ 2 + ‖X.trace‖ ^ 2) - (1 / 24 : ℝ) * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
    have hC : (∫ v : G3, pFn v * conj (pFn v) ∂su3Haar) =
        (1 / 8 : ℂ) * ((star A * A).trace * (star M * M).trace + (star M * A).trace * (star A * M).trace) -
        (1 / 24 : ℂ) * ((A * star M * M * star A).trace + (A * star A * M * star M).trace) := by
      have hexp (v : G3) : pFn v * conj (pFn v) =
          ∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)),
            (su3Mat v q.1.1.1 q.1.1.2 * su3Mat v q.1.2.1 q.1.2.2 *
             conj (su3Mat v q.2.1.1 q.2.1.2) * conj (su3Mat v q.2.2.1 q.2.2.2)) *
            (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.2.1) * conj (M q.2.2.2 q.2.1.1)) := by
        dsimp only [pFn]; rw [w1_trace2_as_prod_sum, map_sum, w1_sum_mul_two]
        refine Finset.sum_congr rfl fun q _ => by simp only [map_mul]; ring
      simp_rw [hexp]
      rw [w1_int_finsetSum Finset.univ fun q _ => by exact ((((w1_entry_cont _ _).mul (w1_entry_cont _ _)).mul
        (Complex.continuous_conj.comp (w1_entry_cont _ _))).mul
        (Complex.continuous_conj.comp (w1_entry_cont _ _))).mul continuous_const]
      simp_rw [integral_mul_const, su3_haar_entry_two_two]
      have hsplit :
          (∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)),
            ((1 / 8 : ℂ) * ((if q.1.1.1 = q.2.1.1 ∧ q.1.2.1 = q.2.2.1 ∧ q.1.1.2 = q.2.1.2 ∧ q.1.2.2 = q.2.2.2 then 1 else 0) +
                            (if q.1.1.1 = q.2.2.1 ∧ q.1.2.1 = q.2.1.1 ∧ q.1.1.2 = q.2.2.2 ∧ q.1.2.2 = q.2.1.2 then 1 else 0)) -
             (1 / 24 : ℂ) * ((if q.1.1.1 = q.2.1.1 ∧ q.1.2.1 = q.2.2.1 ∧ q.1.1.2 = q.2.2.2 ∧ q.1.2.2 = q.2.1.2 then 1 else 0) +
                             (if q.1.1.1 = q.2.2.1 ∧ q.1.2.1 = q.2.1.1 ∧ q.1.1.2 = q.2.1.2 ∧ q.1.2.2 = q.2.2.2 then 1 else 0))) *
            (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.2.1) * conj (M q.2.2.2 q.2.1.1))) =
          (1 / 8 : ℂ) *
            ((∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)),
              (if q.1.1.1 = q.2.1.1 ∧ q.1.2.1 = q.2.2.1 ∧ q.1.1.2 = q.2.1.2 ∧ q.1.2.2 = q.2.2.2 then (1 : ℂ) else 0) *
                (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.2.1) * conj (M q.2.2.2 q.2.1.1))) +
             (∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)),
              (if q.1.1.1 = q.2.2.1 ∧ q.1.2.1 = q.2.1.1 ∧ q.1.1.2 = q.2.2.2 ∧ q.1.2.2 = q.2.1.2 then (1 : ℂ) else 0) *
                (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.2.1) * conj (M q.2.2.2 q.2.1.1)))) -
          (1 / 24 : ℂ) *
            ((∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)),
              (if q.1.1.1 = q.2.1.1 ∧ q.1.2.1 = q.2.2.1 ∧ q.1.1.2 = q.2.2.2 ∧ q.1.2.2 = q.2.1.2 then (1 : ℂ) else 0) *
                (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.2.1) * conj (M q.2.2.2 q.2.1.1))) +
             (∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)),
              (if q.1.1.1 = q.2.2.1 ∧ q.1.2.1 = q.2.1.1 ∧ q.1.1.2 = q.2.1.2 ∧ q.1.2.2 = q.2.2.2 then (1 : ℂ) else 0) *
                (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.2.1) * conj (M q.2.2.2 q.2.1.1)))) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hsplit]
      have hs1 : (∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)),
          (if q.1.1.1 = q.2.1.1 ∧ q.1.2.1 = q.2.2.1 ∧ q.1.1.2 = q.2.1.2 ∧ q.1.2.2 = q.2.2.2 then (1 : ℂ) else 0) *
            (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.2.1) * conj (M q.2.2.2 q.2.1.1))) =
          (star A * A).trace * (star M * M).trace := by
        simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
        trans ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
            A b₁ a₂ * M b₂ a₁ * conj (A b₁ a₂) * conj (M b₂ a₁)
        · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_eq_single a₁ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₁ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
          rw [Finset.sum_eq_single a₂ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₂ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
        · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.star_def]
          symm
          rw [Finset.sum_mul]; trans ∑ a₂ : Fin 3, ∑ b₁ : Fin 3, ∑ a₁ : Fin 3, ∑ b₂ : Fin 3,
              A b₁ a₂ * M b₂ a₁ * conj (A b₁ a₂) * conj (M b₂ a₁)
          · refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₂ _ => by ring
          · rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
            trans ∑ b₁ : Fin 3, ∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
                A b₁ a₂ * M b₂ a₁ * conj (A b₁ a₂) * conj (M b₂ a₁)
            · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
            · exact Finset.sum_comm
      have hs2 : (∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)),
          (if q.1.1.1 = q.2.2.1 ∧ q.1.2.1 = q.2.1.1 ∧ q.1.1.2 = q.2.2.2 ∧ q.1.2.2 = q.2.1.2 then (1 : ℂ) else 0) *
            (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.2.1) * conj (M q.2.2.2 q.2.1.1))) =
          (star M * A).trace * (star A * M).trace := by
        simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
        trans ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
            A b₁ a₂ * M b₂ a₁ * conj (A b₂ a₁) * conj (M b₁ a₂)
        · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_eq_single a₂ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₂ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
          rw [Finset.sum_eq_single a₁ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₁ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
        · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.star_def]
          symm
          rw [Finset.sum_mul]; trans ∑ a₂ : Fin 3, ∑ b₁ : Fin 3, ∑ a₁ : Fin 3, ∑ b₂ : Fin 3,
              A b₁ a₂ * M b₂ a₁ * conj (A b₂ a₁) * conj (M b₁ a₂)
          · refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₂ _ => by ring
          · rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
            trans ∑ b₁ : Fin 3, ∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
                A b₁ a₂ * M b₂ a₁ * conj (A b₂ a₁) * conj (M b₁ a₂)
            · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
            · exact Finset.sum_comm
      have hs3 : (∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)),
          (if q.1.1.1 = q.2.1.1 ∧ q.1.2.1 = q.2.2.1 ∧ q.1.1.2 = q.2.2.2 ∧ q.1.2.2 = q.2.1.2 then (1 : ℂ) else 0) *
            (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.2.1) * conj (M q.2.2.2 q.2.1.1))) =
          (A * star A * M * star M).trace := by
        simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
        trans ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
            A b₁ a₂ * M b₂ a₁ * conj (A b₂ a₂) * conj (M b₁ a₁)
        · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_eq_single a₁ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₂ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
          rw [Finset.sum_eq_single a₂ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₁ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
        · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
            Complex.star_def, Finset.sum_mul]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun a₂ _ => by ring
      have hs4 : (∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)),
          (if q.1.1.1 = q.2.2.1 ∧ q.1.2.1 = q.2.1.1 ∧ q.1.1.2 = q.2.1.2 ∧ q.1.2.2 = q.2.2.2 then (1 : ℂ) else 0) *
            (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.2.1) * conj (M q.2.2.2 q.2.1.1))) =
          (A * star M * M * star A).trace := by
        simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
        trans ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
            A b₁ a₂ * M b₂ a₁ * conj (A b₁ a₁) * conj (M b₂ a₂)
        · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_eq_single a₂ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₁ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
          rw [Finset.sum_eq_single a₁ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₂ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
        · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
            Complex.star_def, Finset.sum_mul]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun a₂ _ => by ring
      rw [hs1, hs2, hs3, hs4]; ring
    rw [w1_int_re (by exact cp.mul (Complex.continuous_conj.comp cp)), hC, htr_self A, htr_self M, hMA_conj]
    have hXp : (star M * A).trace * conj X.trace = ((‖X.trace‖ ^ 2 : ℝ) : ℂ) := by
      change X.trace * conj X.trace = _; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hXp]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im, zero_div,
      zero_mul, sub_zero, htrY_norm, htrX_norm]
    ring
  -- 3. Exact `T2 = ∫ (pFn * conj zFn * conj wFn).re`
  have hT2 : (∫ v : G3, (pFn v * conj (zFn v) * conj (wFn v)).re ∂su3Haar) =
      (1 / 8 : ℝ) * (‖Y‖ ^ 2 + ‖X‖ ^ 2) - (1 / 24 : ℝ) * (‖X.trace‖ ^ 2 + ‖A‖ ^ 2 * ‖M‖ ^ 2) := by
    have hC : (∫ v : G3, pFn v * conj (zFn v) * conj (wFn v) ∂su3Haar) =
        (1 / 8 : ℂ) * ((A * star M * M * star A).trace + (A * star A * M * star M).trace) -
        (1 / 24 : ℂ) * ((star M * A).trace * (star A * M).trace + (star A * A).trace * (star M * M).trace) := by
      have hexp (v : G3) : pFn v * conj (zFn v) * conj (wFn v) =
          ∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
            (su3Mat v q.1.1.1 q.1.1.2 * su3Mat v q.1.2.1 q.1.2.2 *
             conj (su3Mat v q.2.1.1 q.2.1.2) * conj (su3Mat v q.2.2.1 q.2.2.2)) *
            (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.1.1) * conj (M q.2.2.2 q.2.2.1)) := by
        dsimp only [pFn, zFn, wFn]; rw [w1_trace2_as_prod_sum, w1_trace_as_prod_sum, w1_trace_as_prod_sum, map_sum, map_sum, w1_sum_mul_three]
        refine Finset.sum_congr rfl fun q _ => by simp only [map_mul]; ring
      simp_rw [hexp]
      rw [w1_int_finsetSum Finset.univ fun q _ => by exact ((((w1_entry_cont _ _).mul (w1_entry_cont _ _)).mul
        (Complex.continuous_conj.comp (w1_entry_cont _ _))).mul
        (Complex.continuous_conj.comp (w1_entry_cont _ _))).mul continuous_const]
      simp_rw [integral_mul_const, su3_haar_entry_two_two]
      have hsplit :
          (∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
            ((1 / 8 : ℂ) * ((if q.1.1.1 = q.2.1.1 ∧ q.1.2.1 = q.2.2.1 ∧ q.1.1.2 = q.2.1.2 ∧ q.1.2.2 = q.2.2.2 then 1 else 0) +
                            (if q.1.1.1 = q.2.2.1 ∧ q.1.2.1 = q.2.1.1 ∧ q.1.1.2 = q.2.2.2 ∧ q.1.2.2 = q.2.1.2 then 1 else 0)) -
             (1 / 24 : ℂ) * ((if q.1.1.1 = q.2.1.1 ∧ q.1.2.1 = q.2.2.1 ∧ q.1.1.2 = q.2.2.2 ∧ q.1.2.2 = q.2.1.2 then 1 else 0) +
                             (if q.1.1.1 = q.2.2.1 ∧ q.1.2.1 = q.2.1.1 ∧ q.1.1.2 = q.2.1.2 ∧ q.1.2.2 = q.2.2.2 then 1 else 0))) *
            (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.1.1) * conj (M q.2.2.2 q.2.2.1))) =
          (1 / 8 : ℂ) *
            ((∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
              (if q.1.1.1 = q.2.1.1 ∧ q.1.2.1 = q.2.2.1 ∧ q.1.1.2 = q.2.1.2 ∧ q.1.2.2 = q.2.2.2 then (1 : ℂ) else 0) *
                (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.1.1) * conj (M q.2.2.2 q.2.2.1))) +
             (∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
              (if q.1.1.1 = q.2.2.1 ∧ q.1.2.1 = q.2.1.1 ∧ q.1.1.2 = q.2.2.2 ∧ q.1.2.2 = q.2.1.2 then (1 : ℂ) else 0) *
                (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.1.1) * conj (M q.2.2.2 q.2.2.1)))) -
          (1 / 24 : ℂ) *
            ((∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
              (if q.1.1.1 = q.2.1.1 ∧ q.1.2.1 = q.2.2.1 ∧ q.1.1.2 = q.2.2.2 ∧ q.1.2.2 = q.2.1.2 then (1 : ℂ) else 0) *
                (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.1.1) * conj (M q.2.2.2 q.2.2.1))) +
             (∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
              (if q.1.1.1 = q.2.2.1 ∧ q.1.2.1 = q.2.1.1 ∧ q.1.1.2 = q.2.1.2 ∧ q.1.2.2 = q.2.2.2 then (1 : ℂ) else 0) *
                (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.1.1) * conj (M q.2.2.2 q.2.2.1)))) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hsplit]
      have hs1 : (∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (if q.1.1.1 = q.2.1.1 ∧ q.1.2.1 = q.2.2.1 ∧ q.1.1.2 = q.2.1.2 ∧ q.1.2.2 = q.2.2.2 then (1 : ℂ) else 0) *
            (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.1.1) * conj (M q.2.2.2 q.2.2.1))) =
          (A * star M * M * star A).trace := by
        simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
        trans ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
            A b₁ a₂ * M b₂ a₁ * conj (A b₁ a₁) * conj (M b₂ a₂)
        · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_eq_single a₁ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₁ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
          rw [Finset.sum_eq_single a₂ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₂ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
        · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
            Complex.star_def, Finset.sum_mul]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun a₂ _ => by ring
      have hs2 : (∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (if q.1.1.1 = q.2.2.1 ∧ q.1.2.1 = q.2.1.1 ∧ q.1.1.2 = q.2.2.2 ∧ q.1.2.2 = q.2.1.2 then (1 : ℂ) else 0) *
            (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.1.1) * conj (M q.2.2.2 q.2.2.1))) =
          (A * star A * M * star M).trace := by
        simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
        trans ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
            A b₁ a₂ * M b₂ a₁ * conj (A b₂ a₂) * conj (M b₁ a₁)
        · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_eq_single a₂ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₂ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
          rw [Finset.sum_eq_single a₁ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₁ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
        · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
            Complex.star_def, Finset.sum_mul]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun a₂ _ => by ring
      have hs3 : (∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (if q.1.1.1 = q.2.1.1 ∧ q.1.2.1 = q.2.2.1 ∧ q.1.1.2 = q.2.2.2 ∧ q.1.2.2 = q.2.1.2 then (1 : ℂ) else 0) *
            (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.1.1) * conj (M q.2.2.2 q.2.2.1))) =
          (star M * A).trace * (star A * M).trace := by
        simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
        trans ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
            A b₁ a₂ * M b₂ a₁ * conj (A b₂ a₁) * conj (M b₁ a₂)
        · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_eq_single a₁ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₂ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
          rw [Finset.sum_eq_single a₂ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₁ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
        · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.star_def]
          symm
          rw [Finset.sum_mul]; trans ∑ a₂ : Fin 3, ∑ b₁ : Fin 3, ∑ a₁ : Fin 3, ∑ b₂ : Fin 3,
              A b₁ a₂ * M b₂ a₁ * conj (A b₂ a₁) * conj (M b₁ a₂)
          · refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₂ _ => by ring
          · rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
            trans ∑ b₁ : Fin 3, ∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
                A b₁ a₂ * M b₂ a₁ * conj (A b₂ a₁) * conj (M b₁ a₂)
            · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
            · exact Finset.sum_comm
      have hs4 : (∑ q : ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (if q.1.1.1 = q.2.2.1 ∧ q.1.2.1 = q.2.1.1 ∧ q.1.1.2 = q.2.1.2 ∧ q.1.2.2 = q.2.2.2 then (1 : ℂ) else 0) *
            (A q.1.1.2 q.1.2.1 * M q.1.2.2 q.1.1.1 * conj (A q.2.1.2 q.2.1.1) * conj (M q.2.2.2 q.2.2.1))) =
          (star A * A).trace * (star M * M).trace := by
        simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
        trans ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
            A b₁ a₂ * M b₂ a₁ * conj (A b₁ a₂) * conj (M b₂ a₁)
        · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_eq_single a₂ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₁ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
          rw [Finset.sum_eq_single a₁ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₂ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
        · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.star_def]
          symm
          rw [Finset.sum_mul]; trans ∑ a₂ : Fin 3, ∑ b₁ : Fin 3, ∑ a₁ : Fin 3, ∑ b₂ : Fin 3,
              A b₁ a₂ * M b₂ a₁ * conj (A b₁ a₂) * conj (M b₂ a₁)
          · refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₂ _ => by ring
          · rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
            trans ∑ b₁ : Fin 3, ∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
                A b₁ a₂ * M b₂ a₁ * conj (A b₁ a₂) * conj (M b₂ a₁)
            · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
            · exact Finset.sum_comm
      rw [hs1, hs2, hs3, hs4]
    rw [w1_int_re (by exact (cp.mul (Complex.continuous_conj.comp cz)).mul (Complex.continuous_conj.comp cw)),
      hC, htr_self A, htr_self M, hMA_conj]
    have hXp : (star M * A).trace * conj X.trace = ((‖X.trace‖ ^ 2 : ℝ) : ℂ) := by
      change X.trace * conj X.trace = _; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hXp]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im, zero_div,
      zero_mul, sub_zero, htrY_norm, htrX_norm]
  -- 4. Exact `T3 = ∫ (Im Tr(v A) * Im Tr(v M))²` (identical to `(Re Tr)² (Re Tr)²` via `A' = -i A, M' = -i M`!)
  have hT3 : (∫ v : G3, ((zFn v).im) ^ 2 * ((wFn v).im) ^ 2 ∂su3Haar) =
      (1 / 32 : ℝ) * ‖A‖ ^ 2 * ‖M‖ ^ 2 + (1 / 16 : ℝ) * (X.trace.re) ^ 2 -
      (1 / 96 : ℝ) * (‖Y‖ ^ 2 + ‖X‖ ^ 2 + (X * X).trace.re) := by
    have halg (z w : ℂ) :
        z.im ^ 2 * w.im ^ 2 =
          (4 * (z * w * conj z * conj w).re + 2 * (z * z * conj w * conj w).re +
           2 * (z * z * w * w).re - 4 * (z * z * w * conj w).re - 4 * (z * w * w * conj z).re) / 16 := by
      simp [Complex.mul_re]; ring
    have h40 : (∫ v : G3, zFn v * zFn v * wFn v * wFn v ∂su3Haar) = 0 := by
      have hexp (v : G3) : zFn v * zFn v * wFn v * wFn v =
          ∑ q : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
            (su3Mat v q.1.1 q.1.2 * su3Mat v q.2.1.1 q.2.1.2 *
             su3Mat v q.2.2.1.1 q.2.2.1.2 * su3Mat v q.2.2.2.1 q.2.2.2.2) *
            (A q.1.2 q.1.1 * A q.2.1.2 q.2.1.1 * M q.2.2.1.2 q.2.2.1.1 * M q.2.2.2.2 q.2.2.2.1) := by
        dsimp only [zFn, wFn]; rw [w1_trace_as_prod_sum, w1_trace_as_prod_sum, w1_sum_mul_four]
        refine Finset.sum_congr rfl fun q _ => by ring
      simp_rw [hexp]
      rw [w1_int_finsetSum Finset.univ fun q _ => by exact ((((w1_entry_cont _ _).mul (w1_entry_cont _ _)).mul
        (w1_entry_cont _ _)).mul (w1_entry_cont _ _)).mul continuous_const]
      refine Finset.sum_eq_zero fun q _ => by rw [integral_mul_const, su3_haar_entry_four_zero, zero_mul]
    have h31 (C₁ C₂ C₃ C₄ : M3) :
        (∫ v : G3, (su3Mat v * C₁).trace * (su3Mat v * C₂).trace *
          (su3Mat v * C₃).trace * conj ((su3Mat v * C₄).trace) ∂su3Haar) = 0 := by
      have hexp (v : G3) : (su3Mat v * C₁).trace * (su3Mat v * C₂).trace *
          (su3Mat v * C₃).trace * conj ((su3Mat v * C₄).trace) =
          ∑ q : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
            (su3Mat v q.1.1 q.1.2 * su3Mat v q.2.1.1 q.2.1.2 *
             su3Mat v q.2.2.1.1 q.2.2.1.2 * conj (su3Mat v q.2.2.2.1 q.2.2.2.2)) *
            (C₁ q.1.2 q.1.1 * C₂ q.2.1.2 q.2.1.1 * C₃ q.2.2.1.2 q.2.2.1.1 * conj (C₄ q.2.2.2.2 q.2.2.2.1)) := by
        rw [w1_trace_as_prod_sum, w1_trace_as_prod_sum, w1_trace_as_prod_sum, w1_trace_as_prod_sum, map_sum, w1_sum_mul_four]
        refine Finset.sum_congr rfl fun q _ => by rw [map_mul]; ring
      simp_rw [hexp]
      rw [w1_int_finsetSum Finset.univ fun q _ => by exact ((((w1_entry_cont _ _).mul (w1_entry_cont _ _)).mul
        (w1_entry_cont _ _)).mul (Complex.continuous_conj.comp (w1_entry_cont _ _))).mul continuous_const]
      refine Finset.sum_eq_zero fun q _ => by rw [integral_mul_const, su3_haar_entry_three_conj_one_zero, zero_mul]
    have h22 (C₁ C₂ D₁ D₂ : M3) :
        (∫ v : G3, (su3Mat v * C₁).trace * (su3Mat v * C₂).trace *
          conj ((su3Mat v * D₁).trace) * conj ((su3Mat v * D₂).trace) ∂su3Haar) =
          (1 / 8 : ℂ) * ((star D₁ * C₁).trace * (star D₂ * C₂).trace +
                         (star D₂ * C₁).trace * (star D₁ * C₂).trace) -
          (1 / 24 : ℂ) * ((C₁ * star D₂ * C₂ * star D₁).trace +
                          (C₁ * star D₁ * C₂ * star D₂).trace) := by
      have hexp (v : G3) : (su3Mat v * C₁).trace * (su3Mat v * C₂).trace *
          conj ((su3Mat v * D₁).trace) * conj ((su3Mat v * D₂).trace) =
          ∑ q : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
            (su3Mat v q.1.1 q.1.2 * su3Mat v q.2.1.1 q.2.1.2 *
             conj (su3Mat v q.2.2.1.1 q.2.2.1.2) * conj (su3Mat v q.2.2.2.1 q.2.2.2.2)) *
            (C₁ q.1.2 q.1.1 * C₂ q.2.1.2 q.2.1.1 *
             conj (D₁ q.2.2.1.2 q.2.2.1.1) * conj (D₂ q.2.2.2.2 q.2.2.2.1)) := by
        rw [w1_trace_as_prod_sum, w1_trace_as_prod_sum, w1_trace_as_prod_sum, w1_trace_as_prod_sum, map_sum, map_sum, w1_sum_mul_four]
        refine Finset.sum_congr rfl fun q _ => by rw [map_mul, map_mul]; ring
      simp_rw [hexp]
      rw [w1_int_finsetSum Finset.univ fun q _ => by exact ((((w1_entry_cont _ _).mul (w1_entry_cont _ _)).mul
        (Complex.continuous_conj.comp (w1_entry_cont _ _))).mul
        (Complex.continuous_conj.comp (w1_entry_cont _ _))).mul continuous_const]
      simp_rw [integral_mul_const, su3_haar_entry_two_two]
      have hsplit :
          (∑ q : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
            ((1 / 8 : ℂ) * ((if q.1.1 = q.2.2.1.1 ∧ q.2.1.1 = q.2.2.2.1 ∧ q.1.2 = q.2.2.1.2 ∧ q.2.1.2 = q.2.2.2.2 then 1 else 0) +
                            (if q.1.1 = q.2.2.2.1 ∧ q.2.1.1 = q.2.2.1.1 ∧ q.1.2 = q.2.2.2.2 ∧ q.2.1.2 = q.2.2.1.2 then 1 else 0)) -
             (1 / 24 : ℂ) * ((if q.1.1 = q.2.2.1.1 ∧ q.2.1.1 = q.2.2.2.1 ∧ q.1.2 = q.2.2.2.2 ∧ q.2.1.2 = q.2.2.1.2 then 1 else 0) +
                             (if q.1.1 = q.2.2.2.1 ∧ q.2.1.1 = q.2.2.1.1 ∧ q.1.2 = q.2.2.1.2 ∧ q.2.1.2 = q.2.2.2.2 then 1 else 0))) *
            (C₁ q.1.2 q.1.1 * C₂ q.2.1.2 q.2.1.1 * conj (D₁ q.2.2.1.2 q.2.2.1.1) * conj (D₂ q.2.2.2.2 q.2.2.2.1))) =
          (1 / 8 : ℂ) *
            ((∑ q : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
                (if q.1.1 = q.2.2.1.1 ∧ q.2.1.1 = q.2.2.2.1 ∧ q.1.2 = q.2.2.1.2 ∧ q.2.1.2 = q.2.2.2.2 then (1 : ℂ) else 0) *
                  (C₁ q.1.2 q.1.1 * (C₂ q.2.1.2 q.2.1.1 * (conj (D₁ q.2.2.1.2 q.2.2.1.1) * conj (D₂ q.2.2.2.2 q.2.2.2.1))))) +
             (∑ q : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
                (if q.1.1 = q.2.2.2.1 ∧ q.2.1.1 = q.2.2.1.1 ∧ q.1.2 = q.2.2.2.2 ∧ q.2.1.2 = q.2.2.1.2 then (1 : ℂ) else 0) *
                  (C₁ q.1.2 q.1.1 * (C₂ q.2.1.2 q.2.1.1 * (conj (D₁ q.2.2.1.2 q.2.2.1.1) * conj (D₂ q.2.2.2.2 q.2.2.2.1)))))) -
          (1 / 24 : ℂ) *
            ((∑ q : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
                (if q.1.1 = q.2.2.1.1 ∧ q.2.1.1 = q.2.2.2.1 ∧ q.1.2 = q.2.2.2.2 ∧ q.2.1.2 = q.2.2.1.2 then (1 : ℂ) else 0) *
                  (C₁ q.1.2 q.1.1 * (C₂ q.2.1.2 q.2.1.1 * (conj (D₁ q.2.2.1.2 q.2.2.1.1) * conj (D₂ q.2.2.2.2 q.2.2.2.1))))) +
             (∑ q : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
                (if q.1.1 = q.2.2.2.1 ∧ q.2.1.1 = q.2.2.1.1 ∧ q.1.2 = q.2.2.1.2 ∧ q.2.1.2 = q.2.2.2.2 then (1 : ℂ) else 0) *
                  (C₁ q.1.2 q.1.1 * (C₂ q.2.1.2 q.2.1.1 * (conj (D₁ q.2.2.1.2 q.2.2.1.1) * conj (D₂ q.2.2.2.2 q.2.2.2.1)))))) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hsplit]
      have hd1 : (∑ q : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (if q.1.1 = q.2.2.1.1 ∧ q.2.1.1 = q.2.2.2.1 ∧ q.1.2 = q.2.2.1.2 ∧ q.2.1.2 = q.2.2.2.2 then (1 : ℂ) else 0) *
            (C₁ q.1.2 q.1.1 * (C₂ q.2.1.2 q.2.1.1 * (conj (D₁ q.2.2.1.2 q.2.2.1.1) * conj (D₂ q.2.2.2.2 q.2.2.2.1))))) =
          (star D₁ * C₁).trace * (star D₂ * C₂).trace := by
        simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
        trans ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
            C₁ b₁ a₁ * (C₂ b₂ a₂ * (conj (D₁ b₁ a₁) * conj (D₂ b₂ a₂)))
        · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_eq_single a₁ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₁ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
          rw [Finset.sum_eq_single a₂ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₂ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
        · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.star_def]
          symm; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₂ _ => by ring
      have hd2 : (∑ q : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (if q.1.1 = q.2.2.2.1 ∧ q.2.1.1 = q.2.2.1.1 ∧ q.1.2 = q.2.2.2.2 ∧ q.2.1.2 = q.2.2.1.2 then (1 : ℂ) else 0) *
            (C₁ q.1.2 q.1.1 * (C₂ q.2.1.2 q.2.1.1 * (conj (D₁ q.2.2.1.2 q.2.2.1.1) * conj (D₂ q.2.2.2.2 q.2.2.2.1))))) =
          (star D₂ * C₁).trace * (star D₁ * C₂).trace := by
        simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
        trans ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
            C₁ b₁ a₁ * (C₂ b₂ a₂ * (conj (D₁ b₂ a₂) * conj (D₂ b₁ a₁)))
        · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_eq_single a₂ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₂ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
          rw [Finset.sum_eq_single a₁ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₁ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
        · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.star_def]
          symm; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₂ _ => by ring
      have hd3 : (∑ q : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (if q.1.1 = q.2.2.1.1 ∧ q.2.1.1 = q.2.2.2.1 ∧ q.1.2 = q.2.2.2.2 ∧ q.2.1.2 = q.2.2.1.2 then (1 : ℂ) else 0) *
            (C₁ q.1.2 q.1.1 * (C₂ q.2.1.2 q.2.1.1 * (conj (D₁ q.2.2.1.2 q.2.2.1.1) * conj (D₂ q.2.2.2.2 q.2.2.2.1))))) =
          (C₁ * star D₁ * C₂ * star D₂).trace := by
        simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
        trans ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
            C₁ b₁ a₁ * (C₂ b₂ a₂ * (conj (D₁ b₂ a₁) * conj (D₂ b₁ a₂)))
        · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_eq_single a₁ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₂ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
          rw [Finset.sum_eq_single a₂ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₁ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
        · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
            Complex.star_def, Finset.sum_mul]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun a₁ _ => by ring
      have hd4 : (∑ q : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (if q.1.1 = q.2.2.2.1 ∧ q.2.1.1 = q.2.2.1.1 ∧ q.1.2 = q.2.2.1.2 ∧ q.2.1.2 = q.2.2.2.2 then (1 : ℂ) else 0) *
            (C₁ q.1.2 q.1.1 * (C₂ q.2.1.2 q.2.1.1 * (conj (D₁ q.2.2.1.2 q.2.2.1.1) * conj (D₂ q.2.2.2.2 q.2.2.2.1))))) =
          (C₁ * star D₂ * C₂ * star D₁).trace := by
        simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
        trans ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
            C₁ b₁ a₁ * (C₂ b₂ a₂ * (conj (D₁ b₁ a₂) * conj (D₂ b₂ a₁)))
        · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_eq_single a₂ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₁ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
          rw [Finset.sum_eq_single a₁ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₂ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
        · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
            Complex.star_def, Finset.sum_mul]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun a₁ _ => by ring
      rw [hd1, hd2, hd3, hd4]; ring
    have htrX2 : (A * star M * A * star M).trace = (X * X).trace := by
      dsimp [X]
      calc (A * star M * A * star M).trace = (star M * (A * star M * A)).trace := Matrix.trace_mul_comm _ _
        _ = (star M * A * (star M * A)).trace := by simp [Matrix.mul_assoc]
    have hre_I1 : (∫ v : G3, (zFn v * wFn v * conj (zFn v) * conj (wFn v)).re ∂su3Haar) =
        (1 / 8 : ℝ) * (‖A‖ ^ 2 * ‖M‖ ^ 2 + ‖X.trace‖ ^ 2) - (1 / 24 : ℝ) * (‖Y‖ ^ 2 + ‖X‖ ^ 2) := by
      rw [w1_int_re (by exact ((cz.mul cw).mul (Complex.continuous_conj.comp cz)).mul (Complex.continuous_conj.comp cw)),
        h22 A M A M, htr_self A, htr_self M, hMA_conj]
      have hXp : (star M * A).trace * conj X.trace = ((‖X.trace‖ ^ 2 : ℝ) : ℂ) := by
        change X.trace * conj X.trace = _; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hXp]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im, zero_div,
        zero_mul, sub_zero, htrY_norm, htrX_norm]
    have hre_I2 : (∫ v : G3, (zFn v * zFn v * conj (wFn v) * conj (wFn v)).re ∂su3Haar) =
        (1 / 4 : ℝ) * (X.trace * X.trace).re - (1 / 12 : ℝ) * (X * X).trace.re := by
      rw [w1_int_re (by exact ((cz.mul cz).mul (Complex.continuous_conj.comp cw)).mul (Complex.continuous_conj.comp cw)),
        h22 A A M M, htrX2]
      change ((1 / 8 : ℂ) * (X.trace * X.trace + X.trace * X.trace) -
        (1 / 24 : ℂ) * ((X * X).trace + (X * X).trace)).re = _
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.div_ofNat_re,
        Complex.one_re, Complex.one_im, Complex.div_ofNat_im, zero_div, zero_mul, sub_zero]
      norm_num; ring
    have hre_40 : (∫ v : G3, (zFn v * zFn v * wFn v * wFn v).re ∂su3Haar) = 0 := by
      rw [w1_int_re (by exact ((cz.mul cz).mul cw).mul cw), h40]; simp
    have hre_31a : (∫ v : G3, (zFn v * zFn v * wFn v * conj (wFn v)).re ∂su3Haar) = 0 := by
      rw [w1_int_re (by exact ((cz.mul cz).mul cw).mul (Complex.continuous_conj.comp cw)), h31 A A M M]; simp
    have hre_31b : (∫ v : G3, (zFn v * wFn v * wFn v * conj (zFn v)).re ∂su3Haar) = 0 := by
      rw [w1_int_re (by exact ((cz.mul cw).mul cw).mul (Complex.continuous_conj.comp cz)), h31 A M M A]; simp
    simp_rw [halg]
    rw [integral_div,
      w1_int_sub (by fun_prop) (by fun_prop), w1_int_sub (by fun_prop) (by fun_prop),
      w1_int_add (by fun_prop) (by fun_prop), w1_int_add (by fun_prop) (by fun_prop),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hre_I1, hre_I2, hre_40, hre_31a, hre_31b]
    have hXre2 : ‖X.trace‖ ^ 2 + (X.trace * X.trace).re = 2 * (X.trace.re) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re]; ring
    linear_combination (1 / 32 : ℝ) * hXre2
  -- 5. Combine `(G0c)^2 = (1/4) (p.re)^2 + (1/3) p.re (z.im w.im - α) + (1/9) (z.im w.im - α)^2`!
  let α : ℝ := (1 / 6 : ℝ) * X.trace.re
  have hG_sq (v : G3) : (G0c A M v) ^ 2 =
      ((1 / 4 : ℝ) * (pFn v).re ^ 2 + (1 / 3 : ℝ) * ((pFn v).re * ((zFn v).im * (wFn v).im)) -
       (1 / 3 : ℝ) * α * (pFn v).re) +
      ((1 / 9 : ℝ) * ((zFn v).im ^ 2 * (wFn v).im ^ 2) - (2 / 9 : ℝ) * α * ((zFn v).im * (wFn v).im) +
       (1 / 9 : ℝ) * α ^ 2) := by
    change (-(1 / 2 : ℝ) * (pFn v).re - (1 / 3 : ℝ) * ((zFn v).im * (wFn v).im - α)) ^ 2 = _
    ring
  have hp_re_sq : (∫ v : G3, (pFn v).re ^ 2 ∂su3Haar) =
      (1 / 2 : ℝ) * ((1 / 8 : ℝ) * (‖A‖ ^ 2 * ‖M‖ ^ 2 + ‖X.trace‖ ^ 2) - (1 / 24 : ℝ) * (‖X‖ ^ 2 + ‖Y‖ ^ 2)) := by
    have hsq (z : ℂ) : z.re ^ 2 = ((z * z).re + (z * conj z).re) / 2 := by simp [Complex.mul_re]; ring
    simp_rw [hsq]
    have hre_sq0 : (∫ v : G3, (pFn v * pFn v).re ∂su3Haar) = 0 := by
      rw [w1_int_re (by exact cp.mul cp), hp_sq_zero]; simp
    rw [integral_div, w1_int_add (by fun_prop) (by fun_prop), hre_sq0, zero_add, hT1]; ring
  have hp_cross : (∫ v : G3, (pFn v).re * ((zFn v).im * (wFn v).im) ∂su3Haar) =
      -(1 / 4 : ℝ) * ((1 / 8 : ℝ) * (‖Y‖ ^ 2 + ‖X‖ ^ 2) - (1 / 24 : ℝ) * (‖X.trace‖ ^ 2 + ‖A‖ ^ 2 * ‖M‖ ^ 2)) := by
    have hcr (p z w : ℂ) : p.re * (z.im * w.im) =
        ((p * z * conj w).re + (p * w * conj z).re - (p * z * w).re - (p * conj z * conj w).re) / 4 := by
      simp [Complex.mul_re]; ring
    simp_rw [hcr]
    have hz1 : (∫ v : G3, (pFn v * zFn v * conj (wFn v)).re ∂su3Haar) = 0 := by
      rw [w1_int_re (by exact (cp.mul cz).mul (Complex.continuous_conj.comp cw)), hpzcw_zero A M]; simp
    have hz2 : (∫ v : G3, (pFn v * wFn v * conj (zFn v)).re ∂su3Haar) = 0 := by
      rw [w1_int_re (by exact (cp.mul cw).mul (Complex.continuous_conj.comp cz)), hpzcw_zero M A]; simp
    have hz3 : (∫ v : G3, (pFn v * zFn v * wFn v).re ∂su3Haar) = 0 := by
      rw [w1_int_re (by exact (cp.mul cz).mul cw), hpzw_zero]; simp
    rw [integral_div,
      w1_int_sub (by fun_prop) (by fun_prop), w1_int_sub (by fun_prop) (by fun_prop),
      w1_int_add (by fun_prop) (by fun_prop), hz1, hz2, hz3, hT2]; ring
  have hp_re0 : (∫ v : G3, (pFn v).re ∂su3Haar) = 0 := by
    rw [w1_int_re cp, su3_haar_trace2_zero A M]; simp
  simp_rw [hG_sq]
  rw [w1_int_add (by fun_prop) (by fun_prop),
      w1_int_sub (by fun_prop) (by fun_prop), w1_int_add (by fun_prop) (by fun_prop),
      w1_int_add (by fun_prop) (by fun_prop), w1_int_sub (by fun_prop) (by fun_prop),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
      hp_re_sq, hp_cross, hp_re0, hT3, su3_haar_im_trace_mul]
  dsimp only [α, X]; ring

/-- **Sharp Universal `(2, 2)` Weingarten Variance Bound (`11 / 324`):**
For EVERY `A, M ∈ M₃(ℂ)`,
  `∫ v, (G0c A M v)² ∂su3Haar ≤ (11 / 324) * ‖A‖_F² * ‖M‖_F²`
(exact equality attained at `A = M = I₃`!). -/
theorem su3_haar_G0c_sq_le (A M : M3) :
    (∫ v : G3, (G0c A M v) ^ 2 ∂su3Haar) ≤ (11 / 324 : ℝ) * ‖A‖ ^ 2 * ‖M‖ ^ 2 := by
  let X : M3 := star M * A
  let Y : M3 := A * star M
  have htrace_star (Z : M3) : (star Z).trace = conj Z.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.star_apply, map_sum, Complex.star_def]
  let H : M3 := (1 / 2 : ℂ) • (X + star X)
  have hHstar : star H = H := by
    dsimp [H]; rw [star_smul, star_add, star_star, add_comm]
    have h12 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
    rw [h12]
  have hHnorm : 2 * ‖H‖ ^ 2 = ‖X‖ ^ 2 + (X * X).trace.re := by
    rw [w1_frob_norm_sq_eq H, hHstar, w1_frob_norm_sq_eq X]
    have hHH : H * H = (1 / 4 : ℂ) • (X * X + X * star X + star X * X + star X * star X) := by
      dsimp [H]; rw [smul_mul_smul_comm, add_mul, mul_add, mul_add]
      have h14 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by norm_num
      rw [h14]; congr 1; abel
    rw [hHH, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    have hcyc : (X * star X).trace = (star X * X).trace := Matrix.trace_mul_comm _ _
    have hst2 : (star X * star X).trace.re = (X * X).trace.re := by
      have : star (X * X) = star X * star X := by simp [star_mul]
      rw [← this, htrace_star, Complex.conj_re]
    rw [hcyc]
    simp only [smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.one_im, Complex.div_ofNat_im, zero_div, zero_mul, sub_zero, hst2]
    norm_num; ring
  have hHtr : H.trace.re = X.trace.re := by
    dsimp [H]; rw [Matrix.trace_smul, Matrix.trace_add, htrace_star]; simp [Complex.mul_re]; ring
  have hHbound : (2 / 3 : ℝ) * (X.trace.re) ^ 2 ≤ ‖X‖ ^ 2 + (X * X).trace.re := by
    have h1 := w1_frob_trace_sq_le H
    have h2 : (X.trace.re) ^ 2 ≤ ‖H.trace‖ ^ 2 := by
      rw [← hHtr, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [sq_nonneg H.trace.im]
    linarith
  have hXbound : (1 / 3 : ℝ) * ‖X.trace‖ ^ 2 ≤ ‖X‖ ^ 2 := by linarith [w1_frob_trace_sq_le X]
  have hYbound : (1 / 3 : ℝ) * ‖X.trace‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
    have h1 := w1_frob_trace_sq_le Y
    have hYtr : Y.trace = X.trace := Matrix.trace_mul_comm A (star M)
    rw [hYtr] at h1; linarith
  have hre_le_norm : (X.trace.re) ^ 2 ≤ ‖X.trace‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [sq_nonneg X.trace.im]
  have htr_le_prod : ‖X.trace‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖M‖ ^ 2 := by
    have h := w1_frob_inner_le M A; dsimp [X]; linarith
  have hex := su3_haar_G0c_sq_exact A M
  dsimp only at hex
  change (∫ v : G3, (G0c A M v) ^ 2 ∂su3Haar) ≤ _
  rw [hex]
  linarith

/-! ## 3. One-Parameter Subgroups, `C¹` Left-Convolution Mollifier, Exact `su3Haar` IBP & `W₁` Covariance Bound -/

/-- One-parameter subgroup `t ↦ exp(t • X) ∈ SU(3)` for `X ∈ su3LieAlgebra`. -/
def su3Exp (X : M3) (hX : X ∈ su3LieAlgebra) (t : ℝ) : G3 :=
  mkG3 (NormedSpace.exp (t • X))
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (by simp [skewAdjoint.mem_iff, hX.1]))
    (by rw [det_exp_smul_eq_exp_trace, hX.2, mul_zero, Complex.exp_zero])

lemma su3Mat_su3Exp (X : M3) (hX : X ∈ su3LieAlgebra) (t : ℝ) :
    su3Mat (su3Exp X hX t) = NormedSpace.exp (t • X) := rfl

lemma su3Exp_zero (X : M3) (hX : X ∈ su3LieAlgebra) : su3Exp X hX 0 = 1 := by
  apply Subtype.ext; apply Subtype.ext
  change NormedSpace.exp ((0 : ℝ) • X) = 1
  rw [zero_smul, NormedSpace.exp_zero]

set_option backward.isDefEq.respectTransparency false in
lemma su3Exp_add (X : M3) (hX : X ∈ su3LieAlgebra) (s t : ℝ) :
    su3Exp X hX (s + t) = su3Exp X hX s * su3Exp X hX t := by
  apply Subtype.ext; apply Subtype.ext
  change NormedSpace.exp ((s + t) • X) = NormedSpace.exp (s • X) * NormedSpace.exp (t • X)
  have hc : Commute (s • X) (t • X) := by simp [Commute, SemiconjBy, smul_smul, mul_comm]
  rw [add_smul, NormedSpace.exp_add_of_commute hc]

set_option backward.isDefEq.respectTransparency false in
private lemma hasDerivAt_su3Exp_zero (X : M3) (hX : X ∈ su3LieAlgebra) :
    HasDerivAt (fun s : ℝ => su3Mat (su3Exp X hX s)) X 0 := by
  simpa [su3Mat_su3Exp] using! hasDerivAt_exp_smul_const X (0 : ℝ)

lemma hasDerivAt_su3Exp (X : M3) (hX : X ∈ su3LieAlgebra) (t : ℝ) :
    HasDerivAt (fun s : ℝ => su3Mat (su3Exp X hX s)) (X * su3Mat (su3Exp X hX t)) t := by
  let g : ℝ → ℝ := fun s => s - t
  have hg : HasDerivAt g 1 t := (hasDerivAt_id' t).sub_const t
  have hmul : HasDerivAt (fun h : ℝ => su3Mat (su3Exp X hX h) * su3Mat (su3Exp X hX t))
      (X * su3Mat (su3Exp X hX t)) (g t) := by
    have h0 : HasDerivAt (fun h : ℝ => su3Mat (su3Exp X hX h)) X (g t) := by
      simpa [g] using hasDerivAt_su3Exp_zero X hX
    exact h0.mul_const (su3Mat (su3Exp X hX t))
  have hcomp := hmul.scomp t hg
  simp only [one_smul] at hcomp
  have hfun : ((fun h : ℝ => su3Mat (su3Exp X hX h) * su3Mat (su3Exp X hX t)) ∘ g) =
      (fun s : ℝ => su3Mat (su3Exp X hX s)) := by
    funext s; simp only [Function.comp_apply, g, ← su3Mat_mul, ← su3Exp_add, sub_add_cancel]
  rwa [hfun] at hcomp

/-- Exact Frobenius speed bound along `su3Exp`: `‖exp(s X) - I₃‖_F ≤ |s| * ‖X‖_F`. -/
theorem su3Exp_frob_dist_le (X : M3) (hX : X ∈ su3LieAlgebra) (s : ℝ) :
    ‖su3Mat (su3Exp X hX s) - 1‖ ≤ |s| * ‖X‖ := by
  let f : ℝ → M3 := fun τ => su3Mat (su3Exp X hX τ)
  have hf_deriv : ∀ τ ∈ (Set.univ : Set ℝ), HasDerivWithinAt f (X * su3Mat (su3Exp X hX τ)) Set.univ τ :=
    fun τ _ => (hasDerivAt_su3Exp X hX τ).hasDerivWithinAt
  have hf_norm : ∀ τ ∈ (Set.univ : Set ℝ), ‖X * su3Mat (su3Exp X hX τ)‖ ≤ ‖X‖ :=
    fun τ _ => ((frobenius_norm_mul_unitary X (su3Exp X hX τ)).1).le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf_deriv hf_norm convex_univ
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
  have hf0 : f 0 = 1 := by dsimp [f]; rw [su3Exp_zero, su3Mat_one]
  rw [hf0, sub_zero, Real.norm_eq_abs, mul_comm] at hmvt
  exact hmvt

private lemma hasDerivAt_trace_su3Exp (X : M3) (hX : X ∈ su3LieAlgebra) (A : M3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (su3Mat (su3Exp X hX s) * A).trace.re)
      ((X * su3Mat (su3Exp X hX t) * A).trace.re) t := by
  let L : M3 →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun B => (B * A).trace.re
        map_add' := fun B₁ B₂ => by rw [add_mul, Matrix.trace_add, Complex.add_re]
        map_smul' := fun c B => by rw [Matrix.smul_mul, w1_real_smul_trace_re, RingHom.id_apply, smul_eq_mul] }
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_su3Exp X hX t)

/-- `C¹` derivative of `(max 0 t)²` everywhere on `ℝ` (`2 * max 0 t`). -/
theorem hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun u : ℝ => (max (0 : ℝ) u) ^ 2) (2 * max (0 : ℝ) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hEq : (fun u : ℝ => (max (0 : ℝ) u) ^ 2) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      rw [max_eq_left (le_of_lt hu)]; norm_num
    have hd : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
    rw [max_eq_left ht.le, mul_zero]
    exact hd.congr_of_eventuallyEq hEq
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    simp only [zero_add, max_self, sq, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    have hmax : 0 ≤ max (0 : ℝ) h := le_max_left _ _
    have hmax_le : max (0 : ℝ) h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    rw [abs_of_nonneg (mul_nonneg hmax hmax)]
    calc max 0 h * max 0 h ≤ |h| * |h| := mul_le_mul hmax_le hmax_le hmax (abs_nonneg h)
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have hEq : (fun u : ℝ => (max (0 : ℝ) u) ^ 2) =ᶠ[𝓝 t] (fun u => u ^ 2) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      rw [max_eq_right (le_of_lt hu)]
    have hd : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    rw [max_eq_right ht.le]
    exact hd.congr_of_eventuallyEq hEq

/-- Explicit `C¹` Frobenius-ball bump kernel `bump ε w = (max 0 (ε² - ‖w - I₃‖_F²))²` on `SU(3)`. -/
def su3Bump (ε : ℝ) (w : G3) : ℝ :=
  (max (0 : ℝ) (ε ^ 2 - (6 - 2 * (su3Mat w).trace.re))) ^ 2

lemma su3Bump_eq_frob (ε : ℝ) (w : G3) :
    su3Bump ε w = (max (0 : ℝ) (ε ^ 2 - ‖su3Mat w - 1‖ ^ 2)) ^ 2 := by
  have h := SU3Peierls.one_sub_normalizedTrace_eq_frob_sq w
  have hf : ‖su3Mat w - 1‖ ^ 2 = 6 - 2 * (su3Mat w).trace.re := by
    change 1 - (su3Mat w).trace.re / 3 = (1 / 6 : ℝ) * ‖su3Mat w - 1‖ ^ 2 at h; linarith
  unfold su3Bump; rw [hf]

lemma su3Bump_nonneg (ε : ℝ) (w : G3) : 0 ≤ su3Bump ε w := sq_nonneg _

lemma su3Bump_continuous (ε : ℝ) : Continuous (su3Bump ε) :=
  (continuous_const.max (continuous_const.sub (continuous_const.sub
    (continuous_const.mul (Complex.continuous_re.comp su3Mat_continuous.matrix_trace))))).pow 2

lemma su3Bump_inv (ε : ℝ) (w : G3) : su3Bump ε w⁻¹ = su3Bump ε w := by
  rw [su3Bump_eq_frob, su3Bump_eq_frob, SU3Peierls.frob_inv_sub_one]

/-- Normalization mass `Z_bump ε = ∫ su3Bump ε ∂su3Haar` (strictly positive for all `ε > 0`). -/
def su3BumpZ (ε : ℝ) : ℝ := ∫ w : G3, su3Bump ε w ∂su3Haar

theorem su3BumpZ_pos {ε : ℝ} (hε : 0 < ε) : 0 < su3BumpZ ε := by
  let B : Set G3 := SU3Peierls.frobBall (ε / 2)
  have hB_meas : MeasurableSet B := SU3Peierls.frobBall_measurableSet (ε / 2)
  have hfloor : 0 < SU3Peierls.haarBallFloor (ε / 2) := SU3Peierls.haarBallFloor_pos (by positivity)
  have hmeas : SU3Peierls.haarBallFloor (ε / 2) ≤ (su3Haar B).toReal :=
    SU3Peierls.su3Haar_frobBall_ge (by positivity)
  let c : ℝ := ((3 / 4 : ℝ) * ε ^ 2) ^ 2
  have hc_pos : 0 < c := by positivity
  have hge : (su3Haar B).toReal * c ≤ su3BumpZ ε := by
    calc (su3Haar B).toReal * c
        = ∫ _w in B, c ∂su3Haar := by rw [setIntegral_const, smul_eq_mul]; rfl
      _ ≤ ∫ w in B, su3Bump ε w ∂su3Haar := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              (w1_cont_int (su3Bump_continuous ε)).integrableOn hB_meas fun w hw => ?_
            rw [su3Bump_eq_frob]
            have hnorm : ‖su3Mat w - 1‖ ≤ ε / 2 := hw
            have hsq : ‖su3Mat w - 1‖ ^ 2 ≤ (ε / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
            have hdiff : (3 / 4 : ℝ) * ε ^ 2 ≤ max 0 (ε ^ 2 - ‖su3Mat w - 1‖ ^ 2) :=
              (by nlinarith : (3 / 4 : ℝ) * ε ^ 2 ≤ ε ^ 2 - ‖su3Mat w - 1‖ ^ 2).trans (le_max_right _ _)
            exact pow_le_pow_left₀ (by positivity) hdiff 2
      _ ≤ ∫ w, su3Bump ε w ∂su3Haar :=
            setIntegral_le_integral (w1_cont_int (su3Bump_continuous ε)) (ae_of_all _ (su3Bump_nonneg ε))
  exact lt_of_lt_of_le (mul_pos (lt_of_lt_of_le hfloor hmeas) hc_pos) hge

/-- Left-convolution `C¹` mollifier `f_ε(v) = (∫ z, bump ε (v * z⁻¹) * f z ∂su3Haar) / Z_bump ε`. -/
def su3Mollify (f : G3 → ℝ) (ε : ℝ) (v : G3) : ℝ :=
  (∫ z : G3, su3Bump ε (v * z⁻¹) * f z ∂su3Haar) / su3BumpZ ε

/-- Explicit `ℝ`-linear directional derivative of `su3Mollify f ε` along `X ∈ su3LieAlgebra`. -/
def su3MollifyDeriv (f : G3 → ℝ) (ε : ℝ) (v : G3) (X : M3) : ℝ :=
  (∫ z : G3, (4 * max (0 : ℝ) (ε ^ 2 - (6 - 2 * (su3Mat (v * z⁻¹)).trace.re)) *
    (X * su3Mat (v * z⁻¹)).trace.re) * f z ∂su3Haar) / su3BumpZ ε

lemma su3Mollify_continuous {f : G3 → ℝ} (cf : Continuous f) (ε : ℝ) :
    Continuous (su3Mollify f ε) := by
  unfold su3Mollify
  have hunc : Continuous (Function.uncurry fun (v : G3) (z : G3) => su3Bump ε (v * z⁻¹) * f z) :=
    ((su3Bump_continuous ε).comp (continuous_fst.mul continuous_snd.inv)).mul (cf.comp continuous_snd)
  have hcont : Continuous (fun v : G3 => ∫ z : G3, su3Bump ε (v * z⁻¹) * f z ∂su3Haar) := by
    simpa only [MeasureTheory.setIntegral_univ] using
      continuous_parametric_integral_of_continuous hunc isCompact_univ
  exact hcont.div_const _

lemma su3MollifyDeriv_continuous {f : G3 → ℝ} (cf : Continuous f) (ε : ℝ) (X : M3) :
    Continuous (fun v : G3 => su3MollifyDeriv f ε v X) := by
  unfold su3MollifyDeriv
  have hunc : Continuous (Function.uncurry fun (v : G3) (z : G3) =>
      (4 * max (0 : ℝ) (ε ^ 2 - (6 - 2 * (su3Mat (v * z⁻¹)).trace.re)) *
        (X * su3Mat (v * z⁻¹)).trace.re) * f z) := by
    have h1 : Continuous (fun p : G3 × G3 => su3Mat (p.1 * p.2⁻¹)) :=
      su3Mat_continuous.comp (continuous_fst.mul continuous_snd.inv)
    have h2 : Continuous (fun p : G3 × G3 => max (0 : ℝ) (ε ^ 2 - (6 - 2 * (su3Mat (p.1 * p.2⁻¹)).trace.re))) :=
      continuous_const.max (continuous_const.sub (continuous_const.sub
        (continuous_const.mul (Complex.continuous_re.comp h1.matrix_trace))))
    have h3 : Continuous (fun p : G3 × G3 => (X * su3Mat (p.1 * p.2⁻¹)).trace.re) :=
      Complex.continuous_re.comp ((continuous_const.mul h1).matrix_trace)
    exact ((continuous_const.mul h2).mul h3).mul (cf.comp continuous_snd)
  have hcont : Continuous (fun v : G3 => ∫ z : G3,
      (4 * max (0 : ℝ) (ε ^ 2 - (6 - 2 * (su3Mat (v * z⁻¹)).trace.re)) *
        (X * su3Mat (v * z⁻¹)).trace.re) * f z ∂su3Haar) := by
    simpa only [MeasureTheory.setIntegral_univ] using
      continuous_parametric_integral_of_continuous hunc isCompact_univ
  exact hcont.div_const _

/-- Exact `ℝ`-linearity of `su3MollifyDeriv f ε v` in the direction `X : M3`. -/
lemma su3MollifyDeriv_linear_sum {f : G3 → ℝ} (cf : Continuous f) (ε : ℝ) (v : G3) (c : Fin 8 → ℝ) :
    su3MollifyDeriv f ε v (∑ a : Fin 8, c a • gellMannE a) =
      ∑ a : Fin 8, c a * su3MollifyDeriv f ε v (gellMannE a) := by
  unfold su3MollifyDeriv
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  have hpt (z : G3) :
      (4 * max (0 : ℝ) (ε ^ 2 - (6 - 2 * (su3Mat (v * z⁻¹)).trace.re)) *
        ((∑ a : Fin 8, c a • gellMannE a) * su3Mat (v * z⁻¹)).trace.re) * f z =
      ∑ a : Fin 8, c a * ((4 * max (0 : ℝ) (ε ^ 2 - (6 - 2 * (su3Mat (v * z⁻¹)).trace.re)) *
        (gellMannE a * su3Mat (v * z⁻¹)).trace.re) * f z) := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.smul_mul, w1_real_smul_trace_re]; ring
  simp_rw [hpt]
  have hcont (a : Fin 8) : Continuous (fun z : G3 =>
      c a * ((4 * max (0 : ℝ) (ε ^ 2 - (6 - 2 * (su3Mat (v * z⁻¹)).trace.re)) *
        (gellMannE a * su3Mat (v * z⁻¹)).trace.re) * f z)) := by
    have h1 : Continuous (fun z : G3 => su3Mat (v * z⁻¹)) :=
      su3Mat_continuous.comp (continuous_const.mul continuous_inv)
    exact continuous_const.mul (((continuous_const.mul
      (continuous_const.max (continuous_const.sub (continuous_const.sub
        (continuous_const.mul (Complex.continuous_re.comp h1.matrix_trace)))))).mul
      (Complex.continuous_re.comp ((continuous_const.mul h1).matrix_trace))).mul cf)
  rw [w1_int_finsetSum Finset.univ fun a _ => hcont a]
  refine Finset.sum_congr rfl fun a _ => integral_const_mul _ _

/-- `su3Mollify f ε` uniformly approximates `f` within `L * ε` and preserves `L`-Frobenius-Lipschitz! -/
theorem su3Mollify_approx_and_lip {f : G3 → ℝ} {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (hLip : ∀ u v : G3, |f u - f v| ≤ L * ‖su3Mat u - su3Mat v‖) :
    (∀ v : G3, |su3Mollify f ε v - f v| ≤ L * ε) ∧
    (∀ u v : G3, |su3Mollify f ε u - su3Mollify f ε v| ≤ L * ‖su3Mat u - su3Mat v‖) := by
  have cf : Continuous f := frob_lip_continuous hLip
  have hZpos : 0 < su3BumpZ ε := su3BumpZ_pos hε
  have hmass (v : G3) : ∫ z : G3, su3Bump ε (v * z⁻¹) ∂su3Haar = su3BumpZ ε := by
    have hinv (z : G3) : su3Bump ε (v * z⁻¹) = su3Bump ε (z * v⁻¹) := by
      rw [← su3Bump_inv]; congr 1; group
    simp_rw [hinv]
    exact w1_su3_haar_mul_right (su3Bump ε) (su3Bump_continuous ε) v⁻¹
  constructor
  · intro v
    unfold su3Mollify
    have hsub : (∫ z : G3, su3Bump ε (v * z⁻¹) * f z ∂su3Haar) / su3BumpZ ε - f v =
        (∫ z : G3, su3Bump ε (v * z⁻¹) * (f z - f v) ∂su3Haar) / su3BumpZ ε := by
      have hconst : f v = (∫ z : G3, su3Bump ε (v * z⁻¹) * f v ∂su3Haar) / su3BumpZ ε := by
        rw [integral_mul_const, hmass v, mul_div_cancel_left₀ _ hZpos.ne']
      conv_lhs => rw [hconst]
      rw [← sub_div]
      congr 1
      rw [← w1_int_sub
        (f := fun z : G3 => su3Bump ε (v * z⁻¹) * f z)
        (g := fun z : G3 => su3Bump ε (v * z⁻¹) * f v)
        (((su3Bump_continuous ε).comp (continuous_const.mul continuous_inv)).mul cf)
        (((su3Bump_continuous ε).comp (continuous_const.mul continuous_inv)).mul continuous_const)]
      refine integral_congr_ae (.of_forall fun z => by ring)
    rw [hsub, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
    calc |∫ z : G3, su3Bump ε (v * z⁻¹) * (f z - f v) ∂su3Haar|
        ≤ ∫ z : G3, |su3Bump ε (v * z⁻¹) * (f z - f v)| ∂su3Haar := abs_integral_le_integral_abs
      _ ≤ ∫ z : G3, su3Bump ε (v * z⁻¹) * (L * ε) ∂su3Haar := by
            refine integral_mono
              (w1_cont_int ((((su3Bump_continuous ε).comp (continuous_const.mul continuous_inv)).mul (cf.sub continuous_const)).abs))
              (w1_cont_int (((su3Bump_continuous ε).comp (continuous_const.mul continuous_inv)).mul continuous_const)) fun z => ?_
            rw [abs_mul, abs_of_nonneg (su3Bump_nonneg ε _)]
            by_cases hlt : ‖su3Mat (v * z⁻¹) - 1‖ < ε
            · have hdist : ‖su3Mat z - su3Mat v‖ = ‖su3Mat (v * z⁻¹) - 1‖ := by
                have h1 : su3Mat (v * z⁻¹) - 1 = (su3Mat v - su3Mat z) * su3Mat z⁻¹ := by
                  rw [su3Mat_mul, sub_mul, ← su3Mat_mul z z⁻¹, mul_inv_cancel, su3Mat_one]
                rw [h1, (frobenius_norm_mul_unitary _ z⁻¹).1, norm_sub_rev]
              exact mul_le_mul_of_nonneg_left ((hLip z v).trans (by rw [hdist]; exact mul_le_mul_of_nonneg_left hlt.le hL))
                (su3Bump_nonneg ε _)
            · push Not at hlt
              have hb0 : su3Bump ε (v * z⁻¹) = 0 := by
                rw [su3Bump_eq_frob]
                have hsq : ε ^ 2 ≤ ‖su3Mat (v * z⁻¹) - 1‖ ^ 2 := pow_le_pow_left₀ hε.le hlt 2
                rw [max_eq_left (by linarith)]; norm_num
              rw [hb0, zero_mul, zero_mul]
      _ = L * ε * su3BumpZ ε := by rw [integral_mul_const, hmass v, mul_comm]
  · intro u v
    unfold su3Mollify
    have hshift : (∫ z : G3, su3Bump ε (u * z⁻¹) * f z ∂su3Haar) =
        ∫ z : G3, su3Bump ε (v * z⁻¹) * f (z * (v⁻¹ * u)) ∂su3Haar := by
      have h := (w1_su3_haar_mul_right (fun z => su3Bump ε (u * z⁻¹) * f z)
        (((su3Bump_continuous ε).comp (continuous_const.mul continuous_inv)).mul cf) (v⁻¹ * u)).symm
      rw [h]; refine integral_congr_ae (.of_forall fun z => ?_)
      dsimp only
      have hinv1 : su3Bump ε (u * (z * (v⁻¹ * u))⁻¹) = su3Bump ε (v * z⁻¹) := by
        congr 1; group
      rw [hinv1]
    rw [hshift, ← sub_div, ← w1_int_sub
      (f := fun z : G3 => su3Bump ε (v * z⁻¹) * f (z * (v⁻¹ * u)))
      (g := fun z : G3 => su3Bump ε (v * z⁻¹) * f z)
      (((su3Bump_continuous ε).comp (continuous_const.mul continuous_inv)).mul
        (cf.comp (continuous_id.mul continuous_const)))
      (((su3Bump_continuous ε).comp (continuous_const.mul continuous_inv)).mul cf),
      abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
    calc |∫ z : G3, (su3Bump ε (v * z⁻¹) * f (z * (v⁻¹ * u)) - su3Bump ε (v * z⁻¹) * f z) ∂su3Haar|
        ≤ ∫ z : G3, |su3Bump ε (v * z⁻¹) * (f (z * (v⁻¹ * u)) - f z)| ∂su3Haar := by
            have hpt (z : G3) : su3Bump ε (v * z⁻¹) * f (z * (v⁻¹ * u)) - su3Bump ε (v * z⁻¹) * f z =
                su3Bump ε (v * z⁻¹) * (f (z * (v⁻¹ * u)) - f z) := by ring
            simp_rw [hpt]; exact abs_integral_le_integral_abs
      _ ≤ ∫ z : G3, su3Bump ε (v * z⁻¹) * (L * ‖su3Mat u - su3Mat v‖) ∂su3Haar := by
            refine integral_mono
              (w1_cont_int ((((su3Bump_continuous ε).comp (continuous_const.mul continuous_inv)).mul
                ((cf.comp (continuous_id.mul continuous_const)).sub cf)).abs))
              (w1_cont_int (((su3Bump_continuous ε).comp (continuous_const.mul continuous_inv)).mul continuous_const)) fun z => ?_
            rw [abs_mul, abs_of_nonneg (su3Bump_nonneg ε _)]
            have hdist : ‖su3Mat (z * (v⁻¹ * u)) - su3Mat z‖ = ‖su3Mat u - su3Mat v‖ := by
              have h1 : su3Mat (z * (v⁻¹ * u)) - su3Mat z = su3Mat z * (su3Mat v⁻¹ * (su3Mat u - su3Mat v)) := by
                simp only [su3Mat_mul, mul_sub, ← Matrix.mul_assoc]
                rw [Matrix.mul_assoc (su3Mat z) (su3Mat v⁻¹) (su3Mat v), ← su3Mat_mul v⁻¹ v, inv_mul_cancel, su3Mat_one, Matrix.mul_one]
              rw [h1, (frobenius_norm_mul_unitary _ z).2, (frobenius_norm_mul_unitary _ v⁻¹).2]
            exact mul_le_mul_of_nonneg_left ((hLip _ _).trans (by rw [hdist])) (su3Bump_nonneg ε _)
      _ = L * ‖su3Mat u - su3Mat v‖ * su3BumpZ ε := by rw [integral_mul_const, hmass v, mul_comm]

/-- Exact 1D `C¹` differentiation of `su3Mollify f ε (su3Exp X hX s * v)` at every `t : ℝ`. -/
theorem hasDerivAt_su3Mollify {f : G3 → ℝ} (cf : Continuous f) {ε : ℝ} (hε : 0 < ε)
    (X : M3) (hX : X ∈ su3LieAlgebra) (v : G3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => su3Mollify f ε (su3Exp X hX s * v))
      (su3MollifyDeriv f ε (su3Exp X hX t * v) X) t := by
  unfold su3Mollify su3MollifyDeriv
  refine HasDerivAt.div_const ?_ (su3BumpZ ε)
  let F : ℝ → G3 → ℝ := fun s z => su3Bump ε (su3Exp X hX s * v * z⁻¹) * f z
  let F' : ℝ → G3 → ℝ := fun s z =>
    (4 * max (0 : ℝ) (ε ^ 2 - (6 - 2 * (su3Mat (su3Exp X hX s * v * z⁻¹)).trace.re)) *
      (X * su3Mat (su3Exp X hX s * v * z⁻¹)).trace.re) * f z
  have hDiff : ∀ z : G3, ∀ s : ℝ, HasDerivAt (fun u : ℝ => F u z) (F' s z) s := by
    intro z s
    dsimp only [F, F']
    refine HasDerivAt.mul_const ?_ (f z)
    have hmul_eq (u : ℝ) : su3Mat (su3Exp X hX u * v * z⁻¹) =
        su3Mat (su3Exp X hX u) * su3Mat (v * z⁻¹) := by simp only [su3Mat_mul, Matrix.mul_assoc]
    have htr : HasDerivAt (fun u : ℝ => ε ^ 2 - (6 - 2 * (su3Mat (su3Exp X hX u * v * z⁻¹)).trace.re))
        (2 * (X * su3Mat (su3Exp X hX s * v * z⁻¹)).trace.re) s := by
      simp_rw [hmul_eq]
      have hd := hasDerivAt_trace_su3Exp X hX (su3Mat (v * z⁻¹)) s
      have hlin := (hasDerivAt_const s (ε ^ 2)).sub ((hasDerivAt_const s (6 : ℝ)).sub (hd.const_mul 2))
      refine hlin.congr_deriv ?_
      rw [Matrix.mul_assoc X]; ring
    have hcomp := (hasDerivAt_max_zero_sq (ε ^ 2 - (6 - 2 * (su3Mat (su3Exp X hX s * v * z⁻¹)).trace.re))).comp s htr
    refine hcomp.congr_deriv ?_; ring
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) su3Haar := fun s =>
    (((su3Bump_continuous ε).comp ((continuous_const.mul continuous_const).mul continuous_inv)).mul cf).aestronglyMeasurable
  have hF_int : Integrable (F t) su3Haar :=
    w1_cont_int (((su3Bump_continuous ε).comp ((continuous_const.mul continuous_const).mul continuous_inv)).mul cf)
  have hF'_meas : AEStronglyMeasurable (F' t) su3Haar := by
    have h1 : Continuous (fun z : G3 => su3Mat (su3Exp X hX t * v * z⁻¹)) :=
      su3Mat_continuous.comp (continuous_const.mul continuous_inv)
    exact (((continuous_const.mul (continuous_const.max (continuous_const.sub (continuous_const.sub
      (continuous_const.mul (Complex.continuous_re.comp h1.matrix_trace)))))).mul
      (Complex.continuous_re.comp ((continuous_const.mul h1).matrix_trace))).mul cf).aestronglyMeasurable
  obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cf.abs.continuousOn
  let Mf : ℝ := |f z₀|
  let B : ℝ := 4 * (ε ^ 2 + 9) * (Real.sqrt 3 * ‖X‖) * Mf
  have hBound : ∀ᵐ z ∂su3Haar, ∀ s ∈ Metric.ball t 1, ‖F' s z‖ ≤ B := by
    refine ae_of_all su3Haar fun z s _ => ?_
    dsimp only [F', B]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have htr_ge := SU3Weingarten.su3_re_trace_ge_neg_three_halves (su3Exp X hX s * v * z⁻¹)
    have htr_le : (su3Mat (su3Exp X hX s * v * z⁻¹)).trace.re ≤ 3 := by
      have h1 := w1_frob_trace_sq_le (su3Mat (su3Exp X hX s * v * z⁻¹))
      rw [w1_su3Mat_norm, Real.sq_sqrt (by norm_num)] at h1
      have h2 := Complex.abs_re_le_norm (su3Mat (su3Exp X hX s * v * z⁻¹)).trace
      have h3 : ‖(su3Mat (su3Exp X hX s * v * z⁻¹)).trace‖ ≤ 3 := by nlinarith [norm_nonneg (su3Mat (su3Exp X hX s * v * z⁻¹)).trace]
      exact (le_abs_self _).trans (h2.trans h3)
    have hmax_le : |max (0 : ℝ) (ε ^ 2 - (6 - 2 * (su3Mat (su3Exp X hX s * v * z⁻¹)).trace.re))| ≤ ε ^ 2 + 9 := by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (by positivity) (by linarith)
    have htrX : |(X * su3Mat (su3Exp X hX s * v * z⁻¹)).trace.re| ≤ Real.sqrt 3 * ‖X‖ := by
      have h1 := w1_frob_trace_sq_le (X * su3Mat (su3Exp X hX s * v * z⁻¹))
      rw [(frobenius_norm_mul_unitary X _).1] at h1
      have h2 : ‖(X * su3Mat (su3Exp X hX s * v * z⁻¹)).trace‖ ≤ Real.sqrt 3 * ‖X‖ := by
        have hsq : ‖(X * su3Mat (su3Exp X hX s * v * z⁻¹)).trace‖ ^ 2 ≤ (Real.sqrt 3 * ‖X‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact h1
        nlinarith [norm_nonneg (X * su3Mat (su3Exp X hX s * v * z⁻¹)).trace,
          mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg X)]
      exact (Complex.abs_re_le_norm _).trans h2
    have hfz : |f z| ≤ Mf := hz₀ (Set.mem_univ z)
    have h12 : 4 * |max 0 (ε ^ 2 - (6 - 2 * (su3Mat (su3Exp X hX s * v * z⁻¹)).trace.re))| *
        |(X * su3Mat (su3Exp X hX s * v * z⁻¹)).trace.re| ≤ 4 * (ε ^ 2 + 9) * (Real.sqrt 3 * ‖X‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmax_le (by norm_num)) htrX (abs_nonneg _) (by positivity)
    exact mul_le_mul h12 hfz (abs_nonneg _) (by positivity)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hBound (integrable_const B)
    (ae_of_all su3Haar fun z s _ => hDiff z s)).2
  simpa only [F, F', mul_assoc] using hres

/-- **Exact Gradient Norm Bound for `su3Mollify f ε` (Zero Multivariable Chain Rule, Zero Rademacher!):**
For any `L`-Frobenius-Lipschitz `f : G3 → ℝ` and `ε > 0`,
  `∑_{a : Fin 8} (su3MollifyDeriv f ε v (gellMannE a))² ≤ L²`. -/
theorem su3MollifyDeriv_grad_sq_le {f : G3 → ℝ} {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    (hLip : ∀ u v : G3, |f u - f v| ≤ L * ‖su3Mat u - su3Mat v‖) (v : G3) :
    ∑ a : Fin 8, (su3MollifyDeriv f ε v (gellMannE a)) ^ 2 ≤ L ^ 2 := by
  have cf : Continuous f := frob_lip_continuous hLip
  have hLip_m := (su3Mollify_approx_and_lip hL hε hLip).2
  let g : Fin 8 → ℝ := fun a => su3MollifyDeriv f ε v (gellMannE a)
  let X : M3 := ∑ a : Fin 8, g a • gellMannE a
  have hX : X ∈ su3LieAlgebra := gellMannE_lincomb_mem_su3 g
  have hXnorm : ‖X‖ ^ 2 = ∑ a : Fin 8, (g a) ^ 2 := gellMannE_lincomb_norm_sq g
  have hlin : su3MollifyDeriv f ε v X = ∑ a : Fin 8, (g a) ^ 2 := by
    dsimp only [X]; rw [su3MollifyDeriv_linear_sum cf ε v g]
    refine Finset.sum_congr rfl fun a _ => by dsimp only [g]; ring
  have hderiv : HasDerivAt (fun s : ℝ => su3Mollify f ε (su3Exp X hX s * v)) (su3MollifyDeriv f ε v X) 0 := by
    simpa [su3Exp_zero, one_mul] using hasDerivAt_su3Mollify cf hε X hX v 0
  have hslope := hderiv.tendsto_slope_zero_right
  have hbd : ∀ᶠ s : ℝ in 𝓝[>] 0, |s⁻¹ * (su3Mollify f ε (su3Exp X hX s * v) - su3Mollify f ε v)| ≤ L * ‖X‖ := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs)]
    have h1 := hLip_m (su3Exp X hX s * v) v
    have hdist : ‖su3Mat (su3Exp X hX s * v) - su3Mat v‖ = ‖su3Mat (su3Exp X hX s) - 1‖ := by
      have h : su3Mat (su3Exp X hX s * v) - su3Mat v = (su3Mat (su3Exp X hX s) - 1) * su3Mat v := by
        rw [su3Mat_mul, sub_mul, Matrix.one_mul]
      rw [h, (frobenius_norm_mul_unitary _ v).1]
    rw [hdist] at h1
    have h2 : ‖su3Mat (su3Exp X hX s) - 1‖ ≤ s * ‖X‖ := by
      simpa [abs_of_pos hs] using su3Exp_frob_dist_le X hX s
    calc s⁻¹ * |su3Mollify f ε (su3Exp X hX s * v) - su3Mollify f ε v|
        ≤ s⁻¹ * (L * (s * ‖X‖)) := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hL)) (inv_pos.mpr hs).le
      _ = L * ‖X‖ := by field_simp [hs.ne']
  have hle : |su3MollifyDeriv f ε v X| ≤ L * ‖X‖ := by
    have hten : Tendsto (fun s : ℝ => |s⁻¹ * (su3Mollify f ε (su3Exp X hX s * v) - su3Mollify f ε v)|)
        (𝓝[>] 0) (𝓝 |su3MollifyDeriv f ε v X|) := by
      simpa [su3Exp_zero, one_mul, smul_eq_mul] using hslope.abs
    exact le_of_tendsto hten hbd
  rw [hlin] at hle
  have hnn : 0 ≤ ∑ a : Fin 8, (g a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle' : ∑ a : Fin 8, (g a) ^ 2 ≤ L * ‖X‖ := (le_abs_self _).trans hle
  have hsq : (∑ a : Fin 8, (g a) ^ 2) ^ 2 ≤ L ^ 2 * (∑ a : Fin 8, (g a) ^ 2) := by
    calc (∑ a : Fin 8, (g a) ^ 2) ^ 2
        ≤ (L * ‖X‖) ^ 2 := pow_le_pow_left₀ hnn hle' 2
      _ = L ^ 2 * ‖X‖ ^ 2 := mul_pow L ‖X‖ 2
      _ = L ^ 2 * ∑ a : Fin 8, (g a) ^ 2 := by rw [hXnorm]
  by_cases hz : ∑ a : Fin 8, (g a) ^ 2 = 0
  · rw [hz]; positivity
  · have hpos : 0 < ∑ a : Fin 8, (g a) ^ 2 := lt_of_le_of_ne hnn (Ne.symm hz)
    nlinarith

/-- **Exact `su3Haar` Integration by Parts along Any `X ∈ su3LieAlgebra`:**
If `F, F' : G3 → ℝ` are continuous and `s ↦ F (su3Exp X hX s * v)` has derivative `F' (su3Exp X hX s * v)`
for all `s, v`, then `∫ v, F' v ∂su3Haar = 0`. -/
theorem su3_haar_ibp (X : M3) (hX : X ∈ su3LieAlgebra) {F F' : G3 → ℝ}
    (cF : Continuous F) (cF' : Continuous F')
    (hDiff : ∀ (v : G3) (s : ℝ), HasDerivAt (fun τ : ℝ => F (su3Exp X hX τ * v)) (F' (su3Exp X hX s * v)) s) :
    (∫ v : G3, F' v ∂su3Haar) = 0 := by
  have hconst : (fun s : ℝ => ∫ v : G3, F (su3Exp X hX s * v) ∂su3Haar) = fun _ => ∫ v : G3, F v ∂su3Haar := by
    funext s; exact integral_mul_left_eq_self (μ := su3Haar) F (su3Exp X hX s)
  obtain ⟨v₀, _, hv₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cF'.abs.continuousOn
  let B : ℝ := |F' v₀|
  have hderiv : HasDerivAt (fun s : ℝ => ∫ v : G3, F (su3Exp X hX s * v) ∂su3Haar)
      (∫ v : G3, F' v ∂su3Haar) 0 := by
    let G : ℝ → G3 → ℝ := fun s v => F (su3Exp X hX s * v)
    let G' : ℝ → G3 → ℝ := fun s v => F' (su3Exp X hX s * v)
    have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G')
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (Filter.Eventually.of_forall fun s =>
        (show Continuous (G s) from cF.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (w1_cont_int (show Continuous (G 0) from cF.comp (continuous_const.mul continuous_id)))
      (show Continuous (G' 0) from cF'.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (ae_of_all su3Haar fun v s _ => by rw [Real.norm_eq_abs]; exact hv₀ (Set.mem_univ _))
      (integrable_const B)
      (ae_of_all su3Haar fun v s _ => hDiff v s)).2
    simpa only [G, G', su3Exp_zero, one_mul] using h
  rw [hconst] at hderiv
  exact hderiv.unique (hasDerivAt_const (0 : ℝ) _)

set_option maxHeartbeats 1400000 in
/-- **THEOREM 3A (`SU(3)` Casimir Integration-by-Parts Frobenius-`W₁` Covariance Bound):**
For EVERY `β > 0`, EVERY `A, M ∈ M₃(ℂ)`, EVERY `L ≥ 0`, and EVERY `L`-Frobenius-Lipschitz `f : G3 → ℝ`,
with `h(v) = (β / 3) Re Tr(v M)`, `Δ(v) = (β / 3) Re Tr(v A)`, `ν = su3Haar.tilted h`,
`Z₁ = ∫ exp(h) ∂su3Haar`, `Z₂ = ∫ exp(2 h) ∂su3Haar`, and `dsq = (Z₂ - 2 Z₁ + 1) / Z₁²`:
  `|Cov_ν(f, Δ)| ≤ L * ‖A‖_F * ((1/8) β √(4/9 + √((11/324) dsq)) + (1/16) β² √(11/324) ‖M‖_F √((1 + dsq) Z₂ / Z₁²))`! -/
theorem su3_w1_cov_bound {β : ℝ} (hβ : 0 < β) (A M : M3) {L : ℝ} (hL : 0 ≤ L)
    {f : G3 → ℝ} (hLip : ∀ u v : G3, |f u - f v| ≤ L * ‖su3Mat u - su3Mat v‖) :
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    let Δ : G3 → ℝ := fun v => (β / 3) * (su3Mat v * A).trace.re
    let ν : Measure G3 := su3Haar.tilted h
    let Z₁ : ℝ := ∫ v, Real.exp (h v) ∂su3Haar
    let Z₂ : ℝ := ∫ v, Real.exp (2 * h v) ∂su3Haar
    let dsq : ℝ := (Z₂ - 2 * Z₁ + 1) / Z₁ ^ 2
    |(∫ v, f v * Δ v ∂ν) - (∫ v, f v ∂ν) * (∫ v, Δ v ∂ν)| ≤
      L * ‖A‖ *
        ((1 / 8 : ℝ) * β * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq)) +
         (1 / 16 : ℝ) * β ^ 2 * Real.sqrt (11 / 324) * ‖M‖ *
           Real.sqrt ((1 + dsq) * Z₂ / Z₁ ^ 2)) := by
  intro h Δ ν Z₁ Z₂ dsq
  have cf : Continuous f := frob_lip_continuous hLip
  have ch : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have cΔ : Continuous Δ :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (w1_cont_int (Real.continuous_exp.comp ch))
  have hZ1_pos : 0 < Z₁ := w1_integral_exp_pos ch
  have hZ2_pos : 0 < Z₂ := w1_integral_exp_pos (continuous_const.mul ch)
  have hdiff_sq_eq : Z₂ - 2 * Z₁ + 1 = ∫ v, (Real.exp (h v) - 1) ^ 2 ∂su3Haar := by
    have hpt (v : G3) : (Real.exp (h v) - 1) ^ 2 = Real.exp (2 * h v) - 2 * Real.exp (h v) + 1 := by
      rw [two_mul, Real.exp_add]; ring
    simp_rw [hpt]
    rw [w1_int_add (f := fun v => Real.exp (2 * h v) - 2 * Real.exp (h v)) (g := fun _ => (1 : ℝ))
          ((Real.continuous_exp.comp (continuous_const.mul ch)).sub (continuous_const.mul (Real.continuous_exp.comp ch)))
          continuous_const,
        w1_int_sub (f := fun v => Real.exp (2 * h v)) (g := fun v => 2 * Real.exp (h v))
          (Real.continuous_exp.comp (continuous_const.mul ch)) (continuous_const.mul (Real.continuous_exp.comp ch)),
        integral_const_mul, integral_const, probReal_univ, one_smul]
  have hdiff_sq_nn : 0 ≤ Z₂ - 2 * Z₁ + 1 := by rw [hdiff_sq_eq]; exact integral_nonneg fun _ => sq_nonneg _
  have hdsq_nn : 0 ≤ dsq := div_nonneg hdiff_sq_nn (sq_nonneg Z₁)
  -- Helper: bound `|∫ G0c B₁ B₂ ∂ν| ≤ √(11/324) * ‖B₁‖ * ‖B₂‖ * √dsq`!
  have hG0c_nu_abs (B₁ B₂ : M3) :
      |∫ v, G0c B₁ B₂ v ∂ν| ≤ Real.sqrt (11 / 324) * ‖B₁‖ * ‖B₂‖ * Real.sqrt dsq := by
    have heq : ∫ v, G0c B₁ B₂ v ∂ν = (∫ v, G0c B₁ B₂ v * (Real.exp (h v) - 1) ∂su3Haar) / Z₁ := by
      dsimp only [ν]; rw [w1_integral_tilted_eq ch]
      congr 1
      have hpt (v : G3) : G0c B₁ B₂ v * (Real.exp (h v) - 1) = Real.exp (h v) * G0c B₁ B₂ v - G0c B₁ B₂ v := by ring
      simp_rw [hpt]
      rw [w1_int_sub (f := fun v => Real.exp (h v) * G0c B₁ B₂ v) (g := G0c B₁ B₂)
        ((Real.continuous_exp.comp ch).mul (G0c_continuous B₁ B₂))
        (G0c_continuous B₁ B₂), su3_haar_G0c_zero, sub_zero]
    rw [heq, abs_div, abs_of_pos hZ1_pos, div_le_iff₀ hZ1_pos]
    have hcs := w1_cs_integral (μ := su3Haar) (f := G0c B₁ B₂) (g := fun v => Real.exp (h v) - 1)
      (G0c_continuous B₁ B₂) ((Real.continuous_exp.comp ch).sub continuous_const)
    rw [← hdiff_sq_eq] at hcs
    have hG2 := su3_haar_G0c_sq_le B₁ B₂
    have hsq : |∫ v, G0c B₁ B₂ v * (Real.exp (h v) - 1) ∂su3Haar| ^ 2 ≤
        (Real.sqrt (11 / 324) * ‖B₁‖ * ‖B₂‖ * Real.sqrt dsq * Z₁) ^ 2 := by
      rw [sq_abs]
      calc (∫ v, G0c B₁ B₂ v * (Real.exp (h v) - 1) ∂su3Haar) ^ 2
          ≤ (∫ v, (G0c B₁ B₂ v) ^ 2 ∂su3Haar) * (Z₂ - 2 * Z₁ + 1) := hcs
        _ ≤ ((11 / 324 : ℝ) * ‖B₁‖ ^ 2 * ‖B₂‖ ^ 2) * (Z₂ - 2 * Z₁ + 1) :=
              mul_le_mul_of_nonneg_right hG2 hdiff_sq_nn
        _ = (Real.sqrt (11 / 324) * ‖B₁‖ * ‖B₂‖ * Real.sqrt dsq * Z₁) ^ 2 := by
              simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11 / 324), Real.sq_sqrt hdsq_nn]
              dsimp only [dsq]; field_simp [hZ1_pos.ne']
    have hrhs_nn : 0 ≤ Real.sqrt (11 / 324) * ‖B₁‖ * ‖B₂‖ * Real.sqrt dsq * Z₁ := by positivity
    nlinarith [abs_nonneg (∫ v, G0c B₁ B₂ v * (Real.exp (h v) - 1) ∂su3Haar)]
  -- Prove the bound for every mollified `f_ε` (`ε > 0`), then send `ε → 0⁺`!
  let RHS : ℝ := L * ‖A‖ *
    ((1 / 8 : ℝ) * β * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq)) +
     (1 / 16 : ℝ) * β ^ 2 * Real.sqrt (11 / 324) * ‖M‖ * Real.sqrt ((1 + dsq) * Z₂ / Z₁ ^ 2))
  have hmoll (ε : ℝ) (hε : 0 < ε) :
      |(∫ v, su3Mollify f ε v * Δ v ∂ν) - (∫ v, su3Mollify f ε v ∂ν) * (∫ v, Δ v ∂ν)| ≤ RHS := by
    let fε : G3 → ℝ := su3Mollify f ε
    have cfε : Continuous fε := su3Mollify_continuous cf ε
    have hLipε := (su3Mollify_approx_and_lip hL hε hLip).2
    let mν : ℝ := ∫ v, fε v ∂ν
    -- Apply `su3_haar_ibp` along each `gellMannE a` to `F_a v = (fε v - mν) * exp(h v) * D_a Δ v`!
    have hibp_a (a : Fin 8) :
        ∫ v : G3,
          (su3MollifyDeriv f ε v (gellMannE a) * ((β / 3) * (gellMannE a * su3Mat v * A).trace.re) +
           (fε v - mν) * (((β / 3) * (gellMannE a * su3Mat v * M).trace.re) * ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) +
           (fε v - mν) * ((β / 3) * (gellMannE a * gellMannE a * su3Mat v * A).trace.re)) * Real.exp (h v) ∂su3Haar = 0 := by
      let Ea : M3 := gellMannE a
      have hEa : Ea ∈ su3LieAlgebra := gellMannE_mem_su3 a
      let DΔ : G3 → ℝ := fun v => (β / 3) * (Ea * su3Mat v * A).trace.re
      let F : G3 → ℝ := fun v => (fε v - mν) * Real.exp (h v) * DΔ v
      let F' : G3 → ℝ := fun v =>
        (su3MollifyDeriv f ε v Ea * DΔ v +
         (fε v - mν) * (((β / 3) * (Ea * su3Mat v * M).trace.re) * DΔ v) +
         (fε v - mν) * ((β / 3) * (Ea * Ea * su3Mat v * A).trace.re)) * Real.exp (h v)
      have cDΔ : Continuous DΔ :=
        continuous_const.mul (Complex.continuous_re.comp (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace))
      have cF : Continuous F := ((cfε.sub continuous_const).mul (Real.continuous_exp.comp ch)).mul cDΔ
      have cF' : Continuous F' :=
        ((((su3MollifyDeriv_continuous cf ε Ea).mul cDΔ).add
          ((cfε.sub continuous_const).mul ((continuous_const.mul (Complex.continuous_re.comp
            (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace))).mul cDΔ))).add
          ((cfε.sub continuous_const).mul (continuous_const.mul (Complex.continuous_re.comp
            (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace))))).mul
          (Real.continuous_exp.comp ch)
      refine su3_haar_ibp Ea hEa cF cF' fun v s => ?_
      have hd1 : HasDerivAt (fun τ => fε (su3Exp Ea hEa τ * v) - mν)
          (su3MollifyDeriv f ε (su3Exp Ea hEa s * v) Ea) s :=
        (hasDerivAt_su3Mollify cf hε Ea hEa v s).sub_const mν
      have hd_h : HasDerivAt (fun τ => h (su3Exp Ea hEa τ * v))
          ((β / 3) * (Ea * su3Mat (su3Exp Ea hEa s * v) * M).trace.re) s := by
        have hrew : (fun τ => h (su3Exp Ea hEa τ * v)) = fun τ => (β / 3) * (su3Mat (su3Exp Ea hEa τ) * (su3Mat v * M)).trace.re := by
          funext τ; dsimp only [h]; rw [su3Mat_mul, Matrix.mul_assoc]
        rw [hrew]
        refine ((hasDerivAt_trace_su3Exp Ea hEa (su3Mat v * M) s).const_mul (β / 3)).congr_deriv ?_
        simp only [su3Mat_mul, Matrix.mul_assoc]
      have hd2 : HasDerivAt (fun τ => Real.exp (h (su3Exp Ea hEa τ * v)))
          (Real.exp (h (su3Exp Ea hEa s * v)) * ((β / 3) * (Ea * su3Mat (su3Exp Ea hEa s * v) * M).trace.re)) s :=
        hd_h.exp
      have hd3 : HasDerivAt (fun τ => DΔ (su3Exp Ea hEa τ * v))
          ((β / 3) * (Ea * Ea * su3Mat (su3Exp Ea hEa s * v) * A).trace.re) s := by
        have hrew : (fun τ => DΔ (su3Exp Ea hEa τ * v)) = fun τ => (β / 3) * (su3Mat (su3Exp Ea hEa τ) * (su3Mat v * A * Ea)).trace.re := by
          funext τ; dsimp only [DΔ]
          congr 1; apply congrArg Complex.re
          calc (Ea * su3Mat (su3Exp Ea hEa τ * v) * A).trace
              = (Ea * (su3Mat (su3Exp Ea hEa τ) * su3Mat v * A)).trace := by simp only [su3Mat_mul, Matrix.mul_assoc]
            _ = (su3Mat (su3Exp Ea hEa τ) * su3Mat v * A * Ea).trace := Matrix.trace_mul_comm _ _
            _ = (su3Mat (su3Exp Ea hEa τ) * (su3Mat v * A * Ea)).trace := by simp only [Matrix.mul_assoc]
        rw [hrew]
        refine ((hasDerivAt_trace_su3Exp Ea hEa (su3Mat v * A * Ea) s).const_mul (β / 3)).congr_deriv ?_
        congr 1; apply congrArg Complex.re
        calc (Ea * su3Mat (su3Exp Ea hEa s) * (su3Mat v * A * Ea)).trace
            = ((Ea * su3Mat (su3Exp Ea hEa s) * su3Mat v * A) * Ea).trace := by simp only [Matrix.mul_assoc]
          _ = (Ea * (Ea * su3Mat (su3Exp Ea hEa s) * su3Mat v * A)).trace := Matrix.trace_mul_comm _ _
          _ = (Ea * Ea * su3Mat (su3Exp Ea hEa s * v) * A).trace := by simp only [su3Mat_mul, Matrix.mul_assoc]
      exact ((hd1.mul hd2).mul hd3).congr_deriv (by dsimp only [F', DΔ, Ea, Pi.mul_apply]; ring)
    -- Sum `hibp_a` over `a : Fin 8` and divide by `Z₁` to get the exact `Cov_ν(fε, Δ)` identity!
    have hcov_ibp :
        (∫ v, fε v * Δ v ∂ν) - mν * (∫ v, Δ v ∂ν) =
          (3 / 8 : ℝ) * (∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) *
            ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) ∂ν) +
          (3 / 8 : ℝ) * (β / 3) ^ 2 * (∫ v, (fε v - mν) * G0c A M v ∂ν) := by
      have hsum0 : ∫ v : G3, (∑ a : Fin 8,
          (su3MollifyDeriv f ε v (gellMannE a) * ((β / 3) * (gellMannE a * su3Mat v * A).trace.re) +
           (fε v - mν) * (((β / 3) * (gellMannE a * su3Mat v * M).trace.re) * ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) +
           (fε v - mν) * ((β / 3) * (gellMannE a * gellMannE a * su3Mat v * A).trace.re))) * Real.exp (h v) ∂su3Haar = 0 := by
        simp_rw [Finset.sum_mul]
        have hcont_a (a : Fin 8) : Continuous (fun v : G3 =>
            (su3MollifyDeriv f ε v (gellMannE a) * ((β / 3) * (gellMannE a * su3Mat v * A).trace.re) +
             (fε v - mν) * (((β / 3) * (gellMannE a * su3Mat v * M).trace.re) * ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) +
             (fε v - mν) * ((β / 3) * (gellMannE a * gellMannE a * su3Mat v * A).trace.re)) * Real.exp (h v)) :=
          ((((su3MollifyDeriv_continuous cf ε (gellMannE a)).mul (continuous_const.mul (Complex.continuous_re.comp
            (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace)))).add
            ((cfε.sub continuous_const).mul ((continuous_const.mul (Complex.continuous_re.comp
              (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace))).mul
              (continuous_const.mul (Complex.continuous_re.comp (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace)))))).add
            ((cfε.sub continuous_const).mul (continuous_const.mul (Complex.continuous_re.comp
              (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace))))).mul
            (Real.continuous_exp.comp ch)
        rw [w1_int_finsetSum Finset.univ fun a _ => hcont_a a]
        exact Finset.sum_eq_zero fun a _ => hibp_a a
      -- Evaluate the inner sum pointwise via `gellMannE_casimir` and `gellMannE_grad_trace_inner`!
      have hcas_pt (v : G3) :
          (∑ a : Fin 8, (β / 3) * (gellMannE a * gellMannE a * su3Mat v * A).trace.re) = -(8 / 3 : ℝ) * Δ v := by
        rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum]
        have hmat : (∑ a : Fin 8, gellMannE a * gellMannE a * su3Mat v * A) =
            (∑ a : Fin 8, gellMannE a * gellMannE a) * (su3Mat v * A) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by simp only [Matrix.mul_assoc]
        rw [hmat, gellMannE_casimir, neg_mul, smul_mul_assoc, Matrix.one_mul, Matrix.trace_neg,
          Matrix.trace_smul, smul_eq_mul, Complex.neg_re]
        dsimp only [Δ]
        simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.div_ofNat_im, zero_div, zero_mul, sub_zero]; ring
      have hgrad_pt (v : G3) :
          (∑ a : Fin 8, ((β / 3) * (gellMannE a * su3Mat v * M).trace.re) *
            ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) =
            (β / 3) ^ 2 * ((4 / 9 : ℝ) * (star M * A).trace.re + G0c A M v) := by
        have h1 : (∑ a : Fin 8, ((β / 3) * (gellMannE a * su3Mat v * M).trace.re) *
            ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) =
            (β / 3) ^ 2 * ∑ a : Fin 8, (gellMannE a * su3Mat v * A).trace.re * (gellMannE a * su3Mat v * M).trace.re := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [h1, gellMannE_grad_trace_inner]
      have hpt_all (v : G3) :
          (∑ a : Fin 8,
            (su3MollifyDeriv f ε v (gellMannE a) * ((β / 3) * (gellMannE a * su3Mat v * A).trace.re) +
             (fε v - mν) * (((β / 3) * (gellMannE a * su3Mat v * M).trace.re) * ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) +
             (fε v - mν) * ((β / 3) * (gellMannE a * gellMannE a * su3Mat v * A).trace.re))) =
          (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) +
          (β / 3) ^ 2 * ((4 / 9 : ℝ) * (star M * A).trace.re) * (fε v - mν) +
          (β / 3) ^ 2 * ((fε v - mν) * G0c A M v) -
          (8 / 3 : ℝ) * ((fε v - mν) * Δ v) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hgrad_pt v, hcas_pt v]
        ring
      simp_rw [hpt_all] at hsum0
      have hdiv0 : (∫ v : G3,
          ((∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) +
           (β / 3) ^ 2 * ((4 / 9 : ℝ) * (star M * A).trace.re) * (fε v - mν) +
           (β / 3) ^ 2 * ((fε v - mν) * G0c A M v) -
           (8 / 3 : ℝ) * ((fε v - mν) * Δ v)) ∂ν) = 0 := by
        dsimp only [ν]; rw [w1_integral_tilted_eq ch]
        have hcomm : (∫ v : G3, Real.exp (h v) *
            ((∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) +
             (β / 3) ^ 2 * ((4 / 9 : ℝ) * (star M * A).trace.re) * (fε v - mν) +
             (β / 3) ^ 2 * ((fε v - mν) * G0c A M v) -
             (8 / 3 : ℝ) * ((fε v - mν) * Δ v)) ∂su3Haar) = 0 := by
          simpa only [mul_comm (Real.exp _)] using hsum0
        rw [hcomm, zero_div]
      let T1 : G3 → ℝ := fun v => ∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) *
          ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)
      let T2 : G3 → ℝ := fun v => (β / 3) ^ 2 * ((4 / 9 : ℝ) * (star M * A).trace.re) * (fε v - mν)
      let T3 : G3 → ℝ := fun v => (β / 3) ^ 2 * ((fε v - mν) * G0c A M v)
      let T4 : G3 → ℝ := fun v => (8 / 3 : ℝ) * ((fε v - mν) * Δ v)
      have cT1 : Continuous T1 :=
        continuous_finsetSum _ fun a _ => (su3MollifyDeriv_continuous cf ε (gellMannE a)).mul
          (continuous_const.mul (Complex.continuous_re.comp (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace)))
      have cT2 : Continuous T2 := continuous_const.mul (cfε.sub continuous_const)
      have cT3 : Continuous T3 := continuous_const.mul ((cfε.sub continuous_const).mul (G0c_continuous A M))
      have cT4 : Continuous T4 := continuous_const.mul ((cfε.sub continuous_const).mul cΔ)
      change (∫ v : G3, (((T1 v + T2 v) + T3 v) - T4 v) ∂ν) = 0 at hdiv0
      rw [w1_int_sub (f := fun v => (T1 v + T2 v) + T3 v) (g := T4) ((cT1.add cT2).add cT3) cT4,
          w1_int_add (f := fun v => T1 v + T2 v) (g := T3) (cT1.add cT2) cT3,
          w1_int_add cT1 cT2] at hdiv0
      dsimp only [T1, T2, T3, T4] at hdiv0
      rw [integral_const_mul, integral_const_mul, integral_const_mul] at hdiv0
      have hzero_m : ∫ v, (fε v - mν) ∂ν = 0 := by
        rw [w1_int_sub cfε continuous_const, integral_const, probReal_univ, one_smul]; dsimp [mν]; ring
      have hcov_rew : ∫ v, (fε v - mν) * Δ v ∂ν = (∫ v, fε v * Δ v ∂ν) - mν * (∫ v, Δ v ∂ν) := by
        have hpt (v : G3) : (fε v - mν) * Δ v = fε v * Δ v - mν * Δ v := by ring
        simp_rw [hpt]
        rw [w1_int_sub (f := fun v => fε v * Δ v) (g := fun v => mν * Δ v) (cfε.mul cΔ) (continuous_const.mul cΔ),
          integral_const_mul]
      rw [hzero_m, mul_zero, add_zero, hcov_rew] at hdiv0
      linarith
    -- Bound Term 1: `|(3/8) ∫ ⟨D fε, D Δ⟩ ∂ν| ≤ L * ‖A‖ * (1/8) β √(4/9 + √((11/324) dsq))`!
    have hTerm1 :
        |(3 / 8 : ℝ) * (∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) *
          ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) ∂ν)| ≤
          L * ‖A‖ * ((1 / 8 : ℝ) * β * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq))) := by
      have hpt_cs (v : G3) :
          |∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)| ≤
            L * (β / 3) * Real.sqrt (qFunc A v) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 8))
          (fun a => su3MollifyDeriv f ε v (gellMannE a))
          (fun a => (gellMannE a * su3Mat v * A).trace.re)
        have hfac : (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) *
            ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) =
            (β / 3) * ∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * (gellMannE a * su3Mat v * A).trace.re := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < β / 3)]
        have hgrad := su3MollifyDeriv_grad_sq_le hL hε hLip v
        rw [← qFunc_eq_sum_sq A v] at hcs
        have hsq : |∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * (gellMannE a * su3Mat v * A).trace.re| ^ 2 ≤
            (L * Real.sqrt (qFunc A v)) ^ 2 := by
          rw [sq_abs, mul_pow, Real.sq_sqrt (qFunc_nonneg A v)]
          exact hcs.trans (mul_le_mul_of_nonneg_right hgrad (qFunc_nonneg A v))
        have habs : |∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * (gellMannE a * su3Mat v * A).trace.re| ≤
            L * Real.sqrt (qFunc A v) := by
          nlinarith [abs_nonneg (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * (gellMannE a * su3Mat v * A).trace.re),
            mul_nonneg hL (Real.sqrt_nonneg (qFunc A v))]
        calc (β / 3) * |∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * (gellMannE a * su3Mat v * A).trace.re|
            ≤ (β / 3) * (L * Real.sqrt (qFunc A v)) := mul_le_mul_of_nonneg_left habs (by positivity)
          _ = L * (β / 3) * Real.sqrt (qFunc A v) := by ring
      have hq_nu : ∫ v, qFunc A v ∂ν ≤ ‖A‖ ^ 2 * (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq)) := by
        simp_rw [qFunc_eq_const_add_G0c]
        rw [integral_add (integrable_const _) (w1_cont_int (G0c_continuous A A)),
            integral_const, probReal_univ, one_smul]
        have hG := (le_abs_self _).trans (hG0c_nu_abs A A)
        have hsqrt_mul : Real.sqrt (11 / 324) * Real.sqrt dsq = Real.sqrt ((11 / 324 : ℝ) * dsq) :=
          (Real.sqrt_mul (by norm_num) dsq).symm
        calc (4 / 9 : ℝ) * ‖A‖ ^ 2 + ∫ v, G0c A A v ∂ν
            ≤ (4 / 9 : ℝ) * ‖A‖ ^ 2 + Real.sqrt (11 / 324) * ‖A‖ * ‖A‖ * Real.sqrt dsq := by linarith
          _ = ‖A‖ ^ 2 * (4 / 9 + Real.sqrt (11 / 324) * Real.sqrt dsq) := by ring
          _ = ‖A‖ ^ 2 * (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq)) := by rw [hsqrt_mul]
      have hsqrt_int : ∫ v, Real.sqrt (qFunc A v) ∂ν ≤
          ‖A‖ * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq)) := by
        have hcs := w1_cs_integral (μ := ν) (f := fun _ => (1 : ℝ)) (g := fun v => Real.sqrt (qFunc A v))
          continuous_const (Real.continuous_sqrt.comp (qFunc_continuous A))
        simp only [one_mul, one_pow, integral_const, probReal_univ, one_smul] at hcs
        have hsq_eq : (∫ v, Real.sqrt (qFunc A v) ^ 2 ∂ν) = ∫ v, qFunc A v ∂ν :=
          integral_congr_ae (.of_forall fun v => Real.sq_sqrt (qFunc_nonneg A v))
        rw [hsq_eq] at hcs
        have hle2 : (∫ v, Real.sqrt (qFunc A v) ∂ν) ^ 2 ≤
            (‖A‖ * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          exact hcs.trans hq_nu
        have hnn1 : 0 ≤ ∫ v, Real.sqrt (qFunc A v) ∂ν := integral_nonneg fun _ => Real.sqrt_nonneg _
        have hnn2 : 0 ≤ ‖A‖ * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq)) := by positivity
        nlinarith
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
      have cS : Continuous (fun v : G3 => ∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) *
          ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) :=
        continuous_finsetSum _ fun a _ => (su3MollifyDeriv_continuous cf ε (gellMannE a)).mul
          (continuous_const.mul (Complex.continuous_re.comp (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace)))
      calc (3 / 8 : ℝ) * |∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) *
              ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) ∂ν|
          ≤ (3 / 8 : ℝ) * ∫ v, |∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) *
              ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)| ∂ν :=
                mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
        _ ≤ (3 / 8 : ℝ) * ∫ v, L * (β / 3) * Real.sqrt (qFunc A v) ∂ν :=
              mul_le_mul_of_nonneg_left (integral_mono (w1_cont_int cS.abs)
                (w1_cont_int (continuous_const.mul (Real.continuous_sqrt.comp (qFunc_continuous A)))) hpt_cs) (by norm_num)
        _ = (3 / 8 : ℝ) * (L * (β / 3) * ∫ v, Real.sqrt (qFunc A v) ∂ν) := by rw [integral_const_mul]
        _ ≤ (3 / 8 : ℝ) * (L * (β / 3) * (‖A‖ * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_int (by positivity)) (by norm_num)
        _ = L * ‖A‖ * ((1 / 8 : ℝ) * β * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq))) := by ring
    -- Bound Term 2 via `m_mid`, exact `G0c - E_ν[G0c]` centering, and Cauchy–Schwarz against `exp(h)`!
    have hTerm2 :
        |(3 / 8 : ℝ) * (β / 3) ^ 2 * (∫ v, (fε v - mν) * G0c A M v ∂ν)| ≤
          L * ‖A‖ * ((1 / 16 : ℝ) * β ^ 2 * Real.sqrt (11 / 324) * ‖M‖ * Real.sqrt ((1 + dsq) * Z₂ / Z₁ ^ 2)) := by
      obtain ⟨u_min, _, hu_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cfε.continuousOn
      obtain ⟨u_max, _, hu_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cfε.continuousOn
      let m_mid : ℝ := (fε u_min + fε u_max) / 2
      have hfε_mid (v : G3) : |fε v - m_mid| ≤ (3 / 2 : ℝ) * L := by
        have hlo : fε u_min ≤ fε v := hu_min (Set.mem_univ v)
        have hhi : fε v ≤ fε u_max := hu_max (Set.mem_univ v)
        have hosc : fε u_max - fε u_min ≤ 3 * L := by
          have h1 := (le_abs_self _).trans (hLipε u_max u_min)
          have h2 := su3_frobenius_diam_le_three u_max u_min
          nlinarith
        rw [abs_le]; constructor <;> dsimp [m_mid] <;> linarith
      let cG : ℝ := ∫ v, G0c A M v ∂ν
      have hcenter : ∫ v, (fε v - mν) * G0c A M v ∂ν = ∫ v, (fε v - m_mid) * (G0c A M v - cG) ∂ν := by
        have h1 : ∫ v, (fε v - mν) * cG ∂ν = 0 := by
          rw [integral_mul_const, integral_sub (w1_cont_int cfε) (integrable_const _),
            integral_const, probReal_univ, one_smul]; dsimp [mν]; ring
        have h2 : ∫ v, (m_mid - mν) * (G0c A M v - cG) ∂ν = 0 := by
          rw [integral_const_mul, integral_sub (w1_cont_int (G0c_continuous A M)) (integrable_const _),
            integral_const, probReal_univ, one_smul]; dsimp [cG]; ring
        have hpt (v : G3) : (fε v - mν) * G0c A M v - (fε v - m_mid) * (G0c A M v - cG) =
            (fε v - mν) * cG + (m_mid - mν) * (G0c A M v - cG) := by ring
        have hdiff := w1_int_sub (μ := ν)
          (f := fun v => (fε v - mν) * G0c A M v)
          (g := fun v => (fε v - m_mid) * (G0c A M v - cG))
          ((cfε.sub continuous_const).mul (G0c_continuous A M))
          ((cfε.sub continuous_const).mul ((G0c_continuous A M).sub continuous_const))
        have hsum : ∫ v, ((fε v - mν) * cG + (m_mid - mν) * (G0c A M v - cG)) ∂ν = 0 := by
          rw [w1_int_add (f := fun v => (fε v - mν) * cG) (g := fun v => (m_mid - mν) * (G0c A M v - cG))
            ((cfε.sub continuous_const).mul continuous_const)
            (continuous_const.mul ((G0c_continuous A M).sub continuous_const)), h1, h2, add_zero]
        have heq0 : (∫ v, (fε v - mν) * G0c A M v ∂ν) - (∫ v, (fε v - m_mid) * (G0c A M v - cG) ∂ν) = 0 := by
          rw [← hdiff]; simp_rw [hpt]; exact hsum
        linarith
      have hL1_G : ∫ v, |G0c A M v - cG| ∂ν ≤
          Real.sqrt (11 / 324) * ‖A‖ * ‖M‖ * Real.sqrt ((1 + dsq) * Z₂ / Z₁ ^ 2) := by
        dsimp only [ν]; rw [w1_integral_tilted_eq ch, div_le_iff₀ hZ1_pos]
        have hcs := w1_cs_integral (μ := su3Haar) (f := fun v => Real.exp (h v))
          (g := fun v => |G0c A M v - cG|) (Real.continuous_exp.comp ch) ((G0c_continuous A M).sub continuous_const).abs
        have hG_var : ∫ v, |G0c A M v - cG| ^ 2 ∂su3Haar = (∫ v, (G0c A M v) ^ 2 ∂su3Haar) + cG ^ 2 := by
          have hpt (v : G3) : |G0c A M v - cG| ^ 2 = (G0c A M v) ^ 2 - 2 * cG * G0c A M v + cG ^ 2 := by
            rw [sq_abs]; ring
          simp_rw [hpt]
          rw [w1_int_add (f := fun v => (G0c A M v) ^ 2 - 2 * cG * G0c A M v) (g := fun _ => cG ^ 2)
                (((G0c_continuous A M).pow 2).sub (continuous_const.mul (G0c_continuous A M))) continuous_const,
              w1_int_sub (f := fun v => (G0c A M v) ^ 2) (g := fun v => 2 * cG * G0c A M v)
                ((G0c_continuous A M).pow 2) (continuous_const.mul (G0c_continuous A M)),
              integral_const_mul, su3_haar_G0c_zero, mul_zero, sub_zero,
              integral_const, probReal_univ, one_smul]
        have hZ2_eq : ∫ v, Real.exp (h v) ^ 2 ∂su3Haar = Z₂ := by
          refine integral_congr_ae (.of_forall fun v => ?_); dsimp only; rw [sq, ← Real.exp_add, ← two_mul]
        rw [hG_var, hZ2_eq] at hcs
        have hcG_sq : cG ^ 2 ≤ (11 / 324 : ℝ) * ‖A‖ ^ 2 * ‖M‖ ^ 2 * dsq := by
          have h1 := hG0c_nu_abs A M
          have h2 : |cG| ^ 2 ≤ (Real.sqrt (11 / 324) * ‖A‖ * ‖M‖ * Real.sqrt dsq) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at h2
          simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11 / 324), Real.sq_sqrt hdsq_nn] at h2
          linarith
        have hG_sum : (∫ v, (G0c A M v) ^ 2 ∂su3Haar) + cG ^ 2 ≤
            (11 / 324 : ℝ) * ‖A‖ ^ 2 * ‖M‖ ^ 2 * (1 + dsq) := by linarith [su3_haar_G0c_sq_le A M]
        have hsq : (∫ v, Real.exp (h v) * |G0c A M v - cG| ∂su3Haar) ^ 2 ≤
            (Real.sqrt (11 / 324) * ‖A‖ * ‖M‖ * Real.sqrt ((1 + dsq) * Z₂ / Z₁ ^ 2) * Z₁) ^ 2 := by
          calc (∫ v, Real.exp (h v) * |G0c A M v - cG| ∂su3Haar) ^ 2
              ≤ Z₂ * ((∫ v, (G0c A M v) ^ 2 ∂su3Haar) + cG ^ 2) := hcs
            _ ≤ Z₂ * ((11 / 324 : ℝ) * ‖A‖ ^ 2 * ‖M‖ ^ 2 * (1 + dsq)) :=
                  mul_le_mul_of_nonneg_left hG_sum hZ2_pos.le
            _ = (Real.sqrt (11 / 324) * ‖A‖ * ‖M‖ * Real.sqrt ((1 + dsq) * Z₂ / Z₁ ^ 2) * Z₁) ^ 2 := by
                  simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11 / 324),
                    Real.sq_sqrt (show 0 ≤ (1 + dsq) * Z₂ / Z₁ ^ 2 by positivity)]
                  field_simp [hZ1_pos.ne']
        have hnn1 : 0 ≤ ∫ v, Real.exp (h v) * |G0c A M v - cG| ∂su3Haar :=
          integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
        have hnn2 : 0 ≤ Real.sqrt (11 / 324) * ‖A‖ * ‖M‖ * Real.sqrt ((1 + dsq) * Z₂ / Z₁ ^ 2) * Z₁ := by positivity
        nlinarith
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3 / 8 : ℝ) * (β / 3) ^ 2), hcenter]
      calc (3 / 8 : ℝ) * (β / 3) ^ 2 * |∫ v, (fε v - m_mid) * (G0c A M v - cG) ∂ν|
          ≤ (3 / 8 : ℝ) * (β / 3) ^ 2 * ∫ v, |(fε v - m_mid) * (G0c A M v - cG)| ∂ν :=
                mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
        _ ≤ (3 / 8 : ℝ) * (β / 3) ^ 2 * ∫ v, ((3 / 2 : ℝ) * L) * |G0c A M v - cG| ∂ν :=
              mul_le_mul_of_nonneg_left (integral_mono
                (w1_cont_int (((cfε.sub continuous_const).mul ((G0c_continuous A M).sub continuous_const)).abs))
                (w1_cont_int (continuous_const.mul ((G0c_continuous A M).sub continuous_const).abs))
                fun v => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hfε_mid v) (abs_nonneg _)) (by positivity)
        _ = (3 / 8 : ℝ) * (β / 3) ^ 2 * (((3 / 2 : ℝ) * L) * ∫ v, |G0c A M v - cG| ∂ν) := by rw [integral_const_mul]
        _ ≤ (3 / 8 : ℝ) * (β / 3) ^ 2 * (((3 / 2 : ℝ) * L) * (Real.sqrt (11 / 324) * ‖A‖ * ‖M‖ * Real.sqrt ((1 + dsq) * Z₂ / Z₁ ^ 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL1_G (by positivity)) (by positivity)
        _ = L * ‖A‖ * ((1 / 16 : ℝ) * β ^ 2 * Real.sqrt (11 / 324) * ‖M‖ * Real.sqrt ((1 + dsq) * Z₂ / Z₁ ^ 2)) := by ring
    change |(∫ v, fε v * Δ v ∂ν) - mν * (∫ v, Δ v ∂ν)| ≤ RHS
    rw [hcov_ibp]
    exact (abs_add_le _ _).trans (by dsimp only [RHS]; linarith [hTerm1, hTerm2])
  -- Send `ε = 1 / (n + 1) → 0⁺` to drop the mollification!
  have hinv_zero : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hlim_f : Tendsto (fun n : ℕ => ∫ v, su3Mollify f ((n + 1 : ℝ)⁻¹) v ∂ν) atTop (𝓝 (∫ v, f v ∂ν)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa only [mul_zero] using hinv_zero.const_mul L)
    rw [Real.dist_eq, ← w1_int_sub (su3Mollify_continuous cf _) cf]
    calc |∫ v, (su3Mollify f ((n + 1 : ℝ)⁻¹) v - f v) ∂ν|
        ≤ ∫ v, |su3Mollify f ((n + 1 : ℝ)⁻¹) v - f v| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _v, L * ((n + 1 : ℝ)⁻¹) ∂ν := integral_mono
            (w1_cont_int ((su3Mollify_continuous cf _).sub cf).abs) (integrable_const _) fun v =>
              (su3Mollify_approx_and_lip (ε := (n + 1 : ℝ)⁻¹) hL (by positivity) hLip).1 v
      _ = L * ((n + 1 : ℝ)⁻¹) := by rw [integral_const, probReal_univ, one_smul]
  obtain ⟨vΔ, _, hvΔ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cΔ.abs.continuousOn
  let MΔ : ℝ := |Δ vΔ|
  have hlim_fΔ : Tendsto (fun n : ℕ => ∫ v, su3Mollify f ((n + 1 : ℝ)⁻¹) v * Δ v ∂ν) atTop (𝓝 (∫ v, f v * Δ v ∂ν)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa only [mul_zero] using hinv_zero.const_mul (L * MΔ))
    rw [Real.dist_eq, ← w1_int_sub (f := fun v => su3Mollify f ((n + 1 : ℝ)⁻¹) v * Δ v) (g := fun v => f v * Δ v)
      ((su3Mollify_continuous cf _).mul cΔ) (cf.mul cΔ)]
    have hpt (v : G3) : su3Mollify f ((n + 1 : ℝ)⁻¹) v * Δ v - f v * Δ v =
        (su3Mollify f ((n + 1 : ℝ)⁻¹) v - f v) * Δ v := by ring
    simp_rw [hpt]
    calc |∫ v, (su3Mollify f ((n + 1 : ℝ)⁻¹) v - f v) * Δ v ∂ν|
        ≤ ∫ v, |(su3Mollify f ((n + 1 : ℝ)⁻¹) v - f v) * Δ v| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _v, (L * MΔ) * ((n + 1 : ℝ)⁻¹) ∂ν := integral_mono
            (w1_cont_int (((su3Mollify_continuous cf _).sub cf).mul cΔ).abs) (integrable_const _) fun v => by
              rw [abs_mul]
              have h1 := (su3Mollify_approx_and_lip (ε := (n + 1 : ℝ)⁻¹) hL (by positivity) hLip).1 v
              have h2 : |Δ v| ≤ MΔ := hvΔ (Set.mem_univ v)
              calc |su3Mollify f ((n + 1 : ℝ)⁻¹) v - f v| * |Δ v|
                  ≤ (L * (n + 1 : ℝ)⁻¹) * MΔ := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
                _ = (L * MΔ) * (n + 1 : ℝ)⁻¹ := by ring
      _ = (L * MΔ) * ((n + 1 : ℝ)⁻¹) := by rw [integral_const, probReal_univ, one_smul]
  have hlim_cov : Tendsto (fun n : ℕ =>
      |(∫ v, su3Mollify f ((n + 1 : ℝ)⁻¹) v * Δ v ∂ν) -
        (∫ v, su3Mollify f ((n + 1 : ℝ)⁻¹) v ∂ν) * (∫ v, Δ v ∂ν)|)
      atTop (𝓝 |(∫ v, f v * Δ v ∂ν) - (∫ v, f v ∂ν) * (∫ v, Δ v ∂ν)|) :=
    (hlim_fΔ.sub (hlim_f.mul_const _)).abs
  exact le_of_tendsto hlim_cov (Filter.Eventually.of_forall fun n => hmoll ((n + 1 : ℝ)⁻¹) (by positivity))

/-! ## 4. Exact `su3RowW1 β` Contraction Function, Rational Certificate at `77 / 200 = 0.385` & Unified Single-Slot `W₁` Bound -/

/-- Exact partition-function floor at maximum staple field `s = 2 β²`. -/
def su3W1Z1 (β : ℝ) : ℝ := 1 + (1 / 2 - β / 6) * (2 * β ^ 2)

/-- Exact second-moment ceiling `Z₂(2 β²)` using quartic exponential remainder `c4High (12 β)`. -/
def su3W1Z2 (β : ℝ) : ℝ :=
  1 + (2 + (4 / 3 : ℝ) * β) * (2 * β ^ 2) + 48 * c4High (12 * β) * (2 * β ^ 2) ^ 2

/-- Normalized variance ceiling `(Z₂ - 2 Z₁ + 1) / Z₁²` at `s = 2 β²`. -/
def su3W1Dsq (β : ℝ) : ℝ :=
  (su3W1Z2 β - 2 * su3W1Z1 β + 1) / (su3W1Z1 β) ^ 2

/-- **Exact Degree-14 Frobenius-`W₁` Casimir Contraction Row Sum `su3RowW1 β`:**
Strictly `< 1` for EVERY `0 < β ≤ 77 / 200 = 0.385` (`su3RowW1 (77 / 200) ≈ 0.9949 < 1`,
`su3RowW1 (3 / 10) ≈ 0.5982 < 1`), and strictly `> 1` at `39 / 100 = 0.390` (`≈ 1.0273 > 1`)! -/
def su3RowW1 (β : ℝ) : ℝ :=
  if β ≤ 0 then 0
  else
    (7 / 4 : ℝ) * β * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * su3W1Dsq β)) +
    (7 / 8 : ℝ) * β * Real.sqrt ((11 / 6 : ℝ) * (2 * β ^ 2) * (1 + su3W1Dsq β) *
      su3W1Z2 β / (su3W1Z1 β) ^ 2)

lemma c4High_mono {b₁ b₂ : ℝ} (h1 : 0 < b₁) (h12 : b₁ ≤ b₂) : c4High b₁ ≤ c4High b₂ := by
  have h := exp_le_quart_upper (b := b₂) (lt_of_lt_of_le h1 h12) h12
  change (Real.exp b₁ - 1 - b₁ - b₁ ^ 2 / 2 - b₁ ^ 3 / 6) / b₁ ^ 4 ≤ c4High b₂
  rw [div_le_iff₀ (pow_pos h1 4)]
  linarith

lemma su3W1Z1_ge_one {β : ℝ} (hβ1 : β ≤ 1) : 1 ≤ su3W1Z1 β := by
  unfold su3W1Z1; nlinarith [sq_nonneg β]

lemma su3W1Z2_sub_eq (β : ℝ) :
    su3W1Z2 β - 2 * su3W1Z1 β + 1 =
      (1 + (5 / 3 : ℝ) * β) * (2 * β ^ 2) + 48 * c4High (12 * β) * (2 * β ^ 2) ^ 2 := by
  unfold su3W1Z1 su3W1Z2; ring

lemma su3W1Dsq_nonneg {β : ℝ} (hβ : 0 < β) : 0 ≤ su3W1Dsq β := by
  unfold su3W1Dsq; rw [su3W1Z2_sub_eq]
  have hc4 : 0 ≤ c4High (12 * β) := le_trans (by norm_num) (c4High_ge_twentyfourth (by positivity))
  exact div_nonneg (by positivity) (sq_nonneg _)

lemma su3W1Z2_pos {β : ℝ} (hβ : 0 < β) : 0 < su3W1Z2 β := by
  unfold su3W1Z2
  have hc4 : 0 ≤ c4High (12 * β) := le_trans (by norm_num) (c4High_ge_twentyfourth (by positivity))
  positivity

theorem su3RowW1_pos {β : ℝ} (hβ : 0 < β) : 0 < su3RowW1 β := by
  unfold su3RowW1; rw [if_neg (not_le.mpr hβ)]
  have h1 : 0 < (7 / 4 : ℝ) * β * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * su3W1Dsq β)) := by
    refine mul_pos (by positivity) (Real.sqrt_pos.mpr ?_)
    linarith [Real.sqrt_nonneg ((11 / 324 : ℝ) * su3W1Dsq β)]
  have h2 : 0 ≤ (7 / 8 : ℝ) * β * Real.sqrt ((11 / 6 : ℝ) * (2 * β ^ 2) * (1 + su3W1Dsq β) *
      su3W1Z2 β / (su3W1Z1 β) ^ 2) := by positivity
  linarith

/-- Monotonicity of `su3RowW1 β` on `(0, 1]` (zero calculus: pure 2-line algebra on `β / su3W1Z1 β`!). -/
theorem su3RowW1_mono {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h12 : β₁ ≤ β₂) (h2 : β₂ ≤ 1) :
    su3RowW1 β₁ ≤ su3RowW1 β₂ := by
  have h2pos : 0 < β₂ := lt_of_lt_of_le h1 h12
  have hZ1_1 : 0 < su3W1Z1 β₁ := lt_of_lt_of_le zero_lt_one (su3W1Z1_ge_one (h12.trans h2))
  have hZ1_2 : 0 < su3W1Z1 β₂ := lt_of_lt_of_le zero_lt_one (su3W1Z1_ge_one h2)
  have hr_mono : β₁ / su3W1Z1 β₁ ≤ β₂ / su3W1Z1 β₂ := by
    rw [div_le_div_iff₀ hZ1_1 hZ1_2]
    unfold su3W1Z1
    have hfac : β₂ * (1 + (1 / 2 - β₁ / 6) * (2 * β₁ ^ 2)) - β₁ * (1 + (1 / 2 - β₂ / 6) * (2 * β₂ ^ 2)) =
        (β₂ - β₁) * ((1 - β₁ * β₂) + (1 / 3 : ℝ) * β₁ * β₂ * (β₁ + β₂)) := by ring
    have h1b : β₁ * β₂ ≤ 1 := by nlinarith
    have hnn : 0 ≤ (β₂ - β₁) * ((1 - β₁ * β₂) + (1 / 3 : ℝ) * β₁ * β₂ * (β₁ + β₂)) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hr1_nn : 0 ≤ β₁ / su3W1Z1 β₁ := div_nonneg h1.le hZ1_1.le
  have hr2_nn : 0 ≤ β₂ / su3W1Z1 β₂ := div_nonneg h2pos.le hZ1_2.le
  have hr_sq : (β₁ / su3W1Z1 β₁) ^ 2 ≤ (β₂ / su3W1Z1 β₂) ^ 2 := pow_le_pow_left₀ hr1_nn hr_mono 2
  have hc4_le : c4High (12 * β₁) ≤ c4High (12 * β₂) := c4High_mono (by positivity) (by linarith)
  have hc4_1 : 0 ≤ c4High (12 * β₁) := le_trans (by norm_num) (c4High_ge_twentyfourth (by positivity))
  have hc4_2 : 0 ≤ c4High (12 * β₂) := hc4_1.trans hc4_le
  have hDsq_mono : su3W1Dsq β₁ ≤ su3W1Dsq β₂ := by
    have hrew (β : ℝ) : su3W1Dsq β =
        (2 + (10 / 3 : ℝ) * β + 192 * c4High (12 * β) * β ^ 2) * (β / su3W1Z1 β) ^ 2 := by
      unfold su3W1Dsq; rw [su3W1Z2_sub_eq]; rw [div_pow]; ring
    rw [hrew β₁, hrew β₂]
    refine mul_le_mul ?_ hr_sq (sq_nonneg _) (by positivity)
    have hq : c4High (12 * β₁) * β₁ ^ 2 ≤ c4High (12 * β₂) * β₂ ^ 2 :=
      mul_le_mul hc4_le (pow_le_pow_left₀ h1.le h12 2) (sq_nonneg _) hc4_2
    linarith
  have hSZ_mono : (2 * β₁ ^ 2) * su3W1Z2 β₁ / (su3W1Z1 β₁) ^ 2 ≤
      (2 * β₂ ^ 2) * su3W1Z2 β₂ / (su3W1Z1 β₂) ^ 2 := by
    have hrew (β : ℝ) : (2 * β ^ 2) * su3W1Z2 β / (su3W1Z1 β) ^ 2 =
        (2 + 8 * β ^ 2 + (16 / 3 : ℝ) * β ^ 3 + 384 * c4High (12 * β) * β ^ 4) * (β / su3W1Z1 β) ^ 2 := by
      unfold su3W1Z2; rw [div_pow]; ring
    rw [hrew β₁, hrew β₂]
    refine mul_le_mul ?_ hr_sq (sq_nonneg _) (by positivity)
    have hp2 : β₁ ^ 2 ≤ β₂ ^ 2 := pow_le_pow_left₀ h1.le h12 2
    have hp3 : β₁ ^ 3 ≤ β₂ ^ 3 := pow_le_pow_left₀ h1.le h12 3
    have hp4 : β₁ ^ 4 ≤ β₂ ^ 4 := pow_le_pow_left₀ h1.le h12 4
    have hq : c4High (12 * β₁) * β₁ ^ 4 ≤ c4High (12 * β₂) * β₂ ^ 4 :=
      mul_le_mul hc4_le hp4 (pow_nonneg h1.le 4) hc4_2
    linarith
  unfold su3RowW1
  rw [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2pos)]
  refine add_le_add ?_ ?_
  · refine mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by
      linarith [Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hDsq_mono (by norm_num : (0 : ℝ) ≤ 11 / 324))]))
      (Real.sqrt_nonneg _) (by positivity)
  · refine mul_le_mul (by linarith) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (by positivity)
    have hrew2 (β : ℝ) : (11 / 6 : ℝ) * (2 * β ^ 2) * (1 + su3W1Dsq β) * su3W1Z2 β / (su3W1Z1 β) ^ 2 =
        (11 / 6 : ℝ) * ((1 + su3W1Dsq β) * ((2 * β ^ 2) * su3W1Z2 β / (su3W1Z1 β) ^ 2)) := by ring
    rw [hrew2 β₁, hrew2 β₂]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [hDsq_mono]) hSZ_mono
      (div_nonneg (mul_nonneg (by positivity) (su3W1Z2_pos h1).le) (sq_nonneg _))
      (by linarith [su3W1Dsq_nonneg h2pos])) (by norm_num)

/-- **Exact Rational Certificate (`β = 77 / 200 = 0.385`):**
`su3RowW1 (77 / 200) < 1`, proved via `Real.exp_bound` (`n = 8`) at `x = 77 / 100`
(`exp(12 * 77 / 200) = exp(77 / 100)^6`), certifying `Term1 ≤ 531 / 1000` and `Term2 ≤ 117 / 250`
(`sum ≤ 999 / 1000 < 1`)! -/
theorem su3RowW1_at_0385_lt_one : su3RowW1 (77 / 200) < 1 := by
  let β : ℝ := 77 / 200
  have hβ : (0 : ℝ) < β := by dsimp [β]; norm_num
  have he1_hi : Real.exp (77 / 100 : ℝ) ≤ 10799 / 5000 := by
    have h := Real.exp_bound (x := (77 / 100 : ℝ)) (n := 8)
      (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, zero_add] at h
    have hab := (abs_le.mp h).2
    norm_num at hab ⊢; linarith
  have he12_hi : Real.exp (12 * β) ≤ (10799 / 5000 : ℝ) ^ 6 := by
    have hsplit : 12 * β = (6 : ℕ) * (77 / 100 : ℝ) := by dsimp [β]; norm_num
    rw [hsplit, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he1_hi 6
  have hc4_hi : c4High (12 * β) ≤ 151 / 1000 := by
    unfold c4High; rw [div_le_iff₀ (by positivity)]
    dsimp [β] at he12_hi ⊢; norm_num at he12_hi ⊢; linarith
  have hZ1_val : su3W1Z1 β = 1 + (1 / 2 - β / 6) * (2 * β ^ 2) := rfl
  have hZ1_pos : 0 < su3W1Z1 β := by rw [hZ1_val]; dsimp [β]; norm_num
  have hZ2_hi : su3W1Z2 β ≤ 1 + (2 + (4 / 3 : ℝ) * β) * (2 * β ^ 2) + 48 * (151 / 1000 : ℝ) * (2 * β ^ 2) ^ 2 := by
    unfold su3W1Z2; nlinarith [hc4_hi, sq_nonneg (2 * β ^ 2)]
  have hDsq_hi : su3W1Dsq β ≤
      ((1 + (5 / 3 : ℝ) * β) * (2 * β ^ 2) + 48 * (151 / 1000 : ℝ) * (2 * β ^ 2) ^ 2) / (su3W1Z1 β) ^ 2 := by
    unfold su3W1Dsq; rw [su3W1Z2_sub_eq]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [hc4_hi, sq_nonneg (2 * β ^ 2)]
  have hr0 : Real.sqrt ((11 / 324 : ℝ) * su3W1Dsq β) ≤ 87 / 500 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have hnum : (11 / 324 : ℝ) * (((1 + (5 / 3 : ℝ) * β) * (2 * β ^ 2) +
        48 * (151 / 1000 : ℝ) * (2 * β ^ 2) ^ 2) / (su3W1Z1 β) ^ 2) ≤ (87 / 500 : ℝ) ^ 2 := by
      rw [hZ1_val]; dsimp [β]; norm_num
    linarith [mul_le_mul_of_nonneg_left hDsq_hi (by norm_num : (0 : ℝ) ≤ 11 / 324)]
  have hT1 : (7 / 4 : ℝ) * β * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * su3W1Dsq β)) ≤ 531 / 1000 := by
    have hsq : Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * su3W1Dsq β)) ≤ (531 / 1000 : ℝ) / ((7 / 4 : ℝ) * β) := by
      refine Real.sqrt_le_iff.mpr ⟨by dsimp [β]; norm_num, ?_⟩
      have hnum : (4 / 9 : ℝ) + 87 / 500 ≤ ((531 / 1000 : ℝ) / ((7 / 4 : ℝ) * β)) ^ 2 := by dsimp [β]; norm_num
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (7 / 4 : ℝ) * β)
    rwa [mul_div_cancel₀ _ (by positivity)] at hmul
  have hT2 : (7 / 8 : ℝ) * β * Real.sqrt ((11 / 6 : ℝ) * (2 * β ^ 2) * (1 + su3W1Dsq β) *
      su3W1Z2 β / (su3W1Z1 β) ^ 2) ≤ 117 / 250 := by
    have hsq : Real.sqrt ((11 / 6 : ℝ) * (2 * β ^ 2) * (1 + su3W1Dsq β) *
        su3W1Z2 β / (su3W1Z1 β) ^ 2) ≤ (117 / 250 : ℝ) / ((7 / 8 : ℝ) * β) := by
      refine Real.sqrt_le_iff.mpr ⟨by dsimp [β]; norm_num, ?_⟩
      set Dhi : ℝ := ((1 + (5 / 3 : ℝ) * β) * (2 * β ^ 2) + 48 * (151 / 1000 : ℝ) * (2 * β ^ 2) ^ 2) / (su3W1Z1 β) ^ 2
      set Zhi : ℝ := 1 + (2 + (4 / 3 : ℝ) * β) * (2 * β ^ 2) + 48 * (151 / 1000 : ℝ) * (2 * β ^ 2) ^ 2
      have hprod : (1 + su3W1Dsq β) * su3W1Z2 β ≤ (1 + Dhi) * Zhi :=
        mul_le_mul (by linarith) hZ2_hi (su3W1Z2_pos hβ).le (by dsimp [Dhi]; positivity)
      have hbound : (11 / 6 : ℝ) * (2 * β ^ 2) * (1 + su3W1Dsq β) * su3W1Z2 β / (su3W1Z1 β) ^ 2 ≤
          (11 / 6 : ℝ) * (2 * β ^ 2) * ((1 + Dhi) * Zhi) / (su3W1Z1 β) ^ 2 := by
        rw [mul_assoc ((11 / 6 : ℝ) * (2 * β ^ 2))]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by positivity)) (sq_nonneg _)
      have hnum : (11 / 6 : ℝ) * (2 * β ^ 2) * ((1 + Dhi) * Zhi) / (su3W1Z1 β) ^ 2 ≤
          ((117 / 250 : ℝ) / ((7 / 8 : ℝ) * β)) ^ 2 := by
        dsimp only [Dhi, Zhi]; rw [hZ1_val]; dsimp [β]; norm_num
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (7 / 8 : ℝ) * β)
    rwa [mul_div_cancel₀ _ (by positivity)] at hmul
  change su3RowW1 β < 1
  unfold su3RowW1; rw [if_neg (not_le.mpr hβ)]
  linarith

theorem su3RowW1_lt_one_of_le_0385 {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 77 / 200) :
    su3RowW1 β < 1 :=
  (su3RowW1_mono hβ hβmax (by norm_num)).trans_lt su3RowW1_at_0385_lt_one

/-- Helper: partition-function bounds `Z₁ ≥ z1(s)` and `Z₂ ≤ z2(s)` for any field matrix `M` with
`‖M‖_F ≤ 6 √3` and `∀ v, (β/3) Re Tr(v M) ≤ 6 β`. -/
private lemma su3_w1_Z1_Z2_bounds {β : ℝ} (hβ : 0 < β) (M : M3)
    (hM_norm : ‖M‖ ≤ 6 * Real.sqrt 3)
    (hhi : ∀ v : G3, (β / 3) * (su3Mat v * M).trace.re ≤ 6 * β) :
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    let s : ℝ := (1 / 6 : ℝ) * (β / 3) ^ 2 * ‖M‖ ^ 2
    1 + (1 / 2 - β / 6) * s ≤ (∫ v : G3, Real.exp (h v) ∂su3Haar) ∧
    (∫ v : G3, Real.exp (2 * h v) ∂su3Haar) ≤
      1 + (2 + (4 / 3 : ℝ) * β) * s + 48 * c4High (12 * β) * s ^ 2 := by
  intro h s
  have ch : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have hh1 : ∫ v : G3, h v ∂su3Haar = 0 := by
    dsimp only [h]; rw [integral_const_mul, su3_haar_re_trace_zero, mul_zero]
  have hh2 : ∫ v : G3, (h v) ^ 2 ∂su3Haar = s := by
    have hpt (v : G3) : (h v) ^ 2 = (β / 3) ^ 2 * ((su3Mat v * M).trace.re) ^ 2 := by dsimp [h]; ring
    simp_rw [hpt]; rw [integral_const_mul, su3_haar_re_trace_sq]; dsimp [s]; ring
  have hh3_abs : |∫ v : G3, (h v) ^ 3 ∂su3Haar| ≤ β * s := by
    have hpt (v : G3) : (h v) ^ 3 = (β / 3) ^ 3 * (((su3Mat v * M).trace.re) ^ 2 * (su3Mat v * M).trace.re) := by
      dsimp [h]; ring
    simp_rw [hpt]; rw [integral_const_mul, abs_mul, abs_of_pos (by positivity : 0 < (β / 3) ^ 3)]
    have hcub := su3_haar_re_trace_sq_mul_re_trace_abs_le M M
    calc (β / 3) ^ 3 * |∫ v, ((su3Mat v * M).trace.re) ^ 2 * (su3Mat v * M).trace.re ∂su3Haar|
        ≤ (β / 3) ^ 3 * ((1 / (12 * Real.sqrt 3)) * ‖M‖ ^ 2 * ‖M‖) :=
              mul_le_mul_of_nonneg_left hcub (by positivity)
      _ ≤ (β / 3) ^ 3 * ((1 / (12 * Real.sqrt 3)) * ‖M‖ ^ 2 * (6 * Real.sqrt 3)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_norm (by positivity)) (by positivity)
      _ = β * s := by
              have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
              dsimp only [s]; field_simp [hs3]; ring
  have hh4_le : ∫ v : G3, (h v) ^ 4 ∂su3Haar ≤ 3 * s ^ 2 := by
    have hpt (v : G3) : (h v) ^ 4 = (β / 3) ^ 4 * (((su3Mat v * M).trace.re) ^ 2 * ((su3Mat v * M).trace.re) ^ 2) := by
      dsimp [h]; ring
    simp_rw [hpt]; rw [integral_const_mul]
    have hq := su3_haar_re_trace_sq_mul_re_trace_sq_sharp M M
    rw [← w1_frob_norm_sq_eq M] at hq
    have hq' : ∫ v : G3, ((su3Mat v * M).trace.re) ^ 2 * ((su3Mat v * M).trace.re) ^ 2 ∂su3Haar ≤ (1 / 12 : ℝ) * ‖M‖ ^ 4 := by
      linarith
    calc (β / 3) ^ 4 * ∫ v, ((su3Mat v * M).trace.re) ^ 2 * ((su3Mat v * M).trace.re) ^ 2 ∂su3Haar
        ≤ (β / 3) ^ 4 * ((1 / 12 : ℝ) * ‖M‖ ^ 4) := mul_le_mul_of_nonneg_left hq' (by positivity)
      _ = 3 * s ^ 2 := by dsimp [s]; ring
  constructor
  · have hmono : ∫ v, (1 + h v + (h v) ^ 2 / 2 + (h v) ^ 3 / 6) ∂su3Haar ≤ ∫ v, Real.exp (h v) ∂su3Haar :=
      integral_mono (w1_cont_int (((continuous_const.add ch).add ((ch.pow 2).div_const 2)).add ((ch.pow 3).div_const 6)))
        (w1_cont_int (Real.continuous_exp.comp ch)) fun v => exp_ge_cubic_all (h v)
    rw [w1_int_add (f := fun v => (1 + h v) + (h v) ^ 2 / 2) (g := fun v => (h v) ^ 3 / 6)
          ((continuous_const.add ch).add ((ch.pow 2).div_const 2)) ((ch.pow 3).div_const 6),
        w1_int_add (f := fun v => 1 + h v) (g := fun v => (h v) ^ 2 / 2)
          (continuous_const.add ch) ((ch.pow 2).div_const 2),
        w1_int_add (f := fun _ => (1 : ℝ)) (g := h) continuous_const ch,
        integral_const, probReal_univ, one_smul, hh1, integral_div, hh2, integral_div] at hmono
    have hlo : -(β * s) ≤ ∫ v, (h v) ^ 3 ∂su3Haar := (abs_le.mp hh3_abs).1
    linarith
  · have hmono : ∫ v, Real.exp (2 * h v) ∂su3Haar ≤
        ∫ v, (1 + 2 * h v + (2 * h v) ^ 2 / 2 + (2 * h v) ^ 3 / 6 + c4High (12 * β) * (2 * h v) ^ 4) ∂su3Haar :=
      integral_mono (w1_cont_int (Real.continuous_exp.comp (continuous_const.mul ch)))
        (w1_cont_int ((((continuous_const.add (continuous_const.mul ch)).add (((continuous_const.mul ch).pow 2).div_const 2)).add
          (((continuous_const.mul ch).pow 3).div_const 6)).add (continuous_const.mul ((continuous_const.mul ch).pow 4))))
        fun v => exp_le_quart_upper (b := 12 * β) (by positivity) (by dsimp only [h]; linarith [hhi v])
    have hpt (v : G3) :
        1 + 2 * h v + (2 * h v) ^ 2 / 2 + (2 * h v) ^ 3 / 6 + c4High (12 * β) * (2 * h v) ^ 4 =
        (((1 + 2 * h v) + 2 * (h v) ^ 2) + (4 / 3 : ℝ) * (h v) ^ 3) + (16 * c4High (12 * β)) * (h v) ^ 4 := by ring
    simp_rw [hpt] at hmono
    rw [w1_int_add (f := fun v => ((1 + 2 * h v) + 2 * (h v) ^ 2) + (4 / 3 : ℝ) * (h v) ^ 3)
          (g := fun v => (16 * c4High (12 * β)) * (h v) ^ 4)
          (((continuous_const.add (continuous_const.mul ch)).add (continuous_const.mul (ch.pow 2))).add (continuous_const.mul (ch.pow 3)))
          (continuous_const.mul (ch.pow 4)),
        w1_int_add (f := fun v => (1 + 2 * h v) + 2 * (h v) ^ 2) (g := fun v => (4 / 3 : ℝ) * (h v) ^ 3)
          ((continuous_const.add (continuous_const.mul ch)).add (continuous_const.mul (ch.pow 2)))
          (continuous_const.mul (ch.pow 3)),
        w1_int_add (f := fun v => 1 + 2 * h v) (g := fun v => 2 * (h v) ^ 2)
          (continuous_const.add (continuous_const.mul ch)) (continuous_const.mul (ch.pow 2)),
        w1_int_add (f := fun _ => (1 : ℝ)) (g := fun v => 2 * h v)
          continuous_const (continuous_const.mul ch),
        integral_const, probReal_univ, one_smul, integral_const_mul, hh1, mul_zero,
        integral_const_mul, hh2, integral_const_mul, integral_const_mul] at hmono
    have hhi3 : ∫ v, (h v) ^ 3 ∂su3Haar ≤ β * s := (abs_le.mp hh3_abs).2
    have hc4_nn : 0 ≤ c4High (12 * β) := le_trans (by norm_num) (c4High_ge_twentyfourth (by positivity))
    nlinarith

set_option maxHeartbeats 1200000 in
/-- **THEOREM 4A (UNIFIED SINGLE-SLOT FROBENIUS-`W₁` BOUND — COVERS BOTH INTERIOR `w = 1` AND END-SLICE `w = 1 / 2`):**
For EVERY `0 < β ≤ 1`, EVERY 5 nonnegative background weights `c5 : Fin 5 → ℝ`, EVERY slot weight `w ≥ 0`
with `(∑ r, c5 r) + w ≤ 6`, EVERY 5 background staples `S5 : Fin 5 → G3`, EVERY pair `W₁, W₂ ∈ SU(3)`,
and EVERY `L`-Frobenius-Lipschitz `f : G3 → ℝ` (`L ≥ 0`):
  `|∫ f ∂ν(M₀ + w W₂) - ∫ f ∂ν(M₀ + w W₁)| ≤ L * w * (su3RowW1 β / 14) * ‖su3Mat W₂ - su3Mat W₁‖`! -/
theorem su3_single_slot_w1_bound {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (c5 : Fin 5 → ℝ) (hc5_nn : ∀ r, 0 ≤ c5 r) (w : ℝ) (hw_nn : 0 ≤ w)
    (hsum_le : (∑ r : Fin 5, c5 r) + w ≤ 6)
    (S5 : Fin 5 → G3) (W₁ W₂ : G3) {L : ℝ} (hL : 0 ≤ L)
    {f : G3 → ℝ} (hLip : ∀ u v : G3, |f u - f v| ≤ L * ‖su3Mat u - su3Mat v‖) :
    let M₀ : M3 := ∑ r : Fin 5, c5 r • su3Mat (S5 r)
    let h₁ : G3 → ℝ := fun v => (β / 3) * (su3Mat v * (M₀ + w • su3Mat W₁)).trace.re
    let h₂ : G3 → ℝ := fun v => (β / 3) * (su3Mat v * (M₀ + w • su3Mat W₂)).trace.re
    |(∫ v, f v ∂su3Haar.tilted h₂) - (∫ v, f v ∂su3Haar.tilted h₁)| ≤
      L * w * (su3RowW1 β / 14) * ‖su3Mat W₂ - su3Mat W₁‖ := by
  intro M₀ h₁ h₂
  have cf : Continuous f := frob_lip_continuous hLip
  let A : M3 := w • (su3Mat W₂ - su3Mat W₁)
  let M_t : ℝ → M3 := fun t => M₀ + w • ((1 - t) • su3Mat W₁ + t • su3Mat W₂)
  let ht : ℝ → G3 → ℝ := fun t v => (β / 3) * (su3Mat v * M_t t).trace.re
  let Δ : G3 → ℝ := fun v => (β / 3) * (su3Mat v * A).trace.re
  have hht_eq (t : ℝ) (v : G3) : ht t v = h₁ v + t * Δ v := by
    dsimp only [ht, h₁, Δ, M_t, A]
    have hmat : M₀ + w • ((1 - t) • su3Mat W₁ + t • su3Mat W₂) =
        (M₀ + w • su3Mat W₁) + t • (w • (su3Mat W₂ - su3Mat W₁)) := by
      ext i j; simp [Complex.real_smul]; ring
    rw [hmat, Matrix.mul_add, Matrix.trace_add, Complex.add_re, mul_smul_comm, w1_real_smul_trace_re]; ring
  have ch1 : Continuous h₁ :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have cΔ : Continuous Δ :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have cht (t : ℝ) : Continuous (ht t) := by
    have heq : ht t = fun v => h₁ v + t * Δ v := funext (hht_eq t)
    rw [heq]; exact ch1.add (continuous_const.mul cΔ)
  let Z : ℝ → ℝ := fun t => ∫ v, Real.exp (ht t v) ∂su3Haar
  let N : ℝ → ℝ := fun t => ∫ v, Real.exp (ht t v) * f v ∂su3Haar
  let I : ℝ → ℝ := fun t => N t / Z t
  have hZpos (t : ℝ) : 0 < Z t := w1_integral_exp_pos (cht t)
  have hI_eq (t : ℝ) : I t = ∫ v, f v ∂su3Haar.tilted (ht t) := (w1_integral_tilted_eq (cht t)).symm
  have hI0 : I 0 = ∫ v, f v ∂su3Haar.tilted h₁ := by
    rw [hI_eq 0]; congr 1; congr 1; funext v; rw [hht_eq, zero_mul, add_zero]
  have hI1 : I 1 = ∫ v, f v ∂su3Haar.tilted h₂ := by
    rw [hI_eq 1]; congr 1; congr 1; funext v
    dsimp only [ht, h₂, M_t]; simp
  obtain ⟨v₁, _, hv₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty ch1.abs.continuousOn
  obtain ⟨v₂, _, hv₂⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cΔ.abs.continuousOn
  obtain ⟨v₃, _, hv₃⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cf.abs.continuousOn
  let Mh1 : ℝ := |h₁ v₁|; let MΔ : ℝ := |Δ v₂|; let Mf : ℝ := |f v₃|
  have hZ_deriv (t : ℝ) : HasDerivAt Z (∫ v, Real.exp (ht t v) * Δ v ∂su3Haar) t := by
    let B : ℝ := Real.exp (Mh1 + (|t| + 1) * MΔ) * MΔ
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s v => Real.exp (ht s v))
      (F' := fun s v => Real.exp (ht s v) * Δ v)
      (Metric.ball_mem_nhds t zero_lt_one)
      (Filter.Eventually.of_forall fun s =>
        (show Continuous fun v => Real.exp (ht s v) from Real.continuous_exp.comp (cht s)).aestronglyMeasurable)
      (w1_cont_int (show Continuous fun v => Real.exp (ht t v) from Real.continuous_exp.comp (cht t)))
      (show Continuous fun v => Real.exp (ht t v) * Δ v from (Real.continuous_exp.comp (cht t)).mul cΔ).aestronglyMeasurable
      (ae_of_all su3Haar fun v s hs => ?_) (integrable_const B)
      (ae_of_all su3Haar fun v s _ => ?_)).2
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hs_le : |s| ≤ |t| + 1 := by rw [Metric.mem_ball, Real.dist_eq] at hs; linarith [abs_sub_abs_le_abs_sub s t]
      have hht_le : ht s v ≤ Mh1 + (|t| + 1) * MΔ := by
        rw [hht_eq]
        have h1 : h₁ v ≤ Mh1 := (le_abs_self _).trans (hv₁ (Set.mem_univ v))
        have h2 : s * Δ v ≤ (|t| + 1) * MΔ :=
          (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hs_le (hv₂ (Set.mem_univ v)) (abs_nonneg _) (by positivity))
        linarith
      exact mul_le_mul (Real.exp_le_exp.mpr hht_le) (hv₂ (Set.mem_univ v)) (abs_nonneg _) (Real.exp_pos _).le
    · have hlin : HasDerivAt (fun u : ℝ => ht u v) (Δ v) s := by
        have hrew : (fun u : ℝ => ht u v) = fun u => h₁ v + u * Δ v := funext fun u => hht_eq u v
        rw [hrew]; simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (Δ v)).const_add (h₁ v)
      exact hlin.exp
  have hN_deriv (t : ℝ) : HasDerivAt N (∫ v, Real.exp (ht t v) * (f v * Δ v) ∂su3Haar) t := by
    let B : ℝ := Real.exp (Mh1 + (|t| + 1) * MΔ) * (Mf * MΔ)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s v => Real.exp (ht s v) * f v)
      (F' := fun s v => Real.exp (ht s v) * (f v * Δ v))
      (Metric.ball_mem_nhds t zero_lt_one)
      (Filter.Eventually.of_forall fun s =>
        (show Continuous fun v => Real.exp (ht s v) * f v from (Real.continuous_exp.comp (cht s)).mul cf).aestronglyMeasurable)
      (w1_cont_int (show Continuous fun v => Real.exp (ht t v) * f v from (Real.continuous_exp.comp (cht t)).mul cf))
      (show Continuous fun v => Real.exp (ht t v) * (f v * Δ v) from (Real.continuous_exp.comp (cht t)).mul (cf.mul cΔ)).aestronglyMeasurable
      (ae_of_all su3Haar fun v s hs => ?_) (integrable_const B)
      (ae_of_all su3Haar fun v s _ => ?_)).2
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hs_le : |s| ≤ |t| + 1 := by rw [Metric.mem_ball, Real.dist_eq] at hs; linarith [abs_sub_abs_le_abs_sub s t]
      have hht_le : ht s v ≤ Mh1 + (|t| + 1) * MΔ := by
        rw [hht_eq]
        have h1 : h₁ v ≤ Mh1 := (le_abs_self _).trans (hv₁ (Set.mem_univ v))
        have h2 : s * Δ v ≤ (|t| + 1) * MΔ :=
          (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hs_le (hv₂ (Set.mem_univ v)) (abs_nonneg _) (by positivity))
        linarith
      exact mul_le_mul (Real.exp_le_exp.mpr hht_le)
        (mul_le_mul (hv₃ (Set.mem_univ v)) (hv₂ (Set.mem_univ v)) (abs_nonneg _) (abs_nonneg _))
        (by positivity) (Real.exp_pos _).le
    · have hlin : HasDerivAt (fun u : ℝ => ht u v) (Δ v) s := by
        have hrew : (fun u : ℝ => ht u v) = fun u => h₁ v + u * Δ v := funext fun u => hht_eq u v
        rw [hrew]; simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (Δ v)).const_add (h₁ v)
      exact (hlin.exp.mul_const (f v)).congr_deriv (by ring)
  let I' : ℝ → ℝ := fun t =>
    (∫ v, f v * Δ v ∂su3Haar.tilted (ht t)) -
      (∫ v, f v ∂su3Haar.tilted (ht t)) * (∫ v, Δ v ∂su3Haar.tilted (ht t))
  have hI_deriv (t : ℝ) : HasDerivAt I (I' t) t := by
    have hq := (hN_deriv t).div (hZ_deriv t) (hZpos t).ne'
    refine hq.congr_deriv ?_
    dsimp only [I']
    rw [w1_integral_tilted_eq (cht t), w1_integral_tilted_eq (cht t), w1_integral_tilted_eq (cht t)]
    dsimp only [N, Z]
    field_simp [(hZpos t).ne']
  -- Bound `|I' t| ≤ L * w * (su3RowW1 β / 14) * ‖su3Mat W₂ - su3Mat W₁‖` for every `t ∈ [0, 1]`!
  let C : ℝ := L * w * (su3RowW1 β / 14) * ‖su3Mat W₂ - su3Mat W₁‖
  have hI'_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖I' t‖ ≤ C := by
    intro t ht_mem
    rw [Real.norm_eq_abs]
    have ht0 : 0 ≤ t := ht_mem.1
    have ht1 : t ≤ 1 := ht_mem.2
    have hMt_norm : ‖M_t t‖ ≤ 6 * Real.sqrt 3 := by
      have hM0 : ‖M₀‖ ≤ (∑ r : Fin 5, c5 r) * Real.sqrt 3 := by
        dsimp only [M₀]
        calc ‖∑ r : Fin 5, c5 r • su3Mat (S5 r)‖
            ≤ ∑ r : Fin 5, ‖c5 r • su3Mat (S5 r)‖ := norm_sum_le _ _
          _ = ∑ r : Fin 5, c5 r * Real.sqrt 3 := Finset.sum_congr rfl fun r _ => by
                rw [norm_smul, Real.norm_of_nonneg (hc5_nn r), w1_su3Mat_norm]
          _ = (∑ r : Fin 5, c5 r) * Real.sqrt 3 := (Finset.sum_mul ..).symm
      have hslot : ‖w • ((1 - t) • su3Mat W₁ + t • su3Mat W₂)‖ ≤ w * Real.sqrt 3 := by
        rw [norm_smul, Real.norm_of_nonneg hw_nn]
        have hconv : ‖(1 - t) • su3Mat W₁ + t • su3Mat W₂‖ ≤ Real.sqrt 3 := by
          calc ‖(1 - t) • su3Mat W₁ + t • su3Mat W₂‖
              ≤ ‖(1 - t) • su3Mat W₁‖ + ‖t • su3Mat W₂‖ := norm_add_le _ _
            _ = (1 - t) * Real.sqrt 3 + t * Real.sqrt 3 := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0,
                    w1_su3Mat_norm, w1_su3Mat_norm]
            _ = Real.sqrt 3 := by ring
        exact mul_le_mul_of_nonneg_left hconv hw_nn
      calc ‖M_t t‖ ≤ ‖M₀‖ + ‖w • ((1 - t) • su3Mat W₁ + t • su3Mat W₂)‖ := norm_add_le _ _
        _ ≤ ((∑ r : Fin 5, c5 r) + w) * Real.sqrt 3 := by linarith
        _ ≤ 6 * Real.sqrt 3 := mul_le_mul_of_nonneg_right hsum_le (Real.sqrt_nonneg 3)
    have hhi_t (v : G3) : ht t v ≤ 6 * β := by
      have htr_le (g : G3) : (su3Mat v * su3Mat g).trace.re ≤ 3 := by
        have h1 := w1_frob_trace_sq_le (su3Mat (v * g))
        rw [w1_su3Mat_norm, Real.sq_sqrt (by norm_num)] at h1
        have h2 := Complex.abs_re_le_norm (su3Mat (v * g)).trace
        have h3 : ‖(su3Mat (v * g)).trace‖ ≤ 3 := by nlinarith [norm_nonneg (su3Mat (v * g)).trace]
        exact (le_abs_self _).trans (h2.trans h3)
      dsimp only [ht, M_t, M₀]
      rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum,
        mul_smul_comm, w1_real_smul_trace_re, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
        mul_smul_comm, mul_smul_comm, w1_real_smul_trace_re, w1_real_smul_trace_re]
      have hs5 : (∑ r : Fin 5, (su3Mat v * (c5 r • su3Mat (S5 r))).trace.re) ≤ (∑ r : Fin 5, c5 r) * 3 := by
        calc (∑ r : Fin 5, (su3Mat v * (c5 r • su3Mat (S5 r))).trace.re)
            = ∑ r : Fin 5, c5 r * (su3Mat v * su3Mat (S5 r)).trace.re :=
                Finset.sum_congr rfl fun r _ => by rw [mul_smul_comm, w1_real_smul_trace_re]
          _ ≤ ∑ r : Fin 5, c5 r * 3 := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (htr_le _) (hc5_nn r)
          _ = (∑ r : Fin 5, c5 r) * 3 := (Finset.sum_mul ..).symm
      have hslot : w * ((1 - t) * (su3Mat v * su3Mat W₁).trace.re + t * (su3Mat v * su3Mat W₂).trace.re) ≤ w * 3 := by
        refine mul_le_mul_of_nonneg_left ?_ hw_nn
        have h1 := mul_le_mul_of_nonneg_left (htr_le W₁) (show 0 ≤ 1 - t by linarith)
        have h2 := mul_le_mul_of_nonneg_left (htr_le W₂) ht0
        linarith
      nlinarith
    have hcov := su3_w1_cov_bound hβ A (M_t t) hL hLip
    set Z1t : ℝ := ∫ v, Real.exp (ht t v) ∂su3Haar
    set Z2t : ℝ := ∫ v, Real.exp (2 * ht t v) ∂su3Haar
    set dsq_t : ℝ := (Z2t - 2 * Z1t + 1) / Z1t ^ 2
    set sM : ℝ := (1 / 6 : ℝ) * (β / 3) ^ 2 * ‖M_t t‖ ^ 2
    set sMax : ℝ := 2 * β ^ 2
    have hsM_nn : 0 ≤ sM := by dsimp [sM]; positivity
    have hsM_le : sM ≤ sMax := by
      have hsq : ‖M_t t‖ ^ 2 ≤ (6 * Real.sqrt 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hMt_norm 2
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
      dsimp only [sM, sMax]; nlinarith [sq_nonneg β]
    obtain ⟨hZ1_lo, hZ2_hi⟩ := su3_w1_Z1_Z2_bounds hβ (M_t t) hMt_norm hhi_t
    set z1s : ℝ := 1 + (1 / 2 - β / 6) * sM
    set z2s : ℝ := 1 + (2 + (4 / 3 : ℝ) * β) * sM + 48 * c4High (12 * β) * sM ^ 2
    have hz1s_ge1 : 1 ≤ z1s := by dsimp [z1s]; nlinarith
    have hZ1t_pos : 0 < Z1t := lt_of_lt_of_le zero_lt_one (hz1s_ge1.trans hZ1_lo)
    have hZ2t_pos : 0 < Z2t := w1_integral_exp_pos (continuous_const.mul (cht t))
    have hc4_nn : 0 ≤ c4High (12 * β) := le_trans (by norm_num) (c4High_ge_twentyfourth (by positivity))
    -- Monotonicity in `sM ∈ [0, 2 β²]` for BOTH `dsq` and `s * z2 / z1²` (pure `nlinarith`, zero calculus!)
    have hdsq_le : dsq_t ≤ su3W1Dsq β := by
      have hnum_le : Z2t - 2 * Z1t + 1 ≤ z2s - 2 * z1s + 1 := by linarith
      have hstep1 : dsq_t ≤ (z2s - 2 * z1s + 1) / z1s ^ 2 := by
        dsimp only [dsq_t]
        calc (Z2t - 2 * Z1t + 1) / Z1t ^ 2
            ≤ (z2s - 2 * z1s + 1) / Z1t ^ 2 := div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
          _ ≤ (z2s - 2 * z1s + 1) / z1s ^ 2 := div_le_div_of_nonneg_left
                (by dsimp [z1s, z2s]; nlinarith) (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hz1s_ge1))
                (pow_le_pow_left₀ (by linarith) hZ1_lo 2)
      have hstep2 : (z2s - 2 * z1s + 1) / z1s ^ 2 ≤ su3W1Dsq β := by
        unfold su3W1Dsq
        have hZ1max_pos : 0 < su3W1Z1 β := lt_of_lt_of_le zero_lt_one (su3W1Z1_ge_one hβ1)
        rw [div_le_div_iff₀ (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hz1s_ge1)) (sq_pos_of_pos hZ1max_pos)]
        have ha : (0 : ℝ) < 1 / 2 - β / 6 := by linarith
        have hsMax_nn : 0 ≤ sMax := by dsimp [sMax]; positivity
        have h1_aa : 0 ≤ 1 - (1 / 2 - β / 6) ^ 2 * sM * sMax := by
          have h1 : (1 / 2 - β / 6) ^ 2 ≤ 1 / 4 := by nlinarith
          have h2 : sM * sMax ≤ sMax ^ 2 := by nlinarith
          have h3 : sMax ^ 2 ≤ 4 := by
            dsimp only [sMax]
            have : β ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg β]
          have h4 : (1 / 2 - β / 6) ^ 2 * (sM * sMax) ≤ (1 / 4 : ℝ) * 4 :=
            mul_le_mul h1 (h2.trans h3) (mul_nonneg hsM_nn hsMax_nn) (by norm_num)
          linarith
        have hfact : (su3W1Z2 β - 2 * su3W1Z1 β + 1) * z1s ^ 2 - (z2s - 2 * z1s + 1) * (su3W1Z1 β) ^ 2 =
            (sMax - sM) * ((1 + (5 / 3 : ℝ) * β) * (1 - (1 / 2 - β / 6) ^ 2 * sM * sMax) +
              48 * c4High (12 * β) * (sMax + sM + 2 * (1 / 2 - β / 6) * sM * sMax)) := by
          unfold su3W1Z1 su3W1Z2; dsimp only [z1s, z2s, sMax]; ring
        have hnn : 0 ≤ (sMax - sM) * ((1 + (5 / 3 : ℝ) * β) * (1 - (1 / 2 - β / 6) ^ 2 * sM * sMax) +
            48 * c4High (12 * β) * (sMax + sM + 2 * (1 / 2 - β / 6) * sM * sMax)) :=
          mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by positivity) h1_aa)
            (mul_nonneg (by positivity) (by positivity)))
        linarith
      exact hstep1.trans hstep2
    have hsZ2_le : sM * Z2t / Z1t ^ 2 ≤ sMax * su3W1Z2 β / (su3W1Z1 β) ^ 2 := by
      have hstep1 : sM * Z2t / Z1t ^ 2 ≤ sM * z2s / z1s ^ 2 := by
        calc sM * Z2t / Z1t ^ 2
            ≤ sM * z2s / Z1t ^ 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hZ2_hi hsM_nn) (sq_nonneg _)
          _ ≤ sM * z2s / z1s ^ 2 := div_le_div_of_nonneg_left
                (mul_nonneg hsM_nn (by dsimp [z2s]; positivity))
                (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hz1s_ge1))
                (pow_le_pow_left₀ (by linarith) hZ1_lo 2)
      have hstep2 : sM * z2s / z1s ^ 2 ≤ sMax * su3W1Z2 β / (su3W1Z1 β) ^ 2 := by
        have hZ1max_pos : 0 < su3W1Z1 β := lt_of_lt_of_le zero_lt_one (su3W1Z1_ge_one hβ1)
        rw [div_le_div_iff₀ (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hz1s_ge1)) (sq_pos_of_pos hZ1max_pos)]
        have ha : (0 : ℝ) < 1 / 2 - β / 6 := by linarith
        have hsMax_nn : 0 ≤ sMax := by dsimp [sMax]; positivity
        have h1_aa : 0 ≤ 1 - (1 / 2 - β / 6) ^ 2 * sM * sMax := by
          have h1 : (1 / 2 - β / 6) ^ 2 ≤ 1 / 4 := by nlinarith
          have h2 : sM * sMax ≤ sMax ^ 2 := by nlinarith
          have h3 : sMax ^ 2 ≤ 4 := by
            dsimp only [sMax]
            have : β ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg β]
          have h4 : (1 / 2 - β / 6) ^ 2 * (sM * sMax) ≤ (1 / 4 : ℝ) * 4 :=
            mul_le_mul h1 (h2.trans h3) (mul_nonneg hsM_nn hsMax_nn) (by norm_num)
          linarith
        have hfact : sMax * su3W1Z2 β * z1s ^ 2 - sM * z2s * (su3W1Z1 β) ^ 2 =
            (sMax - sM) * ((1 - (1 / 2 - β / 6) ^ 2 * sM * sMax) +
              (2 + (4 / 3 : ℝ) * β) * (sMax + sM + 2 * (1 / 2 - β / 6) * sM * sMax) +
              48 * c4High (12 * β) * (sMax ^ 2 + sMax * sM + sM ^ 2 +
                2 * (1 / 2 - β / 6) * sM * sMax * (sMax + sM) +
                (1 / 2 - β / 6) ^ 2 * sM ^ 2 * sMax ^ 2)) := by
          unfold su3W1Z1 su3W1Z2; dsimp only [z1s, z2s, sMax]; ring
        have hnn : 0 ≤ (sMax - sM) * ((1 - (1 / 2 - β / 6) ^ 2 * sM * sMax) +
            (2 + (4 / 3 : ℝ) * β) * (sMax + sM + 2 * (1 / 2 - β / 6) * sM * sMax) +
            48 * c4High (12 * β) * (sMax ^ 2 + sMax * sM + sM ^ 2 +
              2 * (1 / 2 - β / 6) * sM * sMax * (sMax + sM) +
              (1 / 2 - β / 6) ^ 2 * sM ^ 2 * sMax ^ 2)) :=
          mul_nonneg (by linarith) (by positivity)
        linarith
      exact hstep1.trans hstep2
    -- Rewrite `‖A‖ = w * ‖su3Mat W₂ - su3Mat W₁‖` and match the two terms against `su3RowW1 β / 14`!
    have hAnorm : ‖A‖ = w * ‖su3Mat W₂ - su3Mat W₁‖ := by
      dsimp only [A]; rw [norm_smul, Real.norm_of_nonneg hw_nn]
    have hT1_le : (1 / 8 : ℝ) * β * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq_t)) ≤
        (1 / 8 : ℝ) * β * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * su3W1Dsq β)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
        linarith [Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdsq_le (by norm_num : (0 : ℝ) ≤ 11 / 324))])) (by positivity)
    have hT2_le : (1 / 16 : ℝ) * β ^ 2 * Real.sqrt (11 / 324) * ‖M_t t‖ * Real.sqrt ((1 + dsq_t) * Z2t / Z1t ^ 2) ≤
        (1 / 16 : ℝ) * β * Real.sqrt ((11 / 6 : ℝ) * (2 * β ^ 2) * (1 + su3W1Dsq β) *
          su3W1Z2 β / (su3W1Z1 β) ^ 2) := by
      have hdsq_t_nn : 0 ≤ dsq_t := by
        have hdiff_eq : Z2t - 2 * Z1t + 1 = ∫ v, (Real.exp (ht t v) - 1) ^ 2 ∂su3Haar := by
          have hpt (v : G3) : (Real.exp (ht t v) - 1) ^ 2 = Real.exp (2 * ht t v) - 2 * Real.exp (ht t v) + 1 := by
            rw [two_mul, Real.exp_add]; ring
          simp_rw [hpt]
          rw [w1_int_add (f := fun v => Real.exp (2 * ht t v) - 2 * Real.exp (ht t v)) (g := fun _ => (1 : ℝ))
                ((Real.continuous_exp.comp (continuous_const.mul (cht t))).sub
                  (continuous_const.mul (Real.continuous_exp.comp (cht t)))) continuous_const,
              w1_int_sub (f := fun v => Real.exp (2 * ht t v)) (g := fun v => 2 * Real.exp (ht t v))
                (Real.continuous_exp.comp (continuous_const.mul (cht t)))
                (continuous_const.mul (Real.continuous_exp.comp (cht t))),
              integral_const_mul, integral_const, probReal_univ, one_smul]
        exact div_nonneg (by rw [hdiff_eq]; exact integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
      have hLHS_sq : (β * Real.sqrt (11 / 324) * ‖M_t t‖ * Real.sqrt ((1 + dsq_t) * Z2t / Z1t ^ 2)) ^ 2 =
          (11 / 6 : ℝ) * ((1 + dsq_t) * (sM * Z2t / Z1t ^ 2)) := by
        simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11 / 324),
          Real.sq_sqrt (show 0 ≤ (1 + dsq_t) * Z2t / Z1t ^ 2 by positivity)]
        dsimp only [sM]; ring
      have hRHS_sq : (Real.sqrt ((11 / 6 : ℝ) * (2 * β ^ 2) * (1 + su3W1Dsq β) *
          su3W1Z2 β / (su3W1Z1 β) ^ 2)) ^ 2 =
          (11 / 6 : ℝ) * ((1 + su3W1Dsq β) * (sMax * su3W1Z2 β / (su3W1Z1 β) ^ 2)) := by
        rw [Real.sq_sqrt (by have := su3W1Dsq_nonneg hβ; have := su3W1Z2_pos hβ; positivity)]
        dsimp only [sMax]; ring
      have hsq_le : (β * Real.sqrt (11 / 324) * ‖M_t t‖ * Real.sqrt ((1 + dsq_t) * Z2t / Z1t ^ 2)) ^ 2 ≤
          (Real.sqrt ((11 / 6 : ℝ) * (2 * β ^ 2) * (1 + su3W1Dsq β) * su3W1Z2 β / (su3W1Z1 β) ^ 2)) ^ 2 := by
        rw [hLHS_sq, hRHS_sq]
        refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [hdsq_le]) hsZ2_le (by positivity)
          (by linarith [su3W1Dsq_nonneg hβ])) (by norm_num)
      have hsqrt_le : β * Real.sqrt (11 / 324) * ‖M_t t‖ * Real.sqrt ((1 + dsq_t) * Z2t / Z1t ^ 2) ≤
          Real.sqrt ((11 / 6 : ℝ) * (2 * β ^ 2) * (1 + su3W1Dsq β) * su3W1Z2 β / (su3W1Z1 β) ^ 2) := by
        have h := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (Real.sqrt_nonneg _)] at h
      calc (1 / 16 : ℝ) * β ^ 2 * Real.sqrt (11 / 324) * ‖M_t t‖ * Real.sqrt ((1 + dsq_t) * Z2t / Z1t ^ 2)
          = ((1 / 16 : ℝ) * β) * (β * Real.sqrt (11 / 324) * ‖M_t t‖ * Real.sqrt ((1 + dsq_t) * Z2t / Z1t ^ 2)) := by ring
        _ ≤ ((1 / 16 : ℝ) * β) * Real.sqrt ((11 / 6 : ℝ) * (2 * β ^ 2) * (1 + su3W1Dsq β) * su3W1Z2 β / (su3W1Z1 β) ^ 2) :=
              mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = (1 / 16 : ℝ) * β * Real.sqrt ((11 / 6 : ℝ) * (2 * β ^ 2) * (1 + su3W1Dsq β) * su3W1Z2 β / (su3W1Z1 β) ^ 2) := by ring
    have hrow_div : (1 / 8 : ℝ) * β * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * su3W1Dsq β)) +
        (1 / 16 : ℝ) * β * Real.sqrt ((11 / 6 : ℝ) * (2 * β ^ 2) * (1 + su3W1Dsq β) * su3W1Z2 β / (su3W1Z1 β) ^ 2) =
        su3RowW1 β / 14 := by
      unfold su3RowW1; rw [if_neg (not_le.mpr hβ)]; ring
    calc |I' t|
        ≤ L * ‖A‖ * ((1 / 8 : ℝ) * β * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq_t)) +
            (1 / 16 : ℝ) * β ^ 2 * Real.sqrt (11 / 324) * ‖M_t t‖ * Real.sqrt ((1 + dsq_t) * Z2t / Z1t ^ 2)) := hcov
      _ ≤ L * ‖A‖ * (su3RowW1 β / 14) :=
            mul_le_mul_of_nonneg_left (by linarith [hT1_le, hT2_le, hrow_div]) (mul_nonneg hL (norm_nonneg A))
      _ = C := by rw [hAnorm]; dsimp only [C]; ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hI_deriv t).hasDerivWithinAt) hI'_bound (convex_Icc (0 : ℝ) 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rw [hI1, hI0, Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg zero_le_one, mul_one] at hmvt
  exact hmvt

/-! ## 5. Open-Cylinder Frobenius-Lipschitz Contraction (`CylFrobLip`) & Unconditional Full-Hilbert-Space Spectral Mass Gap (`0 < β ≤ 77 / 200 = 0.385`) -/

/-- Frobenius-Lipschitz semi-norm bound on `CylConfig L N`: changing link `e` to `g` shifts `F`
by at most `u e * ‖su3Mat g - su3Mat (U e)‖_F`. -/
def CylFrobLip {L : ℕ+} {N : ℕ} (u : CylEdge L N → ℝ) (F : CylConfig L N → ℝ) : Prop :=
  ∀ (e : CylEdge L N) (U : CylConfig L N) (g : G3),
    |F (Function.update U e g) - F U| ≤ u e * ‖su3Mat g - su3Mat (U e)‖

/-- Degree-14 Frobenius-`W₁` influence matrix on `CylEdge L N`. -/
def cylInfluenceW1 (L : ℕ+) (N : ℕ) (β : ℝ) (e a : CylEdge L N) : ℝ :=
  (su3RowW1 β / 14) * cylNeighborWeight L N e a

lemma cylInfluenceW1_nonneg {L : ℕ+} {N : ℕ} {β : ℝ} (hβ : 0 < β) (e a : CylEdge L N) :
    0 ≤ cylInfluenceW1 L N β e a :=
  mul_nonneg (div_nonneg (su3RowW1_pos hβ).le (by norm_num)) (cylNeighborWeight_nonneg L N e a)

lemma cylInfluenceW1_row_le {L : ℕ+} {N : ℕ} {β : ℝ} (hβ : 0 < β) (e : CylEdge L N) :
    (∑ a : CylEdge L N, cylInfluenceW1 L N β e a) ≤ su3RowW1 β := by
  unfold cylInfluenceW1; rw [← Finset.mul_sum]
  calc (su3RowW1 β / 14) * ∑ a, cylNeighborWeight L N e a
      ≤ (su3RowW1 β / 14) * 14 :=
          mul_le_mul_of_nonneg_left (cylNeighborWeight_row_le_fourteen L N e)
            (div_nonneg (su3RowW1_pos hβ).le (by norm_num))
    _ = su3RowW1 β := by ring

private def w1SlotWeight {L : ℕ+} {N : ℕ} (e : CylEdge L N) : Fin 6 → ℝ
  | ⟨0, _⟩ => wSp N e.1
  | ⟨1, _⟩ => wSp N e.1
  | ⟨2, _⟩ => wSp N e.1
  | ⟨3, _⟩ => wSp N e.1
  | ⟨4, _⟩ => if e.1.val < N then 1 else 0
  | ⟨5, _⟩ => if 0 < e.1.val then 1 else 0

private def w1SlotStaple {L : ℕ+} {N : ℕ} (U : CylConfig L N) (e : CylEdge L N) : Fin 6 → G3
  | ⟨0, _⟩ => spStaple (cylSlice U e.1) e.2 (0, false)
  | ⟨1, _⟩ => spStaple (cylSlice U e.1) e.2 (0, true)
  | ⟨2, _⟩ => spStaple (cylSlice U e.1) e.2 (1, false)
  | ⟨3, _⟩ => spStaple (cylSlice U e.1) e.2 (1, true)
  | ⟨4, _⟩ => if ht : e.1.val < N then (U (⟨e.1.val + 1, by omega⟩, e.2))⁻¹ else 1
  | ⟨5, _⟩ => if ht : 0 < e.1.val then (U (⟨e.1.val - 1, by omega⟩, e.2))⁻¹ else 1

private lemma w1SlotWeight_bounds {L : ℕ+} {N : ℕ} (e : CylEdge L N) (j : Fin 6) :
    0 ≤ w1SlotWeight e j ∧ w1SlotWeight e j ≤ 1 := by
  fin_cases j
  · exact ⟨wSp_nonneg N e.1, wSp_le_one N e.1⟩
  · exact ⟨wSp_nonneg N e.1, wSp_le_one N e.1⟩
  · exact ⟨wSp_nonneg N e.1, wSp_le_one N e.1⟩
  · exact ⟨wSp_nonneg N e.1, wSp_le_one N e.1⟩
  · dsimp [w1SlotWeight]; split_ifs <;> norm_num
  · dsimp [w1SlotWeight]; split_ifs <;> norm_num

private lemma w1_cylFieldProjection_eq_slots {L : ℕ+} {N : ℕ} (U : CylConfig L N) (e : CylEdge L N) (v : G3) :
    cylFieldProjection U e v =
      (1 / 3 : ℝ) * (su3Mat v * ∑ j : Fin 6, w1SlotWeight e j • su3Mat (w1SlotStaple U e j)).trace.re := by
  rw [cylFieldProjection_eq_sum]
  have hsp : (∑ q : Fin 2 × Bool, SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 q)) =
      SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 (0, false)) +
      SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 (0, true)) +
      SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 (1, false)) +
      SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 (1, true)) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool]; ring
  rw [hsp, Fin.sum_univ_six]
  simp only [w1SlotWeight, w1SlotStaple, Matrix.mul_add, mul_smul_comm, Matrix.trace_add,
    Complex.add_re, w1_real_smul_trace_re]
  have htr (g : G3) : SU3Transfer.normalizedTrace (v * g) = (su3Mat v * su3Mat g).trace.re / 3 := rfl
  rw [htr, htr, htr, htr]
  by_cases h1 : e.1.val < N <;> by_cases h2 : 0 < e.1.val
  · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, htr]; ring
  · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, htr]; ring
  · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, htr]; ring
  · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; ring

set_option maxHeartbeats 1200000 in
/-- **THEOREM 5A (FROBENIUS-`W₁` SINGLE-FLIP HEAT-BATH CONTRACTION ON OPEN CYLINDER):**
For EVERY spatial size `L ≥ 2`, EVERY `N : ℕ`, EVERY `0 < β ≤ 1`, EVERY `e, a : CylEdge L N`,
and EVERY `L_F`-Frobenius-Lipschitz `F : G3 → ℝ` (`L_F ≥ 0`):
  `|∫ F ∂cylHeatBath β U e - ∫ F ∂cylHeatBath β (update U a g') e| ≤ L_F * cylInfluenceW1 L N β e a * ‖su3Mat g' - su3Mat (U a)‖`! -/
theorem su3_w1_heatBath_single_flip_diff {L : ℕ+} (hL : 1 < L.val) {N : ℕ}
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (e a : CylEdge L N) (U : CylConfig L N) (g' : G3)
    {F : G3 → ℝ} {LF : ℝ} (hLF : 0 ≤ LF)
    (hLip : ∀ x y : G3, |F x - F y| ≤ LF * ‖su3Mat x - su3Mat y‖) :
    |(∫ v, F v ∂cylHeatBath β U e) - (∫ v, F v ∂cylHeatBath β (Function.update U a g') e)| ≤
      LF * cylInfluenceW1 L N β e a * ‖su3Mat g' - su3Mat (U a)‖ := by
  let V : CylConfig L N := Function.update U a g'
  rw [cylHeatBath_eq_tilt hL β U e, cylHeatBath_eq_tilt hL β V e]
  let stepSt (k : ℕ) (j : Fin 6) : G3 :=
    if j.val < k then w1SlotStaple V e j else w1SlotStaple U e j
  let stepH (k : ℕ) (v : G3) : ℝ :=
    (β / 3) * (su3Mat v * ∑ j : Fin 6, w1SlotWeight e j • su3Mat (stepSt k j)).trace.re
  have hstep0 : (fun v => β * cylFieldProjection U e v) = stepH 0 := by
    funext v; rw [w1_cylFieldProjection_eq_slots]; dsimp [stepH, stepSt]; ring
  have hstep6 : (fun v => β * cylFieldProjection V e v) = stepH 6 := by
    funext v; rw [w1_cylFieldProjection_eq_slots]; dsimp [stepH, stepSt]
    have h6 : ∀ j : Fin 6, j.val < 6 := fun j => j.isLt
    simp only [h6, ↓reduceIte]; ring
  rw [hstep0, hstep6]
  let I (k : ℕ) : ℝ := ∫ v, F v ∂su3Haar.tilted (stepH k)
  have htel : |I 0 - I 6| ≤ ∑ k : Fin 6, |I k.val - I (k.val + 1)| := by
    have hsub : I 0 - I 6 = ∑ k : Fin 6, (I k.val - I (k.val + 1)) := by
      simp [Fin.sum_univ_six]; ring
    rw [hsub]; exact Finset.abs_sum_le_sum_abs _ _
  let fac : ℝ := su3RowW1 β / 14
  have hfac_nn : 0 ≤ fac := div_nonneg (su3RowW1_pos hβ).le (by norm_num)
  have hslot_step (k : Fin 6) :
      |I k.val - I (k.val + 1)| ≤
        LF * (w1SlotWeight e k * fac) * ‖su3Mat (w1SlotStaple V e k) - su3Mat (w1SlotStaple U e k)‖ := by
    have hcard5 : Fintype.card (Fin 5) = Fintype.card {j : Fin 6 // j ≠ k} := by
      simp [Fintype.card_subtype_compl]
    let e5' : Fin 5 ≃ {j : Fin 6 // j ≠ k} := Fintype.equivOfCardEq hcard5
    let c5 : Fin 5 → ℝ := fun r => w1SlotWeight e (e5' r).1
    let S5 : Fin 5 → G3 := fun r => stepSt k.val (e5' r).1
    let M₀ : M3 := ∑ r : Fin 5, c5 r • su3Mat (S5 r)
    let eErase : {x // x ∈ Finset.univ.erase k} ≃ {j : Fin 6 // j ≠ k} :=
      { toFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
        invFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsplit_sum (m : ℕ) (hm : m = k.val ∨ m = k.val + 1) :
        (∑ j : Fin 6, w1SlotWeight e j • su3Mat (stepSt m j)) =
          M₀ + w1SlotWeight e k • su3Mat (if m = k.val then w1SlotStaple U e k else w1SlotStaple V e k) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
      congr 1
      · dsimp [M₀, c5, S5]
        have hbij : (∑ j ∈ Finset.univ.erase k, w1SlotWeight e j • su3Mat (stepSt m j)) =
            ∑ j : {j : Fin 6 // j ≠ k}, w1SlotWeight e j.1 • su3Mat (stepSt m j.1) := by
          rw [← Finset.sum_coe_sort (Finset.univ.erase k)]
          exact Fintype.sum_equiv eErase _ _ fun _ => rfl
        rw [hbij]
        refine (Fintype.sum_equiv e5' _ _ fun r => ?_).symm
        congr 2; dsimp [stepSt]
        have hne : (e5' r).1.val ≠ k.val := fun hv => (e5' r).2 (Fin.ext hv)
        rcases hm with rfl | rfl
        · rfl
        · by_cases hlt : (e5' r).1.val < k.val
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
      · congr 2; dsimp [stepSt]; rcases hm with rfl | rfl <;> simp
    have hh1_eq : stepH k.val = fun v => (β / 3) * (su3Mat v * (M₀ + w1SlotWeight e k • su3Mat (w1SlotStaple U e k))).trace.re := by
      funext v; dsimp [stepH]; rw [hsplit_sum k.val (Or.inl rfl)]; simp
    have hh2_eq : stepH (k.val + 1) = fun v => (β / 3) * (su3Mat v * (M₀ + w1SlotWeight e k • su3Mat (w1SlotStaple V e k))).trace.re := by
      funext v; dsimp [stepH]; rw [hsplit_sum (k.val + 1) (Or.inr rfl)]; simp
    have hsum6 : (∑ r : Fin 5, c5 r) + w1SlotWeight e k ≤ 6 := by
      have htot : (∑ r : Fin 5, c5 r) + w1SlotWeight e k = ∑ j : Fin 6, w1SlotWeight e j := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]; congr 1
        dsimp [c5]
        rw [Fintype.sum_equiv e5' _ (fun j : {j : Fin 6 // j ≠ k} => w1SlotWeight e j.1) (fun _ => rfl)]
        rw [← Finset.sum_coe_sort (Finset.univ.erase k)]
        exact (Fintype.sum_equiv eErase _ _ fun _ => rfl).symm
      rw [htot]
      calc (∑ j : Fin 6, w1SlotWeight e j) ≤ ∑ _j : Fin 6, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => (w1SlotWeight_bounds e j).2
        _ = 6 := by simp
    have hbd := su3_single_slot_w1_bound hβ hβ1 c5 (fun r => (w1SlotWeight_bounds e _).1)
      (w1SlotWeight e k) (w1SlotWeight_bounds e k).1 hsum6 S5 (w1SlotStaple U e k) (w1SlotStaple V e k) hLF hLip
    rw [abs_sub_comm]
    dsimp only [I, fac]
    rw [hh1_eq, hh2_eq]
    simpa only [mul_assoc] using hbd
  -- Bound each staple Frobenius difference `‖w1SlotStaple V e k - w1SlotStaple U e k‖` by neighbor indicator × `‖g' - U a‖`!
  have hsp_norm (q : Fin 2 × Bool) :
      ‖su3Mat (spStaple (cylSlice V e.1) e.2 q) - su3Mat (spStaple (cylSlice U e.1) e.2 q)‖ ≤
        (if a.1 = e.1 then ∑ m : Fin 3, if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0 else 0) *
          ‖su3Mat g' - su3Mat (U a)‖ := by
    have hlink (m : Fin 3) :
        ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q m)) - su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q m))‖ ≤
          (if a.1 = e.1 then if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0 else 0) * ‖su3Mat g' - su3Mat (U a)‖ := by
      by_cases hhit : (e.1, spFaceNeighbor e.2 q m) = a
      · rcases a with ⟨ta, xa⟩
        simp only [Prod.mk.injEq] at hhit
        rcases hhit with ⟨rfl, rfl⟩
        simp only [cylSlice, V, Function.update_self, ↓reduceIte, one_mul, le_rfl]
      · simp only [cylSlice, V, Function.update_of_ne hhit, sub_self, norm_zero]
        split_ifs <;> positivity
    have htri3 : ‖su3Mat (spStaple (cylSlice V e.1) e.2 q) - su3Mat (spStaple (cylSlice U e.1) e.2 q)‖ ≤
        ∑ m : Fin 3, ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q m)) -
          su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q m))‖ := by
      unfold spStaple
      rw [Fin.sum_univ_three]
      split_ifs
      · calc ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 0) * (cylSlice V e.1 (spFaceNeighbor e.2 q 1))⁻¹ *
                (cylSlice V e.1 (spFaceNeighbor e.2 q 2))⁻¹) -
              su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 0) * (cylSlice U e.1 (spFaceNeighbor e.2 q 1))⁻¹ *
                (cylSlice U e.1 (spFaceNeighbor e.2 q 2))⁻¹)‖
            ≤ ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 0) * (cylSlice V e.1 (spFaceNeighbor e.2 q 1))⁻¹) -
                su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 0) * (cylSlice U e.1 (spFaceNeighbor e.2 q 1))⁻¹)‖ +
              ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 2))⁻¹ - su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 2))⁻¹‖ :=
                w1_frob_mul_sub_le _ _ _ _
          _ ≤ (‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 0)) - su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 0))‖ +
                ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 1))⁻¹ - su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 1))⁻¹‖) +
              ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 2))⁻¹ - su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 2))⁻¹‖ :=
                add_le_add (w1_frob_mul_sub_le _ _ _ _) le_rfl
          _ = _ := by rw [w1_frob_inv_sub, w1_frob_inv_sub]
      · calc ‖su3Mat ((cylSlice V e.1 (spFaceNeighbor e.2 q 0))⁻¹ * (cylSlice V e.1 (spFaceNeighbor e.2 q 1))⁻¹ *
                cylSlice V e.1 (spFaceNeighbor e.2 q 2)) -
              su3Mat ((cylSlice U e.1 (spFaceNeighbor e.2 q 0))⁻¹ * (cylSlice U e.1 (spFaceNeighbor e.2 q 1))⁻¹ *
                cylSlice U e.1 (spFaceNeighbor e.2 q 2))‖
            ≤ ‖su3Mat ((cylSlice V e.1 (spFaceNeighbor e.2 q 0))⁻¹ * (cylSlice V e.1 (spFaceNeighbor e.2 q 1))⁻¹) -
                su3Mat ((cylSlice U e.1 (spFaceNeighbor e.2 q 0))⁻¹ * (cylSlice U e.1 (spFaceNeighbor e.2 q 1))⁻¹)‖ +
              ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 2)) - su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 2))‖ :=
                w1_frob_mul_sub_le _ _ _ _
          _ ≤ (‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 0))⁻¹ - su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 0))⁻¹‖ +
                ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 1))⁻¹ - su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 1))⁻¹‖) +
              ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 2)) - su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 2))‖ :=
                add_le_add (w1_frob_mul_sub_le _ _ _ _) le_rfl
          _ = _ := by rw [w1_frob_inv_sub, w1_frob_inv_sub]
    calc ‖su3Mat (spStaple (cylSlice V e.1) e.2 q) - su3Mat (spStaple (cylSlice U e.1) e.2 q)‖
        ≤ ∑ m : Fin 3, (if a.1 = e.1 then if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0 else 0) *
            ‖su3Mat g' - su3Mat (U a)‖ := htri3.trans (Finset.sum_le_sum fun m _ => hlink m)
      _ = (if a.1 = e.1 then ∑ m : Fin 3, if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0 else 0) *
            ‖su3Mat g' - su3Mat (U a)‖ := by rw [← Finset.sum_mul]; by_cases ha1 : a.1 = e.1 <;> simp [ha1]
  have ht1_norm :
      w1SlotWeight e ⟨4, by decide⟩ * ‖su3Mat (w1SlotStaple V e ⟨4, by decide⟩) - su3Mat (w1SlotStaple U e ⟨4, by decide⟩)‖ ≤
        (if ht : e.1.val < N then if a = (⟨e.1.val + 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0) *
          ‖su3Mat g' - su3Mat (U a)‖ := by
    dsimp [w1SlotWeight, w1SlotStaple]
    by_cases ht : e.1.val < N
    · simp only [ht, ↓reduceDIte, ↓reduceIte, one_mul, w1_frob_inv_sub]
      by_cases ha : a = (⟨e.1.val + 1, by omega⟩, e.2)
      · rw [if_pos ha, one_mul]; dsimp [V]; rw [← ha, Function.update_self]
      · rw [if_neg ha, zero_mul]; dsimp [V]; rw [Function.update_of_ne (Ne.symm ha), sub_self, norm_zero]
    · simp [ht]
  have ht2_norm :
      w1SlotWeight e ⟨5, by decide⟩ * ‖su3Mat (w1SlotStaple V e ⟨5, by decide⟩) - su3Mat (w1SlotStaple U e ⟨5, by decide⟩)‖ ≤
        (if ht : 0 < e.1.val then if a = (⟨e.1.val - 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0) *
          ‖su3Mat g' - su3Mat (U a)‖ := by
    dsimp [w1SlotWeight, w1SlotStaple]
    by_cases ht : 0 < e.1.val
    · simp only [ht, ↓reduceDIte, ↓reduceIte, one_mul, w1_frob_inv_sub]
      by_cases ha : a = (⟨e.1.val - 1, by omega⟩, e.2)
      · rw [if_pos ha, one_mul]; dsimp [V]; rw [← ha, Function.update_self]
      · rw [if_neg ha, zero_mul]; dsimp [V]; rw [Function.update_of_ne (Ne.symm ha), sub_self, norm_zero]
    · simp [ht]
  have hsum_all :
      (∑ k : Fin 6, LF * (w1SlotWeight e k * fac) * ‖su3Mat (w1SlotStaple V e k) - su3Mat (w1SlotStaple U e k)‖) ≤
        LF * cylInfluenceW1 L N β e a * ‖su3Mat g' - su3Mat (U a)‖ := by
    have hrew : (∑ k : Fin 6, LF * (w1SlotWeight e k * fac) * ‖su3Mat (w1SlotStaple V e k) - su3Mat (w1SlotStaple U e k)‖) =
        (LF * fac) * ∑ k : Fin 6, w1SlotWeight e k * ‖su3Mat (w1SlotStaple V e k) - su3Mat (w1SlotStaple U e k)‖ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    have h6 : (∑ k : Fin 6, w1SlotWeight e k * ‖su3Mat (w1SlotStaple V e k) - su3Mat (w1SlotStaple U e k)‖) ≤
        cylNeighborWeight L N e a * ‖su3Mat g' - su3Mat (U a)‖ := by
      rw [Fin.sum_univ_six]
      have hsp_le (q : Fin 2 × Bool) := mul_le_mul_of_nonneg_left (hsp_norm q) (wSp_nonneg N e.1)
      have h4 : (∑ q : Fin 2 × Bool, ∑ m : Fin 3, if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0) =
          (∑ m : Fin 3, if spFaceNeighbor e.2 (0, false) m = a.2 then (1 : ℝ) else 0) +
          (∑ m : Fin 3, if spFaceNeighbor e.2 (0, true) m = a.2 then (1 : ℝ) else 0) +
          (∑ m : Fin 3, if spFaceNeighbor e.2 (1, false) m = a.2 then (1 : ℝ) else 0) +
          (∑ m : Fin 3, if spFaceNeighbor e.2 (1, true) m = a.2 then (1 : ℝ) else 0) := by
        rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool]; ring
      unfold cylNeighborWeight
      have hs0 := hsp_le (0, false)
      have hs1 := hsp_le (0, true)
      have hs2 := hsp_le (1, false)
      have hs3 := hsp_le (1, true)
      change wSp N e.1 * ‖su3Mat (spStaple (cylSlice V e.1) e.2 (0, false)) - su3Mat (spStaple (cylSlice U e.1) e.2 (0, false))‖ +
        wSp N e.1 * ‖su3Mat (spStaple (cylSlice V e.1) e.2 (0, true)) - su3Mat (spStaple (cylSlice U e.1) e.2 (0, true))‖ +
        wSp N e.1 * ‖su3Mat (spStaple (cylSlice V e.1) e.2 (1, false)) - su3Mat (spStaple (cylSlice U e.1) e.2 (1, false))‖ +
        wSp N e.1 * ‖su3Mat (spStaple (cylSlice V e.1) e.2 (1, true)) - su3Mat (spStaple (cylSlice U e.1) e.2 (1, true))‖ +
        w1SlotWeight e ⟨4, by decide⟩ * ‖su3Mat (w1SlotStaple V e ⟨4, by decide⟩) - su3Mat (w1SlotStaple U e ⟨4, by decide⟩)‖ +
        w1SlotWeight e ⟨5, by decide⟩ * ‖su3Mat (w1SlotStaple V e ⟨5, by decide⟩) - su3Mat (w1SlotStaple U e ⟨5, by decide⟩)‖ ≤ _
      by_cases ha1 : a.1 = e.1
      · simp only [if_pos ha1] at hs0 hs1 hs2 hs3 ⊢
        rw [h4]; linarith [ht1_norm, ht2_norm]
      · simp only [if_neg ha1, zero_mul, mul_zero] at hs0 hs1 hs2 hs3 ⊢
        linarith [ht1_norm, ht2_norm]
    calc (LF * fac) * ∑ k : Fin 6, w1SlotWeight e k * ‖su3Mat (w1SlotStaple V e k) - su3Mat (w1SlotStaple U e k)‖
        ≤ (LF * fac) * (cylNeighborWeight L N e a * ‖su3Mat g' - su3Mat (U a)‖) :=
            mul_le_mul_of_nonneg_left h6 (mul_nonneg hLF hfac_nn)
      _ = LF * cylInfluenceW1 L N β e a * ‖su3Mat g' - su3Mat (U a)‖ := by unfold cylInfluenceW1; dsimp [fac]; ring
  exact htel.trans ((Finset.sum_le_sum fun k _ => hslot_step k).trans hsum_all)

private def cylUpdateWeightW1 {L : ℕ+} {N : ℕ} (β : ℝ) (e : CylEdge L N) (v : CylEdge L N → ℝ)
    (a : CylEdge L N) : ℝ :=
  if a = e then 0 else v a + v e * cylInfluenceW1 L N β e a

private def cylScanWeightW1 {L : ℕ+} {N : ℕ} (β : ℝ) (v : CylEdge L N → ℝ) (a : CylEdge L N) : ℝ :=
  let M : ℝ := Fintype.card (CylEdge L N)
  (1 - M⁻¹) * v a + M⁻¹ * ∑ e : CylEdge L N, v e * cylInfluenceW1 L N β e a

private def cylDomProfileW1 {L : ℕ+} {N : ℕ} (β B : ℝ) (w : CylEdge L N → ℝ) :
    ℕ → CylEdge L N → ℝ
  | 0, _ => B / (1 - su3RowW1 β)
  | k + 1, e => w e + ∑ a : CylEdge L N, cylInfluenceW1 L N β e a * cylDomProfileW1 β B w k a

private lemma cylHeatBathUpdate_continuous_w1 {L : ℕ+} {N : ℕ} (β : ℝ) (e : CylEdge L N)
    {F : CylConfig L N → ℝ} (cF : Continuous F) : Continuous (cylHeatBathUpdate β e F) := by
  have hrew : cylHeatBathUpdate β e F = fun U =>
      (∫ v, Real.exp (-cylEnergy L N β (Function.update U e v)) * F (Function.update U e v) ∂su3Haar) /
        (∫ v, Real.exp (-cylEnergy L N β (Function.update U e v)) ∂su3Haar) := by
    funext U; unfold cylHeatBathUpdate cylHeatBath
    exact w1_integral_tilted_eq ((cylEnergy_continuous L N β).comp (continuous_const.update e continuous_id)).neg
  rw [hrew]
  have hc_upd : Continuous (fun p : CylConfig L N × G3 => Function.update p.1 e p.2) :=
    continuous_pi fun a => by
      by_cases ha : a = e
      · subst ha; simpa using continuous_snd
      · simp_rw [Function.update_of_ne ha]; exact (continuous_apply a).comp continuous_fst
  have c1 : Continuous (fun U => ∫ v, Real.exp (-cylEnergy L N β (Function.update U e v)) *
      F (Function.update U e v) ∂su3Haar) := by
    have hunc : Continuous (Function.uncurry fun (U : CylConfig L N) (v : G3) =>
        Real.exp (-cylEnergy L N β (Function.update U e v)) * F (Function.update U e v)) :=
      (Real.continuous_exp.comp ((cylEnergy_continuous L N β).comp hc_upd).neg).mul (cF.comp hc_upd)
    simpa only [MeasureTheory.setIntegral_univ] using continuous_parametric_integral_of_continuous hunc isCompact_univ
  have c2 : Continuous (fun U => ∫ v, Real.exp (-cylEnergy L N β (Function.update U e v)) ∂su3Haar) := by
    have hunc : Continuous (Function.uncurry fun (U : CylConfig L N) (v : G3) =>
        Real.exp (-cylEnergy L N β (Function.update U e v))) :=
      Real.continuous_exp.comp ((cylEnergy_continuous L N β).comp hc_upd).neg
    simpa only [MeasureTheory.setIntegral_univ] using continuous_parametric_integral_of_continuous hunc isCompact_univ
  exact c1.div c2 fun U => (w1_integral_exp_pos ((cylEnergy_continuous L N β).comp (continuous_const.update e continuous_id)).neg).ne'

private lemma cylHeatBathUpdate_stationary_w1 {L : ℕ+} {N : ℕ} (β : ℝ) (e : CylEdge L N)
    {F : CylConfig L N → ℝ} (cF : Continuous F) :
    ∫ U, cylHeatBathUpdate β e F U ∂cylLaw L N β = ∫ U, F U ∂cylLaw L N β := by
  let rest := { a : CylEdge L N // a ≠ e }
  let splitE : CylConfig L N ≃ᵐ G3 × (rest → G3) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : CylEdge L N => G3) (· = e)).trans
      ((MeasurableEquiv.piUnique (fun _ : { a : CylEdge L N // a = e } => G3)).prodCongr
        (MeasurableEquiv.refl _))
  have hmp : MeasurePreserving splitE (cylPrior L N)
      (su3Haar.prod (Measure.pi (fun _ : rest => su3Haar))) := by
    letI : Fintype { a : CylEdge L N // a = e } := Subtype.fintype _
    exact ((measurePreserving_piUnique (fun _ : { a : CylEdge L N // a = e } => su3Haar)).prod
      (MeasurePreserving.id _)).comp
        (measurePreserving_piEquivPiSubtypeProd (fun _ : CylEdge L N => su3Haar) (· = e))
  let merge (v : G3) (r : rest → G3) : CylConfig L N := splitE.symm (v, r)
  have hmerge_upd (v w : G3) (r : rest → G3) : Function.update (merge v r) e w = merge w r := by
    funext a; by_cases ha : a = e
    · subst ha; rw [Function.update_self]; exact (congrArg Prod.fst (splitE.apply_symm_apply (w, r))).symm
    · rw [Function.update_of_ne ha]
      exact (congrFun (congrArg Prod.snd (splitE.apply_symm_apply (v, r))) ⟨a, ha⟩).trans
        (congrFun (congrArg Prod.snd (splitE.apply_symm_apply (w, r))) ⟨a, ha⟩).symm
  have hmerge_cont : Continuous (fun p : G3 × (rest → G3) => merge p.1 p.2) := by
    refine continuous_pi fun a => ?_
    by_cases ha : a = e
    · subst ha
      have h : (fun p : G3 × (rest → G3) => merge p.1 p.2 a) = Prod.fst := funext fun p => congrArg Prod.fst (splitE.apply_symm_apply p)
      rw [h]; exact continuous_fst
    · have h : (fun p : G3 × (rest → G3) => merge p.1 p.2 a) = fun p => p.2 (⟨a, ha⟩ : rest) :=
        funext fun p => congrFun (congrArg Prod.snd (splitE.apply_symm_apply p)) (⟨a, ha⟩ : rest)
      rw [h]; exact (continuous_apply (⟨a, ha⟩ : rest)).comp continuous_snd
  unfold cylLaw
  have hneg : Continuous (fun U => -cylEnergy L N β U) := (cylEnergy_continuous L N β).neg
  rw [w1_integral_tilted_eq hneg, w1_integral_tilted_eq hneg]
  congr 1
  simp_rw [← cylBondWeight_eq_exp_neg_energy]
  rw [← hmp.symm.integral_comp' (g := fun U => cylBondWeight L N β U * cylHeatBathUpdate β e F U),
      ← hmp.symm.integral_comp' (g := fun U => cylBondWeight L N β U * F U)]
  have hi1 : Integrable (fun p : G3 × (rest → G3) => cylBondWeight L N β (splitE.symm p) * cylHeatBathUpdate β e F (splitE.symm p))
      (su3Haar.prod (Measure.pi fun _ : rest => su3Haar)) :=
    w1_cont_int (((cylBondWeight_continuous L N β).comp hmerge_cont).mul ((cylHeatBathUpdate_continuous_w1 β e cF).comp hmerge_cont))
  have hi2 : Integrable (fun p : G3 × (rest → G3) => cylBondWeight L N β (splitE.symm p) * F (splitE.symm p))
      (su3Haar.prod (Measure.pi fun _ : rest => su3Haar)) :=
    w1_cont_int (((cylBondWeight_continuous L N β).comp hmerge_cont).mul (cF.comp hmerge_cont))
  rw [integral_prod_symm _ hi1, integral_prod_symm _ hi2]
  refine integral_congr_ae (.of_forall fun r => ?_)
  have hconst_upd (v : G3) : cylHeatBathUpdate β e F (merge v r) =
      (∫ w, cylBondWeight L N β (merge w r) * F (merge w r) ∂su3Haar) /
        (∫ w, cylBondWeight L N β (merge w r) ∂su3Haar) := by
    unfold cylHeatBathUpdate cylHeatBath
    have hc_u : Continuous (fun w : G3 => -cylEnergy L N β (Function.update (merge v r) e w)) :=
      ((cylEnergy_continuous L N β).comp (continuous_const.update e continuous_id)).neg
    rw [w1_integral_tilted_eq hc_u]
    simp_rw [hmerge_upd, ← cylBondWeight_eq_exp_neg_energy]
  change (∫ v, cylBondWeight L N β (merge v r) * cylHeatBathUpdate β e F (merge v r) ∂su3Haar) =
      ∫ v, cylBondWeight L N β (merge v r) * F (merge v r) ∂su3Haar
  simp_rw [hconst_upd, integral_mul_const]
  have hZr_pos : 0 < ∫ w, cylBondWeight L N β (merge w r) ∂su3Haar := by
    simp_rw [cylBondWeight_eq_exp_neg_energy]
    exact w1_integral_exp_pos ((cylEnergy_continuous L N β).comp (hmerge_cont.comp (continuous_id.prodMk continuous_const))).neg
  exact mul_div_cancel₀ _ hZr_pos.ne'

set_option maxHeartbeats 1400000 in
/-- **THEOREM 5B (UNIFORM-IN-`N`, UNIFORM-IN-`L` EXPONENTIAL TEMPORAL CLUSTERING AT `0 < β ≤ 77 / 200`):** -/
theorem su3_w1_cyl_temporal_clustering {L : ℕ+} (hL : 1 < L.val) {N : ℕ}
    {β B : ℝ} (hβ : 0 < β) (hβmax : β ≤ 77 / 200) (hB : 0 ≤ B)
    {v w : CylEdge L N → ℝ} (hv : ∀ e, 0 ≤ v e) (hw : ∀ e, 0 ≤ w e) (hwB : ∀ e, w e ≤ B)
    {F G : CylConfig L N → ℝ} (cF : Continuous F) (cG : Continuous G)
    (hf : CylFrobLip v F) (hg : CylFrobLip w G)
    (d : ℕ) (hsep : ∀ e a, v e ≠ 0 → w a ≠ 0 → d ≤ Int.natAbs ((e.1.val : ℤ) - (a.1.val : ℤ))) :
    |cylCov L N β F G| ≤
      9 * (∑ e : CylEdge L N, v e) * (B / (1 - su3RowW1 β)) * (su3RowW1 β) ^ d := by
  let q := su3RowW1 β
  have hβ1 : β ≤ 1 := hβmax.trans (by norm_num)
  have hrow : q < 1 := su3RowW1_lt_one_of_le_0385 hβ hβmax
  have hq0 : 0 ≤ q := (su3RowW1_pos hβ).le
  have h1q : 0 < 1 - q := sub_pos.mpr hrow
  have hcard_pos : (0 : ℝ) < (Fintype.card (CylEdge L N) : ℝ) := by
    haveI : Nonempty (CylEdge L N) := ⟨(0, (0, 0))⟩; exact Nat.cast_pos.mpr Fintype.card_pos
  have hM1 : (1 : ℝ) ≤ (Fintype.card (CylEdge L N) : ℝ) := by
    haveI : Nonempty (CylEdge L N) := ⟨(0, (0, 0))⟩
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  let M : ℝ := Fintype.card (CylEdge L N)
  have hupd_lip (e : CylEdge L N) {u : CylEdge L N → ℝ} (hu : ∀ a, 0 ≤ u a)
      {H : CylConfig L N → ℝ} (cH : Continuous H) (hh : CylFrobLip u H) :
      CylFrobLip (cylUpdateWeightW1 β e u) (cylHeatBathUpdate β e H) := by
    intro a U g
    by_cases hae : a = e
    · subst hae
      have hsame : cylHeatBathUpdate β a H (Function.update U a g) = cylHeatBathUpdate β a H U := by
        unfold cylHeatBathUpdate cylHeatBath; simp only [Function.update_idem]
      rw [hsame, sub_self, abs_zero]; simp [cylUpdateWeightW1]
    · simp only [cylUpdateWeightW1, if_neg hae]
      let μU := cylHeatBath β U e
      let μV := cylHeatBath β (Function.update U a g) e
      haveI : IsProbabilityMeasure μU := cylHeatBath_probability β U e
      haveI : IsProbabilityMeasure μV := cylHeatBath_probability β (Function.update U a g) e
      have htri : |cylHeatBathUpdate β e H (Function.update U a g) - cylHeatBathUpdate β e H U| ≤
          |∫ x, H (Function.update (Function.update U a g) e x) ∂μV - ∫ x, H (Function.update U e x) ∂μV| +
          |∫ x, H (Function.update U e x) ∂μV - ∫ x, H (Function.update U e x) ∂μU| := abs_sub_le _ _ _
      have h1 : |∫ x, H (Function.update (Function.update U a g) e x) ∂μV - ∫ x, H (Function.update U e x) ∂μV| ≤
          u a * ‖su3Mat g - su3Mat (U a)‖ := by
        rw [← integral_sub
              (w1_cont_int (f := fun x => H (Function.update (Function.update U a g) e x)) (cH.comp (continuous_const.update e continuous_id)))
              (w1_cont_int (f := fun x => H (Function.update U e x)) (cH.comp (continuous_const.update e continuous_id)))]
        calc |∫ x, (H (Function.update (Function.update U a g) e x) - H (Function.update U e x)) ∂μV|
            ≤ ∫ x, |H (Function.update (Function.update U a g) e x) - H (Function.update U e x)| ∂μV := abs_integral_le_integral_abs
          _ ≤ ∫ _x, u a * ‖su3Mat g - su3Mat (U a)‖ ∂μV := integral_mono
                (w1_cont_int (((cH.comp (continuous_const.update e continuous_id)).sub (cH.comp (continuous_const.update e continuous_id))).abs))
                (integrable_const _) fun x => by
                  rw [Function.update_comm hae]
                  have := hh a (Function.update U e x) g
                  rwa [Function.update_of_ne hae] at this
          _ = u a * ‖su3Mat g - su3Mat (U a)‖ := by rw [integral_const, probReal_univ, one_smul]
      have h2 : |∫ x, H (Function.update U e x) ∂μV - ∫ x, H (Function.update U e x) ∂μU| ≤
          u e * cylInfluenceW1 L N β e a * ‖su3Mat g - su3Mat (U a)‖ := by
        rw [abs_sub_comm]
        exact su3_w1_heatBath_single_flip_diff hL hβ hβ1 e a U g (hu e)
          (fun x y => by
            have := hh e (Function.update U e y) x
            simpa only [Function.update_idem, Function.update_self] using this)
      calc |cylHeatBathUpdate β e H (Function.update U a g) - cylHeatBathUpdate β e H U|
          ≤ u a * ‖su3Mat g - su3Mat (U a)‖ + u e * cylInfluenceW1 L N β e a * ‖su3Mat g - su3Mat (U a)‖ := by linarith
        _ = (u a + u e * cylInfluenceW1 L N β e a) * ‖su3Mat g - su3Mat (U a)‖ := by ring
  have hscan_lip {u : CylEdge L N → ℝ} (hu : ∀ a, 0 ≤ u a)
      {H : CylConfig L N → ℝ} (cH : Continuous H) (hh : CylFrobLip u H) :
      CylFrobLip (cylScanWeightW1 β u) (cylRandomScan β H) := by
    intro a U g
    unfold cylRandomScan
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
    calc M⁻¹ * |∑ e : CylEdge L N, (cylHeatBathUpdate β e H (Function.update U a g) - cylHeatBathUpdate β e H U)|
        ≤ M⁻¹ * ∑ e : CylEdge L N, |cylHeatBathUpdate β e H (Function.update U a g) - cylHeatBathUpdate β e H U| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard_pos.le)
      _ ≤ M⁻¹ * ∑ e : CylEdge L N, cylUpdateWeightW1 β e u a * ‖su3Mat g - su3Mat (U a)‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hupd_lip e hu cH hh a U g) (inv_nonneg.mpr hcard_pos.le)
      _ = cylScanWeightW1 β u a * ‖su3Mat g - su3Mat (U a)‖ := by
          rw [← Finset.sum_mul, ← mul_assoc]
          congr 1
          have hsum : (∑ e : CylEdge L N, cylUpdateWeightW1 β e u a) =
              (M - 1) * u a + ∑ e : CylEdge L N, u e * cylInfluenceW1 L N β e a := by
            have hpt (e : CylEdge L N) : cylUpdateWeightW1 β e u a =
                (if a = e then 0 else u a) + (if a = e then 0 else u e * cylInfluenceW1 L N β e a) := by
              unfold cylUpdateWeightW1; split_ifs <;> ring
            simp_rw [hpt, Finset.sum_add_distrib]
            have h1 : (∑ e : CylEdge L N, if a = e then (0 : ℝ) else u a) = (M - 1) * u a := by
              have hc : (∑ e : CylEdge L N, if a = e then (0 : ℝ) else u a) + (∑ e : CylEdge L N, if a = e then u a else 0) = M * u a := by
                rw [← Finset.sum_add_distrib]
                have hpt' (e : CylEdge L N) : (if a = e then (0 : ℝ) else u a) + (if a = e then u a else 0) = u a := by split_ifs <;> ring
                simp_rw [hpt', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
              have hs : (∑ e : CylEdge L N, if a = e then u a else (0 : ℝ)) = u a := by simp
              linarith
            have h2 : (∑ e : CylEdge L N, if a = e then (0 : ℝ) else u e * cylInfluenceW1 L N β e a) =
                ∑ e : CylEdge L N, u e * cylInfluenceW1 L N β e a := by
              refine Finset.sum_congr rfl fun e _ => ?_
              by_cases hae : a = e
              · subst hae; rw [if_pos rfl]
                have hz : cylNeighborWeight L N a a = 0 := by
                  unfold cylNeighborWeight
                  have hsp : ∀ q m, spFaceNeighbor a.2 q m ≠ a.2 := spFaceNeighbor_ne_self hL a.2
                  have hT1 : (if ht : a.1.val < N then if a = (⟨a.1.val + 1, by omega⟩, a.2) then (1 : ℝ) else 0 else 0) = 0 := by
                    split_ifs with h1 h2
                    · exfalso; have := congrArg (fun p => p.1.val) h2; simp at this
                    · rfl
                    · rfl
                  have hT2 : (if ht : 0 < a.1.val then if a = (⟨a.1.val - 1, by omega⟩, a.2) then (1 : ℝ) else 0 else 0) = 0 := by
                    split_ifs with h1 h2
                    · exfalso; have := congrArg (fun p => p.1.val) h2; simp at this; omega
                    · rfl
                    · rfl
                  rw [hT1, hT2]; simp [hsp]
                simp [cylInfluenceW1, hz]
              · rw [if_neg hae]
            rw [h1, h2]
          rw [hsum]; dsimp only [cylScanWeightW1, M]; field_simp [hcard_pos.ne']
  have hscan_sum {u : CylEdge L N → ℝ} (hu : ∀ a, 0 ≤ u a) :
      (∑ a : CylEdge L N, cylScanWeightW1 β u a) ≤ (1 - M⁻¹ * (1 - q)) * ∑ a : CylEdge L N, u a := by
    unfold cylScanWeightW1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have hinner (e : CylEdge L N) : (∑ a : CylEdge L N, u e * cylInfluenceW1 L N β e a) ≤ u e * q := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (cylInfluenceW1_row_le hβ e) (hu e)
    have hsum_le : (∑ e : CylEdge L N, ∑ a : CylEdge L N, u e * cylInfluenceW1 L N β e a) ≤ (∑ e, u e) * q :=
      (Finset.sum_le_sum fun e _ => hinner e).trans_eq (Finset.sum_mul ..).symm
    have := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
    dsimp [M]; linarith
  let P := cylDomProfileW1 β B w
  have hP_bounds : ∀ k e, 0 ≤ P k e ∧ P (k + 1) e ≤ P k e := by
    intro k; induction k with
    | zero =>
      intro e; dsimp only [P, cylDomProfileW1]; rw [← Finset.sum_mul]
      refine ⟨div_nonneg hB h1q.le, ?_⟩
      have hrow_e := cylInfluenceW1_row_le (L := L) (N := N) hβ e
      have hmul := mul_le_mul_of_nonneg_right hrow_e (div_nonneg hB h1q.le)
      have hid : B + q * (B / (1 - q)) = B / (1 - q) := by field_simp [h1q.ne']; ring
      change w e + (∑ a, cylInfluenceW1 L N β e a) * (B / (1 - q)) ≤ B / (1 - q)
      linarith [hwB e, hmul, hid]
    | succ k ih =>
      intro e; dsimp only [P, cylDomProfileW1]
      refine ⟨add_nonneg (hw e) (Finset.sum_nonneg fun a _ => mul_nonneg (cylInfluenceW1_nonneg hβ e a) (ih a).1),
        add_le_add le_rfl (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih a).2 (cylInfluenceW1_nonneg hβ e a))⟩
  have hP_decay : ∀ k e,
      (∀ a, w a ≠ 0 → k ≤ Int.natAbs ((e.1.val : ℤ) - (a.1.val : ℤ))) → P k e ≤ q ^ k * (B / (1 - q)) := by
    intro k; induction k with
    | zero => intro e _; dsimp only [P, cylDomProfileW1, q]; simp
    | succ k ih =>
      intro e hdist
      have hwe : w e = 0 := by by_contra hne; have := hdist e hne; simp at this
      dsimp only [P, cylDomProfileW1]; rw [hwe, zero_add]
      have hterm (a : CylEdge L N) :
          cylInfluenceW1 L N β e a * cylDomProfileW1 β B w k a ≤ cylInfluenceW1 L N β e a * (q ^ k * (B / (1 - q))) := by
        by_cases hpos : 0 < cylNeighborWeight L N e a
        · have hstep := cylNeighborWeight_step_time hpos
          refine mul_le_mul_of_nonneg_left (ih a fun b hwb => ?_) (cylInfluenceW1_nonneg hβ e a)
          have h1 := hdist b hwb; omega
        · have hz : cylNeighborWeight L N e a = 0 := le_antisymm (not_lt.mp hpos) (cylNeighborWeight_nonneg L N e a)
          simp [cylInfluenceW1, hz]
      calc ∑ a, cylInfluenceW1 L N β e a * cylDomProfileW1 β B w k a
          ≤ ∑ a, cylInfluenceW1 L N β e a * (q ^ k * (B / (1 - q))) := Finset.sum_le_sum fun a _ => hterm a
        _ = (∑ a, cylInfluenceW1 L N β e a) * (q ^ k * (B / (1 - q))) := (Finset.sum_mul ..).symm
        _ ≤ q * (q ^ k * (B / (1 - q))) :=
              mul_le_mul_of_nonneg_right (cylInfluenceW1_row_le hβ e) (mul_nonneg (pow_nonneg hq0 k) (div_nonneg hB h1q.le))
        _ = q ^ (k + 1) * (B / (1 - q)) := by rw [pow_succ']; ring
  -- Pairing scan lemma (factor `9 = 3 * 3` from `su3_frobenius_diam_le_three`!)
  have hpair_scan {u : CylEdge L N → ℝ} (hu : ∀ e, 0 ≤ u e) {H : CylConfig L N → ℝ}
      (cH : Continuous H) (hh : CylFrobLip u H) :
      |(∫ U, H U * G U ∂cylLaw L N β) - (∫ U, cylRandomScan β H U * G U ∂cylLaw L N β)| ≤
        9 * (M⁻¹ * ∑ e : CylEdge L N, u e * w e) := by
    let μ := cylLaw L N β
    haveI : IsProbabilityMeasure μ := cylLaw_probability L N β
    have hstep (e : CylEdge L N) :
        |(∫ U, H U * G U ∂μ) - (∫ U, cylHeatBathUpdate β e H U * G U ∂μ)| ≤ 9 * (u e * w e) := by
      have hstat : ∫ U, cylHeatBathUpdate β e (fun W => H W * G W) U ∂μ = ∫ U, H U * G U ∂μ :=
        cylHeatBathUpdate_stationary_w1 β e (show Continuous (fun W => H W * G W) from cH.mul cG)
      have hstat2 : ∫ U, cylHeatBathUpdate β e H U * G U ∂μ =
          ∫ U, cylHeatBathUpdate β e H U * cylHeatBathUpdate β e G U ∂μ := by
        have hconst (U : CylConfig L N) :
            cylHeatBathUpdate β e (fun W => cylHeatBathUpdate β e H W * G W) U =
              cylHeatBathUpdate β e H U * cylHeatBathUpdate β e G U := by
          have hfix (x : G3) : cylHeatBathUpdate β e H (Function.update U e x) = cylHeatBathUpdate β e H U := by
            unfold cylHeatBathUpdate cylHeatBath; simp only [Function.update_idem]
          change (∫ x, cylHeatBathUpdate β e H (Function.update U e x) * G (Function.update U e x) ∂cylHeatBath β U e) = _
          simp_rw [hfix, integral_const_mul]; rfl
        have hst := cylHeatBathUpdate_stationary_w1 β e
          (show Continuous (fun W => cylHeatBathUpdate β e H W * G W) from (cylHeatBathUpdate_continuous_w1 β e cH).mul cG)
        simp_rw [hconst] at hst; exact hst.symm
      have hiA : Integrable (fun U => cylHeatBathUpdate β e (fun W => H W * G W) U) μ :=
        w1_cont_int (cylHeatBathUpdate_continuous_w1 β e (show Continuous (fun W => H W * G W) from cH.mul cG))
      have hiB : Integrable (fun U => cylHeatBathUpdate β e H U * cylHeatBathUpdate β e G U) μ :=
        w1_cont_int ((cylHeatBathUpdate_continuous_w1 β e cH).mul (cylHeatBathUpdate_continuous_w1 β e cG))
      rw [← hstat, hstat2, ← integral_sub hiA hiB]
      calc |∫ U, (cylHeatBathUpdate β e (fun W => H W * G W) U - cylHeatBathUpdate β e H U * cylHeatBathUpdate β e G U) ∂μ|
          ≤ ∫ U, |cylHeatBathUpdate β e (fun W => H W * G W) U - cylHeatBathUpdate β e H U * cylHeatBathUpdate β e G U| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _U, 9 * (u e * w e) ∂μ := by
              refine integral_mono (w1_cont_int (((cylHeatBathUpdate_continuous_w1 β e (cH.mul cG)).sub
                ((cylHeatBathUpdate_continuous_w1 β e cH).mul (cylHeatBathUpdate_continuous_w1 β e cG))).abs))
                (integrable_const _) fun U => ?_
              let ν := cylHeatBath β U e
              haveI : IsProbabilityMeasure ν := cylHeatBath_probability β U e
              let f1 : G3 → ℝ := fun x => H (Function.update U e x)
              let g1 : G3 → ℝ := fun x => G (Function.update U e x)
              have cf1 : Continuous f1 := cH.comp (continuous_const.update e continuous_id)
              have cg1 : Continuous g1 := cG.comp (continuous_const.update e continuous_id)
              have hcov_id : (∫ x, f1 x * g1 x ∂ν) - (∫ x, f1 x ∂ν) * (∫ x, g1 x ∂ν) =
                  ∫ x, (f1 x - H U) * (g1 x - ∫ y, g1 y ∂ν) ∂ν := by
                have hpt (x : G3) : (f1 x - H U) * (g1 x - ∫ y, g1 y ∂ν) =
                    ((f1 x * g1 x - (∫ y, g1 y ∂ν) * f1 x) - H U * g1 x) + H U * (∫ y, g1 y ∂ν) := by ring
                simp_rw [hpt]
                rw [w1_int_add (f := fun x => (f1 x * g1 x - (∫ y, g1 y ∂ν) * f1 x) - H U * g1 x)
                      (g := fun _ => H U * ∫ y, g1 y ∂ν)
                      (((cf1.mul cg1).sub (continuous_const.mul cf1)).sub (continuous_const.mul cg1)) continuous_const,
                    w1_int_sub (f := fun x => f1 x * g1 x - (∫ y, g1 y ∂ν) * f1 x) (g := fun x => H U * g1 x)
                      ((cf1.mul cg1).sub (continuous_const.mul cf1)) (continuous_const.mul cg1),
                    w1_int_sub (f := fun x => f1 x * g1 x) (g := fun x => (∫ y, g1 y ∂ν) * f1 x)
                      (cf1.mul cg1) (continuous_const.mul cf1),
                    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]; ring
              change |(∫ x, f1 x * g1 x ∂ν) - (∫ x, f1 x ∂ν) * (∫ x, g1 x ∂ν)| ≤ 9 * (u e * w e)
              rw [hcov_id]
              calc |∫ x, (f1 x - H U) * (g1 x - ∫ y, g1 y ∂ν) ∂ν|
                  ≤ ∫ x, |(f1 x - H U) * (g1 x - ∫ y, g1 y ∂ν)| ∂ν := abs_integral_le_integral_abs
                _ ≤ ∫ _x, 9 * (u e * w e) ∂ν := integral_mono
                      (w1_cont_int (((cf1.sub continuous_const).mul (cg1.sub continuous_const)).abs))
                      (integrable_const _) fun x => by
                        rw [abs_mul]
                        have hf1 : |f1 x - H U| ≤ 3 * u e :=
                          (hh e U x).trans (by nlinarith [su3_frobenius_diam_le_three x (U e), hu e])
                        have hg1 : |g1 x - ∫ y, g1 y ∂ν| ≤ 3 * w e := by
                          have hsub : g1 x - ∫ y, g1 y ∂ν = ∫ y, (g1 x - g1 y) ∂ν := by
                            rw [integral_sub (integrable_const _) (w1_cont_int cg1), integral_const, probReal_univ, one_smul]
                          rw [hsub]
                          calc |∫ y, (g1 x - g1 y) ∂ν| ≤ ∫ y, |g1 x - g1 y| ∂ν := abs_integral_le_integral_abs
                            _ ≤ ∫ _y, 3 * w e ∂ν := integral_mono (w1_cont_int ((continuous_const.sub cg1).abs)) (integrable_const _)
                                fun y => by
                                  have hstep := hg e (Function.update U e y) x
                                  simp only [Function.update_idem, Function.update_self] at hstep
                                  exact hstep.trans (by nlinarith [su3_frobenius_diam_le_three x y, hw e])
                            _ = 3 * w e := by rw [integral_const, probReal_univ, one_smul]
                        calc |f1 x - H U| * |g1 x - ∫ y, g1 y ∂ν|
                            ≤ (3 * u e) * (3 * w e) := mul_le_mul hf1 hg1 (abs_nonneg _) (by linarith [hu e])
                          _ = 9 * (u e * w e) := by ring
                _ = 9 * (u e * w e) := by rw [integral_const, probReal_univ, one_smul]
        _ = 9 * (u e * w e) := by rw [integral_const, probReal_univ, one_smul]
    have havg : (∫ U, H U * G U ∂μ) - (∫ U, cylRandomScan β H U * G U ∂μ) =
        M⁻¹ * ∑ e : CylEdge L N, ((∫ U, H U * G U ∂μ) - (∫ U, cylHeatBathUpdate β e H U * G U ∂μ)) := by
      have hrhs : (∫ U, cylRandomScan β H U * G U ∂μ) =
          M⁻¹ * ∑ e : CylEdge L N, ∫ U, cylHeatBathUpdate β e H U * G U ∂μ := by
        have hpt (U : CylConfig L N) : cylRandomScan β H U * G U =
            M⁻¹ * ∑ e : CylEdge L N, cylHeatBathUpdate β e H U * G U := by unfold cylRandomScan; rw [mul_assoc, Finset.sum_mul]
        simp_rw [hpt]
        have hi (e : CylEdge L N) : Integrable (fun U => cylHeatBathUpdate β e H U * G U) μ :=
          w1_cont_int ((cylHeatBathUpdate_continuous_w1 β e cH).mul cG)
        rw [integral_const_mul, integral_finsetSum Finset.univ fun e _ => hi e]
      rw [hrhs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hcard_pos.ne']
    rw [havg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
    calc M⁻¹ * |∑ e : CylEdge L N, ((∫ U, H U * G U ∂μ) - (∫ U, cylHeatBathUpdate β e H U * G U ∂μ))|
        ≤ M⁻¹ * ∑ e : CylEdge L N, (9 * (u e * w e)) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => hstep e))
              (inv_nonneg.mpr hcard_pos.le)
      _ = 9 * (M⁻¹ * ∑ e : CylEdge L N, u e * w e) := by rw [← Finset.mul_sum]; ring
  let p := P d
  have hp_nn : ∀ e, 0 ≤ p e := fun e => (hP_bounds d e).1
  have hcomp : ∀ e, w e + ∑ a : CylEdge L N, cylInfluenceW1 L N β e a * p a ≤ p e := fun e => (hP_bounds d e).2
  have hscan_budget (u : CylEdge L N → ℝ) (hu : ∀ e, 0 ≤ u e) :
      M⁻¹ * (∑ e, u e * w e) ≤ (∑ e, u e * p e) - (∑ e, cylScanWeightW1 β u e * p e) := by
    have hexp : (∑ e, cylScanWeightW1 β u e * p e) =
        (1 - M⁻¹) * (∑ e, u e * p e) + M⁻¹ * ∑ e, u e * (∑ a, cylInfluenceW1 L N β e a * p a) := by
      unfold cylScanWeightW1
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      congr 2; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [hexp]
    have hdiff : (∑ e, u e * p e) - ((1 - M⁻¹) * (∑ e, u e * p e) +
        M⁻¹ * ∑ e, u e * (∑ a, cylInfluenceW1 L N β e a * p a)) =
        M⁻¹ * ∑ e, u e * (p e - ∑ a, cylInfluenceW1 L N β e a * p a) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hdiff]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (by linarith [hcomp e]) (hu e))
      (inv_nonneg.mpr hcard_pos.le)
  let T := fun n : ℕ => (cylRandomScan β)^[n] F
  let ρ : ℝ := 1 - M⁻¹ * (1 - q)
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; nlinarith [inv_le_one_of_one_le₀ hM1]
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith [mul_pos (inv_pos.mpr hcard_pos) h1q]
  have hscan_nn (u : CylEdge L N → ℝ) (hu : ∀ e, 0 ≤ u e) (a : CylEdge L N) : 0 ≤ cylScanWeightW1 β u a := by
    unfold cylScanWeightW1
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hM1)) (hu a))
      (mul_nonneg (inv_nonneg.mpr hcard_pos.le) (Finset.sum_nonneg fun e _ => mul_nonneg (hu e) (cylInfluenceW1_nonneg hβ e a)))
  have htel (n : ℕ) : ∃ u : CylEdge L N → ℝ, (∀ e, 0 ≤ u e) ∧
      (∑ e, u e) ≤ ρ ^ n * (∑ e, v e) ∧ Continuous (T n) ∧ CylFrobLip u (T n) ∧
      |(∫ U, F U * G U ∂cylLaw L N β) - (∫ U, T n U * G U ∂cylLaw L N β)| ≤
        9 * ((∑ e, v e * p e) - (∑ e, u e * p e)) := by
    induction n with
    | zero => exact ⟨v, hv, by simp, cF, hf, by simp [T]⟩
    | succ n ih =>
      obtain ⟨u, hu, hsum_u, cTn, hlip_u, hpair_u⟩ := ih
      rw [show T (n + 1) = cylRandomScan β (T n) from Function.iterate_succ_apply' ..]
      refine ⟨cylScanWeightW1 β u, hscan_nn u hu, ?_,
        continuous_const.mul (continuous_finsetSum _ fun e _ => cylHeatBathUpdate_continuous_w1 β e cTn),
        hscan_lip hu cTn hlip_u, ?_⟩
      · calc ∑ e, cylScanWeightW1 β u e ≤ ρ * ∑ e, u e := hscan_sum hu
          _ ≤ ρ * (ρ ^ n * ∑ e, v e) := mul_le_mul_of_nonneg_left hsum_u hρ0
          _ = ρ ^ (n + 1) * ∑ e, v e := by rw [pow_succ']; ring
      · linarith [hpair_scan hu cTn hlip_u, hscan_budget u hu,
          abs_sub_le (∫ U, F U * G U ∂cylLaw L N β) (∫ U, T n U * G U ∂cylLaw L N β)
            (∫ U, cylRandomScan β (T n) U * G U ∂cylLaw L N β)]
  have hstat_scan (H : CylConfig L N → ℝ) (cH : Continuous H) :
      ∫ U, cylRandomScan β H U ∂cylLaw L N β = ∫ U, H U ∂cylLaw L N β := by
    unfold cylRandomScan
    rw [integral_const_mul, integral_finsetSum _ fun e _ => w1_cont_int (cylHeatBathUpdate_continuous_w1 β e cH)]
    simp_rw [cylHeatBathUpdate_stationary_w1 β _ cH, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ hcard_pos.ne' _
  have hmean_T (n : ℕ) : ∫ U, T n U ∂cylLaw L N β = ∫ U, F U ∂cylLaw L N β := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨_, _, _, cTn, _, _⟩ := htel n
      rw [show T (n + 1) = cylRandomScan β (T n) from Function.iterate_succ_apply' .., hstat_scan (T n) cTn, ih]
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
      rw [integral_sub (integrable_const _) (w1_cont_int cTn), integral_const, probReal_univ, one_smul, hmean_T n]
    rw [hsub]
    calc |∫ W, (T n U - T n W) ∂cylLaw L N β|
        ≤ ∫ W, |T n U - T n W| ∂cylLaw L N β := abs_integral_le_integral_abs
      _ ≤ ∫ _W, 3 * ∑ e, u e ∂cylLaw L N β :=
            integral_mono (w1_cont_int ((continuous_const.sub cTn).abs)) (integrable_const _) fun W => hosc_bound hu hlip_u U W
      _ = 3 * ∑ e, u e := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ 3 * (ρ ^ n * ∑ e, v e) := mul_le_mul_of_nonneg_left hsum_u (by norm_num)
  have hlim : Tendsto (fun n => ∫ U, T n U * G U ∂cylLaw L N β) atTop (𝓝 (meanF * ∫ U, G U ∂cylLaw L N β)) := by
    rw [← integral_const_mul]
    let B_dom := |meanF| + 3 * ∑ e, v e
    refine tendsto_integral_of_dominated_convergence (fun U => B_dom * |G U|)
      (fun n => by obtain ⟨_, _, _, cTn, _, _⟩ := htel n; exact (cTn.mul cG).aestronglyMeasurable)
      ((w1_cont_int cG.abs).const_mul B_dom)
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
  have hcov_le : |cylCov L N β F G| ≤ 9 * ∑ e : CylEdge L N, v e * p e := by
    unfold cylCov
    refine le_of_tendsto (((tendsto_const_nhds (x := ∫ U, F U * G U ∂cylLaw L N β)).sub hlim).abs) ?_
    filter_upwards with n
    obtain ⟨u, hu, _, _, _, hpair_u⟩ := htel n
    exact hpair_u.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Finset.sum_nonneg fun e _ => mul_nonneg (hu e) (hp_nn e))) (by norm_num))
  calc |cylCov L N β F G|
      ≤ 9 * ∑ e : CylEdge L N, v e * p e := hcov_le
    _ ≤ 9 * ∑ e : CylEdge L N, v e * (q ^ d * (B / (1 - q))) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => by
          by_cases hve : v e = 0
          · simp [hve]
          · exact mul_le_mul_of_nonneg_left (hP_decay d e fun a hwa => hsep e a hve hwa) (hv e)) (by norm_num)
    _ = 9 * (∑ e : CylEdge L N, v e) * (B / (1 - q)) * q ^ d := by rw [← Finset.sum_mul]; ring

/-- Every spatial slice observable that is uniformly Frobenius-Lipschitz in each link obeys
uniform-in-`L` exponential decay of centered autocorrelations at rate `su3RowW1 β`! -/
theorem su3_w1_slice_autocorr_decay_of_lip {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 77 / 200)
    (a : V (SU3Transfer.Slice L)) (ha : a ∈ SU3Transfer.physicalSlices L)
    {B : ℝ} (hB : 0 ≤ B)
    (hLip : ∀ (xi : SU3Transfer.Space L × Fin 3) (U : SU3Transfer.Slice L) (g : G3),
      |a (Function.update U xi g) - a U| ≤ B * ‖su3Mat g - su3Mat (U xi)‖) :
    let Ω := ground L β hβ
    ∃ C : ℝ, ∀ d : ℕ,
      ⟪centeredSliceVector a Ω, ((normalizedHilbert L β) ^ d) (centeredSliceVector a Ω)⟫_ℝ ≤
        C * (su3RowW1 β) ^ d := by
  intro Ω
  let C : ℝ := 9 * ((Fintype.card (SU3Transfer.Space L × Fin 3) : ℝ) * B) * (B / (1 - su3RowW1 β))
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
  have hcl := su3_w1_cyl_temporal_clustering hL hβ hβmax hB
    (fun e => by dsimp [v]; split_ifs <;> linarith)
    (fun e => by dsimp [w]; split_ifs <;> linarith)
    (fun e => by dsimp [w]; split_ifs <;> linarith)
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

private lemma w1_trace_diff_le_frob (u v : G3) :
    |(su3Mat u).trace.re / 3 - (su3Mat v).trace.re / 3| ≤ ‖su3Mat u - su3Mat v‖ ∧
    |(su3Mat u).trace.im / 3 - (su3Mat v).trace.im / 3| ≤ ‖su3Mat u - su3Mat v‖ := by
  have htr : ‖(su3Mat u - su3Mat v).trace‖ ≤ 3 * ‖su3Mat u - su3Mat v‖ := by
    have h1 := w1_frob_trace_sq_le (su3Mat u - su3Mat v)
    nlinarith [norm_nonneg (su3Mat u - su3Mat v).trace, norm_nonneg (su3Mat u - su3Mat v)]
  have hre : |(su3Mat u - su3Mat v).trace.re| ≤ 3 * ‖su3Mat u - su3Mat v‖ :=
    (Complex.abs_re_le_norm _).trans htr
  have him : |(su3Mat u - su3Mat v).trace.im| ≤ 3 * ‖su3Mat u - su3Mat v‖ :=
    (Complex.abs_im_le_norm _).trans htr
  rw [Matrix.trace_sub, Complex.sub_re] at hre
  rw [Matrix.trace_sub, Complex.sub_im] at him
  constructor
  · rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    linarith
  · rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    linarith

/-- Every `SlicePath` holonomy is Frobenius-Lipschitz in each spatial link! -/
private lemma slicePath_hol_frobLip {L : ℕ+} {x y : SU3Transfer.Space L} (p : SlicePath L x y) :
    ∃ K : ℕ, ∀ (xi : SU3Transfer.Space L × Fin 3) (U : SU3Transfer.Slice L) (g : G3),
      ‖su3Mat (p.hol (Function.update U xi g)) - su3Mat (p.hol U)‖ ≤ (K : ℝ) * ‖su3Mat g - su3Mat (U xi)‖ := by
  induction p with
  | stay _ =>
    exact ⟨0, fun _ _ _ => by simp [SlicePath.hol]⟩
  | edge z i =>
    refine ⟨1, fun xi U g => ?_⟩
    simp only [SlicePath.hol, Nat.cast_one, one_mul]
    by_cases h : (z, i) = xi
    · subst h; simp
    · simp [Function.update_of_ne h]
  | rev p ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨K, fun xi U g => ?_⟩
    simp only [SlicePath.hol, w1_frob_inv_sub]
    exact hK xi U g
  | join p q ihp ihq =>
    obtain ⟨Kp, hKp⟩ := ihp
    obtain ⟨Kq, hKq⟩ := ihq
    refine ⟨Kp + Kq, fun xi U g => ?_⟩
    simp only [SlicePath.hol, Nat.cast_add, add_mul]
    exact (w1_frob_mul_sub_le _ _ _ _).trans (add_le_add (hKp xi U g) (hKq xi U g))

/-- Every finite product of located spatial Wilson loops `a ∈ loopProducts L` is Frobenius-Lipschitz! -/
theorem loopProducts_frobLip {L : ℕ+} (a : V (SU3Transfer.Slice L)) (ha : a ∈ loopProducts L) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ U : SU3Transfer.Slice L, |a U| ≤ 1) ∧
      ∀ (xi : SU3Transfer.Space L × Fin 3) (U : SU3Transfer.Slice L) (g : G3),
        |a (Function.update U xi g) - a U| ≤ B * ‖su3Mat g - su3Mat (U xi)‖ := by
  induction ha using Submonoid.closure_induction with
  | mem f hf =>
    obtain ⟨⟨p, b⟩, rfl⟩ := hf
    obtain ⟨K, hK⟩ := slicePath_hol_frobLip p.2
    refine ⟨(K : ℝ), Nat.cast_nonneg K, loopObs_abs_le_one p b, fun xi U g => ?_⟩
    cases b
    · exact (w1_trace_diff_le_frob _ _).1.trans (hK xi U g)
    · exact (w1_trace_diff_le_frob _ _).2.trans (hK xi U g)
  | one =>
    exact ⟨0, le_rfl, fun _ => by simp, fun _ _ _ => by simp⟩
  | mul f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨B₁, hB₁, h1_le, hLip₁⟩ := ih₁
    obtain ⟨B₂, hB₂, h2_le, hLip₂⟩ := ih₂
    refine ⟨B₁ + B₂, by linarith, fun U => ?_, fun xi U g => ?_⟩
    · change |f₁ U * f₂ U| ≤ 1
      rw [abs_mul]
      exact (mul_le_mul (h1_le U) (h2_le U) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · change |f₁ (Function.update U xi g) * f₂ (Function.update U xi g) - f₁ U * f₂ U| ≤
        (B₁ + B₂) * ‖su3Mat g - su3Mat (U xi)‖
      have hsplit : f₁ (Function.update U xi g) * f₂ (Function.update U xi g) - f₁ U * f₂ U =
          (f₁ (Function.update U xi g) - f₁ U) * f₂ (Function.update U xi g) +
          f₁ U * (f₂ (Function.update U xi g) - f₂ U) := by ring
      rw [hsplit]
      have t1 : |(f₁ (Function.update U xi g) - f₁ U) * f₂ (Function.update U xi g)| ≤ B₁ * ‖su3Mat g - su3Mat (U xi)‖ := by
        rw [abs_mul]
        exact (mul_le_mul (hLip₁ xi U g) (h2_le _) (abs_nonneg _) (mul_nonneg hB₁ (norm_nonneg _))).trans_eq (mul_one _)
      have t2 : |f₁ U * (f₂ (Function.update U xi g) - f₂ U)| ≤ B₂ * ‖su3Mat g - su3Mat (U xi)‖ := by
        rw [abs_mul]
        exact (mul_le_mul (h1_le U) (hLip₂ xi U g) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (abs_add_le _ _).trans (by linarith)

/-- The spatial plaquette `observable L` is `4`-Frobenius-Lipschitz in every spatial link! -/
theorem observable_frobLip (L : ℕ+) :
    ∀ (xi : SU3Transfer.Space L × Fin 3) (U : SU3Transfer.Slice L) (g : G3),
      |observable L (Function.update U xi g) - observable L U| ≤ 4 * ‖su3Mat g - su3Mat (U xi)‖ := by
  intro xi U g
  have hface (x : SU3Transfer.Space L) :
      |SU3Transfer.face (Function.update U xi g) x 0 1 - SU3Transfer.face U x 0 1| ≤
        4 * ‖su3Mat g - su3Mat (U xi)‖ := by
    unfold SU3Transfer.face
    have htr := (w1_trace_diff_le_frob
      (Function.update U xi g (x, 0) * Function.update U xi g (SU3Transfer.shift x 0, 1) *
        (Function.update U xi g (SU3Transfer.shift x 1, 0))⁻¹ * (Function.update U xi g (x, 1))⁻¹)
      (U (x, 0) * U (SU3Transfer.shift x 0, 1) * (U (SU3Transfer.shift x 1, 0))⁻¹ * (U (x, 1))⁻¹)).1
    have hlink (e : SU3Transfer.Space L × Fin 3) :
        ‖su3Mat (Function.update U xi g e) - su3Mat (U e)‖ ≤ ‖su3Mat g - su3Mat (U xi)‖ := by
      by_cases h : e = xi
      · subst h; simp
      · simp [Function.update_of_ne h]
    have h4 : ‖su3Mat (Function.update U xi g (x, 0) * Function.update U xi g (SU3Transfer.shift x 0, 1) *
          (Function.update U xi g (SU3Transfer.shift x 1, 0))⁻¹ * (Function.update U xi g (x, 1))⁻¹) -
        su3Mat (U (x, 0) * U (SU3Transfer.shift x 0, 1) * (U (SU3Transfer.shift x 1, 0))⁻¹ * (U (x, 1))⁻¹)‖ ≤
        4 * ‖su3Mat g - su3Mat (U xi)‖ := by
      have s1 := w1_frob_mul_sub_le
        (Function.update U xi g (x, 0) * Function.update U xi g (SU3Transfer.shift x 0, 1) *
          (Function.update U xi g (SU3Transfer.shift x 1, 0))⁻¹)
        (Function.update U xi g (x, 1))⁻¹
        (U (x, 0) * U (SU3Transfer.shift x 0, 1) * (U (SU3Transfer.shift x 1, 0))⁻¹)
        (U (x, 1))⁻¹
      have s2 := w1_frob_mul_sub_le
        (Function.update U xi g (x, 0) * Function.update U xi g (SU3Transfer.shift x 0, 1))
        (Function.update U xi g (SU3Transfer.shift x 1, 0))⁻¹
        (U (x, 0) * U (SU3Transfer.shift x 0, 1))
        (U (SU3Transfer.shift x 1, 0))⁻¹
      have s3 := w1_frob_mul_sub_le
        (Function.update U xi g (x, 0)) (Function.update U xi g (SU3Transfer.shift x 0, 1))
        (U (x, 0)) (U (SU3Transfer.shift x 0, 1))
      rw [w1_frob_inv_sub] at s1 s2
      linarith [hlink (x, 0), hlink (SU3Transfer.shift x 0, 1), hlink (SU3Transfer.shift x 1, 0), hlink (x, 1)]
    exact htr.trans h4
  have hcard : (0 : ℝ) < (Fintype.card (SU3Transfer.Space L) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  change |(∑ x : SU3Transfer.Space L, SU3Transfer.face (Function.update U xi g) x 0 1) / (Fintype.card (SU3Transfer.Space L) : ℝ) -
      (∑ x : SU3Transfer.Space L, SU3Transfer.face U x 0 1) / (Fintype.card (SU3Transfer.Space L) : ℝ)| ≤ _
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcard, div_le_iff₀ hcard]
  calc |∑ x : SU3Transfer.Space L, (SU3Transfer.face (Function.update U xi g) x 0 1 - SU3Transfer.face U x 0 1)|
      ≤ ∑ x : SU3Transfer.Space L, |SU3Transfer.face (Function.update U xi g) x 0 1 - SU3Transfer.face U x 0 1| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : SU3Transfer.Space L, (4 * ‖su3Mat g - su3Mat (U xi)‖) := Finset.sum_le_sum fun x _ => hface x
    _ = 4 * ‖su3Mat g - su3Mat (U xi)‖ * (Fintype.card (SU3Transfer.Space L) : ℝ) := by
          simp [Finset.sum_const, mul_comm]

/-- **Unconditional Plaquette Spectral Measure Edge at `0 < β ≤ 77 / 200 = 0.385` (`∀ L ≥ 2`):** -/
theorem su3_w1_plaquette_spectral_edge_at_0385 {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 77 / 200) :
    let Ω := ground L β hβ
    let ν := latticeEnergyMeasure β (centeredSliceVector (observable L) Ω)
    0 < -Real.log (su3RowW1 β) ∧ ν (Set.Iio (-Real.log (su3RowW1 β))) = 0 := by
  intro Ω ν
  have hrow := su3RowW1_lt_one_of_le_0385 hβ hβmax
  have hq0 := su3RowW1_pos hβ
  obtain ⟨C, hdec⟩ := su3_w1_slice_autocorr_decay_of_lip hL hβ hβmax (observable L) observable_physical
    (by norm_num : (0 : ℝ) ≤ 4) (observable_frobLip L)
  exact ⟨neg_pos.mpr (Real.log_neg hq0 hrow),
    spectral_measure_edge_of_decay (observable L) observable_physical β hβ hq0 hrow hdec⟩

private theorem w1_invisible_above_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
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

set_option maxHeartbeats 1200000 in
/-- **MAIN THEOREM — UNCONDITIONAL FULL-HILBERT-SPACE 4D `SU(3)` SPECTRAL MASS GAP FOR ALL `0 < β ≤ 77 / 200 = 0.385` (`∀ L ≥ 2`):**
Directly on `SU3Transfer.wilsonOperator` / `PublicWilson.wilsonLaw` for **EVERY** spatial box `L ≥ 2`,
**EVERY** `0 < β ≤ 77 / 200 = 0.385`, and **EVERY** nonzero vacuum-orthogonal physical eigenstate
`v ∈ excitedSpace (ground L β hβ)` with `normalizedHilbert L β v = r • v` (`r > 0`):
  `0 < -Real.log (su3RowW1 β) ∧ -Real.log (su3RowW1 β) ≤ -Real.log r`! -/
theorem su3_w1_unconditional_spectral_mass_gap_at_0385 {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 77 / 200)
    (v : SliceHilbert L) (hv : v ∈ excitedSpace (ground L β hβ)) (hne : v ≠ 0)
    (r : ℝ) (hr : 0 < r) (eig : normalizedHilbert L β v = r • v) :
    0 < -Real.log (su3RowW1 β) ∧ -Real.log (su3RowW1 β) ≤ -Real.log r := by
  let Ω := ground L β hβ
  let q := su3RowW1 β
  have hrow : q < 1 := su3RowW1_lt_one_of_le_0385 hβ hβmax
  have hq0 : 0 < q := su3RowW1_pos hβ
  have hmass_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hrow)
  suffices hle : -Real.log q ≤ -Real.log r from ⟨hmass_pos, hle⟩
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
    obtain ⟨C, hdec⟩ := su3_w1_slice_autocorr_decay_of_lip hL hβ hβmax a (hprod_phys a ha) hB hLip
    exact w1_invisible_above_rate S hsym v (centeredSliceVector a Ω) r q C hq0 habove eig fun n => hdec (n + n)
  have htotal : excitedSpace Ω ≤ LinearMap.ker (innerSL ℝ v).toLinearMap := by
    rw [← su3_centered_located_loops_dense Ω]
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr; rintro _ ⟨a, ha, rfl⟩; exact hzero a ha
    · exact (innerSL ℝ v).isClosed_ker
  exact hne (inner_self_eq_zero.mp (htotal hv))

/-! ## 6. Broken-Model Negative Controls (`neg_ctrl_*`) -/

/-- **Negative Control 1:** At `β = 39 / 100 = 0.390`, `1 < su3RowW1 (39 / 100)` (`≈ 1.0273 > 1`),
proving our `0 < β ≤ 77 / 200 = 0.385` Frobenius-`W₁` threshold is tight (`0.005` gap) and non-vacuous! -/
theorem neg_ctrl_su3RowW1_gt_one_at_039 : 1 < su3RowW1 (39 / 100) := by
  let β : ℝ := 39 / 100
  have hβ : (0 : ℝ) < β := by dsimp [β]; norm_num
  have he1_lo : (10907 / 5000 : ℝ) ≤ Real.exp (39 / 50 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 39 / 50 by norm_num) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h
    norm_num at h ⊢; linarith
  have he12_lo : (10907 / 5000 : ℝ) ^ 6 ≤ Real.exp (12 * β) := by
    have hsplit : 12 * β = (6 : ℕ) * (39 / 50 : ℝ) := by dsimp [β]; norm_num
    rw [hsplit, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he1_lo 6
  have hc4_lo : (154 / 1000 : ℝ) ≤ c4High (12 * β) := by
    unfold c4High; rw [le_div_iff₀ (by positivity)]
    dsimp [β] at he12_lo ⊢; norm_num at he12_lo ⊢; linarith
  have hZ1_val : su3W1Z1 β = 1 + (1 / 2 - β / 6) * (2 * β ^ 2) := rfl
  have hZ2_lo : 1 + (2 + (4 / 3 : ℝ) * β) * (2 * β ^ 2) + 48 * (154 / 1000 : ℝ) * (2 * β ^ 2) ^ 2 ≤ su3W1Z2 β := by
    unfold su3W1Z2; nlinarith [hc4_lo, sq_nonneg (2 * β ^ 2)]
  have hDsq_lo :
      ((1 + (5 / 3 : ℝ) * β) * (2 * β ^ 2) + 48 * (154 / 1000 : ℝ) * (2 * β ^ 2) ^ 2) / (su3W1Z1 β) ^ 2 ≤ su3W1Dsq β := by
    unfold su3W1Dsq; rw [su3W1Z2_sub_eq]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [hc4_lo, sq_nonneg (2 * β ^ 2)]
  have hr0_lo : (44 / 250 : ℝ) ≤ Real.sqrt ((11 / 324 : ℝ) * su3W1Dsq β) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hnum : (44 / 250 : ℝ) ^ 2 ≤ (11 / 324 : ℝ) * (((1 + (5 / 3 : ℝ) * β) * (2 * β ^ 2) +
        48 * (154 / 1000 : ℝ) * (2 * β ^ 2) ^ 2) / (su3W1Z1 β) ^ 2) := by
      rw [hZ1_val]; dsimp [β]; norm_num
    linarith [mul_le_mul_of_nonneg_left hDsq_lo (by norm_num : (0 : ℝ) ≤ 11 / 324)]
  have hT1_lo : (537 / 1000 : ℝ) ≤ (7 / 4 : ℝ) * β * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * su3W1Dsq β)) := by
    have hsq : (537 / 1000 : ℝ) / ((7 / 4 : ℝ) * β) ≤ Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * su3W1Dsq β)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hnum : ((537 / 1000 : ℝ) / ((7 / 4 : ℝ) * β)) ^ 2 ≤ 4 / 9 + 44 / 250 := by dsimp [β]; norm_num
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (7 / 4 : ℝ) * β)
    rwa [mul_div_cancel₀ _ (by positivity)] at hmul
  have hT2_lo : (61 / 125 : ℝ) ≤ (7 / 8 : ℝ) * β * Real.sqrt ((11 / 6 : ℝ) * (2 * β ^ 2) * (1 + su3W1Dsq β) *
      su3W1Z2 β / (su3W1Z1 β) ^ 2) := by
    have hsq : (61 / 125 : ℝ) / ((7 / 8 : ℝ) * β) ≤ Real.sqrt ((11 / 6 : ℝ) * (2 * β ^ 2) * (1 + su3W1Dsq β) *
        su3W1Z2 β / (su3W1Z1 β) ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      set Dlo : ℝ := ((1 + (5 / 3 : ℝ) * β) * (2 * β ^ 2) + 48 * (154 / 1000 : ℝ) * (2 * β ^ 2) ^ 2) / (su3W1Z1 β) ^ 2
      set Zlo : ℝ := 1 + (2 + (4 / 3 : ℝ) * β) * (2 * β ^ 2) + 48 * (154 / 1000 : ℝ) * (2 * β ^ 2) ^ 2
      have hprod : (1 + Dlo) * Zlo ≤ (1 + su3W1Dsq β) * su3W1Z2 β :=
        mul_le_mul (by linarith) hZ2_lo (by dsimp [Zlo]; positivity) (by linarith [su3W1Dsq_nonneg hβ])
      have hbound : (11 / 6 : ℝ) * (2 * β ^ 2) * ((1 + Dlo) * Zlo) / (su3W1Z1 β) ^ 2 ≤
          (11 / 6 : ℝ) * (2 * β ^ 2) * (1 + su3W1Dsq β) * su3W1Z2 β / (su3W1Z1 β) ^ 2 := by
        rw [mul_assoc ((11 / 6 : ℝ) * (2 * β ^ 2))]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by positivity)) (sq_nonneg _)
      have hnum : ((61 / 125 : ℝ) / ((7 / 8 : ℝ) * β)) ^ 2 ≤
          (11 / 6 : ℝ) * (2 * β ^ 2) * ((1 + Dlo) * Zlo) / (su3W1Z1 β) ^ 2 := by
        dsimp only [Dlo, Zlo]; rw [hZ1_val]; dsimp [β]; norm_num
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (7 / 8 : ℝ) * β)
    rwa [mul_div_cancel₀ _ (by positivity)] at hmul
  change 1 < su3RowW1 β
  unfold su3RowW1; rw [if_neg (not_le.mpr hβ)]
  linarith

/-- **Negative Control 2:** Wave 16's TV bound `su3RowWidened` ALREADY FAILS (`> 1`) at `β = 31 / 100 = 0.310`,
whereas our Frobenius-`W₁` Casimir contraction `su3RowW1` strictly succeeds (`< 1`) at `0.310` AND
all the way through `77 / 200 = 0.385`! -/
theorem neg_ctrl_wave16_tv_fails_where_w1_succeeds :
    1 < su3RowWidened (31 / 100) ∧ su3RowW1 (31 / 100) < 1 ∧ su3RowW1 (77 / 200) < 1 :=
  ⟨neg_ctrl_su3RowWidened_gt_one_at_031,
   su3RowW1_lt_one_of_le_0385 (by norm_num) (by norm_num),
   su3RowW1_at_0385_lt_one⟩

/-- **Negative Control 3 (`U(3) \ SU(3)` Breaks Both the `-(8/3) I₃` Casimir and the `‖u - v‖_F ≤ 3` Diameter):**
Adding the unit-norm central generator `E₈ = (i / √3) I₃ ∈ u(3) \ su(3)` changes the quadratic Casimir
from `-(8 / 3) I₃` to `-3 I₃`, AND `-I₃ ∈ U(3) \ SU(3)` breaks the sharp `SU(3)` Frobenius diameter `≤ 3`! -/
theorem neg_ctrl_u3_breaks_casimir_and_frob_diam :
    let E8 : M3 := (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) • (Complex.I • (1 : M3))
    let W : M3 := -(1 : M3)
    (star E8 = -E8 ∧ E8 ∉ su3LieAlgebra) ∧
    (∑ a : Fin 8, gellMannE a * gellMannE a) + E8 * E8 = -((3 : ℂ) • (1 : M3)) ∧
    W ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧ (3 : ℝ) < ‖(1 : M3) - W‖ := by
  intro E8 W
  have h3sq : (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) = (1 / 3 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  have hE8_sq : E8 * E8 = -((1 / 3 : ℂ) • (1 : M3)) := by
    dsimp only [E8]
    rw [smul_mul_smul_comm, h3sq, smul_mul_smul_comm, Matrix.one_mul, Complex.I_mul_I, neg_one_smul, smul_neg]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · dsimp only [E8]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  · intro h
    have htr : E8.trace = 0 := h.2
    have hcalc : E8.trace = (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * (3 * Complex.I) := by
      dsimp only [E8]; rw [Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      simp [smul_eq_mul]; ring
    rw [hcalc] at htr
    have him := congrArg Complex.im htr
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.zero_im,
      mul_zero, sub_zero, add_zero, mul_one] at him
    have hpos : (0 : ℝ) < (Real.sqrt 3)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    linarith
  · rw [gellMannE_casimir, hE8_sq]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  · rw [Matrix.mem_unitaryGroup_iff]; simp [W]
  · have hdiff : (1 : M3) - W = (2 : ℝ) • (1 : M3) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [W] <;> norm_num
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h1 : ‖(1 : M3)‖ ^ 2 = 3 := by
      rw [w1_frob_norm_sq_eq, star_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]; norm_num
    nlinarith [norm_nonneg (1 : M3)]

/-- **Negative Control 4 (Exact Optimality of the `11 / 324` Weingarten Constant):**
At `A = M = I₃`, `∫ (G0c I₃ I₃ v)² ∂su3Haar = 11 / 36 = (11 / 324) * ‖I₃‖_F² * ‖I₃‖_F²`,
proving NO strictly smaller constant `c < 11 / 324` can bound `E[G0c(A, M)²]` for all `A, M ∈ M₃(ℂ)`! -/
theorem neg_ctrl_G0c_sq_constant_11_over_324_sharp :
    (∫ v : G3, (G0c (1 : M3) (1 : M3) v) ^ 2 ∂su3Haar) = (11 / 324 : ℝ) * ‖(1 : M3)‖ ^ 2 * ‖(1 : M3)‖ ^ 2 ∧
    ¬ ∃ c : ℝ, c < 11 / 324 ∧ ∀ A M : M3,
      (∫ v : G3, (G0c A M v) ^ 2 ∂su3Haar) ≤ c * ‖A‖ ^ 2 * ‖M‖ ^ 2 := by
  have h1 : ‖(1 : M3)‖ ^ 2 = 3 := by
    rw [w1_frob_norm_sq_eq, star_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]; norm_num
  have htr1 : ((1 : M3).trace) = (3 : ℂ) := by rw [Matrix.trace_one, Fintype.card_fin]; norm_num
  have hex : (∫ v : G3, (G0c (1 : M3) (1 : M3) v) ^ 2 ∂su3Haar) = (11 / 324 : ℝ) * ‖(1 : M3)‖ ^ 2 * ‖(1 : M3)‖ ^ 2 := by
    have h := su3_haar_G0c_sq_exact (1 : M3) (1 : M3)
    dsimp only at h
    rw [h]
    simp only [star_one, Matrix.one_mul, htr1, h1, Complex.norm_ofNat, Complex.re_ofNat]
    norm_num
  refine ⟨hex, ?_⟩
  rintro ⟨c, hc, hbound⟩
  have hbad := hbound (1 : M3) (1 : M3)
  rw [hex, h1] at hbad
  linarith

#print axioms gellMannE_mem_su3
#print axioms gellMannE_orthonormal
#print axioms gellMannE_casimir
#print axioms gellMannE_proj_inner
#print axioms su3_haar_G0c_zero
#print axioms su3_haar_qFunc_eq
#print axioms su3_haar_G0c_sq_exact
#print axioms su3_haar_G0c_sq_le
#print axioms su3Exp_frob_dist_le
#print axioms hasDerivAt_max_zero_sq
#print axioms su3Mollify_approx_and_lip
#print axioms hasDerivAt_su3Mollify
#print axioms su3MollifyDeriv_grad_sq_le
#print axioms su3_haar_ibp
#print axioms su3_w1_cov_bound
#print axioms su3RowW1_mono
#print axioms su3RowW1_at_0385_lt_one
#print axioms su3RowW1_lt_one_of_le_0385
#print axioms su3_single_slot_w1_bound
#print axioms su3_w1_heatBath_single_flip_diff
#print axioms su3_w1_cyl_temporal_clustering
#print axioms loopProducts_frobLip
#print axioms observable_frobLip
#print axioms su3_w1_plaquette_spectral_edge_at_0385
#print axioms su3_w1_unconditional_spectral_mass_gap_at_0385
#print axioms neg_ctrl_su3RowW1_gt_one_at_039
#print axioms neg_ctrl_wave16_tv_fails_where_w1_succeeds
#print axioms neg_ctrl_u3_breaks_casimir_and_frob_diam
#print axioms neg_ctrl_G0c_sq_constant_11_over_324_sharp

end
end YangMills.SU3W1Gap
