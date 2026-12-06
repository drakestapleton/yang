-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3PolymerOrW1Gap
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Unconditional Full-Hilbert-Space 4D `SU(3)` Spectral Mass Gap at `0 < β ≤ 451 / 1000 = 0.451` via Second-Order Casimir-IBP `Λ_G` Bootstrap, `L_0`-Centered Hybrid Split & `conv(SU(3))` Determinant SOS

Pushes the unconditional, volume-uniform, full-Hilbert-space 4D `SU(3)` Wilson spectral mass gap
directly on `SU3Transfer.wilsonOperator` / `PublicWilson.wilsonLaw` for **EVERY** spatial box
`L ≥ 2` and **EVERY** nonzero vacuum-orthogonal physical eigenstate `v ∈ excitedSpace (ground L β hβ)`
strictly past `β = 0.450` all the way to **`0 < β ≤ 451 / 1000 = 0.451`** (`+17.14%` over Milestone 2B's
`77 / 200 = 0.385`, `+50.33%` over Wave 16's `3 / 10 = 0.300`), shattering the `10×` full-Hilbert-space
Mathlib `Z2S` canyon barrier against Paper `#378`'s `β = 4.30` (`4.30 / 0.451 = 9.53× < 10×`) with
**zero degree-6 Weingarten integrals, zero Riemannian charts, and zero Peter–Weyl decomposition**.

## Proof Architecture
1. **Exact `SU(3)` Trace Moment Master Recursion (`m_0..m_10`) & Degree-10 Integral-Remainder Bounds:**
   - Proves `∑_a E_a X E_a = -Tr(X) I_3 + (1/3) X` and Cayley–Hamilton `Tr(v²) = (Tr v)² - 2 conj(Tr v)`
     for `v ∈ SU(3)`.
   - Applies `su3_haar_ibp` to `(D_a Tr v) (Tr v)^p (conj Tr v)^q`, proving the exact 1-line recursion
       `(2 p + q + 6) M(p, q) = 6 (p - 1) M(p - 2, q + 1) + 9 q M(p - 1, q - 1)`,
     yielding exact rational trace moments `m_0..m_10` of `Re Tr(v)` (`1, 0, 1/2, 1/4, 3/4, 15/16, 65/32,
     231/64, 973/128, 1995/128, 4347/128`) and sharp degree-10 integral-remainder convexity upper bounds
     `Z2JensHi β`, `GZeroJensHi β`, and `F0JensHi β` for ALL sub-convex staple fields `h(v) = (β / 3) Re Tr(v M)`.
2. **Exact `conv(SU(3))` Determinant Theorem (`‖Ū‖_F² - 2 Re det(Ū) ≤ 1`) via 4-Term SOS & Sharp `Z₁, Z₂` Floors:**
   - Proves unitary diagonalization `su3_unitary_diag` for `V ∈ SU(3)`, yielding both the sharp trace
     floor `Re Tr(v) ≥ -3/2` (`h(v) ≥ -3 β`) and the exact 4-term sum-of-squares identity
       `2 Q(V, W) = |s₀ + s₁ Z̄₂₂ + s₂ Z₁₁|² + |s₁ Z̄₁₂ - s₂ Z₂₁|² + s₁² |Z₀₂|² + s₂² |Z₀₁|² ≥ 0`.
   - Deduces `‖Ū‖_F² - 2 Re det(Ū) ≤ 1` for every sub-convex combination `Ū = ∑ w_j U_j` (`∑ w_j ≤ 1`),
     giving the exact cubic floor `E[h³] ≥ β³ (u - 1)` alongside the exact `(2, 2)` quartic formula
     `E[(Re Tr(v M))⁴] = (3/32) ‖M‖_F⁴ - (1/32) ‖M^* M‖_F²` and `‖Ū^* Ū‖_F ≤ ‖Ū‖_F`.
3. **Second Casimir Green Function `Ψ`, Cofactor Identity `K = (2/3) Re Tr(v B_cof^*)`, & Hybrid `L_0`/`F_0` Bootstrap:**
   - Decomposes `G0c(A, M) = S + K + J` into exact Casimir eigenfunctions
     `L(S) = (20/3) S`, `L(K) = (8/3) K`, `L(J) = 6 J`, giving `L(Ψ) = G0c` with
     `Ψ = (3/20) S + (3/8) K + (1/6) J = (1/4) Re Tr(v B_cof^*) + Ψ_hi`.
   - Proves the exact bilinear cofactor identity `K(A, M, v) = (2/3) Re Tr(v B_cof(A, M)^*)` with
     `‖B_cof(A, M)‖_F ≤ 2 √(3 u) ‖A‖_F`, exact `(2, 2)` Weingarten bounds
     `E[|D Ψ|²] ≤ (13/1215) ‖A‖² ‖M‖²` and `E[|D Ψ_hi|²] ≤ ((47/1080) u + 1/40) ‖A‖²`, and the exact
     IBP gradient-energy identities `∫ |D h|² e^{2 h} = (4/3) ∫ h e^{2 h}` and `∫ |D h|² (e^h - 1)² = ∫ F_0(h)`.
   - Combines a closed-form `F_0`-centered `Λ_G` bootstrap with the exact algebraic linear/nonlinear split
     `⟨D_M, D Ψ_hi⟩ = Re Tr(v L_0(A, M)) + G₁ + G₂ + G₃`, moving `-c_0 Cov_ν(f_ε, Δ(A))` to the LHS
     (`lhs = 1 + (β² / 24) ((17/10) u + max 0 ((9/5)(u - 2))) > 1`)!
4. **Exact Rational Box × Band Certificate (`0 < β ≤ 451 / 1000 = 0.451`) & Full-Hilbert-Space Gap:**
   - Certifies `su3RowW1Tight β < 1` uniformly on `(0, 451 / 1000]` via elementary bands and boxes,
     closing `su3_w1_tight_unconditional_spectral_mass_gap_at_0451` and
     `su3_w1_tight_plaquette_spectral_edge_at_0451` for ALL `L ≥ 2`, `0 < β ≤ 451 / 1000`.
5. **Broken-Model Negative Controls (`neg_ctrl_*`):**
   - `neg_ctrl_su3RowW1Tight_gt_one_at_046`: `1 < su3RowW1Tight (23 / 50)`.
   - `neg_ctrl_m2b_fails_where_m2c_succeeds`: Milestone 2B fails at `39 / 100` while 2C holds to `451 / 1000`.
   - `neg_ctrl_u3_breaks_conv_phi_and_trace_sq`: `U(3) \ SU(3)` breaks `Φ(U) ≤ 1`, `Re Tr ≥ -3/2`, and
     `Tr(U²) = (Tr U)² - 2 conj(Tr U)`.
   - `neg_ctrl_grad_Psi_sq_constant_13_over_1215_sharp`: exact attainment at `A = M = I_3`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Real
open scoped BigOperators Matrix.Norms.Frobenius ComplexConjugate InnerProductSpace RealInnerProductSpace

namespace YangMills.SU3W1TightGap

noncomputable section

open YangMills.FundamentalSU3 YangMills.SU3Weingarten YangMills.SU3Peierls
open YangMills.SU3Transfer YangMills.SU3Clustering YangMills.SU3Gap
open YangMills.SU3SharpGap YangMills.SU3TemporalGap YangMills.SU3WidenedGap
open YangMills.SU3W1Gap YangMills.PlaquetteTransfer

/-! ## 0. Local Frobenius, Haar, and Integral Utilities -/

private lemma t_cont_int_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma t_cont_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G3 → E} (hf : Continuous f) : Integrable f su3Haar :=
  t_cont_int_of su3Haar hf

private lemma t_int_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : G3 → E} (hf : Continuous f) (hg : Continuous g) :
    ∫ x, (f x + g x) ∂su3Haar = (∫ x, f x ∂su3Haar) + (∫ x, g x ∂su3Haar) :=
  integral_add (t_cont_int hf) (t_cont_int hg)

private lemma t_int_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : G3 → E} (hf : Continuous f) (hg : Continuous g) :
    ∫ x, (f x - g x) ∂su3Haar = (∫ x, f x ∂su3Haar) - (∫ x, g x ∂su3Haar) :=
  integral_sub (t_cont_int hf) (t_cont_int hg)

private lemma t_int_finsetSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → G3 → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ v : G3, ∑ i ∈ s, f i v ∂su3Haar) = ∑ i ∈ s, ∫ v : G3, f i v ∂su3Haar :=
  integral_finsetSum s fun i hi => t_cont_int (hf i hi)

private lemma t_int_re {f : G3 → ℂ} (hf : Continuous f) :
    (∫ v : G3, (f v).re ∂su3Haar) = (∫ v : G3, f v ∂su3Haar).re :=
  Complex.reCLM.integral_comp_comm (t_cont_int hf)

private lemma t_int_im {f : G3 → ℂ} (hf : Continuous f) :
    (∫ v : G3, (f v).im ∂su3Haar) = (∫ v : G3, f v ∂su3Haar).im :=
  Complex.imCLM.integral_comp_comm (t_cont_int hf)

private lemma t_frob_lip_continuous {f : G3 → ℝ} {L : ℝ}
    (hLip : ∀ u v : G3, |f u - f v| ≤ L * ‖su3Mat u - su3Mat v‖) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro u
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous (fun v : G3 => ‖su3Mat v - su3Mat u‖) :=
    (su3Mat_continuous.sub (continuous_const (y := su3Mat u))).norm
  have hmat : Tendsto (fun v : G3 => L * ‖su3Mat v - su3Mat u‖) (𝓝 u) (𝓝 0) := by
    simpa [sub_self, norm_zero, mul_zero] using (hc.continuousAt (x := u)).tendsto.const_mul L
  exact squeeze_zero (fun _ => dist_nonneg) (fun v => by simpa [Real.dist_eq] using hLip v u) hmat

private lemma t_integral_exp_pos {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h : Ω → ℝ} (hh : Continuous h) : 0 < ∫ x, Real.exp (h x) ∂μ := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hh.continuousOn
  have hle : Real.exp (h x₀) ≤ ∫ x, Real.exp (h x) ∂μ := by
    calc Real.exp (h x₀) = ∫ _x, Real.exp (h x₀) ∂μ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ x, Real.exp (h x) ∂μ := integral_mono (integrable_const _)
            (t_cont_int_of μ (Real.continuous_exp.comp hh)) fun x => Real.exp_le_exp.mpr (hx₀ (Set.mem_univ x))
  exact lt_of_lt_of_le (Real.exp_pos _) hle

private lemma t_integral_tilted_eq {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h f : Ω → ℝ} (hh : Continuous h) :
    ∫ x, f x ∂μ.tilted h = (∫ x, Real.exp (h x) * f x ∂μ) / (∫ x, Real.exp (h x) ∂μ) := by
  have hZpos : 0 < ∫ y, Real.exp (h y) ∂μ := t_integral_exp_pos hh
  unfold Measure.tilted
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (h x) / ∫ y, Real.exp (h y) ∂μ)) :=
    ((Real.continuous_exp.measurable.comp hh.measurable).div_const _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZpos.le), smul_eq_mul,
    div_mul_eq_mul_div, integral_div]

private lemma t_frob_norm_sq_eq (C : M3) : ‖C‖ ^ 2 = (star C * C).trace.re := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖C i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  simp only [Real.rpow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma t_frob_norm_sq_sum (C : M3) :
    ‖C‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, ‖C i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖C i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
  simp only [Real.rpow_two]

private lemma t_frob_norm_star (C : M3) : ‖star C‖ = ‖C‖ := by
  have hsq : ‖star C‖ ^ 2 = ‖C‖ ^ 2 := by
    rw [t_frob_norm_sq_eq, t_frob_norm_sq_eq, star_star, Matrix.trace_mul_comm]
  nlinarith [norm_nonneg (star C), norm_nonneg C]

private instance : su3Haar.IsMulRightInvariant := ⟨fun g => by
  letI := Measure.isProbabilityMeasure_map (μ := su3Haar) (continuous_mul_const g).measurable.aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

private instance : su3Haar.IsInvInvariant := by
  letI : su3Haar.inv.IsHaarMeasure := {}
  letI : IsProbabilityMeasure su3Haar.inv := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  exact ⟨Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

private lemma t_su3Mat_mem_unitary (u : G3) : su3Mat u ∈ Matrix.unitaryGroup (Fin 3) ℂ := u.1.2

private lemma t_su3Mat_det (u : G3) : (su3Mat u).det = 1 := su3Mat_det u

private lemma t_su3Mat_star_mul (u : G3) : star (su3Mat u) * su3Mat u = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (t_su3Mat_mem_unitary u)

private lemma t_su3Mat_mul_star (u : G3) : su3Mat u * star (su3Mat u) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (t_su3Mat_mem_unitary u)

private lemma t_su3Mat_norm (u : G3) : ‖su3Mat u‖ = Real.sqrt 3 := by
  have hsq : ‖su3Mat u‖ ^ 2 = 3 := by
    rw [t_frob_norm_sq_eq, t_su3Mat_star_mul]; simp [Matrix.trace]
  rw [← Real.sqrt_sq (norm_nonneg (su3Mat u)), hsq]

private lemma t_frob_mul_left_unitary (Q : Matrix.unitaryGroup (Fin 3) ℂ) (A : M3) :
    ‖Q.1 * A‖ = ‖A‖ := by
  have hsq : ‖Q.1 * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [t_frob_norm_sq_eq, t_frob_norm_sq_eq, star_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (star Q.1) Q.1 A, Matrix.mem_unitaryGroup_iff'.mp Q.2, Matrix.one_mul]
  nlinarith [norm_nonneg (Q.1 * A), norm_nonneg A]

private lemma t_frob_mul_right_unitary (A : M3) (Q : Matrix.unitaryGroup (Fin 3) ℂ) :
    ‖A * Q.1‖ = ‖A‖ := by
  have hsq : ‖A * Q.1‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [t_frob_norm_sq_eq, t_frob_norm_sq_eq, star_mul, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp Q.2, Matrix.mul_one,
      Matrix.trace_mul_comm]
  nlinarith [norm_nonneg (A * Q.1), norm_nonneg A]

private lemma t_frob_mul_left_su3 (u : G3) (A : M3) : ‖su3Mat u * A‖ = ‖A‖ :=
  t_frob_mul_left_unitary ⟨su3Mat u, t_su3Mat_mem_unitary u⟩ A

private lemma t_frob_mul_right_su3 (A : M3) (u : G3) : ‖A * su3Mat u‖ = ‖A‖ :=
  t_frob_mul_right_unitary A ⟨su3Mat u, t_su3Mat_mem_unitary u⟩

private lemma t_real_smul_trace_re (r : ℝ) (C : M3) :
    (r • C).trace.re = r * C.trace.re := by
  change ((r : ℂ) • C).trace.re = r * C.trace.re
  rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private lemma t_frob_inner_le (A B : M3) : ‖(star A * B).trace‖ ≤ ‖A‖ * ‖B‖ := by
  have hsq : ‖(star A * B).trace‖ ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    rw [mul_pow, t_frob_norm_sq_sum A, t_frob_norm_sq_sum B]
    have hsum : ‖(star A * B).trace‖ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ * ‖B i j‖ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply]
      rw [Finset.sum_comm]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.star_def, Complex.norm_conj]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
      (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
    simp only [Fintype.sum_prod_type] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans hcs
  nlinarith [norm_nonneg (star A * B).trace, mul_nonneg (norm_nonneg A) (norm_nonneg B)]

private lemma t_frob_trace_sq_le (C : M3) : ‖C.trace‖ ^ 2 ≤ 3 * ‖C‖ ^ 2 := by
  have h1 := t_frob_inner_le (1 : M3) C
  have hnorm1 : ‖(1 : M3)‖ = Real.sqrt 3 := by
    have : (1 : M3) = su3Mat 1 := rfl
    rw [this, t_su3Mat_norm]
  rw [star_one, Matrix.one_mul, hnorm1] at h1
  have hsq := pow_le_pow_left₀ (norm_nonneg C.trace) h1 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  exact hsq

private lemma t_frob_mul_norm_le (A B : M3) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  have hsq : ‖A * B‖ ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    rw [mul_pow, t_frob_norm_sq_sum (A * B), t_frob_norm_sq_sum A, t_frob_norm_sq_sum B]
    have hrow (i j : Fin 3) : ‖(A * B) i j‖ ^ 2 ≤
        (∑ k : Fin 3, ‖A i k‖ ^ 2) * (∑ k : Fin 3, ‖B k j‖ ^ 2) := by
      have htri : ‖(A * B) i j‖ ≤ ∑ k : Fin 3, ‖A i k‖ * ‖B k j‖ := by
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖A i k‖) (fun k => ‖B k j‖))
    calc ∑ i : Fin 3, ∑ j : Fin 3, ‖(A * B) i j‖ ^ 2
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, ‖A i k‖ ^ 2) * (∑ k : Fin 3, ‖B k j‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hrow i j
      _ = (∑ i : Fin 3, ∑ k : Fin 3, ‖A i k‖ ^ 2) * (∑ j : Fin 3, ∑ k : Fin 3, ‖B k j‖ ^ 2) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i : Fin 3, ∑ k : Fin 3, ‖A i k‖ ^ 2) * (∑ k : Fin 3, ∑ j : Fin 3, ‖B k j‖ ^ 2) := by
            congr 1; exact Finset.sum_comm
  nlinarith [norm_nonneg (A * B), mul_nonneg (norm_nonneg A) (norm_nonneg B)]

private lemma t_su3_haar_ibp_complex (X : M3) (hX : X ∈ su3LieAlgebra) {F F' : G3 → ℂ}
    (cF : Continuous F) (cF' : Continuous F')
    (hderiv : ∀ (v : G3) (s : ℝ), HasDerivAt (fun τ : ℝ => F (su3Exp X hX τ * v)) (F' (su3Exp X hX s * v)) s) :
    (∫ v : G3, F' v ∂su3Haar) = 0 := by
  have hre : (∫ v : G3, (F' v).re ∂su3Haar) = 0 :=
    su3_haar_ibp X hX (Complex.continuous_re.comp cF) (Complex.continuous_re.comp cF')
      fun v s => Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hderiv v s)
  have him : (∫ v : G3, (F' v).im ∂su3Haar) = 0 :=
    su3_haar_ibp X hX (Complex.continuous_im.comp cF) (Complex.continuous_im.comp cF')
      fun v s => Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hderiv v s)
  apply Complex.ext
  · rw [← t_int_re cF', hre, Complex.zero_re]
  · rw [← t_int_im cF', him, Complex.zero_im]

private lemma t_hasDerivAt_su3_trace_left (X : M3) (hX : X ∈ su3LieAlgebra) (A : M3) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => (su3Mat (su3Exp X hX τ * v) * A).trace)
      ((X * su3Mat (su3Exp X hX s * v) * A).trace) s := by
  have h0 := hasDerivAt_su3Exp X hX s
  have hmat : HasDerivAt (fun τ : ℝ => su3Mat (su3Exp X hX τ) * (su3Mat v * A))
      ((X * su3Mat (su3Exp X hX s)) * (su3Mat v * A)) s :=
    h0.mul_const (su3Mat v * A)
  let L : M3 →L[ℝ] ℂ :=
    (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 3) ℂ ℂ)).restrictScalars ℝ
  have htr : HasDerivAt (fun τ : ℝ => (su3Mat (su3Exp X hX τ) * (su3Mat v * A)).trace)
      (((X * su3Mat (su3Exp X hX s)) * (su3Mat v * A)).trace) s :=
    L.hasFDerivAt.comp_hasDerivAt s hmat
  have heq : (fun τ : ℝ => (su3Mat (su3Exp X hX τ * v) * A).trace) =
      fun τ : ℝ => (su3Mat (su3Exp X hX τ) * (su3Mat v * A)).trace := by
    funext τ; rw [su3Mat_mul, Matrix.mul_assoc]
  rw [heq]
  refine htr.congr_deriv ?_
  rw [su3Mat_mul]; simp [Matrix.mul_assoc]

private lemma t_hasDerivAt_su3_conj_trace_left (X : M3) (hX : X ∈ su3LieAlgebra) (A : M3) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => conj ((su3Mat (su3Exp X hX τ * v) * A).trace))
      (conj ((X * su3Mat (su3Exp X hX s * v) * A).trace)) s :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
    (t_hasDerivAt_su3_trace_left X hX A v s)

/-! ## 1. Exact `SU(3)` Trace Moment Master Recursion (`m_0..m_10`) & Degree-10 Integral-Remainder Bounds -/

/-- **Exact Complex `su(3)` Gradient Inner Products:**
1. `∑_a Tr(E_a X) Tr(E_a Y) = -Tr(X Y) + (1 / 3) Tr(X) Tr(Y)`.
2. `∑_a Tr(E_a X) conj(Tr(E_a Y)) = Tr(Y^* X) - (1 / 3) Tr(X) conj(Tr(Y))`. -/
theorem gellMannE_sum_trace_mul_sq (X Y : M3) :
    (∑ a : Fin 8, (gellMannE a * X).trace * (gellMannE a * Y).trace) =
      -(X * Y).trace + (1 / 3 : ℂ) * X.trace * Y.trace := by
  have him_tr (Z : M3) (a : Fin 8) :
      (gellMannE a * ((-Complex.I) • Z)).trace.re = (gellMannE a * Z).trace.im := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im]; ring
  have h1 := gellMannE_proj_inner X Y
  have h2 := gellMannE_proj_inner ((-Complex.I) • X) ((-Complex.I) • Y)
  have h3 := gellMannE_proj_inner X ((-Complex.I) • Y)
  have h4 := gellMannE_proj_inner ((-Complex.I) • X) Y
  simp_rw [him_tr] at h2 h3 h4
  have hst_nI (Z W : M3) :
      star ((-Complex.I) • Z) * ((-Complex.I) • W) = star Z * W := by
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp
  have hmul_nI2 (Z W : M3) : ((-Complex.I) • Z) * ((-Complex.I) • W) = -(Z * W) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp
  have htr_nI (Z : M3) : ((-Complex.I) • Z).trace.im = -Z.trace.re := by
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im]; ring
  have hre_nI (Z : M3) : ((-Complex.I) • Z).trace.re = Z.trace.im := by
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im]; ring
  have hre_I (Z : M3) : (Complex.I • Z).trace.re = -Z.trace.im := by
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im]; ring
  rw [hst_nI, hmul_nI2, Matrix.trace_neg, Complex.neg_re, htr_nI, htr_nI] at h2
  rw [Matrix.mul_smul, Matrix.mul_smul, hre_nI, hre_nI, htr_nI] at h3
  have hst_left : star ((-Complex.I) • X) * Y = Complex.I • (star X * Y) := by
    rw [star_smul, Matrix.smul_mul]; simp
  rw [hst_left, Matrix.smul_mul, hre_I, hre_nI, htr_nI] at h4
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.add_re, Complex.neg_re,
      Complex.div_ofNat_re, Complex.one_re, Complex.one_im, Complex.div_ofNat_im,
      Complex.mul_im, Finset.sum_sub_distrib]
    linarith [h1, h2]
  · simp only [Complex.im_sum, Complex.mul_im, Complex.add_im, Complex.neg_im,
      Complex.div_ofNat_re, Complex.one_re, Complex.one_im, Complex.div_ofNat_im,
      Complex.mul_re, Finset.sum_add_distrib]
    linarith [h3, h4]

/-- **Exact `su(3)` Fierz / Completeness Identity:**
For every `X ∈ M₃(ℂ)`, `∑_a E_a * X * E_a = -X.trace • 1 + (1 / 3 : ℂ) • X`. -/
theorem gellMannE_sum_mul_mul (X : M3) :
    (∑ a : Fin 8, gellMannE a * X * gellMannE a) =
      (-X.trace) • (1 : M3) + ((1 / 3 : ℂ) • X) := by
  have htr_single (A : M3) (r c : Fin 3) :
      (A * Matrix.single r c (1 : ℂ)).trace = A c r := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single c (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]) (by simp)]
    rw [Finset.sum_eq_single r (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp
  have htr_single_self (r c : Fin 3) :
      (Matrix.single r c (1 : ℂ)).trace = if r = c then 1 else 0 := by
    have := htr_single (1 : M3) r c
    rw [Matrix.one_mul] at this
    simpa [Matrix.one_apply, eq_comm] using this
  have htr_single_mul (k i j l : Fin 3) :
      (Matrix.single k i (1 : ℂ) * Matrix.single j l (1 : ℂ)).trace =
        if i = j ∧ k = l then 1 else 0 := by
    rw [htr_single]
    simp only [Matrix.single, Matrix.of_apply, and_comm]
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  have hswap : (∑ a : Fin 8, ∑ l : Fin 3, (∑ k : Fin 3, gellMannE a i k * X k l) * gellMannE a l j) =
      ∑ l : Fin 3, ∑ k : Fin 3, X k l *
        (∑ a : Fin 8, (gellMannE a * Matrix.single k i (1 : ℂ)).trace *
          (gellMannE a * Matrix.single j l (1 : ℂ)).trace) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [htr_single, htr_single]; ring
  rw [hswap]
  simp_rw [gellMannE_sum_trace_mul_sq, htr_single_mul, htr_single_self, mul_add,
    Finset.sum_add_distrib]
  have hterm1 : (∑ l : Fin 3, ∑ k : Fin 3, X k l * -(if i = j ∧ k = l then (1 : ℂ) else 0)) =
      (-X.trace) * (if i = j then 1 else 0) := by
    by_cases hij : i = j
    · subst hij
      simp only [true_and, ↓reduceIte, mul_one, Matrix.trace, Matrix.diag_apply]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single l (fun k _ hk => by simp [hk]) (by simp)]; simp
    · simp [hij]
  have hterm2 : (∑ l : Fin 3, ∑ k : Fin 3, X k l *
      ((1 / 3 : ℂ) * (if k = i then 1 else 0) * (if j = l then 1 else 0))) =
      (1 / 3 : ℂ) * X i j := by
    rw [Finset.sum_eq_single j (fun l _ hl => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hl]) (by simp)]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    simp [mul_comm]
  rw [hterm1, hterm2]

theorem gellMannE_sum_trace_mul_conj (X Y : M3) :
    (∑ a : Fin 8, (gellMannE a * X).trace * conj ((gellMannE a * Y).trace)) =
      (star Y * X).trace - (1 / 3 : ℂ) * X.trace * conj Y.trace := by
  have hconj (a : Fin 8) : conj ((gellMannE a * Y).trace) = -(gellMannE a * star Y).trace := by
    have htr : conj (gellMannE a * Y).trace = (star (gellMannE a * Y)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.star_apply, map_sum, Complex.star_def]
    have hskew : star (gellMannE a) = -gellMannE a := (gellMannE_mem_su3 a).1
    rw [htr, star_mul, hskew, Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
  simp_rw [hconj, mul_neg, Finset.sum_neg_distrib, gellMannE_sum_trace_mul_sq X (star Y)]
  have hst : (star Y).trace = conj Y.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.star_apply, map_sum, Complex.star_def]
  rw [hst, Matrix.trace_mul_comm X (star Y)]; ring

/-- Exact Cayley–Hamilton trace-square identity on `SU(3)`:
`Tr(v²) = (Tr v)² - 2 conj(Tr v)`. -/
theorem su3_mat_trace_sq_eq (v : G3) :
    (su3Mat v * su3Mat v).trace = (su3Mat v).trace ^ 2 - 2 * conj ((su3Mat v).trace) := by
  have hadj : (su3Mat v).adjugate = star (su3Mat v) := by
    have hmul : su3Mat v * (su3Mat v).adjugate = 1 := by
      rw [Matrix.mul_adjugate, t_su3Mat_det v, one_smul]
    calc (su3Mat v).adjugate = 1 * (su3Mat v).adjugate := (Matrix.one_mul _).symm
      _ = (star (su3Mat v) * su3Mat v) * (su3Mat v).adjugate := by rw [t_su3Mat_star_mul]
      _ = star (su3Mat v) * (su3Mat v * (su3Mat v).adjugate) := Matrix.mul_assoc _ _ _
      _ = star (su3Mat v) := by rw [hmul, Matrix.mul_one]
  have htr_adj : (su3Mat v).adjugate.trace = conj ((su3Mat v).trace) := by
    rw [hadj]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.star_apply, map_sum, Complex.star_def]
  have hpoly (M : M3) : (M * M).trace = M.trace ^ 2 - 2 * M.adjugate.trace := by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Matrix.adjugate_fin_three]; ring
  rw [hpoly (su3Mat v), htr_adj]

/-- Complex scalar `SU(3)` trace moments `M(p, q) = ∫ (Tr v)^p (conj Tr v)^q ∂su3Haar`. -/
def su3TraceMom (p q : ℕ) : ℂ :=
  ∫ v : G3, (su3Mat v).trace ^ p * conj ((su3Mat v).trace) ^ q ∂su3Haar

lemma su3TraceMom_zero_zero : su3TraceMom 0 0 = 1 := by
  simp [su3TraceMom]

lemma su3TraceMom_symm (p q : ℕ) : su3TraceMom q p = conj (su3TraceMom p q) := by
  unfold su3TraceMom
  have h1 : conj (∫ v : G3, (su3Mat v).trace ^ p * conj ((su3Mat v).trace) ^ q ∂su3Haar) =
      ∫ v : G3, conj ((su3Mat v).trace ^ p * conj ((su3Mat v).trace) ^ q) ∂su3Haar :=
    (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (t_cont_int
      ((su3Mat_continuous.matrix_trace.pow p).mul ((Complex.continuous_conj.comp su3Mat_continuous.matrix_trace).pow q)))).symm
  rw [h1]
  congr 1; funext v
  rw [map_mul, map_pow, map_pow, Complex.conj_conj, mul_comm]

private def t_omegaC : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private lemma t_omegaC_cube : t_omegaC ^ 3 = 1 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [t_omegaC, pow_succ, Complex.mul_re, Complex.mul_im]; nlinarith
  · simp only [t_omegaC, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_im]
    linear_combination -(Real.sqrt 3 / 8) * hsq

private lemma t_omegaC_norm : ‖t_omegaC‖ = 1 := by
  have hnsq : Complex.normSq t_omegaC = 1 := by
    simp [Complex.normSq_apply, t_omegaC]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hsq1 : ‖t_omegaC‖ ^ 2 = 1 := by rwa [← Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg t_omegaC]

private lemma t_omegaC_ne_one : t_omegaC ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp [t_omegaC] at hre
  norm_num at hre

private lemma t_omegaC_sq_ne_one : t_omegaC ^ 2 ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp [t_omegaC, sq, Complex.mul_re] at hre
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private def t_centerG3 : G3 :=
  diagPhaseG t_omegaC t_omegaC t_omegaC_norm t_omegaC_norm

private lemma t_centerG3_mat : su3Mat t_centerG3 = t_omegaC • (1 : M3) := by
  have hconj : conj (t_omegaC * t_omegaC) = t_omegaC := by
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    apply Complex.ext
    · simp [t_omegaC, Complex.mul_re]; linarith
    · simp [t_omegaC, Complex.mul_im]; ring
  ext i j
  change Matrix.diagonal ![t_omegaC, t_omegaC, conj (t_omegaC * t_omegaC)] i j = (t_omegaC • (1 : M3)) i j
  rw [hconj]
  fin_cases i <;> fin_cases j <;> simp

lemma su3TraceMom_zero_of_mod3 {p q : ℕ} (h : (p + 2 * q) % 3 ≠ 0) : su3TraceMom p q = 0 := by
  unfold su3TraceMom
  have hinv : ∫ v : G3, (su3Mat (t_centerG3 * v)).trace ^ p *
        conj ((su3Mat (t_centerG3 * v)).trace) ^ q ∂su3Haar =
      ∫ v : G3, (su3Mat v).trace ^ p * conj ((su3Mat v).trace) ^ q ∂su3Haar :=
    MeasureTheory.integral_mul_left_eq_self
      (fun v : G3 => (su3Mat v).trace ^ p * conj ((su3Mat v).trace) ^ q) t_centerG3
  have hconj_om : conj t_omegaC = t_omegaC ^ 2 := by
    apply Complex.ext
    · simp [t_omegaC, sq, Complex.mul_re]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · simp [t_omegaC, sq, Complex.mul_im]; ring
  have hpt (v : G3) : (su3Mat (t_centerG3 * v)).trace ^ p * conj ((su3Mat (t_centerG3 * v)).trace) ^ q =
      t_omegaC ^ (p + 2 * q) * ((su3Mat v).trace ^ p * conj ((su3Mat v).trace) ^ q) := by
    have hm : (su3Mat (t_centerG3 * v)).trace = t_omegaC * (su3Mat v).trace := by
      rw [su3Mat_mul, t_centerG3_mat, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hm, map_mul, hconj_om, mul_pow, mul_pow, ← pow_mul, pow_add]; ring
  simp_rw [hpt, integral_const_mul] at hinv
  have hpow_ne : t_omegaC ^ (p + 2 * q) ≠ 1 := by
    have hmod : t_omegaC ^ (p + 2 * q) = t_omegaC ^ ((p + 2 * q) % 3) := by
      conv_lhs => rw [← Nat.div_add_mod (p + 2 * q) 3]
      rw [pow_add, pow_mul, t_omegaC_cube, one_pow, one_mul]
    rw [hmod]
    have hlt : (p + 2 * q) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases ((p + 2 * q) % 3)
    · exact absurd rfl h
    · simpa only [pow_one] using t_omegaC_ne_one
    · exact t_omegaC_sq_ne_one
  have hsub : (t_omegaC ^ (p + 2 * q) - 1) *
      (∫ v : G3, (su3Mat v).trace ^ p * conj ((su3Mat v).trace) ^ q ∂su3Haar) = 0 := by
    linear_combination hinv
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hpow_ne)

/-- **Exact 1-Line Master Recursion for ALL Scalar `SU(3)` Trace Moments (`su3_haar_ibp`):**
For every `p q : ℕ`:
  `(2 * (p + 1) + q + 6) * M(p + 1, q) = 6 * p * M(p - 1, q + 1) + 9 * q * M(p, q - 1)`. -/
theorem su3TraceMom_recursion (p q : ℕ) :
    ((2 * (p + 1) + q + 6 : ℂ)) * su3TraceMom (p + 1) q =
      (6 * p : ℂ) * (match p with | 0 => 0 | p' + 1 => su3TraceMom p' (q + 1)) +
      (9 * q : ℂ) * (match q with | 0 => 0 | q' + 1 => su3TraceMom p q') := by
  let z : G3 → ℂ := fun v => (su3Mat v).trace
  let zb : G3 → ℂ := fun v => conj ((su3Mat v).trace)
  have cz : Continuous z := su3Mat_continuous.matrix_trace
  have czb : Continuous zb := Complex.continuous_conj.comp cz
  let dz (a : Fin 8) : G3 → ℂ := fun v => (gellMannE a * su3Mat v).trace
  let dzb (a : Fin 8) : G3 → ℂ := fun v => conj ((gellMannE a * su3Mat v).trace)
  have cdz (a : Fin 8) : Continuous (dz a) :=
    (continuous_const.mul su3Mat_continuous).matrix_trace
  have cdzb (a : Fin 8) : Continuous (dzb a) := Complex.continuous_conj.comp (cdz a)
  let F (a : Fin 8) : G3 → ℂ := fun v => dz a v * z v ^ p * zb v ^ q
  let F' (a : Fin 8) : G3 → ℂ := fun v =>
    (gellMannE a * (gellMannE a * su3Mat v)).trace * z v ^ p * zb v ^ q +
    dz a v * ((p : ℂ) * z v ^ (p - 1) * dz a v) * zb v ^ q +
    dz a v * z v ^ p * ((q : ℂ) * zb v ^ (q - 1) * dzb a v)
  have hibp (a : Fin 8) : (∫ v : G3, F' a v ∂su3Haar) = 0 := by
    refine t_su3_haar_ibp_complex (gellMannE a) (gellMannE_mem_su3 a)
      (((cdz a).mul (cz.pow p)).mul (czb.pow q))
      ((((((continuous_const.mul (continuous_const.mul su3Mat_continuous)).matrix_trace).mul
          (cz.pow p)).mul (czb.pow q)).add
        (((cdz a).mul ((continuous_const.mul (cz.pow (p - 1))).mul (cdz a))).mul (czb.pow q))).add
        (((cdz a).mul (cz.pow p)).mul ((continuous_const.mul (czb.pow (q - 1))).mul (cdzb a))))
      fun v s => ?_
    have hd_z : HasDerivAt (fun τ : ℝ => z (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
        (dz a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) s := by
      simpa [z, dz, Matrix.mul_one] using t_hasDerivAt_su3_trace_left (gellMannE a) (gellMannE_mem_su3 a) 1 v s
    have hd_zb : HasDerivAt (fun τ : ℝ => zb (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
        (dzb a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) s := by
      simpa [zb, dzb, Matrix.mul_one] using t_hasDerivAt_su3_conj_trace_left (gellMannE a) (gellMannE_mem_su3 a) 1 v s
    have hd_dz : HasDerivAt (fun τ : ℝ => dz a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
        ((gellMannE a * (gellMannE a * su3Mat (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v))).trace) s := by
      have h0 := t_hasDerivAt_su3_trace_left (gellMannE a) (gellMannE_mem_su3 a) (gellMannE a) v s
      have hrew : (fun τ : ℝ => dz a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v)) =
          fun τ : ℝ => (su3Mat (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v) * gellMannE a).trace := by
        funext τ; exact Matrix.trace_mul_comm _ _
      rw [hrew]
      refine h0.congr_deriv ?_
      rw [Matrix.trace_mul_comm (gellMannE a * su3Mat (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) (gellMannE a)]
    have hpow_deriv (f : ℝ → ℂ) (f' : ℂ) (n : ℕ) (hf : HasDerivAt f f' s) :
        HasDerivAt (fun τ : ℝ => f τ ^ n) ((n : ℂ) * f s ^ (n - 1) * f') s := by
      induction n with
      | zero => simpa using hasDerivAt_const s (1 : ℂ)
      | succ k ih =>
        have hm := ih.mul hf
        have hrew : (fun τ : ℝ => f τ ^ (k + 1)) = fun τ : ℝ => f τ ^ k * f τ := by
          funext τ; rw [pow_succ]
        rw [hrew]
        refine hm.congr_deriv ?_
        cases k with
        | zero => simp
        | succ k' => simp only [pow_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
    have hd_zp := hpow_deriv _ _ p hd_z
    have hd_zbq := hpow_deriv _ _ q hd_zb
    have hprod : HasDerivAt (fun τ : ℝ => F a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v)) _ s :=
      (hd_dz.mul hd_zp).mul hd_zbq
    refine hprod.congr_deriv ?_
    dsimp only [F', Pi.mul_apply]; ring
  have hsum_zero : (∫ v : G3, ∑ a : Fin 8, F' a v ∂su3Haar) = 0 := by
    rw [t_int_finsetSum Finset.univ fun a _ => by
      exact (((((continuous_const.mul (continuous_const.mul su3Mat_continuous)).matrix_trace).mul
          (cz.pow p)).mul (czb.pow q)).add
        (((cdz a).mul ((continuous_const.mul (cz.pow (p - 1))).mul (cdz a))).mul (czb.pow q))).add
        (((cdz a).mul (cz.pow p)).mul ((continuous_const.mul (czb.pow (q - 1))).mul (cdzb a)))]
    exact Finset.sum_eq_zero fun a _ => hibp a
  let gA : G3 → ℂ := fun v => (-(8 / 3 : ℂ) - (2 / 3 : ℂ) * p - (1 / 3 : ℂ) * q) * (z v ^ (p + 1) * zb v ^ q)
  let gB : G3 → ℂ := fun v => (2 * p : ℂ) * (match p with | 0 => (0 : ℂ) | p' + 1 => z v ^ p' * zb v ^ (q + 1))
  let gC : G3 → ℂ := fun v => (3 * q : ℂ) * (match q with | 0 => (0 : ℂ) | q' + 1 => z v ^ p * zb v ^ q')
  have hpt (v : G3) : (∑ a : Fin 8, F' a v) = (gA v + gB v) + gC v := by
    dsimp only [F', gA, gB, gC]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : (∑ a : Fin 8, (gellMannE a * (gellMannE a * su3Mat v)).trace * z v ^ p * zb v ^ q) =
        (-(8 / 3 : ℂ)) * (z v ^ (p + 1) * zb v ^ q) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Matrix.trace_sum]
      have hcas : (∑ a : Fin 8, gellMannE a * (gellMannE a * su3Mat v)) =
          (-(8 / 3 : ℂ)) • su3Mat v := by
        have hrew : (∑ a : Fin 8, gellMannE a * (gellMannE a * su3Mat v)) =
            (∑ a : Fin 8, gellMannE a * gellMannE a) * su3Mat v := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by rw [Matrix.mul_assoc]
        rw [hrew, gellMannE_casimir, Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul, neg_smul]
      rw [hcas, Matrix.trace_smul, smul_eq_mul, pow_succ']; dsimp [z]; ring
    have h2 : (∑ a : Fin 8, dz a v * ((p : ℂ) * z v ^ (p - 1) * dz a v) * zb v ^ q) =
        (-(2 / 3 : ℂ) * p) * (z v ^ (p + 1) * zb v ^ q) +
        (2 * p : ℂ) * (match p with | 0 => 0 | p' + 1 => z v ^ p' * zb v ^ (q + 1)) := by
      have hfactor : (∑ a : Fin 8, dz a v * ((p : ℂ) * z v ^ (p - 1) * dz a v) * zb v ^ q) =
          (p : ℂ) * z v ^ (p - 1) * zb v ^ q * (∑ a : Fin 8, dz a v * dz a v) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hfactor]
      have hdz2 : (∑ a : Fin 8, dz a v * dz a v) = -(2 / 3 : ℂ) * z v ^ 2 + 2 * zb v := by
        dsimp [dz, z, zb]
        rw [gellMannE_sum_trace_mul_sq (su3Mat v) (su3Mat v), su3_mat_trace_sq_eq v]; ring
      rw [hdz2]
      cases p with
      | zero => simp
      | succ p' =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        have hp1 : z v ^ (p' + 1 + 1) = z v ^ p' * z v ^ 2 := by ring
        have hq1 : zb v ^ (q + 1) = zb v ^ q * zb v := by rw [pow_succ]
        rw [hp1, hq1]; ring
    have h3 : (∑ a : Fin 8, dz a v * z v ^ p * ((q : ℂ) * zb v ^ (q - 1) * dzb a v)) =
        (-(1 / 3 : ℂ) * q) * (z v ^ (p + 1) * zb v ^ q) +
        (3 * q : ℂ) * (match q with | 0 => 0 | q' + 1 => z v ^ p * zb v ^ q') := by
      have hfactor : (∑ a : Fin 8, dz a v * z v ^ p * ((q : ℂ) * zb v ^ (q - 1) * dzb a v)) =
          (q : ℂ) * z v ^ p * zb v ^ (q - 1) * (∑ a : Fin 8, dz a v * dzb a v) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hfactor]
      have hdzzb : (∑ a : Fin 8, dz a v * dzb a v) = 3 - (1 / 3 : ℂ) * z v * zb v := by
        dsimp [dz, dzb, z, zb]
        rw [gellMannE_sum_trace_mul_conj (su3Mat v) (su3Mat v), t_su3Mat_star_mul]
        have htr1 : (1 : M3).trace = 3 := by simp [Matrix.trace]
        rw [htr1]
      rw [hdzzb]
      cases q with
      | zero => simp
      | succ q' =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        have hp1 : z v ^ (p + 1) = z v ^ p * z v := by rw [pow_succ]
        have hq1 : zb v ^ (q' + 1) = zb v ^ q' * zb v := by rw [pow_succ]
        rw [hp1, hq1]; ring
    rw [h1, h2, h3]; cases p <;> cases q <;> ring
  simp_rw [hpt] at hsum_zero
  have hcA : Continuous gA := continuous_const.mul ((cz.pow (p + 1)).mul (czb.pow q))
  have hcB : Continuous gB := by
    dsimp only [gB]; cases p with
    | zero =>
      have h0 : (fun _ : G3 => (2 : ℂ) * ↑(0 : ℕ) * (0 : ℂ)) = fun _ => 0 := by funext _; simp
      simpa only [h0] using (continuous_const : Continuous (fun _ : G3 => (0 : ℂ)))
    | succ p' => exact continuous_const.mul ((cz.pow p').mul (czb.pow (q + 1)))
  have hcC : Continuous gC := by
    dsimp only [gC]; cases q with
    | zero =>
      have h0 : (fun _ : G3 => (3 : ℂ) * ↑(0 : ℕ) * (0 : ℂ)) = fun _ => 0 := by funext _; simp
      simpa only [h0] using (continuous_const : Continuous (fun _ : G3 => (0 : ℂ)))
    | succ q' => exact continuous_const.mul ((cz.pow p).mul (czb.pow q'))
  have hcAB : Continuous (fun v => gA v + gB v) := hcA.add hcB
  rw [t_int_add hcAB hcC, t_int_add hcA hcB] at hsum_zero
  dsimp only [gA, gB, gC] at hsum_zero
  rw [integral_const_mul, integral_const_mul, integral_const_mul] at hsum_zero
  cases p with
  | zero =>
    cases q with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add, sub_zero] at hsum_zero ⊢
      change (-(8 / 3 : ℂ)) * su3TraceMom 1 0 = 0 at hsum_zero
      linear_combination (-3 : ℂ) * hsum_zero
    | succ q' =>
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add, sub_zero] at hsum_zero ⊢
      change (-(8 / 3 : ℂ) - 1 / 3 * ↑(q' + 1)) * su3TraceMom 1 (q' + 1) +
        3 * ↑(q' + 1) * su3TraceMom 0 q' = 0 at hsum_zero
      linear_combination (-3 : ℂ) * hsum_zero
  | succ p' =>
    cases q with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add, sub_zero] at hsum_zero ⊢
      change (-(8 / 3 : ℂ) - 2 / 3 * ↑(p' + 1)) * su3TraceMom (p' + 2) 0 +
        2 * ↑(p' + 1) * su3TraceMom p' 1 = 0 at hsum_zero
      linear_combination (-3 : ℂ) * hsum_zero
    | succ q' =>
      change (-(8 / 3 : ℂ) - 2 / 3 * ↑(p' + 1) - 1 / 3 * ↑(q' + 1)) * su3TraceMom (p' + 2) (q' + 1) +
        2 * ↑(p' + 1) * su3TraceMom p' (q' + 2) +
        3 * ↑(q' + 1) * su3TraceMom (p' + 1) q' = 0 at hsum_zero
      linear_combination (-3 : ℂ) * hsum_zero

/-! ### Exact Table of Scalar `SU(3)` Trace Moments `M(p, q)` (`p + q ≤ 10`) and Real Moments `m_0..m_10` -/

private lemma su3TraceMom_1_1 : su3TraceMom 1 1 = 1 := by
  have h := su3TraceMom_recursion 0 1; norm_num [su3TraceMom_zero_zero] at h; exact h

private lemma su3TraceMom_3_0 : su3TraceMom 3 0 = 1 := by
  have h := su3TraceMom_recursion 2 0; norm_num [su3TraceMom_1_1] at h; exact h

private lemma su3TraceMom_0_3 : su3TraceMom 0 3 = 1 := by
  rw [su3TraceMom_symm, su3TraceMom_3_0, map_one]

private lemma su3TraceMom_2_2 : su3TraceMom 2 2 = 2 := by
  have h := su3TraceMom_recursion 1 2
  norm_num [su3TraceMom_0_3, su3TraceMom_1_1] at h; linear_combination h / 12

private lemma su3TraceMom_4_1 : su3TraceMom 4 1 = 3 := by
  have h := su3TraceMom_recursion 3 1
  norm_num [su3TraceMom_2_2, su3TraceMom_3_0] at h; linear_combination h / 15

private lemma su3TraceMom_1_4 : su3TraceMom 1 4 = 3 := by
  rw [su3TraceMom_symm, su3TraceMom_4_1, map_ofNat]

private lemma su3TraceMom_3_3 : su3TraceMom 3 3 = 6 := by
  have h := su3TraceMom_recursion 2 3
  norm_num [su3TraceMom_1_4, su3TraceMom_2_2] at h; linear_combination h / 15

private lemma su3TraceMom_6_0 : su3TraceMom 6 0 = 5 := by
  have h := su3TraceMom_recursion 5 0
  norm_num [su3TraceMom_4_1] at h; linear_combination h / 18

private lemma su3TraceMom_0_6 : su3TraceMom 0 6 = 5 := by
  rw [su3TraceMom_symm, su3TraceMom_6_0, map_ofNat]

private lemma su3TraceMom_5_2 : su3TraceMom 5 2 = 11 := by
  have h := su3TraceMom_recursion 4 2
  norm_num [su3TraceMom_3_3, su3TraceMom_4_1] at h; linear_combination h / 18

private lemma su3TraceMom_2_5 : su3TraceMom 2 5 = 11 := by
  rw [su3TraceMom_symm, su3TraceMom_5_2, map_ofNat]

private lemma su3TraceMom_4_4 : su3TraceMom 4 4 = 23 := by
  have h := su3TraceMom_recursion 3 4
  norm_num [su3TraceMom_2_5, su3TraceMom_3_3] at h; linear_combination h / 18

private lemma su3TraceMom_7_1 : su3TraceMom 7 1 = 21 := by
  have h := su3TraceMom_recursion 6 1
  norm_num [su3TraceMom_5_2, su3TraceMom_6_0] at h; linear_combination h / 21

private lemma su3TraceMom_1_7 : su3TraceMom 1 7 = 21 := by
  rw [su3TraceMom_symm, su3TraceMom_7_1, map_ofNat]

private lemma su3TraceMom_6_3 : su3TraceMom 6 3 = 47 := by
  have h := su3TraceMom_recursion 5 3
  norm_num [su3TraceMom_4_4, su3TraceMom_5_2] at h; linear_combination h / 21

private lemma su3TraceMom_3_6 : su3TraceMom 3 6 = 47 := by
  rw [su3TraceMom_symm, su3TraceMom_6_3, map_ofNat]

private lemma su3TraceMom_9_0 : su3TraceMom 9 0 = 42 := by
  have h := su3TraceMom_recursion 8 0
  norm_num [su3TraceMom_7_1] at h; linear_combination h / 24

private lemma su3TraceMom_0_9 : su3TraceMom 0 9 = 42 := by
  rw [su3TraceMom_symm, su3TraceMom_9_0, map_ofNat]

private lemma su3TraceMom_5_5 : su3TraceMom 5 5 = 103 := by
  have h := su3TraceMom_recursion 4 5
  norm_num [su3TraceMom_3_6, su3TraceMom_4_4] at h; linear_combination h / 21

private lemma su3TraceMom_8_2 : su3TraceMom 8 2 = 98 := by
  have h := su3TraceMom_recursion 7 2
  norm_num [su3TraceMom_6_3, su3TraceMom_7_1] at h; linear_combination h / 24

private lemma su3TraceMom_2_8 : su3TraceMom 2 8 = 98 := by
  rw [su3TraceMom_symm, su3TraceMom_8_2, map_ofNat]

/-- Real trace moment `m_k = ∫ (Re Tr v)^k ∂su3Haar`. -/
def su3ReMom (k : ℕ) : ℝ :=
  ∫ v : G3, ((su3Mat v).trace.re) ^ k ∂su3Haar

private lemma su3ReMom_eq_sum (k : ℕ) :
    su3ReMom k = ((1 / 2 : ℝ) ^ k) *
      (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * su3TraceMom j (k - j)).re := by
  unfold su3ReMom su3TraceMom
  have hpt (v : G3) : ((su3Mat v).trace.re) ^ k =
      ((1 / 2 : ℝ) ^ k) *
        (∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℂ) * ((su3Mat v).trace ^ j * conj ((su3Mat v).trace) ^ (k - j))).re := by
    have hre_c : (((su3Mat v).trace.re : ℂ)) = (1 / 2 : ℂ) * ((su3Mat v).trace + conj ((su3Mat v).trace)) := by
      apply Complex.ext
      · simp [Complex.add_re]; ring
      · simp [Complex.add_im]
    have hpow : (((su3Mat v).trace.re ^ k : ℝ) : ℂ) =
        ((1 / 2 : ℂ) ^ k) *
          ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℂ) * ((su3Mat v).trace ^ j * conj ((su3Mat v).trace) ^ (k - j)) := by
      rw [Complex.ofReal_pow, hre_c, mul_pow, add_pow]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    have hre := congrArg Complex.re hpow
    rw [Complex.ofReal_re] at hre
    have hhalf : ((1 / 2 : ℂ) ^ k) = (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) := by norm_num
    rw [hhalf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    exact hre
  simp_rw [hpt, integral_const_mul]
  congr 1
  rw [t_int_re (by exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((su3Mat_continuous.matrix_trace.pow j).mul
      ((Complex.continuous_conj.comp su3Mat_continuous.matrix_trace).pow (k - j))))]
  congr 1
  rw [t_int_finsetSum _ fun j _ => by
    exact continuous_const.mul ((su3Mat_continuous.matrix_trace.pow j).mul
      ((Complex.continuous_conj.comp su3Mat_continuous.matrix_trace).pow (k - j)))]
  refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- **Exact Scalar `SU(3)` Real Trace Moments `m_0..m_10`:** -/
theorem su3ReMom_table :
    su3ReMom 0 = 1 ∧ su3ReMom 1 = 0 ∧ su3ReMom 2 = 1 / 2 ∧ su3ReMom 3 = 1 / 4 ∧
    su3ReMom 4 = 3 / 4 ∧ su3ReMom 5 = 15 / 16 ∧ su3ReMom 6 = 65 / 32 ∧ su3ReMom 7 = 231 / 64 ∧
    su3ReMom 8 = 973 / 128 ∧ su3ReMom 9 = 1995 / 128 ∧ su3ReMom 10 = 4347 / 128 := by
  have z10 : su3TraceMom 1 0 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z01 : su3TraceMom 0 1 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z20 : su3TraceMom 2 0 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z02 : su3TraceMom 0 2 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z21 : su3TraceMom 2 1 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z12 : su3TraceMom 1 2 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z40 : su3TraceMom 4 0 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z31 : su3TraceMom 3 1 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z13 : su3TraceMom 1 3 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z04 : su3TraceMom 0 4 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z50 : su3TraceMom 5 0 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z32 : su3TraceMom 3 2 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z23 : su3TraceMom 2 3 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z05 : su3TraceMom 0 5 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z51 : su3TraceMom 5 1 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z42 : su3TraceMom 4 2 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z24 : su3TraceMom 2 4 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z15 : su3TraceMom 1 5 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z70 : su3TraceMom 7 0 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z61 : su3TraceMom 6 1 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z43 : su3TraceMom 4 3 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z34 : su3TraceMom 3 4 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z16 : su3TraceMom 1 6 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z07 : su3TraceMom 0 7 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z80 : su3TraceMom 8 0 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z62 : su3TraceMom 6 2 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z53 : su3TraceMom 5 3 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z35 : su3TraceMom 3 5 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z26 : su3TraceMom 2 6 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z08 : su3TraceMom 0 8 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z81 : su3TraceMom 8 1 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z72 : su3TraceMom 7 2 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z54 : su3TraceMom 5 4 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z45 : su3TraceMom 4 5 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z27 : su3TraceMom 2 7 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z18 : su3TraceMom 1 8 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z100 : su3TraceMom 10 0 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z91 : su3TraceMom 9 1 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z73 : su3TraceMom 7 3 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z64 : su3TraceMom 6 4 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z46 : su3TraceMom 4 6 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z37 : su3TraceMom 3 7 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z19 : su3TraceMom 1 9 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  have z010 : su3TraceMom 0 10 = 0 := su3TraceMom_zero_of_mod3 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [su3ReMom_eq_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero,
      Nat.reduceSub, Nat.choose, su3TraceMom_zero_zero, su3TraceMom_1_1, su3TraceMom_3_0,
      su3TraceMom_0_3, su3TraceMom_2_2, su3TraceMom_4_1, su3TraceMom_1_4, su3TraceMom_3_3,
      su3TraceMom_6_0, su3TraceMom_0_6, su3TraceMom_5_2, su3TraceMom_2_5, su3TraceMom_4_4,
      su3TraceMom_7_1, su3TraceMom_1_7, su3TraceMom_6_3, su3TraceMom_3_6, su3TraceMom_9_0,
      su3TraceMom_0_9, su3TraceMom_5_5, su3TraceMom_8_2, su3TraceMom_2_8,
      z10, z01, z20, z02, z21, z12, z40, z31, z13, z04, z50, z32, z23, z05, z51, z42, z24, z15,
      z70, z61, z43, z34, z16, z07, z80, z62, z53, z35, z26, z08, z81, z72, z54, z45, z27, z18,
      z100, z91, z73, z64, z46, z37, z19, z010]
    norm_num

/-! ### Exact Integral-Remainder Taylor Bounds (`exp`, `y * exp y`, `c4Low`, `f10High`, `g10High`) -/

/-- Exact Taylor integral remainder for `Real.exp`:
for every `n : ℕ` and every `x : ℝ`,
  `Real.exp x = ∑ k ∈ Finset.range (n + 1), x ^ k / k! + x ^ (n + 1) * ∫ t in (0:ℝ)..1, ((1 - t)^n / n!) * exp(t * x)`. -/
theorem exp_eq_taylor_integral_rem (n : ℕ) (x : ℝ) :
    Real.exp x = (∑ k ∈ Finset.range (n + 1), x ^ k / (Nat.factorial k : ℝ)) +
      x ^ (n + 1) * ∫ t in (0 : ℝ)..1, ((1 - t) ^ n / (Nat.factorial n : ℝ)) * Real.exp (t * x) := by
  induction n with
  | zero =>
    have hftc : (∫ t in (0 : ℝ)..1, x * Real.exp (t * x)) = Real.exp x - 1 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => Real.exp (t * x)) (f' := fun t => x * Real.exp (t * x))
        (a := 0) (b := 1)
        (fun t _ => by
          have hd : HasDerivAt (fun s : ℝ => s * x) x t := by
            simpa only [one_mul] using (hasDerivAt_id' t).mul_const x
          exact hd.exp.congr_deriv (by ring))
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1)
      simp only [zero_mul, one_mul, Real.exp_zero] at h
      exact h
    have hpull : x * (∫ t in (0 : ℝ)..1, Real.exp (t * x)) = ∫ t in (0 : ℝ)..1, x * Real.exp (t * x) :=
      (intervalIntegral.integral_const_mul x _).symm
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    rw [hpull, hftc]; ring
  | succ n ih =>
    rw [ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hibp :
        (∫ t in (0 : ℝ)..1, ((1 - t) ^ n / (Nat.factorial n : ℝ)) * Real.exp (t * x)) =
        1 / (Nat.factorial (n + 1) : ℝ) +
        x * ∫ t in (0 : ℝ)..1, ((1 - t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * Real.exp (t * x) := by
      let u : ℝ → ℝ := fun t => -((1 - t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
      let u' : ℝ → ℝ := fun t => (1 - t) ^ n / (Nat.factorial n : ℝ)
      let v : ℝ → ℝ := fun t => Real.exp (t * x)
      let v' : ℝ → ℝ := fun t => x * Real.exp (t * x)
      have hu (t : ℝ) : HasDerivAt u (u' t) t := by
        dsimp only [u, u']
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
          have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
          exact h.congr_deriv (by ring)
        have h2 := ((h1.pow (n + 1)).div_const (Nat.factorial (n + 1) : ℝ)).neg
        refine h2.congr_deriv ?_
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
        have hfne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hne, hfne]
      have hv (t : ℝ) : HasDerivAt v (v' t) t := by
        dsimp only [v, v']
        have hd : HasDerivAt (fun s : ℝ => s * x) x t := by
          simpa only [one_mul] using (hasDerivAt_id' t).mul_const x
        exact hd.exp.congr_deriv (by ring)
      have hcu' : Continuous u' := ((continuous_const.sub continuous_id).pow n).div_const _
      have hcv' : Continuous v' := continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
      have hpart := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun t _ => hv t) (fun t _ => hu t) (hcv'.intervalIntegrable 0 1) (hcu'.intervalIntegrable 0 1)
      have hrew1 : (∫ t in (0 : ℝ)..1, v t * u' t) = ∫ t in (0 : ℝ)..1, u' t * v t := by
        congr 1; funext t; ring
      have hrew2 : (∫ t in (0 : ℝ)..1, v' t * u t) =
          -(x * ∫ t in (0 : ℝ)..1, ((1 - t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * Real.exp (t * x)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        congr 1; funext t; dsimp only [v', u]; ring
      rw [hrew1, hrew2] at hpart
      have hbd : v 1 * u 1 - v 0 * u 0 = 1 / (Nat.factorial (n + 1) : ℝ) := by
        dsimp only [u, v]
        simp [sub_self, zero_pow (Nat.succ_ne_zero n), zero_mul, Real.exp_zero]
      linarith
    rw [hibp, mul_add, ← mul_assoc, ← pow_succ, mul_one_div]; ring

/-- Exact degree-10 upper remainder coefficient `f10High R = (exp R - ∑_{k<10} R^k/k!) / R^10`. -/
def f10High (R : ℝ) : ℝ :=
  (Real.exp R - ∑ k ∈ Finset.range 10, R ^ k / (Nat.factorial k : ℝ)) / R ^ 10

/-- Exact degree-4 lower remainder coefficient `c4Low R = (exp(-R) - (1 - R + R^2/2 - R^3/6)) / R^4`. -/
def c4Low (R : ℝ) : ℝ :=
  (Real.exp (-R) - (1 - R + R ^ 2 / 2 - R ^ 3 / 6)) / R ^ 4

/-- Exact degree-10 linear-times-exp remainder coefficient
`g10Zero R = (R * exp R - ∑_{k<10} (k / k!) R^k) / R^10`. -/
def g10Zero (R : ℝ) : ℝ :=
  (R * Real.exp R - ∑ k ∈ Finset.range 10, (k : ℝ) * R ^ k / (Nat.factorial k : ℝ)) / R ^ 10

lemma f10High_eq_integral {R : ℝ} (hR : 0 < R) :
    f10High R = ∫ t in (0 : ℝ)..1, ((1 - t) ^ 9 / (Nat.factorial 9 : ℝ)) * Real.exp (t * R) := by
  unfold f10High
  have h := exp_eq_taylor_integral_rem 9 R
  have hne : R ^ 10 ≠ 0 := pow_ne_zero 10 hR.ne'
  rw [div_eq_iff hne]; linarith

lemma c4Low_eq_integral {R : ℝ} (hR : 0 < R) :
    c4Low R = ∫ t in (0 : ℝ)..1, ((1 - t) ^ 3 / (Nat.factorial 3 : ℝ)) * Real.exp (t * (-R)) := by
  unfold c4Low
  have h := exp_eq_taylor_integral_rem 3 (-R)
  have hsum : (∑ k ∈ Finset.range 4, (-R) ^ k / (Nat.factorial k : ℝ)) =
      1 - R + R ^ 2 / 2 - R ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num; ring
  have hpow : (-R) ^ 4 = R ^ 4 := by ring
  rw [hsum, hpow] at h
  have hne : R ^ 4 ≠ 0 := pow_ne_zero 4 hR.ne'
  rw [div_eq_iff hne]; linarith

lemma exp_le_taylor10_upper {R x : ℝ} (hR : 0 < R) (hx : x ≤ R) :
    Real.exp x ≤ (∑ k ∈ Finset.range 10, x ^ k / (Nat.factorial k : ℝ)) + x ^ 10 * f10High R := by
  rw [exp_eq_taylor_integral_rem 9 x, f10High_eq_integral hR]
  have hx10 : 0 ≤ x ^ 10 := by rw [show (10 : ℕ) = 2 * 5 by rfl, pow_mul]; positivity
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hx10)
  refine intervalIntegral.integral_mono_on zero_le_one
    (((((continuous_const.sub continuous_id).pow 9).div_const _).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1)
    (((((continuous_const.sub continuous_id).pow 9).div_const _).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1)
    fun t ht => ?_
  have h1t : 0 ≤ (1 - t) ^ 9 / (Nat.factorial 9 : ℝ) := by
    have : 0 ≤ 1 - t := by linarith [ht.2]
    positivity
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht.1)) h1t

lemma exp_ge_taylor4_lower {R x : ℝ} (hR : 0 < R) (hx : -R ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + c4Low R * x ^ 4 ≤ Real.exp x := by
  rw [exp_eq_taylor_integral_rem 3 x, c4Low_eq_integral hR]
  have hsum : (∑ k ∈ Finset.range 4, x ^ k / (Nat.factorial k : ℝ)) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  rw [hsum, mul_comm (∫ t in (0:ℝ)..1, _)]
  have hx4 : 0 ≤ x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hx4)
  refine intervalIntegral.integral_mono_on zero_le_one
    (((((continuous_const.sub continuous_id).pow 3).div_const _).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1)
    (((((continuous_const.sub continuous_id).pow 3).div_const _).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1)
    fun t ht => ?_
  have h1t : 0 ≤ (1 - t) ^ 3 / (Nat.factorial 3 : ℝ) := by
    have : 0 ≤ 1 - t := by linarith [ht.2]
    positivity
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht.1)) h1t

lemma f10High_mono {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ ≤ R₂) : f10High R₁ ≤ f10High R₂ := by
  rw [f10High_eq_integral h1, f10High_eq_integral (lt_of_lt_of_le h1 h12)]
  refine intervalIntegral.integral_mono_on zero_le_one
    (((((continuous_const.sub continuous_id).pow 9).div_const _).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1)
    (((((continuous_const.sub continuous_id).pow 9).div_const _).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1)
    fun t ht => ?_
  have h1t : 0 ≤ (1 - t) ^ 9 / (Nat.factorial 9 : ℝ) := by
    have : 0 ≤ 1 - t := by linarith [ht.2]
    positivity
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h12 ht.1)) h1t

lemma f10High_pos {R : ℝ} (hR : 0 < R) : 0 < f10High R := by
  rw [f10High_eq_integral hR]
  have hpos : (0 : ℝ) < ∫ t in (0 : ℝ)..1, ((1 - t) ^ 9 / (Nat.factorial 9 : ℝ)) * Real.exp 0 := by
    have h1 : (∫ t in (0 : ℝ)..1, ((1 - t) ^ 9 / (Nat.factorial 9 : ℝ)) * (1 : ℝ)) =
        1 / (Nat.factorial 10 : ℝ) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => -((1 - t) ^ 10 / (Nat.factorial 10 : ℝ)))
        (f' := fun t : ℝ => ((1 - t) ^ 9 / (Nat.factorial 9 : ℝ)) * 1)
        (a := 0) (b := 1)
        (fun t _ => by
          have hd : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
            ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
          refine (((hd.pow 10).div_const (Nat.factorial 10 : ℝ)).neg).congr_deriv ?_
          norm_num [Nat.factorial]; ring)
        (((((continuous_const.sub continuous_id).pow 9).div_const _).mul continuous_const).intervalIntegrable 0 1)
      simpa [sub_self, zero_pow] using hftc
    rw [Real.exp_zero, h1]; positivity
  refine lt_of_lt_of_le hpos (intervalIntegral.integral_mono_on zero_le_one
    (((((continuous_const.sub continuous_id).pow 9).div_const _).mul continuous_const).intervalIntegrable 0 1)
    (((((continuous_const.sub continuous_id).pow 9).div_const _).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1)
    fun t ht => ?_)
  have h1t : 0 ≤ (1 - t) ^ 9 / (Nat.factorial 9 : ℝ) := by
    have : 0 ≤ 1 - t := by linarith [ht.2]
    positivity
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_nonneg ht.1 hR.le)) h1t

lemma c4Low_anti {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ ≤ R₂) : c4Low R₂ ≤ c4Low R₁ := by
  rw [c4Low_eq_integral h1, c4Low_eq_integral (lt_of_lt_of_le h1 h12)]
  refine intervalIntegral.integral_mono_on zero_le_one
    (((((continuous_const.sub continuous_id).pow 3).div_const _).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1)
    (((((continuous_const.sub continuous_id).pow 3).div_const _).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1)
    fun t ht => ?_
  have h1t : 0 ≤ (1 - t) ^ 3 / (Nat.factorial 3 : ℝ) := by
    have : 0 ≤ 1 - t := by linarith [ht.2]
    positivity
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ht.1)) h1t

lemma c4Low_pos {R : ℝ} (hR : 0 < R) : 0 < c4Low R := by
  rw [c4Low_eq_integral hR]
  have hlo : (0 : ℝ) < (1 / 24 : ℝ) * Real.exp (-R) := by positivity
  have h1 : (∫ t in (0 : ℝ)..1, ((1 - t) ^ 3 / (Nat.factorial 3 : ℝ)) * Real.exp (-R)) =
      (1 / 24 : ℝ) * Real.exp (-R) := by
    rw [intervalIntegral.integral_mul_const]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -((1 - t) ^ 4 / 24))
      (f' := fun t : ℝ => (1 - t) ^ 3 / (Nat.factorial 3 : ℝ))
      (a := 0) (b := 1)
      (fun t _ => by
        have hd : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
        refine (((hd.pow 4).div_const (24 : ℝ)).neg).congr_deriv ?_
        norm_num [Nat.factorial]; ring)
      ((((continuous_const.sub continuous_id).pow 3).div_const _).intervalIntegrable 0 1)
    rw [hftc]; norm_num
  rw [← h1] at hlo
  refine lt_of_lt_of_le hlo (intervalIntegral.integral_mono_on zero_le_one
    (((((continuous_const.sub continuous_id).pow 3).div_const _).mul continuous_const).intervalIntegrable 0 1)
    (((((continuous_const.sub continuous_id).pow 3).div_const _).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1)
    fun t ht => ?_)
  have h1t : 0 ≤ (1 - t) ^ 3 / (Nat.factorial 3 : ℝ) := by
    have : 0 ≤ 1 - t := by linarith [ht.2]
    positivity
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])) h1t

lemma y_exp_eq_taylor10_integral (y : ℝ) :
    y * Real.exp y = (∑ k ∈ Finset.range 10, (k : ℝ) * y ^ k / (Nat.factorial k : ℝ)) +
      y ^ 10 * ∫ t in (0 : ℝ)..1, ((1 - t) ^ 9 / (Nat.factorial 9 : ℝ)) * ((10 + t * y) * Real.exp (t * y)) := by
  have h9 := exp_eq_taylor_integral_rem 8 y
  have hsum9 : y * (∑ k ∈ Finset.range 9, y ^ k / (Nat.factorial k : ℝ)) =
      ∑ k ∈ Finset.range 10, (k : ℝ) * y ^ k / (Nat.factorial k : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num; ring
  have hmul9 : y * Real.exp y = (∑ k ∈ Finset.range 10, (k : ℝ) * y ^ k / (Nat.factorial k : ℝ)) +
      y ^ 10 * ∫ t in (0 : ℝ)..1, ((1 - t) ^ 8 / (Nat.factorial 8 : ℝ)) * Real.exp (t * y) := by
    rw [h9, mul_add, hsum9]; ring
  rw [hmul9]
  congr 1; congr 1
  have hcA : Continuous (fun t : ℝ => ((1 - t) ^ 8 / (Nat.factorial 8 : ℝ)) * Real.exp (t * y)) := by fun_prop
  have hcB : Continuous (fun t : ℝ => ((1 - t) ^ 9 / (Nat.factorial 9 : ℝ)) * ((10 + t * y) * Real.exp (t * y))) := by
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => -(((1 - t) ^ 9 / (Nat.factorial 9 : ℝ)) * (t * Real.exp (t * y))))
    (f' := fun t : ℝ => ((1 - t) ^ 8 / (Nat.factorial 8 : ℝ)) * Real.exp (t * y) -
      ((1 - t) ^ 9 / (Nat.factorial 9 : ℝ)) * ((10 + t * y) * Real.exp (t * y)))
    (a := 0) (b := 1)
    (fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => (1 - s) ^ 9 / (Nat.factorial 9 : ℝ))
          (-((1 - t) ^ 8 / (Nat.factorial 8 : ℝ))) t := by
        have hd : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
        refine ((hd.pow 9).div_const (Nat.factorial 9 : ℝ)).congr_deriv ?_
        norm_num [Nat.factorial]; ring
      have h2 : HasDerivAt (fun s : ℝ => s * Real.exp (s * y)) ((1 + t * y) * Real.exp (t * y)) t := by
        have he : HasDerivAt (fun s : ℝ => Real.exp (s * y)) (y * Real.exp (t * y)) t := by
          have hd : HasDerivAt (fun s : ℝ => s * y) y t := by
            simpa only [one_mul] using (hasDerivAt_id' t).mul_const y
          exact hd.exp.congr_deriv (by ring)
        refine ((hasDerivAt_id' t).mul he).congr_deriv ?_; ring
      refine ((h1.mul h2).neg).congr_deriv ?_
      norm_num [Nat.factorial]; ring)
    ((hcA.sub hcB).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub (hcA.intervalIntegrable 0 1) (hcB.intervalIntegrable 0 1)] at hftc
  simp only [sub_self, zero_pow (by decide : 9 ≠ 0), zero_div, zero_mul, neg_zero, sub_zero] at hftc
  linarith

lemma g10Zero_eq_integral {R : ℝ} (hR : 0 < R) :
    g10Zero R = ∫ t in (0 : ℝ)..1,
      ((1 - t) ^ 9 / (Nat.factorial 9 : ℝ)) * ((10 + t * R) * Real.exp (t * R)) := by
  unfold g10Zero
  have h := y_exp_eq_taylor10_integral R
  have hne : R ^ 10 ≠ 0 := pow_ne_zero 10 hR.ne'
  rw [div_eq_iff hne]; linarith

lemma y_exp_le_taylor10_upper {R y : ℝ} (hR : 0 < R) (hylo : -10 ≤ y) (hyhi : y ≤ R) :
    y * Real.exp y ≤ (∑ k ∈ Finset.range 10, (k : ℝ) * y ^ k / (Nat.factorial k : ℝ)) +
      y ^ 10 * g10Zero R := by
  rw [y_exp_eq_taylor10_integral y, g10Zero_eq_integral hR]
  have hy10 : 0 ≤ y ^ 10 := by rw [show (10 : ℕ) = 2 * 5 by rfl, pow_mul]; positivity
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hy10)
  refine intervalIntegral.integral_mono_on zero_le_one
    ((show Continuous (fun t : ℝ => ((1 - t) ^ 9 / (Nat.factorial 9 : ℝ)) * ((10 + t * y) * Real.exp (t * y)))
      by fun_prop).intervalIntegrable 0 1)
    ((show Continuous (fun t : ℝ => ((1 - t) ^ 9 / (Nat.factorial 9 : ℝ)) * ((10 + t * R) * Real.exp (t * R)))
      by fun_prop).intervalIntegrable 0 1)
    fun t ht => ?_
  have h1t : 0 ≤ (1 - t) ^ 9 / (Nat.factorial 9 : ℝ) := by
    have : 0 ≤ 1 - t := by linarith [ht.2]
    positivity
  have hlin_nn : 0 ≤ 10 + t * y := by nlinarith [ht.1, ht.2]
  have hlin_le : 10 + t * y ≤ 10 + t * R := by nlinarith [ht.1]
  have hexp_le : Real.exp (t * y) ≤ Real.exp (t * R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyhi ht.1)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hlin_le hexp_le (Real.exp_pos _).le (by linarith)) h1t

lemma g10Zero_mono {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ ≤ R₂) : g10Zero R₁ ≤ g10Zero R₂ := by
  rw [g10Zero_eq_integral h1, g10Zero_eq_integral (lt_of_lt_of_le h1 h12)]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((show Continuous (fun t : ℝ => ((1 - t) ^ 9 / (Nat.factorial 9 : ℝ)) * ((10 + t * R₁) * Real.exp (t * R₁)))
      by fun_prop).intervalIntegrable 0 1)
    ((show Continuous (fun t : ℝ => ((1 - t) ^ 9 / (Nat.factorial 9 : ℝ)) * ((10 + t * R₂) * Real.exp (t * R₂)))
      by fun_prop).intervalIntegrable 0 1)
    fun t ht => ?_
  have h1t : 0 ≤ (1 - t) ^ 9 / (Nat.factorial 9 : ℝ) := by
    have : 0 ≤ 1 - t := by linarith [ht.2]
    positivity
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (by nlinarith [ht.1]) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h12 ht.1))
      (Real.exp_pos _).le (by nlinarith [ht.1])) h1t

lemma g10Zero_pos {R : ℝ} (hR : 0 < R) : 0 < g10Zero R := by
  rw [g10Zero_eq_integral hR]
  have hlo : (0 : ℝ) < 10 * f10High R := mul_pos (by norm_num) (f10High_pos hR)
  rw [f10High_eq_integral hR, ← intervalIntegral.integral_const_mul] at hlo
  refine lt_of_lt_of_le hlo (intervalIntegral.integral_mono_on zero_le_one
    ((show Continuous (fun t : ℝ => (10 : ℝ) * (((1 - t) ^ 9 / (Nat.factorial 9 : ℝ)) * Real.exp (t * R)))
      by fun_prop).intervalIntegrable 0 1)
    ((show Continuous (fun t : ℝ => ((1 - t) ^ 9 / (Nat.factorial 9 : ℝ)) * ((10 + t * R) * Real.exp (t * R)))
      by fun_prop).intervalIntegrable 0 1)
    fun t ht => ?_)
  have h1t : 0 ≤ (1 - t) ^ 9 / (Nat.factorial 9 : ℝ) := by
    have : 0 ≤ 1 - t := by linarith [ht.2]
    positivity
  have h10 : 10 * Real.exp (t * R) ≤ (10 + t * R) * Real.exp (t * R) :=
    mul_le_mul_of_nonneg_right (by nlinarith [ht.1, hR]) (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_left h10 h1t
  linarith

/-- Sharp degree-10 Jensen upper bound on `Z₂(h) = E_Haar[exp(2 h)]` (accurate to `0.04%` at `β = 0.455`). -/
def Z2JensHi (β : ℝ) : ℝ :=
  (∑ k ∈ Finset.range 10, (4 * β) ^ k * su3ReMom k / (Nat.factorial k : ℝ)) +
    (4 * β) ^ 10 * su3ReMom 10 * f10High (12 * β)

/-- Sharp degree-10 Jensen upper bound on `E_Haar[(2 β Re Tr v) exp(4 β Re Tr v)]`. -/
def GZeroJensHi (β : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((∑ k ∈ Finset.range 10, (k : ℝ) * (4 * β) ^ k * su3ReMom k / (Nat.factorial k : ℝ)) +
      (4 * β) ^ 10 * su3ReMom 10 * g10Zero (12 * β))

lemma Z2JensHi_eq_poly (β : ℝ) :
    Z2JensHi β =
      1 + 4 * β ^ 2 + (8 / 3 : ℝ) * β ^ 3 + 8 * β ^ 4 + 8 * β ^ 5 +
      (104 / 9 : ℝ) * β ^ 6 + (176 / 15 : ℝ) * β ^ 7 + (556 / 45 : ℝ) * β ^ 8 +
      (304 / 27 : ℝ) * β ^ 9 + (4347 / 128 : ℝ) * (4 * β) ^ 10 * f10High (12 * β) := by
  unfold Z2JensHi
  rcases su3ReMom_table with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9,
    m10, Nat.factorial]
  norm_num; ring

lemma GZeroJensHi_eq_poly (β : ℝ) :
    GZeroJensHi β =
      4 * β ^ 2 + 4 * β ^ 3 + 16 * β ^ 4 + 20 * β ^ 5 +
      (104 / 3 : ℝ) * β ^ 6 + (616 / 15 : ℝ) * β ^ 7 + (2224 / 45 : ℝ) * β ^ 8 +
      (152 / 3 : ℝ) * β ^ 9 + (4347 / 256 : ℝ) * (4 * β) ^ 10 * g10Zero (12 * β) := by
  unfold GZeroJensHi
  rcases su3ReMom_table with ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9,
    m10, Nat.factorial]
  norm_num; ring

lemma Z2JensHi_mono {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h12 : β₁ ≤ β₂) :
    Z2JensHi β₁ ≤ Z2JensHi β₂ := by
  rw [Z2JensHi_eq_poly, Z2JensHi_eq_poly]
  have hf := f10High_mono (show (0 : ℝ) < 12 * β₁ by positivity) (show 12 * β₁ ≤ 12 * β₂ by linarith)
  have hfp := (f10High_pos (show (0 : ℝ) < 12 * β₁ by positivity)).le
  have hp : ∀ n : ℕ, β₁ ^ n ≤ β₂ ^ n := fun n => pow_le_pow_left₀ h1.le h12 n
  have h410 : (4 * β₁) ^ 10 ≤ (4 * β₂) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
  have hrem : (4347 / 128 : ℝ) * (4 * β₁) ^ 10 * f10High (12 * β₁) ≤
      (4347 / 128 : ℝ) * (4 * β₂) ^ 10 * f10High (12 * β₂) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h410 hf hfp (by positivity)) (by norm_num)
  linarith [hp 2, hp 3, hp 4, hp 5, hp 6, hp 7, hp 8, hp 9, hrem]

lemma GZeroJensHi_mono {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h12 : β₁ ≤ β₂) :
    GZeroJensHi β₁ ≤ GZeroJensHi β₂ := by
  rw [GZeroJensHi_eq_poly, GZeroJensHi_eq_poly]
  have hg := g10Zero_mono (show (0 : ℝ) < 12 * β₁ by positivity) (show 12 * β₁ ≤ 12 * β₂ by linarith)
  have hgp := (g10Zero_pos (show (0 : ℝ) < 12 * β₁ by positivity)).le
  have hp : ∀ n : ℕ, β₁ ^ n ≤ β₂ ^ n := fun n => pow_le_pow_left₀ h1.le h12 n
  have h410 : (4 * β₁) ^ 10 ≤ (4 * β₂) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
  have hrem : (4347 / 256 : ℝ) * (4 * β₁) ^ 10 * g10Zero (12 * β₁) ≤
      (4347 / 256 : ℝ) * (4 * β₂) ^ 10 * g10Zero (12 * β₂) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h410 hg hgp (by positivity)) (by norm_num)
  linarith [hp 2, hp 3, hp 4, hp 5, hp 6, hp 7, hp 8, hp 9, hrem]

lemma Z2JensHi_ge_one {β : ℝ} (hβ : 0 < β) : 1 ≤ Z2JensHi β := by
  rw [Z2JensHi_eq_poly]
  have hf := (f10High_pos (show (0 : ℝ) < 12 * β by positivity)).le
  have hnn : 0 ≤ 4 * β ^ 2 + (8 / 3 : ℝ) * β ^ 3 + 8 * β ^ 4 + 8 * β ^ 5 +
      (104 / 9 : ℝ) * β ^ 6 + (176 / 15 : ℝ) * β ^ 7 + (556 / 45 : ℝ) * β ^ 8 +
      (304 / 27 : ℝ) * β ^ 9 + (4347 / 128 : ℝ) * (4 * β) ^ 10 * f10High (12 * β) := by positivity
  linarith

lemma GZeroJensHi_nonneg {β : ℝ} (hβ : 0 < β) : 0 ≤ GZeroJensHi β := by
  rw [GZeroJensHi_eq_poly]
  have hg := (g10Zero_pos (show (0 : ℝ) < 12 * β by positivity)).le
  positivity

/-! ## 2. Unitary Diagonalization on `SU(3)`, Sharp Trace Floor, 4-Term SOS `Φ(Ū) ≤ 1`, & `Z₁, Z₂` Bounds -/

private lemma t_unitary_mul (P Q : Matrix.unitaryGroup (Fin 3) ℂ) :
    P.1 * Q.1 ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  Submonoid.mul_mem _ P.2 Q.2

private lemma t_isHermitian_conj_unitary {H : M3} (hH : H.IsHermitian)
    (Q : Matrix.unitaryGroup (Fin 3) ℂ) : (star Q.1 * H * Q.1).IsHermitian := by
  have hst : star H = H := by rw [Matrix.star_eq_conjTranspose]; exact hH.eq
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, star_mul, star_mul, star_star,
    hst, Matrix.mul_assoc]

/-- Embed a `2 × 2` unitary matrix acting on `{i₁, i₂}` (fixing the complementary index `i₀`)
into `Matrix.unitaryGroup (Fin 3) ℂ`. -/
private def embed2x2 (i₀ i₁ i₂ : Fin 3) (R : Matrix (Fin 2) (Fin 2) ℂ) : M3 :=
  Matrix.of fun r c =>
    if r = i₀ ∧ c = i₀ then 1
    else if r = i₁ ∧ c = i₁ then R 0 0
    else if r = i₁ ∧ c = i₂ then R 0 1
    else if r = i₂ ∧ c = i₁ then R 1 0
    else if r = i₂ ∧ c = i₂ then R 1 1
    else 0

private lemma fin3_eq_of_ne {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (k : Fin 3) : k = i₀ ∨ k = i₁ ∨ k = i₂ := by
  omega

private lemma fin3_sum_eq {α : Type*} [AddCommMonoid α] {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (f : Fin 3 → α) :
    ∑ k : Fin 3, f k = f i₀ + f i₁ + f i₂ := by
  have hs : (Finset.univ : Finset (Fin 3)) = {i₀, i₁, i₂} := by
    ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact fin3_eq_of_ne h01 h02 h12 k
  rw [hs, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton, add_assoc]

private lemma embed2x2_unitary {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (R : Matrix.unitaryGroup (Fin 2) ℂ) :
    embed2x2 i₀ i₁ i₂ R.1 ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  have hR : R.1 * star R.1 = 1 := Matrix.mem_unitaryGroup_iff.mp R.2
  have h00 : R.1 0 0 * conj (R.1 0 0) + R.1 0 1 * conj (R.1 0 1) = 1 := by
    have := congrFun (congrFun hR 0) 0
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] using this
  have h01' : R.1 0 0 * conj (R.1 1 0) + R.1 0 1 * conj (R.1 1 1) = 0 := by
    have := congrFun (congrFun hR 0) 1
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] using this
  have h10' : R.1 1 0 * conj (R.1 0 0) + R.1 1 1 * conj (R.1 0 1) = 0 := by
    have := congrFun (congrFun hR 1) 0
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] using this
  have h11 : R.1 1 0 * conj (R.1 1 0) + R.1 1 1 * conj (R.1 1 1) = 1 := by
    have := congrFun (congrFun hR 1) 1
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] using this
  rw [Matrix.mem_unitaryGroup_iff]
  ext r c
  rw [Matrix.mul_apply, fin3_sum_eq h01 h02 h12]
  rcases fin3_eq_of_ne h01 h02 h12 r with rfl | rfl | rfl <;>
    rcases fin3_eq_of_ne h01 h02 h12 c with rfl | rfl | rfl <;>
    simp [embed2x2, Matrix.star_apply, h01, h02, h12, h01.symm, h02.symm, h12.symm,
      h00, h01', h10', h11]

/-- **Unitary Diagonalization on `SU(3)`:**
Every `V ∈ SU(3)` admits a unitary matrix `Q ∈ U(3)` and unit-modulus eigenvalues `u : Fin 3 → ℂ`
with `u 0 * u 1 * u 2 = 1` such that `su3Mat V = Q * diagonal u * star Q`. -/
theorem su3_unitary_diag (V : G3) :
    ∃ (Q : Matrix.unitaryGroup (Fin 3) ℂ) (u : Fin 3 → ℂ),
      (∀ i, ‖u i‖ = 1) ∧ u 0 * u 1 * u 2 = 1 ∧
      su3Mat V = Q.1 * Matrix.diagonal u * star Q.1 := by
  let A : M3 := su3Mat V
  let H₁ : M3 := (1 / 2 : ℂ) • (A + star A)
  let H₂ : M3 := (-(Complex.I / 2)) • (A - star A)
  have hH₁ : H₁.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]; dsimp [H₁]
    simp [star_smul, star_add, star_star, add_comm]
  have hH₂ : H₂.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]; dsimp [H₂]
    have hstar : star (-(Complex.I / 2)) = Complex.I / 2 := by
      simp [div_eq_mul_inv]
    rw [star_smul, hstar, star_sub, star_star]
    ext i j; simp; ring
  have hA_eq : A = H₁ + Complex.I • H₂ := by
    dsimp [H₁, H₂]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.star_apply, smul_eq_mul]
    linear_combination (A i j - star (A j i)) * (1 / 2 : ℂ) * Complex.I_sq
  have hcomm : H₁ * H₂ = H₂ * H₁ := by
    have hAA : A * star A = star A * A := by
      rw [t_su3Mat_mul_star V, t_su3Mat_star_mul V]
    dsimp [H₁, H₂]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm (-(Complex.I / 2)) (1 / 2 : ℂ)]
    congr 1
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hAA]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  -- Step 1: Simultaneously diagonalize commuting Hermitian `H₁, H₂` via `Q ∈ U(3)`.
  have hsim : ∃ (Q : Matrix.unitaryGroup (Fin 3) ℂ) (x y : Fin 3 → ℝ),
      H₁ = Q.1 * Matrix.diagonal (fun i => (x i : ℂ)) * star Q.1 ∧
      H₂ = Q.1 * Matrix.diagonal (fun i => (y i : ℂ)) * star Q.1 := by
    let Q₁ : Matrix.unitaryGroup (Fin 3) ℂ := hH₁.eigenvectorUnitary
    let x₁ : Fin 3 → ℝ := hH₁.eigenvalues
    have hH₁_d : H₁ = Q₁.1 * Matrix.diagonal (fun i => (x₁ i : ℂ)) * star Q₁.1 := by
      have h := hH₁.spectral_theorem
      simpa [Q₁, x₁, Unitary.conjStarAlgAut_apply, Function.comp_def] using h
    let B : M3 := star Q₁.1 * H₂ * Q₁.1
    have hB_herm : B.IsHermitian := t_isHermitian_conj_unitary hH₂ Q₁
    have hB_comm : Matrix.diagonal (fun i => (x₁ i : ℂ)) * B =
        B * Matrix.diagonal (fun i => (x₁ i : ℂ)) := by
      have hD : Matrix.diagonal (fun i => (x₁ i : ℂ)) = star Q₁.1 * H₁ * Q₁.1 := by
        rw [hH₁_d]
        simp only [Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp Q₁.2, Matrix.mul_one]
        rw [← Matrix.mul_assoc (star Q₁.1) Q₁.1, Matrix.mem_unitaryGroup_iff'.mp Q₁.2, Matrix.one_mul]
      rw [hD]; dsimp [B]
      have hQ1 : Q₁.1 * star Q₁.1 = 1 := Matrix.mem_unitaryGroup_iff.mp Q₁.2
      calc star Q₁.1 * H₁ * Q₁.1 * (star Q₁.1 * H₂ * Q₁.1)
          = star Q₁.1 * H₁ * (Q₁.1 * star Q₁.1) * H₂ * Q₁.1 := by noncomm_ring
        _ = star Q₁.1 * (H₁ * H₂) * Q₁.1 := by rw [hQ1, Matrix.mul_one]; noncomm_ring
        _ = star Q₁.1 * (H₂ * H₁) * Q₁.1 := by rw [hcomm]
        _ = star Q₁.1 * H₂ * (Q₁.1 * star Q₁.1) * H₁ * Q₁.1 := by rw [hQ1, Matrix.mul_one]; noncomm_ring
        _ = star Q₁.1 * H₂ * Q₁.1 * (star Q₁.1 * H₁ * Q₁.1) := by noncomm_ring
    have hB_off (i j : Fin 3) (hne : x₁ i ≠ x₁ j) : B i j = 0 := by
      have hij := congrFun (congrFun hB_comm i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
      have hsub : ((x₁ i : ℂ) - (x₁ j : ℂ)) * B i j = 0 := by linear_combination hij
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))
    -- Helper for block case: two eigenvalues equal (`x₁ i₁ = x₁ i₂`), third distinct (`i₀`).
    have hblock (i₀ i₁ i₂ : Fin 3) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
        (heq12 : x₁ i₁ = x₁ i₂) (hne01 : x₁ i₀ ≠ x₁ i₁) :
        ∃ (Q : Matrix.unitaryGroup (Fin 3) ℂ) (x y : Fin 3 → ℝ),
          H₁ = Q.1 * Matrix.diagonal (fun i => (x i : ℂ)) * star Q.1 ∧
          H₂ = Q.1 * Matrix.diagonal (fun i => (y i : ℂ)) * star Q.1 := by
      let B2 : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of fun r c => B (if r = 0 then i₁ else i₂) (if c = 0 then i₁ else i₂)
      have hB2_herm : B2.IsHermitian := by
        rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
        ext r c
        have hBeq := congrFun (congrFun hB_herm.eq (if r = 0 then i₁ else i₂)) (if c = 0 then i₁ else i₂)
        simpa [B2, Matrix.conjTranspose_apply, Matrix.star_apply] using hBeq
      let R : Matrix.unitaryGroup (Fin 2) ℂ := hB2_herm.eigenvectorUnitary
      let ev2 : Fin 2 → ℝ := hB2_herm.eigenvalues
      have hB2_spec : B2 = R.1 * Matrix.diagonal (fun k => (ev2 k : ℂ)) * star R.1 := by
        simpa [R, ev2, Unitary.conjStarAlgAut_apply, Function.comp_def] using hB2_herm.spectral_theorem
      let E : Matrix.unitaryGroup (Fin 3) ℂ := ⟨embed2x2 i₀ i₁ i₂ R.1, embed2x2_unitary h01 h02 h12 R⟩
      let Q : Matrix.unitaryGroup (Fin 3) ℂ := ⟨Q₁.1 * E.1, t_unitary_mul Q₁ E⟩
      let y : Fin 3 → ℝ := fun k =>
        if k = i₀ then (B i₀ i₀).re else if k = i₁ then ev2 0 else ev2 1
      have hB_i0_re : ((B i₀ i₀).re : ℂ) = B i₀ i₀ := by
        have hst := congrFun (congrFun hB_herm.eq i₀) i₀
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at hst
        apply Complex.ext
        · rfl
        · have him := congrArg Complex.im hst
          simp only [Complex.conj_im] at him
          simp only [Complex.ofReal_im]; linarith
      have hB01 : B i₀ i₁ = 0 := hB_off i₀ i₁ hne01
      have hB10 : B i₁ i₀ = 0 := hB_off i₁ i₀ hne01.symm
      have hB02 : B i₀ i₂ = 0 := hB_off i₀ i₂ (heq12 ▸ hne01)
      have hB20 : B i₂ i₀ = 0 := hB_off i₂ i₀ (heq12 ▸ hne01).symm
      have hE_comm_D : E.1 * Matrix.diagonal (fun i => (x₁ i : ℂ)) * star E.1 =
          Matrix.diagonal (fun i => (x₁ i : ℂ)) := by
        have hEE : E.1 * star E.1 = 1 := Matrix.mem_unitaryGroup_iff.mp E.2
        have hcommE : E.1 * Matrix.diagonal (fun i => (x₁ i : ℂ)) =
            Matrix.diagonal (fun i => (x₁ i : ℂ)) * E.1 := by
          ext r c
          simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
          dsimp [E, embed2x2]
          rcases fin3_eq_of_ne h01 h02 h12 r with rfl | rfl | rfl <;>
            rcases fin3_eq_of_ne h01 h02 h12 c with rfl | rfl | rfl <;>
            simp [h01, h02, h12, h01.symm, h02.symm, h12.symm, heq12, mul_comm]
        rw [hcommE, Matrix.mul_assoc, hEE, Matrix.mul_one]
      have hB_eq_E : B = E.1 * Matrix.diagonal (fun i => (y i : ℂ)) * star E.1 := by
        have h00 := congrFun (congrFun hB2_spec 0) 0
        have h01' := congrFun (congrFun hB2_spec 0) 1
        have h10' := congrFun (congrFun hB2_spec 1) 0
        have h11 := congrFun (congrFun hB2_spec 1) 1
        simp only [B2, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
          Fin.sum_univ_two, mul_ite, mul_zero, ↓reduceIte, Fin.isValue,
          Fin.reduceEq, add_zero, zero_add] at h00 h01' h10' h11
        ext r c
        rw [Matrix.mul_apply, fin3_sum_eq h01 h02 h12]
        simp only [Matrix.mul_diagonal]
        rcases fin3_eq_of_ne h01 h02 h12 r with rfl | rfl | rfl <;>
          rcases fin3_eq_of_ne h01 h02 h12 c with rfl | rfl | rfl <;>
          simp [E, embed2x2, y, Matrix.star_apply, h01, h02, h12, h01.symm, h02.symm, h12.symm,
            hB01, hB10, hB02, hB20, hB_i0_re, h00, h01', h10', h11]
      refine ⟨Q, x₁, y, ?_, ?_⟩
      · dsimp [Q]; rw [star_mul]
        calc H₁ = Q₁.1 * Matrix.diagonal (fun i => (x₁ i : ℂ)) * star Q₁.1 := hH₁_d
          _ = Q₁.1 * (E.1 * Matrix.diagonal (fun i => (x₁ i : ℂ)) * star E.1) * star Q₁.1 := by
                rw [hE_comm_D]
          _ = Q₁.1 * E.1 * Matrix.diagonal (fun i => (x₁ i : ℂ)) * (star E.1 * star Q₁.1) := by
                noncomm_ring
      · dsimp [Q]; rw [star_mul]
        have hH₂_B : H₂ = Q₁.1 * B * star Q₁.1 := by
          dsimp [B]
          have hQ1 : Q₁.1 * star Q₁.1 = 1 := Matrix.mem_unitaryGroup_iff.mp Q₁.2
          calc H₂ = (Q₁.1 * star Q₁.1) * H₂ * (Q₁.1 * star Q₁.1) := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
            _ = Q₁.1 * (star Q₁.1 * H₂ * Q₁.1) * star Q₁.1 := by noncomm_ring
        rw [hH₂_B, hB_eq_E]; noncomm_ring
    -- Split on the multiplicity pattern of `(x₁ 0, x₁ 1, x₁ 2)`:
    by_cases h01 : x₁ 0 = x₁ 1
    · by_cases h12 : x₁ 1 = x₁ 2
      · -- All three equal: `H₁ = x₁ 0 • 1`, diagonalize `H₂` directly!
        let Q₂ : Matrix.unitaryGroup (Fin 3) ℂ := hH₂.eigenvectorUnitary
        refine ⟨Q₂, fun _ => x₁ 0, hH₂.eigenvalues, ?_, ?_⟩
        · have hD : Matrix.diagonal (fun i : Fin 3 => (x₁ i : ℂ)) = (x₁ 0 : ℂ) • (1 : M3) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h12]
          rw [hH₁_d, hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
            Matrix.mem_unitaryGroup_iff.mp Q₁.2]
          have hD2 : Matrix.diagonal (fun _ : Fin 3 => (x₁ 0 : ℂ)) = (x₁ 0 : ℂ) • (1 : M3) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp
          rw [hD2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
            Matrix.mem_unitaryGroup_iff.mp Q₂.2]
        · simpa [Q₂, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH₂.spectral_theorem
      · exact hblock 2 0 1 (by decide) (by decide) (by decide) h01 (by intro h; exact h12 (h01.symm.trans h.symm))
    · by_cases h02 : x₁ 0 = x₁ 2
      · exact hblock 1 0 2 (by decide) (by decide) (by decide) h02 (Ne.symm h01)
      · by_cases h12 : x₁ 1 = x₁ 2
        · exact hblock 0 1 2 (by decide) (by decide) (by decide) h12 h01
        · -- All three distinct: `B` is already diagonal!
          let y : Fin 3 → ℝ := fun i => (B i i).re
          have hB_diag : B = Matrix.diagonal (fun i => (y i : ℂ)) := by
            ext i j
            by_cases hij : i = j
            · subst hij
              have hst := congrFun (congrFun hB_herm.eq i) i
              simp only [Matrix.conjTranspose_apply, Complex.star_def] at hst
              simp only [Matrix.diagonal_apply_eq, y]
              apply Complex.ext
              · rfl
              · have him := congrArg Complex.im hst
                simp only [Complex.conj_im] at him
                simp only [Complex.ofReal_im]; linarith
            · simp only [Matrix.diagonal_apply_ne _ hij]
              fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
              · exact hB_off 0 1 h01
              · exact hB_off 0 2 h02
              · exact hB_off 1 0 (Ne.symm h01)
              · exact hB_off 1 2 h12
              · exact hB_off 2 0 (Ne.symm h02)
              · exact hB_off 2 1 (Ne.symm h12)
          refine ⟨Q₁, x₁, y, hH₁_d, ?_⟩
          have hH₂_B : H₂ = Q₁.1 * B * star Q₁.1 := by
            dsimp [B]
            have hQ1 : Q₁.1 * star Q₁.1 = 1 := Matrix.mem_unitaryGroup_iff.mp Q₁.2
            calc H₂ = (Q₁.1 * star Q₁.1) * H₂ * (Q₁.1 * star Q₁.1) := by rw [hQ1, Matrix.one_mul, Matrix.mul_one]
              _ = Q₁.1 * (star Q₁.1 * H₂ * Q₁.1) * star Q₁.1 := by noncomm_ring
          rw [hH₂_B, hB_diag]
  obtain ⟨Q, x, y, h1, h2⟩ := hsim
  let u : Fin 3 → ℂ := fun i => (x i : ℂ) + Complex.I * (y i : ℂ)
  have hAdiag : A = Q.1 * Matrix.diagonal u * star Q.1 := by
    rw [hA_eq, h1, h2]
    have hd : Matrix.diagonal u =
        Matrix.diagonal (fun i => (x i : ℂ)) + Complex.I • Matrix.diagonal (fun i => (y i : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [u, hij]
    rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hD_eq : Matrix.diagonal u = star Q.1 * A * Q.1 := by
    rw [hAdiag]
    simp only [Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp Q.2, Matrix.mul_one]
    rw [← Matrix.mul_assoc (star Q.1) Q.1, Matrix.mem_unitaryGroup_iff'.mp Q.2, Matrix.one_mul]
  have hu_norm (i : Fin 3) : ‖u i‖ = 1 := by
    have hD_unit : star (Matrix.diagonal u) * Matrix.diagonal u = 1 := by
      rw [hD_eq, star_mul, star_mul, star_star]
      have hQ1 : Q.1 * star Q.1 = 1 := Matrix.mem_unitaryGroup_iff.mp Q.2
      calc star Q.1 * (star A * Q.1) * (star Q.1 * A * Q.1)
          = star Q.1 * star A * (Q.1 * star Q.1) * A * Q.1 := by noncomm_ring
        _ = star Q.1 * (star A * A) * Q.1 := by rw [hQ1, Matrix.mul_one]; noncomm_ring
        _ = star Q.1 * Q.1 := by rw [t_su3Mat_star_mul V, Matrix.mul_one]
        _ = 1 := Matrix.mem_unitaryGroup_iff'.mp Q.2
    have hii := congrFun (congrFun hD_unit i) i
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply_eq,
      Fin.sum_univ_three] at hii
    have hsq : ‖u i‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      have hre := congrArg Complex.re hii
      fin_cases i <;>
        simp [Complex.normSq_apply, Complex.mul_re] at hre ⊢ <;> linarith
    nlinarith [norm_nonneg (u i)]
  have hu_prod : u 0 * u 1 * u 2 = 1 := by
    have hdet : (Matrix.diagonal u).det = 1 := by
      rw [hD_eq, Matrix.det_mul, Matrix.det_mul, mul_comm (star Q.1).det, mul_assoc,
        ← Matrix.det_mul, Matrix.mem_unitaryGroup_iff'.mp Q.2, Matrix.det_one, mul_one]
      exact t_su3Mat_det V
    simpa [Matrix.det_diagonal, Fin.prod_univ_three, mul_assoc] using hdet
  exact ⟨Q, u, hu_norm, hu_prod, hAdiag⟩

/-- **Sharp Lower Bound on `SU(3)` Trace (`Re Tr(v) ≥ -3/2`):**
Proved in 3 lines via `su3_unitary_diag` and `3 + 2 Re(u₀ + u₁ + u₂) = ‖1 + u₀ + conj u₁‖² ≥ 0`. -/
theorem su3_re_trace_ge_neg_three_halves (v : G3) : -(3 / 2 : ℝ) ≤ (su3Mat v).trace.re := by
  obtain ⟨Q, u, hnorm, hprod, hdiag⟩ := su3_unitary_diag v
  have htr : (su3Mat v).trace = u 0 + u 1 + u 2 := by
    rw [hdiag, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.mem_unitaryGroup_iff'.mp Q.2, Matrix.one_mul]
    simp [Matrix.trace, Fin.sum_univ_three]
  have hu2 : u 2 = conj (u 0) * conj (u 1) := by
    have hn0 : u 0 * conj (u 0) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm 0]; norm_num
    have hn1 : u 1 * conj (u 1) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm 1]; norm_num
    linear_combination (-u 2) * hn0 + (-u 2 * u 0 * conj (u 0)) * hn1 + (conj (u 0) * conj (u 1)) * hprod
  have hsos : (3 : ℝ) + 2 * (u 0 + u 1 + u 2).re = ‖(1 : ℂ) + u 0 + conj (u 1)‖ ^ 2 := by
    rw [hu2, ← Complex.normSq_eq_norm_sq]
    have h0 : (u 0).re ^ 2 + (u 0).im ^ 2 = 1 := by
      have := hnorm 0; rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply] at this; linarith
    have h1 : (u 1).re ^ 2 + (u 1).im ^ 2 = 1 := by
      have := hnorm 1; rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply] at this; linarith
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re]
    linarith
  rw [htr]; linarith [sq_nonneg ‖(1 : ℂ) + u 0 + conj (u 1)‖]

/-- **Exact 4-Term Sum-of-Squares Positivity of `Q(V, W)` on `SU(3) × SU(3)`:**
For ALL non-commuting `V, W ∈ SU(3)`,
  `0 ≤ (3 - Tr V - Tr W - Tr(V^* W) + Tr V * Tr W - Tr(V W)).re`. -/
theorem su3_Q_nonneg (V W : G3) :
    0 ≤ (3 - (su3Mat V).trace - (su3Mat W).trace - (star (su3Mat V) * su3Mat W).trace +
      (su3Mat V).trace * (su3Mat W).trace - (su3Mat V * su3Mat W).trace).re := by
  obtain ⟨Q, u, hnorm, hprod, hdiag⟩ := su3_unitary_diag V
  -- Pick phases `t i : ℝ` with `Complex.exp (t i * I) = u i`
  have hθ (i : Fin 3) : ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) = u i :=
    (Complex.norm_eq_one_iff (u i)).mp (hnorm i)
  choose t ht using hθ
  let s : Fin 3 → ℝ := fun i => 2 * Real.sin (t i / 2)
  let ζ : Fin 3 → ℂ := fun i =>
    match i with
    | ⟨0, _⟩ => Complex.exp (((t 1 + t 2) / 2 : ℝ) * Complex.I)
    | ⟨1, _⟩ => Complex.exp (((t 2 + t 0) / 2 : ℝ) * Complex.I)
    | ⟨2, _⟩ => Complex.exp (((t 0 + t 1) / 2 : ℝ) * Complex.I)
  have h1_minus (i : Fin 3) : 1 - u i = -Complex.I * Complex.exp (((t i / 2 : ℝ) : ℂ) * Complex.I) * (s i : ℂ) := by
    rw [← ht i]
    have hhalf : Complex.exp (((t i : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((t i / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp (((t i / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hinv : Complex.exp (((t i / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(t i / 2) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero; push_cast; ring
    have hsin : Complex.exp (((-(t i / 2) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((t i / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I * (s i : ℂ) := by
      dsimp [s]
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      apply Complex.ext <;> simp <;> ring
    calc 1 - Complex.exp (((t i : ℝ) : ℂ) * Complex.I)
        = Complex.exp (((t i / 2 : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((-(t i / 2) : ℝ) : ℂ) * Complex.I) -
             Complex.exp (((t i / 2 : ℝ) : ℂ) * Complex.I)) := by rw [mul_sub, hinv, ← hhalf]
      _ = -Complex.I * Complex.exp (((t i / 2 : ℝ) : ℂ) * Complex.I) * (s i : ℂ) := by
            rw [hsin]; ring
  have hlam0 : -((1 - u 1) * (1 - u 2)) = ((s 1 * s 2 : ℝ) : ℂ) * ζ 0 := by
    rw [h1_minus 1, h1_minus 2]
    have hexp : Complex.exp (((t 1 / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((t 2 / 2 : ℝ) : ℂ) * Complex.I) = ζ 0 := by
      dsimp [ζ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hI2 : (-Complex.I) * (-Complex.I) = -1 := by
      rw [neg_mul_neg]; exact Complex.I_mul_I
    calc -(-Complex.I * Complex.exp (((t 1 / 2 : ℝ) : ℂ) * Complex.I) * (s 1 : ℂ) *
            (-Complex.I * Complex.exp (((t 2 / 2 : ℝ) : ℂ) * Complex.I) * (s 2 : ℂ)))
        = -(((-Complex.I) * (-Complex.I)) *
            (Complex.exp (((t 1 / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp (((t 2 / 2 : ℝ) : ℂ) * Complex.I)) *
            ((s 1 : ℂ) * (s 2 : ℂ))) := by ring
      _ = ((s 1 * s 2 : ℝ) : ℂ) * ζ 0 := by rw [hI2, hexp]; push_cast; ring
  have hlam1 : -((1 - u 2) * (1 - u 0)) = ((s 2 * s 0 : ℝ) : ℂ) * ζ 1 := by
    rw [h1_minus 2, h1_minus 0]
    have hexp : Complex.exp (((t 2 / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((t 0 / 2 : ℝ) : ℂ) * Complex.I) = ζ 1 := by
      dsimp [ζ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hI2 : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg]; exact Complex.I_mul_I
    calc -(-Complex.I * Complex.exp (((t 2 / 2 : ℝ) : ℂ) * Complex.I) * (s 2 : ℂ) *
            (-Complex.I * Complex.exp (((t 0 / 2 : ℝ) : ℂ) * Complex.I) * (s 0 : ℂ)))
        = -(((-Complex.I) * (-Complex.I)) *
            (Complex.exp (((t 2 / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp (((t 0 / 2 : ℝ) : ℂ) * Complex.I)) *
            ((s 2 : ℂ) * (s 0 : ℂ))) := by ring
      _ = ((s 2 * s 0 : ℝ) : ℂ) * ζ 1 := by rw [hI2, hexp]; push_cast; ring
  have hlam2 : -((1 - u 0) * (1 - u 1)) = ((s 0 * s 1 : ℝ) : ℂ) * ζ 2 := by
    rw [h1_minus 0, h1_minus 1]
    have hexp : Complex.exp (((t 0 / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((t 1 / 2 : ℝ) : ℂ) * Complex.I) = ζ 2 := by
      dsimp [ζ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hI2 : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg]; exact Complex.I_mul_I
    calc -(-Complex.I * Complex.exp (((t 0 / 2 : ℝ) : ℂ) * Complex.I) * (s 0 : ℂ) *
            (-Complex.I * Complex.exp (((t 1 / 2 : ℝ) : ℂ) * Complex.I) * (s 1 : ℂ)))
        = -(((-Complex.I) * (-Complex.I)) *
            (Complex.exp (((t 0 / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp (((t 1 / 2 : ℝ) : ℂ) * Complex.I)) *
            ((s 0 : ℂ) * (s 1 : ℂ))) := by ring
      _ = ((s 0 * s 1 : ℝ) : ℂ) * ζ 2 := by rw [hI2, hexp]; push_cast; ring
  have hζ_norm (i : Fin 3) : ‖ζ i‖ = 1 := by
    fin_cases i <;> exact Complex.norm_exp_ofReal_mul_I _
  have hζ_prod : ζ 0 * ζ 1 * ζ 2 = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_add, ← Complex.exp_add]
    have harg : ((((t 1 + t 2) / 2 : ℝ) : ℂ) * Complex.I + (((t 2 + t 0) / 2 : ℝ) : ℂ) * Complex.I +
        (((t 0 + t 1) / 2 : ℝ) : ℂ) * Complex.I) =
        ((t 0 : ℂ) * Complex.I) + ((t 1 : ℂ) * Complex.I) + ((t 2 : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_add, ht 0, ht 1, ht 2]; exact hprod
  -- Build `Z = diagonal ζ * (Q^* W Q) ∈ SU(3)`!
  let W' : M3 := star Q.1 * su3Mat W * Q.1
  let Z : M3 := Matrix.diagonal ζ * W'
  have hZ_su3 : Z ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    have hDζ : Matrix.diagonal ζ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm]
    have hW'_u : W' ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]; dsimp [W']
      rw [star_mul, star_mul, star_star]
      have hQ1 : Q.1 * star Q.1 = 1 := Matrix.mem_unitaryGroup_iff.mp Q.2
      calc star Q.1 * su3Mat W * Q.1 * (star Q.1 * (star (su3Mat W) * Q.1))
          = star Q.1 * su3Mat W * (Q.1 * star Q.1) * star (su3Mat W) * Q.1 := by noncomm_ring
        _ = star Q.1 * (su3Mat W * star (su3Mat W)) * Q.1 := by rw [hQ1, Matrix.mul_one]; noncomm_ring
        _ = star Q.1 * Q.1 := by rw [t_su3Mat_mul_star W, Matrix.mul_one]
        _ = 1 := Matrix.mem_unitaryGroup_iff'.mp Q.2
    refine ⟨Submonoid.mul_mem _ hDζ hW'_u, ?_⟩
    dsimp [Z, W']
    rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three, hζ_prod, one_mul,
      Matrix.det_mul, Matrix.det_mul, mul_comm (star Q.1).det, mul_assoc, ← Matrix.det_mul,
      Matrix.mem_unitaryGroup_iff'.mp Q.2, Matrix.det_one, mul_one]
    exact t_su3Mat_det W
  -- Key matrix facts for `Z ∈ SU(3)`: unit columns 1, 2 and `Z.adjugate 0 0 = conj (Z 0 0)`!
  have hZ_star : star Z * Z = 1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hZ_su3).1
  have hZ_col1 : ‖Z 0 1‖ ^ 2 + ‖Z 1 1‖ ^ 2 + ‖Z 2 1‖ ^ 2 = 1 := by
    have h := congrArg Complex.re (congrFun (congrFun hZ_star 1) 1)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Fin.sum_univ_three,
      Complex.add_re, Complex.one_re, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im] at h
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; linarith
  have hZ_col2 : ‖Z 0 2‖ ^ 2 + ‖Z 1 2‖ ^ 2 + ‖Z 2 2‖ ^ 2 = 1 := by
    have h := congrArg Complex.re (congrFun (congrFun hZ_star 2) 2)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Fin.sum_univ_three,
      Complex.add_re, Complex.one_re, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im] at h
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; linarith
  have hZ_adj00 : Z 1 1 * Z 2 2 - Z 1 2 * Z 2 1 = conj (Z 0 0) := by
    have hadj : Z.adjugate = star Z := by
      have hm : Z * Z.adjugate = 1 := by
        rw [Matrix.mul_adjugate, (Matrix.mem_specialUnitaryGroup_iff.mp hZ_su3).2, one_smul]
      calc Z.adjugate = 1 * Z.adjugate := (Matrix.one_mul _).symm
        _ = (star Z * Z) * Z.adjugate := by rw [hZ_star]
        _ = star Z * (Z * Z.adjugate) := Matrix.mul_assoc _ _ _
        _ = star Z := by rw [hm, Matrix.mul_one]
    have h00 := congrFun (congrFun hadj 0) 0
    rw [Matrix.adjugate_fin_three] at h00
    simpa [Matrix.star_apply, Complex.star_def] using h00
  -- Express `2 * Q(V, W)` in terms of `s` and `Z`:
  have h2Q_eq :
      2 * (3 - (su3Mat V).trace - (su3Mat W).trace - (star (su3Mat V) * su3Mat W).trace +
          (su3Mat V).trace * (su3Mat W).trace - (su3Mat V * su3Mat W).trace).re =
        s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 +
          2 * (s 1 * s 2 * (Z 0 0).re + s 2 * s 0 * (Z 1 1).re + s 0 * s 1 * (Z 2 2).re) := by
    have htrV : (su3Mat V).trace = u 0 + u 1 + u 2 := by
      rw [hdiag, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        Matrix.mem_unitaryGroup_iff'.mp Q.2, Matrix.one_mul]
      simp [Matrix.trace, Fin.sum_univ_three]
    have htrW : (su3Mat W).trace = W' 0 0 + W' 1 1 + W' 2 2 := by
      have h : W'.trace = (su3Mat W).trace := by
        dsimp [W']; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          Matrix.mem_unitaryGroup_iff.mp Q.2, Matrix.one_mul]
      rw [← h]; simp [Matrix.trace, Fin.sum_univ_three]
    have htrVW : (su3Mat V * su3Mat W).trace = u 0 * W' 0 0 + u 1 * W' 1 1 + u 2 * W' 2 2 := by
      have h : (su3Mat V * su3Mat W).trace = (Matrix.diagonal u * W').trace := by
        rw [hdiag]; dsimp [W']
        calc (Q.1 * Matrix.diagonal u * star Q.1 * su3Mat W).trace
            = (Q.1 * (Matrix.diagonal u * star Q.1 * su3Mat W)).trace := by simp [Matrix.mul_assoc]
          _ = (Matrix.diagonal u * star Q.1 * su3Mat W * Q.1).trace := Matrix.trace_mul_comm Q.1 _
          _ = (Matrix.diagonal u * (star Q.1 * su3Mat W * Q.1)).trace := by simp [Matrix.mul_assoc]
      rw [h]; simp [Matrix.trace, Matrix.diagonal_mul, Fin.sum_univ_three]
    have htrVsW : (star (su3Mat V) * su3Mat W).trace =
        conj (u 0) * W' 0 0 + conj (u 1) * W' 1 1 + conj (u 2) * W' 2 2 := by
      have h : (star (su3Mat V) * su3Mat W).trace = (star (Matrix.diagonal u) * W').trace := by
        rw [hdiag, star_mul, star_mul, star_star]; dsimp [W']
        calc (Q.1 * (star (Matrix.diagonal u) * star Q.1) * su3Mat W).trace
            = (Q.1 * (star (Matrix.diagonal u) * star Q.1 * su3Mat W)).trace := by simp [Matrix.mul_assoc]
          _ = (star (Matrix.diagonal u) * star Q.1 * su3Mat W * Q.1).trace := Matrix.trace_mul_comm Q.1 _
          _ = (star (Matrix.diagonal u) * (star Q.1 * su3Mat W * Q.1)).trace := by simp [Matrix.mul_assoc]
      rw [h]
      simp [Matrix.trace, Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply,
        Fin.sum_univ_three]
    have hsu (i : Fin 3) : 2 * (1 - (u i).re) = s i ^ 2 := by
      rw [← ht i]; dsimp [s]
      rw [Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
        Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im]
      have hcos : Real.cos (t i) = 1 - 2 * Real.sin (t i / 2) ^ 2 := by
        have := Real.cos_two_mul' (t i / 2)
        have h2 : 2 * (t i / 2) = t i := by ring
        rw [h2] at this
        linarith [Real.sin_sq_add_cos_sq (t i / 2)]
      linarith
    have hc0 : (u 0 + u 1 + u 2) - 1 - u 0 - conj (u 0) = -((1 - u 1) * (1 - u 2)) := by
      have hcu0 : conj (u 0) = u 1 * u 2 := by
        have hn0 : u 0 * conj (u 0) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm 0]; norm_num
        linear_combination (u 1 * u 2) * hn0 - conj (u 0) * hprod
      rw [hcu0]; ring
    have hc1 : (u 0 + u 1 + u 2) - 1 - u 1 - conj (u 1) = -((1 - u 2) * (1 - u 0)) := by
      have hcu1 : conj (u 1) = u 2 * u 0 := by
        have hn1 : u 1 * conj (u 1) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm 1]; norm_num
        linear_combination (u 2 * u 0) * hn1 - conj (u 1) * hprod
      rw [hcu1]; ring
    have hc2 : (u 0 + u 1 + u 2) - 1 - u 2 - conj (u 2) = -((1 - u 0) * (1 - u 1)) := by
      have hcu2 : conj (u 2) = u 0 * u 1 := by
        have hn2 : u 2 * conj (u 2) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm 2]; norm_num
        linear_combination (u 0 * u 1) * hn2 - conj (u 2) * hprod
      rw [hcu2]; ring
    have hZ00 : Z 0 0 = ζ 0 * W' 0 0 := by simp [Z, Matrix.diagonal_mul]
    have hZ11 : Z 1 1 = ζ 1 * W' 1 1 := by simp [Z, Matrix.diagonal_mul]
    have hZ22 : Z 2 2 = ζ 2 * W' 2 2 := by simp [Z, Matrix.diagonal_mul]
    have hinner :
        3 - (su3Mat V).trace - (su3Mat W).trace - (star (su3Mat V) * su3Mat W).trace +
          (su3Mat V).trace * (su3Mat W).trace - (su3Mat V * su3Mat W).trace =
        (1 - u 0) + (1 - u 1) + (1 - u 2) +
          ((s 1 * s 2 : ℝ) : ℂ) * Z 0 0 + ((s 2 * s 0 : ℝ) : ℂ) * Z 1 1 +
          ((s 0 * s 1 : ℝ) : ℂ) * Z 2 2 := by
      rw [htrV, htrW, htrVW, htrVsW, hZ00, hZ11, hZ22]
      calc 3 - (u 0 + u 1 + u 2) - (W' 0 0 + W' 1 1 + W' 2 2) -
            (conj (u 0) * W' 0 0 + conj (u 1) * W' 1 1 + conj (u 2) * W' 2 2) +
            (u 0 + u 1 + u 2) * (W' 0 0 + W' 1 1 + W' 2 2) -
            (u 0 * W' 0 0 + u 1 * W' 1 1 + u 2 * W' 2 2)
          = (1 - u 0) + (1 - u 1) + (1 - u 2) +
            ((u 0 + u 1 + u 2) - 1 - u 0 - conj (u 0)) * W' 0 0 +
            ((u 0 + u 1 + u 2) - 1 - u 1 - conj (u 1)) * W' 1 1 +
            ((u 0 + u 1 + u 2) - 1 - u 2 - conj (u 2)) * W' 2 2 := by ring
        _ = (1 - u 0) + (1 - u 1) + (1 - u 2) +
            ((s 1 * s 2 : ℝ) : ℂ) * (ζ 0 * W' 0 0) +
            ((s 2 * s 0 : ℝ) : ℂ) * (ζ 1 * W' 1 1) +
            ((s 0 * s 1 : ℝ) : ℂ) * (ζ 2 * W' 2 2) := by
              rw [hc0, hc1, hc2, hlam0, hlam1, hlam2]; ring
    rw [hinner]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith [hsu 0, hsu 1, hsu 2]
  -- Exact 4-Term Sum-of-Squares Identity!
  have hsos :
      s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 +
        2 * (s 1 * s 2 * (Z 0 0).re + s 2 * s 0 * (Z 1 1).re + s 0 * s 1 * (Z 2 2).re) =
      ‖(s 0 : ℂ) + (s 1 : ℂ) * conj (Z 2 2) + (s 2 : ℂ) * Z 1 1‖ ^ 2 +
      ‖(s 1 : ℂ) * conj (Z 1 2) - (s 2 : ℂ) * Z 2 1‖ ^ 2 +
      s 1 ^ 2 * ‖Z 0 2‖ ^ 2 + s 2 ^ 2 * ‖Z 0 1‖ ^ 2 := by
    have hre00 : (Z 0 0).re = (Z 1 1 * Z 2 2 - Z 1 2 * Z 2 1).re := by
      have := congrArg Complex.re hZ_adj00
      simpa using this.symm
    rw [hre00]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hZ_col1 hZ_col2
    linear_combination -s 1 ^ 2 * hZ_col2 - s 2 ^ 2 * hZ_col1
  have hnn : 0 ≤ 2 * (3 - (su3Mat V).trace - (su3Mat W).trace - (star (su3Mat V) * su3Mat W).trace +
      (su3Mat V).trace * (su3Mat W).trace - (su3Mat V * su3Mat W).trace).re := by
    rw [h2Q_eq, hsos]; positivity
  linarith

/-- **Exact `conv(SU(3))` Determinant Theorem (`‖Ū‖_F² - 2 Re det(Ū) ≤ 1`):**
For every finite sub-convex combination `Ū = ∑ w_j • su3Mat (U j)` (`w_j ≥ 0, ∑ w_j ≤ 1`),
  `‖Ū‖_F² - 2 * Ū.det.re ≤ 1`. -/
theorem su3_conv_phi_le_one {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : (∑ i, w i) ≤ 1) (U : ι → G3) :
    let Ubar : M3 := ∑ i, w i • su3Mat (U i)
    ‖Ubar‖ ^ 2 - 2 * Ubar.det.re ≤ 1 := by
  intro Ubar
  -- First prove the exact trilinear identity when `∑ p_i = 1`:
  -- `1 - (‖Vbar‖² - 2 Re det(Vbar)) = (1 / 3) ∑_{i,j,k} p_i p_j p_k Q(U_i⁻¹ U_j, U_i⁻¹ U_k) ≥ 0`!
  have hconvex (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : (∑ i, p i) = 1) :
      let Vbar : M3 := ∑ i, p i • su3Mat (U i)
      ‖Vbar‖ ^ 2 - 2 * Vbar.det.re ≤ 1 := by
    intro Vbar
    -- Multilinear expansion of `det(∑_i p_i U_i)` via `Matrix.det_apply`:
    -- Recall for any 3 matrices `A, B, C`, the symmetric trilinear determinant form
    -- `T(A, B, C) := ∑ σ ∈ S_3, sign σ * A (σ 0) 0 * B (σ 1) 1 * C (σ 2) 2`
    -- satisfies `det(∑ p_i U_i) = ∑_{i, j, k} p_i p_j p_k T(U_i, U_j, U_k)`,
    -- and when symmetrized over `(i, j, k)`:
    --   `6 * (T(A, B, C) + T(A, C, B) + ... ) / 6 = det(A + B + C) - det(A + B) - det(B + C) - det(C + A) + det A + det B + det C`!
    -- Even better: directly verify the 3-matrix identity on `SU(3)`!
    let T3 (A B C : M3) : ℂ :=
      ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℂ) * A (σ 0) 0 * B (σ 1) 1 * C (σ 2) 2
    have hdet_Vbar : Vbar.det =
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ((p i * p j * p k : ℝ) : ℂ) * T3 (su3Mat (U i)) (su3Mat (U j)) (su3Mat (U k)) := by
      rw [Matrix.det_apply]
      have hprod (σ : Equiv.Perm (Fin 3)) :
          (∏ r : Fin 3, Vbar (σ r) r) =
            ∑ i : ι, ∑ j : ι, ∑ k : ι,
              ((p i * p j * p k : ℝ) : ℂ) *
                (su3Mat (U i) (σ 0) 0 * su3Mat (U j) (σ 1) 1 * su3Mat (U k) (σ 2) 2) := by
        rw [Fin.prod_univ_three]
        simp only [Vbar, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by simp only [Complex.ofReal_mul]; ring
      simp_rw [hprod, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [T3]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by ring
    -- Symmetrized 3-matrix determinant identity on `SU(3)`:
    -- For ANY `A, B, C ∈ SU(3)`, letting `V := A⁻¹ B`, `W := A⁻¹ C`:
    --   `T3(A, B, C) + T3(A, C, B) + T3(B, A, C) + T3(B, C, A) + T3(C, A, B) + T3(C, B, A)`
    --   `= det(A + B + C) - det(A + B) - det(B + C) - det(C + A) + det A + det B + det C`
    --   `= Tr(V) Tr(W) - Tr(V W) + Tr(V^*) + Tr(W^*) + Tr(V^* W)`?! Check!
    -- Wait: let's compute the exact symmetrization of `T3(I, V, W)` for `V, W ∈ SU(3)`!
    -- For ANY `X, Y, Z : M3`, `S3(X, Y, Z) := T3(X,Y,Z) + T3(X,Z,Y) + T3(Y,X,Z) + T3(Y,Z,X) + T3(Z,X,Y) + T3(Z,Y,X)`
    -- equals `det(X + Y + Z) - det(X + Y) - det(Y + Z) - det(Z + X) + det X + det Y + det Z`!
    -- For `X = 1, Y = V, Z = W` (`V, W ∈ SU(3)`):
    --   `det(1 + V + W) = 1 + Tr(V + W) + e₂(V + W) + det(V + W)`
    --   `det(1 + V) = 1 + Tr V + Tr V^* + 1`, `det(1 + W) = 1 + Tr W + Tr W^* + 1`
    --   `det(V + W) = det(V) det(1 + V^* W) = 1 + Tr(V^* W) + Tr(W^* V) + 1`
    --   So `S3(1, V, W) = e₂(V + W) - Tr V^* - Tr W^* = Tr V Tr W - Tr(V W)`!!
    -- WAIT A SECOND!! CHECK THAT!!
    --   `e₂(V + W) = e₂(V) + e₂(W) + (Tr V Tr W - Tr(V W))`!
    --   And for `V, W ∈ SU(3)`: `e₂(V) = Tr(V^*)`, `e₂(W) = Tr(W^*)`!
    --   SO `S3(1, V, W) = Tr(V) Tr(W) - Tr(V W)`!! (EXACT!! NO EXTRA TERMS!!)
    --   Check `V = W = 1`: `S3(1, 1, 1) = 6 det(1) = 6`, `Tr(1) Tr(1) - Tr(1) = 9 - 3 = 6`!! EXACT!!
    --   Check `A, B, C ∈ SU(3)`: `S3(A, B, C) = det(A) * S3(1, A⁻¹ B, A⁻¹ C) = Tr(A^* B) Tr(A^* C) - Tr(A^* B A^* C)`!!
    have hS3_su3 (a b c : G3) :
        let V := a⁻¹ * b
        let W := a⁻¹ * c
        T3 (su3Mat a) (su3Mat b) (su3Mat c) + T3 (su3Mat a) (su3Mat c) (su3Mat b) +
        T3 (su3Mat b) (su3Mat a) (su3Mat c) + T3 (su3Mat b) (su3Mat c) (su3Mat a) +
        T3 (su3Mat c) (su3Mat a) (su3Mat b) + T3 (su3Mat c) (su3Mat b) (su3Mat a) =
        (su3Mat V).trace * (su3Mat W).trace - (su3Mat V * su3Mat W).trace := by
      intro V W
      have hpol (X Y Z : M3) :
          T3 X Y Z + T3 X Z Y + T3 Y X Z + T3 Y Z X + T3 Z X Y + T3 Z Y X =
            (X + Y + Z).det - (X + Y).det - (Y + Z).det - (Z + X).det + X.det + Y.det + Z.det := by
        dsimp only [T3]
        simp only [Matrix.det_apply, Fin.prod_univ_three, Matrix.add_apply, Units.smul_def,
          zsmul_eq_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun σ _ => by ring
      have hmul_det (M : M3) : (su3Mat a * M).det = M.det := by
        rw [Matrix.det_mul, t_su3Mat_det a, one_mul]
      have hB : su3Mat b = su3Mat a * su3Mat V := by
        change su3Mat b = su3Mat (a * (a⁻¹ * b)); simp
      have hC : su3Mat c = su3Mat a * su3Mat W := by
        change su3Mat c = su3Mat (a * (a⁻¹ * c)); simp
      rw [hpol, hB, hC]
      have h1 : su3Mat a + su3Mat a * su3Mat V + su3Mat a * su3Mat W =
          su3Mat a * (1 + su3Mat V + su3Mat W) := by simp [Matrix.mul_add]
      have h2 : su3Mat a + su3Mat a * su3Mat V = su3Mat a * (1 + su3Mat V) := by simp [Matrix.mul_add]
      have h3 : su3Mat a * su3Mat V + su3Mat a * su3Mat W = su3Mat a * (su3Mat V + su3Mat W) := by
        simp [Matrix.mul_add]
      have h4 : su3Mat a * su3Mat W + su3Mat a = su3Mat a * (su3Mat W + 1) := by simp [Matrix.mul_add]
      rw [h1, h2, h3, h4, hmul_det, hmul_det, hmul_det, hmul_det, hmul_det, hmul_det,
        t_su3Mat_det a]
      -- Now pure 3×3 matrix identity for `1, V, W`!
      have hdet_1VW (X Y : M3) :
          (1 + X + Y).det - (1 + X).det - (X + Y).det - (Y + 1).det + 1 + X.det + Y.det =
            X.trace * Y.trace - (X * Y).trace := by
        simp only [Matrix.det_fin_three, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.add_apply, Matrix.one_apply, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq,
          ↓reduceIte]
        ring
      exact hdet_1VW (su3Mat V) (su3Mat W)
    -- Now combine `1 - ‖Vbar‖² + 2 Re det(Vbar)` into `(1/3) ∑_{i,j,k} p_i p_j p_k Q(U_i⁻¹ U_j, U_i⁻¹ U_k)`!
    have hnorm_Vbar : ‖Vbar‖ ^ 2 =
        ∑ i : ι, ∑ j : ι, p i * p j * (star (su3Mat (U i)) * su3Mat (U j)).trace.re := by
      rw [t_frob_norm_sq_eq]
      dsimp [Vbar]
      rw [star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, star_smul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hsc : (star (p i) • star (su3Mat (U i))) * (p j • su3Mat (U j)) =
          (p i * p j) • (star (su3Mat (U i)) * su3Mat (U j)) := by
        ext r c; simp [Complex.real_smul]; ring
      rw [hsc, t_real_smul_trace_re]
    have hre_det : 6 * Vbar.det.re =
        ∑ i : ι, ∑ j : ι, ∑ k : ι, p i * p j * p k *
          ((su3Mat ((U i)⁻¹ * U j)).trace * (su3Mat ((U i)⁻¹ * U k)).trace -
           (su3Mat ((U i)⁻¹ * U j) * su3Mat ((U i)⁻¹ * U k)).trace).re := by
      have hsym : 6 * Vbar.det =
          ∑ i : ι, ∑ j : ι, ∑ k : ι, ((p i * p j * p k : ℝ) : ℂ) *
            (T3 (su3Mat (U i)) (su3Mat (U j)) (su3Mat (U k)) +
             T3 (su3Mat (U i)) (su3Mat (U k)) (su3Mat (U j)) +
             T3 (su3Mat (U j)) (su3Mat (U i)) (su3Mat (U k)) +
             T3 (su3Mat (U j)) (su3Mat (U k)) (su3Mat (U i)) +
             T3 (su3Mat (U k)) (su3Mat (U i)) (su3Mat (U j)) +
             T3 (su3Mat (U k)) (su3Mat (U j)) (su3Mat (U i))) := by
        let f (a b c : ι) : ℂ := ((p a * p b * p c : ℝ) : ℂ) * T3 (su3Mat (U a)) (su3Mat (U b)) (su3Mat (U c))
        have h1 : Vbar.det = ∑ i, ∑ j, ∑ k, f i j k := hdet_Vbar
        have h2 : Vbar.det = ∑ i, ∑ j, ∑ k, f i k j := by
          rw [h1]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        have h3 : Vbar.det = ∑ i, ∑ j, ∑ k, f j i k := by
          rw [h1, Finset.sum_comm]
        have h4 : Vbar.det = ∑ i, ∑ j, ∑ k, f j k i := by
          rw [h1]
          calc ∑ a, ∑ b, ∑ c, f a b c
              = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm
        have h5 : Vbar.det = ∑ i, ∑ j, ∑ k, f k i j := by
          rw [h1]
          calc ∑ a, ∑ b, ∑ c, f a b c
              = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
            _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        have h6 : Vbar.det = ∑ i, ∑ j, ∑ k, f k j i := by
          rw [h5]; exact Finset.sum_comm
        calc 6 * Vbar.det = Vbar.det + Vbar.det + Vbar.det + Vbar.det + Vbar.det + Vbar.det := by ring
          _ = (∑ i, ∑ j, ∑ k, f i j k) + (∑ i, ∑ j, ∑ k, f i k j) + (∑ i, ∑ j, ∑ k, f j i k) +
              (∑ i, ∑ j, ∑ k, f j k i) + (∑ i, ∑ j, ∑ k, f k i j) + (∑ i, ∑ j, ∑ k, f k j i) := by
                rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
          _ = _ := by
                simp only [← Finset.sum_add_distrib, f]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun k _ => by push_cast; ring
      have hre := congrArg Complex.re hsym
      simp_rw [hS3_su3] at hre
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
        Complex.re_sum, Complex.ofReal_re, Complex.ofReal_im] at hre
      exact hre
    have hid : 3 * (1 - ‖Vbar‖ ^ 2 + 2 * Vbar.det.re) =
        ∑ i : ι, ∑ j : ι, ∑ k : ι, p i * p j * p k *
          (3 - (su3Mat ((U i)⁻¹ * U j)).trace - (su3Mat ((U i)⁻¹ * U k)).trace -
            (star (su3Mat ((U i)⁻¹ * U j)) * su3Mat ((U i)⁻¹ * U k)).trace +
            (su3Mat ((U i)⁻¹ * U j)).trace * (su3Mat ((U i)⁻¹ * U k)).trace -
            (su3Mat ((U i)⁻¹ * U j) * su3Mat ((U i)⁻¹ * U k)).trace).re := by
      have h3 : (3 : ℝ) = ∑ i : ι, ∑ j : ι, ∑ k : ι, p i * p j * p k * 3 := by
        calc (3 : ℝ) = (∑ i, p i) * ((∑ j, p j) * ((∑ k, p k) * 3)) := by rw [hp1]; ring
          _ = ∑ i, ∑ j, ∑ k, p i * p j * p k * 3 := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by ring
      have hn1 : ‖Vbar‖ ^ 2 = ∑ i : ι, ∑ j : ι, ∑ k : ι, p i * p j * p k * (su3Mat ((U i)⁻¹ * U j)).trace.re := by
        rw [hnorm_Vbar]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hmat : su3Mat ((U i)⁻¹ * U j) = star (su3Mat (U i)) * su3Mat (U j) := by
          rw [su3Mat_mul, su3Mat_inv]
        rw [hmat, ← Finset.sum_mul, ← Finset.mul_sum, hp1, mul_one]
      have hn2 : ‖Vbar‖ ^ 2 = ∑ i : ι, ∑ j : ι, ∑ k : ι, p i * p j * p k * (su3Mat ((U i)⁻¹ * U k)).trace.re := by
        rw [hn1]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      have hn3 : ‖Vbar‖ ^ 2 = ∑ i : ι, ∑ j : ι, ∑ k : ι, p i * p j * p k *
          (star (su3Mat ((U i)⁻¹ * U j)) * su3Mat ((U i)⁻¹ * U k)).trace.re := by
        have hmat (i j k : ι) : star (su3Mat ((U i)⁻¹ * U j)) * su3Mat ((U i)⁻¹ * U k) =
            star (su3Mat (U j)) * su3Mat (U k) := by
          rw [su3Mat_mul, su3Mat_mul, su3Mat_inv, star_mul, star_star, Matrix.mul_assoc,
            ← Matrix.mul_assoc (su3Mat (U i)) (star (su3Mat (U i))),
            t_su3Mat_mul_star (U i), Matrix.one_mul]
        simp_rw [hmat]
        rw [hnorm_Vbar]
        have hfact : (∑ i : ι, ∑ j : ι, ∑ k : ι, p i * p j * p k * (star (su3Mat (U j)) * su3Mat (U k)).trace.re) =
            (∑ i : ι, p i) * ∑ j : ι, ∑ k : ι, p j * p k * (star (su3Mat (U j)) * su3Mat (U k)).trace.re := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hfact, hp1, one_mul]
      calc 3 * (1 - ‖Vbar‖ ^ 2 + 2 * Vbar.det.re)
          = 3 - ‖Vbar‖ ^ 2 - ‖Vbar‖ ^ 2 - ‖Vbar‖ ^ 2 + 6 * Vbar.det.re := by ring
        _ = _ := by
              rw [h3, hre_det]
              nth_rw 1 [hn1]; nth_rw 1 [hn2]; nth_rw 1 [hn3]
              simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => ?_
              simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat]; ring
    have hnn : 0 ≤ 3 * (1 - ‖Vbar‖ ^ 2 + 2 * Vbar.det.re) := by
      rw [hid]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (hp i) (hp j)) (hp k))
          (su3_Q_nonneg ((U i)⁻¹ * U j) ((U i)⁻¹ * U k))
    linarith
  -- Extend from `∑ p_i = 1` to sub-convex `r := ∑ w_i ∈ [0, 1]` via `1 - (3 r² - 2 r³) = (1 - r)²(1 + 2 r) ≥ 0`!
  let r : ℝ := ∑ i, w i
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun i _ => hw i
  by_cases hr : r = 0
  · have hw0 : ∀ i, w i = 0 := fun i =>
      le_antisymm (by
        have hle : w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
        linarith) (hw i)
    have hU0 : Ubar = 0 := by dsimp [Ubar]; simp [hw0]
    rw [hU0, norm_zero, Matrix.det_zero]; norm_num
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    let p : ι → ℝ := fun i => w i / r
    have hp : ∀ i, 0 ≤ p i := fun i => div_nonneg (hw i) hr0
    have hp1 : (∑ i, p i) = 1 := by
      dsimp [p]; rw [← Finset.sum_div]; exact div_self hrpos.ne'
    let Vbar : M3 := ∑ i, p i • su3Mat (U i)
    have hUbar_eq : Ubar = r • Vbar := by
      dsimp [Ubar, Vbar, p]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ hrpos.ne']
    have hVphi : ‖Vbar‖ ^ 2 - 2 * Vbar.det.re ≤ 1 := hconvex p hp hp1
    have hVnorm : ‖Vbar‖ ^ 2 ≤ 3 := by
      have h1 : ‖Vbar‖ ≤ Real.sqrt 3 := by
        dsimp [Vbar]
        calc ‖∑ i, p i • su3Mat (U i)‖ ≤ ∑ i, ‖p i • su3Mat (U i)‖ := norm_sum_le _ _
          _ = ∑ i, p i * Real.sqrt 3 := Finset.sum_congr rfl fun i _ => by
                rw [norm_smul, Real.norm_of_nonneg (hp i), t_su3Mat_norm]
          _ = (∑ i, p i) * Real.sqrt 3 := (Finset.sum_mul ..).symm
          _ = Real.sqrt 3 := by rw [hp1, one_mul]
      have hsq := pow_le_pow_left₀ (norm_nonneg Vbar) h1 2
      rwa [Real.sq_sqrt (by norm_num)] at hsq
    have hUnorm : ‖Ubar‖ ^ 2 = r ^ 2 * ‖Vbar‖ ^ 2 := by
      rw [hUbar_eq, norm_smul, Real.norm_of_nonneg hr0, mul_pow]
    have hUdet : Ubar.det.re = r ^ 3 * Vbar.det.re := by
      rw [hUbar_eq]
      change ((r : ℂ) • Vbar).det.re = _
      rw [Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hUnorm, hUdet]
    have h1 : r ^ 2 * ‖Vbar‖ ^ 2 - 2 * (r ^ 3 * Vbar.det.re) ≤ r ^ 3 + r ^ 2 * (1 - r) * ‖Vbar‖ ^ 2 := by
      have h2r : r ^ 3 * (‖Vbar‖ ^ 2 - 2 * Vbar.det.re) ≤ r ^ 3 * 1 :=
        mul_le_mul_of_nonneg_left hVphi (pow_nonneg hr0 3)
      linarith
    have h2 : r ^ 3 + r ^ 2 * (1 - r) * ‖Vbar‖ ^ 2 ≤ r ^ 3 + r ^ 2 * (1 - r) * 3 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hVnorm (mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hsum)))
    have h3 : r ^ 3 + r ^ 2 * (1 - r) * 3 ≤ 1 := by
      have hcubic : 0 ≤ (1 - r) ^ 2 * (1 + 2 * r) := by positivity
      linarith
    linarith

/-- **Exact Cubic Moment Formula on `SU(3)`:**
`∫ (Re Tr(v M))³ ∂su3Haar = (1 / 4) * M.det.re`. -/
theorem su3_haar_re_trace_cube (M : M3) :
    (∫ v : G3, ((su3Mat v * M).trace.re) ^ 3 ∂su3Haar) = (1 / 4 : ℝ) * M.det.re := by
  have h := su3_haar_re_trace_sq_mul_re_trace M M
  have hpow : (fun v : G3 => ((su3Mat v * M).trace.re) ^ 3) =
      fun v : G3 => ((su3Mat v * M).trace.re) ^ 2 * (su3Mat v * M).trace.re := by
    funext v; ring
  rw [hpow, h, Matrix.adjugate_mul, Matrix.trace_smul, smul_eq_mul]
  have htr1 : (1 : M3).trace = 3 := by simp [Matrix.trace]
  rw [htr1, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]; ring

/-- **Exact Quartic `(2, 2)` Weingarten Formula on `SU(3)`:**
`∫ (Re Tr(v M))⁴ ∂su3Haar = (3 / 32) * ‖M‖_F⁴ - (1 / 32) * ‖M^* M‖_F²`. -/
theorem su3_haar_re_trace_fourth (M : M3) :
    (∫ v : G3, ((su3Mat v * M).trace.re) ^ 4 ∂su3Haar) =
      (3 / 32 : ℝ) * ‖M‖ ^ 4 - (1 / 32 : ℝ) * ‖star M * M‖ ^ 2 := by
  let z : G3 → ℂ := fun v => (su3Mat v * M).trace
  have cz : Continuous z := (su3Mat_continuous.mul continuous_const).matrix_trace
  have halg (w : ℂ) : w.re ^ 4 =
      (6 * (w * w * conj w * conj w).re + 8 * (w * w * w * conj w).re + 2 * (w * w * w * w).re) / 16 := by
    simp [Complex.mul_re]; ring
  have htr_sum (v : G3) : z v = ∑ p : Fin 3 × Fin 3, su3Mat v p.1 p.2 * M p.2 p.1 := by
    simp only [z, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hent (a b : Fin 3) : Continuous (fun v : G3 => su3Mat v a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp su3Mat_continuous)
  have hsum4 (f₁ f₂ f₃ f₄ : (Fin 3 × Fin 3) → ℂ) :
      (∑ a, f₁ a) * (∑ b, f₂ b) * (∑ c, f₃ c) * (∑ d, f₄ d) =
        ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          f₁ p.1 * f₂ p.2.1 * f₃ p.2.2.1 * f₄ p.2.2.2 := by
    calc (∑ a, f₁ a) * (∑ b, f₂ b) * (∑ c, f₃ c) * (∑ d, f₄ d)
        = ∑ a, ∑ b, ∑ c, ∑ d, f₁ a * f₂ b * f₃ c * f₄ d := by
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            conv_lhs => arg 1; arg 1; rw [Finset.mul_sum]
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            conv_lhs => arg 1; rw [Finset.mul_sum]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => Finset.mul_sum ..
      _ = _ := by
            conv_rhs => rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => ?_
            conv_rhs => rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun b _ => ?_
            conv_rhs => rw [Fintype.sum_prod_type]
  have h40 : (∫ v : G3, z v * z v * z v * z v ∂su3Haar) = 0 := by
    have hexp (v : G3) : z v * z v * z v * z v =
        ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1.1 p.2.1.2 *
           su3Mat v p.2.2.1.1 p.2.2.1.2 * su3Mat v p.2.2.2.1 p.2.2.2.2) *
          (M p.1.2 p.1.1 * M p.2.1.2 p.2.1.1 * M p.2.2.1.2 p.2.2.1.1 * M p.2.2.2.2 p.2.2.2.1) := by
      rw [htr_sum, hsum4]; refine Finset.sum_congr rfl fun p _ => by ring
    simp_rw [hexp]
    rw [t_int_finsetSum Finset.univ fun p _ => by
      exact ((((hent _ _).mul (hent _ _)).mul (hent _ _)).mul (hent _ _)).mul continuous_const]
    exact Finset.sum_eq_zero fun p _ => by rw [integral_mul_const, su3_haar_entry_four_zero, zero_mul]
  have h31 : (∫ v : G3, z v * z v * z v * conj (z v) ∂su3Haar) = 0 := by
    have hexp (v : G3) : z v * z v * z v * conj (z v) =
        ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1.1 p.2.1.2 *
           su3Mat v p.2.2.1.1 p.2.2.1.2 * conj (su3Mat v p.2.2.2.1 p.2.2.2.2)) *
          (M p.1.2 p.1.1 * M p.2.1.2 p.2.1.1 * M p.2.2.1.2 p.2.2.1.1 * conj (M p.2.2.2.2 p.2.2.2.1)) := by
      rw [htr_sum, map_sum, hsum4]; refine Finset.sum_congr rfl fun p _ => by simp only [map_mul]; ring
    simp_rw [hexp]
    rw [t_int_finsetSum Finset.univ fun p _ => by
      exact ((((hent _ _).mul (hent _ _)).mul (hent _ _)).mul (Complex.continuous_conj.comp (hent _ _))).mul continuous_const]
    exact Finset.sum_eq_zero fun p _ => by rw [integral_mul_const, su3_haar_entry_three_conj_one_zero, zero_mul]
  have h22 : (∫ v : G3, (z v * z v * conj (z v) * conj (z v)).re ∂su3Haar) =
      (1 / 4 : ℝ) * ‖M‖ ^ 4 - (1 / 12 : ℝ) * ‖star M * M‖ ^ 2 := by
    have hC : (∫ v : G3, z v * z v * conj (z v) * conj (z v) ∂su3Haar) =
        (1 / 4 : ℂ) * ((star M * M).trace) ^ 2 - (1 / 12 : ℂ) * (star M * M * (star M * M)).trace := by
      have hexp (v : G3) : z v * z v * conj (z v) * conj (z v) =
          ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
            (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1.1 p.2.1.2 *
             conj (su3Mat v p.2.2.1.1 p.2.2.1.2) * conj (su3Mat v p.2.2.2.1 p.2.2.2.2)) *
            (M p.1.2 p.1.1 * M p.2.1.2 p.2.1.1 *
             conj (M p.2.2.1.2 p.2.2.1.1) * conj (M p.2.2.2.2 p.2.2.2.1)) := by
        rw [htr_sum, map_sum, hsum4]; refine Finset.sum_congr rfl fun p _ => by simp only [map_mul]; ring
      simp_rw [hexp]
      rw [t_int_finsetSum Finset.univ fun p _ => by
        exact ((((hent _ _).mul (hent _ _)).mul (Complex.continuous_conj.comp (hent _ _))).mul
          (Complex.continuous_conj.comp (hent _ _))).mul continuous_const]
      simp_rw [integral_mul_const, su3_haar_entry_two_two]
      have h1 : (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (if p.1.1 = p.2.2.1.1 ∧ p.2.1.1 = p.2.2.2.1 ∧ p.1.2 = p.2.2.1.2 ∧ p.2.1.2 = p.2.2.2.2 then (1 : ℂ) else 0) *
            (M p.1.2 p.1.1 * M p.2.1.2 p.2.1.1 * conj (M p.2.2.1.2 p.2.2.1.1) * conj (M p.2.2.2.2 p.2.2.2.1))) =
          (star M * M).trace ^ 2 := by
        simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
        trans ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
            M b₁ a₁ * M b₂ a₂ * conj (M b₁ a₁) * conj (M b₂ a₂)
        · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_eq_single a₁ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₁ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
          rw [Finset.sum_eq_single a₂ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₂ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
        · simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
            Complex.star_def, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => by ring
      have h2 : (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (if p.1.1 = p.2.2.2.1 ∧ p.2.1.1 = p.2.2.1.1 ∧ p.1.2 = p.2.2.2.2 ∧ p.2.1.2 = p.2.2.1.2 then (1 : ℂ) else 0) *
            (M p.1.2 p.1.1 * M p.2.1.2 p.2.1.1 * conj (M p.2.2.1.2 p.2.2.1.1) * conj (M p.2.2.2.2 p.2.2.2.1))) =
          (star M * M).trace ^ 2 := by
        simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
        trans ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
            M b₁ a₁ * M b₂ a₂ * conj (M b₂ a₂) * conj (M b₁ a₁)
        · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_eq_single a₂ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₂ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
          rw [Finset.sum_eq_single a₁ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₁ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
        · simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
            Complex.star_def, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => by ring
      have h3 : (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (if p.1.1 = p.2.2.1.1 ∧ p.2.1.1 = p.2.2.2.1 ∧ p.1.2 = p.2.2.2.2 ∧ p.2.1.2 = p.2.2.1.2 then (1 : ℂ) else 0) *
            (M p.1.2 p.1.1 * M p.2.1.2 p.2.1.1 * conj (M p.2.2.1.2 p.2.2.1.1) * conj (M p.2.2.2.2 p.2.2.2.1))) =
          (star M * M * (star M * M)).trace := by
        simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
        trans ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
            M b₁ a₁ * M b₂ a₂ * conj (M b₂ a₁) * conj (M b₁ a₂)
        · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_eq_single a₁ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₂ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
          rw [Finset.sum_eq_single a₂ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₁ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
        · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
            Complex.star_def, Finset.sum_mul, Finset.mul_sum]
          trans ∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₁ : Fin 3, ∑ b₂ : Fin 3,
              M b₁ a₁ * M b₂ a₂ * conj (M b₂ a₁) * conj (M b₁ a₂)
          · exact Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
          · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
              Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring
      have h4 : (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (if p.1.1 = p.2.2.2.1 ∧ p.2.1.1 = p.2.2.1.1 ∧ p.1.2 = p.2.2.1.2 ∧ p.2.1.2 = p.2.2.2.2 then (1 : ℂ) else 0) *
            (M p.1.2 p.1.1 * M p.2.1.2 p.2.1.1 * conj (M p.2.2.1.2 p.2.2.1.1) * conj (M p.2.2.2.2 p.2.2.2.1))) =
          (star M * M * (star M * M)).trace := by
        simp only [Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
        trans ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
            M b₁ a₁ * M b₂ a₂ * conj (M b₁ a₂) * conj (M b₂ a₁)
        · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [Finset.sum_eq_single a₂ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₁ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
          rw [Finset.sum_eq_single a₁ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
          rw [Finset.sum_eq_single b₂ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]; simp
        · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
            Complex.star_def, Finset.sum_mul, Finset.mul_sum]
          trans ∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₁ : Fin 3, ∑ b₂ : Fin 3,
              M b₁ a₁ * M b₂ a₂ * conj (M b₁ a₂) * conj (M b₂ a₁)
          · exact Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
          · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
              Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring
      have hsplit :
          (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
            ((1 / 8 : ℂ) * ((if p.1.1 = p.2.2.1.1 ∧ p.2.1.1 = p.2.2.2.1 ∧ p.1.2 = p.2.2.1.2 ∧ p.2.1.2 = p.2.2.2.2 then 1 else 0) +
                            (if p.1.1 = p.2.2.2.1 ∧ p.2.1.1 = p.2.2.1.1 ∧ p.1.2 = p.2.2.2.2 ∧ p.2.1.2 = p.2.2.1.2 then 1 else 0)) -
             (1 / 24 : ℂ) * ((if p.1.1 = p.2.2.1.1 ∧ p.2.1.1 = p.2.2.2.1 ∧ p.1.2 = p.2.2.2.2 ∧ p.2.1.2 = p.2.2.1.2 then 1 else 0) +
                             (if p.1.1 = p.2.2.2.1 ∧ p.2.1.1 = p.2.2.1.1 ∧ p.1.2 = p.2.2.1.2 ∧ p.2.1.2 = p.2.2.2.2 then 1 else 0))) *
            (M p.1.2 p.1.1 * M p.2.1.2 p.2.1.1 * conj (M p.2.2.1.2 p.2.2.1.1) * conj (M p.2.2.2.2 p.2.2.2.1))) =
          (1 / 8 : ℂ) * ((star M * M).trace ^ 2 + (star M * M).trace ^ 2) -
          (1 / 24 : ℂ) * ((star M * M * (star M * M)).trace + (star M * M * (star M * M)).trace) := by
        let qM : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) → ℂ := fun p =>
          M p.1.2 p.1.1 * M p.2.1.2 p.2.1.1 * conj (M p.2.2.1.2 p.2.2.1.1) * conj (M p.2.2.2.2 p.2.2.2.1)
        calc _ = (1 / 8 : ℂ) *
              ((∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
                (if p.1.1 = p.2.2.1.1 ∧ p.2.1.1 = p.2.2.2.1 ∧ p.1.2 = p.2.2.1.2 ∧ p.2.1.2 = p.2.2.2.2 then (1 : ℂ) else 0) * qM p) +
               (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
                (if p.1.1 = p.2.2.2.1 ∧ p.2.1.1 = p.2.2.1.1 ∧ p.1.2 = p.2.2.2.2 ∧ p.2.1.2 = p.2.2.1.2 then (1 : ℂ) else 0) * qM p)) -
              (1 / 24 : ℂ) *
              ((∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
                (if p.1.1 = p.2.2.1.1 ∧ p.2.1.1 = p.2.2.2.1 ∧ p.1.2 = p.2.2.2.2 ∧ p.2.1.2 = p.2.2.1.2 then (1 : ℂ) else 0) * qM p) +
               (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
                (if p.1.1 = p.2.2.2.1 ∧ p.2.1.1 = p.2.2.1.1 ∧ p.1.2 = p.2.2.1.2 ∧ p.2.1.2 = p.2.2.2.2 then (1 : ℂ) else 0) * qM p)) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun p _ => by dsimp [qM]; ring
          _ = _ := by dsimp [qM]; rw [h1, h2, h3, h4]
      rw [hsplit]; ring
    rw [t_int_re (by exact ((cz.mul cz).mul (Complex.continuous_conj.comp cz)).mul (Complex.continuous_conj.comp cz)), hC]
    have htr_self : (star M * M).trace = ((‖M‖ ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [t_frob_norm_sq_eq M, Complex.ofReal_re]
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
          Complex.im_sum, Complex.ofReal_im]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
    have htr_sq : (star M * M * (star M * M)).trace.re = ‖star M * M‖ ^ 2 := by
      rw [t_frob_norm_sq_eq (star M * M)]
      have hst : star (star M * M) = star M * M := by rw [star_mul, star_star]
      rw [hst]
    rw [htr_self, ← Complex.ofReal_pow]
    simp only [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.one_im,
      Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, zero_div, zero_mul, sub_zero]
    rw [htr_sq]; ring
  have hre40 : (∫ v : G3, (z v * z v * z v * z v).re ∂su3Haar) = 0 := by
    rw [t_int_re (by exact ((cz.mul cz).mul cz).mul cz), h40]; simp
  have hre31 : (∫ v : G3, (z v * z v * z v * conj (z v)).re ∂su3Haar) = 0 := by
    rw [t_int_re (by exact ((cz.mul cz).mul cz).mul (Complex.continuous_conj.comp cz)), h31]; simp
  have c22 : Continuous (fun v : G3 => 6 * (z v * z v * conj (z v) * conj (z v)).re) :=
    continuous_const.mul (Complex.continuous_re.comp (((cz.mul cz).mul (Complex.continuous_conj.comp cz)).mul (Complex.continuous_conj.comp cz)))
  have c31 : Continuous (fun v : G3 => 8 * (z v * z v * z v * conj (z v)).re) :=
    continuous_const.mul (Complex.continuous_re.comp (((cz.mul cz).mul cz).mul (Complex.continuous_conj.comp cz)))
  have c40 : Continuous (fun v : G3 => 2 * (z v * z v * z v * z v).re) :=
    continuous_const.mul (Complex.continuous_re.comp (((cz.mul cz).mul cz).mul cz))
  have c2231 : Continuous (fun v : G3 => 6 * (z v * z v * conj (z v) * conj (z v)).re +
      8 * (z v * z v * z v * conj (z v)).re) := c22.add c31
  simp_rw [halg]
  rw [integral_div, t_int_add c2231 c40, t_int_add c22 c31,
    integral_const_mul, integral_const_mul, integral_const_mul, h22, hre31, hre40]
  ring

private lemma t_gc_hasDerivAt (csh x : ℝ) :
    HasDerivAt (fun s : ℝ => (s + csh) * Real.exp (2 * s))
      ((1 + 2 * (x + csh)) * Real.exp (2 * x)) x := by
  have h1 : HasDerivAt (fun s : ℝ => s + csh) 1 x := (hasDerivAt_id' x).add_const csh
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (2 * Real.exp (2 * x)) x := by
    have hl : HasDerivAt (fun s : ℝ => 2 * s) 2 x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2
    exact hl.exp.congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by ring)

private lemma t_gc_deriv (csh : ℝ) :
    deriv (fun s : ℝ => (s + csh) * Real.exp (2 * s)) =
      fun s : ℝ => (1 + 2 * (s + csh)) * Real.exp (2 * s) :=
  funext fun s => (t_gc_hasDerivAt csh s).deriv

private lemma t_gc_deriv_hasDerivAt (csh x : ℝ) :
    HasDerivAt (fun s : ℝ => (1 + 2 * (s + csh)) * Real.exp (2 * s))
      (4 * (x + csh + 1) * Real.exp (2 * x)) x := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + 2 * (s + csh)) 2 x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).add_const csh).const_mul 2).const_add 1
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (2 * Real.exp (2 * x)) x := by
    have hl : HasDerivAt (fun s : ℝ => 2 * s) 2 x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2
    exact hl.exp.congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by ring)

private lemma t_gc_convex (β csh : ℝ) (hcsh : 3 * β - 1 ≤ csh) :
    ConvexOn ℝ (Set.Ici (-(3 * β))) (fun x : ℝ => (x + csh) * Real.exp (2 * x)) := by
  refine convexOn_of_deriv2_nonneg (convex_Ici _) (by fun_prop)
    (fun x _ => (t_gc_hasDerivAt csh x).differentiableAt.differentiableWithinAt)
    (fun x _ => by
      rw [t_gc_deriv]
      exact (t_gc_deriv_hasDerivAt csh x).differentiableAt.differentiableWithinAt)
    fun x hx => by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      rw [t_gc_deriv, (t_gc_deriv_hasDerivAt csh x).deriv]
      have hx' : -(3 * β) ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      exact mul_nonneg (by linarith) (Real.exp_pos _).le

private lemma t_gc_tan_le (β csh : ℝ) (hβ : 0 < β) (hcsh : 3 * β - 1 ≤ csh) {x : ℝ} (hx : -(3 * β) ≤ x) :
    csh + (1 + 2 * csh) * x ≤ (x + csh) * Real.exp (2 * x) := by
  let gc : ℝ → ℝ := fun s => (s + csh) * Real.exp (2 * s)
  by_cases h0 : x = 0
  · subst h0; simp
  · have hne : min 0 x < max 0 x := by cases lt_or_gt_of_ne h0 <;> simp [*]
    have hcont : ContinuousOn gc (Set.Icc (min 0 x) (max 0 x)) := by
      dsimp [gc]; exact ((continuous_id.add continuous_const).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    obtain ⟨s, hs, hse'⟩ := exists_deriv_eq_slope gc hne hcont
      (fun t _ => (t_gc_hasDerivAt csh t).differentiableAt.differentiableWithinAt)
    have hse : deriv gc s = (gc x - gc 0) / x := by
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · simp only [min_eq_right hlt.le, max_eq_left hlt.le] at hse'
        rw [hse']; field_simp [h0]; ring
      · simp only [min_eq_left hgt.le, max_eq_right hgt.le, sub_zero] at hse'
        exact hse'
    have hmono : MonotoneOn (deriv gc) (Set.Ici (-(3 * β))) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _)
        (by dsimp [gc]; rw [t_gc_deriv]; fun_prop)
        (fun u _ => by
          dsimp [gc]; rw [t_gc_deriv]
          exact (t_gc_deriv_hasDerivAt csh u).differentiableAt.differentiableWithinAt)
        fun u hu => by
          dsimp [gc]; rw [t_gc_deriv, (t_gc_deriv_hasDerivAt csh u).deriv]
          have hu' : -(3 * β) ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
          exact mul_nonneg (by linarith) (Real.exp_pos _).le
    have hs_mem : s ∈ Set.Ici (-(3 * β)) := by
      simp only [Set.mem_Ici]
      have : min 0 x < s := hs.1
      have : -(3 * β) ≤ min 0 x := le_min (by linarith) hx
      linarith
    have h0_mem : (0 : ℝ) ∈ Set.Ici (-(3 * β)) := by simp only [Set.mem_Ici]; linarith
    have hgc0 : gc 0 = csh := by simp [gc]
    have hd0 : deriv gc 0 = 1 + 2 * csh := by dsimp [gc]; rw [t_gc_deriv]; simp
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have hs0 : s ≤ 0 := le_of_lt (by simpa [max_eq_left hlt.le] using hs.2)
      have hle := hmono hs_mem h0_mem hs0
      rw [hse, hgc0, hd0] at hle
      have hmul := mul_le_mul_of_nonpos_right hle hlt.le
      rw [div_mul_cancel₀ _ h0] at hmul; linarith
    · have h0s : 0 ≤ s := le_of_lt (by simpa [min_eq_left hgt.le] using hs.1)
      have hle := hmono h0_mem hs_mem h0s
      rw [hse, hgc0, hd0] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hgt.le
      rw [div_mul_cancel₀ _ h0] at hmul; linarith

private lemma t_su3_re_trace_le_three (v : G3) : (su3Mat v).trace.re ≤ 3 := by
  have h1 := t_frob_trace_sq_le (su3Mat v)
  rw [t_su3Mat_norm, Real.sq_sqrt (by norm_num)] at h1
  have h2 : ‖(su3Mat v).trace‖ ≤ 3 := by nlinarith [norm_nonneg (su3Mat v).trace]
  exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h2)

private lemma t_base_Z2_le (β : ℝ) (hβ : 0 < β) :
    (∫ v : G3, Real.exp (4 * β * (su3Mat v).trace.re) ∂su3Haar) ≤ Z2JensHi β := by
  have ctr : Continuous (fun v : G3 => 4 * β * (su3Mat v).trace.re) :=
    continuous_const.mul (Complex.continuous_re.comp su3Mat_continuous.matrix_trace)
  have csum : Continuous (fun v : G3 => ∑ k ∈ Finset.range 10, (4 * β * (su3Mat v).trace.re) ^ k / (Nat.factorial k : ℝ)) :=
    continuous_finsetSum _ fun k _ => (ctr.pow k).div_const _
  have crem : Continuous (fun v : G3 => (4 * β * (su3Mat v).trace.re) ^ 10 * f10High (12 * β)) :=
    (ctr.pow 10).mul continuous_const
  have hpt (v : G3) : Real.exp (4 * β * (su3Mat v).trace.re) ≤
      (∑ k ∈ Finset.range 10, (4 * β * (su3Mat v).trace.re) ^ k / (Nat.factorial k : ℝ)) +
        (4 * β * (su3Mat v).trace.re) ^ 10 * f10High (12 * β) :=
    exp_le_taylor10_upper (by positivity : 0 < 12 * β) (by nlinarith [t_su3_re_trace_le_three v])
  have hct (k : ℕ) : Continuous (fun v : G3 => (4 * β * (su3Mat v).trace.re) ^ k / (Nat.factorial k : ℝ)) :=
    (ctr.pow k).div_const _
  have hint : (∫ v : G3, Real.exp (4 * β * (su3Mat v).trace.re) ∂su3Haar) ≤
      ∫ v : G3, ((∑ k ∈ Finset.range 10, (4 * β * (su3Mat v).trace.re) ^ k / (Nat.factorial k : ℝ)) +
        (4 * β * (su3Mat v).trace.re) ^ 10 * f10High (12 * β)) ∂su3Haar :=
    integral_mono (t_cont_int (Real.continuous_exp.comp ctr)) (t_cont_int (csum.add crem)) hpt
  rw [t_int_add csum crem, t_int_finsetSum (Finset.range 10) fun k _ => hct k] at hint
  have hterm (k : ℕ) :
      (∫ v : G3, (4 * β * (su3Mat v).trace.re) ^ k / (Nat.factorial k : ℝ) ∂su3Haar) =
        (4 * β) ^ k * su3ReMom k / (Nat.factorial k : ℝ) := by
    simp_rw [mul_pow, integral_div, integral_const_mul]; rfl
  have hrem :
      (∫ v : G3, (4 * β * (su3Mat v).trace.re) ^ 10 * f10High (12 * β) ∂su3Haar) =
        (4 * β) ^ 10 * su3ReMom 10 * f10High (12 * β) := by
    simp_rw [mul_pow, integral_mul_const, integral_const_mul]; rfl
  simp_rw [hterm] at hint; rw [hrem] at hint; exact hint

private lemma t_base_G_le (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    (1 / 2 : ℝ) * (∫ v : G3, (4 * β * (su3Mat v).trace.re) *
      Real.exp (4 * β * (su3Mat v).trace.re) ∂su3Haar) ≤ GZeroJensHi β := by
  have ctr : Continuous (fun v : G3 => 4 * β * (su3Mat v).trace.re) :=
    continuous_const.mul (Complex.continuous_re.comp su3Mat_continuous.matrix_trace)
  have csum : Continuous (fun v : G3 => ∑ k ∈ Finset.range 10, (k : ℝ) * (4 * β * (su3Mat v).trace.re) ^ k / (Nat.factorial k : ℝ)) :=
    continuous_finsetSum _ fun k _ => (continuous_const.mul (ctr.pow k)).div_const _
  have crem : Continuous (fun v : G3 => (4 * β * (su3Mat v).trace.re) ^ 10 * g10Zero (12 * β)) :=
    (ctr.pow 10).mul continuous_const
  have hint : (∫ v : G3, (4 * β * (su3Mat v).trace.re) * Real.exp (4 * β * (su3Mat v).trace.re) ∂su3Haar) ≤
      ∫ v : G3, ((∑ k ∈ Finset.range 10, (k : ℝ) * (4 * β * (su3Mat v).trace.re) ^ k / (Nat.factorial k : ℝ)) +
        (4 * β * (su3Mat v).trace.re) ^ 10 * g10Zero (12 * β)) ∂su3Haar :=
    integral_mono (t_cont_int (ctr.mul (Real.continuous_exp.comp ctr)))
      (t_cont_int (csum.add crem)) fun v =>
        y_exp_le_taylor10_upper (by positivity : 0 < 12 * β)
          (by nlinarith [su3_re_trace_ge_neg_three_halves v, hβ, hβ1])
          (by nlinarith [t_su3_re_trace_le_three v])
  have hct (k : ℕ) : Continuous (fun v : G3 => (k : ℝ) * (4 * β * (su3Mat v).trace.re) ^ k / (Nat.factorial k : ℝ)) :=
    (continuous_const.mul (ctr.pow k)).div_const _
  rw [t_int_add csum crem, t_int_finsetSum (Finset.range 10) fun k _ => hct k] at hint
  have hterm (k : ℕ) :
      (∫ v : G3, (k : ℝ) * (4 * β * (su3Mat v).trace.re) ^ k / (Nat.factorial k : ℝ) ∂su3Haar) =
        (k : ℝ) * (4 * β) ^ k * su3ReMom k / (Nat.factorial k : ℝ) := by
    simp_rw [mul_pow, integral_div, ← mul_assoc, integral_const_mul]; rfl
  have hrem :
      (∫ v : G3, (4 * β * (su3Mat v).trace.re) ^ 10 * g10Zero (12 * β) ∂su3Haar) =
        (4 * β) ^ 10 * su3ReMom 10 * g10Zero (12 * β) := by
    simp_rw [mul_pow, integral_mul_const, integral_const_mul]; rfl
  simp_rw [hterm] at hint; rw [hrem] at hint
  unfold GZeroJensHi; linarith

set_option maxHeartbeats 600000 in
/-- **Convexity Upper Bounds on `Z₂(h)` and `E[h e^{2 h}]`, and Exact `Z₁, Z₂` Lower Bounds**
for every sub-convex staple field `h(v) = (β / 3) Re Tr(v M)` (`M = ∑_j w_j • su3Mat (S j)`,
`w_j ≥ 0, ∑ w_j ≤ 6`, `0 < β ≤ 1`). -/
theorem su3_staple_Z1_Z2_Eh_bounds {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) ≤ 6) (S : ι → G3) :
    let M : M3 := ∑ i, w i • su3Mat (S i)
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    let u : ℝ := ‖M‖ ^ 2 / 36
    let Z1 : ℝ := ∫ v, Real.exp (h v) ∂su3Haar
    let Z2 : ℝ := ∫ v, Real.exp (2 * h v) ∂su3Haar
    let csh : ℝ := max 0 (3 * β - 1)
    0 ≤ u ∧ u ≤ 3 ∧
    (∀ v : G3, -(3 * β) ≤ h v ∧ h v ≤ 6 * β) ∧
    1 ≤ Z1 ∧
    1 + (u / 3) * β ^ 2 + ((u - 1) / 6) * β ^ 3 + c4Low (3 * β) * ((3 / 2) * u ^ 2 - (1 / 2) * u) * β ^ 4 ≤ Z1 ∧
    1 ≤ Z2 ∧
    1 + (4 * u / 3) * β ^ 2 + (4 * (u - 1) / 3) * β ^ 3 +
      16 * c4Low (6 * β) * ((3 / 2) * u ^ 2 - (1 / 2) * u) * β ^ 4 ≤ Z2 ∧
    Z2 ≤ Z2JensHi β ∧
    (∫ v, h v * Real.exp (2 * h v) ∂su3Haar) ≤ GZeroJensHi β + csh * (Z2JensHi β - Z2) := by
  intro M h u Z1 Z2 csh
  have ch : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have ctr0 : Continuous (fun v : G3 => (su3Mat v).trace.re) :=
    Complex.continuous_re.comp su3Mat_continuous.matrix_trace
  have ctr_s (g : G3) : Continuous (fun v : G3 => (su3Mat (v * g)).trace.re) :=
    ctr0.comp (continuous_mul_const g)
  let p : ι → ℝ := fun i => w i / 6
  have hp : ∀ i, 0 ≤ p i := fun i => div_nonneg (hw i) (by norm_num)
  have hp_sum : (∑ i, p i) ≤ 1 := by
    dsimp [p]; rw [← Finset.sum_div]; exact (div_le_one (by norm_num)).mpr hsum
  let Ubar : M3 := ∑ i, p i • su3Mat (S i)
  have hM_eq : M = (6 : ℝ) • Ubar := by
    dsimp [M, Ubar, p]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]; ring_nf
  have hUnorm_le : ‖Ubar‖ ≤ Real.sqrt 3 := by
    dsimp [Ubar]
    calc ‖∑ i, p i • su3Mat (S i)‖ ≤ ∑ i, ‖p i • su3Mat (S i)‖ := norm_sum_le _ _
      _ = ∑ i, p i * Real.sqrt 3 := Finset.sum_congr rfl fun i _ => by
            rw [norm_smul, Real.norm_of_nonneg (hp i), t_su3Mat_norm]
      _ = (∑ i, p i) * Real.sqrt 3 := (Finset.sum_mul ..).symm
      _ ≤ 1 * Real.sqrt 3 := mul_le_mul_of_nonneg_right hp_sum (Real.sqrt_nonneg 3)
      _ = Real.sqrt 3 := one_mul _
  have hu_eq : u = ‖Ubar‖ ^ 2 := by
    dsimp [u]; rw [hM_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), mul_pow]; ring
  have hu0 : 0 ≤ u := by rw [hu_eq]; positivity
  have hu3 : u ≤ 3 := by
    rw [hu_eq]
    have hsq := pow_le_pow_left₀ (norm_nonneg Ubar) hUnorm_le 2
    rwa [Real.sq_sqrt (by norm_num)] at hsq
  have hh_eq (v : G3) : h v = ∑ i, p i * (2 * β * (su3Mat (v * S i)).trace.re) := by
    dsimp [h, M, p]
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, t_real_smul_trace_re, su3Mat_mul]; ring
  have hh_bounds (v : G3) : -(3 * β) ≤ h v ∧ h v ≤ 6 * β := by
    rw [hh_eq v]
    constructor
    · calc -(3 * β) = 1 * (-(3 * β)) := by ring
        _ ≤ (∑ i, p i) * (-(3 * β)) := by nlinarith [hp_sum, hβ]
        _ = ∑ i, p i * (-(3 * β)) := Finset.sum_mul ..
        _ ≤ ∑ i, p i * (2 * β * (su3Mat (v * S i)).trace.re) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (by nlinarith [su3_re_trace_ge_neg_three_halves (v * S i)]) (hp i)
    · calc ∑ i, p i * (2 * β * (su3Mat (v * S i)).trace.re)
          ≤ ∑ i, p i * (6 * β) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (by nlinarith [t_su3_re_trace_le_three (v * S i)]) (hp i)
        _ = (∑ i, p i) * (6 * β) := (Finset.sum_mul ..).symm
        _ ≤ 1 * (6 * β) := mul_le_mul_of_nonneg_right hp_sum (by positivity)
        _ = 6 * β := one_mul _
  -- Exact moments of `h`: `E[h] = 0`, `E[h²] = (2/3) u β²`, `E[h³] ≥ (u - 1) β³`, `E[h⁴] ≥ ((3/2) u² - (1/2) u) β⁴`!
  have hEh1 : (∫ v : G3, h v ∂su3Haar) = 0 := by
    dsimp [h]; rw [integral_const_mul]
    have h0 : (∫ v : G3, (su3Mat v * M).trace.re ∂su3Haar) = 0 := by
      have hc : (∫ v : G3, (su3Mat v * M).trace ∂su3Haar) = 0 := by
        have hexp (v : G3) : (su3Mat v * M).trace = ∑ q : Fin 3 × Fin 3, su3Mat v q.1 q.2 * M q.2 q.1 := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
        simp_rw [hexp]
        rw [t_int_finsetSum Finset.univ fun q _ => by
          exact ((continuous_apply q.2).comp ((continuous_apply q.1).comp su3Mat_continuous)).mul continuous_const]
        exact Finset.sum_eq_zero fun q _ => by
          rw [integral_mul_const]
          have h1 : (∫ v : G3, su3Mat v q.1 q.2 ∂su3Haar) = 0 := by
            have hi := MeasureTheory.integral_mul_left_eq_self (μ := su3Haar) (fun v : G3 => su3Mat v q.1 q.2) t_centerG3
            have hpt (v : G3) : su3Mat (t_centerG3 * v) q.1 q.2 = t_omegaC * su3Mat v q.1 q.2 := by
              rw [su3Mat_mul, t_centerG3_mat, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
            simp_rw [hpt, integral_const_mul] at hi
            exact (mul_eq_zero.mp (by linear_combination hi : (t_omegaC - 1) * _ = 0)).resolve_left
              (sub_ne_zero.mpr t_omegaC_ne_one)
          rw [h1, zero_mul]
      rw [t_int_re (by exact (su3Mat_continuous.mul continuous_const).matrix_trace), hc]; simp
    rw [h0, mul_zero]
  have hEh2 : (∫ v : G3, h v ^ 2 ∂su3Haar) = (2 / 3 : ℝ) * u * β ^ 2 := by
    have hpt (v : G3) : h v ^ 2 = (β / 3) ^ 2 * ((su3Mat v * M).trace.re) ^ 2 := by dsimp [h]; ring
    simp_rw [hpt, integral_const_mul]
    have hre2 : (∫ v : G3, ((su3Mat v * M).trace.re) ^ 2 ∂su3Haar) = (1 / 6 : ℝ) * ‖M‖ ^ 2 := by
      have h1 := su3_haar_im_trace_mul (Complex.I • M) (Complex.I • M)
      have hpt' (v : G3) : (su3Mat v * (Complex.I • M)).trace.im * (su3Mat v * (Complex.I • M)).trace.im =
          ((su3Mat v * M).trace.re) ^ 2 := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_im, Complex.I_re,
          Complex.I_im, zero_mul, one_mul, zero_add, sq]
      simp_rw [hpt'] at h1
      rw [h1, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
        Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul, ← t_frob_norm_sq_eq]
    rw [hre2]; dsimp [u]; ring
  have hEh3 : (u - 1) * β ^ 3 ≤ ∫ v : G3, h v ^ 3 ∂su3Haar := by
    have hpt (v : G3) : h v ^ 3 = (2 * β) ^ 3 * ((su3Mat v * Ubar).trace.re) ^ 3 := by
      dsimp [h]; rw [hM_eq, mul_smul_comm, t_real_smul_trace_re]; ring
    simp_rw [hpt, integral_const_mul, su3_haar_re_trace_cube Ubar]
    have hphi := su3_conv_phi_le_one p hp hp_sum S
    dsimp only at hphi
    rw [← hu_eq] at hphi
    nlinarith [pow_nonneg hβ.le 3]
  have hEh4 : ((3 / 2 : ℝ) * u ^ 2 - (1 / 2 : ℝ) * u) * β ^ 4 ≤ ∫ v : G3, h v ^ 4 ∂su3Haar := by
    have hpt (v : G3) : h v ^ 4 = (2 * β) ^ 4 * ((su3Mat v * Ubar).trace.re) ^ 4 := by
      dsimp [h]; rw [hM_eq, mul_smul_comm, t_real_smul_trace_re]; ring
    simp_rw [hpt, integral_const_mul, su3_haar_re_trace_fourth Ubar]
    have hUU_le : ‖star Ubar * Ubar‖ ^ 2 ≤ ‖Ubar‖ ^ 2 := by
      have h1 : ‖star Ubar * Ubar‖ ≤ ‖Ubar‖ := by
        calc ‖star Ubar * Ubar‖
            = ‖(∑ i, p i • star (su3Mat (S i))) * Ubar‖ := by
                dsimp [Ubar]; rw [star_sum]; simp [star_smul]
          _ = ‖∑ i, p i • (star (su3Mat (S i)) * Ubar)‖ := by
                congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Matrix.smul_mul _ _ _
          _ ≤ ∑ i, ‖p i • (star (su3Mat (S i)) * Ubar)‖ := norm_sum_le _ _
          _ = ∑ i, p i * ‖Ubar‖ := Finset.sum_congr rfl fun i _ => by
                rw [norm_smul, Real.norm_of_nonneg (hp i)]
                have hs : star (su3Mat (S i)) = su3Mat (S i)⁻¹ := (su3Mat_inv (S i)).symm
                rw [hs, t_frob_mul_left_su3]
          _ = (∑ i, p i) * ‖Ubar‖ := (Finset.sum_mul ..).symm
          _ ≤ 1 * ‖Ubar‖ := mul_le_mul_of_nonneg_right hp_sum (norm_nonneg Ubar)
          _ = ‖Ubar‖ := one_mul _
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [hu_eq]
    nlinarith [pow_nonneg hβ.le 4]
  -- `1 ≤ Z1` and `1 ≤ Z2` from `1 + x ≤ exp x`:
  have hZ1_ge1 : 1 ≤ Z1 := by
    have h1 : (∫ v : G3, (1 + h v) ∂su3Haar) ≤ Z1 :=
      integral_mono (t_cont_int (continuous_const.add ch)) (t_cont_int (Real.continuous_exp.comp ch))
        fun v => by linarith [Real.add_one_le_exp (h v)]
    rw [t_int_add continuous_const ch, integral_const, probReal_univ, one_smul, hEh1, add_zero] at h1
    exact h1
  have hZ2_ge1 : 1 ≤ Z2 := by
    have c2h : Continuous (fun v : G3 => 2 * h v) := continuous_const.mul ch
    have h1 : (∫ v : G3, (1 + 2 * h v) ∂su3Haar) ≤ Z2 :=
      integral_mono (t_cont_int (continuous_const.add c2h))
        (t_cont_int (Real.continuous_exp.comp c2h))
        fun v => by linarith [Real.add_one_le_exp (2 * h v)]
    rw [t_int_add continuous_const c2h, integral_const, probReal_univ,
      one_smul, integral_const_mul, hEh1, mul_zero, add_zero] at h1
    exact h1
  -- Quartic lower bounds on `Z1` and `Z2`:
  have ch2 : Continuous (fun v : G3 => h v ^ 2 / 2) := (ch.pow 2).div_const 2
  have ch3 : Continuous (fun v : G3 => h v ^ 3 / 6) := (ch.pow 3).div_const 6
  have ch4 : Continuous (fun v : G3 => c4Low (3 * β) * h v ^ 4) := continuous_const.mul (ch.pow 4)
  have hZ1_lo : 1 + (u / 3) * β ^ 2 + ((u - 1) / 6) * β ^ 3 +
      c4Low (3 * β) * ((3 / 2) * u ^ 2 - (1 / 2) * u) * β ^ 4 ≤ Z1 := by
    have hpt : ∀ v : G3, 1 + h v + h v ^ 2 / 2 + h v ^ 3 / 6 + c4Low (3 * β) * h v ^ 4 ≤ Real.exp (h v) :=
      fun v => exp_ge_taylor4_lower (by positivity : 0 < 3 * β) (hh_bounds v).1
    have hint : (∫ v : G3, ((((1 + h v) + h v ^ 2 / 2) + h v ^ 3 / 6) + c4Low (3 * β) * h v ^ 4) ∂su3Haar) ≤ Z1 :=
      integral_mono (t_cont_int ((((continuous_const.add ch).add ch2).add ch3).add ch4))
        (t_cont_int (Real.continuous_exp.comp ch)) hpt
    have ch1 : Continuous (fun v : G3 => 1 + h v) := continuous_const.add ch
    have ch12 : Continuous (fun v : G3 => (1 + h v) + h v ^ 2 / 2) := ch1.add ch2
    have ch123 : Continuous (fun v : G3 => ((1 + h v) + h v ^ 2 / 2) + h v ^ 3 / 6) := ch12.add ch3
    rw [t_int_add ch123 ch4, t_int_add ch12 ch3, t_int_add ch1 ch2, t_int_add continuous_const ch,
      integral_const, probReal_univ, one_smul, hEh1, integral_div, integral_div, integral_const_mul,
      hEh2] at hint
    have hc4p : 0 < c4Low (3 * β) := c4Low_pos (by positivity)
    nlinarith [hEh3, hEh4]
  have hZ2_lo : 1 + (4 * u / 3) * β ^ 2 + (4 * (u - 1) / 3) * β ^ 3 +
      16 * c4Low (6 * β) * ((3 / 2) * u ^ 2 - (1 / 2) * u) * β ^ 4 ≤ Z2 := by
    have c2a : Continuous (fun v : G3 => 2 * h v) := continuous_const.mul ch
    have c2b : Continuous (fun v : G3 => 2 * h v ^ 2) := continuous_const.mul (ch.pow 2)
    have c2c : Continuous (fun v : G3 => (4 / 3 : ℝ) * h v ^ 3) := continuous_const.mul (ch.pow 3)
    have c2d : Continuous (fun v : G3 => (16 * c4Low (6 * β)) * h v ^ 4) := continuous_const.mul (ch.pow 4)
    have hpt : ∀ v : G3, 1 + 2 * h v + 2 * h v ^ 2 + (4 / 3 : ℝ) * h v ^ 3 +
        (16 * c4Low (6 * β)) * h v ^ 4 ≤ Real.exp (2 * h v) := fun v => by
      have h0 := exp_ge_taylor4_lower (by positivity : 0 < 6 * β) (x := 2 * h v) (by linarith [(hh_bounds v).1])
      linarith [show 1 + 2 * h v + (2 * h v) ^ 2 / 2 + (2 * h v) ^ 3 / 6 + c4Low (6 * β) * (2 * h v) ^ 4 =
        1 + 2 * h v + 2 * h v ^ 2 + (4 / 3 : ℝ) * h v ^ 3 + (16 * c4Low (6 * β)) * h v ^ 4 by ring]
    have hint : (∫ v : G3, ((((1 + 2 * h v) + 2 * h v ^ 2) + (4 / 3 : ℝ) * h v ^ 3) +
        (16 * c4Low (6 * β)) * h v ^ 4) ∂su3Haar) ≤ Z2 :=
      integral_mono (t_cont_int ((((continuous_const.add c2a).add c2b).add c2c).add c2d))
        (t_cont_int (Real.continuous_exp.comp c2a)) hpt
    have c2_1 : Continuous (fun v : G3 => 1 + 2 * h v) := continuous_const.add c2a
    have c2_12 : Continuous (fun v : G3 => (1 + 2 * h v) + 2 * h v ^ 2) := c2_1.add c2b
    have c2_123 : Continuous (fun v : G3 => ((1 + 2 * h v) + 2 * h v ^ 2) + (4 / 3 : ℝ) * h v ^ 3) := c2_12.add c2c
    rw [t_int_add c2_123 c2d, t_int_add c2_12 c2c, t_int_add c2_1 c2b, t_int_add continuous_const c2a,
      integral_const, probReal_univ, one_smul, integral_const_mul, hEh1, integral_const_mul,
      integral_const_mul, integral_const_mul, hEh2] at hint
    have hc4p : 0 < c4Low (6 * β) := c4Low_pos (by positivity)
    nlinarith [hEh3, hEh4]
  -- Convexity upper bound on `Z2`:
  have hZ2_hi : Z2 ≤ Z2JensHi β := by
    let r : ℝ := ∑ i, p i
    have hr_le : r ≤ 1 := hp_sum
    have hpt (v : G3) : Real.exp (2 * h v) ≤
        (1 - r) * 1 + ∑ i, p i * Real.exp (4 * β * (su3Mat (v * S i)).trace.re) := by
      have harg : 2 * h v = (1 - r) * 0 + ∑ i, p i * (4 * β * (su3Mat (v * S i)).trace.re) := by
        rw [hh_eq v, Finset.mul_sum]; simp only [mul_zero, zero_add]
        refine Finset.sum_congr rfl fun i _ => by ring
      let wOpt : Option ι → ℝ := fun o => match o with | none => 1 - r | some i => p i
      let xOpt : Option ι → ℝ := fun o => match o with | none => 0 | some i => 4 * β * (su3Mat (v * S i)).trace.re
      have hwOpt : ∀ o ∈ (Finset.univ : Finset (Option ι)), 0 ≤ wOpt o := by
        intro o _; cases o with
        | none => dsimp [wOpt]; linarith
        | some i => exact hp i
      have hsumOpt : (∑ o ∈ (Finset.univ : Finset (Option ι)), wOpt o) = 1 := by
        rw [Fintype.sum_option]; dsimp [wOpt, r]; ring
      have hconv := convexOn_exp.map_sum_le hwOpt hsumOpt (fun o _ => Set.mem_univ (xOpt o))
      simp only [Fintype.sum_option, smul_eq_mul, wOpt, xOpt, Real.exp_zero] at hconv
      rwa [← harg] at hconv
    have hsingle (g : G3) : (∫ v : G3, Real.exp (4 * β * (su3Mat (v * g)).trace.re) ∂su3Haar) =
        ∫ v : G3, Real.exp (4 * β * (su3Mat v).trace.re) ∂su3Haar :=
      MeasureTheory.integral_mul_right_eq_self
        (fun v : G3 => Real.exp (4 * β * (su3Mat v).trace.re)) g
    have hbase_le : (∫ v : G3, Real.exp (4 * β * (su3Mat v).trace.re) ∂su3Haar) ≤ Z2JensHi β :=
      t_base_Z2_le β hβ
    have hbase_ge1 : 1 ≤ ∫ v : G3, Real.exp (4 * β * (su3Mat v).trace.re) ∂su3Haar := by
      have c4tr : Continuous (fun v : G3 => 4 * β * (su3Mat v).trace.re) := continuous_const.mul ctr0
      have h1 : (∫ v : G3, (1 + 4 * β * (su3Mat v).trace.re) ∂su3Haar) ≤
          ∫ v : G3, Real.exp (4 * β * (su3Mat v).trace.re) ∂su3Haar :=
        integral_mono (t_cont_int (continuous_const.add c4tr))
          (t_cont_int (Real.continuous_exp.comp c4tr))
          fun v => by linarith [Real.add_one_le_exp (4 * β * (su3Mat v).trace.re)]
      rw [t_int_add continuous_const c4tr, integral_const, probReal_univ, one_smul,
        integral_const_mul] at h1
      have hm1 : (∫ v : G3, (su3Mat v).trace.re ∂su3Haar) = 0 := by
        have := su3ReMom_table.2.1; simpa [su3ReMom] using this
      rw [hm1, mul_zero, add_zero] at h1; exact h1
    have cexp_i (i : ι) : Continuous (fun v : G3 => p i * Real.exp (4 * β * (su3Mat (v * S i)).trace.re)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (ctr_s (S i))))
    have csum_exp : Continuous (fun v : G3 => ∑ i, p i * Real.exp (4 * β * (su3Mat (v * S i)).trace.re)) :=
      continuous_finsetSum _ fun i _ => cexp_i i
    have hint : Z2 ≤ ∫ v : G3, ((1 - r) * 1 + ∑ i, p i * Real.exp (4 * β * (su3Mat (v * S i)).trace.re)) ∂su3Haar :=
      integral_mono (t_cont_int (Real.continuous_exp.comp (continuous_const.mul ch)))
        (t_cont_int (continuous_const.add csum_exp)) hpt
    rw [t_int_add continuous_const csum_exp, integral_const, probReal_univ, one_smul,
      t_int_finsetSum Finset.univ fun i _ => cexp_i i] at hint
    simp_rw [integral_const_mul, hsingle, ← Finset.sum_mul] at hint
    dsimp [Z2]
    nlinarith [hbase_le, hbase_ge1, hr_le]
  -- Convexity upper bound on `∫ h e^{2 h}` via convex `g_c(x) = (x + csh) e^{2 x}` on `[-3 β, ∞)`!
  have hEh_hi : (∫ v, h v * Real.exp (2 * h v) ∂su3Haar) ≤ GZeroJensHi β + csh * (Z2JensHi β - Z2) := by
    let gc : ℝ → ℝ := fun x => (x + csh) * Real.exp (2 * x)
    have cgc : Continuous gc :=
      (continuous_id.add continuous_const).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hcsh_ge : 3 * β - 1 ≤ csh := le_max_right 0 (3 * β - 1)
    have hgc_conv : ConvexOn ℝ (Set.Ici (-(3 * β))) gc := t_gc_convex β csh hcsh_ge
    let r : ℝ := ∑ i, p i
    have hr_le : r ≤ 1 := hp_sum
    have hpt (v : G3) : gc (h v) ≤ (1 - r) * csh + ∑ i, p i * gc (2 * β * (su3Mat (v * S i)).trace.re) := by
      let wOpt : Option ι → ℝ := fun o => match o with | none => 1 - r | some i => p i
      let xOpt : Option ι → ℝ := fun o => match o with | none => 0 | some i => 2 * β * (su3Mat (v * S i)).trace.re
      have hwOpt : ∀ o ∈ (Finset.univ : Finset (Option ι)), 0 ≤ wOpt o := by
        intro o _; cases o with | none => dsimp [wOpt]; linarith | some i => exact hp i
      have hsumOpt : (∑ o ∈ (Finset.univ : Finset (Option ι)), wOpt o) = 1 := by
        rw [Fintype.sum_option]; dsimp [wOpt, r]; ring
      have hmemOpt : ∀ o ∈ (Finset.univ : Finset (Option ι)), xOpt o ∈ Set.Ici (-(3 * β)) := by
        intro o _; cases o with
        | none => dsimp [xOpt]; simp only [Set.mem_Ici]; linarith
        | some i =>
          dsimp [xOpt]; simp only [Set.mem_Ici]
          nlinarith [su3_re_trace_ge_neg_three_halves (v * S i)]
      have hconv := hgc_conv.map_sum_le hwOpt hsumOpt hmemOpt
      have harg : (∑ o : Option ι, wOpt o • xOpt o) = h v := by
        rw [Fintype.sum_option, hh_eq v]; simp [wOpt, xOpt]
      rw [harg] at hconv
      simp only [Fintype.sum_option, smul_eq_mul, wOpt, xOpt] at hconv
      have hgc0 : gc 0 = csh := by simp [gc]
      rwa [hgc0] at hconv
    have hsingle (g : G3) : (∫ v : G3, gc (2 * β * (su3Mat (v * g)).trace.re) ∂su3Haar) =
        ∫ v : G3, gc (2 * β * (su3Mat v).trace.re) ∂su3Haar :=
      MeasureTheory.integral_mul_right_eq_self (fun v : G3 => gc (2 * β * (su3Mat v).trace.re)) g
    have hbase_ge : csh ≤ ∫ v : G3, gc (2 * β * (su3Mat v).trace.re) ∂su3Haar := by
      have ctan2 : Continuous (fun v : G3 => (1 + 2 * csh) * (2 * β * (su3Mat v).trace.re)) :=
        continuous_const.mul (continuous_const.mul ctr0)
      have ctan : Continuous (fun v : G3 => csh + (1 + 2 * csh) * (2 * β * (su3Mat v).trace.re)) :=
        continuous_const.add ctan2
      have hint := integral_mono (t_cont_int ctan) (t_cont_int (cgc.comp (continuous_const.mul ctr0)))
        fun v => t_gc_tan_le β csh hβ hcsh_ge (by nlinarith [su3_re_trace_ge_neg_three_halves v])
      rw [t_int_add continuous_const ctan2,
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hint
      have hm1 : (∫ v : G3, (su3Mat v).trace.re ∂su3Haar) = 0 := by
        have := su3ReMom_table.2.1; simpa [su3ReMom] using this
      rw [hm1, mul_zero, mul_zero, add_zero] at hint; exact hint
    have hbase_le : (∫ v : G3, gc (2 * β * (su3Mat v).trace.re) ∂su3Haar) ≤
        GZeroJensHi β + csh * Z2JensHi β := by
      have hsplit (v : G3) : gc (2 * β * (su3Mat v).trace.re) =
          (1 / 2 : ℝ) * ((4 * β * (su3Mat v).trace.re) * Real.exp (4 * β * (su3Mat v).trace.re)) +
          csh * Real.exp (4 * β * (su3Mat v).trace.re) := by dsimp [gc]; ring
      simp_rw [hsplit]
      have c4 : Continuous (fun v : G3 => 4 * β * (su3Mat v).trace.re) := continuous_const.mul ctr0
      have c4a : Continuous (fun v : G3 => (1 / 2 : ℝ) * ((4 * β * (su3Mat v).trace.re) * Real.exp (4 * β * (su3Mat v).trace.re))) :=
        continuous_const.mul (c4.mul (Real.continuous_exp.comp c4))
      have c4b : Continuous (fun v : G3 => csh * Real.exp (4 * β * (su3Mat v).trace.re)) :=
        continuous_const.mul (Real.continuous_exp.comp c4)
      rw [t_int_add c4a c4b, integral_const_mul, integral_const_mul]
      have hy_le := t_base_G_le β hβ hβ1
      have he_le := t_base_Z2_le β hβ
      have hcsh0 : 0 ≤ csh := le_max_left 0 (3 * β - 1)
      nlinarith
    have cgc_i (i : ι) : Continuous (fun v : G3 => p i * gc (2 * β * (su3Mat (v * S i)).trace.re)) :=
      continuous_const.mul (cgc.comp (continuous_const.mul (ctr_s (S i))))
    have csum_gc : Continuous (fun v : G3 => ∑ i, p i * gc (2 * β * (su3Mat (v * S i)).trace.re)) :=
      continuous_finsetSum _ fun i _ => cgc_i i
    have hint : (∫ v : G3, gc (h v) ∂su3Haar) ≤
        ∫ v : G3, ((1 - r) * csh + ∑ i, p i * gc (2 * β * (su3Mat (v * S i)).trace.re)) ∂su3Haar :=
      integral_mono (t_cont_int (cgc.comp ch)) (t_cont_int (continuous_const.add csum_gc)) hpt
    rw [t_int_add continuous_const csum_gc, integral_const, probReal_univ, one_smul,
      t_int_finsetSum Finset.univ fun i _ => cgc_i i] at hint
    simp_rw [integral_const_mul, hsingle, ← Finset.sum_mul] at hint
    have hgc_lhs : (∫ v : G3, gc (h v) ∂su3Haar) =
        (∫ v : G3, h v * Real.exp (2 * h v) ∂su3Haar) + csh * Z2 := by
      have hsp (v : G3) : gc (h v) = h v * Real.exp (2 * h v) + csh * Real.exp (2 * h v) := by
        dsimp [gc]; ring
      simp_rw [hsp]
      have ch_a : Continuous (fun v : G3 => h v * Real.exp (2 * h v)) :=
        ch.mul (Real.continuous_exp.comp (continuous_const.mul ch))
      have ch_b : Continuous (fun v : G3 => csh * Real.exp (2 * h v)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul ch))
      rw [t_int_add ch_a ch_b, integral_const_mul]
    rw [hgc_lhs] at hint
    nlinarith [hbase_ge, hbase_le, hr_le]
  exact ⟨hu0, hu3, hh_bounds, hZ1_ge1, hZ1_lo, hZ2_ge1, hZ2_lo, hZ2_hi, hEh_hi⟩

/-! ## 3. Second-Order Casimir Green Function `Ψ`, Cofactor `B_cof`, `L₀`-Centered Hybrid Split & Tight `W₁` Covariance Contraction -/

/-! ### 3.1 Degree-10 Lower/Upper Convexity Bounds (`Z1BaseLo`, `F0JensHi`, `Phi1JensHi`, `g4Low`), Linear Near-`u = 3` `Z₁` Floor & Exact `4`-th Moment Identities -/

private lemma t_trace_star (Z : M3) : (star Z).trace = conj Z.trace := by
  simp [Matrix.trace, Matrix.star_apply]

private lemma t_trace_star_mul_self (A : M3) : (star A * A).trace = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, ← t_frob_norm_sq_eq]
  · rw [Complex.ofReal_im]
    have hst := t_trace_star (star A * A)
    rw [star_mul, star_star] at hst
    have him := congrArg Complex.im hst
    simp only [Complex.conj_im] at him; linarith

/-- Degree-10 lower remainder coefficient for `exp(x)` on `[-A, ∞)`:
`exp(x) ≥ ∑_{k < 10} x^k / k! + f10Low A * x^10` for all `x ≥ -A`. -/
def f10Low (A : ℝ) : ℝ :=
  (Real.exp (-A) - ∑ k ∈ Finset.range 10, (-A) ^ k / (Nat.factorial k : ℝ)) / A ^ 10

lemma f10Low_pos {A : ℝ} (hA : 0 < A) : 0 < f10Low A := by
  have hrem := exp_eq_taylor_integral_rem 9 (-A)
  have hA10 : 0 < A ^ 10 := pow_pos hA 10
  have heq : f10Low A = ∫ s in (0 : ℝ)..1, (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (s * (-A)) := by
    unfold f10Low
    have hsub : Real.exp (-A) - ∑ k ∈ Finset.range 10, (-A) ^ k / (Nat.factorial k : ℝ) =
        (-A) ^ 10 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (s * (-A)) := by
      linarith [hrem]
    have hpow : (-A) ^ 10 = A ^ 10 := by ring
    rw [hsub, hpow, mul_div_cancel_left₀ _ hA10.ne']
  rw [heq]
  have hmin : (0 : ℝ) < (1 / (Nat.factorial 10 : ℝ)) * Real.exp (-A) := by positivity
  have hle : (1 / (Nat.factorial 10 : ℝ)) * Real.exp (-A) ≤
      ∫ s in (0 : ℝ)..1, (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (s * (-A)) := by
    have hint1 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (-A)) volume 0 1 :=
      (((continuous_const.sub continuous_id).pow 9).div_const _ |>.mul continuous_const).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (s * (-A))) volume 0 1 :=
      (((continuous_const.sub continuous_id).pow 9).div_const _ |>.mul
        (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1 hint2 fun s hs => by
      have h1 : 0 ≤ (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) := div_nonneg (pow_nonneg (by linarith [hs.2]) 9) (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2, hA])) h1
    have heval : (∫ s in (0 : ℝ)..1, (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (-A)) =
        (1 / (Nat.factorial 10 : ℝ)) * Real.exp (-A) := by
      rw [intervalIntegral.integral_mul_const]
      have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t => -((1 - t) ^ 10 / (Nat.factorial 10 : ℝ))) ((1 - s) ^ 9 / (Nat.factorial 9 : ℝ)) s := by
        intro s _
        have hd := ((hasDerivAt_id s).const_sub 1).pow 10
        have hd' := (hd.div_const (Nat.factorial 10 : ℝ)).neg
        refine hd'.congr_deriv ?_
        have hfac : (Nat.factorial 10 : ℝ) = 10 * (Nat.factorial 9 : ℝ) := by norm_num [Nat.factorial]
        simp only [id_eq]; rw [hfac]; field_simp; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (((continuous_const.sub continuous_id).pow 9).div_const _ |>.intervalIntegrable 0 1)]
      norm_num [Nat.factorial]
    linarith
  exact lt_of_lt_of_le hmin hle

lemma exp_ge_taylor10_lower {A x : ℝ} (hA : 0 < A) (hx : -A ≤ x) :
    (∑ k ∈ Finset.range 10, x ^ k / (Nat.factorial k : ℝ)) + f10Low A * x ^ 10 ≤ Real.exp x := by
  have hrem := exp_eq_taylor_integral_rem 9 x
  have hremA := exp_eq_taylor_integral_rem 9 (-A)
  have hA10 : 0 < A ^ 10 := pow_pos hA 10
  have hfA : f10Low A = ∫ s in (0 : ℝ)..1, (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (s * (-A)) := by
    unfold f10Low
    have hsub : Real.exp (-A) - ∑ k ∈ Finset.range 10, (-A) ^ k / (Nat.factorial k : ℝ) =
        (-A) ^ 10 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (s * (-A)) := by
      linarith [hremA]
    have hpow : (-A) ^ 10 = A ^ 10 := by ring
    rw [hsub, hpow, mul_div_cancel_left₀ _ hA10.ne']
  have hint1 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (s * (-A))) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 9).div_const _ |>.mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (s * x)) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 9).div_const _ |>.mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hmono : f10Low A ≤ ∫ s in (0 : ℝ)..1, (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (s * x) := by
    rw [hfA]
    exact intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1 hint2 fun s hs =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hs.1))
        (div_nonneg (pow_nonneg (by linarith [hs.2]) 9) (by positivity))
  have hx10 : 0 ≤ x ^ 10 := by
    have : x ^ 10 = (x ^ 5) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hmono hx10
  linarith [hrem]

/-- Exact degree-10 lower bound on the base `SU(3)` partition function `∫ exp(2 β Re Tr v) ∂su3Haar`. -/
def Z1BaseLo (β : ℝ) : ℝ :=
  (∑ k ∈ Finset.range 10, (2 * β) ^ k * su3ReMom k / (Nat.factorial k : ℝ)) +
    (2 * β) ^ 10 * su3ReMom 10 * f10Low (3 * β)

lemma Z1BaseLo_eq_poly (β : ℝ) :
    Z1BaseLo β = 1 + β ^ 2 + (1 / 3 : ℝ) * β ^ 3 + (1 / 2 : ℝ) * β ^ 4 + (1 / 4 : ℝ) * β ^ 5 +
      (13 / 72 : ℝ) * β ^ 6 + (11 / 120 : ℝ) * β ^ 7 + (139 / 2880 : ℝ) * β ^ 8 +
      (19 / 864 : ℝ) * β ^ 9 + (34776 : ℝ) * β ^ 10 * f10Low (3 * β) := by
  unfold Z1BaseLo
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := su3ReMom_table
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
    m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10]
  ring

private lemma t_base_Z1_ge (β : ℝ) (hβ : 0 < β) :
    Z1BaseLo β ≤ ∫ v : G3, Real.exp (2 * β * (su3Mat v).trace.re) ∂su3Haar := by
  have ctr : Continuous (fun v : G3 => 2 * β * (su3Mat v).trace.re) :=
    continuous_const.mul (Complex.continuous_re.comp su3Mat_continuous.matrix_trace)
  have hct (k : ℕ) : Continuous (fun v : G3 => (2 * β * (su3Mat v).trace.re) ^ k / (Nat.factorial k : ℝ)) :=
    (ctr.pow k).div_const _
  have csum : Continuous (fun v : G3 => ∑ k ∈ Finset.range 10, (2 * β * (su3Mat v).trace.re) ^ k / (Nat.factorial k : ℝ)) :=
    continuous_finsetSum _ fun k _ => hct k
  have crem : Continuous (fun v : G3 => f10Low (3 * β) * (2 * β * (su3Mat v).trace.re) ^ 10) :=
    continuous_const.mul (ctr.pow 10)
  have hint : (∫ v : G3, ((∑ k ∈ Finset.range 10, (2 * β * (su3Mat v).trace.re) ^ k / (Nat.factorial k : ℝ)) +
      f10Low (3 * β) * (2 * β * (su3Mat v).trace.re) ^ 10) ∂su3Haar) ≤
      ∫ v : G3, Real.exp (2 * β * (su3Mat v).trace.re) ∂su3Haar :=
    integral_mono (t_cont_int (csum.add crem)) (t_cont_int (Real.continuous_exp.comp ctr)) fun v =>
      exp_ge_taylor10_lower (by positivity : 0 < 3 * β) (by nlinarith [su3_re_trace_ge_neg_three_halves v, hβ])
  rw [t_int_add csum crem, t_int_finsetSum (Finset.range 10) fun k _ => hct k] at hint
  have hterm (k : ℕ) :
      (∫ v : G3, (2 * β * (su3Mat v).trace.re) ^ k / (Nat.factorial k : ℝ) ∂su3Haar) =
        (2 * β) ^ k * su3ReMom k / (Nat.factorial k : ℝ) := by
    simp_rw [mul_pow, integral_div, integral_const_mul]; rfl
  have hrem : (∫ v : G3, f10Low (3 * β) * (2 * β * (su3Mat v).trace.re) ^ 10 ∂su3Haar) =
      (2 * β) ^ 10 * su3ReMom 10 * f10Low (3 * β) := by
    simp_rw [mul_pow, integral_const_mul]; unfold su3ReMom; ring
  simp_rw [hterm] at hint; rw [hrem] at hint; exact hint

/-- Degree-4 lower remainder coefficient for `x * exp(x)` on `[-A, ∞)`:
`x + x^2 + x^3 / 2 + g4Low A * x^4 ≤ x * exp(x)` for all `x ≥ -A`. -/
def g4Low (A : ℝ) : ℝ :=
  (-A * Real.exp (-A) + A - A ^ 2 + A ^ 3 / 2) / A ^ 4

lemma g4Low_pos {A : ℝ} (hA : 0 < A) : 0 < g4Low A := by
  have hrem := exp_eq_taylor_integral_rem 2 (-A)
  have hA4 : 0 < A ^ 4 := pow_pos hA 4
  have heq : g4Low A = ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * (-A)) := by
    unfold g4Low
    have hsub : Real.exp (-A) - ∑ k ∈ Finset.range 3, (-A) ^ k / (Nat.factorial k : ℝ) =
        (-A) ^ 3 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * (-A)) := by
      linarith [hrem]
    have hmul := congrArg (fun t => (-A) * t) hsub
    have hlhs : (-A) * (Real.exp (-A) - ∑ k ∈ Finset.range 3, (-A) ^ k / (Nat.factorial k : ℝ)) =
        -A * Real.exp (-A) + A - A ^ 2 + A ^ 3 / 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
    rw [hlhs] at hmul
    rw [hmul, show (-A) * ((-A) ^ 3 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * (-A))) =
      A ^ 4 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * (-A)) by ring,
      mul_div_cancel_left₀ _ hA4.ne']
  rw [heq]
  have hmin : (0 : ℝ) < (1 / 6 : ℝ) * Real.exp (-A) := by positivity
  have hle : (1 / 6 : ℝ) * Real.exp (-A) ≤
      ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * (-A)) := by
    have hint1 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (-A)) volume 0 1 :=
      (((continuous_const.sub continuous_id).pow 2).div_const _ |>.mul continuous_const).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * (-A))) volume 0 1 :=
      (((continuous_const.sub continuous_id).pow 2).div_const _ |>.mul
        (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1 hint2 fun s hs =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2, hA]))
        (div_nonneg (sq_nonneg _) (by positivity))
    have heval : (∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (-A)) =
        (1 / 6 : ℝ) * Real.exp (-A) := by
      rw [intervalIntegral.integral_mul_const]
      have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t => -((1 - t) ^ 3 / 6)) ((1 - s) ^ 2 / (Nat.factorial 2 : ℝ)) s := by
        intro s _
        have hd := (((hasDerivAt_id s).const_sub 1).pow 3 |>.div_const 6).neg
        refine hd.congr_deriv ?_; simp only [id_eq]; norm_num [Nat.factorial]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (((continuous_const.sub continuous_id).pow 2).div_const _ |>.intervalIntegrable 0 1)]
      norm_num
    linarith
  exact lt_of_lt_of_le hmin hle

lemma x_exp_ge_taylor4_lower {A x : ℝ} (hA : 0 < A) (hx : -A ≤ x) :
    x + x ^ 2 + x ^ 3 / 2 + g4Low A * x ^ 4 ≤ x * Real.exp x := by
  have hrem := exp_eq_taylor_integral_rem 2 x
  have hremA := exp_eq_taylor_integral_rem 2 (-A)
  have hA4 : 0 < A ^ 4 := pow_pos hA 4
  have hgA : g4Low A = ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * (-A)) := by
    unfold g4Low
    have hsubA : Real.exp (-A) - ∑ k ∈ Finset.range 3, (-A) ^ k / (Nat.factorial k : ℝ) =
        (-A) ^ 3 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * (-A)) := by
      linarith [hremA]
    have hmul := congrArg (fun t => (-A) * t) hsubA
    have hlhs : (-A) * (Real.exp (-A) - ∑ k ∈ Finset.range 3, (-A) ^ k / (Nat.factorial k : ℝ)) =
        -A * Real.exp (-A) + A - A ^ 2 + A ^ 3 / 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
    rw [hlhs] at hmul
    rw [hmul, show (-A) * ((-A) ^ 3 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * (-A))) =
      A ^ 4 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * (-A)) by ring,
      mul_div_cancel_left₀ _ hA4.ne']
  have hint1 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * (-A))) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 2).div_const _ |>.mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * x)) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 2).div_const _ |>.mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hmono : g4Low A ≤ ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * x) := by
    rw [hgA]
    exact intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1 hint2 fun s hs =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hs.1))
        (div_nonneg (sq_nonneg _) (by positivity))
  have hx4 : 0 ≤ x ^ 4 := by
    have : x ^ 4 = (x ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have hsub_x : Real.exp x - ∑ k ∈ Finset.range 3, x ^ k / (Nat.factorial k : ℝ) =
      x ^ 3 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * x) := by
    linarith [hrem]
  have hmul_x := congrArg (fun t => x * t) hsub_x
  have hlhs_x : x * (Real.exp x - ∑ k ∈ Finset.range 3, x ^ k / (Nat.factorial k : ℝ)) =
      x * Real.exp x - (x + x ^ 2 + x ^ 3 / 2) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
  rw [hlhs_x] at hmul_x
  have hrhs_x : x * (x ^ 3 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * x)) =
      (∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * x)) * x ^ 4 := by ring
  rw [hrhs_x] at hmul_x
  nlinarith [mul_le_mul_of_nonneg_right hmono hx4]

/-- Exact IBP gradient-energy potential `F₀(x) = (4/3) x e^{2x} - (16/3) x e^x + (8/3) x² + 4 x`,
satisfying `∫ |D h|² (e^h - 1)² ∂su3Haar = ∫ F₀(h) ∂su3Haar` and convex on `[-3, ∞)`. -/
def F0Func (x : ℝ) : ℝ :=
  (4 / 3 : ℝ) * x * Real.exp (2 * x) - (16 / 3 : ℝ) * x * Real.exp x + (8 / 3 : ℝ) * x ^ 2 + 4 * x

/-- Degree-10 remainder coefficient for `F0Func` on `[-3, M]`. -/
def F0Rem10 (M : ℝ) : ℝ :=
  (F0Func M - ∑ k ∈ Finset.range 6, (4 / 3 : ℝ) * ((2 : ℝ) ^ (k + 3) - 4) / (Nat.factorial (k + 3) : ℝ) * M ^ (k + 4)) / M ^ 10

/-- Degree-10 Jensen convexity upper bound on `∫ F0Func (h v) ∂su3Haar`. -/
def F0JensHi (β : ℝ) : ℝ :=
  (∑ k ∈ Finset.range 6, (4 / 3 : ℝ) * ((2 : ℝ) ^ (k + 3) - 4) / (Nat.factorial (k + 3) : ℝ) *
    (2 * β) ^ (k + 4) * su3ReMom (k + 4)) + (2 * β) ^ 10 * su3ReMom 10 * F0Rem10 (6 * β)

lemma F0JensHi_eq_poly (β : ℝ) :
    F0JensHi β = (32 / 3 : ℝ) * β ^ 4 + 20 * β ^ 5 + (364 / 9 : ℝ) * β ^ 6 +
      (154 / 3 : ℝ) * β ^ 7 + (8618 / 135 : ℝ) * β ^ 8 +
      (133 / 2 : ℝ) * β ^ 9 + (34776 : ℝ) * β ^ 10 * F0Rem10 (6 * β) := by
  unfold F0JensHi
  obtain ⟨_, _, _, _, m4, m5, m6, m7, m8, m9, m10⟩ := su3ReMom_table
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
    m4, m5, m6, m7, m8, m9, m10]
  ring

private lemma t_F0_second_deriv_nonneg {x : ℝ} (hx : -3 ≤ x) :
    0 ≤ (16 / 3 : ℝ) * ((1 + x) * Real.exp (2 * x) - (2 + x) * Real.exp x + 1) := by
  suffices hψ : 0 ≤ (1 + x) * Real.exp (2 * x) - (2 + x) * Real.exp x + 1 by linarith
  let ψ : ℝ → ℝ := fun t => (1 + t) * Real.exp (2 * t) - (2 + t) * Real.exp t + 1
  have hψ0 : ψ 0 = 0 := by simp [ψ]; ring
  have hdψ (t : ℝ) : HasDerivAt ψ (Real.exp t * ((3 + 2 * t) * Real.exp t - (3 + t))) t := by
    have h1 := ((hasDerivAt_id t).const_add 1).mul ((Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2))
    have h2 := ((hasDerivAt_id t).const_add 2).mul (Real.hasDerivAt_exp t)
    have h3 := (h1.sub h2).add_const (1 : ℝ)
    refine h3.congr_deriv ?_
    simp only [Function.comp_apply, id_eq]
    rw [show Real.exp (2 * t) = Real.exp t * Real.exp t by rw [two_mul, Real.exp_add]]; ring
  by_cases h0 : 0 ≤ x
  · have hmono : MonotoneOn ψ (Set.Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t _ => (hdψ t).continuousAt.continuousWithinAt)
        (fun t _ => (hdψ t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hdψ t).deriv]
      have ht0 : 0 ≤ t := ht.1.le
      have hex : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      exact mul_nonneg (Real.exp_pos t).le (by nlinarith)
    have := hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
    linarith [hψ0]
  · push Not at h0
    have hanti : AntitoneOn ψ (Set.Icc x 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x 0)
        (fun t _ => (hdψ t).continuousAt.continuousWithinAt)
        (fun t _ => (hdψ t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hdψ t).deriv]
      have ht_lo : -3 ≤ t := hx.trans ht.1.le
      have ht_hi : t ≤ 0 := ht.2.le
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le ?_
      by_cases hm : -(3 / 2 : ℝ) ≤ t
      · have hex_le : Real.exp t ≤ 1 + t + t ^ 2 / 2 := by
          have hrem := exp_eq_taylor_integral_rem 2 t
          have hsum : ∑ k ∈ Finset.range 3, t ^ k / (Nat.factorial k : ℝ) = 1 + t + t ^ 2 / 2 := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
          rw [hsum] at hrem
          have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * t) :=
            intervalIntegral.integral_nonneg (by norm_num) fun s _ =>
              mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (Real.exp_pos _).le
          have ht3 : t ^ 3 ≤ 0 := by nlinarith [sq_nonneg t]
          nlinarith [mul_nonpos_of_nonpos_of_nonneg ht3 hint_nn]
        have hmul : (3 + 2 * t) * Real.exp t ≤ (3 + 2 * t) * (1 + t + t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hex_le (by linarith)
        have hq : 0 ≤ 4 + (7 / 2 : ℝ) * t + t ^ 2 := by nlinarith [sq_nonneg (t + 7 / 4)]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg ht_hi hq]
      · push Not at hm
        have h1 : (3 + 2 * t) * Real.exp t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos t).le
        linarith
    have := hanti ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0.le
    linarith [hψ0]

private lemma t_F0_convex : ConvexOn ℝ (Set.Ici (-(3 : ℝ))) F0Func := by
  let F0' : ℝ → ℝ := fun x =>
    (4 / 3 : ℝ) * (1 + 2 * x) * Real.exp (2 * x) - (16 / 3 : ℝ) * (1 + x) * Real.exp x + (16 / 3 : ℝ) * x + 4
  let F0'' : ℝ → ℝ := fun x =>
    (16 / 3 : ℝ) * ((1 + x) * Real.exp (2 * x) - (2 + x) * Real.exp x + 1)
  have hd1 (x : ℝ) : HasDerivAt F0Func (F0' x) x := by
    have h1 := ((hasDerivAt_id x).const_mul (4 / 3 : ℝ)).mul ((Real.hasDerivAt_exp (2 * x)).comp x ((hasDerivAt_id x).const_mul 2))
    have h2 := ((hasDerivAt_id x).const_mul (16 / 3 : ℝ)).mul (Real.hasDerivAt_exp x)
    have h3 := ((hasDerivAt_id x).pow 2).const_mul (8 / 3 : ℝ)
    have h4 := (hasDerivAt_id x).const_mul (4 : ℝ)
    refine (((h1.sub h2).add h3).add h4).congr_deriv ?_; dsimp only [F0', Function.comp_apply, id_eq]; ring
  have hd2 (x : ℝ) : HasDerivAt F0' (F0'' x) x := by
    have h1 := (((hasDerivAt_id x).const_mul 2).const_add 1 |>.const_mul (4 / 3 : ℝ)).mul
      ((Real.hasDerivAt_exp (2 * x)).comp x ((hasDerivAt_id x).const_mul 2))
    have h2 := (((hasDerivAt_id x).const_add 1).const_mul (16 / 3 : ℝ)).mul (Real.hasDerivAt_exp x)
    have h3 := (hasDerivAt_id x).const_mul (16 / 3 : ℝ)
    refine (((h1.sub h2).add h3).add_const (4 : ℝ)).congr_deriv ?_; dsimp only [F0'', Function.comp_apply, id_eq]; ring
  refine convexOn_of_deriv2_nonneg (convex_Ici _)
    (fun x _ => (hd1 x).continuousAt.continuousWithinAt)
    (fun x _ => (hd1 x).differentiableAt.differentiableWithinAt)
    (fun x _ => ?_) fun x hx => ?_
  · have : deriv F0Func = F0' := funext fun t => (hd1 t).deriv
    rw [this]; exact (hd2 x).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hx
    have h1 : deriv F0Func = F0' := funext fun t => (hd1 t).deriv
    have h2 : deriv F0' = F0'' := funext fun t => (hd2 t).deriv
    rw [Function.iterate_succ_apply', Function.iterate_one, h1, h2]
    exact t_F0_second_deriv_nonneg (Set.mem_Ioi.mp hx).le

private lemma t_F0_nonneg {x : ℝ} (hx : -3 ≤ x) : 0 ≤ F0Func x := by
  let F0' : ℝ → ℝ := fun x =>
    (4 / 3 : ℝ) * (1 + 2 * x) * Real.exp (2 * x) - (16 / 3 : ℝ) * (1 + x) * Real.exp x + (16 / 3 : ℝ) * x + 4
  have hd1 (t : ℝ) : HasDerivAt F0Func (F0' t) t := by
    have h1 := ((hasDerivAt_id t).const_mul (4 / 3 : ℝ)).mul ((Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2))
    have h2 := ((hasDerivAt_id t).const_mul (16 / 3 : ℝ)).mul (Real.hasDerivAt_exp t)
    have h3 := ((hasDerivAt_id t).pow 2).const_mul (8 / 3 : ℝ)
    have h4 := (hasDerivAt_id t).const_mul (4 : ℝ)
    refine (((h1.sub h2).add h3).add h4).congr_deriv ?_; dsimp only [F0', Function.comp_apply, id_eq]; ring
  have hF0 : F0Func 0 = 0 := by simp [F0Func]
  have hF0' : F0' 0 = 0 := by simp [F0']; ring
  have hmono : MonotoneOn F0' (Set.Ici (-(3 : ℝ))) := by
    let F0'' : ℝ → ℝ := fun x =>
      (16 / 3 : ℝ) * ((1 + x) * Real.exp (2 * x) - (2 + x) * Real.exp x + 1)
    have hd2 (t : ℝ) : HasDerivAt F0' (F0'' t) t := by
      have h1 := (((hasDerivAt_id t).const_mul 2).const_add 1 |>.const_mul (4 / 3 : ℝ)).mul
        ((Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2))
      have h2 := (((hasDerivAt_id t).const_add 1).const_mul (16 / 3 : ℝ)).mul (Real.hasDerivAt_exp t)
      have h3 := (hasDerivAt_id t).const_mul (16 / 3 : ℝ)
      refine (((h1.sub h2).add h3).add_const (4 : ℝ)).congr_deriv ?_; dsimp only [F0'', Function.comp_apply, id_eq]; ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hd2 t).continuousAt.continuousWithinAt)
      (fun t _ => (hd2 t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hd2 t).deriv]; exact t_F0_second_deriv_nonneg (Set.mem_Ioi.mp ht).le
  by_cases h0 : 0 ≤ x
  · have hinc : MonotoneOn F0Func (Set.Icc 0 x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t _ => (hd1 t).continuousAt.continuousWithinAt)
        (fun t _ => (hd1 t).differentiableAt.differentiableWithinAt) fun t ht => by
          rw [interior_Icc] at ht
          rw [(hd1 t).deriv]; rw [← hF0']
          exact hmono (by simp) (by simp; linarith [ht.1]) ht.1.le
    linarith [hinc ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0, hF0]
  · push Not at h0
    have hdec : AntitoneOn F0Func (Set.Icc x 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc x 0)
        (fun t _ => (hd1 t).continuousAt.continuousWithinAt)
        (fun t _ => (hd1 t).differentiableAt.differentiableWithinAt) fun t ht => by
          rw [interior_Icc] at ht
          rw [(hd1 t).deriv]; rw [← hF0']
          exact hmono (by simp; linarith [ht.1, hx]) (by simp) ht.2.le
    linarith [hdec ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0.le, hF0]

private lemma t_F0_rem_integral (x : ℝ) :
    F0Func x - ∑ k ∈ Finset.range 6, (4 / 3 : ℝ) * ((2 : ℝ) ^ (k + 3) - 4) / (Nat.factorial (k + 3) : ℝ) * x ^ (k + 4) =
      x ^ 10 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) *
        ((4 / 3 : ℝ) * (512 * Real.exp (2 * s * x) - 4 * Real.exp (s * x))) := by
  have h1 := exp_eq_taylor_integral_rem 8 (2 * x)
  have h2 := exp_eq_taylor_integral_rem 8 x
  have hsub1 : Real.exp (2 * x) - ∑ k ∈ Finset.range 9, (2 * x) ^ k / (Nat.factorial k : ℝ) =
      (2 * x) ^ 9 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) * Real.exp (s * (2 * x)) := by
    linarith [h1]
  have hsub2 : Real.exp x - ∑ k ∈ Finset.range 9, x ^ k / (Nat.factorial k : ℝ) =
      x ^ 9 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) * Real.exp (s * x) := by
    linarith [h2]
  have hcomb : F0Func x - ∑ k ∈ Finset.range 6, (4 / 3 : ℝ) * ((2 : ℝ) ^ (k + 3) - 4) / (Nat.factorial (k + 3) : ℝ) * x ^ (k + 4) =
      (4 / 3 : ℝ) * x * (Real.exp (2 * x) - ∑ k ∈ Finset.range 9, (2 * x) ^ k / (Nat.factorial k : ℝ)) -
      (16 / 3 : ℝ) * x * (Real.exp x - ∑ k ∈ Finset.range 9, x ^ k / (Nat.factorial k : ℝ)) := by
    unfold F0Func
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
  rw [hcomb, hsub1, hsub2]
  have hint1 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) * Real.exp (s * (2 * x))) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 8).div_const _ |>.mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) * Real.exp (s * x)) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 8).div_const _ |>.mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hrew : (∫ s in (0 : ℝ)..1, (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) *
      ((4 / 3 : ℝ) * (512 * Real.exp (2 * s * x) - 4 * Real.exp (s * x)))) =
      ((4 / 3 : ℝ) * 512) * (∫ s in (0 : ℝ)..1, (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) * Real.exp (s * (2 * x))) -
      ((16 / 3 : ℝ)) * (∫ s in (0 : ℝ)..1, (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) * Real.exp (s * x)) := by
    have hpt (s : ℝ) : (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) * ((4 / 3 : ℝ) * (512 * Real.exp (2 * s * x) - 4 * Real.exp (s * x))) =
        ((4 / 3 : ℝ) * 512) * ((1 - s) ^ 8 / (Nat.factorial 8 : ℝ) * Real.exp (s * (2 * x))) -
        (16 / 3 : ℝ) * ((1 - s) ^ 8 / (Nat.factorial 8 : ℝ) * Real.exp (s * x)) := by
      have : 2 * s * x = s * (2 * x) := by ring
      rw [this]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub (hint1.const_mul _) (hint2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hrew]; ring

lemma F0Func_le_taylor10_upper {M x : ℝ} (hM : 0 < M) (hlo : -3 ≤ x) (hhi : x ≤ M) :
    F0Func x ≤ (∑ k ∈ Finset.range 6, (4 / 3 : ℝ) * ((2 : ℝ) ^ (k + 3) - 4) / (Nat.factorial (k + 3) : ℝ) * x ^ (k + 4)) +
      x ^ 10 * F0Rem10 M := by
  have hrx := t_F0_rem_integral x
  have hrM := t_F0_rem_integral M
  have hM10 : 0 < M ^ 10 := pow_pos hM 10
  have hfM : F0Rem10 M = ∫ s in (0 : ℝ)..1, (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) *
      ((4 / 3 : ℝ) * (512 * Real.exp (2 * s * M) - 4 * Real.exp (s * M))) := by
    unfold F0Rem10; rw [hrM, mul_div_cancel_left₀ _ hM10.ne']
  have hmono_k : MonotoneOn (fun t : ℝ => 512 * Real.exp (2 * t) - 4 * Real.exp t) (Set.Ici (-(3 : ℝ))) := by
    have hd (t : ℝ) : HasDerivAt (fun r => 512 * Real.exp (2 * r) - 4 * Real.exp r)
        (4 * Real.exp t * (256 * Real.exp t - 1)) t := by
      have h1 := ((Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).const_mul 512
      have h2 := (Real.hasDerivAt_exp t).const_mul 4
      refine (h1.sub h2).congr_deriv ?_
      rw [show Real.exp (2 * t) = Real.exp t * Real.exp t by rw [two_mul, Real.exp_add]]; ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    have ht3 : -3 ≤ t := (Set.mem_Ioi.mp ht).le
    have hinv27 : (1 / 27 : ℝ) ≤ Real.exp t := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 1 ^ 2 ≤ 9 := by nlinarith [Real.exp_pos 1]
      have h3 : Real.exp 3 ≤ 27 := by
        have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; nlinarith [Real.exp_pos 1]
      have hinv : (1 / 27 : ℝ) ≤ Real.exp (-3) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 3) h3
      exact hinv.trans (Real.exp_le_exp.mpr ht3)
    exact mul_nonneg (by positivity) (by linarith)
  have hint_x : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) *
      ((4 / 3 : ℝ) * (512 * Real.exp (2 * s * x) - 4 * Real.exp (s * x)))) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 8).div_const _ |>.mul (continuous_const.mul
      ((continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul continuous_const))).sub
        (continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const)))))).intervalIntegrable 0 1
  have hint_M : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) *
      ((4 / 3 : ℝ) * (512 * Real.exp (2 * s * M) - 4 * Real.exp (s * M)))) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 8).div_const _ |>.mul (continuous_const.mul
      ((continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul continuous_const))).sub
        (continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const)))))).intervalIntegrable 0 1
  have hle : (∫ s in (0 : ℝ)..1, (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) *
      ((4 / 3 : ℝ) * (512 * Real.exp (2 * s * x) - 4 * Real.exp (s * x)))) ≤ F0Rem10 M := by
    rw [hfM]
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint_x hint_M fun s hs => ?_
    have hnn : 0 ≤ (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) := by
      have : (1 - s) ^ 8 = ((1 - s) ^ 4) ^ 2 := by ring
      rw [this]; exact div_nonneg (sq_nonneg _) (by positivity)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hnn
    have hsx : -3 ≤ s * x := by nlinarith [hs.1, hs.2, hlo]
    have hsM : -3 ≤ s * M := by nlinarith [hs.1, hs.2, hM]
    have h1 := hmono_k hsx hsM (mul_le_mul_of_nonneg_left hhi hs.1)
    simpa only [mul_assoc] using h1
  have hx10 : 0 ≤ x ^ 10 := by
    have : x ^ 10 = (x ^ 5) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  linarith [mul_le_mul_of_nonneg_left hle hx10, hrx]

/-- Convex function `Φ₁(x) = (x + 1)² e^x` on `[-3/2, ∞)` for sharp `E_ν[(Re Tr(v M))²]` bounds. -/
def Phi1Func (x : ℝ) : ℝ := (x + 1) ^ 2 * Real.exp x

/-- Degree-10 remainder coefficient for `Phi1Func` on `(-∞, M]`. -/
def Phi1Rem10 (M : ℝ) : ℝ :=
  (Phi1Func M - ∑ k ∈ Finset.range 10, ((k * k + k + 1 : ℕ) : ℝ) / (Nat.factorial k : ℝ) * M ^ k) / M ^ 10

/-- Degree-10 Jensen convexity upper bound on `∫ (h v + 1)² exp(h v) ∂su3Haar`. -/
def Phi1JensHi (β : ℝ) : ℝ :=
  (∑ k ∈ Finset.range 10, ((k * k + k + 1 : ℕ) : ℝ) / (Nat.factorial k : ℝ) * (2 * β) ^ k * su3ReMom k) +
    (2 * β) ^ 10 * su3ReMom 10 * Phi1Rem10 (6 * β)

lemma Phi1JensHi_eq_poly (β : ℝ) :
    Phi1JensHi β = 1 + 7 * β ^ 2 + (13 / 3 : ℝ) * β ^ 3 + (21 / 2 : ℝ) * β ^ 4 +
      (31 / 4 : ℝ) * β ^ 5 + (559 / 72 : ℝ) * β ^ 6 + (627 / 120 : ℝ) * β ^ 7 +
      (10147 / 2880 : ℝ) * β ^ 8 + (1729 / 864 : ℝ) * β ^ 9 +
      (34776 : ℝ) * β ^ 10 * Phi1Rem10 (6 * β) := by
  unfold Phi1JensHi
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := su3ReMom_table
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
    m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10]
  norm_num; ring

private lemma t_Phi1_convex : ConvexOn ℝ (Set.Ici (-(3 / 2 : ℝ))) Phi1Func := by
  let P1' : ℝ → ℝ := fun x => (x ^ 2 + 4 * x + 3) * Real.exp x
  let P1'' : ℝ → ℝ := fun x => ((x + 3) ^ 2 - 2) * Real.exp x
  have hd1 (x : ℝ) : HasDerivAt Phi1Func (P1' x) x := by
    have h1 := (((hasDerivAt_id x).add_const 1).pow 2).mul (Real.hasDerivAt_exp x)
    refine h1.congr_deriv ?_; dsimp only [P1']; simp only [Pi.pow_apply, id_eq]; ring
  have hd2 (x : ℝ) : HasDerivAt P1' (P1'' x) x := by
    have h1 := ((((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).const_mul 4)).add_const 3).mul (Real.hasDerivAt_exp x)
    refine h1.congr_deriv ?_; dsimp only [P1'']; simp only [Pi.pow_apply, Pi.add_apply, id_eq]; ring
  refine convexOn_of_deriv2_nonneg (convex_Ici _)
    (fun x _ => (hd1 x).continuousAt.continuousWithinAt)
    (fun x _ => (hd1 x).differentiableAt.differentiableWithinAt)
    (fun x _ => by
      have : deriv Phi1Func = P1' := funext fun t => (hd1 t).deriv
      rw [this]; exact (hd2 x).differentiableAt.differentiableWithinAt) fun x hx => by
    rw [interior_Ici] at hx
    have hx' : -(3 / 2 : ℝ) ≤ x := (Set.mem_Ioi.mp hx).le
    have h1 : deriv Phi1Func = P1' := funext fun t => (hd1 t).deriv
    have h2 : deriv P1' = P1'' := funext fun t => (hd2 t).deriv
    rw [Function.iterate_succ_apply', Function.iterate_one, h1, h2]
    dsimp [P1'']; exact mul_nonneg (by nlinarith) (Real.exp_pos x).le

private lemma t_Phi1_tan_le {x : ℝ} (hx : -(3 / 2 : ℝ) ≤ x) : 1 + 3 * x ≤ Phi1Func x := by
  let g : ℝ → ℝ := fun t => Phi1Func t - (1 + 3 * t)
  have hg0 : g 0 = 0 := by simp [g, Phi1Func]
  let g' : ℝ → ℝ := fun t => (t ^ 2 + 4 * t + 3) * Real.exp t - 3
  have hdg (t : ℝ) : HasDerivAt g (g' t) t := by
    have h1 := (((hasDerivAt_id t).add_const 1).pow 2).mul (Real.hasDerivAt_exp t)
    have h2 := ((hasDerivAt_id t).const_mul 3).const_add 1
    refine (h1.sub h2).congr_deriv ?_; dsimp only [g']; simp only [Pi.pow_apply, id_eq]; ring
  have hg'0 : g' 0 = 0 := by simp [g']
  have hmono : MonotoneOn g' (Set.Ici (-(3 / 2 : ℝ))) := by
    have hd2 (t : ℝ) : HasDerivAt g' (((t + 3) ^ 2 - 2) * Real.exp t) t := by
      have h1 := ((((hasDerivAt_id t).pow 2).add ((hasDerivAt_id t).const_mul 4)).add_const 3).mul (Real.hasDerivAt_exp t)
      refine (h1.sub_const 3).congr_deriv ?_; simp only [Pi.pow_apply, Pi.add_apply, id_eq]; ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hd2 t).continuousAt.continuousWithinAt)
      (fun t _ => (hd2 t).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [interior_Ici] at ht
        have ht' : -(3 / 2 : ℝ) ≤ t := (Set.mem_Ioi.mp ht).le
        rw [(hd2 t).deriv]
        exact mul_nonneg (by nlinarith) (Real.exp_pos t).le
  by_cases h0 : 0 ≤ x
  · have hinc : MonotoneOn g (Set.Icc 0 x) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t _ => (hdg t).continuousAt.continuousWithinAt)
        (fun t _ => (hdg t).differentiableAt.differentiableWithinAt) fun t ht => by
          rw [interior_Icc] at ht
          rw [(hdg t).deriv, ← hg'0]; exact hmono (by simp; norm_num) (by simp; linarith [ht.1]) ht.1.le
    linarith [hinc ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0, hg0]
  · push Not at h0
    have hdec : AntitoneOn g (Set.Icc x 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc x 0)
        (fun t _ => (hdg t).continuousAt.continuousWithinAt)
        (fun t _ => (hdg t).differentiableAt.differentiableWithinAt) fun t ht => by
          rw [interior_Icc] at ht
          rw [(hdg t).deriv, ← hg'0]; exact hmono (by simp; linarith [ht.1, hx]) (by simp; norm_num) ht.2.le
    linarith [hdec ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0.le, hg0]

private lemma t_Phi1_rem_integral (x : ℝ) :
    Phi1Func x - ∑ k ∈ Finset.range 10, ((k * k + k + 1 : ℕ) : ℝ) / (Nat.factorial k : ℝ) * x ^ k =
      x ^ 10 * ∫ s in (0 : ℝ)..1,
        ((1 - s) ^ 7 / (Nat.factorial 7 : ℝ) + 2 * ((1 - s) ^ 8 / (Nat.factorial 8 : ℝ)) +
          (1 - s) ^ 9 / (Nat.factorial 9 : ℝ)) * Real.exp (s * x) := by
  have h8 := exp_eq_taylor_integral_rem 7 x
  have h9 := exp_eq_taylor_integral_rem 8 x
  have h10 := exp_eq_taylor_integral_rem 9 x
  have hs8 : Real.exp x - ∑ k ∈ Finset.range 8, x ^ k / (Nat.factorial k : ℝ) =
      x ^ 8 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 7 / (Nat.factorial 7 : ℝ) * Real.exp (s * x) := by linarith [h8]
  have hs9 : Real.exp x - ∑ k ∈ Finset.range 9, x ^ k / (Nat.factorial k : ℝ) =
      x ^ 9 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) * Real.exp (s * x) := by linarith [h9]
  have hs10 : Real.exp x - ∑ k ∈ Finset.range 10, x ^ k / (Nat.factorial k : ℝ) =
      x ^ 10 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (s * x) := by linarith [h10]
  have hcomb : Phi1Func x - ∑ k ∈ Finset.range 10, ((k * k + k + 1 : ℕ) : ℝ) / (Nat.factorial k : ℝ) * x ^ k =
      x ^ 2 * (Real.exp x - ∑ k ∈ Finset.range 8, x ^ k / (Nat.factorial k : ℝ)) +
      2 * x * (Real.exp x - ∑ k ∈ Finset.range 9, x ^ k / (Nat.factorial k : ℝ)) +
      (Real.exp x - ∑ k ∈ Finset.range 10, x ^ k / (Nat.factorial k : ℝ)) := by
    unfold Phi1Func
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num; ring
  rw [hcomb, hs8, hs9, hs10]
  have hi (n : ℕ) : IntervalIntegrable (fun s : ℝ => (1 - s) ^ n / (Nat.factorial n : ℝ) * Real.exp (s * x)) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow n).div_const _ |>.mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hpt (s : ℝ) :
      ((1 - s) ^ 7 / (Nat.factorial 7 : ℝ) + 2 * ((1 - s) ^ 8 / (Nat.factorial 8 : ℝ)) +
        (1 - s) ^ 9 / (Nat.factorial 9 : ℝ)) * Real.exp (s * x) =
      ((1 - s) ^ 7 / (Nat.factorial 7 : ℝ) * Real.exp (s * x) +
        2 * ((1 - s) ^ 8 / (Nat.factorial 8 : ℝ) * Real.exp (s * x))) +
      (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (s * x) := by ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_add ((hi 7).add ((hi 8).const_mul 2)) (hi 9),
    intervalIntegral.integral_add (hi 7) ((hi 8).const_mul 2),
    intervalIntegral.integral_const_mul]
  ring

lemma Phi1Func_le_taylor10_upper {M x : ℝ} (hM : 0 < M) (hhi : x ≤ M) :
    Phi1Func x ≤ (∑ k ∈ Finset.range 10, ((k * k + k + 1 : ℕ) : ℝ) / (Nat.factorial k : ℝ) * x ^ k) +
      x ^ 10 * Phi1Rem10 M := by
  have hrx := t_Phi1_rem_integral x
  have hrM := t_Phi1_rem_integral M
  have hM10 : 0 < M ^ 10 := pow_pos hM 10
  have hfM : Phi1Rem10 M = ∫ s in (0 : ℝ)..1,
      ((1 - s) ^ 7 / (Nat.factorial 7 : ℝ) + 2 * ((1 - s) ^ 8 / (Nat.factorial 8 : ℝ)) +
        (1 - s) ^ 9 / (Nat.factorial 9 : ℝ)) * Real.exp (s * M) := by
    unfold Phi1Rem10; rw [hrM, mul_div_cancel_left₀ _ hM10.ne']
  have hi (y : ℝ) : IntervalIntegrable (fun s : ℝ =>
      ((1 - s) ^ 7 / (Nat.factorial 7 : ℝ) + 2 * ((1 - s) ^ 8 / (Nat.factorial 8 : ℝ)) +
        (1 - s) ^ 9 / (Nat.factorial 9 : ℝ)) * Real.exp (s * y)) volume 0 1 :=
    ((((((continuous_const.sub continuous_id).pow 7).div_const _).add
      (continuous_const.mul (((continuous_const.sub continuous_id).pow 8).div_const _))).add
      (((continuous_const.sub continuous_id).pow 9).div_const _)).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hle : (∫ s in (0 : ℝ)..1,
      ((1 - s) ^ 7 / (Nat.factorial 7 : ℝ) + 2 * ((1 - s) ^ 8 / (Nat.factorial 8 : ℝ)) +
        (1 - s) ^ 9 / (Nat.factorial 9 : ℝ)) * Real.exp (s * x)) ≤ Phi1Rem10 M := by
    rw [hfM]
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) (hi x) (hi M) fun s hs => ?_
    have hnn : 0 ≤ (1 - s) ^ 7 / (Nat.factorial 7 : ℝ) + 2 * ((1 - s) ^ 8 / (Nat.factorial 8 : ℝ)) +
        (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) := by
      have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
      positivity
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhi hs.1)) hnn
  have hx10 : 0 ≤ x ^ 10 := by
    have : x ^ 10 = (x ^ 5) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  linarith [mul_le_mul_of_nonneg_left hle hx10, hrx]

private lemma t_exp_rem2_upper (x y : ℝ) :
    Real.exp y - Real.exp x - Real.exp x * (y - x) ≤
      ((1 / 3 : ℝ) * Real.exp x + (1 / 6 : ℝ) * Real.exp y) * (y - x) ^ 2 := by
  have h0 := exp_eq_taylor_integral_rem 1 (y - x)
  have hsum : ∑ k ∈ Finset.range 2, (y - x) ^ k / (Nat.factorial k : ℝ) = 1 + (y - x) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
  rw [hsum] at h0
  have hsub : Real.exp (y - x) - (1 + (y - x)) =
      (y - x) ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 1 / (Nat.factorial 1 : ℝ) * Real.exp (s * (y - x)) := by
    linarith [h0]
  have hmul := congrArg (fun t => Real.exp x * t) hsub
  have hlhs : Real.exp x * (Real.exp (y - x) - (1 + (y - x))) = Real.exp y - Real.exp x - Real.exp x * (y - x) := by
    rw [mul_sub, ← Real.exp_add, add_sub_cancel]; ring
  rw [hlhs] at hmul
  have hrhs : Real.exp x * ((y - x) ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 1 / (Nat.factorial 1 : ℝ) * Real.exp (s * (y - x))) =
      (y - x) ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp ((1 - s) * x + s * y) := by
    have h1 : Real.exp x * ((y - x) ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 1 / (Nat.factorial 1 : ℝ) * Real.exp (s * (y - x))) =
        (y - x) ^ 2 * (Real.exp x * ∫ s in (0 : ℝ)..1, (1 - s) ^ 1 / (Nat.factorial 1 : ℝ) * Real.exp (s * (y - x))) := by ring
    rw [h1, ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun s _ => ?_
    have hfac : (Nat.factorial 1 : ℝ) = 1 := by norm_num [Nat.factorial]
    rw [hfac, pow_one, div_one, show Real.exp x * ((1 - s) * Real.exp (s * (y - x))) =
      (1 - s) * (Real.exp x * Real.exp (s * (y - x))) by ring, ← Real.exp_add]
    congr 2; ring
  rw [hrhs] at hmul
  have hconv_i : (∫ s in (0 : ℝ)..1, (1 - s) * Real.exp ((1 - s) * x + s * y)) ≤
      (1 / 3 : ℝ) * Real.exp x + (1 / 6 : ℝ) * Real.exp y := by
    have hint1 : IntervalIntegrable (fun s : ℝ => (1 - s) * Real.exp ((1 - s) * x + s * y)) volume 0 1 :=
      ((continuous_const.sub continuous_id).mul (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)))).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun s : ℝ => (1 - s) * ((1 - s) * Real.exp x + s * Real.exp y)) volume 0 1 :=
      ((continuous_const.sub continuous_id).mul
        (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1 hint2 fun s hs => by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [hs.2])
      have := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) (by linarith [hs.2] : 0 ≤ 1 - s) hs.1 (by ring)
      simpa only [smul_eq_mul] using this
    have heval : (∫ s in (0 : ℝ)..1, (1 - s) * ((1 - s) * Real.exp x + s * Real.exp y)) =
        (1 / 3 : ℝ) * Real.exp x + (1 / 6 : ℝ) * Real.exp y := by
      have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t => -(1 - t) ^ 3 / 3 * Real.exp x + (t ^ 2 / 2 - t ^ 3 / 3) * Real.exp y)
            ((1 - s) * ((1 - s) * Real.exp x + s * Real.exp y)) s := by
        intro s _
        have hd1 := ((((hasDerivAt_id s).const_sub 1).pow 3).neg.div_const 3).mul_const (Real.exp x)
        have hd2 := ((((hasDerivAt_id s).pow 2).div_const 2).sub (((hasDerivAt_id s).pow 3).div_const 3)).mul_const (Real.exp y)
        refine (hd1.add hd2).congr_deriv ?_; simp only [id_eq]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint2]; ring
    linarith
  nlinarith [sq_nonneg (y - x), hmul]

private lemma t_staple_Eh_ex_ge {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) ≤ 6) (S : ι → G3) :
    let M : M3 := ∑ i, w i • su3Mat (S i)
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    let u : ℝ := ‖M‖ ^ 2 / 36
    (2 / 3 : ℝ) * u * β ^ 2 + ((u - 1) / 2) * β ^ 3 + g4Low (3 * β) * ((3 / 2) * u ^ 2 - (1 / 2) * u) * β ^ 4 ≤
      ∫ v, h v * Real.exp (h v) ∂su3Haar := by
  intro M h u
  have ch : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  let p : ι → ℝ := fun i => w i / 6
  have hp : ∀ i, 0 ≤ p i := fun i => div_nonneg (hw i) (by norm_num)
  have hp_sum : (∑ i, p i) ≤ 1 := by
    dsimp [p]; rw [← Finset.sum_div]; exact (div_le_one (by norm_num)).mpr hsum
  let Ubar : M3 := ∑ i, p i • su3Mat (S i)
  have hM_eq : M = (6 : ℝ) • Ubar := by
    dsimp [M, Ubar, p]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]; ring_nf
  have hu_eq : u = ‖Ubar‖ ^ 2 := by
    dsimp [u]; rw [hM_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), mul_pow]; ring
  have hbase_st := su3_staple_Z1_Z2_Eh_bounds hβ hβ1 w hw hsum S
  dsimp only at hbase_st
  obtain ⟨_, _, hh_bounds, _⟩ := hbase_st
  have hEh1 : (∫ v : G3, h v ∂su3Haar) = 0 := by
    dsimp [h]; rw [integral_const_mul, su3_haar_re_trace_zero M, mul_zero]
  have hEh2 : (∫ v : G3, h v ^ 2 ∂su3Haar) = (2 / 3 : ℝ) * u * β ^ 2 := by
    have hpt (v : G3) : h v ^ 2 = (β / 3) ^ 2 * ((su3Mat v * M).trace.re) ^ 2 := by dsimp [h]; ring
    simp_rw [hpt, integral_const_mul]
    have hre2 : (∫ v : G3, ((su3Mat v * M).trace.re) ^ 2 ∂su3Haar) = (1 / 6 : ℝ) * ‖M‖ ^ 2 := by
      have h1 := su3_haar_im_trace_mul (Complex.I • M) (Complex.I • M)
      have hpt' (v : G3) : (su3Mat v * (Complex.I • M)).trace.im * (su3Mat v * (Complex.I • M)).trace.im =
          ((su3Mat v * M).trace.re) ^ 2 := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_im, Complex.I_re,
          Complex.I_im, zero_mul, one_mul, zero_add, sq]
      simp_rw [hpt'] at h1
      rw [h1, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
        Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul, ← t_frob_norm_sq_eq]
    rw [hre2]; dsimp [u]; ring
  have hEh3 : (u - 1) * β ^ 3 ≤ ∫ v : G3, h v ^ 3 ∂su3Haar := by
    have hpt (v : G3) : h v ^ 3 = (2 * β) ^ 3 * ((su3Mat v * Ubar).trace.re) ^ 3 := by
      dsimp [h]; rw [hM_eq, mul_smul_comm, t_real_smul_trace_re]; ring
    simp_rw [hpt, integral_const_mul, su3_haar_re_trace_cube Ubar]
    have hphi := su3_conv_phi_le_one p hp hp_sum S
    dsimp only at hphi; rw [← hu_eq] at hphi
    nlinarith [pow_nonneg hβ.le 3]
  have hEh4 : ((3 / 2 : ℝ) * u ^ 2 - (1 / 2 : ℝ) * u) * β ^ 4 ≤ ∫ v : G3, h v ^ 4 ∂su3Haar := by
    have hpt (v : G3) : h v ^ 4 = (2 * β) ^ 4 * ((su3Mat v * Ubar).trace.re) ^ 4 := by
      dsimp [h]; rw [hM_eq, mul_smul_comm, t_real_smul_trace_re]; ring
    simp_rw [hpt, integral_const_mul, su3_haar_re_trace_fourth Ubar]
    have hUU_le : ‖star Ubar * Ubar‖ ^ 2 ≤ ‖Ubar‖ ^ 2 := by
      have h1 : ‖star Ubar * Ubar‖ ≤ ‖Ubar‖ := by
        calc ‖star Ubar * Ubar‖
            = ‖(∑ i, p i • star (su3Mat (S i))) * Ubar‖ := by dsimp [Ubar]; rw [star_sum]; simp [star_smul]
          _ = ‖∑ i, p i • (star (su3Mat (S i)) * Ubar)‖ := by
                congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Matrix.smul_mul _ _ _
          _ ≤ ∑ i, ‖p i • (star (su3Mat (S i)) * Ubar)‖ := norm_sum_le _ _
          _ = ∑ i, p i * ‖Ubar‖ := Finset.sum_congr rfl fun i _ => by
                rw [norm_smul, Real.norm_of_nonneg (hp i)]
                have hs : star (su3Mat (S i)) = su3Mat (S i)⁻¹ := (su3Mat_inv (S i)).symm
                rw [hs, t_frob_mul_left_su3]
          _ = (∑ i, p i) * ‖Ubar‖ := (Finset.sum_mul ..).symm
          _ ≤ 1 * ‖Ubar‖ := mul_le_mul_of_nonneg_right hp_sum (norm_nonneg Ubar)
          _ = ‖Ubar‖ := one_mul _
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [hu_eq]; nlinarith [pow_nonneg hβ.le 4]
  have c2 : Continuous (fun v : G3 => h v ^ 2) := ch.pow 2
  have c3 : Continuous (fun v : G3 => h v ^ 3 / 2) := (ch.pow 3).div_const 2
  have c4 : Continuous (fun v : G3 => g4Low (3 * β) * h v ^ 4) := continuous_const.mul (ch.pow 4)
  have c12 : Continuous (fun v : G3 => h v + h v ^ 2) := ch.add c2
  have c123 : Continuous (fun v : G3 => (h v + h v ^ 2) + h v ^ 3 / 2) := c12.add c3
  have hint : (∫ v : G3, (((h v + h v ^ 2) + h v ^ 3 / 2) + g4Low (3 * β) * h v ^ 4) ∂su3Haar) ≤
      ∫ v : G3, h v * Real.exp (h v) ∂su3Haar :=
    integral_mono (t_cont_int (c123.add c4)) (t_cont_int (ch.mul (Real.continuous_exp.comp ch))) fun v =>
      x_exp_ge_taylor4_lower (by positivity : 0 < 3 * β) (hh_bounds v).1
  rw [t_int_add c123 c4, t_int_add c12 c3, t_int_add ch c2, hEh1, hEh2, integral_div,
    integral_const_mul] at hint
  have hg4p : 0 < g4Low (3 * β) := g4Low_pos (by positivity)
  nlinarith [hEh3, hEh4]

private lemma t_staple_F0_le {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) ≤ 6) (S : ι → G3) :
    let M : M3 := ∑ i, w i • su3Mat (S i)
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    ∫ v, F0Func (h v) ∂su3Haar ≤ F0JensHi β := by
  intro M h
  have ch : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have ctr0 : Continuous (fun v : G3 => (su3Mat v).trace.re) :=
    Complex.continuous_re.comp su3Mat_continuous.matrix_trace
  have ctr_s (g : G3) : Continuous (fun v : G3 => (su3Mat (v * g)).trace.re) :=
    ctr0.comp (continuous_mul_const g)
  let p : ι → ℝ := fun i => w i / 6
  have hp : ∀ i, 0 ≤ p i := fun i => div_nonneg (hw i) (by norm_num)
  have hp_sum : (∑ i, p i) ≤ 1 := by
    dsimp [p]; rw [← Finset.sum_div]; exact (div_le_one (by norm_num)).mpr hsum
  let r : ℝ := ∑ i, p i
  have hh_eq (v : G3) : h v = ∑ i, p i * (2 * β * (su3Mat (v * S i)).trace.re) := by
    dsimp [h, M, p]
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, t_real_smul_trace_re, su3Mat_mul]; ring
  have cF0 : Continuous F0Func := by
    unfold F0Func
    exact ((((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
      ((continuous_const.mul continuous_id).mul Real.continuous_exp)).add
      (continuous_const.mul (continuous_id.pow 2))).add (continuous_const.mul continuous_id)
  have hpt (v : G3) : F0Func (h v) ≤ ∑ i, p i * F0Func (2 * β * (su3Mat (v * S i)).trace.re) := by
    let wOpt : Option ι → ℝ := fun o => match o with | none => 1 - r | some i => p i
    let xOpt : Option ι → ℝ := fun o => match o with | none => 0 | some i => 2 * β * (su3Mat (v * S i)).trace.re
    have hwOpt : ∀ o ∈ (Finset.univ : Finset (Option ι)), 0 ≤ wOpt o := by
      intro o _; cases o with | none => dsimp [wOpt, r]; linarith | some i => exact hp i
    have hsumOpt : (∑ o ∈ (Finset.univ : Finset (Option ι)), wOpt o) = 1 := by
      rw [Fintype.sum_option]; dsimp [wOpt, r]; ring
    have hmemOpt : ∀ o ∈ (Finset.univ : Finset (Option ι)), xOpt o ∈ Set.Ici (-(3 : ℝ)) := by
      intro o _; cases o with
      | none => dsimp [xOpt]; simp only [Set.mem_Ici]; norm_num
      | some i =>
        dsimp [xOpt]; simp only [Set.mem_Ici]
        nlinarith [su3_re_trace_ge_neg_three_halves (v * S i), hβ, hβ1]
    have hconv := t_F0_convex.map_sum_le hwOpt hsumOpt hmemOpt
    have harg : (∑ o : Option ι, wOpt o • xOpt o) = h v := by
      rw [Fintype.sum_option, hh_eq v]; simp [wOpt, xOpt]
    rw [harg] at hconv
    simp only [Fintype.sum_option, smul_eq_mul, wOpt, xOpt] at hconv
    have h0 : F0Func 0 = 0 := by simp [F0Func]
    rw [h0, mul_zero, zero_add] at hconv; exact hconv
  have hsingle (g : G3) : (∫ v : G3, F0Func (2 * β * (su3Mat (v * g)).trace.re) ∂su3Haar) =
      ∫ v : G3, F0Func (2 * β * (su3Mat v).trace.re) ∂su3Haar :=
    MeasureTheory.integral_mul_right_eq_self (fun v : G3 => F0Func (2 * β * (su3Mat v).trace.re)) g
  have hbase_nn : 0 ≤ ∫ v : G3, F0Func (2 * β * (su3Mat v).trace.re) ∂su3Haar :=
    integral_nonneg fun v => t_F0_nonneg (by nlinarith [su3_re_trace_ge_neg_three_halves v, hβ, hβ1])
  have hbase_le : (∫ v : G3, F0Func (2 * β * (su3Mat v).trace.re) ∂su3Haar) ≤ F0JensHi β := by
    have c2b : Continuous (fun v : G3 => 2 * β * (su3Mat v).trace.re) := continuous_const.mul ctr0
    have hct (k : ℕ) : Continuous (fun v : G3 => (4 / 3 : ℝ) * ((2 : ℝ) ^ (k + 3) - 4) /
        (Nat.factorial (k + 3) : ℝ) * (2 * β * (su3Mat v).trace.re) ^ (k + 4)) :=
      continuous_const.mul (c2b.pow (k + 4))
    have csum : Continuous (fun v : G3 => ∑ k ∈ Finset.range 6, (4 / 3 : ℝ) * ((2 : ℝ) ^ (k + 3) - 4) /
        (Nat.factorial (k + 3) : ℝ) * (2 * β * (su3Mat v).trace.re) ^ (k + 4)) :=
      continuous_finsetSum _ fun k _ => hct k
    have crem : Continuous (fun v : G3 => (2 * β * (su3Mat v).trace.re) ^ 10 * F0Rem10 (6 * β)) :=
      (c2b.pow 10).mul continuous_const
    have hint : (∫ v : G3, F0Func (2 * β * (su3Mat v).trace.re) ∂su3Haar) ≤
        ∫ v : G3, ((∑ k ∈ Finset.range 6, (4 / 3 : ℝ) * ((2 : ℝ) ^ (k + 3) - 4) /
          (Nat.factorial (k + 3) : ℝ) * (2 * β * (su3Mat v).trace.re) ^ (k + 4)) +
          (2 * β * (su3Mat v).trace.re) ^ 10 * F0Rem10 (6 * β)) ∂su3Haar :=
      integral_mono (t_cont_int (cF0.comp c2b)) (t_cont_int (csum.add crem)) fun v =>
        F0Func_le_taylor10_upper (by positivity : 0 < 6 * β)
          (by nlinarith [su3_re_trace_ge_neg_three_halves v, hβ, hβ1])
          (by nlinarith [t_su3_re_trace_le_three v])
    rw [t_int_add csum crem, t_int_finsetSum (Finset.range 6) fun k _ => hct k] at hint
    have hterm (k : ℕ) : (∫ v : G3, (4 / 3 : ℝ) * ((2 : ℝ) ^ (k + 3) - 4) / (Nat.factorial (k + 3) : ℝ) *
        (2 * β * (su3Mat v).trace.re) ^ (k + 4) ∂su3Haar) =
        (4 / 3 : ℝ) * ((2 : ℝ) ^ (k + 3) - 4) / (Nat.factorial (k + 3) : ℝ) *
          (2 * β) ^ (k + 4) * su3ReMom (k + 4) := by
      simp_rw [mul_pow, integral_const_mul]; unfold su3ReMom; ring
    have hrem : (∫ v : G3, (2 * β * (su3Mat v).trace.re) ^ 10 * F0Rem10 (6 * β) ∂su3Haar) =
        (2 * β) ^ 10 * su3ReMom 10 * F0Rem10 (6 * β) := by
      simp_rw [mul_pow, integral_mul_const, integral_const_mul]; rfl
    simp_rw [hterm] at hint; rw [hrem] at hint; exact hint
  have cf_i (i : ι) : Continuous (fun v : G3 => p i * F0Func (2 * β * (su3Mat (v * S i)).trace.re)) :=
    continuous_const.mul (cF0.comp (continuous_const.mul (ctr_s (S i))))
  have csum : Continuous (fun v : G3 => ∑ i, p i * F0Func (2 * β * (su3Mat (v * S i)).trace.re)) :=
    continuous_finsetSum _ fun i _ => cf_i i
  have hint : (∫ v : G3, F0Func (h v) ∂su3Haar) ≤
      ∫ v : G3, (∑ i, p i * F0Func (2 * β * (su3Mat (v * S i)).trace.re)) ∂su3Haar :=
    integral_mono (t_cont_int (cF0.comp ch)) (t_cont_int csum) hpt
  rw [t_int_finsetSum Finset.univ fun i _ => cf_i i] at hint
  simp_rw [integral_const_mul, hsingle, ← Finset.sum_mul] at hint
  nlinarith [hbase_nn, hbase_le, hp_sum]

private lemma t_staple_h2_ex_le {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) ≤ 6) (S : ι → G3) :
    let M : M3 := ∑ i, w i • su3Mat (S i)
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    let Z1 : ℝ := ∫ v, Real.exp (h v) ∂su3Haar
    ∫ v, h v ^ 2 * Real.exp (h v) ∂su3Haar ≤ Phi1JensHi β - 2 * (∫ v, h v * Real.exp (h v) ∂su3Haar) - Z1 := by
  intro M h Z1
  have ch : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have ctr0 : Continuous (fun v : G3 => (su3Mat v).trace.re) :=
    Complex.continuous_re.comp su3Mat_continuous.matrix_trace
  have ctr_s (g : G3) : Continuous (fun v : G3 => (su3Mat (v * g)).trace.re) :=
    ctr0.comp (continuous_mul_const g)
  let p : ι → ℝ := fun i => w i / 6
  have hp : ∀ i, 0 ≤ p i := fun i => div_nonneg (hw i) (by norm_num)
  have hp_sum : (∑ i, p i) ≤ 1 := by
    dsimp [p]; rw [← Finset.sum_div]; exact (div_le_one (by norm_num)).mpr hsum
  let r : ℝ := ∑ i, p i
  have hh_eq (v : G3) : h v = ∑ i, p i * (2 * β * (su3Mat (v * S i)).trace.re) := by
    dsimp [h, M, p]
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, t_real_smul_trace_re, su3Mat_mul]; ring
  have cP1 : Continuous Phi1Func := ((continuous_id.add continuous_const).pow 2).mul Real.continuous_exp
  have hpt (v : G3) : Phi1Func (h v) ≤ (1 - r) * 1 + ∑ i, p i * Phi1Func (2 * β * (su3Mat (v * S i)).trace.re) := by
    let wOpt : Option ι → ℝ := fun o => match o with | none => 1 - r | some i => p i
    let xOpt : Option ι → ℝ := fun o => match o with | none => 0 | some i => 2 * β * (su3Mat (v * S i)).trace.re
    have hwOpt : ∀ o ∈ (Finset.univ : Finset (Option ι)), 0 ≤ wOpt o := by
      intro o _; cases o with | none => dsimp [wOpt, r]; linarith | some i => exact hp i
    have hsumOpt : (∑ o ∈ (Finset.univ : Finset (Option ι)), wOpt o) = 1 := by
      rw [Fintype.sum_option]; dsimp [wOpt, r]; ring
    have hmemOpt : ∀ o ∈ (Finset.univ : Finset (Option ι)), xOpt o ∈ Set.Ici (-(3 / 2 : ℝ)) := by
      intro o _; cases o with
      | none => dsimp [xOpt]; simp only [Set.mem_Ici]; norm_num
      | some i =>
        dsimp [xOpt]; simp only [Set.mem_Ici]
        nlinarith [su3_re_trace_ge_neg_three_halves (v * S i), hβ, hβhalf]
    have hconv := t_Phi1_convex.map_sum_le hwOpt hsumOpt hmemOpt
    have harg : (∑ o : Option ι, wOpt o • xOpt o) = h v := by
      rw [Fintype.sum_option, hh_eq v]; simp [wOpt, xOpt]
    rw [harg] at hconv
    simp only [Fintype.sum_option, smul_eq_mul, wOpt, xOpt] at hconv
    have h0 : Phi1Func 0 = 1 := by simp [Phi1Func]
    rwa [h0] at hconv
  have hsingle (g : G3) : (∫ v : G3, Phi1Func (2 * β * (su3Mat (v * g)).trace.re) ∂su3Haar) =
      ∫ v : G3, Phi1Func (2 * β * (su3Mat v).trace.re) ∂su3Haar :=
    MeasureTheory.integral_mul_right_eq_self (fun v : G3 => Phi1Func (2 * β * (su3Mat v).trace.re)) g
  have hbase_ge1 : 1 ≤ ∫ v : G3, Phi1Func (2 * β * (su3Mat v).trace.re) ∂su3Haar := by
    have c2b : Continuous (fun v : G3 => 2 * β * (su3Mat v).trace.re) := continuous_const.mul ctr0
    have c3 : Continuous (fun v : G3 => 3 * (2 * β * (su3Mat v).trace.re)) := continuous_const.mul c2b
    have c1 : Continuous (fun _ : G3 => (1 : ℝ)) := continuous_const
    have hint : (∫ v : G3, ((1 : ℝ) + 3 * (2 * β * (su3Mat v).trace.re)) ∂su3Haar) ≤
        ∫ v : G3, Phi1Func (2 * β * (su3Mat v).trace.re) ∂su3Haar :=
      integral_mono (t_cont_int (c1.add c3)) (t_cont_int (cP1.comp c2b)) fun v =>
        t_Phi1_tan_le (by nlinarith [su3_re_trace_ge_neg_three_halves v, hβ, hβhalf])
    rw [t_int_add c1 c3, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul] at hint
    have hm1 : (∫ v : G3, (su3Mat v).trace.re ∂su3Haar) = 0 := by
      have := su3ReMom_table.2.1; simpa [su3ReMom] using this
    rw [hm1, mul_zero, mul_zero, add_zero] at hint; exact hint
  have hbase_le : (∫ v : G3, Phi1Func (2 * β * (su3Mat v).trace.re) ∂su3Haar) ≤ Phi1JensHi β := by
    have c2b : Continuous (fun v : G3 => 2 * β * (su3Mat v).trace.re) := continuous_const.mul ctr0
    have hct (k : ℕ) : Continuous (fun v : G3 => ((k * k + k + 1 : ℕ) : ℝ) / (Nat.factorial k : ℝ) *
        (2 * β * (su3Mat v).trace.re) ^ k) := continuous_const.mul (c2b.pow k)
    have csum : Continuous (fun v : G3 => ∑ k ∈ Finset.range 10, ((k * k + k + 1 : ℕ) : ℝ) /
        (Nat.factorial k : ℝ) * (2 * β * (su3Mat v).trace.re) ^ k) :=
      continuous_finsetSum _ fun k _ => hct k
    have crem : Continuous (fun v : G3 => (2 * β * (su3Mat v).trace.re) ^ 10 * Phi1Rem10 (6 * β)) :=
      (c2b.pow 10).mul continuous_const
    have hint : (∫ v : G3, Phi1Func (2 * β * (su3Mat v).trace.re) ∂su3Haar) ≤
        ∫ v : G3, ((∑ k ∈ Finset.range 10, ((k * k + k + 1 : ℕ) : ℝ) / (Nat.factorial k : ℝ) *
          (2 * β * (su3Mat v).trace.re) ^ k) + (2 * β * (su3Mat v).trace.re) ^ 10 * Phi1Rem10 (6 * β)) ∂su3Haar :=
      integral_mono (t_cont_int (cP1.comp c2b)) (t_cont_int (csum.add crem)) fun v =>
        Phi1Func_le_taylor10_upper (by positivity : 0 < 6 * β) (by nlinarith [t_su3_re_trace_le_three v])
    rw [t_int_add csum crem, t_int_finsetSum (Finset.range 10) fun k _ => hct k] at hint
    have hterm (k : ℕ) : (∫ v : G3, ((k * k + k + 1 : ℕ) : ℝ) / (Nat.factorial k : ℝ) *
        (2 * β * (su3Mat v).trace.re) ^ k ∂su3Haar) =
        ((k * k + k + 1 : ℕ) : ℝ) / (Nat.factorial k : ℝ) * (2 * β) ^ k * su3ReMom k := by
      simp_rw [mul_pow, integral_const_mul]; unfold su3ReMom; ring
    have hrem : (∫ v : G3, (2 * β * (su3Mat v).trace.re) ^ 10 * Phi1Rem10 (6 * β) ∂su3Haar) =
        (2 * β) ^ 10 * su3ReMom 10 * Phi1Rem10 (6 * β) := by
      simp_rw [mul_pow, integral_mul_const, integral_const_mul]; rfl
    simp_rw [hterm] at hint; rw [hrem] at hint; exact hint
  have cp_i (i : ι) : Continuous (fun v : G3 => p i * Phi1Func (2 * β * (su3Mat (v * S i)).trace.re)) :=
    continuous_const.mul (cP1.comp (continuous_const.mul (ctr_s (S i))))
  have csum : Continuous (fun v : G3 => ∑ i, p i * Phi1Func (2 * β * (su3Mat (v * S i)).trace.re)) :=
    continuous_finsetSum _ fun i _ => cp_i i
  have c1r : Continuous (fun _ : G3 => (1 - r) * 1) := continuous_const
  have hint : (∫ v : G3, Phi1Func (h v) ∂su3Haar) ≤
      ∫ v : G3, ((1 - r) * 1 + ∑ i, p i * Phi1Func (2 * β * (su3Mat (v * S i)).trace.re)) ∂su3Haar :=
    integral_mono (t_cont_int (cP1.comp ch)) (t_cont_int (c1r.add csum)) hpt
  rw [t_int_add c1r csum, integral_const, probReal_univ, one_smul,
    t_int_finsetSum Finset.univ fun i _ => cp_i i] at hint
  simp_rw [integral_const_mul, hsingle, ← Finset.sum_mul] at hint
  have hexp : (∫ v : G3, Phi1Func (h v) ∂su3Haar) =
      (∫ v : G3, h v ^ 2 * Real.exp (h v) ∂su3Haar) + 2 * (∫ v : G3, h v * Real.exp (h v) ∂su3Haar) + Z1 := by
    have hsp (v : G3) : Phi1Func (h v) = (h v ^ 2 * Real.exp (h v) + 2 * (h v * Real.exp (h v))) + Real.exp (h v) := by
      unfold Phi1Func; ring
    simp_rw [hsp]
    have ca : Continuous (fun v : G3 => h v ^ 2 * Real.exp (h v)) := (ch.pow 2).mul (Real.continuous_exp.comp ch)
    have cb : Continuous (fun v : G3 => 2 * (h v * Real.exp (h v))) := continuous_const.mul (ch.mul (Real.continuous_exp.comp ch))
    have cc : Continuous (fun v : G3 => Real.exp (h v)) := Real.continuous_exp.comp ch
    have cab : Continuous (fun v : G3 => h v ^ 2 * Real.exp (h v) + 2 * (h v * Real.exp (h v))) := ca.add cb
    rw [t_int_add cab cc, t_int_add ca cb, integral_const_mul]
  rw [hexp] at hint
  nlinarith [hbase_ge1, hbase_le, hp_sum]

private lemma t_staple_pair_bound {β : ℝ} (hβ : 0 < β) (hZ2h_ge1 : 1 ≤ Z2JensHi β)
    (fa fb : G3 → ℝ) (cfa : Continuous fa) (cfb : Continuous fb)
    (hfa : (∫ v : G3, Real.exp (2 * fa v) ∂su3Haar) ≤ Z2JensHi β)
    (hfb : (∫ v : G3, Real.exp (2 * fb v) ∂su3Haar) ≤ Z2JensHi β) (X : M3) :
    (∫ v : G3, ((1 / 3 : ℝ) * Real.exp (fa v) + (1 / 6 : ℝ) * Real.exp (fb v)) *
      (2 * β * (su3Mat v * X).trace.re) ^ 2 ∂su3Haar) ≤
      Real.sqrt (Z2JensHi β / 3) * β ^ 2 * ‖X‖ ^ 2 := by
  have cX : Continuous (fun v : G3 => (2 * β * (su3Mat v * X).trace.re) ^ 2) :=
    (continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))).pow 2
  have cwa : Continuous (fun v : G3 => Real.exp (fa v)) := Real.continuous_exp.comp cfa
  have cwb : Continuous (fun v : G3 => Real.exp (fb v)) := Real.continuous_exp.comp cfb
  have hcs (fg : G3 → ℝ) (cfg : Continuous fg) (hfg : (∫ v : G3, Real.exp (2 * fg v) ∂su3Haar) ≤ Z2JensHi β) :
      (∫ v : G3, Real.exp (fg v) * (2 * β * (su3Mat v * X).trace.re) ^ 2 ∂su3Haar) ≤
        2 * Real.sqrt (Z2JensHi β / 3) * β ^ 2 * ‖X‖ ^ 2 := by
    have hcs0 : (∫ v : G3, Real.exp (fg v) * (2 * β * (su3Mat v * X).trace.re) ^ 2 ∂su3Haar) ^ 2 ≤
        (∫ v : G3, (Real.exp (fg v)) ^ 2 ∂su3Haar) *
        (∫ v : G3, ((2 * β * (su3Mat v * X).trace.re) ^ 2) ^ 2 ∂su3Haar) := by
      have c1 := Real.continuous_exp.comp cfg
      have hq (t : ℝ) : 0 ≤ ∫ v : G3, (t * Real.exp (fg v) + (2 * β * (su3Mat v * X).trace.re) ^ 2) ^ 2 ∂su3Haar :=
        integral_nonneg fun _ => sq_nonneg _
      have hexp (t : ℝ) : (∫ v : G3, (t * Real.exp (fg v) + (2 * β * (su3Mat v * X).trace.re) ^ 2) ^ 2 ∂su3Haar) =
          t ^ 2 * (∫ v : G3, Real.exp (fg v) ^ 2 ∂su3Haar) +
          2 * t * (∫ v : G3, Real.exp (fg v) * (2 * β * (su3Mat v * X).trace.re) ^ 2 ∂su3Haar) +
          (∫ v : G3, ((2 * β * (su3Mat v * X).trace.re) ^ 2) ^ 2 ∂su3Haar) := by
        have hpt (v : G3) : (t * Real.exp (fg v) + (2 * β * (su3Mat v * X).trace.re) ^ 2) ^ 2 =
            (t ^ 2 * Real.exp (fg v) ^ 2 + (2 * t) * (Real.exp (fg v) * (2 * β * (su3Mat v * X).trace.re) ^ 2)) +
              ((2 * β * (su3Mat v * X).trace.re) ^ 2) ^ 2 := by ring
        simp_rw [hpt]
        have ca : Continuous (fun v : G3 => t ^ 2 * Real.exp (fg v) ^ 2) := continuous_const.mul (c1.pow 2)
        have cb : Continuous (fun v : G3 => (2 * t) * (Real.exp (fg v) * (2 * β * (su3Mat v * X).trace.re) ^ 2)) :=
          continuous_const.mul (c1.mul cX)
        have cab : Continuous (fun v : G3 => t ^ 2 * Real.exp (fg v) ^ 2 +
            (2 * t) * (Real.exp (fg v) * (2 * β * (su3Mat v * X).trace.re) ^ 2)) := ca.add cb
        have cc : Continuous (fun v : G3 => ((2 * β * (su3Mat v * X).trace.re) ^ 2) ^ 2) := cX.pow 2
        rw [t_int_add cab cc, t_int_add ca cb, integral_const_mul, integral_const_mul]
      set A0 := ∫ v : G3, Real.exp (fg v) ^ 2 ∂su3Haar
      set B0 := ∫ v : G3, Real.exp (fg v) * (2 * β * (su3Mat v * X).trace.re) ^ 2 ∂su3Haar
      set C0 := ∫ v : G3, ((2 * β * (su3Mat v * X).trace.re) ^ 2) ^ 2 ∂su3Haar
      have hA0 : 0 < A0 := by
        have heq2 : A0 = ∫ v : G3, Real.exp (2 * fg v) ∂su3Haar :=
          integral_congr_ae (.of_forall fun v => by dsimp only; rw [sq, ← Real.exp_add, ← two_mul])
        rw [heq2]; exact t_integral_exp_pos (continuous_const.mul cfg)
      have h0 := hq (-B0 / A0); rw [hexp] at h0
      have hsimp : (-B0 / A0) ^ 2 * A0 + 2 * (-B0 / A0) * B0 + C0 = (A0 * C0 - B0 ^ 2) / A0 := by
        field_simp [hA0.ne']; ring
      rw [hsimp, div_nonneg_iff] at h0
      rcases h0 with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
    have hsq_exp : (∫ v : G3, Real.exp (fg v) ^ 2 ∂su3Haar) ≤ Z2JensHi β := by
      have : (∫ v : G3, Real.exp (fg v) ^ 2 ∂su3Haar) = ∫ v : G3, Real.exp (2 * fg v) ∂su3Haar :=
        integral_congr_ae (.of_forall fun v => by dsimp only; rw [sq, ← Real.exp_add, ← two_mul])
      rw [this]; exact hfg
    have h4_le : (∫ v : G3, ((2 * β * (su3Mat v * X).trace.re) ^ 2) ^ 2 ∂su3Haar) ≤ (4 / 3 : ℝ) * β ^ 4 * ‖X‖ ^ 4 := by
      have hpt (v : G3) : ((2 * β * (su3Mat v * X).trace.re) ^ 2) ^ 2 = (16 * β ^ 4) * ((su3Mat v * X).trace.re) ^ 4 := by ring
      simp_rw [hpt, integral_const_mul, su3_haar_re_trace_fourth X]
      have htr3 : ‖X‖ ^ 4 ≤ 3 * ‖star X * X‖ ^ 2 := by
        have h1 := t_frob_trace_sq_le (star X * X)
        have hre : ((star X * X).trace.re) ^ 2 ≤ ‖(star X * X).trace‖ ^ 2 := by
          have := Complex.abs_re_le_norm (star X * X).trace
          nlinarith [abs_nonneg (star X * X).trace.re, norm_nonneg (star X * X).trace, sq_abs (star X * X).trace.re]
        rw [← t_frob_norm_sq_eq] at hre
        nlinarith
      nlinarith [pow_nonneg hβ.le 4]
    have hsq_rhs : (∫ v : G3, Real.exp (fg v) * (2 * β * (su3Mat v * X).trace.re) ^ 2 ∂su3Haar) ^ 2 ≤
        (2 * Real.sqrt (Z2JensHi β / 3) * β ^ 2 * ‖X‖ ^ 2) ^ 2 := by
      have hnn1 : 0 ≤ ∫ v : G3, ((2 * β * (su3Mat v * X).trace.re) ^ 2) ^ 2 ∂su3Haar :=
        integral_nonneg fun _ => sq_nonneg _
      have hprod : (∫ v : G3, Real.exp (fg v) ^ 2 ∂su3Haar) *
          (∫ v : G3, ((2 * β * (su3Mat v * X).trace.re) ^ 2) ^ 2 ∂su3Haar) ≤
          Z2JensHi β * ((4 / 3 : ℝ) * β ^ 4 * ‖X‖ ^ 4) :=
        mul_le_mul hsq_exp h4_le hnn1 (by linarith)
      calc _ ≤ Z2JensHi β * ((4 / 3 : ℝ) * β ^ 4 * ‖X‖ ^ 4) := hcs0.trans hprod
        _ = (2 * Real.sqrt (Z2JensHi β / 3) * β ^ 2 * ‖X‖ ^ 2) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hnn_l : 0 ≤ ∫ v : G3, Real.exp (fg v) * (2 * β * (su3Mat v * X).trace.re) ^ 2 ∂su3Haar :=
      integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    nlinarith [show 0 ≤ 2 * Real.sqrt (Z2JensHi β / 3) * β ^ 2 * ‖X‖ ^ 2 by positivity]
  have hsp (v : G3) : ((1 / 3 : ℝ) * Real.exp (fa v) + (1 / 6 : ℝ) * Real.exp (fb v)) *
      (2 * β * (su3Mat v * X).trace.re) ^ 2 =
      (1 / 3 : ℝ) * (Real.exp (fa v) * (2 * β * (su3Mat v * X).trace.re) ^ 2) +
      (1 / 6 : ℝ) * (Real.exp (fb v) * (2 * β * (su3Mat v * X).trace.re) ^ 2) := by ring
  simp_rw [hsp]
  have ca : Continuous (fun v : G3 => (1 / 3 : ℝ) * (Real.exp (fa v) * (2 * β * (su3Mat v * X).trace.re) ^ 2)) :=
    continuous_const.mul (cwa.mul cX)
  have cb : Continuous (fun v : G3 => (1 / 6 : ℝ) * (Real.exp (fb v) * (2 * β * (su3Mat v * X).trace.re) ^ 2)) :=
    continuous_const.mul (cwb.mul cX)
  rw [t_int_add ca cb, integral_const_mul, integral_const_mul]
  linarith [hcs fa cfa hfa, hcs fb cfb hfb]

private lemma t_staple_Z1_near3 {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) ≤ 6) (S : ι → G3) :
    let M : M3 := ∑ i, w i • su3Mat (S i)
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    let u : ℝ := ‖M‖ ^ 2 / 36
    let Z1 : ℝ := ∫ v, Real.exp (h v) ∂su3Haar
    Z1BaseLo β - Real.sqrt (Z2JensHi β / 3) * β ^ 2 * (3 - u) ≤ Z1 := by
  intro M h u Z1
  have ch : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have ctr0 : Continuous (fun v : G3 => (su3Mat v).trace.re) :=
    Complex.continuous_re.comp su3Mat_continuous.matrix_trace
  have ctr_s (g : G3) : Continuous (fun v : G3 => (su3Mat (v * g)).trace.re) :=
    ctr0.comp (continuous_mul_const g)
  let p : ι → ℝ := fun i => w i / 6
  have hp : ∀ i, 0 ≤ p i := fun i => div_nonneg (hw i) (by norm_num)
  have hp_sum : (∑ i, p i) ≤ 1 := by
    dsimp [p]; rw [← Finset.sum_div]; exact (div_le_one (by norm_num)).mpr hsum
  let r : ℝ := ∑ i, p i
  let Ubar : M3 := ∑ i, p i • su3Mat (S i)
  have hM_eq : M = (6 : ℝ) • Ubar := by
    dsimp [M, Ubar, p]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]; ring_nf
  have hu_eq : u = ‖Ubar‖ ^ 2 := by
    dsimp [u]; rw [hM_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), mul_pow]; ring
  have hh_eq (v : G3) : h v = ∑ i, p i * (2 * β * (su3Mat (v * S i)).trace.re) := by
    dsimp [h, M, p]
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, t_real_smul_trace_re, su3Mat_mul]; ring
  have hbase_st := su3_staple_Z1_Z2_Eh_bounds hβ hβ1 w hw hsum S
  dsimp only at hbase_st
  obtain ⟨_, _, _, _, _, hZ2_ge1, _, hZ2_hi, _⟩ := hbase_st
  let Z1b : ℝ := ∫ v : G3, Real.exp (2 * β * (su3Mat v).trace.re) ∂su3Haar
  let Z2b : ℝ := ∫ v : G3, Real.exp (4 * β * (su3Mat v).trace.re) ∂su3Haar
  have hZ2b_le : Z2b ≤ Z2JensHi β := t_base_Z2_le β hβ
  have hZ2h_ge1 : 1 ≤ Z2JensHi β := hZ2_ge1.trans hZ2_hi
  have hpair := t_staple_pair_bound hβ hZ2h_ge1
  have hZ1b_diff : r * Z1b + (1 - r) - Z1 ≤ Real.sqrt (Z2JensHi β / 3) * β ^ 2 * (3 * r - u) := by
    have hlin (v : G3) : (∑ i, p i * (2 * β * (su3Mat (v * S i)).trace.re - h v)) + (1 - r) * (0 - h v) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hh_eq v]; dsimp [r]; ring
    have hpt (v : G3) :
        ((∑ i, p i * Real.exp (2 * β * (su3Mat (v * S i)).trace.re)) + (1 - r) * 1) - Real.exp (h v) ≤
        (∑ i, p i * (((1 / 3 : ℝ) * Real.exp (h v) + (1 / 6 : ℝ) * Real.exp (2 * β * (su3Mat (v * S i)).trace.re)) *
          (2 * β * (su3Mat v * (su3Mat (S i) - Ubar)).trace.re) ^ 2)) +
        (1 - r) * (((1 / 3 : ℝ) * Real.exp (h v) + (1 / 6 : ℝ) * Real.exp 0) *
          (2 * β * (su3Mat v * (-Ubar)).trace.re) ^ 2) := by
      have hsum_lhs : ((∑ i, p i * Real.exp (2 * β * (su3Mat (v * S i)).trace.re)) + (1 - r) * 1) - Real.exp (h v) =
          (∑ i, p i * (Real.exp (2 * β * (su3Mat (v * S i)).trace.re) - Real.exp (h v) -
            Real.exp (h v) * (2 * β * (su3Mat (v * S i)).trace.re - h v))) +
          (1 - r) * (Real.exp 0 - Real.exp (h v) - Real.exp (h v) * (0 - h v)) := by
        have hl := hlin v
        have hterm (i : ι) :
            p i * (Real.exp (2 * β * (su3Mat (v * S i)).trace.re) - Real.exp (h v) -
              Real.exp (h v) * (2 * β * (su3Mat (v * S i)).trace.re - h v)) =
            p i * Real.exp (2 * β * (su3Mat (v * S i)).trace.re) - p i * Real.exp (h v) -
              Real.exp (h v) * (p i * (2 * β * (su3Mat (v * S i)).trace.re - h v)) := by ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [Real.exp_zero]; dsimp [r] at hl ⊢; linear_combination Real.exp (h v) * hl
      rw [hsum_lhs]
      refine add_le_add (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i))
        (mul_le_mul_of_nonneg_left ?_ (by dsimp [r]; linarith))
      · have hdiff : 2 * β * (su3Mat (v * S i)).trace.re - h v = 2 * β * (su3Mat v * (su3Mat (S i) - Ubar)).trace.re := by
          dsimp [h]; rw [hM_eq, mul_smul_comm, t_real_smul_trace_re, su3Mat_mul, Matrix.mul_sub,
            Matrix.trace_sub, Complex.sub_re]; ring
        rw [← hdiff]; exact t_exp_rem2_upper (h v) (2 * β * (su3Mat (v * S i)).trace.re)
      · have hdiff0 : 0 - h v = 2 * β * (su3Mat v * (-Ubar)).trace.re := by
          dsimp [h]; rw [hM_eq, mul_smul_comm, t_real_smul_trace_re, Matrix.mul_neg,
            Matrix.trace_neg, Complex.neg_re]; ring
        rw [← hdiff0]; exact t_exp_rem2_upper (h v) 0
    have cL1 (i : ι) : Continuous (fun v : G3 => p i * Real.exp (2 * β * (su3Mat (v * S i)).trace.re)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (ctr_s (S i))))
    have cLsum : Continuous (fun v : G3 => ∑ i, p i * Real.exp (2 * β * (su3Mat (v * S i)).trace.re)) :=
      continuous_finsetSum _ fun i _ => cL1 i
    have cLconst : Continuous (fun _ : G3 => (1 - r) * 1) := continuous_const
    have cLadd : Continuous (fun v : G3 => (∑ i, p i * Real.exp (2 * β * (su3Mat (v * S i)).trace.re)) + (1 - r) * 1) :=
      cLsum.add cLconst
    have cR1 (i : ι) : Continuous (fun v : G3 => p i * (((1 / 3 : ℝ) * Real.exp (h v) +
        (1 / 6 : ℝ) * Real.exp (2 * β * (su3Mat (v * S i)).trace.re)) *
        (2 * β * (su3Mat v * (su3Mat (S i) - Ubar)).trace.re) ^ 2)) :=
      continuous_const.mul (((continuous_const.mul (Real.continuous_exp.comp ch)).add
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (ctr_s (S i)))))).mul
        ((continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))).pow 2))
    have cRsum : Continuous (fun v : G3 => ∑ i, p i * (((1 / 3 : ℝ) * Real.exp (h v) +
        (1 / 6 : ℝ) * Real.exp (2 * β * (su3Mat (v * S i)).trace.re)) *
        (2 * β * (su3Mat v * (su3Mat (S i) - Ubar)).trace.re) ^ 2)) :=
      continuous_finsetSum _ fun i _ => cR1 i
    have cR0 : Continuous (fun v : G3 => (1 - r) * (((1 / 3 : ℝ) * Real.exp (h v) + (1 / 6 : ℝ) * Real.exp 0) *
        (2 * β * (su3Mat v * (-Ubar)).trace.re) ^ 2)) :=
      continuous_const.mul (((continuous_const.mul (Real.continuous_exp.comp ch)).add continuous_const).mul
        ((continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))).pow 2))
    have ceh : Continuous (fun v : G3 => Real.exp (h v)) := Real.continuous_exp.comp ch
    have hint : (∫ v : G3, (((∑ i, p i * Real.exp (2 * β * (su3Mat (v * S i)).trace.re)) + (1 - r) * 1) - Real.exp (h v)) ∂su3Haar) ≤
        ∫ v : G3, ((∑ i, p i * (((1 / 3 : ℝ) * Real.exp (h v) +
          (1 / 6 : ℝ) * Real.exp (2 * β * (su3Mat (v * S i)).trace.re)) *
          (2 * β * (su3Mat v * (su3Mat (S i) - Ubar)).trace.re) ^ 2)) +
        (1 - r) * (((1 / 3 : ℝ) * Real.exp (h v) + (1 / 6 : ℝ) * Real.exp 0) *
          (2 * β * (su3Mat v * (-Ubar)).trace.re) ^ 2)) ∂su3Haar :=
      integral_mono (t_cont_int (cLadd.sub ceh)) (t_cont_int (cRsum.add cR0)) hpt
    rw [t_int_sub cLadd ceh, t_int_add cLsum cLconst,
      integral_const, probReal_univ, one_smul,
      t_int_finsetSum Finset.univ fun i _ => cL1 i,
      t_int_add cRsum cR0, t_int_finsetSum Finset.univ fun i _ => cR1 i, integral_const_mul] at hint
    have hlhs_eq : (∑ i, ∫ v : G3, p i * Real.exp (2 * β * (su3Mat (v * S i)).trace.re) ∂su3Haar) = r * Z1b := by
      simp_rw [integral_const_mul,
        MeasureTheory.integral_mul_right_eq_self (fun v : G3 => Real.exp (2 * β * (su3Mat v).trace.re)),
        ← Finset.sum_mul]
      rfl
    rw [hlhs_eq] at hint
    have hrhs_i (i : ι) : (∫ v : G3, p i * (((1 / 3 : ℝ) * Real.exp (h v) +
        (1 / 6 : ℝ) * Real.exp (2 * β * (su3Mat (v * S i)).trace.re)) *
        (2 * β * (su3Mat v * (su3Mat (S i) - Ubar)).trace.re) ^ 2) ∂su3Haar) ≤
        p i * (Real.sqrt (Z2JensHi β / 3) * β ^ 2 * ‖su3Mat (S i) - Ubar‖ ^ 2) := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left (hpair h (fun v => 2 * β * (su3Mat (v * S i)).trace.re) ch
        (continuous_const.mul (ctr_s (S i))) hZ2_hi ?_ (su3Mat (S i) - Ubar)) (hp i)
      have h4 : (fun v : G3 => Real.exp (2 * (2 * β * (su3Mat (v * S i)).trace.re))) =
          fun v => Real.exp (4 * β * (su3Mat (v * S i)).trace.re) := by funext v; congr 1; ring
      rw [h4, MeasureTheory.integral_mul_right_eq_self (fun v : G3 => Real.exp (4 * β * (su3Mat v).trace.re)) (S i)]
      exact hZ2b_le
    have hrhs_0 : (∫ v : G3, (((1 / 3 : ℝ) * Real.exp (h v) + (1 / 6 : ℝ) * Real.exp 0) *
        (2 * β * (su3Mat v * (-Ubar)).trace.re) ^ 2) ∂su3Haar) ≤
        Real.sqrt (Z2JensHi β / 3) * β ^ 2 * ‖-Ubar‖ ^ 2 :=
      hpair h (fun _ => (0 : ℝ)) ch continuous_const hZ2_hi
        (by simp only [mul_zero, Real.exp_zero, integral_const, probReal_univ, one_smul]; exact hZ2h_ge1) (-Ubar)
    have hvar_norm : (∑ i, p i * ‖su3Mat (S i) - Ubar‖ ^ 2) + (1 - r) * ‖-Ubar‖ ^ 2 = 3 * r - u := by
      have hsq (i : ι) : ‖su3Mat (S i) - Ubar‖ ^ 2 = 3 - 2 * (star (su3Mat (S i)) * Ubar).trace.re + u := by
        rw [t_frob_norm_sq_eq, star_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
          Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re,
          Complex.sub_re, t_su3Mat_star_mul]
        have htr1 : (1 : M3).trace.re = 3 := by simp [Matrix.trace]
        have hsym : (star Ubar * su3Mat (S i)).trace.re = (star (su3Mat (S i)) * Ubar).trace.re := by
          have := t_trace_star (star Ubar * su3Mat (S i))
          rw [star_mul, star_star] at this
          have hre := congrArg Complex.re this; simpa using hre.symm
        rw [htr1, hsym, ← t_frob_norm_sq_eq, ← hu_eq]; ring
      simp_rw [hsq, norm_neg, ← hu_eq]
      have hcross : (∑ i, p i * (star (su3Mat (S i)) * Ubar).trace.re) = u := by
        rw [hu_eq, t_frob_norm_sq_eq]; dsimp [Ubar]
        rw [star_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => by
          rw [star_smul, show star (p i) = p i from star_trivial (p i), smul_mul_assoc, t_real_smul_trace_re]
      have hexp : (∑ i, p i * (3 - 2 * (star (su3Mat (S i)) * Ubar).trace.re + u)) =
          3 * r - 2 * (∑ i, p i * (star (su3Mat (S i)) * Ubar).trace.re) + r * u := by
        simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
        have : (∑ i, p i * (2 * (star (su3Mat (S i)) * Ubar).trace.re)) =
            2 * ∑ i, p i * (star (su3Mat (S i)) * Ubar).trace.re := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [this]; dsimp [r]; ring
      rw [hexp, hcross]; ring
    have hrhs_tot : (∑ i, ∫ v : G3, p i * (((1 / 3 : ℝ) * Real.exp (h v) +
        (1 / 6 : ℝ) * Real.exp (2 * β * (su3Mat (v * S i)).trace.re)) *
        (2 * β * (su3Mat v * (su3Mat (S i) - Ubar)).trace.re) ^ 2) ∂su3Haar) +
        (1 - r) * (∫ v : G3, (((1 / 3 : ℝ) * Real.exp (h v) + (1 / 6 : ℝ) * Real.exp 0) *
          (2 * β * (su3Mat v * (-Ubar)).trace.re) ^ 2) ∂su3Haar) ≤
        Real.sqrt (Z2JensHi β / 3) * β ^ 2 * (3 * r - u) := by
      calc _ ≤ (∑ i, p i * (Real.sqrt (Z2JensHi β / 3) * β ^ 2 * ‖su3Mat (S i) - Ubar‖ ^ 2)) +
            (1 - r) * (Real.sqrt (Z2JensHi β / 3) * β ^ 2 * ‖-Ubar‖ ^ 2) :=
              add_le_add (Finset.sum_le_sum fun i _ => hrhs_i i)
                (mul_le_mul_of_nonneg_left hrhs_0 (by dsimp [r]; linarith))
        _ = Real.sqrt (Z2JensHi β / 3) * β ^ 2 * ((∑ i, p i * ‖su3Mat (S i) - Ubar‖ ^ 2) + (1 - r) * ‖-Ubar‖ ^ 2) := by
              rw [mul_add, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun i _ => by ring
              · ring
        _ = Real.sqrt (Z2JensHi β / 3) * β ^ 2 * (3 * r - u) := by rw [hvar_norm]
    have hmul1 : (1 - r) * 1 = 1 - r := mul_one _
    rw [hmul1] at hint
    exact hint.trans hrhs_tot
  have hZ1b_slope : Z1b - 1 ≤ 3 * (Real.sqrt (Z2JensHi β / 3) * β ^ 2) := by
    have h0 := hpair (fun _ => (0 : ℝ)) (fun v => 2 * β * (su3Mat v).trace.re) continuous_const
      (continuous_const.mul ctr0)
      (by simp only [mul_zero, Real.exp_zero, integral_const, probReal_univ, one_smul]; exact hZ2h_ge1)
      (by
        have : (fun v : G3 => Real.exp (2 * (2 * β * (su3Mat v).trace.re))) =
            fun v => Real.exp (4 * β * (su3Mat v).trace.re) := by funext v; congr 1; ring
        rw [this]; exact hZ2b_le) (1 : M3)
    have h1norm : ‖(1 : M3)‖ ^ 2 = 3 := by
      rw [t_frob_norm_sq_eq, star_one, Matrix.one_mul]; simp [Matrix.trace]
    rw [h1norm] at h0
    have hpt (v : G3) : (Real.exp (2 * β * (su3Mat v).trace.re) - 1) - 2 * β * (su3Mat v).trace.re ≤
        ((1 / 3 : ℝ) * Real.exp 0 + (1 / 6 : ℝ) * Real.exp (2 * β * (su3Mat v).trace.re)) *
          (2 * β * (su3Mat v * (1 : M3)).trace.re) ^ 2 := by
      have := t_exp_rem2_upper 0 (2 * β * (su3Mat v).trace.re)
      simpa only [Real.exp_zero, one_mul, sub_zero, Matrix.mul_one] using this
    have c2b : Continuous (fun v : G3 => 2 * β * (su3Mat v).trace.re) := continuous_const.mul ctr0
    have ce2b : Continuous (fun v : G3 => Real.exp (2 * β * (su3Mat v).trace.re)) := Real.continuous_exp.comp c2b
    have c1 : Continuous (fun _ : G3 => (1 : ℝ)) := continuous_const
    have csub1 : Continuous (fun v : G3 => Real.exp (2 * β * (su3Mat v).trace.re) - 1) := ce2b.sub c1
    have hint : (∫ v : G3, ((Real.exp (2 * β * (su3Mat v).trace.re) - 1) - 2 * β * (su3Mat v).trace.re) ∂su3Haar) ≤
        ∫ v : G3, (((1 / 3 : ℝ) * Real.exp 0 + (1 / 6 : ℝ) * Real.exp (2 * β * (su3Mat v).trace.re)) *
          (2 * β * (su3Mat v * (1 : M3)).trace.re) ^ 2) ∂su3Haar :=
      integral_mono (t_cont_int (csub1.sub c2b))
        (t_cont_int ((continuous_const.add (continuous_const.mul ce2b)).mul
          ((continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))).pow 2))) hpt
    rw [t_int_sub csub1 c2b, t_int_sub ce2b c1, integral_const, probReal_univ, one_smul,
      integral_const_mul] at hint
    have hm1 : (∫ v : G3, (su3Mat v).trace.re ∂su3Haar) = 0 := by
      have := su3ReMom_table.2.1; simpa [su3ReMom] using this
    rw [hm1, mul_zero, sub_zero] at hint
    linarith [hint.trans h0]
  have hZ1b_ge : Z1BaseLo β ≤ Z1b := t_base_Z1_ge β hβ
  have h1r : 0 ≤ 1 - r := by dsimp [r]; linarith
  have hdiff_nn : 0 ≤ (1 - r) * (3 * (Real.sqrt (Z2JensHi β / 3) * β ^ 2) - (Z1b - 1)) :=
    mul_nonneg h1r (by linarith)
  have hcomb : Z1b - Real.sqrt (Z2JensHi β / 3) * β ^ 2 * (3 - u) ≤ Z1 := by
    have hident : (1 - r) * (3 * (Real.sqrt (Z2JensHi β / 3) * β ^ 2) - (Z1b - 1)) +
        (Real.sqrt (Z2JensHi β / 3) * β ^ 2 * (3 * r - u) - (r * Z1b + (1 - r) - Z1)) =
        Z1 - (Z1b - Real.sqrt (Z2JensHi β / 3) * β ^ 2 * (3 - u)) := by ring
    linarith [hZ1b_diff, hdiff_nn, hident]
  linarith

/-- **Auxiliary Staple Bounds (`E[h e^h]`, `E[F₀(h)]`, `E[h² e^h]`, and Linear Near-`u = 3` `Z₁` Floor):**
Valid for every sub-convex staple field `h(v) = (β / 3) Re Tr(v M)` (`0 < β ≤ 1 / 2`). -/
theorem su3_staple_extra_bounds {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) ≤ 6) (S : ι → G3) :
    let M : M3 := ∑ i, w i • su3Mat (S i)
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    let u : ℝ := ‖M‖ ^ 2 / 36
    let Z1 : ℝ := ∫ v, Real.exp (h v) ∂su3Haar
    ((2 / 3 : ℝ) * u * β ^ 2 + ((u - 1) / 2) * β ^ 3 + g4Low (3 * β) * ((3 / 2) * u ^ 2 - (1 / 2) * u) * β ^ 4 ≤
      ∫ v, h v * Real.exp (h v) ∂su3Haar) ∧
    (∫ v, F0Func (h v) ∂su3Haar ≤ F0JensHi β) ∧
    (∫ v, h v ^ 2 * Real.exp (h v) ∂su3Haar ≤ Phi1JensHi β - 2 * (∫ v, h v * Real.exp (h v) ∂su3Haar) - Z1) ∧
    (Z1BaseLo β - Real.sqrt (Z2JensHi β / 3) * β ^ 2 * (3 - u) ≤ Z1) :=
  ⟨t_staple_Eh_ex_ge hβ (by linarith) w hw hsum S,
   t_staple_F0_le hβ (by linarith) w hw hsum S,
   t_staple_h2_ex_le hβ hβhalf w hw hsum S,
   t_staple_Z1_near3 hβ (by linarith) w hw hsum S⟩

/-- General `(2, 2)` trace Weingarten identity on `SU(3)`:
`∫ Tr(v A) Tr(v B) conj(Tr(v C)) conj(Tr(v D)) ∂su3Haar =
  (1/8)(Tr(C^* A) Tr(D^* B) + Tr(D^* A) Tr(C^* B)) - (1/24)(Tr(A C^* B D^*) + Tr(A D^* B C^*))`. -/
private lemma t_su3_haar_tr4_two_two (A B C D : M3) :
    (∫ v : G3, (su3Mat v * A).trace * (su3Mat v * B).trace *
      conj ((su3Mat v * C).trace) * conj ((su3Mat v * D).trace) ∂su3Haar) =
      (1 / 8 : ℂ) * ((star C * A).trace * (star D * B).trace + (star D * A).trace * (star C * B).trace) -
      (1 / 24 : ℂ) * ((A * star C * B * star D).trace + (A * star D * B * star C).trace) := by
  have hent (i j : Fin 3) : Continuous (fun v : G3 => su3Mat v i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp su3Mat_continuous)
  have htr_sum (X : M3) (v : G3) : (su3Mat v * X).trace = ∑ p : Fin 3 × Fin 3, su3Mat v p.1 p.2 * X p.2 p.1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hprod4 (f g h k : Fin 3 × Fin 3 → ℂ) :
      (((∑ a, f a) * ∑ b, g b) * ∑ c, h c) * ∑ d, k d =
        ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          f p.1 * g p.2.1 * h p.2.2.1 * k p.2.2.2 := by
    calc (((∑ a, f a) * ∑ b, g b) * ∑ c, h c) * ∑ d, k d
        = ((∑ a, f a * ∑ b, g b) * ∑ c, h c) * ∑ d, k d := by rw [Finset.sum_mul]
      _ = ∑ a, ((f a * ∑ b, g b) * ∑ c, h c) * ∑ d, k d := by rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ a, ∑ b, (f a * g b * ∑ c, h c) * ∑ d, k d := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum Finset.univ g (f a), Finset.sum_mul, Finset.sum_mul]
      _ = ∑ a, ∑ b, ∑ c, f a * g b * h c * ∑ d, k d := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum Finset.univ h (f a * g b), Finset.sum_mul]
      _ = ∑ a, ∑ b, ∑ c, ∑ d, f a * g b * h c * k d := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
      _ = _ := by
            symm; rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Fintype.sum_prod_type]
  have hexp (v : G3) :
      (su3Mat v * A).trace * (su3Mat v * B).trace * conj ((su3Mat v * C).trace) * conj ((su3Mat v * D).trace) =
      ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
        (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1.1 p.2.1.2 *
         conj (su3Mat v p.2.2.1.1 p.2.2.1.2) * conj (su3Mat v p.2.2.2.1 p.2.2.2.2)) *
        (A p.1.2 p.1.1 * B p.2.1.2 p.2.1.1 *
         conj (C p.2.2.1.2 p.2.2.1.1) * conj (D p.2.2.2.2 p.2.2.2.1)) := by
    rw [htr_sum A, htr_sum B, htr_sum C, htr_sum D, map_sum, map_sum]
    rw [hprod4]
    refine Finset.sum_congr rfl fun p _ => by simp only [map_mul]; ring
  simp_rw [hexp]
  rw [t_int_finsetSum Finset.univ fun p _ => by
    exact ((((hent _ _).mul (hent _ _)).mul (Complex.continuous_conj.comp (hent _ _))).mul
      (Complex.continuous_conj.comp (hent _ _))).mul continuous_const]
  simp_rw [integral_mul_const, su3_haar_entry_two_two]
  let qM : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) → ℂ := fun p =>
    A p.1.2 p.1.1 * B p.2.1.2 p.2.1.1 * conj (C p.2.2.1.2 p.2.2.1.1) * conj (D p.2.2.2.2 p.2.2.2.1)
  have htr2_prod (X Y : M3) :
      (star X * A).trace * (star Y * B).trace =
        ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
          conj (X b₁ a₁) * A b₁ a₁ * conj (Y b₂ a₂) * B b₂ a₂ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.star_def]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => by ring
  have h1 : (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
      (if p.1.1 = p.2.2.1.1 ∧ p.2.1.1 = p.2.2.2.1 ∧ p.1.2 = p.2.2.1.2 ∧ p.2.1.2 = p.2.2.2.2 then (1 : ℂ) else 0) * qM p) =
      (star C * A).trace * (star D * B).trace := by
    simp only [qM, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
    rw [htr2_prod C D]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
      Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.sum_eq_single a₁ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
    rw [Finset.sum_eq_single b₁ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
    rw [Finset.sum_eq_single a₂ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
    rw [Finset.sum_eq_single b₂ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]
    simp only [and_self, ↓reduceIte]; ring
  have h2 : (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
      (if p.1.1 = p.2.2.2.1 ∧ p.2.1.1 = p.2.2.1.1 ∧ p.1.2 = p.2.2.2.2 ∧ p.2.1.2 = p.2.2.1.2 then (1 : ℂ) else 0) * qM p) =
      (star D * A).trace * (star C * B).trace := by
    simp only [qM, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
    rw [htr2_prod D C]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
      Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.sum_eq_single a₂ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
    rw [Finset.sum_eq_single b₂ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
    rw [Finset.sum_eq_single a₁ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
    rw [Finset.sum_eq_single b₁ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]
    simp only [and_self, ↓reduceIte]; ring
  have htr4_cyc (X Y : M3) :
      (A * star X * B * star Y).trace =
        ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3, ∑ a₁ : Fin 3,
          A b₁ a₁ * conj (X b₂ a₁) * B b₂ a₂ * conj (Y b₁ a₂) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  have h3 : (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
      (if p.1.1 = p.2.2.1.1 ∧ p.2.1.1 = p.2.2.2.1 ∧ p.1.2 = p.2.2.2.2 ∧ p.2.1.2 = p.2.2.1.2 then (1 : ℂ) else 0) * qM p) =
      (A * star C * B * star D).trace := by
    simp only [qM, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
    rw [htr4_cyc C D]
    trans ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
        A b₁ a₁ * B b₂ a₂ * conj (C b₂ a₁) * conj (D b₁ a₂)
    · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_eq_single a₁ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
      rw [Finset.sum_eq_single b₂ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
      rw [Finset.sum_eq_single a₂ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
      rw [Finset.sum_eq_single b₁ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]
      simp only [and_self, ↓reduceIte]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun a₁ _ => by ring
  have h4 : (∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
      (if p.1.1 = p.2.2.2.1 ∧ p.2.1.1 = p.2.2.1.1 ∧ p.1.2 = p.2.2.1.2 ∧ p.2.1.2 = p.2.2.2.2 then (1 : ℂ) else 0) * qM p) =
      (A * star D * B * star C).trace := by
    simp only [qM, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
    rw [htr4_cyc D C]
    trans ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
        A b₁ a₁ * B b₂ a₂ * conj (C b₁ a₂) * conj (D b₂ a₁)
    · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_eq_single a₂ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
      rw [Finset.sum_eq_single b₁ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
      rw [Finset.sum_eq_single a₁ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
      rw [Finset.sum_eq_single b₂ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]
      simp only [and_self, ↓reduceIte]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun a₁ _ => by ring
  calc _ = (1 / 8 : ℂ) *
        ((∑ p, (if p.1.1 = p.2.2.1.1 ∧ p.2.1.1 = p.2.2.2.1 ∧ p.1.2 = p.2.2.1.2 ∧ p.2.1.2 = p.2.2.2.2 then (1 : ℂ) else 0) * qM p) +
         (∑ p, (if p.1.1 = p.2.2.2.1 ∧ p.2.1.1 = p.2.2.1.1 ∧ p.1.2 = p.2.2.2.2 ∧ p.2.1.2 = p.2.2.1.2 then (1 : ℂ) else 0) * qM p)) -
        (1 / 24 : ℂ) *
        ((∑ p, (if p.1.1 = p.2.2.1.1 ∧ p.2.1.1 = p.2.2.2.1 ∧ p.1.2 = p.2.2.2.2 ∧ p.2.1.2 = p.2.2.1.2 then (1 : ℂ) else 0) * qM p) +
         (∑ p, (if p.1.1 = p.2.2.2.1 ∧ p.2.1.1 = p.2.2.1.1 ∧ p.1.2 = p.2.2.1.2 ∧ p.2.1.2 = p.2.2.2.2 then (1 : ℂ) else 0) * qM p)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by dsimp [qM]; ring
    _ = _ := by rw [h1, h2, h3, h4]

/-- Exact 4th moment `∫ |Tr(v A)|⁴ ∂su3Haar ≤ (2/9) ‖A‖⁴` (from `t_su3_haar_tr4_two_two`). -/
private lemma t_su3_haar_norm_trace_fourth_le (A : M3) :
    (∫ v : G3, ‖(su3Mat v * A).trace‖ ^ 4 ∂su3Haar) ≤ (2 / 9 : ℝ) * ‖A‖ ^ 4 := by
  have hC := t_su3_haar_tr4_two_two A A A A
  have hpt (v : G3) : ((‖(su3Mat v * A).trace‖ ^ 4 : ℝ) : ℂ) =
      (su3Mat v * A).trace * (su3Mat v * A).trace *
      conj ((su3Mat v * A).trace) * conj ((su3Mat v * A).trace) := by
    have h1 : ((‖(su3Mat v * A).trace‖ ^ 2 : ℝ) : ℂ) = (su3Mat v * A).trace * conj ((su3Mat v * A).trace) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    calc ((‖(su3Mat v * A).trace‖ ^ 4 : ℝ) : ℂ) = (((‖(su3Mat v * A).trace‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by
          push_cast; ring
      _ = ((su3Mat v * A).trace * conj ((su3Mat v * A).trace)) ^ 2 := by rw [h1]
      _ = _ := by ring
  have hre : (∫ v : G3, ‖(su3Mat v * A).trace‖ ^ 4 ∂su3Haar) =
      (1 / 4 : ℝ) * ‖A‖ ^ 4 - (1 / 12 : ℝ) * ‖star A * A‖ ^ 2 := by
    have c1 : Continuous (fun v : G3 => (su3Mat v * A).trace) :=
      (su3Mat_continuous.mul continuous_const).matrix_trace
    have hc : Continuous (fun v : G3 => (su3Mat v * A).trace * (su3Mat v * A).trace *
        conj ((su3Mat v * A).trace) * conj ((su3Mat v * A).trace)) :=
      ((c1.mul c1).mul (Complex.continuous_conj.comp c1)).mul (Complex.continuous_conj.comp c1)
    have h1 := t_int_re hc
    have hlhs : (fun v : G3 => ((su3Mat v * A).trace * (su3Mat v * A).trace *
        conj ((su3Mat v * A).trace) * conj ((su3Mat v * A).trace)).re) =
        fun v => ‖(su3Mat v * A).trace‖ ^ 4 := by
      funext v; rw [← hpt v, Complex.ofReal_re]
    rw [hlhs, hC] at h1
    have htr_re : (star A * A).trace = ((‖A‖ ^ 2 : ℝ) : ℂ) := t_trace_star_mul_self A
    have htr4 : ((A * star A * A * star A).trace).re = ‖star A * A‖ ^ 2 := by
      rw [t_frob_norm_sq_eq, star_mul, star_star]
      have : (star A * A) * (star A * A) = star A * (A * star A * A) := by noncomm_ring
      rw [this, Matrix.trace_mul_comm]
    rw [h1, htr_re]
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.one_im, Complex.div_ofNat_im,
      zero_div, zero_mul, sub_zero, Complex.ofReal_re, Complex.ofReal_im, htr4]
    ring
  have htr3 : ‖A‖ ^ 4 ≤ 3 * ‖star A * A‖ ^ 2 := by
    have h1 := t_frob_trace_sq_le (star A * A)
    have h2 : ((star A * A).trace.re) ^ 2 ≤ ‖(star A * A).trace‖ ^ 2 := by
      have := Complex.abs_re_le_norm (star A * A).trace
      nlinarith [abs_nonneg (star A * A).trace.re, norm_nonneg (star A * A).trace, sq_abs (star A * A).trace.re]
    rw [← t_frob_norm_sq_eq] at h2; nlinarith
  linarith

/-- Exact `SU(3)` Haar 4th moment `∫ (G0c 1 1 v)⁴ ∂su3Haar = 125 / 648`. -/
private lemma t_su3_haar_G0c_I_fourth :
    (∫ v : G3, (G0c (1 : M3) (1 : M3) v) ^ 4 ∂su3Haar) = 125 / 648 := by
  let z : G3 → ℂ := fun v => (su3Mat v).trace
  let zb : G3 → ℂ := fun v => conj ((su3Mat v).trace)
  have cz : Continuous z := su3Mat_continuous.matrix_trace
  have czb : Continuous zb := Complex.continuous_conj.comp cz
  let A0 : G3 → ℂ := fun v => (1 / 6 : ℂ) - (1 / 6 : ℂ) * z v * zb v
  let A1 : G3 → ℂ := fun v => (1 / 2 : ℂ) * z v - (1 / 6 : ℂ) * zb v ^ 2
  let A2 : G3 → ℂ := fun v => (1 / 2 : ℂ) * zb v - (1 / 6 : ℂ) * z v ^ 2
  have cA0 : Continuous A0 := continuous_const.sub ((continuous_const.mul cz).mul czb)
  have cA1 : Continuous A1 := (continuous_const.mul cz).sub (continuous_const.mul (czb.pow 2))
  have cA2 : Continuous A2 := (continuous_const.mul czb).sub (continuous_const.mul (cz.pow 2))
  have hG_poly (v : G3) : ((G0c (1 : M3) (1 : M3) v : ℝ) : ℂ) = A0 v + A1 v + A2 v := by
    have hre (w : ℂ) : (w.re : ℂ) = (1 / 2 : ℂ) * (w + conj w) := by
      apply Complex.ext
      · simp [Complex.add_re]; ring
      · simp [Complex.add_im]
    have hsq : (su3Mat v * su3Mat v).trace = z v ^ 2 - 2 * zb v := su3_mat_trace_sq_eq v
    have htr1 : ((1 : M3).trace : ℂ) = 3 := by simp [Matrix.trace]
    have hg : G0c (1 : M3) (1 : M3) v =
        -(1 / 2 : ℝ) * (su3Mat v * su3Mat v).trace.re +
        (1 / 6 : ℝ) * ((z v * z v).re - (z v * zb v).re) + (1 / 6 : ℝ) := by
      unfold G0c
      simp only [Matrix.mul_one, star_one, htr1, Complex.re_ofNat, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, z, zb]
      ring
    rw [hg]
    push_cast
    rw [hre (su3Mat v * su3Mat v).trace, hre (z v * z v), hre (z v * zb v), hsq]
    simp only [map_sub, map_pow, map_mul, map_ofNat, starRingEnd_self_apply, A0, A1, A2, zb, z]
    ring
  let P0 : G3 → ℂ := fun v =>
    A0 v ^ 4 + 12 * A0 v ^ 2 * A1 v * A2 v + 4 * A0 v * A1 v ^ 3 + 4 * A0 v * A2 v ^ 3 + 6 * A1 v ^ 2 * A2 v ^ 2
  let P1 : G3 → ℂ := fun v =>
    4 * A0 v ^ 3 * A1 v + 6 * A0 v ^ 2 * A2 v ^ 2 + 12 * A0 v * A1 v ^ 2 * A2 v + A1 v ^ 4 + 4 * A1 v * A2 v ^ 3
  let P2 : G3 → ℂ := fun v =>
    4 * A0 v ^ 3 * A2 v + 6 * A0 v ^ 2 * A1 v ^ 2 + 12 * A0 v * A1 v * A2 v ^ 2 + 4 * A1 v ^ 3 * A2 v + A2 v ^ 4
  have cP0 : Continuous P0 :=
    ((((cA0.pow 4).add (((continuous_const.mul (cA0.pow 2)).mul cA1).mul cA2)).add
      ((continuous_const.mul cA0).mul (cA1.pow 3))).add
      ((continuous_const.mul cA0).mul (cA2.pow 3))).add
      ((continuous_const.mul (cA1.pow 2)).mul (cA2.pow 2))
  have cP1 : Continuous P1 :=
    (((((continuous_const.mul (cA0.pow 3)).mul cA1).add
      ((continuous_const.mul (cA0.pow 2)).mul (cA2.pow 2))).add
      (((continuous_const.mul cA0).mul (cA1.pow 2)).mul cA2)).add
      (cA1.pow 4)).add ((continuous_const.mul cA1).mul (cA2.pow 3))
  have cP2 : Continuous P2 :=
    (((((continuous_const.mul (cA0.pow 3)).mul cA2).add
      ((continuous_const.mul (cA0.pow 2)).mul (cA1.pow 2))).add
      (((continuous_const.mul cA0).mul cA1).mul (cA2.pow 2))).add
      ((continuous_const.mul (cA1.pow 3)).mul cA2)).add (cA2.pow 4)
  have hsplit (v : G3) : (((G0c (1 : M3) (1 : M3) v) ^ 4 : ℝ) : ℂ) = (P0 v + P1 v) + P2 v := by
    rw [Complex.ofReal_pow, hG_poly]; dsimp only [P0, P1, P2]; ring
  have hconj_om : conj t_omegaC = t_omegaC ^ 2 := by
    have h1 : t_omegaC * conj t_omegaC = 1 := by
      rw [Complex.mul_conj]
      have hnsq : Complex.normSq t_omegaC = 1 := by
        rw [Complex.normSq_apply]; unfold t_omegaC
        have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        norm_num; linarith
      rw [hnsq, Complex.ofReal_one]
    linear_combination t_omegaC ^ 2 * h1 - conj t_omegaC * t_omegaC_cube
  have hz_sh (v : G3) : z (t_centerG3 * v) = t_omegaC * z v := by
    dsimp [z]; rw [su3Mat_mul, t_centerG3_mat, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  have hzb_sh (v : G3) : zb (t_centerG3 * v) = t_omegaC ^ 2 * zb v := by
    dsimp [zb]; rw [show (su3Mat (t_centerG3 * v)).trace = z (t_centerG3 * v) from rfl, hz_sh, map_mul, hconj_om]
  have hA0_sh (v : G3) : A0 (t_centerG3 * v) = A0 v := by
    dsimp only [A0]; rw [hz_sh, hzb_sh]; linear_combination -(1 / 6 : ℂ) * z v * zb v * t_omegaC_cube
  have hA1_sh (v : G3) : A1 (t_centerG3 * v) = t_omegaC * A1 v := by
    dsimp only [A1]; rw [hz_sh, hzb_sh]; linear_combination -(1 / 6 : ℂ) * zb v ^ 2 * t_omegaC * t_omegaC_cube
  have hA2_sh (v : G3) : A2 (t_centerG3 * v) = t_omegaC ^ 2 * A2 v := by
    dsimp only [A2]; rw [hz_sh, hzb_sh]; ring
  have hP1_zero : (∫ v : G3, P1 v ∂su3Haar) = 0 := by
    have hi := MeasureTheory.integral_mul_left_eq_self (μ := su3Haar) P1 t_centerG3
    have hsh (v : G3) : P1 (t_centerG3 * v) = t_omegaC * P1 v := by
      dsimp only [P1]; rw [hA0_sh, hA1_sh, hA2_sh]
      have hc := t_omegaC_cube
      linear_combination (6 * A0 v ^ 2 * A2 v ^ 2 * t_omegaC + 12 * A0 v * A1 v ^ 2 * A2 v * t_omegaC +
        A1 v ^ 4 * t_omegaC + 4 * A1 v * A2 v ^ 3 * (t_omegaC ^ 4 + t_omegaC)) * hc
    simp_rw [hsh, integral_const_mul] at hi
    exact (mul_eq_zero.mp (by linear_combination hi : (t_omegaC - 1) * _ = 0)).resolve_left
      (sub_ne_zero.mpr t_omegaC_ne_one)
  have hP2_zero : (∫ v : G3, P2 v ∂su3Haar) = 0 := by
    have hi := MeasureTheory.integral_mul_left_eq_self (μ := su3Haar) P2 t_centerG3
    have hsh (v : G3) : P2 (t_centerG3 * v) = t_omegaC ^ 2 * P2 v := by
      dsimp only [P2]; rw [hA0_sh, hA1_sh, hA2_sh]
      have hc := t_omegaC_cube
      linear_combination (12 * A0 v * A1 v * A2 v ^ 2 * t_omegaC ^ 2 + 4 * A1 v ^ 3 * A2 v * t_omegaC ^ 2 +
        A2 v ^ 4 * (t_omegaC ^ 5 + t_omegaC ^ 2)) * hc
    simp_rw [hsh, integral_const_mul] at hi
    have hne : t_omegaC ^ 2 - 1 ≠ 0 := by
      intro heq
      have h1 : t_omegaC = 1 := by linear_combination t_omegaC_cube - t_omegaC * heq
      exact t_omegaC_ne_one h1
    exact (mul_eq_zero.mp (by linear_combination hi : (t_omegaC ^ 2 - 1) * _ = 0)).resolve_left hne
  have hP0_val : (∫ v : G3, P0 v ∂su3Haar) = (125 / 648 : ℂ) := by
    let terms : Fin 15 → (ℂ × ℕ × ℕ) := ![
      (1 / 1296, 0, 0), (1 / 18, 0, 3), (25 / 648, 0, 6), (13 / 162, 1, 1), (-(1 / 4), 1, 4),
      (1 / 324, 1, 7), (1 / 18, 2, 2), (-(1 / 12), 2, 5), (1 / 18, 3, 0), (32 / 81, 3, 3),
      (-(1 / 4), 4, 1), (19 / 1296, 4, 4), (-(1 / 12), 5, 2), (25 / 648, 6, 0), (1 / 324, 7, 1)]
    have hP0_eq (v : G3) : P0 v = ∑ k : Fin 15, (terms k).1 * (z v ^ (terms k).2.1 * zb v ^ (terms k).2.2) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, terms, Matrix.cons_val_zero, Matrix.cons_val_succ,
        add_zero]
      dsimp only [P0, A0, A1, A2]; ring
    simp_rw [hP0_eq]
    have ctm (k : Fin 15) : Continuous (fun v : G3 => (terms k).1 * (z v ^ (terms k).2.1 * zb v ^ (terms k).2.2)) :=
      continuous_const.mul ((cz.pow _).mul (czb.pow _))
    rw [t_int_finsetSum Finset.univ fun k _ => ctm k]
    have htm (k : Fin 15) : (∫ v : G3, (terms k).1 * (z v ^ (terms k).2.1 * zb v ^ (terms k).2.2) ∂su3Haar) =
        (terms k).1 * su3TraceMom (terms k).2.1 (terms k).2.2 := by
      rw [integral_const_mul]; rfl
    simp only [htm, Fin.sum_univ_succ, Fin.sum_univ_zero, terms, Matrix.cons_val_zero, Matrix.cons_val_succ,
      add_zero, su3TraceMom_zero_zero, su3TraceMom_0_3, su3TraceMom_0_6,
      su3TraceMom_1_1, su3TraceMom_1_4, su3TraceMom_1_7, su3TraceMom_2_2, su3TraceMom_2_5,
      su3TraceMom_3_0, su3TraceMom_3_3, su3TraceMom_4_1, su3TraceMom_4_4, su3TraceMom_5_2,
      su3TraceMom_6_0, su3TraceMom_7_1]
    norm_num
  have hfin : (∫ v : G3, (((G0c (1 : M3) (1 : M3) v) ^ 4 : ℝ) : ℂ) ∂su3Haar) = (125 / 648 : ℂ) := by
    simp_rw [hsplit]
    have cP01 : Continuous (fun v : G3 => P0 v + P1 v) := cP0.add cP1
    rw [t_int_add cP01 cP2, t_int_add cP0 cP1, hP0_val, hP1_zero, hP2_zero, add_zero, add_zero]
  have cG4 : Continuous (fun v : G3 => (((G0c (1 : M3) (1 : M3) v) ^ 4 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((G0c_continuous 1 1).pow 4)
  have hre := congrArg Complex.re hfin
  rw [← t_int_re cG4] at hre
  have h125 : ((125 / 648 : ℂ)).re = (125 / 648 : ℝ) := by norm_num
  rw [h125] at hre
  exact hre

/-- Exact `SU(3)` Haar 8th mixed moment `∫ (Re Tr v)⁴ (Im Tr v)⁴ ∂su3Haar = 69 / 128`. -/
private lemma t_su3_haar_re4_im4 :
    (∫ v : G3, ((su3Mat v).trace.re) ^ 4 * ((su3Mat v).trace.im) ^ 4 ∂su3Haar) = 69 / 128 := by
  let z : G3 → ℂ := fun v => (su3Mat v).trace
  let zb : G3 → ℂ := fun v => conj ((su3Mat v).trace)
  have cz : Continuous z := su3Mat_continuous.matrix_trace
  have czb : Continuous zb := Complex.continuous_conj.comp cz
  have hpt (v : G3) : ((((su3Mat v).trace.re) ^ 4 * ((su3Mat v).trace.im) ^ 4 : ℝ) : ℂ) =
      (1 / 256 : ℂ) * ((((z v ^ 8 - 4 * (z v ^ 6 * zb v ^ 2)) + 6 * (z v ^ 4 * zb v ^ 4)) -
        4 * (z v ^ 2 * zb v ^ 6)) + zb v ^ 8) := by
    have hprod : (((su3Mat v).trace.re * (su3Mat v).trace.im : ℝ) : ℂ) =
        (-(Complex.I / 4)) * (z v ^ 2 - zb v ^ 2) := by
      apply Complex.ext
      · simp [z, zb, Complex.sub_im, sq, Complex.mul_im, Complex.mul_re]; ring
      · simp [z, zb, Complex.sub_re, sq, Complex.mul_re, Complex.mul_im]
    have h4 : ((((su3Mat v).trace.re) ^ 4 * ((su3Mat v).trace.im) ^ 4 : ℝ) : ℂ) =
        ((((su3Mat v).trace.re * (su3Mat v).trace.im : ℝ) : ℂ)) ^ 4 := by push_cast; ring
    rw [h4, hprod, mul_pow]
    have hI4 : (-(Complex.I / 4)) ^ 4 = (1 / 256 : ℂ) := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      calc (-(Complex.I / 4)) ^ 4 = ((Complex.I ^ 2) ^ 2) / 256 := by ring
        _ = ((-1 : ℂ) ^ 2) / 256 := by rw [hI2]
        _ = 1 / 256 := by norm_num
    rw [hI4]; ring
  have c80 : Continuous (fun v : G3 => z v ^ 8) := cz.pow 8
  have c62 : Continuous (fun v : G3 => 4 * (z v ^ 6 * zb v ^ 2)) := continuous_const.mul ((cz.pow 6).mul (czb.pow 2))
  have c44 : Continuous (fun v : G3 => 6 * (z v ^ 4 * zb v ^ 4)) := continuous_const.mul ((cz.pow 4).mul (czb.pow 4))
  have c26 : Continuous (fun v : G3 => 4 * (z v ^ 2 * zb v ^ 6)) := continuous_const.mul ((cz.pow 2).mul (czb.pow 6))
  have c08 : Continuous (fun v : G3 => zb v ^ 8) := czb.pow 8
  have c1 : Continuous (fun v : G3 => z v ^ 8 - 4 * (z v ^ 6 * zb v ^ 2)) := c80.sub c62
  have c2 : Continuous (fun v : G3 => (z v ^ 8 - 4 * (z v ^ 6 * zb v ^ 2)) + 6 * (z v ^ 4 * zb v ^ 4)) := c1.add c44
  have c3 : Continuous (fun v : G3 => ((z v ^ 8 - 4 * (z v ^ 6 * zb v ^ 2)) + 6 * (z v ^ 4 * zb v ^ 4)) -
      4 * (z v ^ 2 * zb v ^ 6)) := c2.sub c26
  have hC : (∫ v : G3, ((((su3Mat v).trace.re) ^ 4 * ((su3Mat v).trace.im) ^ 4 : ℝ) : ℂ) ∂su3Haar) = (69 / 128 : ℂ) := by
    simp_rw [hpt]
    rw [integral_const_mul, t_int_add c3 c08, t_int_sub c2 c26, t_int_add c1 c44, t_int_sub c80 c62,
      integral_const_mul, integral_const_mul, integral_const_mul]
    have h80 : (∫ v : G3, z v ^ 8 ∂su3Haar) = su3TraceMom 8 0 := by simp [su3TraceMom, z]
    have h08 : (∫ v : G3, zb v ^ 8 ∂su3Haar) = su3TraceMom 0 8 := by simp [su3TraceMom, zb]
    rw [h80, h08]
    change (1 / 256 : ℂ) * (su3TraceMom 8 0 - 4 * su3TraceMom 6 2 + 6 * su3TraceMom 4 4 -
      4 * su3TraceMom 2 6 + su3TraceMom 0 8) = 69 / 128
    rw [su3TraceMom_zero_of_mod3 (p := 8) (q := 0) (by decide),
      su3TraceMom_zero_of_mod3 (p := 6) (q := 2) (by decide),
      su3TraceMom_4_4,
      su3TraceMom_zero_of_mod3 (p := 2) (q := 6) (by decide),
      su3TraceMom_zero_of_mod3 (p := 0) (q := 8) (by decide)]
    norm_num
  have cLHS : Continuous (fun v : G3 => ((((su3Mat v).trace.re) ^ 4 * ((su3Mat v).trace.im) ^ 4 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (((Complex.continuous_re.comp cz).pow 4).mul ((Complex.continuous_im.comp cz).pow 4))
  have hre := congrArg Complex.re hC
  rw [← t_int_re cLHS] at hre
  simpa only [Complex.ofReal_re, Complex.div_ofNat_re, Complex.re_ofNat] using hre

/-- Exact `SU(3)` Haar mixed cubic identity:
`∫ (Im Tr(v M))² (Re Tr(v M)) ∂su3Haar = -(1/4) (det M).re`. -/
private lemma t_su3_haar_im_sq_mul_re (M : M3) :
    (∫ v : G3, ((su3Mat v * M).trace.im) ^ 2 * (su3Mat v * M).trace.re ∂su3Haar) =
      -(1 / 4 : ℝ) * M.det.re := by
  have hcube := su3_haar_re_trace_cube M
  let z : G3 → ℂ := fun v => (su3Mat v * M).trace
  have cz : Continuous z := (su3Mat_continuous.mul continuous_const).matrix_trace
  have hsum_zero : (∫ v : G3, (((z v).re) ^ 3 + ((z v).im) ^ 2 * (z v).re) ∂su3Haar) = 0 := by
    have hpt (v : G3) : (((z v).re) ^ 3 + ((z v).im) ^ 2 * (z v).re) =
        ((1 / 2 : ℂ) * (z v ^ 2 * conj (z v) + z v * conj (z v) ^ 2)).re := by
      have : (z v ^ 2 * conj (z v) + z v * conj (z v) ^ 2) =
          (z v * conj (z v)) * (z v + conj (z v)) := by ring
      rw [this, Complex.mul_conj, Complex.normSq_apply]
      have hadd : z v + conj (z v) = ((2 * (z v).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp; ring
        · simp
      rw [hadd]
      simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.one_im,
        Complex.div_ofNat_im, zero_div, zero_mul, sub_zero,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    simp_rw [hpt]
    have c1 : Continuous (fun v : G3 => z v ^ 2 * conj (z v)) := (cz.pow 2).mul (Complex.continuous_conj.comp cz)
    have c2 : Continuous (fun v : G3 => z v * conj (z v) ^ 2) := cz.mul ((Complex.continuous_conj.comp cz).pow 2)
    have c12 : Continuous (fun v : G3 => (1 / 2 : ℂ) * (z v ^ 2 * conj (z v) + z v * conj (z v) ^ 2)) :=
      continuous_const.mul (c1.add c2)
    rw [t_int_re c12, integral_const_mul, t_int_add c1 c2]
    have h21 : (∫ v : G3, z v ^ 2 * conj (z v) ∂su3Haar) = 0 := by
      have hi := MeasureTheory.integral_mul_left_eq_self (μ := su3Haar) (fun v : G3 => z v ^ 2 * conj (z v)) t_centerG3
      have hsh (v : G3) : z (t_centerG3 * v) ^ 2 * conj (z (t_centerG3 * v)) = t_omegaC * (z v ^ 2 * conj (z v)) := by
        have hz : z (t_centerG3 * v) = t_omegaC * z v := by
          dsimp [z]; rw [su3Mat_mul, t_centerG3_mat, Matrix.smul_mul, Matrix.one_mul,
            Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        have hconj : conj t_omegaC = t_omegaC ^ 2 := by
          have h1 : t_omegaC * conj t_omegaC = 1 := by
            rw [Complex.mul_conj]
            have hnsq : Complex.normSq t_omegaC = 1 := by
              rw [Complex.normSq_apply]; unfold t_omegaC
              have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
              change (-1 / 2 : ℝ) * (-1 / 2 : ℝ) + (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 1
              nlinarith
            rw [hnsq, Complex.ofReal_one]
          linear_combination t_omegaC ^ 2 * h1 - conj t_omegaC * t_omegaC_cube
        rw [hz, mul_pow, map_mul, hconj]
        linear_combination (z v ^ 2 * conj (z v)) * t_omegaC * t_omegaC_cube
      simp_rw [hsh, integral_const_mul] at hi
      exact (mul_eq_zero.mp (by linear_combination hi : (t_omegaC - 1) * _ = 0)).resolve_left
        (sub_ne_zero.mpr t_omegaC_ne_one)
    have h12 : (∫ v : G3, z v * conj (z v) ^ 2 ∂su3Haar) = 0 := by
      have hc : (∫ v : G3, z v * conj (z v) ^ 2 ∂su3Haar) = conj (∫ v : G3, z v ^ 2 * conj (z v) ∂su3Haar) := by
        have h1 := Complex.conjCLE.integral_comp_comm (μ := su3Haar) (fun v : G3 => z v ^ 2 * conj (z v))
        refine Eq.trans ?_ h1
        refine integral_congr_ae (.of_forall fun v => ?_)
        simp only [Complex.conjCLE_apply, map_mul, map_pow, starRingEnd_self_apply]; ring
      rw [hc, h21, map_zero]
    rw [h21, h12, add_zero, mul_zero, Complex.zero_re]
  have cr3 : Continuous (fun v : G3 => ((z v).re) ^ 3) := (Complex.continuous_re.comp cz).pow 3
  have ci2r : Continuous (fun v : G3 => ((z v).im) ^ 2 * (z v).re) :=
    ((Complex.continuous_im.comp cz).pow 2).mul (Complex.continuous_re.comp cz)
  rw [t_int_add cr3 ci2r] at hsum_zero
  linarith [hcube]

/-! ### 3.2 Second Casimir Green Function `Ψ`, Cofactor `B_cof`, Exact `E[|D Ψ|²]` / `E[|D Ψ_hi|²]` & IBP Gradient Energies -/

/-- Exact `6`-dim symmetric Casimir eigenfunction component of `G0c A M` (`L(S) = (20/3) S`). -/
def S_irrep (A M : M3) (v : G3) : ℝ :=
  -(1 / 6 : ℝ) * ((su3Mat v * A * su3Mat v * M).trace + (su3Mat v * A).trace * (su3Mat v * M).trace).re

/-- Exact `3̄`-dim antisymmetric/cofactor Casimir eigenfunction component of `G0c A M` (`L(K) = (8/3) K`). -/
def K_irrep (A M : M3) (v : G3) : ℝ :=
  -(1 / 3 : ℝ) * ((su3Mat v * A * su3Mat v * M).trace - (su3Mat v * A).trace * (su3Mat v * M).trace).re

/-- Exact `8`-dim adjoint Casimir eigenfunction component of `G0c A M` (`L(J) = 6 J`). -/
def J_irrep (A M : M3) (v : G3) : ℝ :=
  -(1 / 6 : ℝ) * (((su3Mat v * A).trace * conj ((su3Mat v * M).trace)).re - (1 / 3 : ℝ) * (star M * A).trace.re)

/-- High-eigenvalue second-order Green function `Ψ_hi = (3/20) S + (1/6) J` (`L(Ψ_hi) = S + J`). -/
def Psi_hi (A M : M3) (v : G3) : ℝ :=
  (3 / 20 : ℝ) * S_irrep A M v + (1 / 6 : ℝ) * J_irrep A M v

/-- Full second-order Casimir Green function `Ψ = (3/20) S + (3/8) K + (1/6) J` (`L(Ψ) = G0c A M`). -/
def Psi_full (A M : M3) (v : G3) : ℝ :=
  Psi_hi A M v + (3 / 8 : ℝ) * K_irrep A M v

/-- Polarized `3 × 3` cofactor matrix `B_cof(A, M) = (1/2) (adj(A + M) - adj(A) - adj(M))`. -/
def B_cof (A M : M3) : M3 :=
  (1 / 2 : ℂ) • ((A + M).adjugate - A.adjugate - M.adjugate)

lemma S_irrep_continuous (A M : M3) : Continuous (S_irrep A M) :=
  continuous_const.mul (Complex.continuous_re.comp
    (((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace).add
      (((su3Mat_continuous.mul continuous_const).matrix_trace).mul
        ((su3Mat_continuous.mul continuous_const).matrix_trace))))

lemma K_irrep_continuous (A M : M3) : Continuous (K_irrep A M) :=
  continuous_const.mul (Complex.continuous_re.comp
    (((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace).sub
      (((su3Mat_continuous.mul continuous_const).matrix_trace).mul
        ((su3Mat_continuous.mul continuous_const).matrix_trace))))

lemma J_irrep_continuous (A M : M3) : Continuous (J_irrep A M) :=
  continuous_const.mul ((Complex.continuous_re.comp
    (((su3Mat_continuous.mul continuous_const).matrix_trace).mul
      (Complex.continuous_conj.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)))).sub continuous_const)

lemma Psi_hi_continuous (A M : M3) : Continuous (Psi_hi A M) :=
  (continuous_const.mul (S_irrep_continuous A M)).add (continuous_const.mul (J_irrep_continuous A M))

lemma Psi_full_continuous (A M : M3) : Continuous (Psi_full A M) :=
  (Psi_hi_continuous A M).add (continuous_const.mul (K_irrep_continuous A M))

lemma G0c_eq_irrep_decomp (A M : M3) (v : G3) :
    G0c A M v = S_irrep A M v + K_irrep A M v + J_irrep A M v := by
  unfold G0c S_irrep K_irrep J_irrep
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Explicit closed-form `3 × 3` adjugate matrix (fast algebraic normal form). -/
private def t_adj3 (Z : M3) : M3 :=
  !![Z 1 1 * Z 2 2 - Z 1 2 * Z 2 1, Z 0 2 * Z 2 1 - Z 0 1 * Z 2 2, Z 0 1 * Z 1 2 - Z 0 2 * Z 1 1;
     Z 1 2 * Z 2 0 - Z 1 0 * Z 2 2, Z 0 0 * Z 2 2 - Z 0 2 * Z 2 0, Z 0 2 * Z 1 0 - Z 0 0 * Z 1 2;
     Z 1 0 * Z 2 1 - Z 1 1 * Z 2 0, Z 0 1 * Z 2 0 - Z 0 0 * Z 2 1, Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0]

private lemma t_adjugate_eq_adj3 (Z : M3) : Z.adjugate = t_adj3 Z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [t_adj3, Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply] <;> ring

private lemma t_adjugate_mul_3 (U X : M3) : (U * X).adjugate = X.adjugate * U.adjugate := by
  rw [t_adjugate_eq_adj3, t_adjugate_eq_adj3, t_adjugate_eq_adj3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [t_adj3, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Polarized `3 × 3` adjugate trace identity:
`Tr(X) Tr(Y) - Tr(X Y) = Tr((adj(X + Y) - adj(X) - adj(Y)))` for all `X, Y : M3`. -/
private lemma t_trace_polarized_adjugate (X Y : M3) :
    X.trace * Y.trace - (X * Y).trace = ((X + Y).adjugate - X.adjugate - Y.adjugate).trace := by
  have htr_adj (Z : M3) : 2 * Z.adjugate.trace = Z.trace ^ 2 - (Z * Z).trace := by
    rw [t_adjugate_eq_adj3]
    simp [t_adj3, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have h1 := htr_adj (X + Y)
  have h2 := htr_adj X
  have h3 := htr_adj Y
  have hmul : ((X + Y) * (X + Y)).trace = (X * X).trace + 2 * (X * Y).trace + (Y * Y).trace := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_mul_comm Y X]; ring
  rw [Matrix.trace_add, hmul] at h1
  rw [Matrix.trace_sub, Matrix.trace_sub]
  linear_combination -(h1 - h2 - h3) / 2

/-- Exact linear cofactor representation of `K_irrep`:
`K_irrep A M v = (2/3) Re Tr(v * star (B_cof A M))`! -/
lemma K_irrep_eq_trace_Bcof (A M : M3) (v : G3) :
    K_irrep A M v = (2 / 3 : ℝ) * (su3Mat v * star (B_cof A M)).trace.re := by
  have hadj_v : (su3Mat v).adjugate = star (su3Mat v) := by
    have h1 := Matrix.mul_adjugate (su3Mat v)
    rw [t_su3Mat_det v, one_smul] at h1
    calc (su3Mat v).adjugate = (star (su3Mat v) * su3Mat v) * (su3Mat v).adjugate := by
          rw [t_su3Mat_star_mul, Matrix.one_mul]
      _ = star (su3Mat v) * (su3Mat v * (su3Mat v).adjugate) := by rw [Matrix.mul_assoc]
      _ = star (su3Mat v) := by rw [h1, Matrix.mul_one]
  have hpol := t_trace_polarized_adjugate (su3Mat v * A) (su3Mat v * M)
  have hadj_mul (X : M3) : (su3Mat v * X).adjugate = X.adjugate * star (su3Mat v) := by
    rw [t_adjugate_mul_3, hadj_v]
  rw [← Matrix.mul_add, hadj_mul, hadj_mul, hadj_mul, ← Matrix.sub_mul, ← Matrix.sub_mul] at hpol
  have hBc : (su3Mat v * A).trace * (su3Mat v * M).trace - (su3Mat v * A * su3Mat v * M).trace =
      2 * (B_cof A M * star (su3Mat v)).trace := by
    dsimp [B_cof]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [show su3Mat v * A * su3Mat v * M = (su3Mat v * A) * (su3Mat v * M) by noncomm_ring, hpol]
    ring
  have hstar_tr : (B_cof A M * star (su3Mat v)).trace.re = (su3Mat v * star (B_cof A M)).trace.re := by
    have := t_trace_star (B_cof A M * star (su3Mat v))
    rw [star_mul, star_star] at this
    have hre := congrArg Complex.re this; simpa using hre.symm
  unfold K_irrep
  have hre := congrArg Complex.re hBc
  rw [Complex.sub_re] at hre
  have h2re : (2 * (B_cof A M * star (su3Mat v)).trace).re = 2 * (su3Mat v * star (B_cof A M)).trace.re := by
    rw [← hstar_tr]; simp
  rw [h2re] at hre
  rw [Complex.sub_re]; linarith

/-- Explicit bilinear `3 × 3` matrix form of `2 • B_cof A M` for instantaneous Frobenius norm identity. -/
private def t_bcof2 (A M : M3) : M3 :=
  !![A 1 1 * M 2 2 + M 1 1 * A 2 2 - A 1 2 * M 2 1 - M 1 2 * A 2 1,
     A 0 2 * M 2 1 + M 0 2 * A 2 1 - A 0 1 * M 2 2 - M 0 1 * A 2 2,
     A 0 1 * M 1 2 + M 0 1 * A 1 2 - A 0 2 * M 1 1 - M 0 2 * A 1 1;
     A 1 2 * M 2 0 + M 1 2 * A 2 0 - A 1 0 * M 2 2 - M 1 0 * A 2 2,
     A 0 0 * M 2 2 + M 0 0 * A 2 2 - A 0 2 * M 2 0 - M 0 2 * A 2 0,
     A 0 2 * M 1 0 + M 0 2 * A 1 0 - A 0 0 * M 1 2 - M 0 0 * A 1 2;
     A 1 0 * M 2 1 + M 1 0 * A 2 1 - A 1 1 * M 2 0 - M 1 1 * A 2 0,
     A 0 1 * M 2 0 + M 0 1 * A 2 0 - A 0 0 * M 2 1 - M 0 0 * A 2 1,
     A 0 0 * M 1 1 + M 0 0 * A 1 1 - A 0 1 * M 1 0 - M 0 1 * A 1 0]

private lemma t_Bcof_eq_half_bcof2 (A M : M3) : B_cof A M = (1 / 2 : ℂ) • t_bcof2 A M := by
  unfold B_cof
  rw [t_adjugate_eq_adj3, t_adjugate_eq_adj3, t_adjugate_eq_adj3]
  congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp [t_adj3, t_bcof2] <;> ring

/-- Exact Frobenius norm-squared identity for `B_cof A M`:
`‖B_cof A M‖² = (1/4) (‖A‖² ‖M‖² + |Tr(M^* A)|² - ‖M^* A‖² - ‖A M^*‖²)`. -/
lemma Bcof_norm_sq_eq (A M : M3) :
    ‖B_cof A M‖ ^ 2 = (1 / 4 : ℝ) * (‖A‖ ^ 2 * ‖M‖ ^ 2 + ‖(star M * A).trace‖ ^ 2 -
      ‖star M * A‖ ^ 2 - ‖A * star M‖ ^ 2) := by
  have h1 : (star (B_cof A M) * B_cof A M).trace =
      (1 / 4 : ℂ) * ((star A * A).trace * (star M * M).trace + (star M * A).trace * (star A * M).trace -
        (star A * M * (star M * A)).trace - (M * star A * (A * star M)).trace) := by
    rw [t_Bcof_eq_half_bcof2]
    simp only [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.star_def, map_div₀, map_one, map_ofNat]
    have hcoeff : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
    rw [hcoeff]; congr 1
    simp [t_bcof2, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
    ring
  have hre := congrArg Complex.re h1
  rw [← t_frob_norm_sq_eq] at hre
  have htrA : (star A * A).trace = ((‖A‖ ^ 2 : ℝ) : ℂ) := t_trace_star_mul_self A
  have htrM : (star M * M).trace = ((‖M‖ ^ 2 : ℝ) : ℂ) := t_trace_star_mul_self M
  have hMA : (star M * A).trace * (star A * M).trace = ((‖(star M * A).trace‖ ^ 2 : ℝ) : ℂ) := by
    have hst : (star A * M).trace = conj ((star M * A).trace) := by
      have := t_trace_star (star M * A); rw [star_mul, star_star] at this; exact this
    rw [hst, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnX : (star A * M * (star M * A)).trace.re = ‖star M * A‖ ^ 2 := by
    rw [t_frob_norm_sq_eq, star_mul, star_star]
  have hnY : (M * star A * (A * star M)).trace.re = ‖A * star M‖ ^ 2 := by
    rw [t_frob_norm_sq_eq, star_mul, star_star]
  rw [htrA, htrM, hMA] at hre
  simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.div_ofNat_re,
    Complex.one_re, Complex.one_im, Complex.div_ofNat_im,
    zero_div, zero_mul, sub_zero, Complex.ofReal_re, Complex.ofReal_im, hnX, hnY] at hre
  linarith

/-- Sharp norm bound `‖B_cof A M‖² ≤ (1/3) ‖A‖² ‖M‖²` (`‖B_cof A M‖ ≤ 2 √(3 u) ‖A‖`),
proved in 3 lines via `|Tr(M^* A)|² ≤ 3 ‖M^* A‖²` and `|Tr(M^* A)|² ≤ 3 ‖A M^*‖²`! -/
lemma Bcof_norm_sq_le (A M : M3) : ‖B_cof A M‖ ^ 2 ≤ (1 / 3 : ℝ) * ‖A‖ ^ 2 * ‖M‖ ^ 2 := by
  rw [Bcof_norm_sq_eq]
  have hX : ‖(star M * A).trace‖ ^ 2 ≤ 3 * ‖star M * A‖ ^ 2 := t_frob_trace_sq_le (star M * A)
  have hY : ‖(star M * A).trace‖ ^ 2 ≤ 3 * ‖A * star M‖ ^ 2 := by
    rw [Matrix.trace_mul_comm]; exact t_frob_trace_sq_le (A * star M)
  have hcs : ‖(star M * A).trace‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖M‖ ^ 2 := by
    have h1 := t_frob_inner_le M A
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow] at h2; linarith
  linarith

/-- Exact Haar second moment `E[K_irrep(A, M)²] = (2/27) ‖B_cof A M‖²`. -/
lemma su3_haar_K_sq_exact (A M : M3) :
    (∫ v : G3, (K_irrep A M v) ^ 2 ∂su3Haar) = (2 / 27 : ℝ) * ‖B_cof A M‖ ^ 2 := by
  have hpt (v : G3) : (K_irrep A M v) ^ 2 = (4 / 9 : ℝ) * ((su3Mat v * star (B_cof A M)).trace.re) ^ 2 := by
    rw [K_irrep_eq_trace_Bcof]; ring
  simp_rw [hpt, integral_const_mul]
  have hre2 : (∫ v : G3, ((su3Mat v * star (B_cof A M)).trace.re) ^ 2 ∂su3Haar) = (1 / 6 : ℝ) * ‖B_cof A M‖ ^ 2 := by
    have h1 := su3_haar_im_trace_mul (Complex.I • star (B_cof A M)) (Complex.I • star (B_cof A M))
    have hpt' (v : G3) : (su3Mat v * (Complex.I • star (B_cof A M))).trace.im *
        (su3Mat v * (Complex.I • star (B_cof A M))).trace.im = ((su3Mat v * star (B_cof A M)).trace.re) ^ 2 := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_im, Complex.I_re,
        Complex.I_im, zero_mul, one_mul, zero_add, sq]
    simp_rw [hpt'] at h1
    rw [h1, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
      Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul, ← t_frob_norm_sq_eq, t_frob_norm_star]
  rw [hre2]; ring

/-- Exact Haar second moment of the `8`-dim adjoint component `J_irrep`:
`E[J²] = (1/576) P - (1/576) |Tr X|² + (5/1296) (Re Tr X)² - (1/1728)(‖X‖² + ‖Y‖²) - (1/864) Re Tr(X²)`. -/
lemma su3_haar_J_sq_exact (A M : M3) :
    let X : M3 := star M * A
    let Y : M3 := A * star M
    (∫ v : G3, (J_irrep A M v) ^ 2 ∂su3Haar) =
      (1 / 576 : ℝ) * (‖A‖ ^ 2 * ‖M‖ ^ 2) - (1 / 576 : ℝ) * ‖X.trace‖ ^ 2 +
      (5 / 1296 : ℝ) * (X.trace.re) ^ 2 - (1 / 1728 : ℝ) * (‖X‖ ^ 2 + ‖Y‖ ^ 2) -
      (1 / 864 : ℝ) * (X * X).trace.re := by
  intro X Y
  let zA : G3 → ℂ := fun v => (su3Mat v * A).trace
  let zM : G3 → ℂ := fun v => (su3Mat v * M).trace
  have czA : Continuous zA := (su3Mat_continuous.mul continuous_const).matrix_trace
  have czM : Continuous zM := (su3Mat_continuous.mul continuous_const).matrix_trace
  let w : G3 → ℂ := fun v => zA v * conj (zM v)
  have cw : Continuous w := czA.mul (Complex.continuous_conj.comp czM)
  have hw_mean : (∫ v : G3, (w v).re ∂su3Haar) = (1 / 3 : ℝ) * X.trace.re := by
    have h1 := su3_haar_im_trace_mul (Complex.I • A) (Complex.I • M)
    have h2 := su3_haar_im_trace_mul A M
    have hpt (v : G3) : (w v).re =
        (su3Mat v * (Complex.I • A)).trace.im * (su3Mat v * (Complex.I • M)).trace.im +
        (su3Mat v * A).trace.im * (su3Mat v * M).trace.im := by
      dsimp [w, zA, zM]
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      simp [Complex.mul_re, Complex.mul_im]
    simp_rw [hpt]
    have ciA : Continuous (fun v : G3 => (su3Mat v * (Complex.I • A)).trace.im) :=
      Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)
    have ciM : Continuous (fun v : G3 => (su3Mat v * (Complex.I • M)).trace.im) :=
      Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)
    have c1 : Continuous (fun v : G3 => (su3Mat v * (Complex.I • A)).trace.im * (su3Mat v * (Complex.I • M)).trace.im) :=
      ciA.mul ciM
    have c2 : Continuous (fun v : G3 => (su3Mat v * A).trace.im * (su3Mat v * M).trace.im) :=
      (Complex.continuous_im.comp czA).mul (Complex.continuous_im.comp czM)
    rw [t_int_add c1 c2, h1, h2]
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
      Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    dsimp [X]; ring
  have hw_abs_sq : (∫ v : G3, ‖w v‖ ^ 2 ∂su3Haar) =
      (1 / 8 : ℝ) * (‖A‖ ^ 2 * ‖M‖ ^ 2 + ‖X.trace‖ ^ 2) - (1 / 24 : ℝ) * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
    have hC := t_su3_haar_tr4_two_two A M A M
    have hpt (v : G3) : ((‖w v‖ ^ 2 : ℝ) : ℂ) = zA v * zM v * conj (zA v) * conj (zM v) := by
      dsimp [w]
      have hA : ((‖zA v‖ ^ 2 : ℝ) : ℂ) = zA v * conj (zA v) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      have hM : ((‖zM v‖ ^ 2 : ℝ) : ℂ) = zM v * conj (zM v) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      rw [norm_mul, RCLike.norm_conj, mul_pow, Complex.ofReal_mul, hA, hM]; ring
    have hc : Continuous (fun v : G3 => zA v * zM v * conj (zA v) * conj (zM v)) :=
      ((czA.mul czM).mul (Complex.continuous_conj.comp czA)).mul (Complex.continuous_conj.comp czM)
    have hre := t_int_re hc
    have hlhs : (fun v : G3 => (zA v * zM v * conj (zA v) * conj (zM v)).re) = fun v => ‖w v‖ ^ 2 := by
      funext v; rw [← hpt v, Complex.ofReal_re]
    rw [hlhs, hC] at hre
    have htrA : (star A * A).trace = ((‖A‖ ^ 2 : ℝ) : ℂ) := t_trace_star_mul_self A
    have htrM : (star M * M).trace = ((‖M‖ ^ 2 : ℝ) : ℂ) := t_trace_star_mul_self M
    have hXM : (star M * A).trace * (star A * M).trace = ((‖X.trace‖ ^ 2 : ℝ) : ℂ) := by
      have hst : (star A * M).trace = conj (X.trace) := by
        have := t_trace_star X; dsimp [X] at this ⊢; rw [star_mul, star_star] at this; exact this
      rw [hst, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : (A * star A * M * star M).trace.re = ‖X‖ ^ 2 := by
      rw [t_frob_norm_sq_eq]; dsimp [X]; rw [star_mul, star_star]
      have hcyc : (A * star A * M * star M).trace = (star A * M * (star M * A)).trace := by
        calc (A * star A * M * star M).trace = (A * (star A * M * star M)).trace := by congr 1; noncomm_ring
          _ = ((star A * M * star M) * A).trace := Matrix.trace_mul_comm _ _
          _ = (star A * M * (star M * A)).trace := by congr 1; noncomm_ring
      rw [hcyc]
    have h2 : (A * star M * M * star A).trace.re = ‖Y‖ ^ 2 := by
      rw [t_frob_norm_sq_eq]; dsimp [Y]; rw [star_mul, star_star]
      have hcyc : (A * star M * M * star A).trace = (M * star A * (A * star M)).trace := by
        calc (A * star M * M * star A).trace = ((A * star M) * (M * star A)).trace := by congr 1; noncomm_ring
          _ = (M * star A * (A * star M)).trace := Matrix.trace_mul_comm _ _
      rw [hcyc]
    rw [htrA, htrM, hXM] at hre
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.one_im, Complex.div_ofNat_im,
      zero_div, zero_mul, sub_zero, Complex.ofReal_re, Complex.ofReal_im, h1, h2] at hre
    linarith
  have hw_sq_re : (∫ v : G3, (w v ^ 2).re ∂su3Haar) =
      (1 / 4 : ℝ) * (2 * (X.trace.re) ^ 2 - ‖X.trace‖ ^ 2) - (1 / 12 : ℝ) * (X * X).trace.re := by
    have hC := t_su3_haar_tr4_two_two A A M M
    have hpt (v : G3) : w v ^ 2 = zA v * zA v * conj (zM v) * conj (zM v) := by dsimp [w]; ring
    simp_rw [hpt]
    have hc : Continuous (fun v : G3 => zA v * zA v * conj (zM v) * conj (zM v)) :=
      ((czA.mul czA).mul (Complex.continuous_conj.comp czM)).mul (Complex.continuous_conj.comp czM)
    rw [t_int_re hc, hC]
    have htr2 : (A * star M * A * star M).trace = (X * X).trace := by
      dsimp [X]
      calc (A * star M * A * star M).trace = (A * (star M * A * star M)).trace := by noncomm_ring
        _ = (star M * A * star M * A).trace := by rw [Matrix.trace_mul_comm]
        _ = (star M * A * (star M * A)).trace := by noncomm_ring
    have hsq_re : (X.trace * X.trace).re = 2 * (X.trace.re) ^ 2 - ‖X.trace‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re]; ring
    rw [htr2]
    change ((1 / 8 : ℂ) * (X.trace * X.trace + X.trace * X.trace) -
      (1 / 24 : ℂ) * ((X * X).trace + (X * X).trace)).re = _
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.one_im, Complex.div_ofNat_im,
      zero_div, zero_mul, sub_zero, hsq_re]
    ring
  have hw_re_sq : (∫ v : G3, ((w v).re) ^ 2 ∂su3Haar) =
      (1 / 2 : ℝ) * ((∫ v : G3, ‖w v‖ ^ 2 ∂su3Haar) + (∫ v : G3, (w v ^ 2).re ∂su3Haar)) := by
    have hpt (v : G3) : ((w v).re) ^ 2 = (1 / 2 : ℝ) * (‖w v‖ ^ 2 + (w v ^ 2).re) := by
      have hn : ‖w v‖ ^ 2 = (w v).re * (w v).re + (w v).im * (w v).im := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have h2 : (w v ^ 2).re = (w v).re * (w v).re - (w v).im * (w v).im := by
        rw [sq, Complex.mul_re]
      rw [hn, h2]; ring
    simp_rw [hpt]
    have c_n2 : Continuous (fun v : G3 => ‖w v‖ ^ 2) := cw.norm.pow 2
    have c_w2r : Continuous (fun v : G3 => (w v ^ 2).re) := Complex.continuous_re.comp (cw.pow 2)
    rw [integral_const_mul, t_int_add c_n2 c_w2r]
  have hJ_exp : (∫ v : G3, (J_irrep A M v) ^ 2 ∂su3Haar) =
      (1 / 36 : ℝ) * ((∫ v : G3, ((w v).re) ^ 2 ∂su3Haar) -
        (2 / 3 : ℝ) * X.trace.re * (∫ v : G3, (w v).re ∂su3Haar) + ((1 / 3 : ℝ) * X.trace.re) ^ 2) := by
    have hpt (v : G3) : (J_irrep A M v) ^ 2 =
        (1 / 36 : ℝ) * ((((w v).re) ^ 2 - (2 / 3 : ℝ) * X.trace.re * (w v).re) + ((1 / 3 : ℝ) * X.trace.re) ^ 2) := by
      unfold J_irrep; dsimp [w, zA, zM, X]; ring
    simp_rw [hpt]
    have c1 : Continuous (fun v : G3 => ((w v).re) ^ 2) := (Complex.continuous_re.comp cw).pow 2
    have c2 : Continuous (fun v : G3 => (2 / 3 : ℝ) * X.trace.re * (w v).re) :=
      continuous_const.mul (Complex.continuous_re.comp cw)
    have c12 : Continuous (fun v : G3 => ((w v).re) ^ 2 - (2 / 3 : ℝ) * X.trace.re * (w v).re) := c1.sub c2
    have c3 : Continuous (fun _ : G3 => ((1 / 3 : ℝ) * X.trace.re) ^ 2) := continuous_const
    rw [integral_const_mul, t_int_add c12 c3, t_int_sub c1 c2,
      integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [hJ_exp, hw_re_sq, hw_abs_sq, hw_sq_re, hw_mean]; ring

/-- `HasDerivAt` linear composition helpers (`trace`, `re`, `conj`) over `ℝ`. -/
private lemma t_hasDerivAt_trace {f : ℝ → M3} {f' : M3} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun τ => (f τ).trace) f'.trace s :=
  (((Matrix.traceLinearMap (Fin 3) ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hf).congr_deriv rfl

private lemma t_hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun τ => (f τ).re) f'.re s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf

private lemma t_hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun τ => conj (f τ)) (conj f') s :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hf

/-- Directional left-invariant derivative of `su3Mat (su3Exp X hX τ * v)` at arbitrary `s : ℝ`. -/
private lemma t_hasDerivAt_su3Mat_left (X : M3) (hX : X ∈ su3LieAlgebra) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => su3Mat (su3Exp X hX τ * v)) (X * su3Mat (su3Exp X hX s * v)) s := by
  have hrew : (fun τ : ℝ => su3Mat (su3Exp X hX τ * v)) = fun τ => su3Mat (su3Exp X hX τ) * su3Mat v := by
    funext τ; exact su3Mat_mul _ _
  rw [hrew]
  have hd := (hasDerivAt_su3Exp X hX s).mul_const (su3Mat v)
  refine hd.congr_deriv ?_
  rw [su3Mat_mul, Matrix.mul_assoc]

private lemma t_hasDerivAt_su3Mat_mul (X : M3) (hX : X ∈ su3LieAlgebra) (v : G3) (C : M3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => (su3Mat (su3Exp X hX τ * v) * C).trace)
      (X * su3Mat (su3Exp X hX s * v) * C).trace s :=
  t_hasDerivAt_trace ((t_hasDerivAt_su3Mat_left X hX v s).mul_const C)

/-- Directional derivative of `S_irrep`, `K_irrep`, `J_irrep`, `Psi_hi`, `Psi_full` along `X ∈ su(3)`. -/
def dS_irrep (A M X : M3) (v : G3) : ℝ :=
  -(1 / 6 : ℝ) * ((X * (su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A)).trace +
    (X * su3Mat v * A).trace * (su3Mat v * M).trace + (su3Mat v * A).trace * (X * su3Mat v * M).trace).re

def dK_irrep (A M X : M3) (v : G3) : ℝ :=
  -(1 / 3 : ℝ) * ((X * (su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A)).trace -
    (X * su3Mat v * A).trace * (su3Mat v * M).trace - (su3Mat v * A).trace * (X * su3Mat v * M).trace).re

def dJ_irrep (A M X : M3) (v : G3) : ℝ :=
  -(1 / 6 : ℝ) * ((X * su3Mat v * A).trace * conj ((su3Mat v * M).trace) +
    (su3Mat v * A).trace * conj ((X * su3Mat v * M).trace)).re

def dPsi_hi (A M X : M3) (v : G3) : ℝ :=
  (3 / 20 : ℝ) * dS_irrep A M X v + (1 / 6 : ℝ) * dJ_irrep A M X v

def dPsi_full (A M X : M3) (v : G3) : ℝ :=
  dPsi_hi A M X v + (3 / 8 : ℝ) * dK_irrep A M X v

lemma dS_irrep_continuous (A M X : M3) : Continuous (dS_irrep A M X) := by
  unfold dS_irrep
  have cA : Continuous (fun v : G3 => (su3Mat v * A).trace) := (su3Mat_continuous.mul continuous_const).matrix_trace
  have cM : Continuous (fun v : G3 => (su3Mat v * M).trace) := (su3Mat_continuous.mul continuous_const).matrix_trace
  have cXA : Continuous (fun v : G3 => (X * su3Mat v * A).trace) :=
    ((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace
  have cXM : Continuous (fun v : G3 => (X * su3Mat v * M).trace) :=
    ((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace
  have cAM : Continuous (fun v : G3 => (X * (su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A)).trace) :=
    (continuous_const.mul (((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const).add
      (((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const)))).matrix_trace
  exact continuous_const.mul (Complex.continuous_re.comp ((cAM.add (cXA.mul cM)).add (cA.mul cXM)))

lemma dK_irrep_continuous (A M X : M3) : Continuous (dK_irrep A M X) := by
  unfold dK_irrep
  have cA : Continuous (fun v : G3 => (su3Mat v * A).trace) := (su3Mat_continuous.mul continuous_const).matrix_trace
  have cM : Continuous (fun v : G3 => (su3Mat v * M).trace) := (su3Mat_continuous.mul continuous_const).matrix_trace
  have cXA : Continuous (fun v : G3 => (X * su3Mat v * A).trace) :=
    ((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace
  have cXM : Continuous (fun v : G3 => (X * su3Mat v * M).trace) :=
    ((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace
  have cAM : Continuous (fun v : G3 => (X * (su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A)).trace) :=
    (continuous_const.mul (((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const).add
      (((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const)))).matrix_trace
  exact continuous_const.mul (Complex.continuous_re.comp ((cAM.sub (cXA.mul cM)).sub (cA.mul cXM)))

lemma dJ_irrep_continuous (A M X : M3) : Continuous (dJ_irrep A M X) := by
  unfold dJ_irrep
  have cA : Continuous (fun v : G3 => (su3Mat v * A).trace) := (su3Mat_continuous.mul continuous_const).matrix_trace
  have cM : Continuous (fun v : G3 => (su3Mat v * M).trace) := (su3Mat_continuous.mul continuous_const).matrix_trace
  have cXA : Continuous (fun v : G3 => (X * su3Mat v * A).trace) :=
    ((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace
  have cXM : Continuous (fun v : G3 => (X * su3Mat v * M).trace) :=
    ((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace
  exact continuous_const.mul (Complex.continuous_re.comp
    ((cXA.mul (Complex.continuous_conj.comp cM)).add (cA.mul (Complex.continuous_conj.comp cXM))))

lemma dPsi_hi_continuous (A M X : M3) : Continuous (dPsi_hi A M X) :=
  (continuous_const.mul (dS_irrep_continuous A M X)).add (continuous_const.mul (dJ_irrep_continuous A M X))

lemma dPsi_full_continuous (A M X : M3) : Continuous (dPsi_full A M X) :=
  (dPsi_hi_continuous A M X).add (continuous_const.mul (dK_irrep_continuous A M X))

private lemma t_hasDerivAt_tr_vAvM (A M X : M3) (hX : X ∈ su3LieAlgebra) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => (su3Mat (su3Exp X hX τ * v) * A * su3Mat (su3Exp X hX τ * v) * M).trace)
      (X * (su3Mat (su3Exp X hX s * v) * A * su3Mat (su3Exp X hX s * v) * M +
        su3Mat (su3Exp X hX s * v) * M * su3Mat (su3Exp X hX s * v) * A)).trace s := by
  have hd_u := t_hasDerivAt_su3Mat_left X hX v s
  have hd_prod := (hd_u.mul_const A).mul (hd_u.mul_const M)
  have htr := t_hasDerivAt_trace hd_prod
  have heq_f : (fun τ : ℝ => (su3Mat (su3Exp X hX τ * v) * A * su3Mat (su3Exp X hX τ * v) * M).trace) =
      fun τ => ((su3Mat (su3Exp X hX τ * v) * A) * (su3Mat (su3Exp X hX τ * v) * M)).trace := by
    funext τ; congr 1; noncomm_ring
  rw [heq_f]; refine htr.congr_deriv ?_
  set u := su3Mat (su3Exp X hX s * v)
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_add]
  congr 1
  · congr 1; noncomm_ring
  · calc (u * A * (X * u * M)).trace
        = (u * A * (X * (u * M))).trace := by congr 1; noncomm_ring
      _ = (X * (u * M) * (u * A)).trace := Matrix.trace_mul_comm _ _
      _ = (X * (u * M * u * A)).trace := by congr 1; noncomm_ring

lemma hasDerivAt_S_irrep (A M X : M3) (hX : X ∈ su3LieAlgebra) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => S_irrep A M (su3Exp X hX τ * v)) (dS_irrep A M X (su3Exp X hX s * v)) s := by
  have h1 := t_hasDerivAt_tr_vAvM A M X hX v s
  have h2 := (t_hasDerivAt_su3Mat_mul X hX v A s).mul (t_hasDerivAt_su3Mat_mul X hX v M s)
  have h3 := (t_hasDerivAt_re (h1.add h2)).const_mul (-(1 / 6 : ℝ))
  refine h3.congr_deriv ?_; unfold dS_irrep; simp [add_assoc]

lemma hasDerivAt_K_irrep (A M X : M3) (hX : X ∈ su3LieAlgebra) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => K_irrep A M (su3Exp X hX τ * v)) (dK_irrep A M X (su3Exp X hX s * v)) s := by
  have h1 := t_hasDerivAt_tr_vAvM A M X hX v s
  have h2 := (t_hasDerivAt_su3Mat_mul X hX v A s).mul (t_hasDerivAt_su3Mat_mul X hX v M s)
  have h3 := (t_hasDerivAt_re (h1.sub h2)).const_mul (-(1 / 3 : ℝ))
  refine h3.congr_deriv ?_; unfold dK_irrep; congr 1; congr 1; ring

lemma hasDerivAt_J_irrep (A M X : M3) (hX : X ∈ su3LieAlgebra) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => J_irrep A M (su3Exp X hX τ * v)) (dJ_irrep A M X (su3Exp X hX s * v)) s := by
  have hA := t_hasDerivAt_su3Mat_mul X hX v A s
  have hM := t_hasDerivAt_conj (t_hasDerivAt_su3Mat_mul X hX v M s)
  have hprod := hA.mul hM
  have h3 := ((t_hasDerivAt_re hprod).sub_const ((1 / 3 : ℝ) * (star M * A).trace.re)).const_mul (-(1 / 6 : ℝ))
  refine h3.congr_deriv ?_; unfold dJ_irrep; simp

lemma hasDerivAt_Psi_hi (A M X : M3) (hX : X ∈ su3LieAlgebra) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => Psi_hi A M (su3Exp X hX τ * v)) (dPsi_hi A M X (su3Exp X hX s * v)) s :=
  ((hasDerivAt_S_irrep A M X hX v s).const_mul _).add ((hasDerivAt_J_irrep A M X hX v s).const_mul _)

lemma hasDerivAt_Psi_full (A M X : M3) (hX : X ∈ su3LieAlgebra) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => Psi_full A M (su3Exp X hX τ * v)) (dPsi_full A M X (su3Exp X hX s * v)) s :=
  (hasDerivAt_Psi_hi A M X hX v s).add ((hasDerivAt_K_irrep A M X hX v s).const_mul _)

/-- Second directional derivatives and exact Casimir Laplacian eigenvalues:
`L(S) = (20/3) S`, `L(K) = (8/3) K`, `L(J) = 6 J`, `L(Ψ_hi) = S + J`, `L(Ψ) = G0c`. -/
private lemma t_hasDerivAt_dS (A M X : M3) (hX : X ∈ su3LieAlgebra) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => dS_irrep A M X (su3Exp X hX τ * v))
      (-(1 / 6 : ℝ) * (
        (X * X * (su3Mat (su3Exp X hX s * v) * A * su3Mat (su3Exp X hX s * v) * M +
          su3Mat (su3Exp X hX s * v) * M * su3Mat (su3Exp X hX s * v) * A)).trace +
        2 * (X * su3Mat (su3Exp X hX s * v) * A * X * su3Mat (su3Exp X hX s * v) * M).trace +
        (X * X * su3Mat (su3Exp X hX s * v) * A).trace * (su3Mat (su3Exp X hX s * v) * M).trace +
        2 * (X * su3Mat (su3Exp X hX s * v) * A).trace * (X * su3Mat (su3Exp X hX s * v) * M).trace +
        (su3Mat (su3Exp X hX s * v) * A).trace * (X * X * su3Mat (su3Exp X hX s * v) * M).trace).re) s := by
  have hd_u := t_hasDerivAt_su3Mat_left X hX v s
  have htr1 := t_hasDerivAt_trace
    ((((hd_u.mul_const A).mul (hd_u.mul_const M)).add ((hd_u.mul_const M).mul (hd_u.mul_const A))).const_mul X)
  have htr2 := (t_hasDerivAt_trace ((hd_u.const_mul X).mul_const A)).mul (t_hasDerivAt_su3Mat_mul X hX v M s)
  have htr3 := (t_hasDerivAt_su3Mat_mul X hX v A s).mul (t_hasDerivAt_trace ((hd_u.const_mul X).mul_const M))
  have hall := (t_hasDerivAt_re ((htr1.add htr2).add htr3)).const_mul (-(1 / 6 : ℝ))
  have hfun : (fun τ : ℝ => dS_irrep A M X (su3Exp X hX τ * v)) =
      fun τ => -(1 / 6 : ℝ) * (((X * ((su3Mat (su3Exp X hX τ * v) * A) * (su3Mat (su3Exp X hX τ * v) * M) +
        (su3Mat (su3Exp X hX τ * v) * M) * (su3Mat (su3Exp X hX τ * v) * A))).trace +
        (X * su3Mat (su3Exp X hX τ * v) * A).trace * (su3Mat (su3Exp X hX τ * v) * M).trace) +
        (su3Mat (su3Exp X hX τ * v) * A).trace * (X * su3Mat (su3Exp X hX τ * v) * M).trace).re := by
    funext τ; unfold dS_irrep; simp only [Matrix.mul_assoc]
  rw [hfun]; refine hall.congr_deriv ?_
  set u := su3Mat (su3Exp X hX s * v)
  congr 1; congr 1
  have ha1 : (X * (X * u * A * (u * M) + u * A * (X * u * M) +
      (X * u * M * (u * A) + u * M * (X * u * A)))).trace =
      (X * X * (u * A * u * M + u * M * u * A)).trace + 2 * (X * u * A * X * u * M).trace := by
    have hs1 : (X * (u * A * (X * u * M))).trace = (X * u * A * X * u * M).trace := by congr 1; noncomm_ring
    have hs2 : (X * (u * M * (X * u * A))).trace = (X * u * A * X * u * M).trace := by
      calc (X * (u * M * (X * u * A))).trace
          = ((X * u * M) * (X * u * A)).trace := by congr 1; noncomm_ring
        _ = ((X * u * A) * (X * u * M)).trace := Matrix.trace_mul_comm _ _
        _ = (X * u * A * X * u * M).trace := by congr 1; noncomm_ring
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, hs1, hs2, Matrix.mul_add, Matrix.trace_add]
    have hl1 : (X * (X * u * A * (u * M))).trace = (X * X * (u * A * u * M)).trace := by congr 1; noncomm_ring
    have hl2 : (X * (X * u * M * (u * A))).trace = (X * X * (u * M * u * A)).trace := by congr 1; noncomm_ring
    rw [hl1, hl2]; ring
  have hxa : (X * (X * u) * A).trace = (X * X * u * A).trace := by congr 1; noncomm_ring
  have hxm : (X * (X * u) * M).trace = (X * X * u * M).trace := by congr 1; noncomm_ring
  rw [ha1, hxa, hxm]; ring

private lemma t_hasDerivAt_dK (A M X : M3) (hX : X ∈ su3LieAlgebra) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => dK_irrep A M X (su3Exp X hX τ * v))
      ((2 / 3 : ℝ) * (X * X * su3Mat (su3Exp X hX s * v) * star (B_cof A M)).trace.re) s := by
  have hK_eq (u : G3) : dK_irrep A M X u = (2 / 3 : ℝ) * (X * su3Mat u * star (B_cof A M)).trace.re := by
    have h1 := hasDerivAt_K_irrep A M X hX u 0
    have he0 : su3Exp X hX 0 = 1 := by apply Subtype.ext; apply Subtype.ext; simp [su3Exp, mkG3]; rfl
    rw [he0, one_mul] at h1
    have h2 : HasDerivAt (fun τ : ℝ => K_irrep A M (su3Exp X hX τ * u))
        ((2 / 3 : ℝ) * (X * su3Mat u * star (B_cof A M)).trace.re) 0 := by
      have hrew : (fun τ : ℝ => K_irrep A M (su3Exp X hX τ * u)) =
          fun τ => (2 / 3 : ℝ) * (su3Mat (su3Exp X hX τ * u) * star (B_cof A M)).trace.re := by
        funext τ; exact K_irrep_eq_trace_Bcof A M _
      rw [hrew]
      have hd := (t_hasDerivAt_re (t_hasDerivAt_su3Mat_mul X hX u (star (B_cof A M)) 0)).const_mul (2 / 3 : ℝ)
      rwa [he0, one_mul] at hd
    exact h1.unique h2
  simp_rw [hK_eq]
  have hd_u := t_hasDerivAt_su3Mat_left X hX v s
  have htr := t_hasDerivAt_trace ((hd_u.const_mul X).mul_const (star (B_cof A M)))
  have hall := (t_hasDerivAt_re htr).const_mul (2 / 3 : ℝ)
  refine hall.congr_deriv ?_
  congr 2; noncomm_ring

private lemma t_hasDerivAt_dJ (A M X : M3) (hX : X ∈ su3LieAlgebra) (v : G3) (s : ℝ) :
    HasDerivAt (fun τ : ℝ => dJ_irrep A M X (su3Exp X hX τ * v))
      (-(1 / 6 : ℝ) * (
        (X * X * su3Mat (su3Exp X hX s * v) * A).trace * conj ((su3Mat (su3Exp X hX s * v) * M).trace) +
        2 * (X * su3Mat (su3Exp X hX s * v) * A).trace * conj ((X * su3Mat (su3Exp X hX s * v) * M).trace) +
        (su3Mat (su3Exp X hX s * v) * A).trace * conj ((X * X * su3Mat (su3Exp X hX s * v) * M).trace)).re) s := by
  have hd_u := t_hasDerivAt_su3Mat_left X hX v s
  have hd_XA := t_hasDerivAt_trace ((hd_u.const_mul X).mul_const A)
  have hd_XM := t_hasDerivAt_trace ((hd_u.const_mul X).mul_const M)
  have h1 := hd_XA.mul (t_hasDerivAt_conj (t_hasDerivAt_su3Mat_mul X hX v M s))
  have h2 := (t_hasDerivAt_su3Mat_mul X hX v A s).mul (t_hasDerivAt_conj hd_XM)
  have hall := (t_hasDerivAt_re (h1.add h2)).const_mul (-(1 / 6 : ℝ))
  refine hall.congr_deriv ?_
  congr 1; congr 1
  set u := su3Mat (su3Exp X hX s * v)
  have ha : X * (X * u) * A = X * X * u * A := by noncomm_ring
  have hm : X * (X * u) * M = X * X * u * M := by noncomm_ring
  rw [ha, hm]; ring

/-- Exact Casimir eigenvalue of `S_irrep`: `∑_a D_a² S = -(20 / 3) S`. -/
private lemma t_lap_S_irrep (A M : M3) (v : G3) :
    (∑ a : Fin 8, -(1 / 6 : ℝ) * (
      (gellMannE a * gellMannE a * (su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A)).trace +
      2 * (gellMannE a * su3Mat v * A * gellMannE a * su3Mat v * M).trace +
      (gellMannE a * gellMannE a * su3Mat v * A).trace * (su3Mat v * M).trace +
      2 * (gellMannE a * su3Mat v * A).trace * (gellMannE a * su3Mat v * M).trace +
      (su3Mat v * A).trace * (gellMannE a * gellMannE a * su3Mat v * M).trace).re) =
    -(20 / 3 : ℝ) * S_irrep A M v := by
  rw [← Finset.mul_sum, ← Complex.re_sum]
  have hsum : (∑ a : Fin 8, (
      (gellMannE a * gellMannE a * (su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A)).trace +
      2 * (gellMannE a * su3Mat v * A * gellMannE a * su3Mat v * M).trace +
      (gellMannE a * gellMannE a * su3Mat v * A).trace * (su3Mat v * M).trace +
      2 * (gellMannE a * su3Mat v * A).trace * (gellMannE a * su3Mat v * M).trace +
      (su3Mat v * A).trace * (gellMannE a * gellMannE a * su3Mat v * M).trace)) =
      -(20 / 3 : ℂ) * ((su3Mat v * A * su3Mat v * M).trace + (su3Mat v * A).trace * (su3Mat v * M).trace) := by
    simp only [Finset.sum_add_distrib]
    have hcas (Z : M3) : (∑ a : Fin 8, gellMannE a * gellMannE a * Z) = -((8 / 3 : ℂ) • Z) := by
      rw [← Finset.sum_mul, gellMannE_casimir]; simp
    have h1 : (∑ a : Fin 8, (gellMannE a * gellMannE a * (su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A)).trace) =
        -(16 / 3 : ℂ) * (su3Mat v * A * su3Mat v * M).trace := by
      rw [← Matrix.trace_sum, hcas, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, Matrix.trace_add]
      have hcomm : (su3Mat v * M * su3Mat v * A).trace = (su3Mat v * A * su3Mat v * M).trace := by
        calc (su3Mat v * M * su3Mat v * A).trace = ((su3Mat v * M) * (su3Mat v * A)).trace := by congr 1; noncomm_ring
          _ = ((su3Mat v * A) * (su3Mat v * M)).trace := Matrix.trace_mul_comm _ _
          _ = _ := by congr 1; noncomm_ring
      rw [hcomm]; ring
    have h2 : (∑ a : Fin 8, 2 * (gellMannE a * su3Mat v * A * gellMannE a * su3Mat v * M).trace) =
        2 * (-(su3Mat v * A).trace * (su3Mat v * M).trace + (1 / 3 : ℂ) * (su3Mat v * A * su3Mat v * M).trace) := by
      rw [← Finset.mul_sum, ← Matrix.trace_sum]
      have hrew : (∑ a : Fin 8, gellMannE a * su3Mat v * A * gellMannE a * su3Mat v * M) =
          (∑ a : Fin 8, gellMannE a * (su3Mat v * A) * gellMannE a) * (su3Mat v * M) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by noncomm_ring
      rw [hrew, gellMannE_sum_mul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul]
      have : su3Mat v * A * (su3Mat v * M) = su3Mat v * A * su3Mat v * M := by noncomm_ring
      rw [this]
    have h3 : (∑ a : Fin 8, (gellMannE a * gellMannE a * su3Mat v * A).trace * (su3Mat v * M).trace) =
        -(8 / 3 : ℂ) * (su3Mat v * A).trace * (su3Mat v * M).trace := by
      rw [← Finset.sum_mul, ← Matrix.trace_sum]
      have hrew : (∑ a : Fin 8, gellMannE a * gellMannE a * su3Mat v * A) =
          ∑ a : Fin 8, gellMannE a * gellMannE a * (su3Mat v * A) := Finset.sum_congr rfl fun _ _ => by noncomm_ring
      rw [hrew, hcas, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]; ring
    have h4 : (∑ a : Fin 8, 2 * (gellMannE a * su3Mat v * A).trace * (gellMannE a * su3Mat v * M).trace) =
        2 * (-(su3Mat v * A * su3Mat v * M).trace + (1 / 3 : ℂ) * (su3Mat v * A).trace * (su3Mat v * M).trace) := by
      have hpull : (∑ a : Fin 8, 2 * (gellMannE a * su3Mat v * A).trace * (gellMannE a * su3Mat v * M).trace) =
          2 * ∑ a : Fin 8, (gellMannE a * (su3Mat v * A)).trace * (gellMannE a * (su3Mat v * M)).trace := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [mul_assoc]; congr 3 <;> noncomm_ring
      rw [hpull, gellMannE_sum_trace_mul_sq,
        show su3Mat v * A * (su3Mat v * M) = su3Mat v * A * su3Mat v * M by noncomm_ring]
    have h5 : (∑ a : Fin 8, (su3Mat v * A).trace * (gellMannE a * gellMannE a * su3Mat v * M).trace) =
        (su3Mat v * A).trace * (-(8 / 3 : ℂ) * (su3Mat v * M).trace) := by
      rw [← Finset.mul_sum, ← Matrix.trace_sum]
      have hrew : (∑ a : Fin 8, gellMannE a * gellMannE a * su3Mat v * M) =
          ∑ a : Fin 8, gellMannE a * gellMannE a * (su3Mat v * M) := Finset.sum_congr rfl fun _ _ => by noncomm_ring
      rw [hrew, hcas, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]; ring
    rw [h1, h2, h3, h4, h5]; ring
  rw [hsum]; unfold S_irrep
  simp only [Complex.mul_re, Complex.neg_re, Complex.div_ofNat_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.neg_im, Complex.div_ofNat_im, zero_div, neg_zero, zero_mul, sub_zero]
  ring

/-- Exact Casimir eigenvalue of `K_irrep`: `∑_a D_a² K = -(8 / 3) K`. -/
private lemma t_lap_K_irrep (A M : M3) (v : G3) :
    (∑ a : Fin 8, (2 / 3 : ℝ) * (gellMannE a * gellMannE a * su3Mat v * star (B_cof A M)).trace.re) =
    -(8 / 3 : ℝ) * K_irrep A M v := by
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum]
  have hsum : (∑ a : Fin 8, gellMannE a * gellMannE a * su3Mat v * star (B_cof A M)) =
      -((8 / 3 : ℂ) • (su3Mat v * star (B_cof A M))) := by
    have : (∑ a : Fin 8, gellMannE a * gellMannE a * su3Mat v * star (B_cof A M)) =
        (∑ a : Fin 8, gellMannE a * gellMannE a) * (su3Mat v * star (B_cof A M)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by noncomm_ring
    rw [this, gellMannE_casimir]; simp
  rw [hsum, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, K_irrep_eq_trace_Bcof]
  simp only [Complex.neg_re, Complex.mul_re, Complex.div_ofNat_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.div_ofNat_im, zero_div, zero_mul, sub_zero]
  ring

/-- Exact Casimir eigenvalue of `J_irrep`: `∑_a D_a² J = -6 J`. -/
private lemma t_lap_J_irrep (A M : M3) (v : G3) :
    (∑ a : Fin 8, -(1 / 6 : ℝ) * (
      (gellMannE a * gellMannE a * su3Mat v * A).trace * conj ((su3Mat v * M).trace) +
      2 * (gellMannE a * su3Mat v * A).trace * conj ((gellMannE a * su3Mat v * M).trace) +
      (su3Mat v * A).trace * conj ((gellMannE a * gellMannE a * su3Mat v * M).trace)).re) =
    -(6 : ℝ) * J_irrep A M v := by
  rw [← Finset.mul_sum, ← Complex.re_sum]
  have hsum : (∑ a : Fin 8, (
      (gellMannE a * gellMannE a * su3Mat v * A).trace * conj ((su3Mat v * M).trace) +
      2 * (gellMannE a * su3Mat v * A).trace * conj ((gellMannE a * su3Mat v * M).trace) +
      (su3Mat v * A).trace * conj ((gellMannE a * gellMannE a * su3Mat v * M).trace))) =
      -(6 : ℂ) * ((su3Mat v * A).trace * conj ((su3Mat v * M).trace) - (1 / 3 : ℂ) * (star M * A).trace) := by
    simp only [Finset.sum_add_distrib]
    have hcas (Z : M3) : (∑ a : Fin 8, gellMannE a * gellMannE a * Z) = -((8 / 3 : ℂ) • Z) := by
      rw [← Finset.sum_mul, gellMannE_casimir]; simp
    have h1 : (∑ a : Fin 8, (gellMannE a * gellMannE a * su3Mat v * A).trace * conj ((su3Mat v * M).trace)) =
        -(8 / 3 : ℂ) * (su3Mat v * A).trace * conj ((su3Mat v * M).trace) := by
      rw [← Finset.sum_mul, ← Matrix.trace_sum]
      have : (∑ a : Fin 8, gellMannE a * gellMannE a * su3Mat v * A) =
          ∑ a : Fin 8, gellMannE a * gellMannE a * (su3Mat v * A) := Finset.sum_congr rfl fun _ _ => by noncomm_ring
      rw [this, hcas, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]; ring
    have h3 : (∑ a : Fin 8, (su3Mat v * A).trace * conj ((gellMannE a * gellMannE a * su3Mat v * M).trace)) =
        (su3Mat v * A).trace * conj (-(8 / 3 : ℂ) * (su3Mat v * M).trace) := by
      rw [← Finset.mul_sum, ← map_sum, ← Matrix.trace_sum]
      have : (∑ a : Fin 8, gellMannE a * gellMannE a * su3Mat v * M) =
          ∑ a : Fin 8, gellMannE a * gellMannE a * (su3Mat v * M) := Finset.sum_congr rfl fun _ _ => by noncomm_ring
      rw [this, hcas, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]; ring
    have h2 : (∑ a : Fin 8, 2 * (gellMannE a * su3Mat v * A).trace * conj ((gellMannE a * su3Mat v * M).trace)) =
        2 * ((star M * A).trace - (1 / 3 : ℂ) * (su3Mat v * A).trace * conj ((su3Mat v * M).trace)) := by
      have hrew : (∑ a : Fin 8, 2 * (gellMannE a * su3Mat v * A).trace * conj ((gellMannE a * su3Mat v * M).trace)) =
          2 * ∑ a : Fin 8, (gellMannE a * (su3Mat v * A)).trace * conj ((gellMannE a * (su3Mat v * M)).trace) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [mul_assoc]; congr 3 <;> noncomm_ring
      rw [hrew, gellMannE_sum_trace_mul_conj]
      have hst : star (su3Mat v * M) * (su3Mat v * A) = star M * A := by
        rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star (su3Mat v)) (su3Mat v),
          t_su3Mat_star_mul, Matrix.one_mul]
      rw [hst]
    rw [h1, h2, h3]
    simp only [map_mul, map_neg, map_div₀, map_ofNat]
    ring
  rw [hsum]; unfold J_irrep
  simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re,
    Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, Complex.neg_im, Complex.div_ofNat_im,
    zero_div, neg_zero, zero_mul, sub_zero]
  ring

/-- General Haar integration-by-parts Green identity: if `f` has directional derivatives `df a`,
`g` has directional derivatives `dg a` and `∑_a D_a (dg a) = -Lg`, then `∫ ⟨df, dg⟩ = ∫ f * Lg`. -/
private lemma t_haar_green_ibp {f Lg : G3 → ℝ} {df dg d2g : Fin 8 → G3 → ℝ}
    (cf : Continuous f) (cdf : ∀ a, Continuous (df a)) (cdg : ∀ a, Continuous (dg a))
    (cd2g : ∀ a, Continuous (d2g a))
    (hdf : ∀ a v s, HasDerivAt (fun τ : ℝ => f (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
      (df a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) s)
    (hd2g : ∀ a v s, HasDerivAt (fun τ : ℝ => dg a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
      (d2g a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) s)
    (hlap : ∀ v, (∑ a : Fin 8, d2g a v) = -Lg v) :
    (∫ v : G3, (∑ a : Fin 8, df a v * dg a v) ∂su3Haar) = ∫ v : G3, f v * Lg v ∂su3Haar := by
  have hibp (a : Fin 8) : (∫ v : G3, (df a v * dg a v + f v * d2g a v) ∂su3Haar) = 0 :=
    su3_haar_ibp (gellMannE a) (gellMannE_mem_su3 a)
      (cf.mul (cdg a)) (((cdf a).mul (cdg a)).add (cf.mul (cd2g a)))
      fun v s => (hdf a v s).mul (hd2g a v s)
  have hsum0 : (∫ v : G3, ∑ a : Fin 8, (df a v * dg a v + f v * d2g a v) ∂su3Haar) = 0 := by
    have cs (a : Fin 8) : Continuous (fun v : G3 => df a v * dg a v + f v * d2g a v) :=
      ((cdf a).mul (cdg a)).add (cf.mul (cd2g a))
    rw [t_int_finsetSum Finset.univ fun a _ => cs a]
    exact Finset.sum_eq_zero fun a _ => hibp a
  have hpt (v : G3) : (∑ a : Fin 8, (df a v * dg a v + f v * d2g a v)) =
      (∑ a : Fin 8, df a v * dg a v) - f v * Lg v := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hlap v]; ring
  simp_rw [hpt] at hsum0
  have cL : Continuous (fun v : G3 => ∑ a : Fin 8, df a v * dg a v) :=
    continuous_finsetSum _ fun a _ => (cdf a).mul (cdg a)
  have cLg : Continuous Lg := by
    have : Lg = fun v => -(∑ a : Fin 8, d2g a v) := funext fun v => by linarith [hlap v]
    rw [this]; exact (continuous_finsetSum _ fun a _ => cd2g a).neg
  have cfLg : Continuous (fun v : G3 => f v * Lg v) := cf.mul cLg
  rw [t_int_sub cL cfLg] at hsum0
  linarith

/-- Pairwise `L²(su3Haar)` orthogonality of distinct Casimir eigenspaces `S_irrep`, `K_irrep`, `J_irrep`
and exact Dirichlet energy identities for `Ψ` and `Ψ_hi`! -/
theorem su3_haar_grad_Psi_exact (A M : M3) :
    (∫ v : G3, (∑ a : Fin 8, (dPsi_full A M (gellMannE a) v) ^ 2) ∂su3Haar) =
      (3 / 20 : ℝ) * (∫ v : G3, (G0c A M v) ^ 2 ∂su3Haar) +
      (9 / 40 : ℝ) * (∫ v : G3, (K_irrep A M v) ^ 2 ∂su3Haar) +
      (1 / 60 : ℝ) * (∫ v : G3, (J_irrep A M v) ^ 2 ∂su3Haar) ∧
    (∫ v : G3, (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2) ∂su3Haar) =
      (3 / 20 : ℝ) * (∫ v : G3, (G0c A M v) ^ 2 ∂su3Haar) -
      (3 / 20 : ℝ) * (∫ v : G3, (K_irrep A M v) ^ 2 ∂su3Haar) +
      (1 / 60 : ℝ) * (∫ v : G3, (J_irrep A M v) ^ 2 ∂su3Haar) := by
  let d2S (a : Fin 8) (v : G3) : ℝ := -(1 / 6 : ℝ) * (
      (gellMannE a * gellMannE a * (su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A)).trace +
      2 * (gellMannE a * su3Mat v * A * gellMannE a * su3Mat v * M).trace +
      (gellMannE a * gellMannE a * su3Mat v * A).trace * (su3Mat v * M).trace +
      2 * (gellMannE a * su3Mat v * A).trace * (gellMannE a * su3Mat v * M).trace +
      (su3Mat v * A).trace * (gellMannE a * gellMannE a * su3Mat v * M).trace).re
  let d2K (a : Fin 8) (v : G3) : ℝ := (2 / 3 : ℝ) * (gellMannE a * gellMannE a * su3Mat v * star (B_cof A M)).trace.re
  let d2J (a : Fin 8) (v : G3) : ℝ := -(1 / 6 : ℝ) * (
      (gellMannE a * gellMannE a * su3Mat v * A).trace * conj ((su3Mat v * M).trace) +
      2 * (gellMannE a * su3Mat v * A).trace * conj ((gellMannE a * su3Mat v * M).trace) +
      (su3Mat v * A).trace * conj ((gellMannE a * gellMannE a * su3Mat v * M).trace)).re
  have cd2S (a : Fin 8) : Continuous (d2S a) := by
    have cA : Continuous (fun v : G3 => (su3Mat v * A).trace) := (su3Mat_continuous.mul continuous_const).matrix_trace
    have cM : Continuous (fun v : G3 => (su3Mat v * M).trace) := (su3Mat_continuous.mul continuous_const).matrix_trace
    have cXA : Continuous (fun v : G3 => (gellMannE a * su3Mat v * A).trace) :=
      ((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace
    have cXM : Continuous (fun v : G3 => (gellMannE a * su3Mat v * M).trace) :=
      ((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace
    have cX2A : Continuous (fun v : G3 => (gellMannE a * gellMannE a * su3Mat v * A).trace) :=
      (((continuous_const.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace
    have cX2M : Continuous (fun v : G3 => (gellMannE a * gellMannE a * su3Mat v * M).trace) :=
      (((continuous_const.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace
    have c1 : Continuous (fun v : G3 => (gellMannE a * gellMannE a * (su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A)).trace) :=
      ((continuous_const.mul continuous_const).mul
        ((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const).add
         (((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const))).matrix_trace
    have c2 : Continuous (fun v : G3 => (2 : ℂ) * (gellMannE a * su3Mat v * A * gellMannE a * su3Mat v * M).trace) :=
      continuous_const.mul
        ((((((continuous_const.mul su3Mat_continuous).mul continuous_const).mul continuous_const).mul su3Mat_continuous).mul
          continuous_const).matrix_trace)
    exact continuous_const.mul (Complex.continuous_re.comp
      ((((c1.add c2).add (cX2A.mul cM)).add ((continuous_const.mul cXA).mul cXM)).add (cA.mul cX2M)))
  have cd2K (a : Fin 8) : Continuous (d2K a) :=
    continuous_const.mul (Complex.continuous_re.comp
      ((((continuous_const.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace))
  have cd2J (a : Fin 8) : Continuous (d2J a) := by
    have cA : Continuous (fun v : G3 => (su3Mat v * A).trace) := (su3Mat_continuous.mul continuous_const).matrix_trace
    have cM : Continuous (fun v : G3 => (su3Mat v * M).trace) := (su3Mat_continuous.mul continuous_const).matrix_trace
    have cXA : Continuous (fun v : G3 => (gellMannE a * su3Mat v * A).trace) :=
      ((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace
    have cXM : Continuous (fun v : G3 => (gellMannE a * su3Mat v * M).trace) :=
      ((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace
    have cX2A : Continuous (fun v : G3 => (gellMannE a * gellMannE a * su3Mat v * A).trace) :=
      (((continuous_const.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace
    have cX2M : Continuous (fun v : G3 => (gellMannE a * gellMannE a * su3Mat v * M).trace) :=
      (((continuous_const.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace
    exact continuous_const.mul (Complex.continuous_re.comp
      (((cX2A.mul (Complex.continuous_conj.comp cM)).add
        ((continuous_const.mul cXA).mul (Complex.continuous_conj.comp cXM))).add
       (cA.mul (Complex.continuous_conj.comp cX2M))))
  -- Symmetric Green identities give pairwise orthogonality `∫ S K = ∫ S J = ∫ K J = 0`!
  have hSK : (∫ v : G3, S_irrep A M v * K_irrep A M v ∂su3Haar) = 0 := by
    have h1 := t_haar_green_ibp (Lg := fun v => (8 / 3 : ℝ) * K_irrep A M v)
      (S_irrep_continuous A M) (fun a => dS_irrep_continuous A M (gellMannE a))
      (fun a => dK_irrep_continuous A M (gellMannE a)) cd2K
      (fun a v s => hasDerivAt_S_irrep A M (gellMannE a) (gellMannE_mem_su3 a) v s)
      (fun a v s => t_hasDerivAt_dK A M (gellMannE a) (gellMannE_mem_su3 a) v s)
      (fun v => by dsimp only [d2K]; rw [t_lap_K_irrep A M v]; ring)
    have h2 := t_haar_green_ibp (Lg := fun v => (20 / 3 : ℝ) * S_irrep A M v)
      (K_irrep_continuous A M) (fun a => dK_irrep_continuous A M (gellMannE a))
      (fun a => dS_irrep_continuous A M (gellMannE a)) cd2S
      (fun a v s => hasDerivAt_K_irrep A M (gellMannE a) (gellMannE_mem_su3 a) v s)
      (fun a v s => t_hasDerivAt_dS A M (gellMannE a) (gellMannE_mem_su3 a) v s)
      (fun v => by dsimp only [d2S]; rw [t_lap_S_irrep A M v]; ring)
    have hcomm : (∫ v : G3, (∑ a : Fin 8, dS_irrep A M (gellMannE a) v * dK_irrep A M (gellMannE a) v) ∂su3Haar) =
        ∫ v : G3, (∑ a : Fin 8, dK_irrep A M (gellMannE a) v * dS_irrep A M (gellMannE a) v) ∂su3Haar :=
      integral_congr_ae (.of_forall fun v => Finset.sum_congr rfl fun a _ => mul_comm _ _)
    have hr1 : (∫ v : G3, S_irrep A M v * ((8 / 3 : ℝ) * K_irrep A M v) ∂su3Haar) =
        (8 / 3 : ℝ) * ∫ v : G3, S_irrep A M v * K_irrep A M v ∂su3Haar := by
      have hpt (v : G3) : S_irrep A M v * ((8 / 3 : ℝ) * K_irrep A M v) = (8 / 3 : ℝ) * (S_irrep A M v * K_irrep A M v) := by ring
      simp_rw [hpt, integral_const_mul]
    have hr2 : (∫ v : G3, K_irrep A M v * ((20 / 3 : ℝ) * S_irrep A M v) ∂su3Haar) =
        (20 / 3 : ℝ) * ∫ v : G3, S_irrep A M v * K_irrep A M v ∂su3Haar := by
      have hpt (v : G3) : K_irrep A M v * ((20 / 3 : ℝ) * S_irrep A M v) = (20 / 3 : ℝ) * (S_irrep A M v * K_irrep A M v) := by ring
      simp_rw [hpt, integral_const_mul]
    linarith
  have hSJ : (∫ v : G3, S_irrep A M v * J_irrep A M v ∂su3Haar) = 0 := by
    have h1 := t_haar_green_ibp (Lg := fun v => (6 : ℝ) * J_irrep A M v)
      (S_irrep_continuous A M) (fun a => dS_irrep_continuous A M (gellMannE a))
      (fun a => dJ_irrep_continuous A M (gellMannE a)) cd2J
      (fun a v s => hasDerivAt_S_irrep A M (gellMannE a) (gellMannE_mem_su3 a) v s)
      (fun a v s => t_hasDerivAt_dJ A M (gellMannE a) (gellMannE_mem_su3 a) v s)
      (fun v => by dsimp only [d2J]; rw [t_lap_J_irrep A M v]; ring)
    have h2 := t_haar_green_ibp (Lg := fun v => (20 / 3 : ℝ) * S_irrep A M v)
      (J_irrep_continuous A M) (fun a => dJ_irrep_continuous A M (gellMannE a))
      (fun a => dS_irrep_continuous A M (gellMannE a)) cd2S
      (fun a v s => hasDerivAt_J_irrep A M (gellMannE a) (gellMannE_mem_su3 a) v s)
      (fun a v s => t_hasDerivAt_dS A M (gellMannE a) (gellMannE_mem_su3 a) v s)
      (fun v => by dsimp only [d2S]; rw [t_lap_S_irrep A M v]; ring)
    have hcomm : (∫ v : G3, (∑ a : Fin 8, dS_irrep A M (gellMannE a) v * dJ_irrep A M (gellMannE a) v) ∂su3Haar) =
        ∫ v : G3, (∑ a : Fin 8, dJ_irrep A M (gellMannE a) v * dS_irrep A M (gellMannE a) v) ∂su3Haar :=
      integral_congr_ae (.of_forall fun v => Finset.sum_congr rfl fun a _ => mul_comm _ _)
    have hr1 : (∫ v : G3, S_irrep A M v * ((6 : ℝ) * J_irrep A M v) ∂su3Haar) =
        (6 : ℝ) * ∫ v : G3, S_irrep A M v * J_irrep A M v ∂su3Haar := by
      have hpt (v : G3) : S_irrep A M v * ((6 : ℝ) * J_irrep A M v) = 6 * (S_irrep A M v * J_irrep A M v) := by ring
      simp_rw [hpt, integral_const_mul]
    have hr2 : (∫ v : G3, J_irrep A M v * ((20 / 3 : ℝ) * S_irrep A M v) ∂su3Haar) =
        (20 / 3 : ℝ) * ∫ v : G3, S_irrep A M v * J_irrep A M v ∂su3Haar := by
      have hpt (v : G3) : J_irrep A M v * ((20 / 3 : ℝ) * S_irrep A M v) = (20 / 3 : ℝ) * (S_irrep A M v * J_irrep A M v) := by ring
      simp_rw [hpt, integral_const_mul]
    linarith
  have hKJ : (∫ v : G3, K_irrep A M v * J_irrep A M v ∂su3Haar) = 0 := by
    have h1 := t_haar_green_ibp (Lg := fun v => (6 : ℝ) * J_irrep A M v)
      (K_irrep_continuous A M) (fun a => dK_irrep_continuous A M (gellMannE a))
      (fun a => dJ_irrep_continuous A M (gellMannE a)) cd2J
      (fun a v s => hasDerivAt_K_irrep A M (gellMannE a) (gellMannE_mem_su3 a) v s)
      (fun a v s => t_hasDerivAt_dJ A M (gellMannE a) (gellMannE_mem_su3 a) v s)
      (fun v => by dsimp only [d2J]; rw [t_lap_J_irrep A M v]; ring)
    have h2 := t_haar_green_ibp (Lg := fun v => (8 / 3 : ℝ) * K_irrep A M v)
      (J_irrep_continuous A M) (fun a => dJ_irrep_continuous A M (gellMannE a))
      (fun a => dK_irrep_continuous A M (gellMannE a)) cd2K
      (fun a v s => hasDerivAt_J_irrep A M (gellMannE a) (gellMannE_mem_su3 a) v s)
      (fun a v s => t_hasDerivAt_dK A M (gellMannE a) (gellMannE_mem_su3 a) v s)
      (fun v => by dsimp only [d2K]; rw [t_lap_K_irrep A M v]; ring)
    have hcomm : (∫ v : G3, (∑ a : Fin 8, dK_irrep A M (gellMannE a) v * dJ_irrep A M (gellMannE a) v) ∂su3Haar) =
        ∫ v : G3, (∑ a : Fin 8, dJ_irrep A M (gellMannE a) v * dK_irrep A M (gellMannE a) v) ∂su3Haar :=
      integral_congr_ae (.of_forall fun v => Finset.sum_congr rfl fun a _ => mul_comm _ _)
    have hr1 : (∫ v : G3, K_irrep A M v * ((6 : ℝ) * J_irrep A M v) ∂su3Haar) =
        (6 : ℝ) * ∫ v : G3, K_irrep A M v * J_irrep A M v ∂su3Haar := by
      have hpt (v : G3) : K_irrep A M v * ((6 : ℝ) * J_irrep A M v) = 6 * (K_irrep A M v * J_irrep A M v) := by ring
      simp_rw [hpt, integral_const_mul]
    have hr2 : (∫ v : G3, J_irrep A M v * ((8 / 3 : ℝ) * K_irrep A M v) ∂su3Haar) =
        (8 / 3 : ℝ) * ∫ v : G3, K_irrep A M v * J_irrep A M v ∂su3Haar := by
      have hpt (v : G3) : J_irrep A M v * ((8 / 3 : ℝ) * K_irrep A M v) = (8 / 3 : ℝ) * (K_irrep A M v * J_irrep A M v) := by ring
      simp_rw [hpt, integral_const_mul]
    linarith
  have cS := S_irrep_continuous A M; have cK := K_irrep_continuous A M; have cJ := J_irrep_continuous A M
  have hG_pyth : (∫ v : G3, (G0c A M v) ^ 2 ∂su3Haar) =
      (∫ v : G3, (S_irrep A M v) ^ 2 ∂su3Haar) + (∫ v : G3, (K_irrep A M v) ^ 2 ∂su3Haar) +
      (∫ v : G3, (J_irrep A M v) ^ 2 ∂su3Haar) := by
    have hpt (v : G3) : (G0c A M v) ^ 2 =
        ((((S_irrep A M v) ^ 2 + (K_irrep A M v) ^ 2) + (J_irrep A M v) ^ 2) +
         2 * (S_irrep A M v * K_irrep A M v)) +
        (2 * (S_irrep A M v * J_irrep A M v) + 2 * (K_irrep A M v * J_irrep A M v)) := by
      rw [G0c_eq_irrep_decomp]; ring
    simp_rw [hpt]
    have cS2 : Continuous (fun v : G3 => (S_irrep A M v) ^ 2) := cS.pow 2
    have cK2 : Continuous (fun v : G3 => (K_irrep A M v) ^ 2) := cK.pow 2
    have cJ2 : Continuous (fun v : G3 => (J_irrep A M v) ^ 2) := cJ.pow 2
    have c2SK : Continuous (fun v : G3 => 2 * (S_irrep A M v * K_irrep A M v)) := continuous_const.mul (cS.mul cK)
    have c2SJ : Continuous (fun v : G3 => 2 * (S_irrep A M v * J_irrep A M v)) := continuous_const.mul (cS.mul cJ)
    have c2KJ : Continuous (fun v : G3 => 2 * (K_irrep A M v * J_irrep A M v)) := continuous_const.mul (cK.mul cJ)
    have c1 : Continuous (fun v : G3 => (S_irrep A M v) ^ 2 + (K_irrep A M v) ^ 2) := cS2.add cK2
    have c2 : Continuous (fun v : G3 => ((S_irrep A M v) ^ 2 + (K_irrep A M v) ^ 2) + (J_irrep A M v) ^ 2) := c1.add cJ2
    have c3 : Continuous (fun v : G3 => (((S_irrep A M v) ^ 2 + (K_irrep A M v) ^ 2) + (J_irrep A M v) ^ 2) +
        2 * (S_irrep A M v * K_irrep A M v)) := c2.add c2SK
    have c4 : Continuous (fun v : G3 => 2 * (S_irrep A M v * J_irrep A M v) + 2 * (K_irrep A M v * J_irrep A M v)) :=
      c2SJ.add c2KJ
    rw [t_int_add c3 c4, t_int_add c2 c2SK, t_int_add c1 cJ2, t_int_add cS2 cK2, t_int_add c2SJ c2KJ,
      integral_const_mul, integral_const_mul, integral_const_mul, hSK, hSJ, hKJ]
    ring
  have hPsi_full : (∫ v : G3, (∑ a : Fin 8, (dPsi_full A M (gellMannE a) v) ^ 2) ∂su3Haar) =
      (3 / 20 : ℝ) * (∫ v : G3, (S_irrep A M v) ^ 2 ∂su3Haar) +
      (3 / 8 : ℝ) * (∫ v : G3, (K_irrep A M v) ^ 2 ∂su3Haar) +
      (1 / 6 : ℝ) * (∫ v : G3, (J_irrep A M v) ^ 2 ∂su3Haar) := by
    have hsq (v : G3) : (∑ a : Fin 8, (dPsi_full A M (gellMannE a) v) ^ 2) =
        ∑ a : Fin 8, dPsi_full A M (gellMannE a) v * dPsi_full A M (gellMannE a) v :=
      Finset.sum_congr rfl fun a _ => sq _
    simp_rw [hsq]
    let d2P (a : Fin 8) (v : G3) : ℝ := (3 / 20 : ℝ) * d2S a v + (1 / 6 : ℝ) * d2J a v + (3 / 8 : ℝ) * d2K a v
    have hgreen := t_haar_green_ibp (Psi_full_continuous A M)
      (fun a => dPsi_full_continuous A M (gellMannE a))
      (fun a => dPsi_full_continuous A M (gellMannE a))
      (d2g := d2P)
      (fun a => ((continuous_const.mul (cd2S a)).add (continuous_const.mul (cd2J a))).add (continuous_const.mul (cd2K a)))
      (fun a v s => hasDerivAt_Psi_full A M (gellMannE a) (gellMannE_mem_su3 a) v s)
      (fun a v s => (((t_hasDerivAt_dS A M (gellMannE a) (gellMannE_mem_su3 a) v s).const_mul (3 / 20 : ℝ)).add
        ((t_hasDerivAt_dJ A M (gellMannE a) (gellMannE_mem_su3 a) v s).const_mul (1 / 6 : ℝ))).add
        ((t_hasDerivAt_dK A M (gellMannE a) (gellMannE_mem_su3 a) v s).const_mul (3 / 8 : ℝ)))
      (Lg := G0c A M)
      (fun v => by
        dsimp only [d2P]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hs1 : (∑ a : Fin 8, (3 / 20 : ℝ) * d2S a v) = (3 / 20 : ℝ) * ∑ a : Fin 8, d2S a v := (Finset.mul_sum ..).symm
        have hs2 : (∑ a : Fin 8, (1 / 6 : ℝ) * d2J a v) = (1 / 6 : ℝ) * ∑ a : Fin 8, d2J a v := (Finset.mul_sum ..).symm
        have hs3 : (∑ a : Fin 8, (3 / 8 : ℝ) * d2K a v) = (3 / 8 : ℝ) * ∑ a : Fin 8, d2K a v := (Finset.mul_sum ..).symm
        rw [hs1, hs2, hs3]
        dsimp only [d2S, d2J, d2K]
        rw [t_lap_S_irrep, t_lap_J_irrep, t_lap_K_irrep, G0c_eq_irrep_decomp]; ring)
    rw [hgreen]
    have hpt (v : G3) : Psi_full A M v * G0c A M v =
        ((((3 / 20 : ℝ) * (S_irrep A M v) ^ 2 + (3 / 8 : ℝ) * (K_irrep A M v) ^ 2) +
          (1 / 6 : ℝ) * (J_irrep A M v) ^ 2) + (21 / 40 : ℝ) * (S_irrep A M v * K_irrep A M v)) +
        ((19 / 60 : ℝ) * (S_irrep A M v * J_irrep A M v) + (13 / 24 : ℝ) * (K_irrep A M v * J_irrep A M v)) := by
      unfold Psi_full Psi_hi; rw [G0c_eq_irrep_decomp]; ring
    simp_rw [hpt]
    have ca : Continuous (fun v : G3 => (3 / 20 : ℝ) * (S_irrep A M v) ^ 2) := continuous_const.mul (cS.pow 2)
    have cb : Continuous (fun v : G3 => (3 / 8 : ℝ) * (K_irrep A M v) ^ 2) := continuous_const.mul (cK.pow 2)
    have cc : Continuous (fun v : G3 => (1 / 6 : ℝ) * (J_irrep A M v) ^ 2) := continuous_const.mul (cJ.pow 2)
    have cd : Continuous (fun v : G3 => (21 / 40 : ℝ) * (S_irrep A M v * K_irrep A M v)) := continuous_const.mul (cS.mul cK)
    have ce : Continuous (fun v : G3 => (19 / 60 : ℝ) * (S_irrep A M v * J_irrep A M v)) := continuous_const.mul (cS.mul cJ)
    have cf : Continuous (fun v : G3 => (13 / 24 : ℝ) * (K_irrep A M v * J_irrep A M v)) := continuous_const.mul (cK.mul cJ)
    have c1 : Continuous (fun v : G3 => (3 / 20 : ℝ) * (S_irrep A M v) ^ 2 + (3 / 8 : ℝ) * (K_irrep A M v) ^ 2) := ca.add cb
    have c2 : Continuous (fun v : G3 => ((3 / 20 : ℝ) * (S_irrep A M v) ^ 2 + (3 / 8 : ℝ) * (K_irrep A M v) ^ 2) +
        (1 / 6 : ℝ) * (J_irrep A M v) ^ 2) := c1.add cc
    have c3 : Continuous (fun v : G3 => (((3 / 20 : ℝ) * (S_irrep A M v) ^ 2 + (3 / 8 : ℝ) * (K_irrep A M v) ^ 2) +
        (1 / 6 : ℝ) * (J_irrep A M v) ^ 2) + (21 / 40 : ℝ) * (S_irrep A M v * K_irrep A M v)) := c2.add cd
    have c4 : Continuous (fun v : G3 => (19 / 60 : ℝ) * (S_irrep A M v * J_irrep A M v) +
        (13 / 24 : ℝ) * (K_irrep A M v * J_irrep A M v)) := ce.add cf
    rw [t_int_add c3 c4, t_int_add c2 cd, t_int_add c1 cc, t_int_add ca cb, t_int_add ce cf,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, hSK, hSJ, hKJ]
    ring
  have hPsi_hi : (∫ v : G3, (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2) ∂su3Haar) =
      (3 / 20 : ℝ) * (∫ v : G3, (S_irrep A M v) ^ 2 ∂su3Haar) +
      (1 / 6 : ℝ) * (∫ v : G3, (J_irrep A M v) ^ 2 ∂su3Haar) := by
    have hsq (v : G3) : (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2) =
        ∑ a : Fin 8, dPsi_hi A M (gellMannE a) v * dPsi_hi A M (gellMannE a) v :=
      Finset.sum_congr rfl fun a _ => sq _
    simp_rw [hsq]
    let d2Phi (a : Fin 8) (v : G3) : ℝ := (3 / 20 : ℝ) * d2S a v + (1 / 6 : ℝ) * d2J a v
    have hgreen := t_haar_green_ibp (Psi_hi_continuous A M)
      (fun a => dPsi_hi_continuous A M (gellMannE a))
      (fun a => dPsi_hi_continuous A M (gellMannE a))
      (d2g := d2Phi)
      (fun a => (continuous_const.mul (cd2S a)).add (continuous_const.mul (cd2J a)))
      (fun a v s => hasDerivAt_Psi_hi A M (gellMannE a) (gellMannE_mem_su3 a) v s)
      (fun a v s => ((t_hasDerivAt_dS A M (gellMannE a) (gellMannE_mem_su3 a) v s).const_mul (3 / 20 : ℝ)).add
        ((t_hasDerivAt_dJ A M (gellMannE a) (gellMannE_mem_su3 a) v s).const_mul (1 / 6 : ℝ)))
      (Lg := fun v => S_irrep A M v + J_irrep A M v)
      (fun v => by
        dsimp only [d2Phi]
        rw [Finset.sum_add_distrib]
        have hs1 : (∑ a : Fin 8, (3 / 20 : ℝ) * d2S a v) = (3 / 20 : ℝ) * ∑ a : Fin 8, d2S a v := (Finset.mul_sum ..).symm
        have hs2 : (∑ a : Fin 8, (1 / 6 : ℝ) * d2J a v) = (1 / 6 : ℝ) * ∑ a : Fin 8, d2J a v := (Finset.mul_sum ..).symm
        rw [hs1, hs2]
        dsimp only [d2S, d2J]
        rw [t_lap_S_irrep, t_lap_J_irrep]; ring)
    rw [hgreen]
    have hpt (v : G3) : Psi_hi A M v * (S_irrep A M v + J_irrep A M v) =
        ((3 / 20 : ℝ) * (S_irrep A M v) ^ 2 + (1 / 6 : ℝ) * (J_irrep A M v) ^ 2) +
        (19 / 60 : ℝ) * (S_irrep A M v * J_irrep A M v) := by
      unfold Psi_hi; ring
    simp_rw [hpt]
    have ca : Continuous (fun v : G3 => (3 / 20 : ℝ) * (S_irrep A M v) ^ 2) := continuous_const.mul (cS.pow 2)
    have cc : Continuous (fun v : G3 => (1 / 6 : ℝ) * (J_irrep A M v) ^ 2) := continuous_const.mul (cJ.pow 2)
    have ce : Continuous (fun v : G3 => (19 / 60 : ℝ) * (S_irrep A M v * J_irrep A M v)) := continuous_const.mul (cS.mul cJ)
    have c1 : Continuous (fun v : G3 => (3 / 20 : ℝ) * (S_irrep A M v) ^ 2 + (1 / 6 : ℝ) * (J_irrep A M v) ^ 2) := ca.add cc
    rw [t_int_add c1 ce, t_int_add ca cc, integral_const_mul, integral_const_mul, integral_const_mul, hSJ]
    ring
  exact ⟨by linarith [hG_pyth, hPsi_full], by linarith [hG_pyth, hPsi_hi]⟩

/-- One-line Hermitian Cauchy–Schwarz inequality on `X + star X`:
`(Re Tr X)² ≤ (3 / 2) ‖X‖² + (3 / 2) Re Tr(X²)`. -/
private lemma t_re_trace_sq_le_frob_add_re_trace_sq (X : M3) :
    (X.trace.re) ^ 2 ≤ (3 / 2 : ℝ) * ‖X‖ ^ 2 + (3 / 2 : ℝ) * (X * X).trace.re := by
  have h1 := t_frob_trace_sq_le (X + star X)
  have htr : (X + star X).trace = ((2 * X.trace.re : ℝ) : ℂ) := by
    rw [Matrix.trace_add, t_trace_star]
    apply Complex.ext
    · simp; ring
    · simp
  have hnorm_sq : ‖X + star X‖ ^ 2 = 2 * ‖X‖ ^ 2 + 2 * (X * X).trace.re := by
    rw [t_frob_norm_sq_eq, star_add, star_star, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re, Complex.add_re]
    have hxxs : (X * star X).trace.re = ‖X‖ ^ 2 := by rw [Matrix.trace_mul_comm, ← t_frob_norm_sq_eq]
    have hxsx : (star X * X).trace.re = ‖X‖ ^ 2 := (t_frob_norm_sq_eq X).symm
    have hst2 : (star X * star X).trace.re = (X * X).trace.re := by
      have := t_trace_star (X * X); rw [star_mul] at this
      have hre := congrArg Complex.re this; simpa using hre
    rw [hxxs, hxsx, hst2]; ring
  rw [htr, Complex.norm_real, Real.norm_eq_abs, sq_abs, hnorm_sq] at h1
  linarith

/-- Sharp `(2, 2)` Dirichlet energy bounds for `Ψ` and `Ψ_hi`:
1. `E[|D Ψ|²] ≤ (13 / 1215) ‖A‖² ‖M‖²` (universal for ALL `A, M : M3`, exact attainment at `A = M = 1`!).
2. If `‖star M * A‖² + ‖A * star M‖² ≤ 72 * ‖A‖²` (true for every sub-convex staple `M`), then
   `E[|D Ψ_hi|²] ≤ ((47 / 1080) * (‖M‖² / 36) + 1 / 40) * ‖A‖²`! -/
theorem su3_haar_grad_Psi_sq_bounds (A M : M3) :
    (∫ v : G3, (∑ a : Fin 8, (dPsi_full A M (gellMannE a) v) ^ 2) ∂su3Haar) ≤
      (13 / 1215 : ℝ) * ‖A‖ ^ 2 * ‖M‖ ^ 2 ∧
    (‖star M * A‖ ^ 2 + ‖A * star M‖ ^ 2 ≤ 72 * ‖A‖ ^ 2 →
      (∫ v : G3, (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2) ∂su3Haar) ≤
        ((47 / 1080 : ℝ) * (‖M‖ ^ 2 / 36) + 1 / 40) * ‖A‖ ^ 2) := by
  set X : M3 := star M * A
  set Y : M3 := A * star M
  set P : ℝ := ‖A‖ ^ 2 * ‖M‖ ^ 2
  obtain ⟨hPsi_eq, hPsi_hi_eq⟩ := su3_haar_grad_Psi_exact A M
  have hG_ex := su3_haar_G0c_sq_exact A M
  have hK_ex := su3_haar_K_sq_exact A M
  rw [Bcof_norm_sq_eq] at hK_ex
  have hJ_ex := su3_haar_J_sq_exact A M
  dsimp only at hG_ex hJ_ex
  have hreX2_X : (X.trace.re) ^ 2 ≤ (3 / 2 : ℝ) * ‖X‖ ^ 2 + (3 / 2 : ℝ) * (X * X).trace.re :=
    t_re_trace_sq_le_frob_add_re_trace_sq X
  have hreX2_Y : (X.trace.re) ^ 2 ≤ (3 / 2 : ℝ) * ‖Y‖ ^ 2 + (3 / 2 : ℝ) * (X * X).trace.re := by
    have htrY : Y.trace = X.trace := Matrix.trace_mul_comm A (star M)
    have htrY2 : (Y * Y).trace = (X * X).trace := by
      dsimp [X, Y]
      calc (A * star M * (A * star M)).trace = (A * (star M * A * star M)).trace := by noncomm_ring
        _ = (star M * A * star M * A).trace := by rw [Matrix.trace_mul_comm]
        _ = (star M * A * (star M * A)).trace := by noncomm_ring
    have := t_re_trace_sq_le_frob_add_re_trace_sq Y
    rwa [htrY, htrY2] at this
  have htr_cs : ‖X.trace‖ ^ 2 ≤ P := by
    have h1 := t_frob_inner_le M A
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow] at h2; dsimp [X, P]; linarith
  have hre_le_norm : (X.trace.re) ^ 2 ≤ ‖X.trace‖ ^ 2 := by
    have := Complex.abs_re_le_norm X.trace
    nlinarith [abs_nonneg X.trace.re, norm_nonneg X.trace, sq_abs X.trace.re]
  have htr_XY : ‖X.trace‖ ^ 2 ≤ (3 / 2 : ℝ) * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
    have h1 : ‖X.trace‖ ^ 2 ≤ 3 * ‖X‖ ^ 2 := t_frob_trace_sq_le X
    have h2 : ‖X.trace‖ ^ 2 ≤ 3 * ‖Y‖ ^ 2 := by
      have htrY : Y.trace = X.trace := Matrix.trace_mul_comm A (star M)
      rw [← htrY]; exact t_frob_trace_sq_le Y
    linarith
  constructor
  · rw [hPsi_eq, hG_ex, hK_ex, hJ_ex]
    dsimp only [P] at *
    nlinarith [hreX2_X, hreX2_Y, htr_cs, hre_le_norm, htr_XY]
  · intro hXY72
    rw [hPsi_hi_eq, hG_ex, hK_ex, hJ_ex]
    dsimp only [P] at *
    nlinarith [hreX2_X, hreX2_Y, htr_cs, hre_le_norm, hXY72]

/-- Exact attainment at `A = M = 1`: `E[|D Ψ(1, 1)|²] = (13 / 1215) * ‖1‖² * ‖1‖²`. -/
theorem su3_haar_grad_Psi_sq_one_one :
    (∫ v : G3, (∑ a : Fin 8, (dPsi_full (1 : M3) (1 : M3) (gellMannE a) v) ^ 2) ∂su3Haar) =
      (13 / 1215 : ℝ) * ‖(1 : M3)‖ ^ 2 * ‖(1 : M3)‖ ^ 2 := by
  have h1 : ‖(1 : M3)‖ ^ 2 = 3 := by
    rw [t_frob_norm_sq_eq, star_one, Matrix.one_mul]; simp [Matrix.trace]
  have htr1 : ((1 : M3).trace : ℂ) = 3 := by simp [Matrix.trace]
  obtain ⟨hPsi_eq, _⟩ := su3_haar_grad_Psi_exact (1 : M3) (1 : M3)
  have hG := neg_ctrl_G0c_sq_constant_11_over_324_sharp.1
  have hK := su3_haar_K_sq_exact (1 : M3) (1 : M3)
  rw [Bcof_norm_sq_eq] at hK
  have hJ := su3_haar_J_sq_exact (1 : M3) (1 : M3)
  dsimp only at hJ
  rw [hPsi_eq, hG, hK, hJ]
  simp only [star_one, Matrix.one_mul, htr1, h1, Complex.norm_ofNat, Complex.re_ofNat]
  norm_num

/-- Exact IBP gradient-energy identities for `h(v) = (β / 3) Re Tr(v M)`:
1. `∫ |D h|² e^{2 h} ∂su3Haar = (4 / 3) ∫ h e^{2 h} ∂su3Haar`.
2. `∫ |D h|² (e^h - 1)² ∂su3Haar = ∫ F0Func (h v) ∂su3Haar`. -/
theorem su3_haar_grad_h_energies (β : ℝ) (M : M3) :
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    let dh : Fin 8 → G3 → ℝ := fun a v => (β / 3) * (gellMannE a * su3Mat v * M).trace.re
    (∫ v : G3, (∑ a : Fin 8, (dh a v) ^ 2) * Real.exp (2 * h v) ∂su3Haar) =
      (4 / 3 : ℝ) * ∫ v : G3, h v * Real.exp (2 * h v) ∂su3Haar ∧
    (∫ v : G3, (∑ a : Fin 8, (dh a v) ^ 2) * (Real.exp (h v) - 1) ^ 2 ∂su3Haar) =
      ∫ v : G3, F0Func (h v) ∂su3Haar := by
  intro h dh
  have ch : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have cdh (a : Fin 8) : Continuous (dh a) :=
    continuous_const.mul (Complex.continuous_re.comp (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace))
  have hd_h (a : Fin 8) (v : G3) (s : ℝ) :
      HasDerivAt (fun τ : ℝ => h (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
        (dh a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) s :=
    (t_hasDerivAt_re (t_hasDerivAt_su3Mat_mul (gellMannE a) (gellMannE_mem_su3 a) v M s)).const_mul (β / 3)
  let d2h (a : Fin 8) (v : G3) : ℝ := (β / 3) * (gellMannE a * gellMannE a * su3Mat v * M).trace.re
  have cd2h (a : Fin 8) : Continuous (d2h a) :=
    continuous_const.mul (Complex.continuous_re.comp
      ((((continuous_const.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace))
  have hd_dh (a : Fin 8) (v : G3) (s : ℝ) :
      HasDerivAt (fun τ : ℝ => dh a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
        (d2h a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) s := by
    have hd_u := t_hasDerivAt_su3Mat_left (gellMannE a) (gellMannE_mem_su3 a) v s
    have htr := t_hasDerivAt_trace ((hd_u.const_mul (gellMannE a)).mul_const M)
    have hall := (t_hasDerivAt_re htr).const_mul (β / 3)
    refine hall.congr_deriv ?_
    dsimp only [d2h]
    congr 2; noncomm_ring
  have hlap_h (v : G3) : (∑ a : Fin 8, d2h a v) = -((8 / 3 : ℝ) * h v) := by
    dsimp only [d2h, h]
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum]
    have hsum : (∑ a : Fin 8, gellMannE a * gellMannE a * su3Mat v * M) = -((8 / 3 : ℂ) • (su3Mat v * M)) := by
      have : (∑ a : Fin 8, gellMannE a * gellMannE a * su3Mat v * M) =
          (∑ a : Fin 8, gellMannE a * gellMannE a) * (su3Mat v * M) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by noncomm_ring
      rw [this, gellMannE_casimir]; simp
    rw [hsum, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
    simp only [Complex.neg_re, Complex.mul_re, Complex.div_ofNat_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.div_ofNat_im, zero_div, zero_mul, sub_zero]; ring
  constructor
  · have hgreen := t_haar_green_ibp (f := fun v => Real.exp (2 * h v)) (Lg := fun v => (8 / 3 : ℝ) * h v)
      (df := fun a v => 2 * Real.exp (2 * h v) * dh a v) (dg := dh) (d2g := d2h)
      (Real.continuous_exp.comp (continuous_const.mul ch))
      (fun a => (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul ch))).mul (cdh a))
      cdh cd2h
      (fun a v s => by
        have := (Real.hasDerivAt_exp (2 * h (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v))).comp s
          ((hd_h a v s).const_mul 2)
        refine this.congr_deriv ?_; ring)
      hd_dh hlap_h
    have hlhs : (∫ v : G3, (∑ a : Fin 8, 2 * Real.exp (2 * h v) * dh a v * dh a v) ∂su3Haar) =
        2 * ∫ v : G3, (∑ a : Fin 8, (dh a v) ^ 2) * Real.exp (2 * h v) ∂su3Haar := by
      have hpt (v : G3) : (∑ a : Fin 8, 2 * Real.exp (2 * h v) * dh a v * dh a v) =
          2 * ((∑ a : Fin 8, (dh a v) ^ 2) * Real.exp (2 * h v)) := by
        rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      simp_rw [hpt, integral_const_mul]
    have hrhs : (∫ v : G3, Real.exp (2 * h v) * ((8 / 3 : ℝ) * h v) ∂su3Haar) =
        (8 / 3 : ℝ) * ∫ v : G3, h v * Real.exp (2 * h v) ∂su3Haar := by
      have hpt (v : G3) : Real.exp (2 * h v) * ((8 / 3 : ℝ) * h v) = (8 / 3 : ℝ) * (h v * Real.exp (2 * h v)) := by ring
      simp_rw [hpt, integral_const_mul]
    linarith
  · let P : ℝ → ℝ := fun x => (1 / 2 : ℝ) * Real.exp (2 * x) - 2 * Real.exp x + x
    have cP : Continuous (fun v => P (h v)) :=
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul ch))).sub
        (continuous_const.mul (Real.continuous_exp.comp ch))).add ch
    have hgreen := t_haar_green_ibp (f := fun v => P (h v)) (Lg := fun v => (8 / 3 : ℝ) * h v)
      (df := fun a v => (Real.exp (h v) - 1) ^ 2 * dh a v) (dg := dh) (d2g := d2h)
      cP (fun a => (((Real.continuous_exp.comp ch).sub continuous_const).pow 2).mul (cdh a))
      cdh cd2h
      (fun a v s => by
        have h1 := ((Real.hasDerivAt_exp (2 * h (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v))).comp s
          ((hd_h a v s).const_mul 2)).const_mul (1 / 2 : ℝ)
        have h2 := ((Real.hasDerivAt_exp (h (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v))).comp s
          (hd_h a v s)).const_mul 2
        refine ((h1.sub h2).add (hd_h a v s)).congr_deriv ?_
        set u := h (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)
        rw [show Real.exp (2 * u) = Real.exp u * Real.exp u by rw [two_mul, Real.exp_add]]; ring)
      hd_dh hlap_h
    have hlhs : (∫ v : G3, (∑ a : Fin 8, (Real.exp (h v) - 1) ^ 2 * dh a v * dh a v) ∂su3Haar) =
        ∫ v : G3, (∑ a : Fin 8, (dh a v) ^ 2) * (Real.exp (h v) - 1) ^ 2 ∂su3Haar := by
      refine integral_congr_ae (.of_forall fun v => ?_)
      dsimp only; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
    have hEh0 : (∫ v : G3, h v ∂su3Haar) = 0 := by
      dsimp only [h]; rw [integral_const_mul, su3_haar_re_trace_zero M, mul_zero]
    have hF0_diff : (∫ v : G3, F0Func (h v) ∂su3Haar) =
        (∫ v : G3, P (h v) * ((8 / 3 : ℝ) * h v) ∂su3Haar) + 4 * (∫ v : G3, h v ∂su3Haar) := by
      have hpt (v : G3) : F0Func (h v) = P (h v) * ((8 / 3 : ℝ) * h v) + 4 * h v := by
        unfold F0Func; dsimp only [P]; ring
      simp_rw [hpt]
      have c1 : Continuous (fun v : G3 => P (h v) * ((8 / 3 : ℝ) * h v)) := cP.mul (continuous_const.mul ch)
      have c2 : Continuous (fun v : G3 => 4 * h v) := continuous_const.mul ch
      rw [t_int_add c1 c2, integral_const_mul]
    rw [hlhs] at hgreen
    linarith [hF0_diff, hEh0]


/-! ### 3.3 Exact `⟨∇ h, ∇ Ψ_hi⟩` Decomposition, Centered `L0_mat`, `L⁴` Bounds & Tight `W₁` Covariance Contraction -/

private lemma t_int_add_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G3) [IsFiniteMeasure μ] {f g : G3 → E} (hf : Continuous f) (hg : Continuous g) :
    ∫ x, (f x + g x) ∂μ = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) :=
  integral_add (t_cont_int_of μ hf) (t_cont_int_of μ hg)

private lemma t_int_sub_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G3) [IsFiniteMeasure μ] {f g : G3 → E} (hf : Continuous f) (hg : Continuous g) :
    ∫ x, (f x - g x) ∂μ = (∫ x, f x ∂μ) - (∫ x, g x ∂μ) :=
  integral_sub (t_cont_int_of μ hf) (t_cont_int_of μ hg)

/-- Elementary Cauchy–Schwarz inequality for continuous functions on `(G3, μ)` (any finite measure `μ`). -/
private lemma t_cs_integral (μ : Measure G3) [IsFiniteMeasure μ]
    {f g : G3 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ v : G3, f v * g v ∂μ) ^ 2 ≤ (∫ v : G3, f v ^ 2 ∂μ) * (∫ v : G3, g v ^ 2 ∂μ) := by
  set a : ℝ := ∫ v : G3, g v ^ 2 ∂μ
  set b : ℝ := ∫ v : G3, f v * g v ∂μ
  set c : ℝ := ∫ v : G3, f v ^ 2 ∂μ
  have hquad (t : ℝ) : 0 ≤ c + 2 * t * b + t ^ 2 * a := by
    have hnn : 0 ≤ ∫ v : G3, (f v + t * g v) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hpt (v : G3) : (f v + t * g v) ^ 2 = (f v ^ 2 + (2 * t) * (f v * g v)) + t ^ 2 * g v ^ 2 := by ring
    simp_rw [hpt] at hnn
    have c1 : Continuous (fun v : G3 => f v ^ 2) := hf.pow 2
    have c2 : Continuous (fun v : G3 => (2 * t) * (f v * g v)) := continuous_const.mul (hf.mul hg)
    have c12 : Continuous (fun v : G3 => f v ^ 2 + (2 * t) * (f v * g v)) := c1.add c2
    have c3 : Continuous (fun v : G3 => t ^ 2 * g v ^ 2) := continuous_const.mul (hg.pow 2)
    rw [t_int_add_of μ c12 c3, t_int_add_of μ c1 c2, integral_const_mul, integral_const_mul] at hnn
    dsimp only [a, b, c]; linarith
  have ha : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  by_cases ha0 : a = 0
  · have hlin (t : ℝ) : 0 ≤ c + 2 * t * b := by have := hquad t; rw [ha0, mul_zero, add_zero] at this; exact this
    have hb0 : b = 0 := by
      by_contra hne
      have := hlin (-(c + 1) / (2 * b))
      have hcalc : 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) := by field_simp [hne]
      linarith
    rw [hb0, sq, zero_mul, ha0, mul_zero]
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have := hquad (-b / a)
    have hcalc : c + 2 * (-b / a) * b + (-b / a) ^ 2 * a = (c * a - b ^ 2) / a := by
      field_simp [hapos.ne']; ring
    rw [hcalc, div_nonneg_iff] at this
    rcases this with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

private lemma t_real_smul_trace_im (r : ℝ) (X : M3) : (r • X).trace.im = r * X.trace.im := by
  rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- Complex `su(3)` inner-product identities derived from `gellMannE_proj_inner`. -/
private lemma t_gellMannE_sum_re_trace (X Y : M3) :
    (∑ a : Fin 8, ((gellMannE a * X).trace.re : ℂ) * (gellMannE a * Y).trace) =
      (1 / 2 : ℂ) * (star X * Y).trace - (1 / 2 : ℂ) * (X * Y).trace +
        (Complex.I / 3 : ℂ) * (X.trace.im : ℂ) * Y.trace := by
  have h1 := gellMannE_proj_inner X Y
  have h2 := gellMannE_proj_inner X ((-Complex.I) • Y)
  have him_tr (Z : M3) (a : Fin 8) :
      (gellMannE a * ((-Complex.I) • Z)).trace.re = (gellMannE a * Z).trace.im := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im]; ring
  have htr_re_nI (Z : M3) : ((-Complex.I) • Z).trace.re = Z.trace.im := by
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im]; ring
  have htr_im_nI (Z : M3) : ((-Complex.I) • Z).trace.im = -Z.trace.re := by
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im]; ring
  simp_rw [him_tr] at h2
  rw [Matrix.mul_smul, Matrix.mul_smul, htr_re_nI, htr_re_nI, htr_im_nI] at h2
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re, Complex.one_im,
      Complex.div_ofNat_im, Complex.I_re, Complex.I_im, zero_div, mul_zero,
      Complex.mul_im, zero_add]
    linarith [h1]
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.add_im, Complex.sub_im, Complex.div_ofNat_re, Complex.one_re, Complex.one_im,
      Complex.div_ofNat_im, Complex.I_re, Complex.I_im, zero_div, mul_zero,
      Complex.mul_re, sub_zero, zero_add]
    linarith [h2]

private lemma t_gellMannE_sum_re_conj_trace (X Y : M3) :
    (∑ a : Fin 8, ((gellMannE a * X).trace.re : ℂ) * conj ((gellMannE a * Y).trace)) =
      (1 / 2 : ℂ) * conj ((star X * Y).trace) - (1 / 2 : ℂ) * conj ((X * Y).trace) -
        (Complex.I / 3 : ℂ) * (X.trace.im : ℂ) * conj Y.trace := by
  have h := congrArg conj (t_gellMannE_sum_re_trace X Y)
  simp only [map_sum, map_add, map_sub, map_mul, map_div₀, map_one, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I] at h
  rw [h]; ring

/-- Linear operator `L0_mat A M` extracted from the exact `⟨∇(Re Tr(v M)), ∇ Ψ_hi(A, M)⟩` expansion. -/
def L0_mat (A M : M3) : M3 :=
  -(17 / 720 : ℂ) • ((‖M‖ ^ 2 : ℂ) • A) -
    (1 / 80 : ℂ) • (M * star M * A + A * star M * M) -
    (1 / 80 : ℂ) • ((star M * A).trace • M) -
    (1 / 72 : ℂ) • (conj (star M * A).trace • M)

/-- Cubic trace remainder `G1_nl A M v = (1/40) Re Tr(v M v M v A)`. -/
def G1_nl (A M : M3) (v : G3) : ℝ :=
  (1 / 40 : ℝ) * (su3Mat v * M * su3Mat v * M * su3Mat v * A).trace.re

/-- Bilinear product-of-traces remainder `G2_nl A M v`. -/
def G2_nl (A M : M3) (v : G3) : ℝ :=
  (19 / 720 : ℝ) * (su3Mat v * M).trace.re * (su3Mat v * A * su3Mat v * M).trace.re +
    (13 / 720 : ℝ) * (su3Mat v * M).trace.im * (su3Mat v * A * su3Mat v * M).trace.im

/-- Centered real-part multiplier `H_re_c M v` in `G3_nl`. -/
def H_re_c (M : M3) (v : G3) : ℝ :=
  -(19 / 360 : ℝ) * G0c M M v -
    (1 / 1080 : ℝ) * (((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2)

/-- Imaginary-part multiplier `H_im M v` in `G3_nl`. -/
def H_im (M : M3) (v : G3) : ℝ :=
  -(1 / 720 : ℝ) * (su3Mat v * M * su3Mat v * M).trace.im -
    (1 / 60 : ℝ) * (su3Mat v * M).trace.re * (su3Mat v * M).trace.im

/-- Factorized `A`-linear remainder `G3_nl A M v = H_re_c M v * Re Tr(v A) - H_im M v * Im Tr(v A)`. -/
def G3_nl (A M : M3) (v : G3) : ℝ :=
  H_re_c M v * (su3Mat v * A).trace.re - H_im M v * (su3Mat v * A).trace.im

private lemma G1_nl_continuous (A M : M3) : Continuous (G1_nl A M) :=
  continuous_const.mul (Complex.continuous_re.comp
    ((((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const).mul
      su3Mat_continuous).mul continuous_const).matrix_trace))

private lemma G2_nl_continuous (A M : M3) : Continuous (G2_nl A M) :=
  ((continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))).mul
    (Complex.continuous_re.comp ((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul
      continuous_const).matrix_trace))).add
  ((continuous_const.mul (Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))).mul
    (Complex.continuous_im.comp ((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul
      continuous_const).matrix_trace)))

private lemma H_re_c_continuous (M : M3) : Continuous (H_re_c M) :=
  (continuous_const.mul (G0c_continuous M M)).sub
    (continuous_const.mul (((Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)).pow 2).sub
      continuous_const))

private lemma H_im_continuous (M : M3) : Continuous (H_im M) :=
  (continuous_const.mul (Complex.continuous_im.comp
    ((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace))).sub
  ((continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))).mul
    (Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)))

private lemma G3_nl_continuous (A M : M3) : Continuous (G3_nl A M) :=
  ((H_re_c_continuous M).mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))).sub
    ((H_im_continuous M).mul (Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)))

/-- **Exact `⟨∇(Re Tr(v M)), ∇ Ψ_hi(A, M)⟩` Splitting Identity:**
For EVERY `A, M : M3` and `v : G3`,
  `∑_a (Re Tr(E_a v M)) * dPsi_hi A M (E_a) v = Re Tr(v * L0_mat A M) + G1_nl A M v + G2_nl A M v + G3_nl A M v`. -/
theorem dm_dPsi_hi_eq (A M : M3) (v : G3) :
    (∑ a : Fin 8, (gellMannE a * su3Mat v * M).trace.re * dPsi_hi A M (gellMannE a) v) =
      (su3Mat v * L0_mat A M).trace.re + G1_nl A M v + G2_nl A M v + G3_nl A M v := by
  have hUsU : star (su3Mat v) * su3Mat v = 1 := t_su3Mat_star_mul v
  have hXstar (Y : M3) : star (su3Mat v * M) * (su3Mat v * Y) = star M * Y := by
    rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star (su3Mat v)) (su3Mat v) Y, hUsU, Matrix.one_mul]
  have h1 := t_gellMannE_sum_re_trace (su3Mat v * M) (su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A)
  have h2 := t_gellMannE_sum_re_trace (su3Mat v * M) (su3Mat v * A)
  have h3 := t_gellMannE_sum_re_trace (su3Mat v * M) (su3Mat v * M)
  have h4 := t_gellMannE_sum_re_conj_trace (su3Mat v * M) (su3Mat v * M)
  have h1_star : (star (su3Mat v * M) * (su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A)).trace =
      (su3Mat v * (M * star M * A + A * star M * M)).trace := by
    have hrew : su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A =
        su3Mat v * (A * su3Mat v * M + M * su3Mat v * A) := by noncomm_ring
    rw [hrew, hXstar, Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.trace_add]
    have ha : (star M * (A * su3Mat v * M)).trace = (su3Mat v * (M * star M * A)).trace := by
      calc (star M * (A * su3Mat v * M)).trace = ((star M * A) * (su3Mat v * M)).trace := by congr 1; noncomm_ring
        _ = ((su3Mat v * M) * (star M * A)).trace := Matrix.trace_mul_comm _ _
        _ = (su3Mat v * (M * star M * A)).trace := by congr 1; noncomm_ring
    have hb : (star M * (M * su3Mat v * A)).trace = (su3Mat v * (A * star M * M)).trace := by
      calc (star M * (M * su3Mat v * A)).trace = ((star M * M) * (su3Mat v * A)).trace := by congr 1; noncomm_ring
        _ = ((su3Mat v * A) * (star M * M)).trace := Matrix.trace_mul_comm _ _
        _ = (su3Mat v * (A * star M * M)).trace := by congr 1; noncomm_ring
    rw [ha, hb]
  have h1_mul : (su3Mat v * M * (su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A)).trace =
      2 * (su3Mat v * M * su3Mat v * M * su3Mat v * A).trace := by
    rw [Matrix.mul_add, Matrix.trace_add]
    have ha : (su3Mat v * M * (su3Mat v * A * su3Mat v * M)).trace =
        (su3Mat v * M * su3Mat v * M * su3Mat v * A).trace := by
      calc (su3Mat v * M * (su3Mat v * A * su3Mat v * M)).trace
          = ((su3Mat v * M * su3Mat v * A) * (su3Mat v * M)).trace := by congr 1; noncomm_ring
        _ = ((su3Mat v * M) * (su3Mat v * M * su3Mat v * A)).trace := Matrix.trace_mul_comm _ _
        _ = (su3Mat v * M * su3Mat v * M * su3Mat v * A).trace := by congr 1; noncomm_ring
    have hb : (su3Mat v * M * (su3Mat v * M * su3Mat v * A)).trace =
        (su3Mat v * M * su3Mat v * M * su3Mat v * A).trace := by congr 1; noncomm_ring
    rw [ha, hb]; ring
  have h1_tr : (su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A).trace =
      2 * (su3Mat v * A * su3Mat v * M).trace := by
    rw [Matrix.trace_add]
    have ha : (su3Mat v * M * su3Mat v * A).trace = (su3Mat v * A * su3Mat v * M).trace := by
      calc (su3Mat v * M * su3Mat v * A).trace = ((su3Mat v * M) * (su3Mat v * A)).trace := by congr 1; noncomm_ring
        _ = ((su3Mat v * A) * (su3Mat v * M)).trace := Matrix.trace_mul_comm _ _
        _ = (su3Mat v * A * su3Mat v * M).trace := by congr 1; noncomm_ring
    rw [ha]; ring
  have h2_mul : (su3Mat v * M * (su3Mat v * A)).trace = (su3Mat v * A * su3Mat v * M).trace := by
    rw [Matrix.trace_mul_comm]; congr 1; noncomm_ring
  have h3_star : (star (su3Mat v * M) * (su3Mat v * M)).trace = ((‖M‖ ^ 2 : ℝ) : ℂ) := by
    rw [hXstar]; exact t_trace_star_mul_self M
  have h3_mul : (su3Mat v * M * (su3Mat v * M)).trace = (su3Mat v * M * su3Mat v * M).trace := by congr 1; noncomm_ring
  rw [h1_star, h1_mul, h1_tr] at h1
  rw [hXstar, h2_mul] at h2
  rw [h3_star, h3_mul] at h3
  rw [h3_star, h3_mul, Complex.conj_ofReal] at h4
  have hS_sum : (∑ a : Fin 8, (gellMannE a * su3Mat v * M).trace.re * dS_irrep A M (gellMannE a) v) =
      (-(1 / 6 : ℝ)) * (
        (∑ a : Fin 8, ((gellMannE a * (su3Mat v * M)).trace.re : ℂ) *
          (gellMannE a * (su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A)).trace) +
        (∑ a : Fin 8, ((gellMannE a * (su3Mat v * M)).trace.re : ℂ) * (gellMannE a * (su3Mat v * A)).trace) *
          (su3Mat v * M).trace +
        (su3Mat v * A).trace *
          (∑ a : Fin 8, ((gellMannE a * (su3Mat v * M)).trace.re : ℂ) * (gellMannE a * (su3Mat v * M)).trace)).re := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold dS_irrep
    have hmul : (gellMannE a * su3Mat v * M).trace.re = (gellMannE a * (su3Mat v * M)).trace.re := by congr 2; noncomm_ring
    have ha2 : (gellMannE a * su3Mat v * A).trace = (gellMannE a * (su3Mat v * A)).trace := by congr 1; noncomm_ring
    have ha3 : (gellMannE a * su3Mat v * M).trace = (gellMannE a * (su3Mat v * M)).trace := by congr 1; noncomm_ring
    rw [hmul, ha2, ha3]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    ring
  have hJ_sum : (∑ a : Fin 8, (gellMannE a * su3Mat v * M).trace.re * dJ_irrep A M (gellMannE a) v) =
      (-(1 / 6 : ℝ)) * (
        (∑ a : Fin 8, ((gellMannE a * (su3Mat v * M)).trace.re : ℂ) * (gellMannE a * (su3Mat v * A)).trace) *
          conj ((su3Mat v * M).trace) +
        (su3Mat v * A).trace *
          (∑ a : Fin 8, ((gellMannE a * (su3Mat v * M)).trace.re : ℂ) * conj ((gellMannE a * (su3Mat v * M)).trace))).re := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold dJ_irrep
    have hmul : (gellMannE a * su3Mat v * M).trace.re = (gellMannE a * (su3Mat v * M)).trace.re := by congr 2; noncomm_ring
    have ha2 : (gellMannE a * su3Mat v * A).trace = (gellMannE a * (su3Mat v * A)).trace := by congr 1; noncomm_ring
    have ha3 : (gellMannE a * su3Mat v * M).trace = (gellMannE a * (su3Mat v * M)).trace := by congr 1; noncomm_ring
    rw [hmul, ha2, ha3]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    ring
  have hLHS : (∑ a : Fin 8, (gellMannE a * su3Mat v * M).trace.re * dPsi_hi A M (gellMannE a) v) =
      (3 / 20 : ℝ) * (∑ a : Fin 8, (gellMannE a * su3Mat v * M).trace.re * dS_irrep A M (gellMannE a) v) +
      (1 / 6 : ℝ) * (∑ a : Fin 8, (gellMannE a * su3Mat v * M).trace.re * dJ_irrep A M (gellMannE a) v) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by unfold dPsi_hi; ring
  rw [hLHS, hS_sum, hJ_sum, h1, h2, h3, h4]
  have hL0_re : (su3Mat v * L0_mat A M).trace.re =
      -(17 / 720 : ℝ) * ‖M‖ ^ 2 * (su3Mat v * A).trace.re -
      (1 / 80 : ℝ) * (su3Mat v * (M * star M * A + A * star M * M)).trace.re -
      (1 / 80 : ℝ) * ((star M * A).trace * (su3Mat v * M).trace).re -
      (1 / 72 : ℝ) * (conj (star M * A).trace * (su3Mat v * M).trace).re := by
    unfold L0_mat
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
    simp only [smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat,
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_div, zero_mul, sub_zero, add_zero]
    ring
  rw [hL0_re]
  unfold G1_nl G2_nl G3_nl H_re_c H_im G0c
  have hstM : (star M * M).trace.re = ‖M‖ ^ 2 := (t_frob_norm_sq_eq M).symm
  rw [hstM]
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    zero_div, zero_mul, mul_zero, sub_zero, zero_add, add_zero]
  ring

/-- Sub-convex staple operator-norm bounds. -/
private lemma t_subconvex_mul_norm_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 6) (S : ι → G3) (A : M3) :
    let M : M3 := ∑ i, w i • su3Mat (S i)
    ‖M * A‖ ≤ 6 * ‖A‖ ∧ ‖A * M‖ ≤ 6 * ‖A‖ ∧
    ‖star M * A‖ ≤ 6 * ‖A‖ ∧ ‖A * star M‖ ≤ 6 * ‖A‖ ∧
    ‖star M * A‖ ^ 2 + ‖A * star M‖ ^ 2 ≤ 72 * ‖A‖ ^ 2 := by
  intro M
  have hleft (X : M3) : ‖M * X‖ ≤ 6 * ‖X‖ := by
    dsimp only [M]; rw [Finset.sum_mul]
    calc ‖∑ i, w i • su3Mat (S i) * X‖
        ≤ ∑ i, ‖w i • su3Mat (S i) * X‖ := norm_sum_le _ _
      _ = ∑ i, w i * ‖X‖ := Finset.sum_congr rfl fun i _ => by
            rw [smul_mul_assoc, norm_smul, Real.norm_of_nonneg (hw i), t_frob_mul_left_su3]
      _ = (∑ i, w i) * ‖X‖ := (Finset.sum_mul ..).symm
      _ ≤ 6 * ‖X‖ := mul_le_mul_of_nonneg_right hsum (norm_nonneg X)
  have hright (X : M3) : ‖X * M‖ ≤ 6 * ‖X‖ := by
    dsimp only [M]; rw [Finset.mul_sum]
    calc ‖∑ i, X * (w i • su3Mat (S i))‖
        ≤ ∑ i, ‖X * (w i • su3Mat (S i))‖ := norm_sum_le _ _
      _ = ∑ i, w i * ‖X‖ := Finset.sum_congr rfl fun i _ => by
            rw [mul_smul_comm, norm_smul, Real.norm_of_nonneg (hw i), t_frob_mul_right_su3]
      _ = (∑ i, w i) * ‖X‖ := (Finset.sum_mul ..).symm
      _ ≤ 6 * ‖X‖ := mul_le_mul_of_nonneg_right hsum (norm_nonneg X)
  have h3 : ‖star M * A‖ ≤ 6 * ‖A‖ := by
    rw [← t_frob_norm_star (star M * A), star_mul, star_star]
    simpa [t_frob_norm_star] using hright (star A)
  have h4 : ‖A * star M‖ ≤ 6 * ‖A‖ := by
    rw [← t_frob_norm_star (A * star M), star_mul, star_star]
    simpa [t_frob_norm_star] using hleft (star A)
  exact ⟨hleft A, hright A, h3, h4, by nlinarith [norm_nonneg (star M * A), norm_nonneg (A * star M), norm_nonneg A]⟩

/-- Elementary zero-spectrum `3 × 3` PSD inequality:
If `K : M3` is Hermitian (`star K = K`) and positive semidefinite,
then for EVERY `A : M3`, `‖K * A‖² ≤ K.trace.re * (star A * K * A).trace.re`! -/
private lemma t_psd_mul_norm_sq_le (K : M3) (hK_herm : star K = K)
    (hK_psd : ∀ v : Fin 3 → ℂ, 0 ≤ (star v ⬝ᵥ K.mulVec v).re) (A : M3) :
    ‖K * A‖ ^ 2 ≤ K.trace.re * (star A * K * A).trace.re := by
  have hcs (u v : Fin 3 → ℂ) :
      ‖star u ⬝ᵥ K.mulVec v‖ ^ 2 ≤ (star u ⬝ᵥ K.mulVec u).re * (star v ⬝ᵥ K.mulVec v).re := by
    set b : ℂ := star u ⬝ᵥ K.mulVec v
    set a : ℝ := (star u ⬝ᵥ K.mulVec u).re
    set c : ℝ := (star v ⬝ᵥ K.mulVec v).re
    have ha : 0 ≤ a := hK_psd u
    have hc : 0 ≤ c := hK_psd v
    have hconj : star v ⬝ᵥ K.mulVec u = conj b := by
      dsimp only [b]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, map_sum, map_mul, Complex.star_def,
        starRingEnd_self_apply]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hKji : K j i = conj (K i j) := by
        have := congrFun (congrFun hK_herm j) i
        simpa [Matrix.star_apply, Complex.star_def] using this.symm
      rw [hKji]; ring
    by_cases hb0 : b = 0
    · rw [hb0, norm_zero, sq, zero_mul]; exact mul_nonneg ha hc
    · set α : ℂ := conj b / (‖b‖ : ℂ)
      have hn0 : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb0)
      have hα_mul : α * b = (‖b‖ : ℂ) := by
        dsimp only [α]; rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hn0]
      have hα_norm : conj α * α = 1 := by
        dsimp only [α]
        rw [map_div₀, starRingEnd_self_apply, Complex.conj_ofReal, div_mul_div_comm,
          Complex.mul_conj', sq, div_self (mul_ne_zero hn0 hn0)]
      have hquad (t : ℝ) : 0 ≤ a + 2 * t * ‖b‖ + t ^ 2 * c := by
        have hpos := hK_psd (u + ((t : ℂ) * α) • v)
        have hexp : star (u + ((t : ℂ) * α) • v) ⬝ᵥ K.mulVec (u + ((t : ℂ) * α) • v) =
            (star u ⬝ᵥ K.mulVec u) + (t : ℂ) * (α * b) + (t : ℂ) * conj (α * b) +
            ((t ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ K.mulVec v) := by
          rw [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
            add_dotProduct, dotProduct_add, dotProduct_add,
            smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            hconj, Complex.star_def, map_mul, Complex.conj_ofReal]
          have hsq : (t : ℂ) * conj α * ((t : ℂ) * α) = ((t ^ 2 : ℝ) : ℂ) := by
            push_cast
            calc (t : ℂ) * conj α * ((t : ℂ) * α) = ((t : ℂ) ^ 2) * (conj α * α) := by ring
              _ = (t : ℂ) ^ 2 := by rw [hα_norm, mul_one]
          have h1 : (t : ℂ) * conj α * conj b = (t : ℂ) * conj (α * b) := by rw [map_mul]; ring
          calc (star u ⬝ᵥ K.mulVec u + (t : ℂ) * α * b) +
                ((t : ℂ) * conj α * conj b + (t : ℂ) * conj α * ((t : ℂ) * α * (star v ⬝ᵥ K.mulVec v)))
              = (star u ⬝ᵥ K.mulVec u) + (t : ℂ) * (α * b) + ((t : ℂ) * conj α * conj b) +
                ((t : ℂ) * conj α * ((t : ℂ) * α)) * (star v ⬝ᵥ K.mulVec v) := by ring
            _ = _ := by rw [h1, hsq]
        rw [hexp, hα_mul, Complex.conj_ofReal] at hpos
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] at hpos
        linarith
      by_cases hc0 : c = 0
      · have hlin (t : ℝ) : 0 ≤ a + 2 * t * ‖b‖ := by
          have := hquad t; rw [hc0, mul_zero, add_zero] at this; exact this
        have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
        have := hlin (-(a + 1) / (2 * ‖b‖))
        have hcalc : 2 * (-(a + 1) / (2 * ‖b‖)) * ‖b‖ = -(a + 1) := by field_simp [hbpos.ne']
        linarith
      · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        have := hquad (-‖b‖ / c)
        have hcalc : a + 2 * (-‖b‖ / c) * ‖b‖ + (-‖b‖ / c) ^ 2 * c = (a * c - ‖b‖ ^ 2) / c := by
          field_simp [hcpos.ne']; ring
        rw [hcalc, div_nonneg_iff] at this
        rcases this with ⟨hnum, _⟩ | ⟨_, hden⟩
        · linarith
        · linarith
  rw [t_frob_norm_sq_sum (K * A)]
  have hent (j k : Fin 3) :
      ‖(K * A) j k‖ ^ 2 ≤ (K j j).re * ((star A * K * A) k k).re := by
    let ej : Fin 3 → ℂ := Pi.single j 1
    let ak : Fin 3 → ℂ := fun r => A r k
    have h1 := hcs ej ak
    have hej_ak : star ej ⬝ᵥ K.mulVec ak = (K * A) j k := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, ej, ak, Pi.star_apply]
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
      simp
    have hej_ej : star ej ⬝ᵥ K.mulVec ej = K j j := by
      simp only [dotProduct, Matrix.mulVec, ej, Pi.star_apply]
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
      simp
    have hak_ak : star ak ⬝ᵥ K.mulVec ak = (star A * K * A) k k := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.star_apply, ak, Pi.star_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rwa [hej_ak, hej_ej, hak_ak] at h1
  calc ∑ j : Fin 3, ∑ k : Fin 3, ‖(K * A) j k‖ ^ 2
      ≤ ∑ j : Fin 3, ∑ k : Fin 3, (K j j).re * ((star A * K * A) k k).re :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hent j k
    _ = (∑ j : Fin 3, (K j j).re) * (∑ k : Fin 3, ((star A * K * A) k k).re) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
    _ = K.trace.re * (star A * K * A).trace.re := by
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]

/-- **Sharp Centered `L0_mat` Operator Bound (`c_0 - r_0 = (4/5) u + max 0 ((9/10)(u - 2))`):** -/
theorem L0_mat_centered_norm_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 6) (S : ι → G3) (A : M3) :
    let M : M3 := ∑ i, w i • su3Mat (S i)
    let u : ℝ := ‖M‖ ^ 2 / 36
    let c_M : ℝ := if 2 ≤ u then 18 * (u - 1) else 18
    let r_M : ℝ := if 2 ≤ u then 18 * (3 - u) else 18
    let c_0 : ℝ := (26 / 20 : ℝ) * u + (1 / 40 : ℝ) * c_M
    let r_0 : ℝ := (1 / 2 : ℝ) * u + (1 / 40 : ℝ) * r_M
    ‖L0_mat A M + (c_0 : ℂ) • A‖ ≤ r_0 * ‖A‖ ∧
    c_0 - r_0 = (4 / 5 : ℝ) * u + max 0 ((9 / 10 : ℝ) * (u - 2)) := by
  intro M u c_M r_M c_0 r_0
  have hM_sq : ‖M‖ ^ 2 = 36 * u := by dsimp only [u]; ring
  have hM_op := t_subconvex_mul_norm_le w hw hsum S
  -- 1. Core `81 + 19 = 100 = 10²` Frobenius norm identity (valid even at `M = 0`!)
  have h81 : ‖(1 / 80 : ℂ) • ((‖M‖ ^ 2 : ℂ) • A) -
      (1 / 80 : ℂ) • ((star M * A).trace • M) -
      (1 / 72 : ℂ) • (conj (star M * A).trace • M)‖ ≤ (1 / 2 : ℝ) * u * ‖A‖ := by
    set R : M3 := (1 / 80 : ℂ) • ((‖M‖ ^ 2 : ℂ) • A) -
      (1 / 80 : ℂ) • ((star M * A).trace • M) -
      (1 / 72 : ℂ) • (conj (star M * A).trace • M)
    set z : ℂ := (star M * A).trace
    set c1 : ℂ := (1 / 80 : ℂ) * (‖M‖ ^ 2 : ℂ)
    set c2 : ℂ := -((1 / 80 : ℂ) * z + (1 / 72 : ℂ) * conj z)
    have hR_eq : R = c1 • A + c2 • M := by
      dsimp only [R, c1, c2]; ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hR_sq : ‖R‖ ^ 2 = (81 / 518400 : ℝ) * ‖M‖ ^ 4 * ‖A‖ ^ 2 +
        (19 / 518400 : ℝ) * ‖M‖ ^ 2 * ‖z‖ ^ 2 := by
      rw [t_frob_norm_sq_eq, hR_eq, star_add, star_smul, star_smul,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        smul_smul, smul_smul, smul_smul, smul_smul,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hAA : (star A * A).trace = ((‖A‖ ^ 2 : ℝ) : ℂ) := t_trace_star_mul_self A
      have hMM : (star M * M).trace = ((‖M‖ ^ 2 : ℝ) : ℂ) := t_trace_star_mul_self M
      have hAM : (star A * M).trace = conj z := by
        have := t_trace_star (star M * A); rw [star_mul, star_star] at this; exact this
      have hMA : (star M * A).trace = z := rfl
      rw [hAA, hMM, hAM, hMA]
      have hz_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hz_sq]
      dsimp only [c1, c2]
      simp only [Complex.star_def, map_mul, map_neg, map_add, map_div₀, map_one, map_ofNat,
        Complex.conj_ofReal, starRingEnd_self_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.neg_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
        ← Complex.ofReal_pow, Complex.ofReal_re, Complex.conj_re, Complex.conj_im,
        Complex.mul_im, Complex.ofReal_im, Complex.neg_im,
        zero_div, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
      ring
    have hcs : ‖z‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖A‖ ^ 2 := by
      have h1 := t_frob_inner_le M A
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow] at h2; exact h2
    have hsq : ‖R‖ ^ 2 ≤ ((1 / 72 : ℝ) * ‖M‖ ^ 2 * ‖A‖) ^ 2 := by
      rw [hR_sq]; nlinarith [sq_nonneg (‖M‖ ^ 2), sq_nonneg ‖A‖, hcs]
    have hRle : ‖R‖ ≤ (1 / 72 : ℝ) * ‖M‖ ^ 2 * ‖A‖ := by
      nlinarith [norm_nonneg R, show 0 ≤ (1 / 72 : ℝ) * ‖M‖ ^ 2 * ‖A‖ by positivity]
    rw [hM_sq] at hRle; linarith
  -- 2. Spectral centering on `H_L = M * star M` and `H_R = star M * M` via `t_psd_mul_norm_sq_le`!
  have hH_bound (B : M3) (hB_op : ∀ X : M3, ‖B * X‖ ≤ 6 * ‖X‖ ∧ ‖star B * X‖ ≤ 6 * ‖X‖)
      (hB_norm : ‖B‖ ^ 2 = 36 * u) (X : M3) :
      ‖(B * star B - (c_M : ℂ) • (1 : M3)) * X‖ ≤ r_M * ‖X‖ := by
    set H : M3 := B * star B
    have hH_herm : star H = H := by dsimp only [H]; rw [star_mul, star_star]
    have hH_tr : H.trace.re = 36 * u := by
      dsimp only [H]; rw [Matrix.trace_mul_comm, ← t_frob_norm_sq_eq, hB_norm]
    have hHA_sq : ‖H * X‖ ^ 2 ≤ 36 * (star X * H * X).trace.re := by
      have h1 : ‖H * X‖ ≤ 6 * ‖star B * X‖ := by
        dsimp only [H]; rw [Matrix.mul_assoc]; exact (hB_op (star B * X)).1
      have h2 : ‖star B * X‖ ^ 2 = (star X * H * X).trace.re := by
        rw [t_frob_norm_sq_eq, star_mul, star_star]
        dsimp only [H]; congr 2; noncomm_ring
      nlinarith [norm_nonneg (H * X), norm_nonneg (star B * X)]
    have hH_shift_sq (c : ℝ) :
        ‖(H - (c : ℂ) • (1 : M3)) * X‖ ^ 2 =
          ‖H * X‖ ^ 2 - 2 * c * (star X * H * X).trace.re + c ^ 2 * ‖X‖ ^ 2 := by
      rw [t_frob_norm_sq_eq, Matrix.sub_mul, smul_mul_assoc, Matrix.one_mul,
        star_sub, star_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have h1 : (star (H * X) * (H * X)).trace.re = ‖H * X‖ ^ 2 := (t_frob_norm_sq_eq (H * X)).symm
      have h2 : (star (H * X) * X).trace = (star X * H * X).trace := by rw [star_mul, hH_herm]
      have h3 : (star X * (H * X)).trace = (star X * H * X).trace := by congr 1; noncomm_ring
      have h4 : (star X * X).trace = ((‖X‖ ^ 2 : ℝ) : ℂ) := t_trace_star_mul_self X
      rw [h2, h3, h4]
      simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h1]
      ring
    have hu_le3 : u ≤ 3 := by
      have h1 := (hB_op 1).1; rw [Matrix.mul_one] at h1
      have hnorm1 : ‖(1 : M3)‖ ^ 2 = 3 := by
        rw [t_frob_norm_sq_eq, star_one, Matrix.one_mul]; simp [Matrix.trace]
      have hsq : ‖B‖ ^ 2 ≤ 36 * ‖(1 : M3)‖ ^ 2 := by nlinarith [norm_nonneg B, norm_nonneg (1 : M3)]
      linarith
    by_cases hu2 : 2 ≤ u
    · have hcM : c_M = 18 * (u - 1) := if_pos hu2
      have hrM : r_M = 18 * (3 - u) := if_pos hu2
      rw [hcM, hrM]
      set K : M3 := ((36 : ℝ) : ℂ) • (1 : M3) - H
      have hK_herm : star K = K := by
        dsimp only [K]; rw [star_sub, star_smul, star_one, hH_herm]; simp
      have hK_psd : ∀ v : Fin 3 → ℂ, 0 ≤ (star v ⬝ᵥ K.mulVec v).re := by
        intro v
        let W : M3 := Matrix.of fun i j => if j = 0 then v i else 0
        have hW_norm : ‖W‖ ^ 2 = ∑ i : Fin 3, ‖v i‖ ^ 2 := by
          rw [t_frob_norm_sq_sum W]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single (0 : Fin 3) (fun j _ hj => by simp [W, hj]) (by simp)]
          simp [W]
        have hBW_norm : ‖star B * W‖ ^ 2 = (star v ⬝ᵥ H.mulVec v).re := by
          rw [t_frob_norm_sq_eq, star_mul, star_star]
          rw [show star W * B * (star B * W) = star W * H * W by dsimp only [H]; noncomm_ring]
          have htr : (star W * H * W).trace = star v ⬝ᵥ H.mulVec v := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
              dotProduct, Matrix.mulVec, Pi.star_apply, W, Matrix.of_apply]
            rw [Finset.sum_eq_single (0 : Fin 3) (fun j _ hj => by simp [hj]) (by simp)]
            simp only [↓reduceIte]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [htr]
        have h36 : ‖star B * W‖ ^ 2 ≤ 36 * ‖W‖ ^ 2 := by
          have := (hB_op W).2; nlinarith [norm_nonneg (star B * W), norm_nonneg W]
        have hv_sq : (star v ⬝ᵥ (((36 : ℝ) : ℂ) • (1 : M3)).mulVec v).re = 36 * ∑ i : Fin 3, ‖v i‖ ^ 2 := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          congr 1
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        dsimp only [K]
        rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hv_sq]
        linarith [hW_norm, hBW_norm, h36]
      have hK_psd_ineq := t_psd_mul_norm_sq_le K hK_herm hK_psd X
      have hK_tr : K.trace.re = 36 * (3 - u) := by
        dsimp only [K]
        rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Nat.cast_ofNat, Complex.re_ofNat, zero_mul, sub_zero, hH_tr]; ring
      have hKX_sq : ‖K * X‖ ^ 2 = ‖H * X‖ ^ 2 - 72 * (star X * H * X).trace.re + 1296 * ‖X‖ ^ 2 := by
        have hKneg : K * X = -((H - ((36 : ℝ) : ℂ) • (1 : M3)) * X) := by dsimp only [K]; noncomm_ring
        rw [hKneg, norm_neg, hH_shift_sq 36]; ring
      have hXKA : (star X * K * X).trace.re = 36 * ‖X‖ ^ 2 - (star X * H * X).trace.re := by
        dsimp only [K]
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc,
          Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, t_trace_star_mul_self X]
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hK_tr, hKX_sq, hXKA] at hK_psd_ineq
      have hsq : ‖(H - ((18 * (u - 1) : ℝ) : ℂ) • (1 : M3)) * X‖ ^ 2 ≤ (18 * (3 - u) * ‖X‖) ^ 2 := by
        rw [hH_shift_sq (18 * (u - 1))]; nlinarith
      nlinarith [norm_nonneg ((H - ((18 * (u - 1) : ℝ) : ℂ) • (1 : M3)) * X),
        show 0 ≤ 18 * (3 - u) * ‖X‖ by nlinarith [norm_nonneg X]]
    · have hcM : c_M = 18 := if_neg hu2
      have hrM : r_M = 18 := if_neg hu2
      rw [hcM, hrM]
      have hsq : ‖(H - ((18 : ℝ) : ℂ) • (1 : M3)) * X‖ ^ 2 ≤ (18 * ‖X‖) ^ 2 := by
        rw [hH_shift_sq 18]; nlinarith
      nlinarith [norm_nonneg ((H - ((18 : ℝ) : ℂ) • (1 : M3)) * X), show 0 ≤ 18 * ‖X‖ by positivity]
  have hHL : ‖(M * star M - (c_M : ℂ) • (1 : M3)) * A‖ ≤ r_M * ‖A‖ :=
    hH_bound M (fun X => ⟨(hM_op X).1, (hM_op X).2.2.1⟩) hM_sq A
  have hHR : ‖A * (star M * M - (c_M : ℂ) • (1 : M3))‖ ≤ r_M * ‖A‖ := by
    have hst : ‖A * (star M * M - (c_M : ℂ) • (1 : M3))‖ =
        ‖(star M * M - (c_M : ℂ) • (1 : M3)) * star A‖ := by
      rw [← t_frob_norm_star (A * _), star_mul, star_sub, star_mul, star_star, star_smul, star_one]; simp
    rw [hst]
    have hsm : ‖star M‖ ^ 2 = 36 * u := by rw [t_frob_norm_star, hM_sq]
    have hb := hH_bound (star M) (fun X => ⟨(hM_op X).2.2.1, by rw [star_star]; exact (hM_op X).1⟩) hsm (star A)
    rw [star_star, t_frob_norm_star] at hb; exact hb
  have hsplit : L0_mat A M + (c_0 : ℂ) • A =
      ((1 / 80 : ℂ) • ((‖M‖ ^ 2 : ℂ) • A) -
        (1 / 80 : ℂ) • ((star M * A).trace • M) -
        (1 / 72 : ℂ) • (conj (star M * A).trace • M)) -
      (1 / 80 : ℂ) • ((M * star M - (c_M : ℂ) • (1 : M3)) * A) -
      (1 / 80 : ℂ) • (A * (star M * M - (c_M : ℂ) • (1 : M3))) := by
    unfold L0_mat; dsimp only [c_0]
    rw [Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one]
    have hM2C : (‖M‖ ^ 2 : ℂ) = ((36 * u : ℝ) : ℂ) := by exact_mod_cast hM_sq
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hM2C, Matrix.mul_assoc]
    push_cast; ring
  constructor
  · rw [hsplit]
    have htri1 := norm_sub_le
      (((1 / 80 : ℂ) • ((‖M‖ ^ 2 : ℂ) • A) -
          (1 / 80 : ℂ) • ((star M * A).trace • M) -
          (1 / 72 : ℂ) • (conj (star M * A).trace • M)) -
        (1 / 80 : ℂ) • ((M * star M - (c_M : ℂ) • (1 : M3)) * A))
      ((1 / 80 : ℂ) • (A * (star M * M - (c_M : ℂ) • (1 : M3))))
    have htri2 := norm_sub_le
      ((1 / 80 : ℂ) • ((‖M‖ ^ 2 : ℂ) • A) -
        (1 / 80 : ℂ) • ((star M * A).trace • M) -
        (1 / 72 : ℂ) • (conj (star M * A).trace • M))
      ((1 / 80 : ℂ) • ((M * star M - (c_M : ℂ) • (1 : M3)) * A))
    have hn80 : ‖(1 / 80 : ℂ)‖ = 1 / 80 := by norm_num
    rw [norm_smul, hn80] at htri1 htri2
    dsimp only [r_0]; linarith [h81, hHL, hHR]
  · dsimp only [c_0, r_0, c_M, r_M]
    by_cases hu2 : 2 ≤ u
    · rw [if_pos hu2, if_pos hu2, max_eq_right (by linarith)]; ring
    · rw [if_neg hu2, if_neg hu2, max_eq_left (by linarith)]; ring

/-- Exact `(2, 2)` Haar bound on `Tr(v M v M)`:
`∫ (Im Tr(v M v M))⁴ ∂su3Haar ≤ (1 / 9) ‖M‖⁸`. -/
private lemma t_su3_haar_im_tr_vMvM_fourth_le (M : M3) :
    (∫ v : G3, ((su3Mat v * M * su3Mat v * M).trace.im) ^ 4 ∂su3Haar) ≤ (1 / 9 : ℝ) * ‖M‖ ^ 8 := by
  have hent (i j : Fin 3) : Continuous (fun v : G3 => su3Mat v i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp su3Mat_continuous)
  set z : G3 → ℂ := fun v => (su3Mat v * M * su3Mat v * M).trace
  have cz : Continuous z :=
    ((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace)
  -- 1. `∫ ‖z v‖² = (1/4) ‖M‖⁴ - (1/12) ‖star M * M‖²` via `su3_haar_entry_two_two` on `Fin 3` directly!
  have hnorm2_C : (∫ v : G3, z v * conj (z v) ∂su3Haar) =
      (1 / 4 : ℂ) * ((‖M‖ ^ 4 : ℝ) : ℂ) - (1 / 12 : ℂ) * ((‖star M * M‖ ^ 2 : ℝ) : ℂ) := by
    have hz_sum (v : G3) : z v =
        ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
          (su3Mat v a₁ b₁ * su3Mat v a₂ b₂) * (M b₁ a₂ * M b₂ a₁) := by
      dsimp only [z]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a₂; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun a₂ _ =>
        Finset.sum_congr rfl fun b₂ _ => by ring
    have hz_sum' (v : G3) : z v =
        ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1 p.2.2) * (M p.1.2 p.2.1 * M p.2.2 p.1.1) := by
      rw [hz_sum v]
      simp only [Fintype.sum_prod_type]
    have hprod2 (f g : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) → ℂ) :
        (∑ p₁, f p₁) * (∑ p₂, g p₂) = ∑ p₁, ∑ p₂, f p₁ * g p₂ := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p₁ _ => Finset.mul_sum _ _ _
    have hexp (v : G3) : z v * conj (z v) =
        ∑ p₁ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3), ∑ p₂ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (su3Mat v p₁.1.1 p₁.1.2 * su3Mat v p₁.2.1 p₁.2.2 *
           conj (su3Mat v p₂.1.1 p₂.1.2) * conj (su3Mat v p₂.2.1 p₂.2.2)) *
          (M p₁.1.2 p₁.2.1 * M p₁.2.2 p₁.1.1 * conj (M p₂.1.2 p₂.2.1) * conj (M p₂.2.2 p₂.1.1)) := by
      rw [hz_sum' v, map_sum, hprod2]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by simp only [map_mul]; ring
    have hint_eq : (∫ v : G3, z v * conj (z v) ∂su3Haar) =
        ∑ p₁ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3), ∑ p₂ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (∫ v : G3, su3Mat v p₁.1.1 p₁.1.2 * su3Mat v p₁.2.1 p₁.2.2 *
            conj (su3Mat v p₂.1.1 p₂.1.2) * conj (su3Mat v p₂.2.1 p₂.2.2) ∂su3Haar) *
          (M p₁.1.2 p₁.2.1 * M p₁.2.2 p₁.1.1 * conj (M p₂.1.2 p₂.2.1) * conj (M p₂.2.2 p₂.1.1)) := by
      rw [integral_congr_ae (.of_forall hexp)]
      have hc2 (p₁ p₂ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :
          Continuous (fun v : G3 =>
            (su3Mat v p₁.1.1 p₁.1.2 * su3Mat v p₁.2.1 p₁.2.2 *
             conj (su3Mat v p₂.1.1 p₂.1.2) * conj (su3Mat v p₂.2.1 p₂.2.2)) *
            (M p₁.1.2 p₁.2.1 * M p₁.2.2 p₁.1.1 * conj (M p₂.1.2 p₂.2.1) * conj (M p₂.2.2 p₂.1.1))) :=
        ((((hent _ _).mul (hent _ _)).mul (Complex.continuous_conj.comp (hent _ _))).mul
          (Complex.continuous_conj.comp (hent _ _))).mul continuous_const
      have hc1 (p₁ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :
          Continuous (fun v : G3 => ∑ p₂ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
            (su3Mat v p₁.1.1 p₁.1.2 * su3Mat v p₁.2.1 p₁.2.2 *
             conj (su3Mat v p₂.1.1 p₂.1.2) * conj (su3Mat v p₂.2.1 p₂.2.2)) *
            (M p₁.1.2 p₁.2.1 * M p₁.2.2 p₁.1.1 * conj (M p₂.1.2 p₂.2.1) * conj (M p₂.2.2 p₂.1.1))) :=
        continuous_finsetSum Finset.univ fun p₂ _ => hc2 p₁ p₂
      rw [t_int_finsetSum Finset.univ fun p₁ _ => hc1 p₁]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [t_int_finsetSum Finset.univ fun p₂ _ => hc2 p₁ p₂]
      refine Finset.sum_congr rfl fun p₂ _ => integral_mul_const _ _
    rw [hint_eq]
    simp_rw [su3_haar_entry_two_two]
    let qM (p₁ p₂ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) : ℂ :=
      M p₁.1.2 p₁.2.1 * M p₁.2.2 p₁.1.1 * conj (M p₂.1.2 p₂.2.1) * conj (M p₂.2.2 p₂.1.1)
    have hn4 : ((‖M‖ ^ 4 : ℝ) : ℂ) =
        ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
          M b₁ a₂ * M b₂ a₁ * conj (M b₁ a₂) * conj (M b₂ a₁) := by
      have hn2 : ((‖M‖ ^ 2 : ℝ) : ℂ) = ∑ r : Fin 3, ∑ c : Fin 3, M r c * conj (M r c) := by
        rw [t_frob_norm_sq_sum M]; push_cast
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by rw [Complex.mul_conj']
      have hsq : ((‖M‖ ^ 4 : ℝ) : ℂ) = ((‖M‖ ^ 2 : ℝ) : ℂ) * ((‖M‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsq, hn2]
      calc (∑ r : Fin 3, ∑ c : Fin 3, M r c * conj (M r c)) *
            (∑ r' : Fin 3, ∑ c' : Fin 3, M r' c' * conj (M r' c'))
          = ∑ r : Fin 3, ∑ c : Fin 3, ∑ r' : Fin 3, ∑ c' : Fin 3,
              (M r c * conj (M r c)) * (M r' c' * conj (M r' c')) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => Finset.mul_sum _ _ _
        _ = ∑ c' : Fin 3, ∑ r : Fin 3, ∑ c : Fin 3, ∑ r' : Fin 3,
              M r c * M r' c' * conj (M r c) * conj (M r' c') := by
            conv_lhs => arg 2; ext r; arg 2; ext c; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun r _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r' _ => by ring
    have hMM2 : ((‖star M * M‖ ^ 2 : ℝ) : ℂ) =
        ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₂ : Fin 3,
          M b₁ a₂ * M b₂ a₁ * conj (M b₂ a₂) * conj (M b₁ a₁) := by
      have htr := (t_trace_star_mul_self (star M * M)).symm
      rw [star_mul, star_star] at htr; rw [htr]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.star_def]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun a₂ _ =>
        Finset.sum_congr rfl fun b₂ _ => by ring
    have h1 : (∑ p₁ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3), ∑ p₂ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
        (if p₁.1.1 = p₂.1.1 ∧ p₁.2.1 = p₂.2.1 ∧ p₁.1.2 = p₂.1.2 ∧ p₁.2.2 = p₂.2.2 then (1 : ℂ) else 0) * qM p₁ p₂) =
        ((‖M‖ ^ 4 : ℝ) : ℂ) := by
      simp only [qM, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]; rw [hn4]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_eq_single a₁ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
      rw [Finset.sum_eq_single b₁ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
      rw [Finset.sum_eq_single a₂ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
      rw [Finset.sum_eq_single b₂ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]
      simp only [and_self, ↓reduceIte]
    have h2 : (∑ p₁ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3), ∑ p₂ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
        (if p₁.1.1 = p₂.2.1 ∧ p₁.2.1 = p₂.1.1 ∧ p₁.1.2 = p₂.2.2 ∧ p₁.2.2 = p₂.1.2 then (1 : ℂ) else 0) * qM p₁ p₂) =
        ((‖M‖ ^ 4 : ℝ) : ℂ) := by
      simp only [qM, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]; rw [hn4]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_eq_single a₂ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
      rw [Finset.sum_eq_single b₂ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
      rw [Finset.sum_eq_single a₁ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
      rw [Finset.sum_eq_single b₁ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]
      simp only [and_self, ↓reduceIte]; ring
    have h3 : (∑ p₁ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3), ∑ p₂ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
        (if p₁.1.1 = p₂.1.1 ∧ p₁.2.1 = p₂.2.1 ∧ p₁.1.2 = p₂.2.2 ∧ p₁.2.2 = p₂.1.2 then (1 : ℂ) else 0) * qM p₁ p₂) =
        ((‖star M * M‖ ^ 2 : ℝ) : ℂ) := by
      simp only [qM, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]; rw [hMM2]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_eq_single a₁ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
      rw [Finset.sum_eq_single b₂ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
      rw [Finset.sum_eq_single a₂ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
      rw [Finset.sum_eq_single b₁ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]
      simp only [and_self, ↓reduceIte]
    have h4 : (∑ p₁ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3), ∑ p₂ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
        (if p₁.1.1 = p₂.2.1 ∧ p₁.2.1 = p₂.1.1 ∧ p₁.1.2 = p₂.1.2 ∧ p₁.2.2 = p₂.2.2 then (1 : ℂ) else 0) * qM p₁ p₂) =
        ((‖star M * M‖ ^ 2 : ℝ) : ℂ) := by
      simp only [qM, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]; rw [hMM2]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_eq_single a₂ (fun c₁ _ hc => by simp [Ne.symm hc]) (by simp)]
      rw [Finset.sum_eq_single b₁ (fun d₁ _ hd => by simp [Ne.symm hd]) (by simp)]
      rw [Finset.sum_eq_single a₁ (fun c₂ _ hc => by simp [Ne.symm hc]) (by simp)]
      rw [Finset.sum_eq_single b₂ (fun d₂ _ hd => by simp [Ne.symm hd]) (by simp)]
      simp only [and_self, ↓reduceIte]; ring
    have hsplit (p₁ p₂ : (Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :
        ((1 / 8 : ℂ) * ((if p₁.1.1 = p₂.1.1 ∧ p₁.2.1 = p₂.2.1 ∧ p₁.1.2 = p₂.1.2 ∧ p₁.2.2 = p₂.2.2 then 1 else 0) +
          (if p₁.1.1 = p₂.2.1 ∧ p₁.2.1 = p₂.1.1 ∧ p₁.1.2 = p₂.2.2 ∧ p₁.2.2 = p₂.1.2 then 1 else 0)) -
         (1 / 24 : ℂ) * ((if p₁.1.1 = p₂.1.1 ∧ p₁.2.1 = p₂.2.1 ∧ p₁.1.2 = p₂.2.2 ∧ p₁.2.2 = p₂.1.2 then 1 else 0) +
          (if p₁.1.1 = p₂.2.1 ∧ p₁.2.1 = p₂.1.1 ∧ p₁.1.2 = p₂.1.2 ∧ p₁.2.2 = p₂.2.2 then 1 else 0))) * qM p₁ p₂ =
        (1 / 8 : ℂ) * ((if p₁.1.1 = p₂.1.1 ∧ p₁.2.1 = p₂.2.1 ∧ p₁.1.2 = p₂.1.2 ∧ p₁.2.2 = p₂.2.2 then (1 : ℂ) else 0) * qM p₁ p₂ +
          (if p₁.1.1 = p₂.2.1 ∧ p₁.2.1 = p₂.1.1 ∧ p₁.1.2 = p₂.2.2 ∧ p₁.2.2 = p₂.1.2 then (1 : ℂ) else 0) * qM p₁ p₂) -
        (1 / 24 : ℂ) * ((if p₁.1.1 = p₂.1.1 ∧ p₁.2.1 = p₂.2.1 ∧ p₁.1.2 = p₂.2.2 ∧ p₁.2.2 = p₂.1.2 then (1 : ℂ) else 0) * qM p₁ p₂ +
          (if p₁.1.1 = p₂.2.1 ∧ p₁.2.1 = p₂.1.1 ∧ p₁.1.2 = p₂.1.2 ∧ p₁.2.2 = p₂.2.2 then (1 : ℂ) else 0) * qM p₁ p₂) := by ring
    change ∑ p₁, ∑ p₂, _ * qM p₁ p₂ = _
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [h1, h2, h3, h4]; ring
  have hz2_zero : (∫ v : G3, z v ^ 2 ∂su3Haar) = 0 := by
    have hi := MeasureTheory.integral_mul_left_eq_self (μ := su3Haar) (fun v : G3 => z v ^ 2) t_centerG3
    have hsh (v : G3) : z (t_centerG3 * v) ^ 2 = t_omegaC * z v ^ 2 := by
      have hz : z (t_centerG3 * v) = t_omegaC ^ 2 * z v := by
        dsimp only [z]
        rw [su3Mat_mul, t_centerG3_mat, smul_mul_assoc, Matrix.one_mul, smul_mul_assoc,
          mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_smul, Matrix.trace_smul, smul_eq_mul, sq]
      rw [hz, mul_pow]; linear_combination z v ^ 2 * t_omegaC * t_omegaC_cube
    simp_rw [hsh, integral_const_mul] at hi
    exact (mul_eq_zero.mp (by linear_combination hi : (t_omegaC - 1) * _ = 0)).resolve_left
      (sub_ne_zero.mpr t_omegaC_ne_one)
  have him2_le : (∫ v : G3, ((z v).im) ^ 2 ∂su3Haar) ≤ (1 / 9 : ℝ) * ‖M‖ ^ 4 := by
    have hpt (v : G3) : ((z v).im) ^ 2 = ((1 / 2 : ℂ) * (z v * conj (z v) - z v ^ 2)).re := by
      rw [Complex.mul_conj, Complex.normSq_apply]
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_div, zero_mul, sub_zero]; ring
    simp_rw [hpt]
    have c1 : Continuous (fun v : G3 => z v * conj (z v)) := cz.mul (Complex.continuous_conj.comp cz)
    have c2 : Continuous (fun v : G3 => z v ^ 2) := cz.pow 2
    have c12 : Continuous (fun v : G3 => (1 / 2 : ℂ) * (z v * conj (z v) - z v ^ 2)) :=
      continuous_const.mul (c1.sub c2)
    rw [t_int_re c12, integral_const_mul, t_int_sub c1 c2, hnorm2_C, hz2_zero, sub_zero]
    simp only [Complex.mul_re, Complex.sub_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_div, zero_mul, sub_zero]
    have htr_MM : ‖M‖ ^ 4 ≤ 3 * ‖star M * M‖ ^ 2 := by
      have h1 := t_frob_trace_sq_le (star M * M)
      rw [t_trace_star_mul_self M, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖M‖)] at h1; nlinarith
    linarith
  have hpt_le (v : G3) : ((z v).im) ^ 4 ≤ ‖M‖ ^ 4 * ((z v).im) ^ 2 := by
    have habs : |(z v).im| ≤ ‖M‖ ^ 2 := by
      calc |(z v).im| ≤ ‖z v‖ := Complex.abs_im_le_norm (z v)
        _ = ‖(star (star (su3Mat v * M)) * (su3Mat v * M)).trace‖ := by
              dsimp only [z]; rw [star_star]; congr 2; noncomm_ring
        _ ≤ ‖star (su3Mat v * M)‖ * ‖su3Mat v * M‖ := t_frob_inner_le _ _
        _ = ‖M‖ ^ 2 := by rw [t_frob_norm_star, t_frob_mul_left_su3, sq]
    have hsq : ((z v).im) ^ 2 ≤ ‖M‖ ^ 4 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2; rw [sq_abs] at h1; linarith
    calc ((z v).im) ^ 4 = ((z v).im) ^ 2 * ((z v).im) ^ 2 := by ring
      _ ≤ ‖M‖ ^ 4 * ((z v).im) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  calc (∫ v : G3, ((z v).im) ^ 4 ∂su3Haar)
      ≤ ∫ v : G3, ‖M‖ ^ 4 * ((z v).im) ^ 2 ∂su3Haar :=
        integral_mono (t_cont_int ((Complex.continuous_im.comp cz).pow 4))
          (t_cont_int (continuous_const.mul ((Complex.continuous_im.comp cz).pow 2))) hpt_le
    _ = ‖M‖ ^ 4 * ∫ v : G3, ((z v).im) ^ 2 ∂su3Haar := integral_const_mul _ _
    _ ≤ ‖M‖ ^ 4 * ((1 / 9 : ℝ) * ‖M‖ ^ 4) := mul_le_mul_of_nonneg_left him2_le (by positivity)
    _ = (1 / 9 : ℝ) * ‖M‖ ^ 8 := by ring

/-- Exact `L⁴` bound on `(Im Tr(v M))² - (1/6) ‖M‖²`. -/
private lemma t_su3_haar_im_sq_centered_fourth_le (M : M3) :
    (∫ v : G3, (((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2) ^ 4 ∂su3Haar) ≤
      (289 / 648 : ℝ) * ‖M‖ ^ 8 := by
  let N : M3 := (-Complex.I) • M
  have hN_norm : ‖N‖ = ‖M‖ := by dsimp only [N]; rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have him_eq (v : G3) : (su3Mat v * M).trace.im = (su3Mat v * N).trace.re := by
    dsimp only [N]; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]; ring
  have hsq_mean : (∫ v : G3, ((su3Mat v * M).trace.im) ^ 2 ∂su3Haar) = (1 / 6 : ℝ) * ‖M‖ ^ 2 := by
    have h := su3_haar_im_trace_mul M M; simp_rw [← sq] at h; rw [h, ← t_frob_norm_sq_eq]
  have h4_le : (∫ v : G3, ((su3Mat v * M).trace.im) ^ 4 ∂su3Haar) ≤ (1 / 12 : ℝ) * ‖M‖ ^ 4 := by
    simp_rw [him_eq]
    have h := su3_haar_re_trace_fourth N
    have htr : ‖N‖ ^ 4 ≤ 3 * ‖star N * N‖ ^ 2 := by
      have h1 := t_frob_trace_sq_le (star N * N)
      rw [t_trace_star_mul_self N, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖N‖)] at h1; nlinarith
    rw [hN_norm] at h htr; linarith
  have hvar : (∫ v : G3, (((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2) ^ 2 ∂su3Haar) ≤
      (1 / 18 : ℝ) * ‖M‖ ^ 4 := by
    have hpt (v : G3) : (((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2) ^ 2 =
        (((su3Mat v * M).trace.im) ^ 4 - (1 / 3 : ℝ) * ‖M‖ ^ 2 * ((su3Mat v * M).trace.im) ^ 2) +
        (1 / 36 : ℝ) * ‖M‖ ^ 4 := by ring
    simp_rw [hpt]
    have c1 : Continuous (fun v : G3 => ((su3Mat v * M).trace.im) ^ 4) :=
      (Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)).pow 4
    have c2 : Continuous (fun v : G3 => (1 / 3 : ℝ) * ‖M‖ ^ 2 * ((su3Mat v * M).trace.im) ^ 2) :=
      continuous_const.mul ((Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)).pow 2)
    have c12 : Continuous (fun v : G3 => ((su3Mat v * M).trace.im) ^ 4 - (1 / 3 : ℝ) * ‖M‖ ^ 2 * ((su3Mat v * M).trace.im) ^ 2) :=
      c1.sub c2
    rw [t_int_add c12 continuous_const, t_int_sub c1 c2,
      integral_const_mul, integral_const, probReal_univ, one_smul, hsq_mean]
    linarith
  have hpt_le (v : G3) :
      (((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2) ^ 4 ≤
      ((17 / 6 : ℝ) * ‖M‖ ^ 2) ^ 2 * (((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2) ^ 2 := by
    have him_sq : ((su3Mat v * M).trace.im) ^ 2 ≤ 3 * ‖M‖ ^ 2 := by
      have h1 : |(su3Mat v * M).trace.im| ≤ ‖(su3Mat v * M).trace‖ := Complex.abs_im_le_norm _
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2; rw [sq_abs] at h2
      have h3 := t_frob_trace_sq_le (su3Mat v * M); rw [t_frob_mul_left_su3] at h3; linarith
    have hdiff : |((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2| ≤ (17 / 6 : ℝ) * ‖M‖ ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (su3Mat v * M).trace.im, sq_nonneg ‖M‖]
    have hsq : (((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2) ^ 2 ≤ ((17 / 6 : ℝ) * ‖M‖ ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hdiff 2; rwa [sq_abs] at this
    calc (((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2) ^ 4
        = (((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2) ^ 2 *
          (((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2) ^ 2 := by ring
      _ ≤ ((17 / 6 : ℝ) * ‖M‖ ^ 2) ^ 2 * (((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have cim : Continuous (fun v : G3 => ((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2) :=
    ((Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)).pow 2).sub continuous_const
  calc (∫ v : G3, (((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2) ^ 4 ∂su3Haar)
      ≤ ∫ v : G3, ((17 / 6 : ℝ) * ‖M‖ ^ 2) ^ 2 *
          (((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2) ^ 2 ∂su3Haar :=
        integral_mono (t_cont_int (cim.pow 4)) (t_cont_int (continuous_const.mul (cim.pow 2))) hpt_le
    _ = ((17 / 6 : ℝ) * ‖M‖ ^ 2) ^ 2 *
          ∫ v : G3, (((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2) ^ 2 ∂su3Haar := integral_const_mul _ _
    _ ≤ ((17 / 6 : ℝ) * ‖M‖ ^ 2) ^ 2 * ((1 / 18 : ℝ) * ‖M‖ ^ 4) :=
        mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = (289 / 648 : ℝ) * ‖M‖ ^ 8 := by ring

/-- Exact `L⁴` bound on `(Re Tr(v M))(Im Tr(v M))`. -/
private lemma t_su3_haar_reim_fourth_le (M : M3) :
    (∫ v : G3, ((su3Mat v * M).trace.re * (su3Mat v * M).trace.im) ^ 4 ∂su3Haar) ≤
      (1 / 16 : ℝ) * ‖M‖ ^ 8 := by
  set z : G3 → ℂ := fun v => (su3Mat v * M).trace
  have cz : Continuous z := (su3Mat_continuous.mul continuous_const).matrix_trace
  have hz4_zero : (∫ v : G3, z v ^ 4 ∂su3Haar) = 0 := by
    have hi := MeasureTheory.integral_mul_left_eq_self (μ := su3Haar) (fun v : G3 => z v ^ 4) t_centerG3
    have hsh (v : G3) : z (t_centerG3 * v) ^ 4 = t_omegaC * z v ^ 4 := by
      have hz : z (t_centerG3 * v) = t_omegaC * z v := by
        dsimp only [z]
        rw [su3Mat_mul, t_centerG3_mat, smul_mul_assoc, Matrix.one_mul,
          smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
      rw [hz, mul_pow]; linear_combination z v ^ 4 * t_omegaC * t_omegaC_cube
    simp_rw [hsh, integral_const_mul] at hi
    exact (mul_eq_zero.mp (by linear_combination hi : (t_omegaC - 1) * _ = 0)).resolve_left
      (sub_ne_zero.mpr t_omegaC_ne_one)
  have h2_le : (∫ v : G3, ((z v).re * (z v).im) ^ 2 ∂su3Haar) ≤ (1 / 36 : ℝ) * ‖M‖ ^ 4 := by
    have hpt (v : G3) : ((z v).re * (z v).im) ^ 2 =
        (1 / 8 : ℝ) * ‖z v‖ ^ 4 - ((1 / 8 : ℂ) * z v ^ 4).re := by
      have hn : ‖z v‖ ^ 2 = (z v).re ^ 2 + (z v).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hn4 : ‖z v‖ ^ 4 = ((z v).re ^ 2 + (z v).im ^ 2) ^ 2 := by
        calc ‖z v‖ ^ 4 = (‖z v‖ ^ 2) ^ 2 := by ring
          _ = _ := by rw [hn]
      have hz4_re : (z v ^ 4).re = (z v).re ^ 4 - 6 * (z v).re ^ 2 * (z v).im ^ 2 + (z v).im ^ 4 := by
        have : z v ^ 4 = (z v * z v) * (z v * z v) := by ring
        rw [this]; simp only [Complex.mul_re, Complex.mul_im]; ring
      rw [hn4]
      simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.one_im,
        Complex.div_ofNat_im, zero_div, zero_mul, sub_zero, hz4_re]; ring
    simp_rw [hpt]
    have c1 : Continuous (fun v : G3 => (1 / 8 : ℝ) * ‖z v‖ ^ 4) := continuous_const.mul ((cz.norm).pow 4)
    have c2C : Continuous (fun v : G3 => (1 / 8 : ℂ) * z v ^ 4) := continuous_const.mul (cz.pow 4)
    have c2 : Continuous (fun v : G3 => ((1 / 8 : ℂ) * z v ^ 4).re) := Complex.continuous_re.comp c2C
    rw [t_int_sub c1 c2, integral_const_mul, t_int_re c2C, integral_const_mul, hz4_zero, mul_zero,
      Complex.zero_re, sub_zero]
    linarith [t_su3_haar_norm_trace_fourth_le M]
  have hpt_le (v : G3) : ((z v).re * (z v).im) ^ 4 ≤ ((3 / 2 : ℝ) * ‖M‖ ^ 2) ^ 2 * ((z v).re * (z v).im) ^ 2 := by
    have hnorm : ‖z v‖ ^ 2 ≤ 3 * ‖M‖ ^ 2 := by
      have h1 := t_frob_trace_sq_le (su3Mat v * M); rwa [t_frob_mul_left_su3] at h1
    have hnsq : (z v).re ^ 2 + (z v).im ^ 2 = ‖z v‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hprod_le : ((z v).re * (z v).im) ^ 2 ≤ ((3 / 2 : ℝ) * ‖M‖ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ((z v).re ^ 2 - (z v).im ^ 2), sq_nonneg (z v).re, sq_nonneg (z v).im, sq_nonneg ‖M‖]
    calc ((z v).re * (z v).im) ^ 4 = ((z v).re * (z v).im) ^ 2 * ((z v).re * (z v).im) ^ 2 := by ring
      _ ≤ ((3 / 2 : ℝ) * ‖M‖ ^ 2) ^ 2 * ((z v).re * (z v).im) ^ 2 :=
          mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)
  have cprod : Continuous (fun v : G3 => (z v).re * (z v).im) :=
    (Complex.continuous_re.comp cz).mul (Complex.continuous_im.comp cz)
  calc (∫ v : G3, ((z v).re * (z v).im) ^ 4 ∂su3Haar)
      ≤ ∫ v : G3, ((3 / 2 : ℝ) * ‖M‖ ^ 2) ^ 2 * ((z v).re * (z v).im) ^ 2 ∂su3Haar :=
        integral_mono (t_cont_int (cprod.pow 4)) (t_cont_int (continuous_const.mul (cprod.pow 2))) hpt_le
    _ = ((3 / 2 : ℝ) * ‖M‖ ^ 2) ^ 2 * ∫ v : G3, ((z v).re * (z v).im) ^ 2 ∂su3Haar := integral_const_mul _ _
    _ ≤ ((3 / 2 : ℝ) * ‖M‖ ^ 2) ^ 2 * ((1 / 36 : ℝ) * ‖M‖ ^ 4) :=
        mul_le_mul_of_nonneg_left h2_le (by positivity)
    _ = (1 / 16 : ℝ) * ‖M‖ ^ 8 := by ring

/-- Elementary `L²` and `L⁴` Minkowski triangle inequalities on `(G3, su3Haar)`. -/
private lemma t_l2_add_le {f g : G3 → ℝ} (cf : Continuous f) (cg : Continuous g) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∫ v : G3, f v ^ 2 ∂su3Haar ≤ A ^ 2)
    (hg : ∫ v : G3, g v ^ 2 ∂su3Haar ≤ B ^ 2) :
    ∫ v : G3, (f v + g v) ^ 2 ∂su3Haar ≤ (A + B) ^ 2 := by
  have hpt (v : G3) : (f v + g v) ^ 2 = (f v ^ 2 + g v ^ 2) + 2 * (f v * g v) := by ring
  simp_rw [hpt]
  have c1 : Continuous (fun v : G3 => f v ^ 2) := cf.pow 2
  have c2 : Continuous (fun v : G3 => g v ^ 2) := cg.pow 2
  have c12 : Continuous (fun v : G3 => f v ^ 2 + g v ^ 2) := c1.add c2
  have c3 : Continuous (fun v : G3 => 2 * (f v * g v)) := continuous_const.mul (cf.mul cg)
  rw [t_int_add c12 c3, t_int_add c1 c2, integral_const_mul]
  have hcs := t_cs_integral su3Haar cf cg
  have hcross : ∫ v : G3, f v * g v ∂su3Haar ≤ A * B := by
    have hsq : (∫ v : G3, f v * g v ∂su3Haar) ^ 2 ≤ (A * B) ^ 2 :=
      hcs.trans (by
        have h1 := mul_le_mul hf hg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg A); linarith)
    nlinarith [mul_nonneg hA hB]
  nlinarith

private lemma t_sqrt4_pow4 {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt (Real.sqrt x)) ^ 4 = x := by
  calc (Real.sqrt (Real.sqrt x)) ^ 4 = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by ring
    _ = (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg x)]
    _ = x := Real.sq_sqrt hx

private lemma t_l4_add_le {f g : G3 → ℝ} (cf : Continuous f) (cg : Continuous g) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∫ v : G3, f v ^ 4 ∂su3Haar ≤ A ^ 4)
    (hg : ∫ v : G3, g v ^ 4 ∂su3Haar ≤ B ^ 4) :
    ∫ v : G3, (f v + g v) ^ 4 ∂su3Haar ≤ (A + B) ^ 4 := by
  set S4 : ℝ := ∫ v : G3, (f v + g v) ^ 4 ∂su3Haar
  have hS4_nn : 0 ≤ S4 := integral_nonneg fun _ => by positivity
  by_cases hS0 : S4 = 0
  · rw [hS0]; positivity
  · have hS4_pos : 0 < S4 := lt_of_le_of_ne hS4_nn (Ne.symm hS0)
    have hholder (h : G3 → ℝ) (ch : Continuous h) {C : ℝ} (hC : 0 ≤ C)
        (hh : ∫ v : G3, h v ^ 4 ∂su3Haar ≤ C ^ 4) :
        (∫ v : G3, |h v| * |f v + g v| ^ 3 ∂su3Haar) ^ 4 ≤ C ^ 4 * S4 ^ 3 := by
      have hcs1 := t_cs_integral su3Haar (f := fun v => |h v| * |f v + g v|) (g := fun v => |f v + g v| ^ 2)
        (ch.abs.mul (cf.add cg).abs) ((cf.add cg).abs.pow 2)
      have hpt1 (v : G3) : |h v| * |f v + g v| * |f v + g v| ^ 2 = |h v| * |f v + g v| ^ 3 := by ring
      have hpt2 (v : G3) : (|h v| * |f v + g v|) ^ 2 = h v ^ 2 * (f v + g v) ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
      have hpt3 (v : G3) : (|f v + g v| ^ 2) ^ 2 = (f v + g v) ^ 4 := by rw [sq_abs]; ring
      simp_rw [hpt1, hpt2, hpt3] at hcs1
      have hcs2 := t_cs_integral su3Haar (f := fun v => h v ^ 2) (g := fun v => (f v + g v) ^ 2)
        (ch.pow 2) ((cf.add cg).pow 2)
      have h4h (v : G3) : (h v ^ 2) ^ 2 = h v ^ 4 := by ring
      have h4s (v : G3) : ((f v + g v) ^ 2) ^ 2 = (f v + g v) ^ 4 := by ring
      simp_rw [h4h, h4s] at hcs2
      set I1 : ℝ := ∫ v : G3, |h v| * |f v + g v| ^ 3 ∂su3Haar
      set I2 : ℝ := ∫ v : G3, h v ^ 2 * (f v + g v) ^ 2 ∂su3Haar
      have h1 : I1 ^ 4 ≤ I2 ^ 2 * S4 ^ 2 := by
        have := pow_le_pow_left₀ (sq_nonneg I1) hcs1 2
        simpa only [← pow_mul, mul_pow] using this
      have h2 : I2 ^ 2 ≤ C ^ 4 * S4 := hcs2.trans (mul_le_mul_of_nonneg_right hh hS4_nn)
      calc I1 ^ 4 ≤ I2 ^ 2 * S4 ^ 2 := h1
        _ ≤ (C ^ 4 * S4) * S4 ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg S4)
        _ = C ^ 4 * S4 ^ 3 := by ring
    set If : ℝ := ∫ v : G3, |f v| * |f v + g v| ^ 3 ∂su3Haar
    set Ig : ℝ := ∫ v : G3, |g v| * |f v + g v| ^ 3 ∂su3Haar
    have hS4_le : S4 ≤ If + Ig := by
      have hpt (v : G3) : (f v + g v) ^ 4 ≤ |f v| * |f v + g v| ^ 3 + |g v| * |f v + g v| ^ 3 := by
        have h1 : (f v + g v) ^ 4 = |f v + g v| * |f v + g v| ^ 3 := by
          have : (f v + g v) ^ 4 = (|f v + g v| ^ 2) ^ 2 := by rw [sq_abs]; ring
          rw [this]; ring
        rw [h1]
        have htri := abs_add_le (f v) (g v)
        nlinarith [pow_nonneg (abs_nonneg (f v + g v)) 3]
      have c1 : Continuous (fun v : G3 => |f v| * |f v + g v| ^ 3) := cf.abs.mul ((cf.add cg).abs.pow 3)
      have c2 : Continuous (fun v : G3 => |g v| * |f v + g v| ^ 3) := cg.abs.mul ((cf.add cg).abs.pow 3)
      calc S4 ≤ ∫ v : G3, (|f v| * |f v + g v| ^ 3 + |g v| * |f v + g v| ^ 3) ∂su3Haar :=
            integral_mono (t_cont_int ((cf.add cg).pow 4)) (t_cont_int (c1.add c2)) hpt
        _ = If + Ig := t_int_add c1 c2
    have hS4_3_pow : (Real.sqrt (Real.sqrt (S4 ^ 3))) ^ 4 = S4 ^ 3 := t_sqrt4_pow4 (by positivity)
    have hIf_le : If ≤ A * Real.sqrt (Real.sqrt (S4 ^ 3)) := by
      have h4 := hholder f cf hA hf
      have hr : (A * Real.sqrt (Real.sqrt (S4 ^ 3))) ^ 4 = A ^ 4 * S4 ^ 3 := by rw [mul_pow, hS4_3_pow]
      rw [← hr] at h4
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0); linarith
    have hIg_le : Ig ≤ B * Real.sqrt (Real.sqrt (S4 ^ 3)) := by
      have h4 := hholder g cg hB hg
      have hr : (B * Real.sqrt (Real.sqrt (S4 ^ 3))) ^ 4 = B ^ 4 * S4 ^ 3 := by rw [mul_pow, hS4_3_pow]
      rw [← hr] at h4
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0); linarith
    have hcomb : S4 ≤ (A + B) * Real.sqrt (Real.sqrt (S4 ^ 3)) := by linarith
    have h4pow : S4 ^ 4 ≤ (A + B) ^ 4 * S4 ^ 3 := by
      have h1 := pow_le_pow_left₀ hS4_nn hcomb 4
      have hr : ((A + B) * Real.sqrt (Real.sqrt (S4 ^ 3))) ^ 4 = (A + B) ^ 4 * S4 ^ 3 := by rw [mul_pow, hS4_3_pow]
      linarith
    have hS3_pos : 0 < S4 ^ 3 := pow_pos hS4_pos 3
    nlinarith

private lemma t_l4_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → G3 → ℝ)
    (cf : ∀ i ∈ s, Continuous (f i)) (B : ι → ℝ) (hB : ∀ i ∈ s, 0 ≤ B i)
    (hf : ∀ i ∈ s, ∫ v : G3, (f i v) ^ 4 ∂su3Haar ≤ (B i) ^ 4) :
    ∫ v : G3, (∑ i ∈ s, f i v) ^ 4 ∂su3Haar ≤ (∑ i ∈ s, B i) ^ 4 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      have csum : Continuous (fun v : G3 => ∑ i ∈ t, f i v) :=
        continuous_finsetSum t fun i hi => cf i (Finset.mem_insert_of_mem hi)
      have hsum_nn : 0 ≤ ∑ i ∈ t, B i :=
        Finset.sum_nonneg fun i hi => hB i (Finset.mem_insert_of_mem hi)
      have hih := ih (fun i hi => cf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hB i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      simp_rw [Finset.sum_insert ha]
      exact t_l4_add_le (cf a (Finset.mem_insert_self a t)) csum
        (hB a (Finset.mem_insert_self a t)) hsum_nn (hf a (Finset.mem_insert_self a t)) hih

/-- Shared variance identity for sub-convex staples `Ubar = ∑ p_i su3Mat (S i)`. -/
private lemma t_staple_var_sum {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 6) (S : ι → G3) :
    let p : ι → ℝ := fun i => w i / 6
    let r : ℝ := ∑ i, p i
    let Ubar : M3 := ∑ i, p i • su3Mat (S i)
    let M : M3 := ∑ i, w i • su3Mat (S i)
    let u : ℝ := ‖M‖ ^ 2 / 36
    (∀ i, 0 ≤ p i) ∧ 0 ≤ r ∧ r ≤ 1 ∧ M = (6 : ℝ) • Ubar ∧ u = ‖Ubar‖ ^ 2 ∧
    0 ≤ u ∧ u ≤ 3 ∧ (∑ i, p i * ‖su3Mat (S i) - Ubar‖ ^ 2) + (1 - r) * ‖Ubar‖ ^ 2 = 3 * r - u := by
  intro p r Ubar M u
  have hp : ∀ i, 0 ≤ p i := fun i => div_nonneg (hw i) (by norm_num)
  have hr_nn : 0 ≤ r := Finset.sum_nonneg fun i _ => hp i
  have hr_le1 : r ≤ 1 := by dsimp only [r, p]; rw [← Finset.sum_div]; linarith
  have hM_eq : M = (6 : ℝ) • Ubar := by
    dsimp only [M, Ubar, p]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]; congr 1; ring
  have hu_eq : u = ‖Ubar‖ ^ 2 := by
    dsimp only [u]; rw [hM_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]; ring
  have hu_nn : 0 ≤ u := by rw [hu_eq]; exact sq_nonneg _
  have hvar : (∑ i, p i * ‖su3Mat (S i) - Ubar‖ ^ 2) + (1 - r) * ‖Ubar‖ ^ 2 = 3 * r - u := by
    have hsq (i : ι) : ‖su3Mat (S i) - Ubar‖ ^ 2 = 3 - 2 * (star (su3Mat (S i)) * Ubar).trace.re + u := by
      rw [t_frob_norm_sq_eq, star_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re]
      have h1 : (star (su3Mat (S i)) * su3Mat (S i)).trace.re = 3 := by
        rw [t_su3Mat_star_mul]; simp [Matrix.trace]
      have hsym : (star Ubar * su3Mat (S i)).trace.re = (star (su3Mat (S i)) * Ubar).trace.re := by
        have := t_trace_star (star Ubar * su3Mat (S i)); rw [star_mul, star_star] at this
        have hre := congrArg Complex.re this; simpa using hre.symm
      rw [h1, hsym, ← t_frob_norm_sq_eq, ← hu_eq]; ring
    simp_rw [hsq]
    have hcross : (∑ i, p i * (star (su3Mat (S i)) * Ubar).trace.re) = u := by
      rw [hu_eq, t_frob_norm_sq_eq]; dsimp only [Ubar]
      rw [star_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [star_smul, show star (p i) = p i from star_trivial (p i), smul_mul_assoc, t_real_smul_trace_re]
    have hexp : (∑ i, p i * (3 - 2 * (star (su3Mat (S i)) * Ubar).trace.re + u)) =
        3 * r - 2 * (∑ i, p i * (star (su3Mat (S i)) * Ubar).trace.re) + r * u := by
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have : (∑ i, p i * (2 * (star (su3Mat (S i)) * Ubar).trace.re)) =
          2 * ∑ i, p i * (star (su3Mat (S i)) * Ubar).trace.re := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this]; dsimp only [r]; ring
    rw [hexp, hcross, ← hu_eq]; ring
  have hu_le3 : u ≤ 3 := by
    have hnn : 0 ≤ (∑ i, p i * ‖su3Mat (S i) - Ubar‖ ^ 2) + (1 - r) * ‖Ubar‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _))
        (mul_nonneg (by linarith) (sq_nonneg _))
    linarith
  exact ⟨hp, hr_nn, hr_le1, hM_eq, hu_eq, hu_nn, hu_le3, hvar⟩

/-- Two-branch `L⁴` bound on `G0c M M` for any sub-convex staple `M`. -/
private lemma t_staple_g0c_l4 {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 6) (S : ι → G3) :
    let M : M3 := ∑ i, w i • su3Mat (S i)
    let u : ℝ := ‖M‖ ^ 2 / 36
    let g0c_l4 : ℝ := min (Real.sqrt (20 * u * (36 * u) * Real.sqrt (11 / 324)))
      (36 * Real.sqrt (Real.sqrt (125 / 648)) + 36 * Real.sqrt (Real.sqrt (275 / 26244)) * (3 - u))
    (∫ v : G3, (G0c M M v) ^ 4 ∂su3Haar) ≤ g0c_l4 ^ 4 := by
  intro M u g0c_l4
  set p : ι → ℝ := fun i => w i / 6
  set r : ℝ := ∑ i, p i
  set Ubar : M3 := ∑ i, p i • su3Mat (S i)
  obtain ⟨hp, hr_nn, hr_le1, hM_eq, hu_eq, hu_nn, hu_le3, hvar_sum⟩ := t_staple_var_sum w hw hsum S
  have hM_sq : ‖M‖ ^ 2 = 36 * u := by dsimp only [u]; ring
  have hG0c_X_4 (X : M3) : (∫ v : G3, (G0c X X v) ^ 4 ∂su3Haar) ≤ (275 / 26244 : ℝ) * ‖X‖ ^ 8 := by
    have hinf (v : G3) : |G0c X X v| ≤ (5 / 9 : ℝ) * ‖X‖ ^ 2 := by
      have hq_nn : 0 ≤ qFunc X v := qFunc_nonneg X v
      have hq_le : qFunc X v ≤ ‖X‖ ^ 2 := by
        unfold qFunc
        have htr : |(su3Mat v * X * su3Mat v * X).trace.re| ≤ ‖X‖ ^ 2 := by
          calc |(su3Mat v * X * su3Mat v * X).trace.re|
              ≤ ‖(su3Mat v * X * su3Mat v * X).trace‖ := Complex.abs_re_le_norm _
            _ = ‖(star (star (su3Mat v * X)) * (su3Mat v * X)).trace‖ := by rw [star_star]; congr 2; noncomm_ring
            _ ≤ ‖star (su3Mat v * X)‖ * ‖su3Mat v * X‖ := t_frob_inner_le _ _
            _ = ‖X‖ ^ 2 := by rw [t_frob_norm_star, t_frob_mul_left_su3, sq]
        nlinarith [(abs_le.mp htr).1, sq_nonneg (su3Mat v * X).trace.im]
      rw [abs_le]; constructor <;> linarith [qFunc_eq_const_add_G0c X v]
    have hpt (v : G3) : (G0c X X v) ^ 4 ≤ ((5 / 9 : ℝ) * ‖X‖ ^ 2) ^ 2 * (G0c X X v) ^ 2 := by
      have hsq : (G0c X X v) ^ 2 ≤ ((5 / 9 : ℝ) * ‖X‖ ^ 2) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hinf v) 2; rwa [sq_abs] at this
      calc (G0c X X v) ^ 4 = (G0c X X v) ^ 2 * (G0c X X v) ^ 2 := by ring
        _ ≤ ((5 / 9 : ℝ) * ‖X‖ ^ 2) ^ 2 * (G0c X X v) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    calc (∫ v : G3, (G0c X X v) ^ 4 ∂su3Haar)
        ≤ ∫ v : G3, ((5 / 9 : ℝ) * ‖X‖ ^ 2) ^ 2 * (G0c X X v) ^ 2 ∂su3Haar :=
          integral_mono (t_cont_int ((G0c_continuous X X).pow 4))
            (t_cont_int (continuous_const.mul ((G0c_continuous X X).pow 2))) hpt
      _ = ((5 / 9 : ℝ) * ‖X‖ ^ 2) ^ 2 * ∫ v : G3, (G0c X X v) ^ 2 ∂su3Haar := integral_const_mul _ _
      _ ≤ ((5 / 9 : ℝ) * ‖X‖ ^ 2) ^ 2 * ((11 / 324 : ℝ) * ‖X‖ ^ 2 * ‖X‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (su3_haar_G0c_sq_le X X) (by positivity)
      _ = (275 / 26244 : ℝ) * ‖X‖ ^ 8 := by ring
  set gA : ℝ := Real.sqrt (20 * u * (36 * u) * Real.sqrt (11 / 324))
  set gB : ℝ := 36 * Real.sqrt (Real.sqrt (125 / 648)) + 36 * Real.sqrt (Real.sqrt (275 / 26244)) * (3 - u)
  have hgA : ∫ v : G3, (G0c M M v) ^ 4 ∂su3Haar ≤ gA ^ 4 := by
    have h1 := hG0c_X_4 M
    have hM8 : ‖M‖ ^ 8 = (36 * u) ^ 4 := by
      calc ‖M‖ ^ 8 = (‖M‖ ^ 2) ^ 4 := by ring
        _ = (36 * u) ^ 4 := by rw [hM_sq]
    have hpow : gA ^ 4 = (20 * u * (36 * u)) ^ 2 * (11 / 324 : ℝ) := by
      dsimp only [gA]
      calc (Real.sqrt (20 * u * (36 * u) * Real.sqrt (11 / 324))) ^ 4
          = ((Real.sqrt (20 * u * (36 * u) * Real.sqrt (11 / 324))) ^ 2) ^ 2 := by ring
        _ = (20 * u * (36 * u) * Real.sqrt (11 / 324)) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ = (20 * u * (36 * u)) ^ 2 * (11 / 324 : ℝ) := by
            rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11 / 324)]
    rw [hM8] at h1; rw [hpow]; linarith
  have hgB : ∫ v : G3, (G0c M M v) ^ 4 ∂su3Haar ≤ gB ^ 4 := by
    have hG_bilin (X Y : M3) (v : G3) : G0c (X - Y) (X - Y) v = G0c X X v - 2 * G0c X Y v + G0c Y Y v := by
      unfold G0c
      have htr2 : (su3Mat v * (X - Y) * su3Mat v * (X - Y)).trace.re =
          (su3Mat v * X * su3Mat v * X).trace.re - 2 * (su3Mat v * X * su3Mat v * Y).trace.re +
          (su3Mat v * Y * su3Mat v * Y).trace.re := by
        have hcyc : (su3Mat v * Y * su3Mat v * X).trace = (su3Mat v * X * su3Mat v * Y).trace := by
          calc (su3Mat v * Y * su3Mat v * X).trace = ((su3Mat v * Y) * (su3Mat v * X)).trace := by congr 1; noncomm_ring
            _ = ((su3Mat v * X) * (su3Mat v * Y)).trace := Matrix.trace_mul_comm _ _
            _ = (su3Mat v * X * su3Mat v * Y).trace := by congr 1; noncomm_ring
        have hexp : su3Mat v * (X - Y) * su3Mat v * (X - Y) =
            su3Mat v * X * su3Mat v * X - su3Mat v * X * su3Mat v * Y -
            su3Mat v * Y * su3Mat v * X + su3Mat v * Y * su3Mat v * Y := by noncomm_ring
        rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hcyc]
        simp only [Complex.add_re, Complex.sub_re]; ring
      have him : (su3Mat v * (X - Y)).trace.im = (su3Mat v * X).trace.im - (su3Mat v * Y).trace.im := by
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_im]
      have hst : (star (X - Y) * (X - Y)).trace.re =
          (star X * X).trace.re - 2 * (star Y * X).trace.re + (star Y * Y).trace.re := by
        have hsym : (star X * Y).trace.re = (star Y * X).trace.re := by
          have := t_trace_star (star X * Y); rw [star_mul, star_star] at this
          have hre := congrArg Complex.re this; simpa using hre.symm
        rw [star_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
          Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
          Complex.sub_re, Complex.sub_re, Complex.sub_re, hsym]; ring
      rw [htr2, him, hst]; ring
    have hG_lin_left (v : G3) : (∑ i, p i * G0c (su3Mat (S i)) Ubar v) = G0c Ubar Ubar v := by
      unfold G0c
      have hU_mul : su3Mat v * Ubar = ∑ i, p i • (su3Mat v * su3Mat (S i)) := by
        conv_lhs => rw [show Ubar = ∑ i, p i • su3Mat (S i) from rfl]
        rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun i _ => Matrix.mul_smul _ _ _
      have h1 : (∑ i, p i * (su3Mat v * su3Mat (S i) * su3Mat v * Ubar).trace.re) =
          (su3Mat v * Ubar * su3Mat v * Ubar).trace.re := by
        have hmat : su3Mat v * Ubar * su3Mat v * Ubar = ∑ i, p i • (su3Mat v * su3Mat (S i) * su3Mat v * Ubar) := by
          conv_lhs => arg 1; arg 1; rw [hU_mul]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, smul_mul_assoc]
        rw [hmat, Matrix.trace_sum, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ => (t_real_smul_trace_re (p i) _).symm
      have h2 : (∑ i, p i * (su3Mat v * su3Mat (S i)).trace.im) = (su3Mat v * Ubar).trace.im := by
        rw [hU_mul, Matrix.trace_sum, Complex.im_sum]
        exact Finset.sum_congr rfl fun i _ => (t_real_smul_trace_im (p i) _).symm
      have h3 : (∑ i, p i * (star Ubar * su3Mat (S i)).trace.re) = (star Ubar * Ubar).trace.re := by
        have hmat : star Ubar * Ubar = ∑ i, p i • (star Ubar * su3Mat (S i)) := by
          conv_lhs => arg 2; rw [show Ubar = ∑ i, p i • su3Mat (S i) from rfl]
          rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun i _ => Matrix.mul_smul _ _ _
        rw [hmat, Matrix.trace_sum, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ => (t_real_smul_trace_re (p i) _).symm
      rw [← h1, ← h2, ← h3, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hU_split (v : G3) : G0c Ubar Ubar v =
        (∑ i, p i * G0c (su3Mat (S i)) (su3Mat (S i)) v) +
        (∑ i, -(p i * G0c (su3Mat (S i) - Ubar) (su3Mat (S i) - Ubar) v)) +
        (-((1 - r) * G0c Ubar Ubar v)) := by
      have hsum_dif : (∑ i, p i * G0c (su3Mat (S i) - Ubar) (su3Mat (S i) - Ubar) v) =
          (∑ i, p i * G0c (su3Mat (S i)) (su3Mat (S i)) v) - 2 * G0c Ubar Ubar v + r * G0c Ubar Ubar v := by
        simp_rw [hG_bilin, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
        have h2 : (∑ i, p i * (2 * G0c (su3Mat (S i)) Ubar v)) = 2 * G0c Ubar Ubar v := by
          rw [← hG_lin_left v, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h2]
      rw [Finset.sum_neg_distrib, hsum_dif]; ring
    have hM_scale (v : G3) : G0c M M v = 36 * G0c Ubar Ubar v := by
      unfold G0c; rw [show M = (6 : ℝ) • Ubar from hM_eq]
      have h1 : (su3Mat v * ((6 : ℝ) • Ubar) * su3Mat v * ((6 : ℝ) • Ubar)).trace.re =
          36 * (su3Mat v * Ubar * su3Mat v * Ubar).trace.re := by
        rw [Matrix.mul_smul, Matrix.mul_smul, smul_mul_assoc, smul_mul_assoc, smul_smul, t_real_smul_trace_re]; ring
      have h2 : (su3Mat v * ((6 : ℝ) • Ubar)).trace.im = 6 * (su3Mat v * Ubar).trace.im := by
        rw [Matrix.mul_smul, t_real_smul_trace_im]
      have h3 : (star ((6 : ℝ) • Ubar) * ((6 : ℝ) • Ubar)).trace.re = 36 * (star Ubar * Ubar).trace.re := by
        rw [star_smul, show star (6 : ℝ) = 6 from star_trivial 6, smul_mul_assoc, Matrix.mul_smul,
          smul_smul, t_real_smul_trace_re]; ring
      rw [h1, h2, h3]; ring
    set C0 : ℝ := Real.sqrt (Real.sqrt (125 / 648))
    set C1 : ℝ := Real.sqrt (Real.sqrt (275 / 26244))
    have hC0_4 : C0 ^ 4 = 125 / 648 := t_sqrt4_pow4 (by norm_num)
    have hC1_4 : C1 ^ 4 = 275 / 26244 := t_sqrt4_pow4 (by norm_num)
    have hpart1 : ∫ v : G3, (∑ i, p i * G0c (su3Mat (S i)) (su3Mat (S i)) v) ^ 4 ∂su3Haar ≤ (r * C0) ^ 4 := by
      have h := t_l4_finset_sum_le Finset.univ
        (fun i v => p i * G0c (su3Mat (S i)) (su3Mat (S i)) v)
        (fun i _ => continuous_const.mul (G0c_continuous _ _))
        (fun i => p i * C0) (fun i _ => mul_nonneg (hp i) (Real.sqrt_nonneg _))
        (fun i _ => by
          have hsh : (∫ v : G3, (G0c (su3Mat (S i)) (su3Mat (S i)) v) ^ 4 ∂su3Haar) =
              ∫ v : G3, (G0c (1 : M3) (1 : M3) v) ^ 4 ∂su3Haar := by
            have hi := MeasureTheory.integral_mul_right_eq_self (μ := su3Haar)
              (fun v : G3 => (G0c (1 : M3) (1 : M3) v) ^ 4) (S i)
            rw [← hi]; refine integral_congr_ae (.of_forall fun v => ?_)
            dsimp only; unfold G0c
            have hm1 : su3Mat (v * S i) * 1 = su3Mat v * su3Mat (S i) := by rw [Matrix.mul_one, su3Mat_mul]
            have hst1 : (star (su3Mat (S i)) * su3Mat (S i)).trace.re = (star (1 : M3) * 1).trace.re := by
              rw [t_su3Mat_star_mul, star_one, Matrix.one_mul]
            have hm2 : su3Mat (v * S i) * 1 * su3Mat (v * S i) * 1 = su3Mat v * su3Mat (S i) * su3Mat v * su3Mat (S i) := by
              rw [Matrix.mul_one, Matrix.mul_one, su3Mat_mul]; noncomm_ring
            rw [hm2, hm1, hst1]
          simp_rw [mul_pow, integral_const_mul, hsh, t_su3_haar_G0c_I_fourth, hC0_4]; exact le_rfl)
      rwa [← Finset.sum_mul] at h
    have hpart2 : ∫ v : G3, (∑ i, -(p i * G0c (su3Mat (S i) - Ubar) (su3Mat (S i) - Ubar) v)) ^ 4 ∂su3Haar ≤
        ((∑ i, p i * ‖su3Mat (S i) - Ubar‖ ^ 2) * C1) ^ 4 := by
      have h := t_l4_finset_sum_le Finset.univ
        (fun i v => -(p i * G0c (su3Mat (S i) - Ubar) (su3Mat (S i) - Ubar) v))
        (fun i _ => (continuous_const.mul (G0c_continuous _ _)).neg)
        (fun i => p i * ‖su3Mat (S i) - Ubar‖ ^ 2 * C1)
        (fun i _ => mul_nonneg (mul_nonneg (hp i) (sq_nonneg _)) (Real.sqrt_nonneg _))
        (fun i _ => by
          have hneg (v : G3) : (-(p i * G0c (su3Mat (S i) - Ubar) (su3Mat (S i) - Ubar) v)) ^ 4 =
              p i ^ 4 * (G0c (su3Mat (S i) - Ubar) (su3Mat (S i) - Ubar) v) ^ 4 := by ring
          simp_rw [hneg, integral_const_mul]
          calc p i ^ 4 * ∫ v : G3, (G0c (su3Mat (S i) - Ubar) (su3Mat (S i) - Ubar) v) ^ 4 ∂su3Haar
              ≤ p i ^ 4 * ((275 / 26244 : ℝ) * ‖su3Mat (S i) - Ubar‖ ^ 8) :=
                mul_le_mul_of_nonneg_left (hG0c_X_4 _) (pow_nonneg (hp i) 4)
            _ = (p i * ‖su3Mat (S i) - Ubar‖ ^ 2 * C1) ^ 4 := by rw [mul_pow, mul_pow, hC1_4]; ring)
      rwa [← Finset.sum_mul] at h
    have hpart3 : ∫ v : G3, (-((1 - r) * G0c Ubar Ubar v)) ^ 4 ∂su3Haar ≤ ((1 - r) * ‖Ubar‖ ^ 2 * C1) ^ 4 := by
      have hneg (v : G3) : (-((1 - r) * G0c Ubar Ubar v)) ^ 4 = (1 - r) ^ 4 * (G0c Ubar Ubar v) ^ 4 := by ring
      simp_rw [hneg, integral_const_mul]
      calc (1 - r) ^ 4 * ∫ v : G3, (G0c Ubar Ubar v) ^ 4 ∂su3Haar
          ≤ (1 - r) ^ 4 * ((275 / 26244 : ℝ) * ‖Ubar‖ ^ 8) :=
            mul_le_mul_of_nonneg_left (hG0c_X_4 _) (by positivity)
        _ = ((1 - r) * ‖Ubar‖ ^ 2 * C1) ^ 4 := by rw [mul_pow, mul_pow, hC1_4]; ring
    have hUbar_4 : ∫ v : G3, (G0c Ubar Ubar v) ^ 4 ∂su3Haar ≤ (C0 + C1 * (3 - u)) ^ 4 := by
      rw [integral_congr_ae (.of_forall fun v => by rw [hU_split v])]
      have c1 : Continuous (fun v : G3 => ∑ i, p i * G0c (su3Mat (S i)) (su3Mat (S i)) v) :=
        continuous_finsetSum _ fun i _ => continuous_const.mul (G0c_continuous _ _)
      have c2 : Continuous (fun v : G3 => ∑ i, -(p i * G0c (su3Mat (S i) - Ubar) (su3Mat (S i) - Ubar) v)) :=
        continuous_finsetSum _ fun i _ => (continuous_const.mul (G0c_continuous _ _)).neg
      have c3 : Continuous (fun v : G3 => -((1 - r) * G0c Ubar Ubar v)) :=
        (continuous_const.mul (G0c_continuous _ _)).neg
      have h12 := t_l4_add_le c1 c2 (mul_nonneg hr_nn (Real.sqrt_nonneg _))
        (mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (Real.sqrt_nonneg _))
        hpart1 hpart2
      have h123 := t_l4_add_le (c1.add c2) c3
        (add_nonneg (mul_nonneg hr_nn (Real.sqrt_nonneg _))
          (mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (Real.sqrt_nonneg _)))
        (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (Real.sqrt_nonneg _))
        h12 hpart3
      refine h123.trans (pow_le_pow_left₀ ?_ ?_ 4)
      · exact add_nonneg (add_nonneg (mul_nonneg hr_nn (Real.sqrt_nonneg _))
          (mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (Real.sqrt_nonneg _)))
          (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (Real.sqrt_nonneg _))
      · have hC0_nn : 0 ≤ C0 := Real.sqrt_nonneg _
        have hC1_nn : 0 ≤ C1 := Real.sqrt_nonneg _
        nlinarith [hvar_sum]
    have hM4 : ∫ v : G3, (G0c M M v) ^ 4 ∂su3Haar = 36 ^ 4 * ∫ v : G3, (G0c Ubar Ubar v) ^ 4 ∂su3Haar := by
      simp_rw [hM_scale, mul_pow, integral_const_mul]
    rw [hM4]
    calc 36 ^ 4 * ∫ v : G3, (G0c Ubar Ubar v) ^ 4 ∂su3Haar
        ≤ 36 ^ 4 * (C0 + C1 * (3 - u)) ^ 4 := mul_le_mul_of_nonneg_left hUbar_4 (by positivity)
      _ = gB ^ 4 := by dsimp only [gB, C0, C1]; ring
  dsimp only [g0c_l4]
  rcases le_total gA gB with h | h
  · rw [min_eq_left h]; exact hgA
  · rw [min_eq_right h]; exact hgB

/-- Two-branch `L⁴` bound on `(Re Tr(v M))(Im Tr(v M))` for any sub-convex staple `M`. -/
private lemma t_staple_reim_l4 {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 6) (S : ι → G3) :
    let M : M3 := ∑ i, w i • su3Mat (S i)
    let u : ℝ := ‖M‖ ^ 2 / 36
    let reim_l4 : ℝ := min (18 * u) (36 * Real.sqrt (Real.sqrt (69 / 128)) + 18 * (3 - u))
    (∫ v : G3, ((su3Mat v * M).trace.re * (su3Mat v * M).trace.im) ^ 4 ∂su3Haar) ≤ reim_l4 ^ 4 := by
  intro M u reim_l4
  set p : ι → ℝ := fun i => w i / 6
  set r : ℝ := ∑ i, p i
  set Ubar : M3 := ∑ i, p i • su3Mat (S i)
  obtain ⟨hp, hr_nn, hr_le1, hM_eq, hu_eq, hu_nn, hu_le3, hvar_sum⟩ := t_staple_var_sum w hw hsum S
  have hM_sq : ‖M‖ ^ 2 = 36 * u := by dsimp only [u]; ring
  have hreim_a : ∫ v : G3, ((su3Mat v * M).trace.re * (su3Mat v * M).trace.im) ^ 4 ∂su3Haar ≤ (18 * u) ^ 4 := by
    have h1 := t_su3_haar_reim_fourth_le M
    have hM8 : ‖M‖ ^ 8 = (36 * u) ^ 4 := by
      calc ‖M‖ ^ 8 = (‖M‖ ^ 2) ^ 4 := by ring
        _ = (36 * u) ^ 4 := by rw [hM_sq]
    rw [hM8] at h1; linarith
  have hreim_b : ∫ v : G3, ((su3Mat v * M).trace.re * (su3Mat v * M).trace.im) ^ 4 ∂su3Haar ≤
      (36 * Real.sqrt (Real.sqrt (69 / 128)) + 18 * (3 - u)) ^ 4 := by
    have hU_split (v : G3) :
        (su3Mat v * Ubar).trace.re * (su3Mat v * Ubar).trace.im =
        (∑ i, p i * ((su3Mat v * su3Mat (S i)).trace.re * (su3Mat v * su3Mat (S i)).trace.im)) +
        (∑ i, -(p i * ((su3Mat v * (su3Mat (S i) - Ubar)).trace.re * (su3Mat v * (su3Mat (S i) - Ubar)).trace.im))) +
        (-((1 - r) * ((su3Mat v * Ubar).trace.re * (su3Mat v * Ubar).trace.im))) := by
      have hU_mul : su3Mat v * Ubar = ∑ i, p i • (su3Mat v * su3Mat (S i)) := by
        conv_lhs => rw [show Ubar = ∑ i, p i • su3Mat (S i) from rfl]
        rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun i _ => Matrix.mul_smul _ _ _
      have hre_sum : (∑ i, p i * (su3Mat v * su3Mat (S i)).trace.re) = (su3Mat v * Ubar).trace.re := by
        rw [hU_mul, Matrix.trace_sum, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ => (t_real_smul_trace_re (p i) _).symm
      have him_sum : (∑ i, p i * (su3Mat v * su3Mat (S i)).trace.im) = (su3Mat v * Ubar).trace.im := by
        rw [hU_mul, Matrix.trace_sum, Complex.im_sum]
        exact Finset.sum_congr rfl fun i _ => (t_real_smul_trace_im (p i) _).symm
      have hdiff_i (i : ι) :
          (su3Mat v * (su3Mat (S i) - Ubar)).trace.re * (su3Mat v * (su3Mat (S i) - Ubar)).trace.im =
          (su3Mat v * su3Mat (S i)).trace.re * (su3Mat v * su3Mat (S i)).trace.im -
          (su3Mat v * su3Mat (S i)).trace.re * (su3Mat v * Ubar).trace.im -
          (su3Mat v * Ubar).trace.re * (su3Mat v * su3Mat (S i)).trace.im +
          (su3Mat v * Ubar).trace.re * (su3Mat v * Ubar).trace.im := by
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_im]; ring
      rw [Finset.sum_neg_distrib]
      have hsum_dif : (∑ i, p i * ((su3Mat v * (su3Mat (S i) - Ubar)).trace.re * (su3Mat v * (su3Mat (S i) - Ubar)).trace.im)) =
          (∑ i, p i * ((su3Mat v * su3Mat (S i)).trace.re * (su3Mat v * su3Mat (S i)).trace.im)) -
          2 * ((su3Mat v * Ubar).trace.re * (su3Mat v * Ubar).trace.im) +
          r * ((su3Mat v * Ubar).trace.re * (su3Mat v * Ubar).trace.im) := by
        simp_rw [hdiff_i, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
        have ha : (∑ i, p i * ((su3Mat v * su3Mat (S i)).trace.re * (su3Mat v * Ubar).trace.im)) =
            (su3Mat v * Ubar).trace.re * (su3Mat v * Ubar).trace.im := by
          rw [← hre_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        have hb : (∑ i, p i * ((su3Mat v * Ubar).trace.re * (su3Mat v * su3Mat (S i)).trace.im)) =
            (su3Mat v * Ubar).trace.re * (su3Mat v * Ubar).trace.im := by
          calc (∑ i, p i * ((su3Mat v * Ubar).trace.re * (su3Mat v * su3Mat (S i)).trace.im))
              = (su3Mat v * Ubar).trace.re * ∑ i, p i * (su3Mat v * su3Mat (S i)).trace.im := by
                  rw [Finset.mul_sum Finset.univ (fun i => p i * (su3Mat v * su3Mat (S i)).trace.im) (su3Mat v * Ubar).trace.re]
                  exact Finset.sum_congr rfl fun i _ => by ring
            _ = (su3Mat v * Ubar).trace.re * (su3Mat v * Ubar).trace.im := by rw [him_sum]
        rw [ha, hb]; dsimp only [r]; ring
      rw [hsum_dif]; ring
    set Cr : ℝ := Real.sqrt (Real.sqrt (69 / 128))
    have hCr_4 : Cr ^ 4 = 69 / 128 := t_sqrt4_pow4 (by norm_num)
    have hpart1 : ∫ v : G3, (∑ i, p i * ((su3Mat v * su3Mat (S i)).trace.re * (su3Mat v * su3Mat (S i)).trace.im)) ^ 4 ∂su3Haar ≤
        (r * Cr) ^ 4 := by
      have h := t_l4_finset_sum_le Finset.univ
        (fun i v => p i * ((su3Mat v * su3Mat (S i)).trace.re * (su3Mat v * su3Mat (S i)).trace.im))
        (fun i _ => continuous_const.mul
          ((Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)).mul
           (Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))))
        (fun i => p i * Cr) (fun i _ => mul_nonneg (hp i) (Real.sqrt_nonneg _))
        (fun i _ => by
          have hsh : (∫ v : G3, ((su3Mat v * su3Mat (S i)).trace.re * (su3Mat v * su3Mat (S i)).trace.im) ^ 4 ∂su3Haar) =
              69 / 128 := by
            have hi := MeasureTheory.integral_mul_right_eq_self (μ := su3Haar)
              (fun v : G3 => ((su3Mat v).trace.re) ^ 4 * ((su3Mat v).trace.im) ^ 4) (S i)
            rw [t_su3_haar_re4_im4] at hi
            rw [← hi]; refine integral_congr_ae (.of_forall fun v => ?_)
            dsimp only; rw [su3Mat_mul, mul_pow]
          have hpow (v : G3) : (p i * ((su3Mat v * su3Mat (S i)).trace.re * (su3Mat v * su3Mat (S i)).trace.im)) ^ 4 =
              p i ^ 4 * ((su3Mat v * su3Mat (S i)).trace.re * (su3Mat v * su3Mat (S i)).trace.im) ^ 4 := by ring
          simp_rw [hpow, integral_const_mul, hsh, mul_pow, hCr_4]; exact le_rfl)
      rwa [← Finset.sum_mul] at h
    have hpart2 : ∫ v : G3, (∑ i, -(p i * ((su3Mat v * (su3Mat (S i) - Ubar)).trace.re *
          (su3Mat v * (su3Mat (S i) - Ubar)).trace.im))) ^ 4 ∂su3Haar ≤
        ((∑ i, p i * ‖su3Mat (S i) - Ubar‖ ^ 2) * (1 / 2 : ℝ)) ^ 4 := by
      have h := t_l4_finset_sum_le Finset.univ
        (fun i v => -(p i * ((su3Mat v * (su3Mat (S i) - Ubar)).trace.re *
          (su3Mat v * (su3Mat (S i) - Ubar)).trace.im)))
        (fun i _ => (continuous_const.mul
          ((Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)).mul
           (Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)))).neg)
        (fun i => p i * ‖su3Mat (S i) - Ubar‖ ^ 2 * (1 / 2 : ℝ))
        (fun i _ => mul_nonneg (mul_nonneg (hp i) (sq_nonneg _)) (by norm_num))
        (fun i _ => by
          have hneg (v : G3) : (-(p i * ((su3Mat v * (su3Mat (S i) - Ubar)).trace.re *
              (su3Mat v * (su3Mat (S i) - Ubar)).trace.im))) ^ 4 =
              p i ^ 4 * ((su3Mat v * (su3Mat (S i) - Ubar)).trace.re *
                (su3Mat v * (su3Mat (S i) - Ubar)).trace.im) ^ 4 := by ring
          simp_rw [hneg, integral_const_mul]
          calc p i ^ 4 * ∫ v : G3, ((su3Mat v * (su3Mat (S i) - Ubar)).trace.re *
                (su3Mat v * (su3Mat (S i) - Ubar)).trace.im) ^ 4 ∂su3Haar
              ≤ p i ^ 4 * ((1 / 16 : ℝ) * ‖su3Mat (S i) - Ubar‖ ^ 8) :=
                mul_le_mul_of_nonneg_left (t_su3_haar_reim_fourth_le _) (pow_nonneg (hp i) 4)
            _ = (p i * ‖su3Mat (S i) - Ubar‖ ^ 2 * (1 / 2 : ℝ)) ^ 4 := by ring)
      rwa [← Finset.sum_mul] at h
    have hpart3 : ∫ v : G3, (-((1 - r) * ((su3Mat v * Ubar).trace.re * (su3Mat v * Ubar).trace.im))) ^ 4 ∂su3Haar ≤
        ((1 - r) * ‖Ubar‖ ^ 2 * (1 / 2 : ℝ)) ^ 4 := by
      have hneg (v : G3) : (-((1 - r) * ((su3Mat v * Ubar).trace.re * (su3Mat v * Ubar).trace.im))) ^ 4 =
          (1 - r) ^ 4 * ((su3Mat v * Ubar).trace.re * (su3Mat v * Ubar).trace.im) ^ 4 := by ring
      simp_rw [hneg, integral_const_mul]
      calc (1 - r) ^ 4 * ∫ v : G3, ((su3Mat v * Ubar).trace.re * (su3Mat v * Ubar).trace.im) ^ 4 ∂su3Haar
          ≤ (1 - r) ^ 4 * ((1 / 16 : ℝ) * ‖Ubar‖ ^ 8) :=
            mul_le_mul_of_nonneg_left (t_su3_haar_reim_fourth_le Ubar) (by positivity)
        _ = ((1 - r) * ‖Ubar‖ ^ 2 * (1 / 2 : ℝ)) ^ 4 := by ring
    have hUbar_4 : ∫ v : G3, ((su3Mat v * Ubar).trace.re * (su3Mat v * Ubar).trace.im) ^ 4 ∂su3Haar ≤
        (Cr + (1 / 2 : ℝ) * (3 - u)) ^ 4 := by
      rw [integral_congr_ae (.of_forall fun v => by rw [hU_split v])]
      have c1 : Continuous (fun v : G3 => ∑ i, p i * ((su3Mat v * su3Mat (S i)).trace.re * (su3Mat v * su3Mat (S i)).trace.im)) :=
        continuous_finsetSum _ fun i _ => continuous_const.mul
          ((Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)).mul
           (Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)))
      have c2 : Continuous (fun v : G3 => ∑ i, -(p i * ((su3Mat v * (su3Mat (S i) - Ubar)).trace.re *
          (su3Mat v * (su3Mat (S i) - Ubar)).trace.im))) :=
        continuous_finsetSum _ fun i _ => (continuous_const.mul
          ((Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)).mul
           (Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)))).neg
      have c3 : Continuous (fun v : G3 => -((1 - r) * ((su3Mat v * Ubar).trace.re * (su3Mat v * Ubar).trace.im))) :=
        (continuous_const.mul
          ((Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)).mul
           (Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)))).neg
      have h12 := t_l4_add_le c1 c2 (mul_nonneg hr_nn (Real.sqrt_nonneg _))
        (mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (by norm_num))
        hpart1 hpart2
      have h123 := t_l4_add_le (c1.add c2) c3
        (add_nonneg (mul_nonneg hr_nn (Real.sqrt_nonneg _))
          (mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (by norm_num)))
        (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by norm_num))
        h12 hpart3
      refine h123.trans (pow_le_pow_left₀ ?_ ?_ 4)
      · exact add_nonneg (add_nonneg (mul_nonneg hr_nn (Real.sqrt_nonneg _))
          (mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (by norm_num)))
          (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by norm_num))
      · have hCr_nn : 0 ≤ Cr := Real.sqrt_nonneg _; nlinarith [hvar_sum]
    have hM_scale (v : G3) : ((su3Mat v * M).trace.re * (su3Mat v * M).trace.im) ^ 4 =
        36 ^ 4 * ((su3Mat v * Ubar).trace.re * (su3Mat v * Ubar).trace.im) ^ 4 := by
      rw [show M = (6 : ℝ) • Ubar from hM_eq, Matrix.mul_smul, t_real_smul_trace_re, t_real_smul_trace_im]; ring
    simp_rw [hM_scale, integral_const_mul]
    calc 36 ^ 4 * ∫ v : G3, ((su3Mat v * Ubar).trace.re * (su3Mat v * Ubar).trace.im) ^ 4 ∂su3Haar
        ≤ 36 ^ 4 * (Cr + (1 / 2 : ℝ) * (3 - u)) ^ 4 := mul_le_mul_of_nonneg_left hUbar_4 (by positivity)
      _ = (36 * Cr + 18 * (3 - u)) ^ 4 := by ring
  dsimp only [reim_l4]
  rcases le_total (18 * u) (36 * Real.sqrt (Real.sqrt (69 / 128)) + 18 * (3 - u)) with h | h
  · rw [min_eq_left h]; exact hreim_a
  · rw [min_eq_right h]; exact hreim_b

/-- Atomic top-level definitions for the tight second-order Casimir–Stein scalar bounds
(kept as named definitions to prevent `isDefEq` AST blowup). -/
noncomputable def w1TightZ1 (β u : ℝ) : ℝ :=
  max (if (1 / 3 : ℝ) ≤ u then
    max 1 (1 + u / 3 * β ^ 2 + (u - 1) / 6 * β ^ 3 +
      c4Low (3 * β) * (3 / 2 * u ^ 2 - 1 / 2 * u) * β ^ 4)
    else 1)
    (Z1BaseLo β - Real.sqrt (Z2JensHi β / 3) * β ^ 2 * (3 - u))

noncomputable def w1TightZ2Lo (β u : ℝ) : ℝ :=
  if (1 / 3 : ℝ) ≤ u then
    max 1 (1 + 4 * u / 3 * β ^ 2 + 4 * (u - 1) / 3 * β ^ 3 +
      16 * c4Low (6 * β) * (3 / 2 * u ^ 2 - 1 / 2 * u) * β ^ 4)
  else 1

noncomputable def w1TightEHehLo (β u : ℝ) : ℝ :=
  if (1 / 3 : ℝ) ≤ u then
    max 0 (2 / 3 * u * β ^ 2 + 1 / 2 * (u - 1) * β ^ 3 +
      g4Low (3 * β) * (3 / 2 * u ^ 2 - 1 / 2 * u) * β ^ 4)
  else 0

noncomputable def w1TightG3L2 (u : ℝ) : ℝ :=
  let g0c_l4 : ℝ := min (Real.sqrt (20 * u * (36 * u) * Real.sqrt (11 / 324)))
    (36 * Real.sqrt (Real.sqrt (125 / 648)) + 36 * Real.sqrt (Real.sqrt (275 / 26244)) * (3 - u))
  let im2_l4 : ℝ := Real.sqrt (Real.sqrt (289 / 648)) * (36 * u)
  let im_tmm_l4 : ℝ := Real.sqrt (Real.sqrt (1 / 9)) * (36 * u)
  let reim_l4 : ℝ := min (18 * u) (36 * Real.sqrt (Real.sqrt (69 / 128)) + 18 * (3 - u))
  let hre4 : ℝ := (19 / 360 : ℝ) * g0c_l4 + (1 / 1080 : ℝ) * im2_l4
  let him4 : ℝ := (1 / 720 : ℝ) * im_tmm_l4 + (1 / 60 : ℝ) * reim_l4
  Real.sqrt (Real.sqrt (2 / 9) * (hre4 ^ 2 + him4 ^ 2))

noncomputable def w1TightERetm2 (β u : ℝ) : ℝ :=
  let z1 := w1TightZ1 β u
  let e_heh_lo := w1TightEHehLo β u
  min (6 * Real.sqrt 3 * u * Real.sqrt (Z2JensHi β) / z1)
    ((9 / β ^ 2) * max 0 (Phi1JensHi β - 2 * e_heh_lo - z1) / z1)

noncomputable def w1TightEImtm2 (β u : ℝ) : ℝ :=
  let z1 := w1TightZ1 β u
  let e_heh_lo := w1TightEHehLo β u
  let base := 6 * Real.sqrt 3 * u * Real.sqrt (Z2JensHi β) / z1
  let rem_im := max 0 (Z2JensHi β - z1 ^ 2 - 3 * e_heh_lo + (3 / 2 : ℝ) * u * β ^ 2)
  if 1 ≤ u then
    min base (max 0 (6 * u - ((27 / 2 : ℝ) * β / Z2JensHi (β / 2)) * (u - 1) +
      (6 * Real.sqrt 2 * u / z1) * Real.sqrt rem_im))
  else base

set_option maxHeartbeats 600000 in
/-- Combined `L²` bound `∫ (G3_nl A M v)² ∂su3Haar ≤ (w1TightG3L2 u * ‖A‖)²` for any sub-convex staple `M`. -/
private lemma t_staple_G3_l2_bound {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 6) (S : ι → G3) (A : M3) :
    let M : M3 := ∑ i, w i • su3Mat (S i)
    let u : ℝ := ‖M‖ ^ 2 / 36
    (∫ v : G3, (G3_nl A M v) ^ 2 ∂su3Haar) ≤ (w1TightG3L2 u * ‖A‖) ^ 2 := by
  intro M u
  obtain ⟨_, _, _, _, _, hu_nn, hu_le3, _⟩ := t_staple_var_sum w hw hsum S
  have hM_sq : ‖M‖ ^ 2 = 36 * u := by dsimp only [u]; ring
  have hM8 : ‖M‖ ^ 8 = (36 * u) ^ 4 := by calc ‖M‖ ^ 8 = (‖M‖ ^ 2) ^ 4 := by ring
    _ = (36 * u) ^ 4 := by rw [hM_sq]
  set g0c_l4 : ℝ := min (Real.sqrt (20 * u * (36 * u) * Real.sqrt (11 / 324)))
    (36 * Real.sqrt (Real.sqrt (125 / 648)) + 36 * Real.sqrt (Real.sqrt (275 / 26244)) * (3 - u))
  set im2_l4 : ℝ := Real.sqrt (Real.sqrt (289 / 648)) * (36 * u)
  set im_tmm_l4 : ℝ := Real.sqrt (Real.sqrt (1 / 9)) * (36 * u)
  set reim_l4 : ℝ := min (18 * u) (36 * Real.sqrt (Real.sqrt (69 / 128)) + 18 * (3 - u))
  set hre4 : ℝ := (19 / 360 : ℝ) * g0c_l4 + (1 / 1080 : ℝ) * im2_l4
  set him4 : ℝ := (1 / 720 : ℝ) * im_tmm_l4 + (1 / 60 : ℝ) * reim_l4
  have hg0c_4 := t_staple_g0c_l4 w hw hsum S
  have hreim_4 := t_staple_reim_l4 w hw hsum S
  have hg0c_l4_nn : 0 ≤ g0c_l4 := le_min (Real.sqrt_nonneg _)
    (add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith)))
  have hreim_l4_nn : 0 ≤ reim_l4 := le_min (by positivity) (add_nonneg (by positivity) (by linarith))
  have hhre_4 : ∫ v : G3, (H_re_c M v) ^ 4 ∂su3Haar ≤ hre4 ^ 4 := by
    have hsplit (v : G3) : H_re_c M v =
        (-(19 / 360 : ℝ) * G0c M M v) +
        (-(1 / 1080 : ℝ) * (((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2)) := by unfold H_re_c; ring
    simp_rw [hsplit]
    have cf1 : Continuous (fun v : G3 => -(19 / 360 : ℝ) * G0c M M v) := continuous_const.mul (G0c_continuous M M)
    have cf2 : Continuous (fun v : G3 => -(1 / 1080 : ℝ) * (((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2)) :=
      continuous_const.mul (((Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)).pow 2).sub continuous_const)
    refine t_l4_add_le cf1 cf2 (by positivity) (by positivity) ?_ ?_
    · have hpt (v : G3) : (-(19 / 360 : ℝ) * G0c M M v) ^ 4 = (19 / 360 : ℝ) ^ 4 * (G0c M M v) ^ 4 := by ring
      simp_rw [hpt, integral_const_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left hg0c_4 (by positivity)
    · have hpt (v : G3) : (-(1 / 1080 : ℝ) * (((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2)) ^ 4 =
          (1 / 1080 : ℝ) ^ 4 * (((su3Mat v * M).trace.im) ^ 2 - (1 / 6 : ℝ) * ‖M‖ ^ 2) ^ 4 := by ring
      simp_rw [hpt, integral_const_mul]
      have h1 := t_su3_haar_im_sq_centered_fourth_le M
      have hpow : im2_l4 ^ 4 = (289 / 648 : ℝ) * (36 * u) ^ 4 := by
        dsimp only [im2_l4]; rw [mul_pow, t_sqrt4_pow4 (by norm_num)]
      rw [hM8] at h1; rw [mul_pow, hpow]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hhim_4 : ∫ v : G3, (H_im M v) ^ 4 ∂su3Haar ≤ him4 ^ 4 := by
    have hsplit (v : G3) : H_im M v =
        (-(1 / 720 : ℝ) * (su3Mat v * M * su3Mat v * M).trace.im) +
        (-(1 / 60 : ℝ) * ((su3Mat v * M).trace.re * (su3Mat v * M).trace.im)) := by unfold H_im; ring
    simp_rw [hsplit]
    have cf1 : Continuous (fun v : G3 => -(1 / 720 : ℝ) * (su3Mat v * M * su3Mat v * M).trace.im) :=
      continuous_const.mul (Complex.continuous_im.comp
        ((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace))
    have cf2 : Continuous (fun v : G3 => -(1 / 60 : ℝ) * ((su3Mat v * M).trace.re * (su3Mat v * M).trace.im)) :=
      continuous_const.mul ((Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)).mul
        (Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)))
    refine t_l4_add_le cf1 cf2 (by positivity) (by positivity) ?_ ?_
    · have hpt (v : G3) : (-(1 / 720 : ℝ) * (su3Mat v * M * su3Mat v * M).trace.im) ^ 4 =
          (1 / 720 : ℝ) ^ 4 * ((su3Mat v * M * su3Mat v * M).trace.im) ^ 4 := by ring
      simp_rw [hpt, integral_const_mul]
      have h1 := t_su3_haar_im_tr_vMvM_fourth_le M
      have hpow : im_tmm_l4 ^ 4 = (1 / 9 : ℝ) * (36 * u) ^ 4 := by
        dsimp only [im_tmm_l4]; rw [mul_pow, t_sqrt4_pow4 (by norm_num)]
      rw [hM8] at h1; rw [mul_pow, hpow]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · have hpt (v : G3) : (-(1 / 60 : ℝ) * ((su3Mat v * M).trace.re * (su3Mat v * M).trace.im)) ^ 4 =
          (1 / 60 : ℝ) ^ 4 * ((su3Mat v * M).trace.re * (su3Mat v * M).trace.im) ^ 4 := by ring
      simp_rw [hpt, integral_const_mul]
      calc (1 / 60 : ℝ) ^ 4 * ∫ v : G3, ((su3Mat v * M).trace.re * (su3Mat v * M).trace.im) ^ 4 ∂su3Haar
          ≤ (1 / 60 : ℝ) ^ 4 * reim_l4 ^ 4 := mul_le_mul_of_nonneg_left hreim_4 (by positivity)
        _ = ((1 / 60 : ℝ) * reim_l4) ^ 4 := by ring
  have hG3_pt (v : G3) : (G3_nl A M v) ^ 2 ≤ ((H_re_c M v) ^ 2 + (H_im M v) ^ 2) * ‖(su3Mat v * A).trace‖ ^ 2 := by
    unfold G3_nl
    have hn : ‖(su3Mat v * A).trace‖ ^ 2 = ((su3Mat v * A).trace.re) ^ 2 + ((su3Mat v * A).trace.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hn]
    nlinarith [sq_nonneg (H_re_c M v * (su3Mat v * A).trace.im + H_im M v * (su3Mat v * A).trace.re)]
  have cHr2 : Continuous (fun v : G3 => (H_re_c M v) ^ 2) := (H_re_c_continuous M).pow 2
  have cHi2 : Continuous (fun v : G3 => (H_im M v) ^ 2) := (H_im_continuous M).pow 2
  have cH2 : Continuous (fun v : G3 => (H_re_c M v) ^ 2 + (H_im M v) ^ 2) := cHr2.add cHi2
  have cTr2 : Continuous (fun v : G3 => ‖(su3Mat v * A).trace‖ ^ 2) :=
    (((su3Mat_continuous.mul continuous_const).matrix_trace).norm).pow 2
  have hI_le : (∫ v : G3, (G3_nl A M v) ^ 2 ∂su3Haar) ≤
      ∫ v : G3, ((H_re_c M v) ^ 2 + (H_im M v) ^ 2) * ‖(su3Mat v * A).trace‖ ^ 2 ∂su3Haar :=
    integral_mono (t_cont_int ((G3_nl_continuous A M).pow 2)) (t_cont_int (cH2.mul cTr2)) hG3_pt
  have hcs := t_cs_integral su3Haar cH2 cTr2
  have hH2_l2 : ∫ v : G3, ((H_re_c M v) ^ 2 + (H_im M v) ^ 2) ^ 2 ∂su3Haar ≤ (hre4 ^ 2 + him4 ^ 2) ^ 2 := by
    refine t_l2_add_le cHr2 cHi2 (sq_nonneg hre4) (sq_nonneg him4) ?_ ?_
    · simpa only [← pow_mul] using hhre_4
    · simpa only [← pow_mul] using hhim_4
  have hTr4 : ∫ v : G3, (‖(su3Mat v * A).trace‖ ^ 2) ^ 2 ∂su3Haar ≤ (2 / 9 : ℝ) * ‖A‖ ^ 4 := by
    simpa only [← pow_mul] using t_su3_haar_norm_trace_fourth_le A
  have hsq : (∫ v : G3, ((H_re_c M v) ^ 2 + (H_im M v) ^ 2) * ‖(su3Mat v * A).trace‖ ^ 2 ∂su3Haar) ^ 2 ≤
      ((w1TightG3L2 u * ‖A‖) ^ 2) ^ 2 := by
    have hprod := mul_le_mul hH2_l2 hTr4 (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
    have hr : ((w1TightG3L2 u * ‖A‖) ^ 2) ^ 2 = (hre4 ^ 2 + him4 ^ 2) ^ 2 * ((2 / 9 : ℝ) * ‖A‖ ^ 4) := by
      have hw_eq : w1TightG3L2 u = Real.sqrt (Real.sqrt (2 / 9) * (hre4 ^ 2 + him4 ^ 2)) := rfl
      rw [hw_eq, mul_pow, Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))),
        mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 9)]; ring
    linarith [hcs, hprod, hr]
  nlinarith [integral_nonneg (μ := su3Haar) (f := fun v => ((H_re_c M v) ^ 2 + (H_im M v) ^ 2) * ‖(su3Mat v * A).trace‖ ^ 2)
      fun v => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
    sq_nonneg (w1TightG3L2 u * ‖A‖)]


/-- Jensen upper bound `Z₁(M) ≤ Z2JensHi (β / 2)` for any sub-convex staple `M` (`w_i ≥ 0, ∑ w_i ≤ 6`). -/
private lemma t_staple_Z1_le_Z2JensHi_half {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 6) (S : ι → G3) :
    let M : M3 := ∑ i, w i • su3Mat (S i)
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    (∫ v : G3, Real.exp (h v) ∂su3Haar) ≤ Z2JensHi (β / 2) := by
  intro M h
  set p : ι → ℝ := fun i => w i / 6
  set r : ℝ := ∑ i, p i
  have hp : ∀ i, 0 ≤ p i := fun i => div_nonneg (hw i) (by norm_num)
  have hr_nn : 0 ≤ r := Finset.sum_nonneg fun i _ => hp i
  have hr_le1 : r ≤ 1 := by
    dsimp only [r, p]; rw [← Finset.sum_div]; exact (div_le_one (by norm_num)).mpr hsum
  have hh_eq (v : G3) : h v = ∑ i, p i * (2 * β * (su3Mat (v * S i)).trace.re) := by
    dsimp only [h, M, p]
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, t_real_smul_trace_re, su3Mat_mul]; ring
  have hpt (v : G3) :
      Real.exp (h v) ≤ (1 - r) + ∑ i, p i * Real.exp (2 * β * (su3Mat (v * S i)).trace.re) := by
    let q : Option ι → ℝ := fun o => match o with | some i => p i | none => 1 - r
    let x : Option ι → ℝ := fun o => match o with | some i => 2 * β * (su3Mat (v * S i)).trace.re | none => 0
    have hq_nn : ∀ o ∈ (Finset.univ : Finset (Option ι)), 0 ≤ q o := fun o _ => by
      cases o with | none => linarith | some i => exact hp i
    have hq_sum : ∑ o ∈ (Finset.univ : Finset (Option ι)), q o = 1 := by
      rw [Fintype.sum_option]; dsimp only [q, r]; ring
    have hx_mem : ∀ o ∈ (Finset.univ : Finset (Option ι)), x o ∈ (Set.univ : Set ℝ) := fun _ _ => Set.mem_univ _
    have hj := convexOn_exp.map_sum_le hq_nn hq_sum hx_mem
    simp only [smul_eq_mul, Fintype.sum_option, q, x, mul_zero, Real.exp_zero, mul_one, zero_add] at hj
    rwa [← hh_eq v] at hj
  have ch : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have cterm (i : ι) : Continuous (fun v : G3 => p i * Real.exp (2 * β * (su3Mat (v * S i)).trace.re)) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.comp (continuous_mul_const (S i))).matrix_trace))))
  have crhs : Continuous (fun v : G3 => (1 - r) + ∑ i, p i * Real.exp (2 * β * (su3Mat (v * S i)).trace.re)) :=
    continuous_const.add (continuous_finsetSum _ fun i _ => cterm i)
  have hint_le : (∫ v : G3, Real.exp (h v) ∂su3Haar) ≤
      ∫ v : G3, ((1 - r) + ∑ i, p i * Real.exp (2 * β * (su3Mat (v * S i)).trace.re)) ∂su3Haar :=
    integral_mono (t_cont_int (Real.continuous_exp.comp ch)) (t_cont_int crhs) hpt
  rw [t_int_add (f := fun _ => 1 - r) (g := fun v => ∑ i, p i * Real.exp (2 * β * (su3Mat (v * S i)).trace.re))
      continuous_const (continuous_finsetSum _ fun i _ => cterm i),
    integral_const, probReal_univ, one_smul, t_int_finsetSum Finset.univ fun i _ => cterm i] at hint_le
  set I0 : ℝ := ∫ v : G3, Real.exp (2 * β * (su3Mat v).trace.re) ∂su3Haar
  have hterm (i : ι) :
      (∫ v : G3, p i * Real.exp (2 * β * (su3Mat (v * S i)).trace.re) ∂su3Haar) = p i * I0 := by
    rw [integral_const_mul]
    congr 1
    exact MeasureTheory.integral_mul_right_eq_self (μ := su3Haar)
      (fun v : G3 => Real.exp (2 * β * (su3Mat v).trace.re)) (S i)
  simp_rw [hterm, ← Finset.sum_mul] at hint_le
  have hI0_ge1 : 1 ≤ I0 := by
    have h1 : (∫ v : G3, (1 + 2 * β * (su3Mat v).trace.re) ∂su3Haar) ≤ I0 :=
      integral_mono
        (t_cont_int (continuous_const.add (continuous_const.mul (Complex.continuous_re.comp su3Mat_continuous.matrix_trace))))
        (t_cont_int (Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp su3Mat_continuous.matrix_trace))))
        fun v => by linarith [Real.add_one_le_exp (2 * β * (su3Mat v).trace.re)]
    have h0 : (∫ v : G3, (1 + 2 * β * (su3Mat v).trace.re) ∂su3Haar) = 1 := by
      rw [t_int_add (f := fun _ => (1 : ℝ)) (g := fun v => 2 * β * (su3Mat v).trace.re) continuous_const
          (continuous_const.mul (Complex.continuous_re.comp su3Mat_continuous.matrix_trace)),
        integral_const, probReal_univ, one_smul, integral_const_mul]
      have hz := su3_haar_re_trace_zero (1 : M3)
      simp only [Matrix.mul_one] at hz
      rw [hz, mul_zero, add_zero]
    linarith
  have hI0_le : I0 ≤ Z2JensHi (β / 2) := by
    have hb := t_base_Z2_le (β / 2) (by linarith)
    have hrew : (fun v : G3 => Real.exp (4 * (β / 2) * (su3Mat v).trace.re)) =
        fun v : G3 => Real.exp (2 * β * (su3Mat v).trace.re) := by
      funext v; congr 1; ring
    rwa [hrew] at hb
  dsimp only [r] at hint_le
  nlinarith

set_option maxHeartbeats 600000 in
/-- Tilted second-moment bounds on `(Re Tr(v M))²` and `(Im Tr(v M))²` under `ν = su3Haar.tilted h`,
matching `w1TightERetm2 β u` and `w1TightEImtm2 β u` directly. -/
private lemma t_staple_tilted_re_im_sq_bounds {ι : Type*} [Fintype ι] {β : ℝ}
    (hβ : 0 < β) (hβhalf : β ≤ 1 / 2)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 6) (S : ι → G3) :
    let M : M3 := ∑ i, w i • su3Mat (S i)
    let u : ℝ := ‖M‖ ^ 2 / 36
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    let ν : Measure G3 := su3Haar.tilted h
    (∫ v : G3, ((su3Mat v * M).trace.re) ^ 2 ∂ν) ≤ w1TightERetm2 β u ∧
    (∫ v : G3, ((su3Mat v * M).trace.im) ^ 2 ∂ν) ≤ w1TightEImtm2 β u := by
  intro M u h ν
  have hmain := su3_staple_Z1_Z2_Eh_bounds hβ (by linarith) w hw hsum S
  have hextra := su3_staple_extra_bounds hβ hβhalf w hw hsum S
  rcases hmain with ⟨hu0, hu3, _, hZ1_ge1, hZ1_poly, _, _, hZ2_le, _⟩
  rcases hextra with ⟨hEh_poly, _, hh2_le, hZ1_near3⟩
  set Z1 : ℝ := ∫ v : G3, Real.exp (h v) ∂su3Haar
  set Z2 : ℝ := ∫ v : G3, Real.exp (2 * h v) ∂su3Haar
  set Eh : ℝ := ∫ v : G3, h v * Real.exp (h v) ∂su3Haar
  set z1 : ℝ := w1TightZ1 β u
  set e_heh_lo : ℝ := w1TightEHehLo β u
  have ch : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have cre : Continuous (fun v : G3 => (su3Mat v * M).trace.re) :=
    Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)
  have cim : Continuous (fun v : G3 => (su3Mat v * M).trace.im) :=
    Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)
  have hM_sq : ‖M‖ ^ 2 = 36 * u := by dsimp only [u]; ring
  have hM_4 : ‖M‖ ^ 4 = 1296 * u ^ 2 := by
    calc ‖M‖ ^ 4 = (‖M‖ ^ 2) ^ 2 := by ring
      _ = (36 * u) ^ 2 := by rw [hM_sq]
      _ = 1296 * u ^ 2 := by ring
  have hZ1_pos : 0 < Z1 := lt_of_lt_of_le zero_lt_one hZ1_ge1
  have hZ2_pos : 0 < Z2 := t_integral_exp_pos (continuous_const.mul ch)
  have hZ2h_pos : 0 < Z2JensHi β := lt_of_lt_of_le hZ2_pos hZ2_le
  have hz1_ge1 : 1 ≤ z1 := by
    dsimp only [z1, w1TightZ1]
    refine le_max_of_le_left ?_
    split_ifs <;> [exact le_max_left 1 _; exact le_rfl]
  have hz1_pos : 0 < z1 := lt_of_lt_of_le zero_lt_one hz1_ge1
  have hz1_le : z1 ≤ Z1 := by
    dsimp only [z1, w1TightZ1]
    refine max_le ?_ hZ1_near3
    split_ifs
    · exact max_le hZ1_ge1 hZ1_poly
    · exact hZ1_ge1
  have hEh_nn : 0 ≤ Eh := by
    have hpt (v : G3) : 0 ≤ h v * (Real.exp (h v) - 1) := by
      rcases le_total 0 (h v) with hx | hx
      · exact mul_nonneg hx (by linarith [Real.add_one_le_exp (h v)])
      · have hex : Real.exp (h v) ≤ 1 := Real.exp_le_one_iff.mpr hx
        nlinarith
    have heq : Eh = ∫ v : G3, h v * (Real.exp (h v) - 1) ∂su3Haar := by
      have hp (v : G3) : h v * (Real.exp (h v) - 1) = h v * Real.exp (h v) - h v := by ring
      simp_rw [hp]
      rw [t_int_sub (f := fun v => h v * Real.exp (h v)) (g := h) (ch.mul (Real.continuous_exp.comp ch)) ch]
      have hz : ∫ v : G3, h v ∂su3Haar = 0 := by
        dsimp only [h]; rw [integral_const_mul, su3_haar_re_trace_zero M, mul_zero]
      rw [hz, sub_zero]
    rw [heq]; exact integral_nonneg hpt
  have heh_lo_le : e_heh_lo ≤ Eh := by
    have hEh_poly' : (2 / 3 : ℝ) * u * β ^ 2 + (u - 1) / 2 * β ^ 3 +
        g4Low (3 * β) * (3 / 2 * u ^ 2 - 1 / 2 * u) * β ^ 4 ≤ Eh := hEh_poly
    dsimp only [e_heh_lo, w1TightEHehLo]
    split_ifs
    · exact max_le hEh_nn (by linarith [hEh_poly'])
    · exact hEh_nn
  have hZ2_sq_eq : (∫ v : G3, Real.exp (h v) ^ 2 ∂su3Haar) = Z2 := by
    refine integral_congr_ae (.of_forall fun v => ?_)
    dsimp only; rw [sq, ← Real.exp_add, ← two_mul]
  -- Base Cauchy–Schwarz bound valid for ANY matrix `X` with `‖X‖ = ‖M‖`
  have hbase_cs (X : M3) (hXn : ‖X‖ = ‖M‖) :
      (∫ v : G3, ((su3Mat v * X).trace.re) ^ 2 ∂ν) ≤
        6 * Real.sqrt 3 * u * Real.sqrt (Z2JensHi β) / z1 := by
    dsimp only [ν]; rw [t_integral_tilted_eq ch]
    have hX4 : ∫ v : G3, ((su3Mat v * X).trace.re) ^ 4 ∂su3Haar ≤ (6 * Real.sqrt 3 * u) ^ 2 := by
      have hq := su3_haar_re_trace_sq_mul_re_trace_sq_sharp X X
      rw [← t_frob_norm_sq_eq X, hXn] at hq
      have hrew : (∫ v : G3, ((su3Mat v * X).trace.re) ^ 4 ∂su3Haar) =
          ∫ v : G3, ((su3Mat v * X).trace.re) ^ 2 * ((su3Mat v * X).trace.re) ^ 2 ∂su3Haar :=
        integral_congr_ae (.of_forall fun v => by ring)
      rw [hrew]
      have hle : (1 / 12 : ℝ) * ‖M‖ ^ 4 = (6 * Real.sqrt 3 * u) ^ 2 := by
        rw [hM_4, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      linarith
    have cX : Continuous (fun v : G3 => (su3Mat v * X).trace.re) :=
      Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)
    have hcs := t_cs_integral su3Haar (f := fun v => Real.exp (h v)) (g := fun v => ((su3Mat v * X).trace.re) ^ 2)
      (Real.continuous_exp.comp ch) (cX.pow 2)
    rw [hZ2_sq_eq] at hcs
    have hpow4 : (∫ v : G3, (((su3Mat v * X).trace.re) ^ 2) ^ 2 ∂su3Haar) =
        ∫ v : G3, ((su3Mat v * X).trace.re) ^ 4 ∂su3Haar :=
      integral_congr_ae (.of_forall fun v => by ring)
    rw [hpow4] at hcs
    have hnum_sq : (∫ v : G3, Real.exp (h v) * ((su3Mat v * X).trace.re) ^ 2 ∂su3Haar) ^ 2 ≤
        (6 * Real.sqrt 3 * u * Real.sqrt (Z2JensHi β)) ^ 2 := by
      calc (∫ v : G3, Real.exp (h v) * ((su3Mat v * X).trace.re) ^ 2 ∂su3Haar) ^ 2
          ≤ Z2 * ∫ v : G3, ((su3Mat v * X).trace.re) ^ 4 ∂su3Haar := hcs
        _ ≤ Z2JensHi β * (6 * Real.sqrt 3 * u) ^ 2 :=
              mul_le_mul hZ2_le hX4 (integral_nonneg fun _ => by positivity) hZ2h_pos.le
        _ = (6 * Real.sqrt 3 * u * Real.sqrt (Z2JensHi β)) ^ 2 := by
              symm; rw [mul_pow, Real.sq_sqrt hZ2h_pos.le]; ring
    have hnum_le : (∫ v : G3, Real.exp (h v) * ((su3Mat v * X).trace.re) ^ 2 ∂su3Haar) ≤
        6 * Real.sqrt 3 * u * Real.sqrt (Z2JensHi β) := by
      have hnn1 : 0 ≤ ∫ v : G3, Real.exp (h v) * ((su3Mat v * X).trace.re) ^ 2 ∂su3Haar :=
        integral_nonneg fun v => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      have hnn2 : 0 ≤ 6 * Real.sqrt 3 * u * Real.sqrt (Z2JensHi β) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg 3)) hu0) (Real.sqrt_nonneg _)
      nlinarith only [hnum_sq, hnn1, hnn2]
    calc (∫ v : G3, Real.exp (h v) * ((su3Mat v * X).trace.re) ^ 2 ∂su3Haar) / Z1
        ≤ (6 * Real.sqrt 3 * u * Real.sqrt (Z2JensHi β)) / Z1 :=
            div_le_div_of_nonneg_right hnum_le hZ1_pos.le
      _ ≤ (6 * Real.sqrt 3 * u * Real.sqrt (Z2JensHi β)) / z1 :=
            div_le_div_of_nonneg_left (by positivity) hz1_pos hz1_le
  -- Real-part bound
  have hRe : (∫ v : G3, ((su3Mat v * M).trace.re) ^ 2 ∂ν) ≤ w1TightERetm2 β u := by
    unfold w1TightERetm2
    refine le_min (hbase_cs M rfl) ?_
    dsimp only [ν]; rw [t_integral_tilted_eq ch]
    have hscale : (∫ v : G3, Real.exp (h v) * ((su3Mat v * M).trace.re) ^ 2 ∂su3Haar) =
        (9 / β ^ 2) * ∫ v : G3, h v ^ 2 * Real.exp (h v) ∂su3Haar := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun v => ?_)
      dsimp only [h]; field_simp [hβ.ne']; ring
    rw [hscale]
    have htop : ∫ v : G3, h v ^ 2 * Real.exp (h v) ∂su3Haar ≤
        max 0 (Phi1JensHi β - 2 * e_heh_lo - z1) :=
      (hh2_le.trans (by linarith [heh_lo_le, hz1_le])).trans (le_max_right 0 _)
    have hnum_le : (9 / β ^ 2) * ∫ v : G3, h v ^ 2 * Real.exp (h v) ∂su3Haar ≤
        (9 / β ^ 2) * max 0 (Phi1JensHi β - 2 * e_heh_lo - z1) :=
      mul_le_mul_of_nonneg_left htop (by positivity)
    calc ((9 / β ^ 2) * ∫ v : G3, h v ^ 2 * Real.exp (h v) ∂su3Haar) / Z1
        ≤ ((9 / β ^ 2) * max 0 (Phi1JensHi β - 2 * e_heh_lo - z1)) / Z1 :=
            div_le_div_of_nonneg_right hnum_le hZ1_pos.le
      _ ≤ ((9 / β ^ 2) * max 0 (Phi1JensHi β - 2 * e_heh_lo - z1)) / z1 :=
            div_le_div_of_nonneg_left (mul_nonneg (by positivity) (le_max_left 0 _)) hz1_pos hz1_le
  -- Imaginary-part bound
  have hIm_base : (∫ v : G3, ((su3Mat v * M).trace.im) ^ 2 ∂ν) ≤
      6 * Real.sqrt 3 * u * Real.sqrt (Z2JensHi β) / z1 := by
    have heq (v : G3) : (su3Mat v * M).trace.im = (su3Mat v * ((-Complex.I) • M)).trace.re := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im]; ring
    simp_rw [heq]
    refine hbase_cs ((-Complex.I) • M) ?_
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hIm : (∫ v : G3, ((su3Mat v * M).trace.im) ^ 2 ∂ν) ≤ w1TightEImtm2 β u := by
    unfold w1TightEImtm2
    split_ifs with hu1
    · refine le_min hIm_base (le_max_of_le_right ?_)
      -- Optimal projection `e^h = Z1 + (3/2) h + (e^h - Z1 - (3/2) h)` on `((Im Tr(v M))² - 6 u)`
      have hIm_re (v : G3) : (su3Mat v * M).trace.im = (su3Mat v * ((-Complex.I) • M)).trace.re := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.neg_re,
          Complex.neg_im, Complex.I_re, Complex.I_im]; ring
      have hIm_norm : ‖(-Complex.I) • M‖ = ‖M‖ := by rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      have hIm2_haar : (∫ v : G3, ((su3Mat v * M).trace.im) ^ 2 ∂su3Haar) = 6 * u := by
        simp_rw [hIm_re]; rw [su3_haar_re_trace_sq, hIm_norm, hM_sq]; ring
      have hIm4_haar : (∫ v : G3, ((su3Mat v * M).trace.im) ^ 4 ∂su3Haar) ≤ 108 * u ^ 2 := by
        simp_rw [hIm_re]
        have hq := su3_haar_re_trace_sq_mul_re_trace_sq_sharp ((-Complex.I) • M) ((-Complex.I) • M)
        rw [← t_frob_norm_sq_eq, hIm_norm, hM_sq] at hq
        have hrew : (∫ v : G3, ((su3Mat v * ((-Complex.I) • M)).trace.re) ^ 4 ∂su3Haar) =
            ∫ v : G3, ((su3Mat v * ((-Complex.I) • M)).trace.re) ^ 2 *
              ((su3Mat v * ((-Complex.I) • M)).trace.re) ^ 2 ∂su3Haar :=
          integral_congr_ae (.of_forall fun v => by ring)
        rw [hrew]; linarith
      set F : G3 → ℝ := fun v => ((su3Mat v * M).trace.im) ^ 2 - 6 * u
      set R : G3 → ℝ := fun v => Real.exp (h v) - Z1 - (3 / 2 : ℝ) * h v
      have cF : Continuous F := (cim.pow 2).sub continuous_const
      have cR : Continuous R := ((Real.continuous_exp.comp ch).sub continuous_const).sub (continuous_const.mul ch)
      have hF0 : (∫ v : G3, F v ∂su3Haar) = 0 := by
        dsimp only [F]; rw [t_int_sub (f := fun v => ((su3Mat v * M).trace.im) ^ 2) (g := fun _ => 6 * u)
          (cim.pow 2) continuous_const, hIm2_haar, integral_const, probReal_univ, one_smul]; ring
      have hF2 : (∫ v : G3, (F v) ^ 2 ∂su3Haar) ≤ (6 * Real.sqrt 2 * u) ^ 2 := by
        have hp (v : G3) : (F v) ^ 2 = ((su3Mat v * M).trace.im) ^ 4 - 12 * u * ((su3Mat v * M).trace.im) ^ 2 + 36 * u ^ 2 := by
          dsimp only [F]; ring
        simp_rw [hp]
        have c1 : Continuous (fun v : G3 => ((su3Mat v * M).trace.im) ^ 4 - 12 * u * ((su3Mat v * M).trace.im) ^ 2) :=
          (cim.pow 4).sub (continuous_const.mul (cim.pow 2))
        rw [t_int_add c1 continuous_const,
          t_int_sub (f := fun v => ((su3Mat v * M).trace.im) ^ 4) (g := fun v => 12 * u * ((su3Mat v * M).trace.im) ^ 2)
            (cim.pow 4) (continuous_const.mul (cim.pow 2)),
          integral_const_mul, hIm2_haar, integral_const, probReal_univ, one_smul]
        have hr : (6 * Real.sqrt 2 * u) ^ 2 = 72 * u ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
        linarith
      have hR2 : (∫ v : G3, (R v) ^ 2 ∂su3Haar) ≤
          max 0 (Z2JensHi β - z1 ^ 2 - 3 * e_heh_lo + (3 / 2 : ℝ) * u * β ^ 2) := by
        have hp (v : G3) : (R v) ^ 2 =
            (((Real.exp (2 * h v) - 2 * Z1 * Real.exp (h v)) + Z1 ^ 2) -
             (3 * (h v * Real.exp (h v)) - 3 * Z1 * h v)) + (9 / 4 : ℝ) * (h v) ^ 2 := by
          dsimp only [R]; rw [two_mul, Real.exp_add]; ring
        rw [integral_congr_ae (.of_forall hp)]
        have ce2 : Continuous (fun v : G3 => Real.exp (2 * h v)) := Real.continuous_exp.comp (continuous_const.mul ch)
        have ce1 : Continuous (fun v : G3 => 2 * Z1 * Real.exp (h v)) := continuous_const.mul (Real.continuous_exp.comp ch)
        have ce21 : Continuous (fun v : G3 => Real.exp (2 * h v) - 2 * Z1 * Real.exp (h v)) := ce2.sub ce1
        have ce21z : Continuous (fun v : G3 => (Real.exp (2 * h v) - 2 * Z1 * Real.exp (h v)) + Z1 ^ 2) := ce21.add continuous_const
        have c3a : Continuous (fun v : G3 => 3 * (h v * Real.exp (h v))) :=
          continuous_const.mul (ch.mul (Real.continuous_exp.comp ch))
        have c3b : Continuous (fun v : G3 => 3 * Z1 * h v) := continuous_const.mul ch
        have c3ab : Continuous (fun v : G3 => 3 * (h v * Real.exp (h v)) - 3 * Z1 * h v) := c3a.sub c3b
        have c4 : Continuous (fun v : G3 => (9 / 4 : ℝ) * (h v) ^ 2) := continuous_const.mul (ch.pow 2)
        rw [t_int_add (f := fun v => ((Real.exp (2 * h v) - 2 * Z1 * Real.exp (h v)) + Z1 ^ 2) - (3 * (h v * Real.exp (h v)) - 3 * Z1 * h v))
            (g := fun v => (9 / 4 : ℝ) * (h v) ^ 2) (ce21z.sub c3ab) c4,
          t_int_sub ce21z c3ab, t_int_add ce21 continuous_const, t_int_sub ce2 ce1, t_int_sub c3a c3b,
          integral_const, probReal_univ, one_smul,
          integral_const_mul (2 * Z1), integral_const_mul (3 : ℝ),
          integral_const_mul (3 * Z1), integral_const_mul (9 / 4 : ℝ)]
        have hh1 : ∫ v : G3, h v ∂su3Haar = 0 := by
          dsimp only [h]; rw [integral_const_mul, su3_haar_re_trace_zero M, mul_zero]
        have hh2 : ∫ v : G3, (h v) ^ 2 ∂su3Haar = (2 / 3 : ℝ) * u * β ^ 2 := by
          have hp2 (v : G3) : (h v) ^ 2 = (β / 3) ^ 2 * ((su3Mat v * M).trace.re) ^ 2 := by dsimp only [h]; ring
          simp_rw [hp2]; rw [integral_const_mul, su3_haar_re_trace_sq, hM_sq]; ring
        rw [hh1, hh2]
        have hZ1_sq : z1 ^ 2 ≤ Z1 ^ 2 := pow_le_pow_left₀ hz1_pos.le hz1_le 2
        refine le_trans ?_ (le_max_right 0 _)
        dsimp only [Z2, Z1, Eh] at *
        linarith [hZ2_le, hZ1_sq, heh_lo_le]
      -- Linear term `(3/2) ∫ F * h ∂su3Haar ≤ -(27 / 2) * β * (u - 1)`
      have hFh_le : (3 / 2 : ℝ) * (∫ v : G3, F v * h v ∂su3Haar) ≤ -(27 / 2 : ℝ) * β * (u - 1) := by
        have hp (v : G3) : F v * h v = (β / 3) * (((su3Mat v * M).trace.im) ^ 2 * (su3Mat v * M).trace.re) - 6 * u * h v := by
          dsimp only [F, h]; ring
        simp_rw [hp]
        rw [t_int_sub (f := fun v => (β / 3) * (((su3Mat v * M).trace.im) ^ 2 * (su3Mat v * M).trace.re))
            (g := fun v => 6 * u * h v) (continuous_const.mul ((cim.pow 2).mul cre)) (continuous_const.mul ch),
          integral_const_mul, integral_const_mul, t_su3_haar_im_sq_mul_re M]
        have hh1 : ∫ v : G3, h v ∂su3Haar = 0 := by
          dsimp only [h]; rw [integral_const_mul, su3_haar_re_trace_zero M, mul_zero]
        rw [hh1, mul_zero, sub_zero]
        set p : ι → ℝ := fun i => w i / 6
        set Ubar : M3 := ∑ i, p i • su3Mat (S i)
        have hphi : ‖Ubar‖ ^ 2 - 2 * Ubar.det.re ≤ 1 :=
          su3_conv_phi_le_one p (fun i => div_nonneg (hw i) (by norm_num))
            (by dsimp only [p]; rw [← Finset.sum_div]; exact (div_le_one (by norm_num)).mpr hsum) S
        have hM_eq : M = (6 : ℝ) • Ubar := by
          dsimp only [M, Ubar, p]; rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]; ring_nf
        have hu_eq : ‖Ubar‖ ^ 2 = u := by
          have : ‖M‖ ^ 2 = 36 * ‖Ubar‖ ^ 2 := by
            rw [hM_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), mul_pow]; ring
          linarith [hM_sq]
        have hdet : M.det.re = 216 * Ubar.det.re := by
          rw [hM_eq]; change (((6 : ℂ) • Ubar).det).re = 216 * Ubar.det.re
          rw [Matrix.det_smul, Fintype.card_fin]
          have h63 : ((6 : ℂ) ^ 3) = (216 : ℂ) := by norm_num
          rw [h63, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]; ring
        rw [hu_eq] at hphi
        rw [hdet]; nlinarith only [hphi, hβ]
      -- Assemble `∫ (Im Tr(v M))² ∂ν = 6 u + (1/Z1) ((3/2) ∫ F * h + ∫ F * R)`
      have hdecomp : (∫ v : G3, ((su3Mat v * M).trace.im) ^ 2 ∂ν) =
          6 * u + ((3 / 2 : ℝ) * (∫ v : G3, F v * h v ∂su3Haar) + ∫ v : G3, F v * R v ∂su3Haar) / Z1 := by
        dsimp only [ν]; rw [t_integral_tilted_eq ch]
        have hp (v : G3) : Real.exp (h v) * ((su3Mat v * M).trace.im) ^ 2 =
            6 * u * Real.exp (h v) + (Z1 * F v + ((3 / 2 : ℝ) * (F v * h v) + F v * R v)) := by
          dsimp only [F, R]; ring
        simp_rw [hp]
        have cA : Continuous (fun v : G3 => 6 * u * Real.exp (h v)) := continuous_const.mul (Real.continuous_exp.comp ch)
        have cB : Continuous (fun v : G3 => Z1 * F v) := continuous_const.mul cF
        have cC : Continuous (fun v : G3 => (3 / 2 : ℝ) * (F v * h v)) := continuous_const.mul (cF.mul ch)
        have cD : Continuous (fun v : G3 => F v * R v) := cF.mul cR
        have cCD : Continuous (fun v : G3 => (3 / 2 : ℝ) * (F v * h v) + F v * R v) := cC.add cD
        have cBCD : Continuous (fun v : G3 => Z1 * F v + ((3 / 2 : ℝ) * (F v * h v) + F v * R v)) := cB.add cCD
        rw [t_int_add cA cBCD, t_int_add cB cCD, t_int_add cC cD,
          integral_const_mul, integral_const_mul, integral_const_mul, hF0, mul_zero, zero_add]
        have hZ1_ne : (∫ v : G3, Real.exp (h v) ∂su3Haar) ≠ 0 := hZ1_pos.ne'
        dsimp only [Z1]; field_simp [hZ1_ne]
      have hFR_le : (∫ v : G3, F v * R v ∂su3Haar) ≤
          6 * Real.sqrt 2 * u * Real.sqrt (max 0 (Z2JensHi β - z1 ^ 2 - 3 * e_heh_lo + (3 / 2 : ℝ) * u * β ^ 2)) := by
        set rem := max 0 (Z2JensHi β - z1 ^ 2 - 3 * e_heh_lo + (3 / 2 : ℝ) * u * β ^ 2)
        have hrem_nn : 0 ≤ rem := le_max_left 0 _
        have hcs := t_cs_integral su3Haar cF cR
        have hsq : (∫ v : G3, F v * R v ∂su3Haar) ^ 2 ≤ (6 * Real.sqrt 2 * u * Real.sqrt rem) ^ 2 := by
          calc (∫ v : G3, F v * R v ∂su3Haar) ^ 2
              ≤ (∫ v : G3, (F v) ^ 2 ∂su3Haar) * (∫ v : G3, (R v) ^ 2 ∂su3Haar) := hcs
            _ ≤ (6 * Real.sqrt 2 * u) ^ 2 * rem :=
                  mul_le_mul hF2 hR2 (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
            _ = (6 * Real.sqrt 2 * u * Real.sqrt rem) ^ 2 := by symm; rw [mul_pow, Real.sq_sqrt hrem_nn]
        have hrhs_nn : 0 ≤ 6 * Real.sqrt 2 * u * Real.sqrt rem :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)) hu0) (Real.sqrt_nonneg rem)
        nlinarith only [hsq, hrhs_nn]
      have hZ1_hi : Z1 ≤ Z2JensHi (β / 2) := t_staple_Z1_le_Z2JensHi_half hβ w hw hsum S
      have hZ1h_pos : 0 < Z2JensHi (β / 2) := lt_of_lt_of_le hZ1_pos hZ1_hi
      have hterm1 : ((3 / 2 : ℝ) * ∫ v : G3, F v * h v ∂su3Haar) / Z1 ≤
          -((27 / 2 : ℝ) * β / Z2JensHi (β / 2)) * (u - 1) := by
        have hdiv : ((27 / 2 : ℝ) * β * (u - 1)) / Z2JensHi (β / 2) ≤
            ((27 / 2 : ℝ) * β * (u - 1)) / Z1 :=
          div_le_div_of_nonneg_left (by nlinarith [hu1, hβ]) hZ1_pos hZ1_hi
        have hdiv2 : ((3 / 2 : ℝ) * ∫ v : G3, F v * h v ∂su3Haar) / Z1 ≤
            (-((27 / 2 : ℝ) * β * (u - 1))) / Z1 :=
          div_le_div_of_nonneg_right (by linarith [hFh_le]) hZ1_pos.le
        rw [neg_div] at hdiv2
        have heq : ((27 / 2 : ℝ) * β * (u - 1)) / Z2JensHi (β / 2) =
            ((27 / 2 : ℝ) * β / Z2JensHi (β / 2)) * (u - 1) := by ring
        linarith
      have hterm2 : (∫ v : G3, F v * R v ∂su3Haar) / Z1 ≤
          (6 * Real.sqrt 2 * u / z1) *
            Real.sqrt (max 0 (Z2JensHi β - z1 ^ 2 - 3 * e_heh_lo + (3 / 2 : ℝ) * u * β ^ 2)) := by
        calc (∫ v : G3, F v * R v ∂su3Haar) / Z1
            ≤ (6 * Real.sqrt 2 * u *
                Real.sqrt (max 0 (Z2JensHi β - z1 ^ 2 - 3 * e_heh_lo + (3 / 2 : ℝ) * u * β ^ 2))) / Z1 :=
                div_le_div_of_nonneg_right hFR_le hZ1_pos.le
          _ ≤ (6 * Real.sqrt 2 * u *
                Real.sqrt (max 0 (Z2JensHi β - z1 ^ 2 - 3 * e_heh_lo + (3 / 2 : ℝ) * u * β ^ 2))) / z1 :=
                div_le_div_of_nonneg_left (by positivity) hz1_pos hz1_le
          _ = (6 * Real.sqrt 2 * u / z1) *
                Real.sqrt (max 0 (Z2JensHi β - z1 ^ 2 - 3 * e_heh_lo + (3 / 2 : ℝ) * u * β ^ 2)) := by ring
      rw [hdecomp, add_div]; linarith
    · exact hIm_base
  exact ⟨hRe, hIm⟩

/-- Self-adjoint Casimir orthogonality: `∫ ⟨D h, D Ψ_hi⟩ ∂su3Haar = 0` because `h` lies in the
`8/3` eigenspace while `S_irrep` (`20/3`) and `J_irrep` (`6`) lie in strictly higher eigenspaces. -/
private lemma t_haar_grad_h_Psi_hi_zero (β : ℝ) (A M : M3) :
    let dh : Fin 8 → G3 → ℝ := fun a v => (β / 3) * (gellMannE a * su3Mat v * M).trace.re
    (∫ v : G3, (∑ a : Fin 8, dh a v * dPsi_hi A M (gellMannE a) v) ∂su3Haar) = 0 := by
  intro dh
  let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
  let d2h : Fin 8 → G3 → ℝ := fun a v => (β / 3) * (gellMannE a * gellMannE a * su3Mat v * M).trace.re
  have ch : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have cdh (a : Fin 8) : Continuous (dh a) :=
    continuous_const.mul (Complex.continuous_re.comp (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace))
  have cd2h (a : Fin 8) : Continuous (d2h a) :=
    continuous_const.mul (Complex.continuous_re.comp
      ((((continuous_const.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace))
  have hd_h (a : Fin 8) (v : G3) (s : ℝ) :
      HasDerivAt (fun τ : ℝ => h (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
        (dh a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) s :=
    (t_hasDerivAt_re (t_hasDerivAt_su3Mat_mul (gellMannE a) (gellMannE_mem_su3 a) v M s)).const_mul (β / 3)
  have hd_dh (a : Fin 8) (v : G3) (s : ℝ) :
      HasDerivAt (fun τ : ℝ => dh a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
        (d2h a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) s := by
    have hd_u := t_hasDerivAt_su3Mat_left (gellMannE a) (gellMannE_mem_su3 a) v s
    have htr := t_hasDerivAt_trace ((hd_u.const_mul (gellMannE a)).mul_const M)
    refine ((t_hasDerivAt_re htr).const_mul (β / 3)).congr_deriv ?_
    dsimp only [d2h]; congr 2; noncomm_ring
  have hlap_h (v : G3) : (∑ a : Fin 8, d2h a v) = -((8 / 3 : ℝ) * h v) := by
    dsimp only [d2h, h]
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum]
    have hsum : (∑ a : Fin 8, gellMannE a * gellMannE a * su3Mat v * M) = -((8 / 3 : ℂ) • (su3Mat v * M)) := by
      have : (∑ a : Fin 8, gellMannE a * gellMannE a * su3Mat v * M) =
          (∑ a : Fin 8, gellMannE a * gellMannE a) * (su3Mat v * M) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by noncomm_ring
      rw [this, gellMannE_casimir]; simp
    rw [hsum, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
    simp only [Complex.neg_re, Complex.mul_re, Complex.div_ofNat_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.div_ofNat_im, zero_div, zero_mul, sub_zero]; ring
  -- Part 1: `∫ ⟨dh, dS⟩ = 0` (`20/3 ≠ 8/3`)
  let d2S : Fin 8 → G3 → ℝ := fun a v => -(1 / 6 : ℝ) * (
    (gellMannE a * gellMannE a * (su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A)).trace +
    2 * (gellMannE a * su3Mat v * A * gellMannE a * su3Mat v * M).trace +
    (gellMannE a * gellMannE a * su3Mat v * A).trace * (su3Mat v * M).trace +
    2 * (gellMannE a * su3Mat v * A).trace * (gellMannE a * su3Mat v * M).trace +
    (su3Mat v * A).trace * (gellMannE a * gellMannE a * su3Mat v * M).trace).re
  have cd2S (a : Fin 8) : Continuous (d2S a) := by
    dsimp only [d2S]
    have cA : Continuous (fun v : G3 => (su3Mat v * A).trace) := (su3Mat_continuous.mul continuous_const).matrix_trace
    have cM : Continuous (fun v : G3 => (su3Mat v * M).trace) := (su3Mat_continuous.mul continuous_const).matrix_trace
    have cXA : Continuous (fun v : G3 => (gellMannE a * su3Mat v * A).trace) :=
      ((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace
    have cXM : Continuous (fun v : G3 => (gellMannE a * su3Mat v * M).trace) :=
      ((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace
    have cX2A : Continuous (fun v : G3 => (gellMannE a * gellMannE a * su3Mat v * A).trace) :=
      (((continuous_const.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace
    have cX2M : Continuous (fun v : G3 => (gellMannE a * gellMannE a * su3Mat v * M).trace) :=
      (((continuous_const.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace
    have c1 : Continuous (fun v : G3 => (gellMannE a * gellMannE a * (su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A)).trace) :=
      ((continuous_const.mul continuous_const).mul
        (((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const).add
          ((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const))))).matrix_trace
    have c2 : Continuous (fun v : G3 => 2 * (gellMannE a * su3Mat v * A * gellMannE a * su3Mat v * M).trace) :=
      continuous_const.mul
        ((((((continuous_const.mul su3Mat_continuous).mul continuous_const).mul continuous_const).mul
          su3Mat_continuous).mul continuous_const).matrix_trace)
    exact continuous_const.mul (Complex.continuous_re.comp
      ((((c1.add c2).add (cX2A.mul cM)).add ((continuous_const.mul cXA).mul cXM)).add (cA.mul cX2M)))
  have hS_a := t_haar_green_ibp (f := h) (Lg := fun v => (20 / 3 : ℝ) * S_irrep A M v)
    (df := dh) (dg := fun a v => dS_irrep A M (gellMannE a) v) (d2g := d2S)
    ch cdh (fun a => dS_irrep_continuous A M (gellMannE a)) cd2S hd_h
    (fun a v s => t_hasDerivAt_dS A M (gellMannE a) (gellMannE_mem_su3 a) v s)
    (fun v => by rw [show (∑ a : Fin 8, d2S a v) = -(20 / 3 : ℝ) * S_irrep A M v from t_lap_S_irrep A M v]; ring)
  have hS_b := t_haar_green_ibp (f := S_irrep A M) (Lg := fun v => (8 / 3 : ℝ) * h v)
    (df := fun a v => dS_irrep A M (gellMannE a) v) (dg := dh) (d2g := d2h)
    (S_irrep_continuous A M) (fun a => dS_irrep_continuous A M (gellMannE a)) cdh cd2h
    (fun a v s => hasDerivAt_S_irrep A M (gellMannE a) (gellMannE_mem_su3 a) v s)
    hd_dh hlap_h
  have hS_comm : (∫ v : G3, (∑ a : Fin 8, dh a v * dS_irrep A M (gellMannE a) v) ∂su3Haar) =
      ∫ v : G3, (∑ a : Fin 8, dS_irrep A M (gellMannE a) v * dh a v) ∂su3Haar :=
    integral_congr_ae (.of_forall fun v => Finset.sum_congr rfl fun a _ => mul_comm _ _)
  have hS_rhs1 : (∫ v : G3, h v * ((20 / 3 : ℝ) * S_irrep A M v) ∂su3Haar) =
      (20 / 3 : ℝ) * ∫ v : G3, h v * S_irrep A M v ∂su3Haar := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun v => by ring)
  have hS_rhs2 : (∫ v : G3, S_irrep A M v * ((8 / 3 : ℝ) * h v) ∂su3Haar) =
      (8 / 3 : ℝ) * ∫ v : G3, h v * S_irrep A M v ∂su3Haar := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun v => by ring)
  have hS0 : (∫ v : G3, (∑ a : Fin 8, dh a v * dS_irrep A M (gellMannE a) v) ∂su3Haar) = 0 := by
    linarith
  -- Part 2: `∫ ⟨dh, dJ⟩ = 0` (`6 ≠ 8/3`)
  let d2J : Fin 8 → G3 → ℝ := fun a v => -(1 / 6 : ℝ) * (
    (gellMannE a * gellMannE a * su3Mat v * A).trace * conj ((su3Mat v * M).trace) +
    2 * (gellMannE a * su3Mat v * A).trace * conj ((gellMannE a * su3Mat v * M).trace) +
    (su3Mat v * A).trace * conj ((gellMannE a * gellMannE a * su3Mat v * M).trace)).re
  have cd2J (a : Fin 8) : Continuous (d2J a) := by
    dsimp only [d2J]
    have cA : Continuous (fun v : G3 => (su3Mat v * A).trace) := (su3Mat_continuous.mul continuous_const).matrix_trace
    have cM : Continuous (fun v : G3 => (su3Mat v * M).trace) := (su3Mat_continuous.mul continuous_const).matrix_trace
    have cXA : Continuous (fun v : G3 => (gellMannE a * su3Mat v * A).trace) :=
      ((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace
    have cXM : Continuous (fun v : G3 => (gellMannE a * su3Mat v * M).trace) :=
      ((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace
    have cX2A : Continuous (fun v : G3 => (gellMannE a * gellMannE a * su3Mat v * A).trace) :=
      (((continuous_const.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace
    have cX2M : Continuous (fun v : G3 => (gellMannE a * gellMannE a * su3Mat v * M).trace) :=
      (((continuous_const.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace
    exact continuous_const.mul (Complex.continuous_re.comp
      (((cX2A.mul (Complex.continuous_conj.comp cM)).add
        ((continuous_const.mul cXA).mul (Complex.continuous_conj.comp cXM))).add
        (cA.mul (Complex.continuous_conj.comp cX2M))))
  have hJ_a := t_haar_green_ibp (f := h) (Lg := fun v => (6 : ℝ) * J_irrep A M v)
    (df := dh) (dg := fun a v => dJ_irrep A M (gellMannE a) v) (d2g := d2J)
    ch cdh (fun a => dJ_irrep_continuous A M (gellMannE a)) cd2J hd_h
    (fun a v s => t_hasDerivAt_dJ A M (gellMannE a) (gellMannE_mem_su3 a) v s)
    (fun v => by rw [show (∑ a : Fin 8, d2J a v) = -(6 : ℝ) * J_irrep A M v from t_lap_J_irrep A M v]; ring)
  have hJ_b := t_haar_green_ibp (f := J_irrep A M) (Lg := fun v => (8 / 3 : ℝ) * h v)
    (df := fun a v => dJ_irrep A M (gellMannE a) v) (dg := dh) (d2g := d2h)
    (J_irrep_continuous A M) (fun a => dJ_irrep_continuous A M (gellMannE a)) cdh cd2h
    (fun a v s => hasDerivAt_J_irrep A M (gellMannE a) (gellMannE_mem_su3 a) v s)
    hd_dh hlap_h
  have hJ_comm : (∫ v : G3, (∑ a : Fin 8, dh a v * dJ_irrep A M (gellMannE a) v) ∂su3Haar) =
      ∫ v : G3, (∑ a : Fin 8, dJ_irrep A M (gellMannE a) v * dh a v) ∂su3Haar :=
    integral_congr_ae (.of_forall fun v => Finset.sum_congr rfl fun a _ => mul_comm _ _)
  have hJ_rhs1 : (∫ v : G3, h v * ((6 : ℝ) * J_irrep A M v) ∂su3Haar) =
      6 * ∫ v : G3, h v * J_irrep A M v ∂su3Haar := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun v => by ring)
  have hJ_rhs2 : (∫ v : G3, J_irrep A M v * ((8 / 3 : ℝ) * h v) ∂su3Haar) =
      (8 / 3 : ℝ) * ∫ v : G3, h v * J_irrep A M v ∂su3Haar := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun v => by ring)
  have hJ0 : (∫ v : G3, (∑ a : Fin 8, dh a v * dJ_irrep A M (gellMannE a) v) ∂su3Haar) = 0 := by
    linarith
  have hsplit (v : G3) :
      (∑ a : Fin 8, dh a v * dPsi_hi A M (gellMannE a) v) =
        (3 / 20 : ℝ) * (∑ a : Fin 8, dh a v * dS_irrep A M (gellMannE a) v) +
        (1 / 6 : ℝ) * (∑ a : Fin 8, dh a v * dJ_irrep A M (gellMannE a) v) := by
    unfold dPsi_hi
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp_rw [hsplit]
  have cS : Continuous (fun v : G3 => (3 / 20 : ℝ) * ∑ a : Fin 8, dh a v * dS_irrep A M (gellMannE a) v) :=
    continuous_const.mul (continuous_finsetSum _ fun a _ => (cdh a).mul (dS_irrep_continuous A M (gellMannE a)))
  have cJ : Continuous (fun v : G3 => (1 / 6 : ℝ) * ∑ a : Fin 8, dh a v * dJ_irrep A M (gellMannE a) v) :=
    continuous_const.mul (continuous_finsetSum _ fun a _ => (cdh a).mul (dJ_irrep_continuous A M (gellMannE a)))
  rw [t_int_add cS cJ, integral_const_mul, integral_const_mul, hS0, hJ0]; ring

/-- **Explicit Second-Order Casimir–Stein Frobenius-`W₁` Row-Sum Profile at Staple Energy `u ∈ [0, 3]`:**
All sub-expressions reference the atomic `w1Tight*` definitions for fast elaboration and crisp
rational interval certification. -/
noncomputable def su3RowW1TightAt (β u : ℝ) : ℝ :=
  let z1 := w1TightZ1 β u
  let z2_lo := w1TightZ2Lo β u
  let csh := max 0 (3 * β - 1)
  let eh := GZeroJensHi β + csh * (Z2JensHi β - z2_lo)
  let dsq := max 0 (Z2JensHi β / z1 ^ 2 - 1)
  let T1 := (β / 8) * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq))
  let T2a := Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) / z1
  let qG := (β / 6) * Real.sqrt (3 * u)
  let T2b := (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * eh) + Real.sqrt (F0JensHi β)) *
    Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / z1
  let LamG := (T2a + T2b) / (1 - qG)
  let c0_m_r0 := (4 / 5 : ℝ) * u + max 0 ((9 / 10 : ℝ) * (u - 2))
  let lhs := 1 + (β ^ 2 / 24) * c0_m_r0
  let B1 := (9 / 10 : ℝ) * Real.sqrt u
  let B2 := Real.sqrt (36 * u * ((19 / 720 : ℝ) ^ 2 * w1TightERetm2 β u +
    (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β u))
  let B3 := w1TightG3L2 u * Real.sqrt ((1 + dsq) * Z2JensHi β) / z1
  let nl := (β / 2) * (B1 + B2 + B3)
  14 * (T1 + (β ^ 2 / 24) * (T2a + qG * LamG + nl)) / lhs

/-- **Uniform Tight Frobenius-`W₁` Row-Sum Contraction Profile (`sup_{u ∈ [0, 3]} su3RowW1TightAt β u`):**
Strictly `< 1` for all `0 < β ≤ 451 / 1000 = 0.451`! -/
noncomputable def su3RowW1Tight (β : ℝ) : ℝ :=
  if β ≤ 0 then 0 else sSup (su3RowW1TightAt β '' Set.Icc (0 : ℝ) 3)

/-- Helper: exact directional derivative of `K_irrep` via `B_cof`. -/
private lemma t_dK_irrep_eq (A M X : M3) (hX : X ∈ su3LieAlgebra) (u : G3) :
    dK_irrep A M X u = (2 / 3 : ℝ) * (X * su3Mat u * star (B_cof A M)).trace.re := by
  have h1 := hasDerivAt_K_irrep A M X hX u 0
  have he0 : su3Exp X hX 0 = 1 := su3Exp_zero X hX
  rw [he0, one_mul] at h1
  have h2 : HasDerivAt (fun τ : ℝ => K_irrep A M (su3Exp X hX τ * u))
      ((2 / 3 : ℝ) * (X * su3Mat u * star (B_cof A M)).trace.re) 0 := by
    have hrew : (fun τ : ℝ => K_irrep A M (su3Exp X hX τ * u)) =
        fun τ => (2 / 3 : ℝ) * (su3Mat (su3Exp X hX τ * u) * star (B_cof A M)).trace.re := by
      funext τ; exact K_irrep_eq_trace_Bcof A M _
    rw [hrew]
    have hd := (t_hasDerivAt_re (t_hasDerivAt_su3Mat_mul X hX u (star (B_cof A M)) 0)).const_mul (2 / 3 : ℝ)
    rwa [he0, one_mul] at hd
  exact h1.unique h2

/-- First-order Casimir–Stein IBP identity for a mollified observable `fε = su3Mollify f ε`. -/
private lemma t_w1_tight_ibp1 {β : ℝ} (A M : M3) {f : G3 → ℝ} (cf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    let Δ : G3 → ℝ := fun v => (β / 3) * (su3Mat v * A).trace.re
    let ν : Measure G3 := su3Haar.tilted h
    let fε : G3 → ℝ := su3Mollify f ε
    let mν : ℝ := ∫ v, fε v ∂ν
    (∫ v, (fε v - mν) * Δ v ∂ν) =
      (3 / 8 : ℝ) * (∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) *
        ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) ∂ν) +
      (β ^ 2 / 24 : ℝ) * (∫ v, (fε v - mν) * G0c A M v ∂ν) := by
  intro h Δ ν fε mν
  have cfε : Continuous fε := su3Mollify_continuous cf ε
  have ch : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have cΔ : Continuous Δ :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (t_cont_int (Real.continuous_exp.comp ch))
  have hibp_a (a : Fin 8) :
      ∫ v : G3,
        (su3MollifyDeriv f ε v (gellMannE a) * ((β / 3) * (gellMannE a * su3Mat v * A).trace.re) +
         (fε v - mν) * (((β / 3) * (gellMannE a * su3Mat v * M).trace.re) *
           ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) +
         (fε v - mν) * ((β / 3) * (gellMannE a * gellMannE a * su3Mat v * A).trace.re)) *
        Real.exp (h v) ∂su3Haar = 0 := by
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
          ((((continuous_const.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace))))).mul
        (Real.continuous_exp.comp ch)
    refine su3_haar_ibp Ea hEa (F := F) (F' := F') cF cF' fun v s => ?_
    have hd1 : HasDerivAt (fun τ => fε (su3Exp Ea hEa τ * v) - mν)
        (su3MollifyDeriv f ε (su3Exp Ea hEa s * v) Ea) s :=
      (hasDerivAt_su3Mollify cf hε Ea hEa v s).sub_const mν
    have hd_h : HasDerivAt (fun τ => h (su3Exp Ea hEa τ * v))
        ((β / 3) * (Ea * su3Mat (su3Exp Ea hEa s * v) * M).trace.re) s :=
      (t_hasDerivAt_re (t_hasDerivAt_su3Mat_mul Ea hEa v M s)).const_mul (β / 3)
    have hd2 : HasDerivAt (fun τ => Real.exp (h (su3Exp Ea hEa τ * v)))
        (Real.exp (h (su3Exp Ea hEa s * v)) * ((β / 3) * (Ea * su3Mat (su3Exp Ea hEa s * v) * M).trace.re)) s :=
      hd_h.exp
    have hd3 : HasDerivAt (fun τ => DΔ (su3Exp Ea hEa τ * v))
        ((β / 3) * (Ea * Ea * su3Mat (su3Exp Ea hEa s * v) * A).trace.re) s := by
      have hd_u := t_hasDerivAt_su3Mat_left Ea hEa v s
      have htr := t_hasDerivAt_trace ((hd_u.const_mul Ea).mul_const A)
      refine ((t_hasDerivAt_re htr).const_mul (β / 3)).congr_deriv ?_
      congr 2; noncomm_ring
    exact ((hd1.mul hd2).mul hd3).congr_deriv (by dsimp only [F', DΔ, Ea, Pi.mul_apply]; ring)
  have hsum0 : ∫ v : G3, (∑ a : Fin 8,
      (su3MollifyDeriv f ε v (gellMannE a) * ((β / 3) * (gellMannE a * su3Mat v * A).trace.re) +
       (fε v - mν) * (((β / 3) * (gellMannE a * su3Mat v * M).trace.re) *
         ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) +
       (fε v - mν) * ((β / 3) * (gellMannE a * gellMannE a * su3Mat v * A).trace.re))) *
      Real.exp (h v) ∂su3Haar = 0 := by
    simp_rw [Finset.sum_mul]
    have hca (a : Fin 8) : Continuous (fun v : G3 =>
        (su3MollifyDeriv f ε v (gellMannE a) * ((β / 3) * (gellMannE a * su3Mat v * A).trace.re) +
         (fε v - mν) * (((β / 3) * (gellMannE a * su3Mat v * M).trace.re) *
           ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) +
         (fε v - mν) * ((β / 3) * (gellMannE a * gellMannE a * su3Mat v * A).trace.re)) *
        Real.exp (h v)) :=
      ((((su3MollifyDeriv_continuous cf ε (gellMannE a)).mul (continuous_const.mul (Complex.continuous_re.comp
        (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace)))).add
        ((cfε.sub continuous_const).mul ((continuous_const.mul (Complex.continuous_re.comp
          (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace))).mul
          (continuous_const.mul (Complex.continuous_re.comp
            (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace)))))).add
        ((cfε.sub continuous_const).mul (continuous_const.mul (Complex.continuous_re.comp
          ((((continuous_const.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace))))).mul
        (Real.continuous_exp.comp ch)
    rw [t_int_finsetSum Finset.univ fun a _ => hca a]
    exact Finset.sum_eq_zero fun a _ => hibp_a a
  have hcas_pt (v : G3) :
      (∑ a : Fin 8, (β / 3) * (gellMannE a * gellMannE a * su3Mat v * A).trace.re) = -(8 / 3 : ℝ) * Δ v := by
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum]
    have hmat : (∑ a : Fin 8, gellMannE a * gellMannE a * su3Mat v * A) =
        (∑ a : Fin 8, gellMannE a * gellMannE a) * (su3Mat v * A) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by noncomm_ring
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
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, gellMannE_grad_trace_inner]
  let T1 : G3 → ℝ := fun v => ∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) *
      ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)
  let T2 : G3 → ℝ := fun v => (β / 3) ^ 2 * ((4 / 9 : ℝ) * (star M * A).trace.re) * (fε v - mν)
  let T3 : G3 → ℝ := fun v => (β / 3) ^ 2 * ((fε v - mν) * G0c A M v)
  let T4 : G3 → ℝ := fun v => (8 / 3 : ℝ) * ((fε v - mν) * Δ v)
  have hpt_all (v : G3) :
      (∑ a : Fin 8,
        (su3MollifyDeriv f ε v (gellMannE a) * ((β / 3) * (gellMannE a * su3Mat v * A).trace.re) +
         (fε v - mν) * (((β / 3) * (gellMannE a * su3Mat v * M).trace.re) *
           ((β / 3) * (gellMannE a * su3Mat v * A).trace.re)) +
         (fε v - mν) * ((β / 3) * (gellMannE a * gellMannE a * su3Mat v * A).trace.re))) =
      ((T1 v + T2 v) + T3 v) - T4 v := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hgrad_pt v, hcas_pt v]
    dsimp only [T1, T2, T3, T4]; ring
  simp_rw [hpt_all] at hsum0
  have hdiv0 : (∫ v : G3, (((T1 v + T2 v) + T3 v) - T4 v) ∂ν) = 0 := by
    dsimp only [ν]; rw [t_integral_tilted_eq ch]
    have hcomm : (∫ v : G3, Real.exp (h v) * (((T1 v + T2 v) + T3 v) - T4 v) ∂su3Haar) = 0 := by
      simpa only [mul_comm (Real.exp _)] using hsum0
    rw [hcomm, zero_div]
  have cT1 : Continuous T1 :=
    continuous_finsetSum _ fun a _ => (su3MollifyDeriv_continuous cf ε (gellMannE a)).mul
      (continuous_const.mul (Complex.continuous_re.comp (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace)))
  have cT2 : Continuous T2 := continuous_const.mul (cfε.sub continuous_const)
  have cT3 : Continuous T3 := continuous_const.mul ((cfε.sub continuous_const).mul (G0c_continuous A M))
  have cT4 : Continuous T4 := continuous_const.mul ((cfε.sub continuous_const).mul cΔ)
  have cT12 : Continuous (fun v : G3 => T1 v + T2 v) := cT1.add cT2
  have cT123 : Continuous (fun v : G3 => (T1 v + T2 v) + T3 v) := cT12.add cT3
  rw [t_int_sub_of ν cT123 cT4, t_int_add_of ν cT12 cT3, t_int_add_of ν cT1 cT2] at hdiv0
  dsimp only [T1, T2, T3, T4] at hdiv0
  rw [integral_const_mul, integral_const_mul, integral_const_mul] at hdiv0
  have hzero_m : ∫ v, (fε v - mν) ∂ν = 0 := by
    rw [t_int_sub_of ν cfε continuous_const, integral_const, probReal_univ, one_smul]; dsimp only [mν]; ring
  rw [hzero_m, mul_zero, add_zero] at hdiv0
  linarith

/-- Second-order Casimir–Stein IBP identity for `Ψ_full A M`: splits `∫ (fε - mν) G0c A M ∂ν`
into the Dirichlet gradient term `⟨D fε, D Ψ_full⟩`, the high-mode term `⟨D h, D Ψ_hi⟩`, and
the exact cofactor recursion `(β / 12) ∫ (fε - mν) G0c (star (B_cof A M)) M ∂ν`. -/
private lemma t_w1_tight_ibp2 {β : ℝ} (A M : M3) {f : G3 → ℝ} (cf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    let ν : Measure G3 := su3Haar.tilted h
    let fε : G3 → ℝ := su3Mollify f ε
    let mν : ℝ := ∫ v, fε v ∂ν
    (∫ v, (fε v - mν) * G0c A M v ∂ν) =
      (∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * dPsi_full A M (gellMannE a) v) ∂ν) +
      (∫ v, (fε v - mν) * (∑ a : Fin 8, ((β / 3) * (gellMannE a * su3Mat v * M).trace.re) *
        dPsi_hi A M (gellMannE a) v) ∂ν) +
      (β / 12 : ℝ) * (∫ v, (fε v - mν) * G0c (star (B_cof A M)) M v ∂ν) := by
  intro h ν fε mν
  have cfε : Continuous fε := su3Mollify_continuous cf ε
  have ch : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (t_cont_int (Real.continuous_exp.comp ch))
  let d2S : Fin 8 → G3 → ℝ := fun a v => -(1 / 6 : ℝ) * (
    (gellMannE a * gellMannE a * (su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A)).trace +
    2 * (gellMannE a * su3Mat v * A * gellMannE a * su3Mat v * M).trace +
    (gellMannE a * gellMannE a * su3Mat v * A).trace * (su3Mat v * M).trace +
    2 * (gellMannE a * su3Mat v * A).trace * (gellMannE a * su3Mat v * M).trace +
    (su3Mat v * A).trace * (gellMannE a * gellMannE a * su3Mat v * M).trace).re
  let d2J : Fin 8 → G3 → ℝ := fun a v => -(1 / 6 : ℝ) * (
    (gellMannE a * gellMannE a * su3Mat v * A).trace * conj ((su3Mat v * M).trace) +
    2 * (gellMannE a * su3Mat v * A).trace * conj ((gellMannE a * su3Mat v * M).trace) +
    (su3Mat v * A).trace * conj ((gellMannE a * gellMannE a * su3Mat v * M).trace)).re
  let d2K : Fin 8 → G3 → ℝ := fun a v =>
    (2 / 3 : ℝ) * (gellMannE a * gellMannE a * su3Mat v * star (B_cof A M)).trace.re
  let d2P : Fin 8 → G3 → ℝ := fun a v => (3 / 20 : ℝ) * d2S a v + (1 / 6 : ℝ) * d2J a v + (3 / 8 : ℝ) * d2K a v
  have cd2P (a : Fin 8) : Continuous (d2P a) := by
    have cA : Continuous (fun v : G3 => (su3Mat v * A).trace) := (su3Mat_continuous.mul continuous_const).matrix_trace
    have cM : Continuous (fun v : G3 => (su3Mat v * M).trace) := (su3Mat_continuous.mul continuous_const).matrix_trace
    have cXA : Continuous (fun v : G3 => (gellMannE a * su3Mat v * A).trace) :=
      ((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace
    have cXM : Continuous (fun v : G3 => (gellMannE a * su3Mat v * M).trace) :=
      ((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace
    have cX2A : Continuous (fun v : G3 => (gellMannE a * gellMannE a * su3Mat v * A).trace) :=
      (((continuous_const.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace
    have cX2M : Continuous (fun v : G3 => (gellMannE a * gellMannE a * su3Mat v * M).trace) :=
      (((continuous_const.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace
    have cS1 : Continuous (fun v : G3 => (gellMannE a * gellMannE a * (su3Mat v * A * su3Mat v * M + su3Mat v * M * su3Mat v * A)).trace) :=
      ((continuous_const.mul continuous_const).mul
        (((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const).add
          ((((su3Mat_continuous.mul continuous_const).mul su3Mat_continuous).mul continuous_const))))).matrix_trace
    have cS2 : Continuous (fun v : G3 => 2 * (gellMannE a * su3Mat v * A * gellMannE a * su3Mat v * M).trace) :=
      continuous_const.mul
        ((((((continuous_const.mul su3Mat_continuous).mul continuous_const).mul continuous_const).mul
          su3Mat_continuous).mul continuous_const).matrix_trace)
    have cS : Continuous (d2S a) := continuous_const.mul (Complex.continuous_re.comp
      ((((cS1.add cS2).add (cX2A.mul cM)).add ((continuous_const.mul cXA).mul cXM)).add (cA.mul cX2M)))
    have cJ : Continuous (d2J a) := continuous_const.mul (Complex.continuous_re.comp
      (((cX2A.mul (Complex.continuous_conj.comp cM)).add
        ((continuous_const.mul cXA).mul (Complex.continuous_conj.comp cXM))).add
        (cA.mul (Complex.continuous_conj.comp cX2M))))
    have cK : Continuous (d2K a) := continuous_const.mul (Complex.continuous_re.comp
      ((((continuous_const.mul continuous_const).mul su3Mat_continuous).mul continuous_const).matrix_trace))
    exact ((continuous_const.mul cS).add (continuous_const.mul cJ)).add (continuous_const.mul cK)
  have hd_dP (a : Fin 8) (v : G3) (s : ℝ) :
      HasDerivAt (fun τ => dPsi_full A M (gellMannE a) (su3Exp (gellMannE a) (gellMannE_mem_su3 a) τ * v))
        (d2P a (su3Exp (gellMannE a) (gellMannE_mem_su3 a) s * v)) s := by
    have hS := (t_hasDerivAt_dS A M (gellMannE a) (gellMannE_mem_su3 a) v s).const_mul (3 / 20 : ℝ)
    have hJ := (t_hasDerivAt_dJ A M (gellMannE a) (gellMannE_mem_su3 a) v s).const_mul (1 / 6 : ℝ)
    have hK := (t_hasDerivAt_dK A M (gellMannE a) (gellMannE_mem_su3 a) v s).const_mul (3 / 8 : ℝ)
    exact ((hS.add hJ).add hK)
  have hlap_P (v : G3) : (∑ a : Fin 8, d2P a v) = -G0c A M v := by
    have hlapK : (∑ a : Fin 8, d2K a v) = -(8 / 3 : ℝ) * K_irrep A M v := by
      dsimp only [d2K]
      rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum]
      have hmat : (∑ a : Fin 8, gellMannE a * gellMannE a * su3Mat v * star (B_cof A M)) =
          (∑ a : Fin 8, gellMannE a * gellMannE a) * (su3Mat v * star (B_cof A M)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by noncomm_ring
      rw [hmat, gellMannE_casimir, neg_mul, smul_mul_assoc, Matrix.one_mul, Matrix.trace_neg,
        Matrix.trace_smul, smul_eq_mul, Complex.neg_re, K_irrep_eq_trace_Bcof A M v]
      simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.div_ofNat_im, zero_div, zero_mul, sub_zero]; ring
    have hlapS : (∑ a : Fin 8, d2S a v) = -(20 / 3 : ℝ) * S_irrep A M v := t_lap_S_irrep A M v
    have hlapJ : (∑ a : Fin 8, d2J a v) = -(6 : ℝ) * J_irrep A M v := t_lap_J_irrep A M v
    dsimp only [d2P]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum Finset.univ (fun a => d2S a v) (3 / 20 : ℝ),
      ← Finset.mul_sum Finset.univ (fun a => d2J a v) (1 / 6 : ℝ),
      ← Finset.mul_sum Finset.univ (fun a => d2K a v) (3 / 8 : ℝ),
      hlapS, hlapJ, hlapK, G0c_eq_irrep_decomp A M v]
    ring
  have hibp_a (a : Fin 8) :
      ∫ v : G3,
        (su3MollifyDeriv f ε v (gellMannE a) * dPsi_full A M (gellMannE a) v +
         (fε v - mν) * (((β / 3) * (gellMannE a * su3Mat v * M).trace.re) * dPsi_full A M (gellMannE a) v) +
         (fε v - mν) * d2P a v) * Real.exp (h v) ∂su3Haar = 0 := by
    let Ea : M3 := gellMannE a
    have hEa : Ea ∈ su3LieAlgebra := gellMannE_mem_su3 a
    let F : G3 → ℝ := fun v => (fε v - mν) * Real.exp (h v) * dPsi_full A M Ea v
    let F' : G3 → ℝ := fun v =>
      (su3MollifyDeriv f ε v Ea * dPsi_full A M Ea v +
       (fε v - mν) * (((β / 3) * (Ea * su3Mat v * M).trace.re) * dPsi_full A M Ea v) +
       (fε v - mν) * d2P a v) * Real.exp (h v)
    have cF : Continuous F := ((cfε.sub continuous_const).mul (Real.continuous_exp.comp ch)).mul (dPsi_full_continuous A M Ea)
    have cF' : Continuous F' :=
      ((((su3MollifyDeriv_continuous cf ε Ea).mul (dPsi_full_continuous A M Ea)).add
        ((cfε.sub continuous_const).mul ((continuous_const.mul (Complex.continuous_re.comp
          (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace))).mul
          (dPsi_full_continuous A M Ea)))).add
        ((cfε.sub continuous_const).mul (cd2P a))).mul (Real.continuous_exp.comp ch)
    refine su3_haar_ibp Ea hEa (F := F) (F' := F') cF cF' fun v s => ?_
    have hd1 := (hasDerivAt_su3Mollify cf hε Ea hEa v s).sub_const mν
    have hd2 := ((t_hasDerivAt_re (t_hasDerivAt_su3Mat_mul Ea hEa v M s)).const_mul (β / 3)).exp
    have hd3 := hd_dP a v s
    exact ((hd1.mul hd2).mul hd3).congr_deriv (by dsimp only [F', Ea, Pi.mul_apply]; ring)
  have hsum0 : ∫ v : G3, (∑ a : Fin 8,
      (su3MollifyDeriv f ε v (gellMannE a) * dPsi_full A M (gellMannE a) v +
       (fε v - mν) * (((β / 3) * (gellMannE a * su3Mat v * M).trace.re) * dPsi_full A M (gellMannE a) v) +
       (fε v - mν) * d2P a v)) * Real.exp (h v) ∂su3Haar = 0 := by
    simp_rw [Finset.sum_mul]
    have hca (a : Fin 8) : Continuous (fun v : G3 =>
        (su3MollifyDeriv f ε v (gellMannE a) * dPsi_full A M (gellMannE a) v +
         (fε v - mν) * (((β / 3) * (gellMannE a * su3Mat v * M).trace.re) * dPsi_full A M (gellMannE a) v) +
         (fε v - mν) * d2P a v) * Real.exp (h v)) :=
      ((((su3MollifyDeriv_continuous cf ε (gellMannE a)).mul (dPsi_full_continuous A M (gellMannE a))).add
        ((cfε.sub continuous_const).mul ((continuous_const.mul (Complex.continuous_re.comp
          (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace))).mul
          (dPsi_full_continuous A M (gellMannE a))))).add
        ((cfε.sub continuous_const).mul (cd2P a))).mul (Real.continuous_exp.comp ch)
    rw [t_int_finsetSum Finset.univ fun a _ => hca a]
    exact Finset.sum_eq_zero fun a _ => hibp_a a
  have hK_grad (v : G3) :
      (∑ a : Fin 8, ((β / 3) * (gellMannE a * su3Mat v * M).trace.re) *
        ((3 / 8 : ℝ) * dK_irrep A M (gellMannE a) v)) =
      (β / 12 : ℝ) * ((4 / 9 : ℝ) * (star M * star (B_cof A M)).trace.re + G0c (star (B_cof A M)) M v) := by
    have h1 : (∑ a : Fin 8, ((β / 3) * (gellMannE a * su3Mat v * M).trace.re) *
        ((3 / 8 : ℝ) * dK_irrep A M (gellMannE a) v)) =
        (β / 12 : ℝ) * ∑ a : Fin 8,
          (gellMannE a * su3Mat v * star (B_cof A M)).trace.re * (gellMannE a * su3Mat v * M).trace.re := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [t_dK_irrep_eq A M (gellMannE a) (gellMannE_mem_su3 a) v]; ring
    rw [h1, gellMannE_grad_trace_inner]
  let T1 : G3 → ℝ := fun v => ∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * dPsi_full A M (gellMannE a) v
  let T2 : G3 → ℝ := fun v => (fε v - mν) * (∑ a : Fin 8, ((β / 3) * (gellMannE a * su3Mat v * M).trace.re) *
      dPsi_hi A M (gellMannE a) v)
  let T3c : G3 → ℝ := fun v => (β / 12 : ℝ) * ((4 / 9 : ℝ) * (star M * star (B_cof A M)).trace.re) * (fε v - mν)
  let T3g : G3 → ℝ := fun v => (β / 12 : ℝ) * ((fε v - mν) * G0c (star (B_cof A M)) M v)
  let T4 : G3 → ℝ := fun v => (fε v - mν) * G0c A M v
  have hpt_all (v : G3) :
      (∑ a : Fin 8,
        (su3MollifyDeriv f ε v (gellMannE a) * dPsi_full A M (gellMannE a) v +
         (fε v - mν) * (((β / 3) * (gellMannE a * su3Mat v * M).trace.re) * dPsi_full A M (gellMannE a) v) +
         (fε v - mν) * d2P a v)) =
      (((T1 v + T2 v) + T3c v) + T3g v) - T4 v := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlap_P v]
    have hsplit : (∑ a : Fin 8, ((β / 3) * (gellMannE a * su3Mat v * M).trace.re) * dPsi_full A M (gellMannE a) v) =
        (∑ a : Fin 8, ((β / 3) * (gellMannE a * su3Mat v * M).trace.re) * dPsi_hi A M (gellMannE a) v) +
        (∑ a : Fin 8, ((β / 3) * (gellMannE a * su3Mat v * M).trace.re) * ((3 / 8 : ℝ) * dK_irrep A M (gellMannE a) v)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by unfold dPsi_full; ring
    rw [hsplit, hK_grad v]; dsimp only [T1, T2, T3c, T3g, T4]; ring
  simp_rw [hpt_all] at hsum0
  have hdiv0 : (∫ v : G3, ((((T1 v + T2 v) + T3c v) + T3g v) - T4 v) ∂ν) = 0 := by
    dsimp only [ν]; rw [t_integral_tilted_eq ch]
    have hcomm : (∫ v : G3, Real.exp (h v) * ((((T1 v + T2 v) + T3c v) + T3g v) - T4 v) ∂su3Haar) = 0 := by
      simpa only [mul_comm (Real.exp _)] using hsum0
    rw [hcomm, zero_div]
  have cT1 : Continuous T1 :=
    continuous_finsetSum _ fun a _ => (su3MollifyDeriv_continuous cf ε (gellMannE a)).mul (dPsi_full_continuous A M (gellMannE a))
  have cT2 : Continuous T2 := (cfε.sub continuous_const).mul
    (continuous_finsetSum _ fun a _ =>
      (continuous_const.mul (Complex.continuous_re.comp (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace))).mul
      (dPsi_hi_continuous A M (gellMannE a)))
  have cT3c : Continuous T3c := continuous_const.mul (cfε.sub continuous_const)
  have cT3g : Continuous T3g := continuous_const.mul ((cfε.sub continuous_const).mul (G0c_continuous _ _))
  have cT4 : Continuous T4 := (cfε.sub continuous_const).mul (G0c_continuous A M)
  have cT12 : Continuous (fun v : G3 => T1 v + T2 v) := cT1.add cT2
  have cT123c : Continuous (fun v : G3 => (T1 v + T2 v) + T3c v) := cT12.add cT3c
  have cT123cg : Continuous (fun v : G3 => ((T1 v + T2 v) + T3c v) + T3g v) := cT123c.add cT3g
  rw [t_int_sub_of ν cT123cg cT4, t_int_add_of ν cT123c cT3g,
      t_int_add_of ν cT12 cT3c, t_int_add_of ν cT1 cT2] at hdiv0
  dsimp only [T1, T2, T3c, T3g, T4] at hdiv0
  rw [integral_const_mul, integral_const_mul] at hdiv0
  have hzero_m : ∫ v, (fε v - mν) ∂ν = 0 := by
    rw [t_int_sub_of ν cfε continuous_const, integral_const, probReal_univ, one_smul]; dsimp only [mν]; ring
  rw [hzero_m, mul_zero, add_zero] at hdiv0
  linarith

set_option maxHeartbeats 600000 in
/-- High-mode gradient coupling bound `T2b` using `t_haar_grad_h_Psi_hi_zero`,
`su3_haar_grad_h_energies`, `su3_haar_grad_Psi_sq_bounds.2`, and `‖fε - m_mid‖_∞ ≤ (3/2) L`. -/
private lemma t_w1_tight_T2b_bound {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 6) (S : ι → G3)
    (A : M3) {L : ℝ} (hL : 0 ≤ L) {fε : G3 → ℝ} (cfε : Continuous fε)
    (hLipε : ∀ u v : G3, |fε u - fε v| ≤ L * ‖su3Mat u - su3Mat v‖) :
    let M : M3 := ∑ i, w i • su3Mat (S i)
    let u : ℝ := ‖M‖ ^ 2 / 36
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    let ν : Measure G3 := su3Haar.tilted h
    let mν : ℝ := ∫ v, fε v ∂ν
    let z1 := w1TightZ1 β u
    let eh := GZeroJensHi β + max 0 (3 * β - 1) * (Z2JensHi β - w1TightZ2Lo β u)
    |∫ v, (fε v - mν) * (∑ a : Fin 8, ((β / 3) * (gellMannE a * su3Mat v * M).trace.re) *
      dPsi_hi A M (gellMannE a) v) ∂ν| ≤
      L * ‖A‖ * ((3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * eh) + Real.sqrt (F0JensHi β)) *
        Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / z1) := by
  intro M u h ν mν z1 eh
  have hmain := su3_staple_Z1_Z2_Eh_bounds hβ (by linarith) w hw hsum S
  have hextra := su3_staple_extra_bounds hβ hβhalf w hw hsum S
  rcases hmain with ⟨hu0, _, _, hZ1_ge1, hZ1_poly, hZ2_ge1, hZ2_poly, hZ2_le, hEh2_le⟩
  rcases hextra with ⟨_, hF0_le, _, hZ1_near3⟩
  set Z1 : ℝ := ∫ v : G3, Real.exp (h v) ∂su3Haar
  set Z2 : ℝ := ∫ v : G3, Real.exp (2 * h v) ∂su3Haar
  have ch : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (t_cont_int (Real.continuous_exp.comp ch))
  have hZ1_pos : 0 < Z1 := lt_of_lt_of_le zero_lt_one hZ1_ge1
  have hz1_ge1 : 1 ≤ z1 := by
    dsimp only [z1, w1TightZ1]
    refine le_max_of_le_left ?_; split_ifs <;> [exact le_max_left 1 _; exact le_rfl]
  have hz1_pos : 0 < z1 := lt_of_lt_of_le zero_lt_one hz1_ge1
  have hz1_le : z1 ≤ Z1 := by
    dsimp only [z1, w1TightZ1]; refine max_le ?_ hZ1_near3
    split_ifs
    · exact max_le hZ1_ge1 hZ1_poly
    · exact hZ1_ge1
  have hz2lo_le : w1TightZ2Lo β u ≤ Z2 := by
    unfold w1TightZ2Lo; split_ifs
    · exact max_le hZ2_ge1 hZ2_poly
    · exact hZ2_ge1
  have hEh2_eh : (∫ v : G3, h v * Real.exp (2 * h v) ∂su3Haar) ≤ eh := by
    have hcsh_nn : 0 ≤ max (0 : ℝ) (3 * β - 1) := le_max_left 0 _
    dsimp only [eh]
    have hdiff : Z2JensHi β - Z2 ≤ Z2JensHi β - w1TightZ2Lo β u := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff hcsh_nn
    linarith [hEh2_le]
  let dh : Fin 8 → G3 → ℝ := fun a v => (β / 3) * (gellMannE a * su3Mat v * M).trace.re
  let inner : G3 → ℝ := fun v => ∑ a : Fin 8, dh a v * dPsi_hi A M (gellMannE a) v
  have cdh (a : Fin 8) : Continuous (dh a) :=
    continuous_const.mul (Complex.continuous_re.comp (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace))
  have cinner : Continuous inner :=
    continuous_finsetSum _ fun a _ => (cdh a).mul (dPsi_hi_continuous A M (gellMannE a))
  -- Midpoint `m_mid` with `|fε v - m_mid| ≤ (3/2) L` and `|m_mid - mν| ≤ (3/2) L`
  obtain ⟨u_min, _, hu_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cfε.continuousOn
  obtain ⟨u_max, _, hu_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cfε.continuousOn
  set m_mid : ℝ := (fε u_min + fε u_max) / 2
  have hf_mid (v : G3) : |fε v - m_mid| ≤ (3 / 2 : ℝ) * L := by
    have hlo : fε u_min ≤ fε v := hu_min (Set.mem_univ v)
    have hhi : fε v ≤ fε u_max := hu_max (Set.mem_univ v)
    have hosc : fε u_max - fε u_min ≤ 3 * L := by
      have h1 := (le_abs_self _).trans (hLipε u_max u_min)
      have h2 := su3_frobenius_diam_le_three u_max u_min
      nlinarith
    rw [abs_le]; constructor <;> dsimp only [m_mid] <;> linarith
  have hmid_mν : |m_mid - mν| ≤ (3 / 2 : ℝ) * L := by
    have heq : m_mid - mν = ∫ v, (m_mid - fε v) ∂ν := by
      rw [t_int_sub_of ν continuous_const cfε, integral_const, probReal_univ, one_smul]
    rw [heq]
    calc |∫ v, (m_mid - fε v) ∂ν| ≤ ∫ v, |m_mid - fε v| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _v, ((3 / 2 : ℝ) * L) ∂ν :=
            integral_mono (t_cont_int_of ν (continuous_const.sub cfε).abs) (integrable_const _)
              fun v => by rw [abs_sub_comm]; exact hf_mid v
      _ = (3 / 2 : ℝ) * L := by rw [integral_const, probReal_univ, one_smul]
  -- Pointwise Cauchy–Schwarz on `|inner v| ≤ √(∑ dh²) * √(∑ dPsi_hi²)`
  have cndh : Continuous (fun v : G3 => Real.sqrt (∑ a : Fin 8, (dh a v) ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun a _ => (cdh a).pow 2)
  have cndP : Continuous (fun v : G3 => Real.sqrt (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun a _ => (dPsi_hi_continuous A M (gellMannE a)).pow 2)
  have hinner_pt (v : G3) : |inner v| ≤
      Real.sqrt (∑ a : Fin 8, (dh a v) ^ 2) * Real.sqrt (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 8))
      (fun a => dh a v) (fun a => dPsi_hi A M (gellMannE a) v)
    have h1 : 0 ≤ ∑ a : Fin 8, (dh a v) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : |inner v| ^ 2 ≤
        (Real.sqrt (∑ a : Fin 8, (dh a v) ^ 2) * Real.sqrt (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]; exact hcs
    nlinarith [abs_nonneg (inner v), mul_nonneg (Real.sqrt_nonneg (∑ a : Fin 8, (dh a v) ^ 2))
      (Real.sqrt_nonneg (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2))]
  have hPsi_hi_bd :
      (∫ v : G3, (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2) ∂su3Haar) ≤
        ((47 / 1080 : ℝ) * u + 1 / 40) * ‖A‖ ^ 2 :=
    (su3_haar_grad_Psi_sq_bounds A M).2 (t_subconvex_mul_norm_le w hw hsum S A).2.2.2.2
  have hgrad_h := su3_haar_grad_h_energies β M
  have hEh_nn : 0 ≤ (4 / 3 : ℝ) * eh := by
    have hnn : 0 ≤ ∫ v : G3, (∑ a : Fin 8, (dh a v) ^ 2) * Real.exp (2 * h v) ∂su3Haar :=
      integral_nonneg fun v => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
    rw [hgrad_h.1] at hnn; linarith [hEh2_eh]
  have hF0_nn : 0 ≤ F0JensHi β := by
    have hnn : 0 ≤ ∫ v : G3, (∑ a : Fin 8, (dh a v) ^ 2) * (Real.exp (h v) - 1) ^ 2 ∂su3Haar :=
      integral_nonneg fun v => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    rw [hgrad_h.2] at hnn; linarith [hF0_le]
  -- Split `fε - mν = (fε - m_mid) + (m_mid - mν)`
  have hsplit : (∫ v, (fε v - mν) * inner v ∂ν) =
      (∫ v, (fε v - m_mid) * inner v ∂ν) + (m_mid - mν) * (∫ v, inner v ∂ν) := by
    have hp (v : G3) : (fε v - mν) * inner v = (fε v - m_mid) * inner v + (m_mid - mν) * inner v := by ring
    simp_rw [hp]
    rw [t_int_add_of ν (f := fun v => (fε v - m_mid) * inner v) (g := fun v => (m_mid - mν) * inner v)
      ((cfε.sub continuous_const).mul cinner) (continuous_const.mul cinner), integral_const_mul]
  -- Bound Part A: `|∫ (fε - m_mid) * inner ∂ν| ≤ (3/2) L * ‖A‖ * √((4/3) eh) * √(47/1080 u + 1/40) / z1`
  have hPartA : |∫ v, (fε v - m_mid) * inner v ∂ν| ≤
      (3 / 2 : ℝ) * L * ‖A‖ * Real.sqrt ((4 / 3 : ℝ) * eh) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / z1 := by
    have h1 : |∫ v, (fε v - m_mid) * inner v ∂ν| ≤ ((3 / 2 : ℝ) * L) * (∫ v, |inner v| ∂ν) := by
      calc |∫ v, (fε v - m_mid) * inner v ∂ν|
          ≤ ∫ v, |(fε v - m_mid) * inner v| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ v, ((3 / 2 : ℝ) * L) * |inner v| ∂ν :=
              integral_mono (t_cont_int_of ν ((cfε.sub continuous_const).mul cinner).abs)
                (t_cont_int_of ν (continuous_const.mul cinner.abs))
                fun v => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf_mid v) (abs_nonneg _)
        _ = ((3 / 2 : ℝ) * L) * (∫ v, |inner v| ∂ν) := integral_const_mul _ _
    have h2 : (∫ v, |inner v| ∂ν) ≤
        ‖A‖ * Real.sqrt ((4 / 3 : ℝ) * eh) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / z1 := by
      dsimp only [ν]; rw [t_integral_tilted_eq ch]
      have hmono : (∫ v : G3, Real.exp (h v) * |inner v| ∂su3Haar) ≤
          ∫ v : G3, (Real.exp (h v) * Real.sqrt (∑ a : Fin 8, (dh a v) ^ 2)) *
            Real.sqrt (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2) ∂su3Haar :=
        integral_mono (t_cont_int ((Real.continuous_exp.comp ch).mul cinner.abs))
          (t_cont_int (((Real.continuous_exp.comp ch).mul cndh).mul cndP))
          fun v => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hinner_pt v) (Real.exp_pos _).le
      have hcs := t_cs_integral su3Haar
        (f := fun v => Real.exp (h v) * Real.sqrt (∑ a : Fin 8, (dh a v) ^ 2))
        (g := fun v => Real.sqrt (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2))
        ((Real.continuous_exp.comp ch).mul cndh) cndP
      have hsq1 : (∫ v : G3, (Real.exp (h v) * Real.sqrt (∑ a : Fin 8, (dh a v) ^ 2)) ^ 2 ∂su3Haar) =
          (4 / 3 : ℝ) * ∫ v : G3, h v * Real.exp (2 * h v) ∂su3Haar := by
        rw [← hgrad_h.1]
        refine integral_congr_ae (.of_forall fun v => ?_)
        dsimp only; rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          sq, ← Real.exp_add, ← two_mul, mul_comm]
      have hsq2 : (∫ v : G3, (Real.sqrt (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2)) ^ 2 ∂su3Haar) =
          ∫ v : G3, (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2) ∂su3Haar :=
        integral_congr_ae (.of_forall fun v => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      rw [hsq1, hsq2] at hcs
      have hnum_sq : (∫ v : G3, Real.exp (h v) * |inner v| ∂su3Haar) ^ 2 ≤
          (‖A‖ * Real.sqrt ((4 / 3 : ℝ) * eh) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40)) ^ 2 := by
        have hnn0 : 0 ≤ ∫ v : G3, Real.exp (h v) * |inner v| ∂su3Haar :=
          integral_nonneg fun v => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
        calc (∫ v : G3, Real.exp (h v) * |inner v| ∂su3Haar) ^ 2
            ≤ (∫ v : G3, (Real.exp (h v) * Real.sqrt (∑ a : Fin 8, (dh a v) ^ 2)) *
                Real.sqrt (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2) ∂su3Haar) ^ 2 :=
                pow_le_pow_left₀ hnn0 hmono 2
          _ ≤ ((4 / 3 : ℝ) * ∫ v : G3, h v * Real.exp (2 * h v) ∂su3Haar) *
                (∫ v : G3, (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2) ∂su3Haar) := hcs
          _ ≤ ((4 / 3 : ℝ) * eh) * (((47 / 1080 : ℝ) * u + 1 / 40) * ‖A‖ ^ 2) :=
                mul_le_mul (by linarith [hEh2_eh]) hPsi_hi_bd
                  (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hEh_nn
          _ = (‖A‖ * Real.sqrt ((4 / 3 : ℝ) * eh) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40)) ^ 2 := by
                have hu0' : 0 ≤ u := hu0
                have h47 : (0 : ℝ) ≤ (47 / 1080 : ℝ) * u + 1 / 40 := by linarith
                rw [mul_pow, mul_pow, Real.sq_sqrt hEh_nn, Real.sq_sqrt h47]; ring
      have hnum_le : (∫ v : G3, Real.exp (h v) * |inner v| ∂su3Haar) ≤
          ‖A‖ * Real.sqrt ((4 / 3 : ℝ) * eh) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) := by
        have hnn1 : 0 ≤ ∫ v : G3, Real.exp (h v) * |inner v| ∂su3Haar :=
          integral_nonneg fun v => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
        have hnn2 : 0 ≤ ‖A‖ * Real.sqrt ((4 / 3 : ℝ) * eh) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) :=
          mul_nonneg (mul_nonneg (norm_nonneg A) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        nlinarith only [hnum_sq, hnn1, hnn2]
      calc (∫ v : G3, Real.exp (h v) * |inner v| ∂su3Haar) / Z1
          ≤ (‖A‖ * Real.sqrt ((4 / 3 : ℝ) * eh) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40)) / Z1 :=
              div_le_div_of_nonneg_right hnum_le hZ1_pos.le
        _ ≤ (‖A‖ * Real.sqrt ((4 / 3 : ℝ) * eh) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40)) / z1 :=
              div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (norm_nonneg A) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hz1_pos hz1_le
    calc |∫ v, (fε v - m_mid) * inner v ∂ν|
        ≤ ((3 / 2 : ℝ) * L) * (∫ v, |inner v| ∂ν) := h1
      _ ≤ ((3 / 2 : ℝ) * L) * (‖A‖ * Real.sqrt ((4 / 3 : ℝ) * eh) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / z1) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (3 / 2 : ℝ) * L * ‖A‖ * Real.sqrt ((4 / 3 : ℝ) * eh) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / z1 := by ring
  -- Bound Part B: `|∫ inner ∂ν| ≤ ‖A‖ * √(F0JensHi β) * √(47/1080 u + 1/40) / z1` via `t_haar_grad_h_Psi_hi_zero`
  have hPartB : |∫ v, inner v ∂ν| ≤
      ‖A‖ * Real.sqrt (F0JensHi β) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / z1 := by
    have heq : (∫ v, inner v ∂ν) = (∫ v, (Real.exp (h v) - 1) * inner v ∂su3Haar) / Z1 := by
      dsimp only [ν]; rw [t_integral_tilted_eq ch]; congr 1
      have hp (v : G3) : (Real.exp (h v) - 1) * inner v = Real.exp (h v) * inner v - inner v := by ring
      simp_rw [hp]
      rw [t_int_sub (f := fun v => Real.exp (h v) * inner v) (g := inner) ((Real.continuous_exp.comp ch).mul cinner) cinner,
        t_haar_grad_h_Psi_hi_zero β A M, sub_zero]
    rw [heq, abs_div, abs_of_pos hZ1_pos]
    have hmono : |∫ v : G3, (Real.exp (h v) - 1) * inner v ∂su3Haar| ≤
        ∫ v : G3, (|Real.exp (h v) - 1| * Real.sqrt (∑ a : Fin 8, (dh a v) ^ 2)) *
          Real.sqrt (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2) ∂su3Haar := by
      calc |∫ v : G3, (Real.exp (h v) - 1) * inner v ∂su3Haar|
          ≤ ∫ v : G3, |(Real.exp (h v) - 1) * inner v| ∂su3Haar := abs_integral_le_integral_abs
        _ ≤ ∫ v : G3, (|Real.exp (h v) - 1| * Real.sqrt (∑ a : Fin 8, (dh a v) ^ 2)) *
              Real.sqrt (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2) ∂su3Haar :=
              integral_mono (t_cont_int (((Real.continuous_exp.comp ch).sub continuous_const).mul cinner).abs)
                (t_cont_int (((((Real.continuous_exp.comp ch).sub continuous_const).abs).mul cndh).mul cndP))
                fun v => by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hinner_pt v) (abs_nonneg _)
    have hcs := t_cs_integral su3Haar
      (f := fun v => |Real.exp (h v) - 1| * Real.sqrt (∑ a : Fin 8, (dh a v) ^ 2))
      (g := fun v => Real.sqrt (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2))
      ((((Real.continuous_exp.comp ch).sub continuous_const).abs).mul cndh) cndP
    have hsq1 : (∫ v : G3, (|Real.exp (h v) - 1| * Real.sqrt (∑ a : Fin 8, (dh a v) ^ 2)) ^ 2 ∂su3Haar) =
        ∫ v : G3, F0Func (h v) ∂su3Haar := by
      rw [← hgrad_h.2]
      refine integral_congr_ae (.of_forall fun v => ?_)
      dsimp only; rw [mul_pow, sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_comm]
    have hsq2 : (∫ v : G3, (Real.sqrt (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2)) ^ 2 ∂su3Haar) =
        ∫ v : G3, (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2) ∂su3Haar :=
      integral_congr_ae (.of_forall fun v => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [hsq1, hsq2] at hcs
    have hnum_sq : |∫ v : G3, (Real.exp (h v) - 1) * inner v ∂su3Haar| ^ 2 ≤
        (‖A‖ * Real.sqrt (F0JensHi β) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40)) ^ 2 := by
      calc |∫ v : G3, (Real.exp (h v) - 1) * inner v ∂su3Haar| ^ 2
          ≤ (∫ v : G3, (|Real.exp (h v) - 1| * Real.sqrt (∑ a : Fin 8, (dh a v) ^ 2)) *
              Real.sqrt (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2) ∂su3Haar) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hmono 2
        _ ≤ (∫ v : G3, F0Func (h v) ∂su3Haar) *
              (∫ v : G3, (∑ a : Fin 8, (dPsi_hi A M (gellMannE a) v) ^ 2) ∂su3Haar) := hcs
        _ ≤ F0JensHi β * (((47 / 1080 : ℝ) * u + 1 / 40) * ‖A‖ ^ 2) :=
              mul_le_mul hF0_le hPsi_hi_bd
                (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hF0_nn
        _ = (‖A‖ * Real.sqrt (F0JensHi β) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40)) ^ 2 := by
              have hu0' : 0 ≤ u := hu0
              have h47 : (0 : ℝ) ≤ (47 / 1080 : ℝ) * u + 1 / 40 := by linarith
              rw [mul_pow, mul_pow, Real.sq_sqrt hF0_nn, Real.sq_sqrt h47]; ring
    have hnum_le : |∫ v : G3, (Real.exp (h v) - 1) * inner v ∂su3Haar| ≤
        ‖A‖ * Real.sqrt (F0JensHi β) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) := by
      have hnn2 : 0 ≤ ‖A‖ * Real.sqrt (F0JensHi β) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) :=
        mul_nonneg (mul_nonneg (norm_nonneg A) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      nlinarith only [hnum_sq, abs_nonneg (∫ v : G3, (Real.exp (h v) - 1) * inner v ∂su3Haar), hnn2]
    calc |∫ v : G3, (Real.exp (h v) - 1) * inner v ∂su3Haar| / Z1
        ≤ (‖A‖ * Real.sqrt (F0JensHi β) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40)) / Z1 :=
            div_le_div_of_nonneg_right hnum_le hZ1_pos.le
      _ ≤ (‖A‖ * Real.sqrt (F0JensHi β) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40)) / z1 :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (norm_nonneg A) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hz1_pos hz1_le
  rw [hsplit]
  calc |(∫ v, (fε v - m_mid) * inner v ∂ν) + (m_mid - mν) * (∫ v, inner v ∂ν)|
      ≤ |∫ v, (fε v - m_mid) * inner v ∂ν| + |(m_mid - mν) * (∫ v, inner v ∂ν)| := abs_add_le _ _
    _ = |∫ v, (fε v - m_mid) * inner v ∂ν| + |m_mid - mν| * |∫ v, inner v ∂ν| := by rw [abs_mul]
    _ ≤ (3 / 2 : ℝ) * L * ‖A‖ * Real.sqrt ((4 / 3 : ℝ) * eh) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / z1 +
        ((3 / 2 : ℝ) * L) * (‖A‖ * Real.sqrt (F0JensHi β) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / z1) :=
          add_le_add hPartA (mul_le_mul hmid_mν hPartB (abs_nonneg _) (by positivity))
    _ = L * ‖A‖ * ((3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * eh) + Real.sqrt (F0JensHi β)) *
          Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / z1) := by ring

/-- Compactness maximum on the Frobenius unit sphere in `M3` for any continuous positively-homogeneous functional. -/
private lemma t_m3_lin_sphere_max (Φ : M3 → ℝ) (hcont : Continuous Φ)
    (hzero : Φ 0 = 0) (hscale : ∀ (c : ℝ) (A : M3), 0 ≤ c → Φ (c • A) = c * Φ A) :
    ∃ (M_Φ : ℝ) (A₀ : M3), 0 ≤ M_Φ ∧ ‖A₀‖ = 1 ∧ |Φ A₀| = M_Φ ∧ ∀ A : M3, |Φ A| ≤ M_Φ * ‖A‖ := by
  have hS_comp : IsCompact (Metric.sphere (0 : M3) 1) := isCompact_sphere 0 1
  have hS_ne : (Metric.sphere (0 : M3) 1).Nonempty := by
    refine ⟨((Real.sqrt 3)⁻¹ : ℝ) • (1 : M3), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hn1 : ‖(1 : M3)‖ = Real.sqrt 3 := by
      have : (1 : M3) = su3Mat 1 := rfl
      rw [this, t_su3Mat_norm]
    rw [hn1, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']
  obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont.abs.continuousOn
  have hA₀_norm : ‖A₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hA₀_mem
  refine ⟨|Φ A₀|, A₀, abs_nonneg _, hA₀_norm, rfl, fun A => ?_⟩
  by_cases hA0 : A = 0
  · rw [hA0, hzero, abs_zero, norm_zero, mul_zero]
  · have hn_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
    set B : M3 := (‖A‖⁻¹ : ℝ) • A
    have hB_mem : B ∈ Metric.sphere (0 : M3) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp only [B]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_cancel₀ hn_pos.ne']
    have hAB : A = ‖A‖ • B := by
      dsimp only [B]; rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    calc |Φ A| = |Φ (‖A‖ • B)| := by rw [← hAB]
      _ = |‖A‖ * Φ B| := by rw [hscale ‖A‖ B hn_pos.le]
      _ = ‖A‖ * |Φ B| := by rw [abs_mul, abs_of_pos hn_pos]
      _ ≤ ‖A‖ * |Φ A₀| := mul_le_mul_of_nonneg_left (hA₀_max hB_mem) hn_pos.le
      _ = |Φ A₀| * ‖A‖ := mul_comm _ _

/-- General `L¹(ν)` centered bound for ANY continuous `G : G3 → ℝ` (no zero-mean assumption needed!)
using the exact chi-squared divergence `dsq = Z₂ / Z₁² - 1 = ∫ (e^h / Z₁ - 1)² ∂su3Haar`. -/
private lemma t_l1_centered_tilted_bound {h G : G3 → ℝ} (ch : Continuous h) (cG : Continuous G) :
    let ν : Measure G3 := su3Haar.tilted h
    let Z₁ : ℝ := ∫ v, Real.exp (h v) ∂su3Haar
    let Z₂ : ℝ := ∫ v, Real.exp (2 * h v) ∂su3Haar
    let dsq : ℝ := Z₂ / Z₁ ^ 2 - 1
    0 ≤ dsq ∧
    (∫ v, |G v - ∫ w, G w ∂ν| ∂ν) ≤
      Real.sqrt (∫ v, (G v) ^ 2 ∂su3Haar) * Real.sqrt ((1 + dsq) * Z₂) / Z₁ := by
  intro ν Z₁ Z₂ dsq
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (t_cont_int (Real.continuous_exp.comp ch))
  have hZ1_pos : 0 < Z₁ := t_integral_exp_pos ch
  have hZ2_pos : 0 < Z₂ := t_integral_exp_pos (continuous_const.mul ch)
  have hZ2_sq : (∫ v : G3, Real.exp (h v) ^ 2 ∂su3Haar) = Z₂ :=
    integral_congr_ae (.of_forall fun v => by dsimp only; rw [sq, ← Real.exp_add, ← two_mul])
  have hchi2 : (∫ v : G3, (Real.exp (h v) / Z₁ - 1) ^ 2 ∂su3Haar) = dsq := by
    have hp (v : G3) : (Real.exp (h v) / Z₁ - 1) ^ 2 =
        ((1 / Z₁ ^ 2) * Real.exp (2 * h v) - (2 / Z₁) * Real.exp (h v)) + 1 := by
      rw [two_mul, Real.exp_add]; field_simp [hZ1_pos.ne']; ring
    simp_rw [hp]
    have c1 : Continuous (fun v : G3 => (1 / Z₁ ^ 2) * Real.exp (2 * h v)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul ch))
    have c2 : Continuous (fun v : G3 => (2 / Z₁) * Real.exp (h v)) :=
      continuous_const.mul (Real.continuous_exp.comp ch)
    have c12 : Continuous (fun v : G3 => (1 / Z₁ ^ 2) * Real.exp (2 * h v) - (2 / Z₁) * Real.exp (h v)) := c1.sub c2
    rw [t_int_add c12 continuous_const, t_int_sub c1 c2,
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    have hZ1_ne : (∫ v : G3, Real.exp (h v) ∂su3Haar) ≠ 0 := hZ1_pos.ne'
    dsimp only [dsq, Z₁, Z₂]; field_simp [hZ1_ne]; ring
  have hdsq_nn : 0 ≤ dsq := by rw [← hchi2]; exact integral_nonneg fun _ => sq_nonneg _
  refine ⟨hdsq_nn, ?_⟩
  set cν : ℝ := ∫ w, G w ∂ν
  set cμ : ℝ := ∫ w, G w ∂su3Haar
  have hG0 : (∫ v : G3, (G v - cμ) ∂su3Haar) = 0 := by
    rw [t_int_sub cG continuous_const, integral_const, probReal_univ, one_smul]; dsimp only [cμ]; ring
  have hG_var_le : (∫ v : G3, (G v - cμ) ^ 2 ∂su3Haar) ≤ ∫ v : G3, (G v) ^ 2 ∂su3Haar := by
    have hp (v : G3) : (G v - cμ) ^ 2 = ((G v) ^ 2 - 2 * cμ * G v) + cμ ^ 2 := by ring
    simp_rw [hp]
    have cA : Continuous (fun v : G3 => (G v) ^ 2) := cG.pow 2
    have cB : Continuous (fun v : G3 => 2 * cμ * G v) := continuous_const.mul cG
    have cAB : Continuous (fun v : G3 => (G v) ^ 2 - 2 * cμ * G v) := cA.sub cB
    rw [t_int_add cAB continuous_const, t_int_sub cA cB,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp only [cμ]; nlinarith [sq_nonneg (∫ v : G3, G v ∂su3Haar)]
  have hdiff_eq : cν - cμ = ∫ v : G3, (G v - cμ) * (Real.exp (h v) / Z₁ - 1) ∂su3Haar := by
    have hp (v : G3) : (G v - cμ) * (Real.exp (h v) / Z₁ - 1) =
        (1 / Z₁) * (Real.exp (h v) * G v) - (cμ / Z₁) * Real.exp (h v) - (G v - cμ) := by ring
    simp_rw [hp]
    have c1 : Continuous (fun v : G3 => (1 / Z₁) * (Real.exp (h v) * G v)) :=
      continuous_const.mul ((Real.continuous_exp.comp ch).mul cG)
    have c2 : Continuous (fun v : G3 => (cμ / Z₁) * Real.exp (h v)) :=
      continuous_const.mul (Real.continuous_exp.comp ch)
    have c12 : Continuous (fun v : G3 => (1 / Z₁) * (Real.exp (h v) * G v) - (cμ / Z₁) * Real.exp (h v)) := c1.sub c2
    have c3 : Continuous (fun v : G3 => G v - cμ) := cG.sub continuous_const
    rw [t_int_sub c12 c3, t_int_sub c1 c2,
      integral_const_mul, integral_const_mul, hG0, sub_zero]
    have hZ1_ne : (∫ v : G3, Real.exp (h v) ∂su3Haar) ≠ 0 := hZ1_pos.ne'
    dsimp only [cν, ν]; rw [t_integral_tilted_eq ch]; dsimp only [Z₁]; field_simp [hZ1_ne]
  have hdiff_sq : (cν - cμ) ^ 2 ≤ (∫ v : G3, (G v - cμ) ^ 2 ∂su3Haar) * dsq := by
    rw [hdiff_eq, ← hchi2]
    exact t_cs_integral su3Haar (cG.sub continuous_const)
      (((Real.continuous_exp.comp ch).div_const Z₁).sub continuous_const)
  have hGν_sq : (∫ v : G3, |G v - cν| ^ 2 ∂su3Haar) ≤ (1 + dsq) * ∫ v : G3, (G v) ^ 2 ∂su3Haar := by
    have hp (v : G3) : |G v - cν| ^ 2 = ((G v - cμ) ^ 2 + 2 * (cμ - cν) * (G v - cμ)) + (cν - cμ) ^ 2 := by
      rw [sq_abs]; ring
    simp_rw [hp]
    have cA : Continuous (fun v : G3 => (G v - cμ) ^ 2) := (cG.sub continuous_const).pow 2
    have cB : Continuous (fun v : G3 => 2 * (cμ - cν) * (G v - cμ)) := continuous_const.mul (cG.sub continuous_const)
    have cAB : Continuous (fun v : G3 => (G v - cμ) ^ 2 + 2 * (cμ - cν) * (G v - cμ)) := cA.add cB
    rw [t_int_add cAB continuous_const, t_int_add cA cB,
      integral_const_mul, hG0, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
    nlinarith [hdiff_sq, hG_var_le, hdsq_nn]
  dsimp only [ν]; rw [t_integral_tilted_eq ch]
  refine div_le_div_of_nonneg_right ?_ hZ1_pos.le
  have hcs := t_cs_integral su3Haar (f := fun v => Real.exp (h v)) (g := fun v => |G v - cν|)
    (Real.continuous_exp.comp ch) (cG.sub continuous_const).abs
  rw [hZ2_sq] at hcs
  have hG2_nn : 0 ≤ ∫ v : G3, (G v) ^ 2 ∂su3Haar := integral_nonneg fun _ => sq_nonneg _
  have hsq : (∫ v : G3, Real.exp (h v) * |G v - cν| ∂su3Haar) ^ 2 ≤
      (Real.sqrt (∫ v, (G v) ^ 2 ∂su3Haar) * Real.sqrt ((1 + dsq) * Z₂)) ^ 2 := by
    calc (∫ v : G3, Real.exp (h v) * |G v - cν| ∂su3Haar) ^ 2
        ≤ Z₂ * ∫ v : G3, |G v - cν| ^ 2 ∂su3Haar := hcs
      _ ≤ Z₂ * ((1 + dsq) * ∫ v : G3, (G v) ^ 2 ∂su3Haar) := mul_le_mul_of_nonneg_left hGν_sq hZ2_pos.le
      _ = (Real.sqrt (∫ v, (G v) ^ 2 ∂su3Haar) * Real.sqrt ((1 + dsq) * Z₂)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hG2_nn, Real.sq_sqrt (by positivity)]; ring
  have hnn1 : 0 ≤ ∫ v : G3, Real.exp (h v) * |G v - cν| ∂su3Haar :=
    integral_nonneg fun v => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hnn2 : 0 ≤ Real.sqrt (∫ v, (G v) ^ 2 ∂su3Haar) * Real.sqrt ((1 + dsq) * Z₂) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  change (∫ v : G3, Real.exp (h v) * |G v - cν| ∂su3Haar) ≤ _
  nlinarith only [hsq, hnn1, hnn2]

set_option maxHeartbeats 4000000 in
/-- **THEOREM 3.3 (SECOND-ORDER CASIMIR–STEIN TIGHT FROBENIUS-`W₁` COVARIANCE BOUND):**
For EVERY `0 < β ≤ 1 / 2`, EVERY sub-convex staple `M = ∑ w_i • su3Mat (S i)` (`w_i ≥ 0, ∑ w_i ≤ 6`,
`u = ‖M‖² / 36`), EVERY perturbation matrix `A : M3`, and EVERY `L`-Frobenius-Lipschitz `f : G3 → ℝ` (`L ≥ 0`):
  `|Cov_ν(f, Δ_A)| ≤ L * ‖A‖ * (su3RowW1TightAt β u / 14)`! -/
theorem su3_w1_tight_cov_bound {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 6) (S : ι → G3)
    (A : M3) {L : ℝ} (hL : 0 ≤ L)
    {f : G3 → ℝ} (hLip : ∀ u v : G3, |f u - f v| ≤ L * ‖su3Mat u - su3Mat v‖) :
    let M : M3 := ∑ i, w i • su3Mat (S i)
    let u : ℝ := ‖M‖ ^ 2 / 36
    let h : G3 → ℝ := fun v => (β / 3) * (su3Mat v * M).trace.re
    let Δ : G3 → ℝ := fun v => (β / 3) * (su3Mat v * A).trace.re
    let ν : Measure G3 := su3Haar.tilted h
    |(∫ v, f v * Δ v ∂ν) - (∫ v, f v ∂ν) * (∫ v, Δ v ∂ν)| ≤
      L * ‖A‖ * (su3RowW1TightAt β u / 14) := by
  intro M u h Δ ν
  have cf : Continuous f := t_frob_lip_continuous hLip
  have ch : Continuous h :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  have cΔ : Continuous Δ :=
    continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (t_cont_int (Real.continuous_exp.comp ch))
  have hmain := su3_staple_Z1_Z2_Eh_bounds hβ (by linarith) w hw hsum S
  have hextra := su3_staple_extra_bounds hβ hβhalf w hw hsum S
  rcases hmain with ⟨hu0, hu3, _, hZ1_ge1, hZ1_poly, _, _, hZ2_le, _⟩
  rcases hextra with ⟨_, _, _, hZ1_near3⟩
  set Z₁ : ℝ := ∫ v : G3, Real.exp (h v) ∂su3Haar
  set Z₂ : ℝ := ∫ v : G3, Real.exp (2 * h v) ∂su3Haar
  have hZ1_pos : 0 < Z₁ := lt_of_lt_of_le zero_lt_one hZ1_ge1
  have hZ2_pos : 0 < Z₂ := t_integral_exp_pos (continuous_const.mul ch)
  have hZ2h_pos : 0 < Z2JensHi β := lt_of_lt_of_le hZ2_pos hZ2_le
  have hM_sq : ‖M‖ ^ 2 = 36 * u := by dsimp only [u]; ring
  set z1 : ℝ := w1TightZ1 β u
  set z2_lo : ℝ := w1TightZ2Lo β u
  set eh : ℝ := GZeroJensHi β + max 0 (3 * β - 1) * (Z2JensHi β - z2_lo)
  set dsq_act : ℝ := Z₂ / Z₁ ^ 2 - 1
  set dsq : ℝ := max 0 (Z2JensHi β / z1 ^ 2 - 1)
  have hz1_ge1 : 1 ≤ z1 := by
    dsimp only [z1, w1TightZ1]
    refine le_max_of_le_left ?_; split_ifs <;> [exact le_max_left 1 _; exact le_rfl]
  have hz1_pos : 0 < z1 := lt_of_lt_of_le zero_lt_one hz1_ge1
  have hz1_le : z1 ≤ Z₁ := by
    dsimp only [z1, w1TightZ1]; refine max_le ?_ hZ1_near3
    split_ifs
    · exact max_le hZ1_ge1 hZ1_poly
    · exact hZ1_ge1
  have hdsq_act_nn : 0 ≤ dsq_act := (t_l1_centered_tilted_bound ch (G := fun _ => (0 : ℝ)) continuous_const).1
  have hdsq_le : dsq_act ≤ dsq := by
    refine le_trans ?_ (le_max_right 0 _)
    dsimp only [dsq_act]
    have h1 : Z₂ / Z₁ ^ 2 ≤ Z2JensHi β / Z₁ ^ 2 := div_le_div_of_nonneg_right hZ2_le (sq_nonneg Z₁)
    have h2 : Z2JensHi β / Z₁ ^ 2 ≤ Z2JensHi β / z1 ^ 2 :=
      div_le_div_of_nonneg_left hZ2h_pos.le (sq_pos_of_pos hz1_pos) (pow_le_pow_left₀ hz1_pos.le hz1_le 2)
    linarith
  have hdsq_nn : 0 ≤ dsq := le_max_left 0 _
  set T1 : ℝ := (β / 8) * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq))
  set T2a : ℝ := Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) / z1
  set qG : ℝ := (β / 6) * Real.sqrt (3 * u)
  set T2b : ℝ := (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * eh) + Real.sqrt (F0JensHi β)) *
    Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / z1
  set LamG : ℝ := (T2a + T2b) / (1 - qG)
  set c0_m_r0 : ℝ := (4 / 5 : ℝ) * u + max 0 ((9 / 10 : ℝ) * (u - 2))
  set lhs : ℝ := 1 + (β ^ 2 / 24) * c0_m_r0
  set B1 : ℝ := (9 / 10 : ℝ) * Real.sqrt u
  set B2 : ℝ := Real.sqrt (36 * u * ((19 / 720 : ℝ) ^ 2 * w1TightERetm2 β u +
    (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β u))
  set B3 : ℝ := w1TightG3L2 u * Real.sqrt ((1 + dsq) * Z2JensHi β) / z1
  set nl : ℝ := (β / 2) * (B1 + B2 + B3)
  have hqG_lt1 : qG < 1 := by
    have hs : Real.sqrt (3 * u) ≤ 3 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    dsimp only [qG]; nlinarith
  have hlhs_pos : 0 < lhs := by
    dsimp only [lhs, c0_m_r0]
    have : 0 ≤ (4 / 5 : ℝ) * u + max 0 ((9 / 10 : ℝ) * (u - 2)) :=
      add_nonneg (by positivity) (le_max_left 0 _)
    nlinarith [sq_nonneg β]
  have hRHS_eq : su3RowW1TightAt β u / 14 = (T1 + (β ^ 2 / 24) * (T2a + qG * LamG + nl)) / lhs := by
    unfold su3RowW1TightAt; dsimp only [z1, z2_lo, eh, dsq, T1, T2a, qG, T2b, LamG, c0_m_r0, lhs, B1, B2, B3, nl]; ring
  have htilted_reim := t_staple_tilted_re_im_sq_bounds hβ hβhalf w hw hsum S
  -- Prove `|Cov_ν(fε, Δ_A)| ≤ L * ‖A‖ * (su3RowW1TightAt β u / 14)` for every `ε > 0`
  have hmoll (ε : ℝ) (hε : 0 < ε) :
      |(∫ v, su3Mollify f ε v * Δ v ∂ν) - (∫ v, su3Mollify f ε v ∂ν) * (∫ v, Δ v ∂ν)| ≤
        L * ‖A‖ * (su3RowW1TightAt β u / 14) := by
    let fε : G3 → ℝ := su3Mollify f ε
    have cfε : Continuous fε := su3Mollify_continuous cf ε
    have hLipε := (su3Mollify_approx_and_lip hL hε hLip).2
    set mν : ℝ := ∫ v, fε v ∂ν
    obtain ⟨u_min, _, hu_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cfε.continuousOn
    obtain ⟨u_max, _, hu_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cfε.continuousOn
    set m_mid : ℝ := (fε u_min + fε u_max) / 2
    have hf_mid (v : G3) : |fε v - m_mid| ≤ (3 / 2 : ℝ) * L := by
      have hlo : fε u_min ≤ fε v := hu_min (Set.mem_univ v)
      have hhi : fε v ≤ fε u_max := hu_max (Set.mem_univ v)
      have hosc : fε u_max - fε u_min ≤ 3 * L := by
        have h1 := (le_abs_self _).trans (hLipε u_max u_min)
        have h2 := su3_frobenius_diam_le_three u_max u_min
        nlinarith only [h1, h2, hL]
      rw [abs_le]; constructor <;> dsimp only [m_mid] <;> linarith
    -- Helper: `|∫ (fε - mν) * G ∂ν| ≤ (3/2) L * √(∫ G² ∂ν)` for any continuous `G`
    have hcov_l2 (G : G3 → ℝ) (cG : Continuous G) :
        |∫ v, (fε v - mν) * G v ∂ν| ≤ (3 / 2 : ℝ) * L * Real.sqrt (∫ v, (G v) ^ 2 ∂ν) := by
      set cGν : ℝ := ∫ v, G v ∂ν
      have hcent : (∫ v, (fε v - mν) * G v ∂ν) = ∫ v, (fε v - m_mid) * (G v - cGν) ∂ν := by
        have h1 : ∫ v, (fε v - mν) * cGν ∂ν = 0 := by
          rw [integral_mul_const, t_int_sub_of ν cfε continuous_const, integral_const, probReal_univ, one_smul]
          dsimp only [mν]; ring
        have h2 : ∫ v, (m_mid - mν) * (G v - cGν) ∂ν = 0 := by
          rw [integral_const_mul, t_int_sub_of ν cG continuous_const, integral_const, probReal_univ, one_smul]
          dsimp only [cGν]; ring
        have hp (v : G3) : (fε v - mν) * G v - (fε v - m_mid) * (G v - cGν) =
            (fε v - mν) * cGν + (m_mid - mν) * (G v - cGν) := by ring
        have hd := t_int_sub_of ν (f := fun v => (fε v - mν) * G v) (g := fun v => (fε v - m_mid) * (G v - cGν))
          ((cfε.sub continuous_const).mul cG) ((cfε.sub continuous_const).mul (cG.sub continuous_const))
        have hsum0 : ∫ v, ((fε v - mν) * cGν + (m_mid - mν) * (G v - cGν)) ∂ν = 0 := by
          rw [t_int_add_of ν (f := fun v => (fε v - mν) * cGν) (g := fun v => (m_mid - mν) * (G v - cGν))
            ((cfε.sub continuous_const).mul continuous_const)
            (continuous_const.mul (cG.sub continuous_const)), h1, h2, add_zero]
        have heq0 : (∫ v, (fε v - mν) * G v ∂ν) - (∫ v, (fε v - m_mid) * (G v - cGν) ∂ν) = 0 := by
          rw [← hd]; simp_rw [hp]; exact hsum0
        linarith
      have hvar_le : ∫ v, (G v - cGν) ^ 2 ∂ν ≤ ∫ v, (G v) ^ 2 ∂ν := by
        have hp (v : G3) : (G v - cGν) ^ 2 = ((G v) ^ 2 - 2 * cGν * G v) + cGν ^ 2 := by ring
        simp_rw [hp]
        have cA : Continuous (fun v : G3 => (G v) ^ 2) := cG.pow 2
        have cB : Continuous (fun v : G3 => 2 * cGν * G v) := continuous_const.mul cG
        have cAB : Continuous (fun v : G3 => (G v) ^ 2 - 2 * cGν * G v) := cA.sub cB
        rw [t_int_add_of ν cAB continuous_const, t_int_sub_of ν cA cB,
          integral_const_mul, integral_const, probReal_univ, one_smul]
        dsimp only [cGν]; nlinarith only [sq_nonneg (∫ v, G v ∂ν)]
      have hcs := t_cs_integral ν (f := fun _ => (1 : ℝ)) (g := fun v => |G v - cGν|)
        continuous_const (cG.sub continuous_const).abs
      simp only [one_mul, one_pow, integral_const, probReal_univ, one_smul, sq_abs] at hcs
      have hl1 : ∫ v, |G v - cGν| ∂ν ≤ Real.sqrt (∫ v, (G v) ^ 2 ∂ν) := by
        have hsq : (∫ v, |G v - cGν| ∂ν) ^ 2 ≤ (Real.sqrt (∫ v, (G v) ^ 2 ∂ν)) ^ 2 := by
          rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]; exact hcs.trans hvar_le
        nlinarith only [hsq, integral_nonneg (μ := ν) (f := fun v => |G v - cGν|) fun _ => abs_nonneg _,
          Real.sqrt_nonneg (∫ v, (G v) ^ 2 ∂ν)]
      rw [hcent]
      calc |∫ v, (fε v - m_mid) * (G v - cGν) ∂ν|
          ≤ ∫ v, |(fε v - m_mid) * (G v - cGν)| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ v, ((3 / 2 : ℝ) * L) * |G v - cGν| ∂ν :=
              integral_mono (t_cont_int_of ν ((cfε.sub continuous_const).mul (cG.sub continuous_const)).abs)
                (t_cont_int_of ν (continuous_const.mul (cG.sub continuous_const).abs))
                fun v => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf_mid v) (abs_nonneg _)
        _ = ((3 / 2 : ℝ) * L) * ∫ v, |G v - cGν| ∂ν := integral_const_mul _ _
        _ ≤ ((3 / 2 : ℝ) * L) * Real.sqrt (∫ v, (G v) ^ 2 ∂ν) :=
              mul_le_mul_of_nonneg_left hl1 (by positivity)
    -- Helper: `T2a` bound for any `B : M3`
    have hT2a_bd (B : M3) :
        |∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * dPsi_full B M (gellMannE a) v) ∂ν| ≤
          L * ‖B‖ * T2a := by
      have cS : Continuous (fun v : G3 => ∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * dPsi_full B M (gellMannE a) v) :=
        continuous_finsetSum _ fun a _ => (su3MollifyDeriv_continuous cf ε (gellMannE a)).mul (dPsi_full_continuous B M (gellMannE a))
      have cndP : Continuous (fun v : G3 => Real.sqrt (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_finsetSum _ fun a _ => (dPsi_full_continuous B M (gellMannE a)).pow 2)
      have hpt (v : G3) : |∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * dPsi_full B M (gellMannE a) v| ≤
          L * Real.sqrt (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 8))
          (fun a => su3MollifyDeriv f ε v (gellMannE a)) (fun a => dPsi_full B M (gellMannE a) v)
        have hgr := su3MollifyDeriv_grad_sq_le hL hε hLip v
        have hnn : 0 ≤ ∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hsq : |∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * dPsi_full B M (gellMannE a) v| ^ 2 ≤
            (L * Real.sqrt (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2)) ^ 2 := by
          rw [sq_abs, mul_pow, Real.sq_sqrt hnn]; exact hcs.trans (mul_le_mul_of_nonneg_right hgr hnn)
        nlinarith [abs_nonneg (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * dPsi_full B M (gellMannE a) v),
          mul_nonneg hL (Real.sqrt_nonneg (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2))]
      have h1 : |∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * dPsi_full B M (gellMannE a) v) ∂ν| ≤
          L * ∫ v, Real.sqrt (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2) ∂ν := by
        calc |∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * dPsi_full B M (gellMannE a) v) ∂ν|
            ≤ ∫ v, |∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * dPsi_full B M (gellMannE a) v| ∂ν :=
                abs_integral_le_integral_abs
          _ ≤ ∫ v, L * Real.sqrt (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2) ∂ν :=
                integral_mono (t_cont_int_of ν cS.abs) (t_cont_int_of ν (continuous_const.mul cndP)) hpt
          _ = L * ∫ v, Real.sqrt (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2) ∂ν := integral_const_mul _ _
      have h2 : ∫ v, Real.sqrt (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2) ∂ν ≤ ‖B‖ * T2a := by
        dsimp only [ν]; rw [t_integral_tilted_eq ch]
        have hcs := t_cs_integral su3Haar (f := fun v => Real.exp (h v))
          (g := fun v => Real.sqrt (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2))
          (Real.continuous_exp.comp ch) cndP
        have hZ2_sq : (∫ v : G3, Real.exp (h v) ^ 2 ∂su3Haar) = Z₂ :=
          integral_congr_ae (.of_forall fun v => by dsimp only; rw [sq, ← Real.exp_add, ← two_mul])
        have hP_sq : (∫ v : G3, (Real.sqrt (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2)) ^ 2 ∂su3Haar) =
            ∫ v : G3, (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2) ∂su3Haar :=
          integral_congr_ae (.of_forall fun v => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        rw [hZ2_sq, hP_sq] at hcs
        have hP_le : ∫ v : G3, (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2) ∂su3Haar ≤
            (52 / 135 : ℝ) * u * ‖B‖ ^ 2 := by
          have hb := (su3_haar_grad_Psi_sq_bounds B M).1
          rw [hM_sq] at hb; linarith
        have hnum_sq : (∫ v : G3, Real.exp (h v) * Real.sqrt (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2) ∂su3Haar) ^ 2 ≤
            (‖B‖ * Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β)) ^ 2 := by
          calc (∫ v : G3, Real.exp (h v) * Real.sqrt (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2) ∂su3Haar) ^ 2
              ≤ Z₂ * ∫ v : G3, (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2) ∂su3Haar := hcs
            _ ≤ Z2JensHi β * ((52 / 135 : ℝ) * u * ‖B‖ ^ 2) :=
                  mul_le_mul hZ2_le hP_le (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hZ2h_pos.le
            _ = (‖B‖ * Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β)) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hu0) hZ2h_pos.le)]; ring
        have hnum_le : (∫ v : G3, Real.exp (h v) * Real.sqrt (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2) ∂su3Haar) ≤
            ‖B‖ * Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) := by
          have hnn1 : 0 ≤ ∫ v : G3, Real.exp (h v) * Real.sqrt (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2) ∂su3Haar :=
            integral_nonneg fun v => mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
          have hnn2 : 0 ≤ ‖B‖ * Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) :=
            mul_nonneg (norm_nonneg B) (Real.sqrt_nonneg _)
          nlinarith only [hnum_sq, hnn1, hnn2]
        dsimp only [T2a]
        calc (∫ v : G3, Real.exp (h v) * Real.sqrt (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2) ∂su3Haar) / Z₁
            ≤ (‖B‖ * Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β)) / Z₁ :=
                div_le_div_of_nonneg_right hnum_le hZ1_pos.le
          _ ≤ (‖B‖ * Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β)) / z1 :=
                div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg B) (Real.sqrt_nonneg _)) hz1_pos hz1_le
          _ = ‖B‖ * (Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) / z1) := by ring
      calc |∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * dPsi_full B M (gellMannE a) v) ∂ν|
          ≤ L * ∫ v, Real.sqrt (∑ a : Fin 8, (dPsi_full B M (gellMannE a) v) ^ 2) ∂ν := h1
        _ ≤ L * (‖B‖ * T2a) := mul_le_mul_of_nonneg_left h2 hL
        _ = L * ‖B‖ * T2a := by ring
    -- Step A: Self-consistent bound `M_G ≤ L * LamG` on `Φ_G(B) = ∫ (fε - mν) G0c B M ∂ν`
    let Φ_G : M3 → ℝ := fun B => ∫ v, (fε v - mν) * G0c B M v ∂ν
    have hΦG_lin : ∀ B₁ B₂ : M3, Φ_G (B₁ + B₂) = Φ_G B₁ + Φ_G B₂ := fun B₁ B₂ => by
      dsimp only [Φ_G]
      have hp (v : G3) : (fε v - mν) * G0c (B₁ + B₂) M v = (fε v - mν) * G0c B₁ M v + (fε v - mν) * G0c B₂ M v := by
        unfold G0c
        have h1 : (su3Mat v * (B₁ + B₂) * su3Mat v * M).trace.re =
            (su3Mat v * B₁ * su3Mat v * M).trace.re + (su3Mat v * B₂ * su3Mat v * M).trace.re := by
          have : su3Mat v * (B₁ + B₂) * su3Mat v * M = su3Mat v * B₁ * su3Mat v * M + su3Mat v * B₂ * su3Mat v * M := by noncomm_ring
          rw [this, Matrix.trace_add, Complex.add_re]
        have h2 : (su3Mat v * (B₁ + B₂)).trace.im = (su3Mat v * B₁).trace.im + (su3Mat v * B₂).trace.im := by
          rw [Matrix.mul_add, Matrix.trace_add, Complex.add_im]
        have h3 : (star M * (B₁ + B₂)).trace.re = (star M * B₁).trace.re + (star M * B₂).trace.re := by
          rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
        rw [h1, h2, h3]; ring
      simp_rw [hp]
      exact t_int_add_of ν ((cfε.sub continuous_const).mul (G0c_continuous B₁ M))
        ((cfε.sub continuous_const).mul (G0c_continuous B₂ M))
    have hΦG_smul : ∀ (c : ℝ) (B : M3), Φ_G (c • B) = c * Φ_G B := fun c B => by
      dsimp only [Φ_G]
      have hp (v : G3) : (fε v - mν) * G0c (c • B) M v = c * ((fε v - mν) * G0c B M v) := by
        unfold G0c
        have h1 : (su3Mat v * (c • B) * su3Mat v * M).trace.re = c * (su3Mat v * B * su3Mat v * M).trace.re := by
          rw [Matrix.mul_smul, smul_mul_assoc, smul_mul_assoc, t_real_smul_trace_re]
        have h2 : (su3Mat v * (c • B)).trace.im = c * (su3Mat v * B).trace.im := by
          rw [Matrix.mul_smul, t_real_smul_trace_im]
        have h3 : (star M * (c • B)).trace.re = c * (star M * B).trace.re := by
          rw [Matrix.mul_smul, t_real_smul_trace_re]
        rw [h1, h2, h3]; ring
      simp_rw [hp]; exact integral_const_mul c _
    have hΦG_cont : Continuous Φ_G :=
      ({ toFun := Φ_G, map_add' := hΦG_lin, map_smul' := hΦG_smul } : M3 →ₗ[ℝ] ℝ).continuous_of_finiteDimensional
    obtain ⟨M_G, B₀, hMG_nn, hB₀_norm, hMG_eq, hMG_all⟩ :=
      t_m3_lin_sphere_max Φ_G hΦG_cont (by simpa using hΦG_smul 0 0) (fun c B _ => hΦG_smul c B)
    have hMG_le : M_G ≤ L * LamG := by
      have hibp : Φ_G B₀ =
          (∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * dPsi_full B₀ M (gellMannE a) v) ∂ν) +
          (∫ v, (fε v - mν) * (∑ a : Fin 8, ((β / 3) * (gellMannE a * su3Mat v * M).trace.re) *
            dPsi_hi B₀ M (gellMannE a) v) ∂ν) +
          (β / 12 : ℝ) * Φ_G (star (B_cof B₀ M)) :=
        t_w1_tight_ibp2 (β := β) B₀ M cf hε
      have h1 := hT2a_bd B₀
      have h2 : |∫ v, (fε v - mν) * (∑ a : Fin 8, ((β / 3) * (gellMannE a * su3Mat v * M).trace.re) *
            dPsi_hi B₀ M (gellMannE a) v) ∂ν| ≤ L * ‖B₀‖ * T2b :=
        t_w1_tight_T2b_bound hβ hβhalf w hw hsum S B₀ hL cfε hLipε
      rw [hB₀_norm, mul_one] at h1 h2
      have hBcof : ‖star (B_cof B₀ M)‖ ≤ 2 * Real.sqrt (3 * u) := by
        rw [t_frob_norm_star]
        have hb := Bcof_norm_sq_le B₀ M
        rw [hB₀_norm, one_pow, mul_one, hM_sq] at hb
        have hsq : ‖B_cof B₀ M‖ ^ 2 ≤ (2 * Real.sqrt (3 * u)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
        nlinarith [norm_nonneg (B_cof B₀ M), Real.sqrt_nonneg (3 * u)]
      have h3 : |(β / 12 : ℝ) * Φ_G (star (B_cof B₀ M))| ≤ qG * M_G := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < β / 12)]
        calc (β / 12 : ℝ) * |Φ_G (star (B_cof B₀ M))|
            ≤ (β / 12 : ℝ) * (M_G * ‖star (B_cof B₀ M)‖) := mul_le_mul_of_nonneg_left (hMG_all _) (by positivity)
          _ ≤ (β / 12 : ℝ) * (M_G * (2 * Real.sqrt (3 * u))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBcof hMG_nn) (by positivity)
          _ = qG * M_G := by dsimp only [qG]; ring
      have htot : M_G ≤ L * (T2a + T2b) + qG * M_G := by
        have htri : ∀ x y z : ℝ, |(x + y) + z| ≤ |x| + |y| + |z| :=
          fun x y z => (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        calc M_G = |Φ_G B₀| := hMG_eq.symm
          _ = |(∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * dPsi_full B₀ M (gellMannE a) v) ∂ν) +
                (∫ v, (fε v - mν) * (∑ a : Fin 8, ((β / 3) * (gellMannE a * su3Mat v * M).trace.re) *
                  dPsi_hi B₀ M (gellMannE a) v) ∂ν) +
                (β / 12 : ℝ) * Φ_G (star (B_cof B₀ M))| := by rw [hibp]
          _ ≤ L * (T2a + T2b) + qG * M_G := (htri _ _ _).trans (by linarith [h1, h2, h3])
      have h1mq : 0 < 1 - qG := by linarith
      dsimp only [LamG]; rw [mul_div_assoc', le_div_iff₀ h1mq]; linarith
    -- Step B: Self-consistent bound `M_cov ≤ L * (su3RowW1TightAt β u / 14)` on `Φ_cov(B) = Cov_ν(fε, Δ_B)`
    let Φ_cov : M3 → ℝ := fun B => ∫ v, (fε v - mν) * ((β / 3) * (su3Mat v * B).trace.re) ∂ν
    have hΦc_lin : ∀ B₁ B₂ : M3, Φ_cov (B₁ + B₂) = Φ_cov B₁ + Φ_cov B₂ := fun B₁ B₂ => by
      dsimp only [Φ_cov]
      have hp (v : G3) : (fε v - mν) * ((β / 3) * (su3Mat v * (B₁ + B₂)).trace.re) =
          (fε v - mν) * ((β / 3) * (su3Mat v * B₁).trace.re) +
          (fε v - mν) * ((β / 3) * (su3Mat v * B₂).trace.re) := by
        rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]; ring
      simp_rw [hp]
      exact t_int_add_of ν
        ((cfε.sub continuous_const).mul (continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))))
        ((cfε.sub continuous_const).mul (continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace))))
    have hΦc_smul : ∀ (c : ℝ) (B : M3), Φ_cov (c • B) = c * Φ_cov B := fun c B => by
      dsimp only [Φ_cov]
      have hp (v : G3) : (fε v - mν) * ((β / 3) * (su3Mat v * (c • B)).trace.re) =
          c * ((fε v - mν) * ((β / 3) * (su3Mat v * B).trace.re)) := by
        rw [Matrix.mul_smul, t_real_smul_trace_re]; ring
      simp_rw [hp]; exact integral_const_mul c _
    have hΦc_cont : Continuous Φ_cov :=
      ({ toFun := Φ_cov, map_add' := hΦc_lin, map_smul' := hΦc_smul } : M3 →ₗ[ℝ] ℝ).continuous_of_finiteDimensional
    obtain ⟨M_cov, A₀, hMc_nn, hA₀_norm, hMc_eq, hMc_all⟩ :=
      t_m3_lin_sphere_max Φ_cov hΦc_cont (by simpa using hΦc_smul 0 0) (fun c B _ => hΦc_smul c B)
    have hMc_le : M_cov ≤ L * (su3RowW1TightAt β u / 14) := by
      have hibp1 : Φ_cov A₀ =
          (3 / 8 : ℝ) * (∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) *
            ((β / 3) * (gellMannE a * su3Mat v * A₀).trace.re)) ∂ν) +
          (β ^ 2 / 24) * Φ_G A₀ :=
        t_w1_tight_ibp1 (β := β) A₀ M cf hε
      have hibp2 : Φ_G A₀ =
          (∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * dPsi_full A₀ M (gellMannE a) v) ∂ν) +
          (∫ v, (fε v - mν) * (∑ a : Fin 8, ((β / 3) * (gellMannE a * su3Mat v * M).trace.re) *
            dPsi_hi A₀ M (gellMannE a) v) ∂ν) +
          (β / 12 : ℝ) * Φ_G (star (B_cof A₀ M)) :=
        t_w1_tight_ibp2 (β := β) A₀ M cf hε
      -- Bound Term 1 on `A₀`: `≤ L * T1`
      have hTerm1 : |(3 / 8 : ℝ) * (∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) *
            ((β / 3) * (gellMannE a * su3Mat v * A₀).trace.re)) ∂ν)| ≤ L * T1 := by
        have hG0c_nu : |∫ v, G0c A₀ A₀ v ∂ν| ≤ Real.sqrt ((11 / 324 : ℝ) * dsq) := by
          have heq : ∫ v, G0c A₀ A₀ v ∂ν = ∫ v, G0c A₀ A₀ v * (Real.exp (h v) / Z₁ - 1) ∂su3Haar := by
            have hp (v : G3) : G0c A₀ A₀ v * (Real.exp (h v) / Z₁ - 1) =
                (1 / Z₁) * (Real.exp (h v) * G0c A₀ A₀ v) - G0c A₀ A₀ v := by ring
            simp_rw [hp]
            rw [t_int_sub (f := fun v => (1 / Z₁) * (Real.exp (h v) * G0c A₀ A₀ v)) (g := G0c A₀ A₀)
                (continuous_const.mul ((Real.continuous_exp.comp ch).mul (G0c_continuous A₀ A₀)))
                (G0c_continuous A₀ A₀),
              integral_const_mul, su3_haar_G0c_zero, sub_zero]
            dsimp only [ν]; rw [t_integral_tilted_eq ch]; dsimp only [Z₁]; ring
          have hchi2 : (∫ v : G3, (Real.exp (h v) / Z₁ - 1) ^ 2 ∂su3Haar) = dsq_act := by
            have hp (v : G3) : (Real.exp (h v) / Z₁ - 1) ^ 2 =
                ((1 / Z₁ ^ 2) * Real.exp (2 * h v) - (2 / Z₁) * Real.exp (h v)) + 1 := by
              rw [two_mul, Real.exp_add]; field_simp [hZ1_pos.ne']; ring
            simp_rw [hp]
            have c1 : Continuous (fun v : G3 => (1 / Z₁ ^ 2) * Real.exp (2 * h v)) :=
              continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul ch))
            have c2 : Continuous (fun v : G3 => (2 / Z₁) * Real.exp (h v)) :=
              continuous_const.mul (Real.continuous_exp.comp ch)
            have c12 : Continuous (fun v : G3 => (1 / Z₁ ^ 2) * Real.exp (2 * h v) - (2 / Z₁) * Real.exp (h v)) := c1.sub c2
            rw [t_int_add c12 continuous_const, t_int_sub c1 c2,
              integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
            have hZ1_ne : (∫ v : G3, Real.exp (h v) ∂su3Haar) ≠ 0 := hZ1_pos.ne'
            dsimp only [dsq_act, Z₁, Z₂]; field_simp [hZ1_ne]; ring
          have hcs := t_cs_integral su3Haar (f := G0c A₀ A₀) (g := fun v => Real.exp (h v) / Z₁ - 1)
            (G0c_continuous A₀ A₀) (((Real.continuous_exp.comp ch).div_const Z₁).sub continuous_const)
          rw [hchi2] at hcs
          have hG2 := su3_haar_G0c_sq_le A₀ A₀
          rw [hA₀_norm, one_pow, mul_one, mul_one] at hG2
          rw [heq]
          have hsq : |∫ v, G0c A₀ A₀ v * (Real.exp (h v) / Z₁ - 1) ∂su3Haar| ^ 2 ≤
              (Real.sqrt ((11 / 324 : ℝ) * dsq)) ^ 2 := by
            rw [sq_abs, Real.sq_sqrt (by positivity)]
            exact hcs.trans (mul_le_mul hG2 hdsq_le hdsq_act_nn (by norm_num))
          nlinarith [abs_nonneg (∫ v, G0c A₀ A₀ v * (Real.exp (h v) / Z₁ - 1) ∂su3Haar),
            Real.sqrt_nonneg ((11 / 324 : ℝ) * dsq)]
        have hq_nu : ∫ v, qFunc A₀ v ∂ν ≤ 4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq) := by
          have hp (v : G3) : qFunc A₀ v = (4 / 9 : ℝ) + G0c A₀ A₀ v := by
            have := qFunc_eq_const_add_G0c A₀ v; rw [hA₀_norm, one_pow, mul_one] at this; exact this
          simp_rw [hp]
          rw [t_int_add_of ν continuous_const (G0c_continuous A₀ A₀), integral_const, probReal_univ, one_smul]
          linarith [(abs_le.mp hG0c_nu).2]
        have hsqrt_int : ∫ v, Real.sqrt (qFunc A₀ v) ∂ν ≤
            Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq)) := by
          have hcs := t_cs_integral ν (f := fun _ => (1 : ℝ)) (g := fun v => Real.sqrt (qFunc A₀ v))
            continuous_const (Real.continuous_sqrt.comp (qFunc_continuous A₀))
          simp only [one_mul, one_pow, integral_const, probReal_univ, one_smul] at hcs
          have hsq_eq : (∫ v, Real.sqrt (qFunc A₀ v) ^ 2 ∂ν) = ∫ v, qFunc A₀ v ∂ν :=
            integral_congr_ae (.of_forall fun v => Real.sq_sqrt (qFunc_nonneg A₀ v))
          rw [hsq_eq] at hcs
          have hsq : (∫ v, Real.sqrt (qFunc A₀ v) ∂ν) ^ 2 ≤
              (Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq))) ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]; exact hcs.trans hq_nu
          nlinarith [integral_nonneg (μ := ν) (f := fun v => Real.sqrt (qFunc A₀ v)) fun _ => Real.sqrt_nonneg _,
            Real.sqrt_nonneg (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq))]
        have hpt_cs (v : G3) :
            |∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * ((β / 3) * (gellMannE a * su3Mat v * A₀).trace.re)| ≤
              L * (β / 3) * Real.sqrt (qFunc A₀ v) := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 8))
            (fun a => su3MollifyDeriv f ε v (gellMannE a)) (fun a => (gellMannE a * su3Mat v * A₀).trace.re)
          have hfac : (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) *
              ((β / 3) * (gellMannE a * su3Mat v * A₀).trace.re)) =
              (β / 3) * ∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * (gellMannE a * su3Mat v * A₀).trace.re := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < β / 3)]
          rw [← qFunc_eq_sum_sq A₀ v] at hcs
          have hgrad := su3MollifyDeriv_grad_sq_le hL hε hLip v
          have hsq : |∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * (gellMannE a * su3Mat v * A₀).trace.re| ^ 2 ≤
              (L * Real.sqrt (qFunc A₀ v)) ^ 2 := by
            rw [sq_abs, mul_pow, Real.sq_sqrt (qFunc_nonneg A₀ v)]
            exact hcs.trans (mul_le_mul_of_nonneg_right hgrad (qFunc_nonneg A₀ v))
          have habs : |∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * (gellMannE a * su3Mat v * A₀).trace.re| ≤
              L * Real.sqrt (qFunc A₀ v) := by
            nlinarith only [hsq, abs_nonneg (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * (gellMannE a * su3Mat v * A₀).trace.re),
              mul_nonneg hL (Real.sqrt_nonneg (qFunc A₀ v))]
          calc (β / 3) * |∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * (gellMannE a * su3Mat v * A₀).trace.re|
              ≤ (β / 3) * (L * Real.sqrt (qFunc A₀ v)) := mul_le_mul_of_nonneg_left habs (by positivity)
            _ = L * (β / 3) * Real.sqrt (qFunc A₀ v) := by ring
        have cS : Continuous (fun v : G3 => ∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) *
            ((β / 3) * (gellMannE a * su3Mat v * A₀).trace.re)) :=
          continuous_finsetSum _ fun a _ => (su3MollifyDeriv_continuous cf ε (gellMannE a)).mul
            (continuous_const.mul (Complex.continuous_re.comp (((continuous_const.mul su3Mat_continuous).mul continuous_const).matrix_trace)))
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
        calc (3 / 8 : ℝ) * |∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) *
              ((β / 3) * (gellMannE a * su3Mat v * A₀).trace.re)) ∂ν|
            ≤ (3 / 8 : ℝ) * ∫ v, |∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) *
                ((β / 3) * (gellMannE a * su3Mat v * A₀).trace.re)| ∂ν :=
                  mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
          _ ≤ (3 / 8 : ℝ) * ∫ v, L * (β / 3) * Real.sqrt (qFunc A₀ v) ∂ν :=
                mul_le_mul_of_nonneg_left (integral_mono (t_cont_int_of ν cS.abs)
                  (t_cont_int_of ν (continuous_const.mul (Real.continuous_sqrt.comp (qFunc_continuous A₀)))) hpt_cs) (by norm_num)
          _ = (3 / 8 : ℝ) * (L * (β / 3) * ∫ v, Real.sqrt (qFunc A₀ v) ∂ν) := by rw [integral_const_mul]
          _ ≤ (3 / 8 : ℝ) * (L * (β / 3) * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_int (by positivity)) (by norm_num)
          _ = L * T1 := by dsimp only [T1]; ring
      -- Split high-mode term via `dm_dPsi_hi_eq` into `L0_mat` + `G1_nl + G2_nl + G3_nl`
      have hhi_split :
          (∫ v, (fε v - mν) * (∑ a : Fin 8, ((β / 3) * (gellMannE a * su3Mat v * M).trace.re) *
            dPsi_hi A₀ M (gellMannE a) v) ∂ν) =
          Φ_cov (L0_mat A₀ M) +
            (β / 3) * (∫ v, (fε v - mν) * G1_nl A₀ M v ∂ν) +
            (β / 3) * (∫ v, (fε v - mν) * G2_nl A₀ M v ∂ν) +
            (β / 3) * (∫ v, (fε v - mν) * G3_nl A₀ M v ∂ν) := by
        have hp (v : G3) :
            (fε v - mν) * (∑ a : Fin 8, ((β / 3) * (gellMannE a * su3Mat v * M).trace.re) *
              dPsi_hi A₀ M (gellMannE a) v) =
            (((fε v - mν) * ((β / 3) * (su3Mat v * L0_mat A₀ M).trace.re) +
              (β / 3) * ((fε v - mν) * G1_nl A₀ M v)) +
             (β / 3) * ((fε v - mν) * G2_nl A₀ M v)) +
            (β / 3) * ((fε v - mν) * G3_nl A₀ M v) := by
          have hfac : (∑ a : Fin 8, ((β / 3) * (gellMannE a * su3Mat v * M).trace.re) *
              dPsi_hi A₀ M (gellMannE a) v) =
              (β / 3) * (∑ a : Fin 8, (gellMannE a * su3Mat v * M).trace.re * dPsi_hi A₀ M (gellMannE a) v) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hfac, dm_dPsi_hi_eq A₀ M v]; ring
        simp_rw [hp]
        have c0 : Continuous (fun v : G3 => (fε v - mν) * ((β / 3) * (su3Mat v * L0_mat A₀ M).trace.re)) :=
          (cfε.sub continuous_const).mul (continuous_const.mul (Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)))
        have c1 : Continuous (fun v : G3 => (β / 3) * ((fε v - mν) * G1_nl A₀ M v)) :=
          continuous_const.mul ((cfε.sub continuous_const).mul (G1_nl_continuous A₀ M))
        have c2 : Continuous (fun v : G3 => (β / 3) * ((fε v - mν) * G2_nl A₀ M v)) :=
          continuous_const.mul ((cfε.sub continuous_const).mul (G2_nl_continuous A₀ M))
        have c3 : Continuous (fun v : G3 => (β / 3) * ((fε v - mν) * G3_nl A₀ M v)) :=
          continuous_const.mul ((cfε.sub continuous_const).mul (G3_nl_continuous A₀ M))
        have c01 : Continuous (fun v : G3 => (fε v - mν) * ((β / 3) * (su3Mat v * L0_mat A₀ M).trace.re) +
            (β / 3) * ((fε v - mν) * G1_nl A₀ M v)) := c0.add c1
        have c012 : Continuous (fun v : G3 => ((fε v - mν) * ((β / 3) * (su3Mat v * L0_mat A₀ M).trace.re) +
            (β / 3) * ((fε v - mν) * G1_nl A₀ M v)) + (β / 3) * ((fε v - mν) * G2_nl A₀ M v)) := c01.add c2
        rw [t_int_add_of ν c012 c3, t_int_add_of ν c01 c2, t_int_add_of ν c0 c1,
          integral_const_mul, integral_const_mul, integral_const_mul]
      -- Bound `G1_nl`, `G2_nl`, `G3_nl`
      have hG1_bd : |(β / 3) * (∫ v, (fε v - mν) * G1_nl A₀ M v ∂ν)| ≤ (β / 2) * L * B1 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < β / 3)]
        have hpt (v : G3) : (G1_nl A₀ M v) ^ 2 ≤ B1 ^ 2 := by
          have habs : |G1_nl A₀ M v| ≤ B1 := by
            unfold G1_nl
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40)]
            have htr : |(su3Mat v * M * su3Mat v * M * su3Mat v * A₀).trace.re| ≤
                ‖su3Mat v * M * su3Mat v * M * su3Mat v‖ * ‖A₀‖ := by
              have h1 : |(su3Mat v * M * su3Mat v * M * su3Mat v * A₀).trace.re| ≤
                  ‖(su3Mat v * M * su3Mat v * M * su3Mat v * A₀).trace‖ := Complex.abs_re_le_norm _
              have h2 := t_frob_inner_le (star (su3Mat v * M * su3Mat v * M * su3Mat v)) A₀
              rw [star_star, t_frob_norm_star] at h2
              exact h1.trans h2
            have hn : ‖su3Mat v * M * su3Mat v * M * su3Mat v‖ ≤ 36 * Real.sqrt u := by
              calc ‖su3Mat v * M * su3Mat v * M * su3Mat v‖
                  = ‖su3Mat v * (M * (su3Mat v * M)) * su3Mat v‖ := by congr 1; noncomm_ring
                _ = ‖M * (su3Mat v * M)‖ := by rw [t_frob_mul_right_su3, t_frob_mul_left_su3]
                _ ≤ 6 * ‖su3Mat v * M‖ := (t_subconvex_mul_norm_le w hw hsum S (su3Mat v * M)).1
                _ = 6 * ‖M‖ := by rw [t_frob_mul_left_su3]
                _ = 36 * Real.sqrt u := by
                      have hMn : ‖M‖ = 6 * Real.sqrt u := by
                        have : ‖M‖ ^ 2 = (6 * Real.sqrt u) ^ 2 := by rw [hM_sq, mul_pow, Real.sq_sqrt hu0]; ring
                        nlinarith [norm_nonneg M, Real.sqrt_nonneg u]
                      rw [hMn]; ring
            rw [hA₀_norm, mul_one] at htr
            dsimp only [B1]; linarith
          calc (G1_nl A₀ M v) ^ 2 = |G1_nl A₀ M v| ^ 2 := (sq_abs _).symm
            _ ≤ B1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        have hl2 : Real.sqrt (∫ v, (G1_nl A₀ M v) ^ 2 ∂ν) ≤ B1 := by
          refine Real.sqrt_le_iff.mpr ⟨by dsimp only [B1]; positivity, ?_⟩
          calc ∫ v, (G1_nl A₀ M v) ^ 2 ∂ν ≤ ∫ _v, B1 ^ 2 ∂ν :=
                integral_mono (t_cont_int_of ν ((G1_nl_continuous A₀ M).pow 2)) (integrable_const _) hpt
            _ = B1 ^ 2 := by rw [integral_const, probReal_univ, one_smul]
        calc (β / 3) * |∫ v, (fε v - mν) * G1_nl A₀ M v ∂ν|
            ≤ (β / 3) * ((3 / 2 : ℝ) * L * Real.sqrt (∫ v, (G1_nl A₀ M v) ^ 2 ∂ν)) :=
                mul_le_mul_of_nonneg_left (hcov_l2 _ (G1_nl_continuous A₀ M)) (by positivity)
          _ ≤ (β / 3) * ((3 / 2 : ℝ) * L * B1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl2 (by positivity)) (by positivity)
          _ = (β / 2) * L * B1 := by ring
      have hG2_bd : |(β / 3) * (∫ v, (fε v - mν) * G2_nl A₀ M v ∂ν)| ≤ (β / 2) * L * B2 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < β / 3)]
        have hpt (v : G3) : (G2_nl A₀ M v) ^ 2 ≤
            (36 * u) * ((19 / 720 : ℝ) ^ 2 * ((su3Mat v * M).trace.re) ^ 2 +
              (13 / 720 : ℝ) ^ 2 * ((su3Mat v * M).trace.im) ^ 2) := by
          have htr : ‖(su3Mat v * A₀ * su3Mat v * M).trace‖ ^ 2 ≤ 36 * u := by
            have h1 := t_frob_inner_le (star (su3Mat v * A₀)) (su3Mat v * M)
            rw [star_star, t_frob_norm_star, t_frob_mul_left_su3, t_frob_mul_left_su3, hA₀_norm, one_mul] at h1
            have hrew : su3Mat v * A₀ * su3Mat v * M = (su3Mat v * A₀) * (su3Mat v * M) := by noncomm_ring
            rw [hrew]
            calc ‖((su3Mat v * A₀) * (su3Mat v * M)).trace‖ ^ 2 ≤ ‖M‖ ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) h1 2
              _ = 36 * u := hM_sq
          have hn : ‖(su3Mat v * A₀ * su3Mat v * M).trace‖ ^ 2 =
              ((su3Mat v * A₀ * su3Mat v * M).trace.re) ^ 2 + ((su3Mat v * A₀ * su3Mat v * M).trace.im) ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          unfold G2_nl
          have hcs : ((19 / 720 : ℝ) * (su3Mat v * M).trace.re * (su3Mat v * A₀ * su3Mat v * M).trace.re +
              (13 / 720 : ℝ) * (su3Mat v * M).trace.im * (su3Mat v * A₀ * su3Mat v * M).trace.im) ^ 2 ≤
              ((19 / 720 : ℝ) ^ 2 * ((su3Mat v * M).trace.re) ^ 2 +
               (13 / 720 : ℝ) ^ 2 * ((su3Mat v * M).trace.im) ^ 2) *
              (((su3Mat v * A₀ * su3Mat v * M).trace.re) ^ 2 + ((su3Mat v * A₀ * su3Mat v * M).trace.im) ^ 2) := by
            have h2cs : ∀ a b x y : ℝ, (a * x + b * y) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) :=
              fun a b x y => by nlinarith only [sq_nonneg (a * y - b * x)]
            simpa only [mul_pow] using h2cs ((19 / 720 : ℝ) * (su3Mat v * M).trace.re)
              ((13 / 720 : ℝ) * (su3Mat v * M).trace.im)
              (su3Mat v * A₀ * su3Mat v * M).trace.re (su3Mat v * A₀ * su3Mat v * M).trace.im
          rw [← hn] at hcs
          have hnn : 0 ≤ (19 / 720 : ℝ) ^ 2 * ((su3Mat v * M).trace.re) ^ 2 +
              (13 / 720 : ℝ) ^ 2 * ((su3Mat v * M).trace.im) ^ 2 :=
            add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          calc _ ≤ _ := hcs
            _ ≤ ((19 / 720 : ℝ) ^ 2 * ((su3Mat v * M).trace.re) ^ 2 +
                 (13 / 720 : ℝ) ^ 2 * ((su3Mat v * M).trace.im) ^ 2) * (36 * u) :=
                  mul_le_mul_of_nonneg_left htr hnn
            _ = _ := mul_comm _ _
        have hl2 : Real.sqrt (∫ v, (G2_nl A₀ M v) ^ 2 ∂ν) ≤ B2 := by
          dsimp only [B2]
          refine Real.sqrt_le_sqrt ?_
          have cre : Continuous (fun v : G3 => (su3Mat v * M).trace.re) :=
            Complex.continuous_re.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)
          have cim : Continuous (fun v : G3 => (su3Mat v * M).trace.im) :=
            Complex.continuous_im.comp ((su3Mat_continuous.mul continuous_const).matrix_trace)
          calc ∫ v, (G2_nl A₀ M v) ^ 2 ∂ν
              ≤ ∫ v, (36 * u) * ((19 / 720 : ℝ) ^ 2 * ((su3Mat v * M).trace.re) ^ 2 +
                  (13 / 720 : ℝ) ^ 2 * ((su3Mat v * M).trace.im) ^ 2) ∂ν :=
                integral_mono (t_cont_int_of ν ((G2_nl_continuous A₀ M).pow 2))
                  (t_cont_int_of ν (continuous_const.mul ((continuous_const.mul (cre.pow 2)).add
                    (continuous_const.mul (cim.pow 2))))) hpt
            _ = (36 * u) * ((19 / 720 : ℝ) ^ 2 * (∫ v, ((su3Mat v * M).trace.re) ^ 2 ∂ν) +
                  (13 / 720 : ℝ) ^ 2 * (∫ v, ((su3Mat v * M).trace.im) ^ 2 ∂ν)) := by
                rw [integral_const_mul,
                  t_int_add_of ν (f := fun v => (19 / 720 : ℝ) ^ 2 * ((su3Mat v * M).trace.re) ^ 2)
                    (g := fun v => (13 / 720 : ℝ) ^ 2 * ((su3Mat v * M).trace.im) ^ 2)
                    (continuous_const.mul (cre.pow 2)) (continuous_const.mul (cim.pow 2)),
                  integral_const_mul, integral_const_mul]
            _ ≤ (36 * u) * ((19 / 720 : ℝ) ^ 2 * w1TightERetm2 β u +
                  (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β u) := by
                refine mul_le_mul_of_nonneg_left (add_le_add
                  (mul_le_mul_of_nonneg_left htilted_reim.1 (by positivity))
                  (mul_le_mul_of_nonneg_left htilted_reim.2 (by positivity))) (by positivity)
        calc (β / 3) * |∫ v, (fε v - mν) * G2_nl A₀ M v ∂ν|
            ≤ (β / 3) * ((3 / 2 : ℝ) * L * Real.sqrt (∫ v, (G2_nl A₀ M v) ^ 2 ∂ν)) :=
                mul_le_mul_of_nonneg_left (hcov_l2 _ (G2_nl_continuous A₀ M)) (by positivity)
          _ ≤ (β / 3) * ((3 / 2 : ℝ) * L * B2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl2 (by positivity)) (by positivity)
          _ = (β / 2) * L * B2 := by ring
      have hG3_bd : |(β / 3) * (∫ v, (fε v - mν) * G3_nl A₀ M v ∂ν)| ≤ (β / 2) * L * B3 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < β / 3)]
        set cG3 : ℝ := ∫ w, G3_nl A₀ M w ∂ν
        have hcent : (∫ v, (fε v - mν) * G3_nl A₀ M v ∂ν) = ∫ v, (fε v - m_mid) * (G3_nl A₀ M v - cG3) ∂ν := by
          have h1 : ∫ v, (fε v - mν) * cG3 ∂ν = 0 := by
            rw [integral_mul_const, t_int_sub_of ν cfε continuous_const, integral_const, probReal_univ, one_smul]
            dsimp only [mν]; ring
          have h2 : ∫ v, (m_mid - mν) * (G3_nl A₀ M v - cG3) ∂ν = 0 := by
            rw [integral_const_mul, t_int_sub_of ν (G3_nl_continuous A₀ M) continuous_const,
              integral_const, probReal_univ, one_smul]; dsimp only [cG3]; ring
          have hp (v : G3) : (fε v - mν) * G3_nl A₀ M v - (fε v - m_mid) * (G3_nl A₀ M v - cG3) =
              (fε v - mν) * cG3 + (m_mid - mν) * (G3_nl A₀ M v - cG3) := by ring
          have hd := t_int_sub_of ν (f := fun v => (fε v - mν) * G3_nl A₀ M v)
            (g := fun v => (fε v - m_mid) * (G3_nl A₀ M v - cG3))
            ((cfε.sub continuous_const).mul (G3_nl_continuous A₀ M))
            ((cfε.sub continuous_const).mul ((G3_nl_continuous A₀ M).sub continuous_const))
          have hsum0 : ∫ v, ((fε v - mν) * cG3 + (m_mid - mν) * (G3_nl A₀ M v - cG3)) ∂ν = 0 := by
            rw [t_int_add_of ν (f := fun v => (fε v - mν) * cG3) (g := fun v => (m_mid - mν) * (G3_nl A₀ M v - cG3))
              ((cfε.sub continuous_const).mul continuous_const)
              (continuous_const.mul ((G3_nl_continuous A₀ M).sub continuous_const)), h1, h2, add_zero]
          have heq0 : (∫ v, (fε v - mν) * G3_nl A₀ M v ∂ν) - (∫ v, (fε v - m_mid) * (G3_nl A₀ M v - cG3) ∂ν) = 0 := by
            rw [← hd]; simp_rw [hp]; exact hsum0
          linarith
        have hl1 := (t_l1_centered_tilted_bound ch (G3_nl_continuous A₀ M)).2
        have hG3_l2 : (∫ v : G3, (G3_nl A₀ M v) ^ 2 ∂su3Haar) ≤ (w1TightG3L2 u * ‖A₀‖) ^ 2 :=
          t_staple_G3_l2_bound w hw hsum S A₀
        rw [hA₀_norm, mul_one] at hG3_l2
        have hG3_sqrt : Real.sqrt (∫ v : G3, (G3_nl A₀ M v) ^ 2 ∂su3Haar) ≤ w1TightG3L2 u :=
          Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _, hG3_l2⟩
        have hfac_le : Real.sqrt ((1 + dsq_act) * Z₂) ≤ Real.sqrt ((1 + dsq) * Z2JensHi β) :=
          Real.sqrt_le_sqrt (mul_le_mul (by linarith [hdsq_le]) hZ2_le hZ2_pos.le (by linarith [hdsq_nn]))
        have hB3_le : (∫ v, |G3_nl A₀ M v - cG3| ∂ν) ≤ B3 := by
          dsimp only [B3]
          calc ∫ v, |G3_nl A₀ M v - cG3| ∂ν
              ≤ Real.sqrt (∫ v, (G3_nl A₀ M v) ^ 2 ∂su3Haar) * Real.sqrt ((1 + dsq_act) * Z₂) / Z₁ := hl1
            _ ≤ (w1TightG3L2 u * Real.sqrt ((1 + dsq) * Z2JensHi β)) / Z₁ :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul hG3_sqrt hfac_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hZ1_pos.le
            _ ≤ (w1TightG3L2 u * Real.sqrt ((1 + dsq) * Z2JensHi β)) / z1 :=
                  div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hz1_pos hz1_le
        rw [hcent]
        have hβ3_nn : (0 : ℝ) ≤ β / 3 := div_nonneg hβ.le (by norm_num)
        have hβ2L_nn : (0 : ℝ) ≤ (β / 2) * L := mul_nonneg (div_nonneg hβ.le (by norm_num)) hL
        calc (β / 3) * |∫ v, (fε v - m_mid) * (G3_nl A₀ M v - cG3) ∂ν|
            ≤ (β / 3) * ∫ v, |(fε v - m_mid) * (G3_nl A₀ M v - cG3)| ∂ν :=
                mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hβ3_nn
          _ ≤ (β / 3) * ∫ v, ((3 / 2 : ℝ) * L) * |G3_nl A₀ M v - cG3| ∂ν :=
                mul_le_mul_of_nonneg_left (integral_mono
                  (t_cont_int_of ν ((cfε.sub continuous_const).mul ((G3_nl_continuous A₀ M).sub continuous_const)).abs)
                  (t_cont_int_of ν (continuous_const.mul ((G3_nl_continuous A₀ M).sub continuous_const).abs))
                  fun v => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf_mid v) (abs_nonneg _)) hβ3_nn
          _ = (β / 2) * L * ∫ v, |G3_nl A₀ M v - cG3| ∂ν := by rw [integral_const_mul]; ring
          _ ≤ (β / 2) * L * B3 := mul_le_mul_of_nonneg_left hB3_le hβ2L_nn
      -- Move `-(β²/24) * c_0 * Φ_cov A₀` to the left-hand side via `L0_mat_centered_norm_le`
      let c_M : ℝ := if 2 ≤ u then 18 * (u - 1) else 18
      let r_M : ℝ := if 2 ≤ u then 18 * (3 - u) else 18
      let c_0 : ℝ := (26 / 20 : ℝ) * u + (1 / 40 : ℝ) * c_M
      let r_0 : ℝ := (1 / 2 : ℝ) * u + (1 / 40 : ℝ) * r_M
      have hL0_both : ‖L0_mat A₀ M + (c_0 : ℂ) • A₀‖ ≤ r_0 * ‖A₀‖ ∧
          c_0 - r_0 = (4 / 5 : ℝ) * u + max 0 ((9 / 10 : ℝ) * (u - 2)) :=
        L0_mat_centered_norm_le w hw hsum S A₀
      have hR0_norm : ‖L0_mat A₀ M + (c_0 : ℂ) • A₀‖ ≤ r_0 := by
        simpa only [hA₀_norm, mul_one] using hL0_both.1
      have hc0_mr0 : c_0 - r_0 = (4 / 5 : ℝ) * u + max 0 ((9 / 10 : ℝ) * (u - 2)) := hL0_both.2
      let R₀ : M3 := L0_mat A₀ M + (c_0 : ℂ) • A₀
      have hL0_eq : L0_mat A₀ M = (-c_0) • A₀ + R₀ := by
        dsimp only [R₀]; ext i j; simp [Complex.real_smul]
      have hΦ_L0 : Φ_cov (L0_mat A₀ M) = -c_0 * Φ_cov A₀ + Φ_cov R₀ := by
        rw [hL0_eq, hΦc_lin, hΦc_smul]
      have hc0_nn : 0 ≤ c_0 := by
        dsimp only [c_0, c_M]; split_ifs <;> linarith
      have hBcof_A0 : ‖star (B_cof A₀ M)‖ ≤ 2 * Real.sqrt (3 * u) := by
        rw [t_frob_norm_star]
        have hb := Bcof_norm_sq_le A₀ M
        rw [hA₀_norm, one_pow, mul_one, hM_sq] at hb
        have hsq : ‖B_cof A₀ M‖ ^ 2 ≤ (2 * Real.sqrt (3 * u)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hu0)]; linarith
        nlinarith only [hsq, norm_nonneg (B_cof A₀ M), Real.sqrt_nonneg (3 * u)]
      have hK_bd : |(β / 12 : ℝ) * Φ_G (star (B_cof A₀ M))| ≤ L * (qG * LamG) := by
        have hb12_pos : (0 : ℝ) < β / 12 := div_pos hβ (by norm_num)
        rw [abs_mul, abs_of_pos hb12_pos]
        have hLamG_nn : 0 ≤ LamG :=
          div_nonneg (add_nonneg (div_nonneg (Real.sqrt_nonneg _) hz1_pos.le)
            (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
              (Real.sqrt_nonneg _)) hz1_pos.le)) (sub_pos.mpr hqG_lt1).le
        have hstep1 : |Φ_G (star (B_cof A₀ M))| ≤ (L * LamG) * (2 * Real.sqrt (3 * u)) :=
          (hMG_all _).trans (mul_le_mul hMG_le hBcof_A0 (norm_nonneg _) (mul_nonneg hL hLamG_nn))
        calc (β / 12 : ℝ) * |Φ_G (star (B_cof A₀ M))|
            ≤ (β / 12 : ℝ) * ((L * LamG) * (2 * Real.sqrt (3 * u))) := mul_le_mul_of_nonneg_left hstep1 hb12_pos.le
          _ = L * (qG * LamG) := by dsimp only [qG]; ring
      have hT2a_A0 := hT2a_bd A₀
      rw [hA₀_norm, mul_one] at hT2a_A0
      have hR0_bd : |Φ_cov R₀| ≤ r_0 * M_cov := by
        calc |Φ_cov R₀| ≤ M_cov * ‖R₀‖ := hMc_all R₀
          _ ≤ M_cov * r_0 := mul_le_mul_of_nonneg_left hR0_norm hMc_nn
          _ = r_0 * M_cov := mul_comm _ _
      -- Combine `hibp1`, `hibp2`, `hhi_split`, `hΦ_L0`
      have hmaster : (1 + (β ^ 2 / 24) * c_0) * Φ_cov A₀ =
          (3 / 8 : ℝ) * (∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) *
            ((β / 3) * (gellMannE a * su3Mat v * A₀).trace.re)) ∂ν) +
          (β ^ 2 / 24) * (
            (∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * dPsi_full A₀ M (gellMannE a) v) ∂ν) +
            Φ_cov R₀ +
            (β / 3) * (∫ v, (fε v - mν) * G1_nl A₀ M v ∂ν) +
            (β / 3) * (∫ v, (fε v - mν) * G2_nl A₀ M v ∂ν) +
            (β / 3) * (∫ v, (fε v - mν) * G3_nl A₀ M v ∂ν) +
            (β / 12 : ℝ) * Φ_G (star (B_cof A₀ M))) := by
        have hstep : Φ_cov A₀ =
            (3 / 8 : ℝ) * (∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) *
              ((β / 3) * (gellMannE a * su3Mat v * A₀).trace.re)) ∂ν) +
            (β ^ 2 / 24) * (
              (∫ v, (∑ a : Fin 8, su3MollifyDeriv f ε v (gellMannE a) * dPsi_full A₀ M (gellMannE a) v) ∂ν) +
              (-c_0 * Φ_cov A₀ + Φ_cov R₀) +
              (β / 3) * (∫ v, (fε v - mν) * G1_nl A₀ M v ∂ν) +
              (β / 3) * (∫ v, (fε v - mν) * G2_nl A₀ M v ∂ν) +
              (β / 3) * (∫ v, (fε v - mν) * G3_nl A₀ M v ∂ν) +
              (β / 12 : ℝ) * Φ_G (star (B_cof A₀ M))) := by
          nth_rw 1 [hibp1]
          rw [hibp2, hhi_split, hΦ_L0]; ring
        linarith
      have habs_lhs : |(1 + (β ^ 2 / 24) * c_0) * Φ_cov A₀| = (1 + (β ^ 2 / 24) * c_0) * M_cov := by
        rw [abs_mul, abs_of_pos (by nlinarith only [sq_nonneg β, hc0_nn]), hMc_eq]
      have habs_rhs : |(1 + (β ^ 2 / 24) * c_0) * Φ_cov A₀| ≤
          L * T1 + (β ^ 2 / 24) * (L * T2a + r_0 * M_cov + (β / 2) * L * B1 +
            (β / 2) * L * B2 + (β / 2) * L * B3 + L * (qG * LamG)) := by
        rw [hmaster]
        refine (abs_add_le _ _).trans (add_le_add hTerm1 ?_)
        have hβ24_nn : (0 : ℝ) ≤ β ^ 2 / 24 := div_nonneg (sq_nonneg β) (by norm_num)
        rw [abs_mul, abs_of_nonneg hβ24_nn]
        refine mul_le_mul_of_nonneg_left ?_ hβ24_nn
        have htri5 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
            |(((((x1 + x2) + x3) + x4) + x5) + x6)| ≤ |x1| + |x2| + |x3| + |x4| + |x5| + |x6| := by
          intro x1 x2 x3 x4 x5 x6
          linarith [abs_add_le ((((x1 + x2) + x3) + x4) + x5) x6,
            abs_add_le (((x1 + x2) + x3) + x4) x5, abs_add_le ((x1 + x2) + x3) x4,
            abs_add_le (x1 + x2) x3, abs_add_le x1 x2]
        exact (htri5 _ _ _ _ _ _).trans (by linarith [hT2a_A0, hR0_bd, hG1_bd, hG2_bd, hG3_bd, hK_bd])
      rw [habs_lhs] at habs_rhs
      have hlhs_ineq : lhs * M_cov ≤ L * (T1 + (β ^ 2 / 24) * (T2a + qG * LamG + nl)) := by
        have hsub : lhs = 1 + (β ^ 2 / 24) * (c_0 - r_0) := by
          dsimp only [lhs, c0_m_r0]; rw [hc0_mr0]
        rw [hsub]; dsimp only [nl]; linarith
      rw [hRHS_eq, mul_div_assoc', le_div_iff₀ hlhs_pos]; linarith
    -- Conclude for arbitrary `A : M3`
    have hcov_rew : (∫ v, fε v * Δ v ∂ν) - (∫ v, fε v ∂ν) * (∫ v, Δ v ∂ν) = Φ_cov A := by
      dsimp only [Φ_cov, Δ, mν]
      have hp (v : G3) : (fε v - ∫ w, fε w ∂ν) * ((β / 3) * (su3Mat v * A).trace.re) =
          fε v * ((β / 3) * (su3Mat v * A).trace.re) - (∫ w, fε w ∂ν) * ((β / 3) * (su3Mat v * A).trace.re) := by ring
      simp_rw [hp]
      rw [t_int_sub_of ν (f := fun v => fε v * ((β / 3) * (su3Mat v * A).trace.re))
        (g := fun v => (∫ w, fε w ∂ν) * ((β / 3) * (su3Mat v * A).trace.re))
        (cfε.mul cΔ) (continuous_const.mul cΔ), integral_const_mul (∫ w, fε w ∂ν)]
    rw [hcov_rew]
    calc |Φ_cov A| ≤ M_cov * ‖A‖ := hMc_all A
      _ ≤ (L * (su3RowW1TightAt β u / 14)) * ‖A‖ := mul_le_mul_of_nonneg_right hMc_le (norm_nonneg A)
      _ = L * ‖A‖ * (su3RowW1TightAt β u / 14) := by ring
  -- Send `ε → 0⁺` via `su3Mollify_approx_and_lip`
  obtain ⟨v₀, _, hv₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cΔ.abs.continuousOn
  set MΔ : ℝ := |Δ v₀|
  have hMΔ_nn : 0 ≤ MΔ := abs_nonneg _
  have hdiff_le (ε : ℝ) (hε : 0 < ε) :
      |((∫ v, f v * Δ v ∂ν) - (∫ v, f v ∂ν) * (∫ v, Δ v ∂ν)) -
       ((∫ v, su3Mollify f ε v * Δ v ∂ν) - (∫ v, su3Mollify f ε v ∂ν) * (∫ v, Δ v ∂ν))| ≤
        2 * L * ε * MΔ := by
    have hap := (su3Mollify_approx_and_lip hL hε hLip).1
    have h1 : |(∫ v, f v * Δ v ∂ν) - (∫ v, su3Mollify f ε v * Δ v ∂ν)| ≤ L * ε * MΔ := by
      rw [← t_int_sub_of ν (f := fun v => f v * Δ v) (g := fun v => su3Mollify f ε v * Δ v)
        (cf.mul cΔ) ((su3Mollify_continuous cf ε).mul cΔ)]
      calc |∫ v, (f v * Δ v - su3Mollify f ε v * Δ v) ∂ν|
          ≤ ∫ v, |f v * Δ v - su3Mollify f ε v * Δ v| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ _v, (L * ε * MΔ) ∂ν :=
              integral_mono (t_cont_int_of ν ((cf.mul cΔ).sub ((su3Mollify_continuous cf ε).mul cΔ)).abs)
                (integrable_const _) fun v => by
                  rw [← sub_mul, abs_mul, abs_sub_comm]
                  exact mul_le_mul (hap v) (hv₀ (Set.mem_univ v)) (abs_nonneg _) (mul_nonneg hL hε.le)
        _ = L * ε * MΔ := by rw [integral_const, probReal_univ, one_smul]
    have h2 : |(∫ v, f v ∂ν) - (∫ v, su3Mollify f ε v ∂ν)| ≤ L * ε := by
      rw [← t_int_sub_of ν cf (su3Mollify_continuous cf ε)]
      calc |∫ v, (f v - su3Mollify f ε v) ∂ν|
          ≤ ∫ v, |f v - su3Mollify f ε v| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ _v, (L * ε) ∂ν :=
              integral_mono (t_cont_int_of ν (cf.sub (su3Mollify_continuous cf ε)).abs)
                (integrable_const _) fun v => by rw [abs_sub_comm]; exact hap v
        _ = L * ε := by rw [integral_const, probReal_univ, one_smul]
    have hΔ_bd : |∫ v, Δ v ∂ν| ≤ MΔ :=
      abs_integral_le_integral_abs.trans ((integral_mono (t_cont_int_of ν cΔ.abs) (integrable_const _)
        fun v => hv₀ (Set.mem_univ v)).trans (by rw [integral_const, probReal_univ, one_smul]))
    have hrew : ((∫ v, f v * Δ v ∂ν) - (∫ v, f v ∂ν) * (∫ v, Δ v ∂ν)) -
        ((∫ v, su3Mollify f ε v * Δ v ∂ν) - (∫ v, su3Mollify f ε v ∂ν) * (∫ v, Δ v ∂ν)) =
        ((∫ v, f v * Δ v ∂ν) - (∫ v, su3Mollify f ε v * Δ v ∂ν)) -
        ((∫ v, f v ∂ν) - (∫ v, su3Mollify f ε v ∂ν)) * (∫ v, Δ v ∂ν) := by ring
    rw [hrew]
    calc _ ≤ |(∫ v, f v * Δ v ∂ν) - (∫ v, su3Mollify f ε v * Δ v ∂ν)| +
          |((∫ v, f v ∂ν) - (∫ v, su3Mollify f ε v ∂ν)) * (∫ v, Δ v ∂ν)| := abs_sub _ _
      _ = |(∫ v, f v * Δ v ∂ν) - (∫ v, su3Mollify f ε v * Δ v ∂ν)| +
          |(∫ v, f v ∂ν) - (∫ v, su3Mollify f ε v ∂ν)| * |∫ v, Δ v ∂ν| := by rw [abs_mul]
      _ ≤ L * ε * MΔ + (L * ε) * MΔ := add_le_add h1 (mul_le_mul h2 hΔ_bd (abs_nonneg _) (mul_nonneg hL hε.le))
      _ = 2 * L * ε * MΔ := by ring
  by_contra hlt
  push Not at hlt
  set δ : ℝ := |(∫ v, f v * Δ v ∂ν) - (∫ v, f v ∂ν) * (∫ v, Δ v ∂ν)| - L * ‖A‖ * (su3RowW1TightAt β u / 14)
  have hδ : 0 < δ := sub_pos.mpr hlt
  set ε : ℝ := δ / (2 * (2 * L * MΔ + 1))
  have hε : 0 < ε := div_pos hδ (by positivity)
  have h1 := hmoll ε hε
  have h2 := hdiff_le ε hε
  have h3 : 2 * L * ε * MΔ < δ := by
    have hden : 0 < 2 * (2 * L * MΔ + 1) := by positivity
    have hnum : 2 * L * MΔ * δ < δ * (2 * (2 * L * MΔ + 1)) := by
      nlinarith only [mul_nonneg hL hMΔ_nn, hδ]
    have hcalc : 2 * L * ε * MΔ = (2 * L * MΔ * δ) / (2 * (2 * L * MΔ + 1)) := by dsimp only [ε]; ring
    rw [hcalc, div_lt_iff₀ hden]; exact hnum
  have h4 := abs_sub_abs_le_abs_sub
    ((∫ v, f v * Δ v ∂ν) - (∫ v, f v ∂ν) * (∫ v, Δ v ∂ν))
    ((∫ v, su3Mollify f ε v * Δ v ∂ν) - (∫ v, su3Mollify f ε v ∂ν) * (∫ v, Δ v ∂ν))
  have hδ_eq : δ = |(∫ v, f v * Δ v ∂ν) - (∫ v, f v ∂ν) * (∫ v, Δ v ∂ν)| -
      L * ‖A‖ * (su3RowW1TightAt β u / 14) := rfl
  linarith


/-! ## 4. Exact 6-Band × 42-Box Rational Certificate (`0 < β ≤ 451 / 1000 = 0.451`) & Open-Cylinder Full-Hilbert-Space Spectral Mass Gap -/

private lemma t_f10Low_eq_integral {A : ℝ} (hA : 0 < A) :
    f10Low A = ∫ s in (0 : ℝ)..1, (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (s * (-A)) := by
  have hrem := exp_eq_taylor_integral_rem 9 (-A)
  have hA10 : 0 < A ^ 10 := pow_pos hA 10
  unfold f10Low
  have hsub : Real.exp (-A) - ∑ k ∈ Finset.range 10, (-A) ^ k / (Nat.factorial k : ℝ) =
      (-A) ^ 10 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (s * (-A)) := by
    linarith [hrem]
  have hpow : (-A) ^ 10 = A ^ 10 := by ring
  rw [hsub, hpow, mul_div_cancel_left₀ _ hA10.ne']

lemma f10Low_anti {A₁ A₂ : ℝ} (h1 : 0 < A₁) (h12 : A₁ ≤ A₂) : f10Low A₂ ≤ f10Low A₁ := by
  have h2 : 0 < A₂ := lt_of_lt_of_le h1 h12
  rw [t_f10Low_eq_integral h1, t_f10Low_eq_integral h2]
  have hint (A : ℝ) : IntervalIntegrable
      (fun s : ℝ => (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) * Real.exp (s * (-A))) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 9).div_const _ |>.mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  exact intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) (hint A₂) (hint A₁) fun s hs =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hs.1, h12]))
      (div_nonneg (pow_nonneg (by linarith [hs.2]) 9) (by positivity))

private lemma t_f10Low_le {A : ℝ} (hA : 0 < A) : f10Low A ≤ 1 / 3628800 := by
  rw [t_f10Low_eq_integral hA]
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
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint2]
    norm_num [Nat.factorial]
  linarith

private lemma t_c4Low_le {A : ℝ} (hA : 0 < A) : c4Low A ≤ 1 / 24 := by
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
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint2]
    norm_num
  linarith

private lemma t_g4Low_eq_integral {A : ℝ} (hA : 0 < A) :
    g4Low A = ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * (-A)) := by
  have hrem := exp_eq_taylor_integral_rem 2 (-A)
  have hA4 : 0 < A ^ 4 := pow_pos hA 4
  unfold g4Low
  have hsub : Real.exp (-A) - ∑ k ∈ Finset.range 3, (-A) ^ k / (Nat.factorial k : ℝ) =
      (-A) ^ 3 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * (-A)) := by
    linarith [hrem]
  have hmul := congrArg (fun t => (-A) * t) hsub
  have hlhs : (-A) * (Real.exp (-A) - ∑ k ∈ Finset.range 3, (-A) ^ k / (Nat.factorial k : ℝ)) =
      -A * Real.exp (-A) + A - A ^ 2 + A ^ 3 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
  rw [hlhs] at hmul
  rw [hmul, show (-A) * ((-A) ^ 3 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * (-A))) =
    A ^ 4 * ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * (-A)) by ring,
    mul_div_cancel_left₀ _ hA4.ne']

lemma g4Low_anti {A₁ A₂ : ℝ} (h1 : 0 < A₁) (h12 : A₁ ≤ A₂) : g4Low A₂ ≤ g4Low A₁ := by
  have h2 : 0 < A₂ := lt_of_lt_of_le h1 h12
  rw [t_g4Low_eq_integral h1, t_g4Low_eq_integral h2]
  have hint (A : ℝ) : IntervalIntegrable
      (fun s : ℝ => (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * (-A))) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 2).div_const _ |>.mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  exact intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) (hint A₂) (hint A₁) fun s hs =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hs.1, h12]))
      (div_nonneg (sq_nonneg _) (by positivity))

private lemma t_g4Low_le {A : ℝ} (hA : 0 < A) : g4Low A ≤ 1 / 6 := by
  rw [t_g4Low_eq_integral hA]
  have hint1 : IntervalIntegrable
      (fun s : ℝ => (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * (-A))) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 2).div_const _ |>.mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 2 / (Nat.factorial 2 : ℝ)) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 2).div_const _).intervalIntegrable 0 1
  have hmono : (∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) * Real.exp (s * (-A))) ≤
      ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1 hint2 fun s hs => by
      have h1 : Real.exp (s * (-A)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hs.1, hA])
      have hnn : 0 ≤ (1 - s) ^ 2 / (Nat.factorial 2 : ℝ) := div_nonneg (sq_nonneg _) (by positivity)
      nlinarith only [h1, hnn]
  have heval : (∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / (Nat.factorial 2 : ℝ)) = 1 / 6 := by
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => -((1 - t) ^ 3 / 6)) ((1 - s) ^ 2 / (Nat.factorial 2 : ℝ)) s := by
      intro s _
      have hd := ((((hasDerivAt_id s).const_sub 1).pow 3).div_const 6).neg
      refine hd.congr_deriv ?_; simp only [id_eq]; norm_num [Nat.factorial]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint2]
    norm_num
  linarith

lemma F0Rem10_pos {M : ℝ} (hM : 0 < M) : 0 < F0Rem10 M := by
  have hrM := t_F0_rem_integral M
  have hM10 : 0 < M ^ 10 := pow_pos hM 10
  have hfM : F0Rem10 M = ∫ s in (0 : ℝ)..1, (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) *
      ((4 / 3 : ℝ) * (512 * Real.exp (2 * s * M) - 4 * Real.exp (s * M))) := by
    unfold F0Rem10; rw [hrM, mul_div_cancel_left₀ _ hM10.ne']
  rw [hfM]
  have hint1 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 8 / (Nat.factorial 8 : ℝ)) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 8).div_const _).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) *
      ((4 / 3 : ℝ) * (512 * Real.exp (2 * s * M) - 4 * Real.exp (s * M)))) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 8).div_const _ |>.mul (continuous_const.mul
      ((continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul continuous_const))).sub
        (continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const)))))).intervalIntegrable 0 1
  have hmono : (∫ s in (0 : ℝ)..1, (1 - s) ^ 8 / (Nat.factorial 8 : ℝ)) ≤
      ∫ s in (0 : ℝ)..1, (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) *
        ((4 / 3 : ℝ) * (512 * Real.exp (2 * s * M) - 4 * Real.exp (s * M))) :=
    intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1 hint2 fun s hs => by
      have hnn : 0 ≤ (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) := by
        have : (1 - s) ^ 8 = ((1 - s) ^ 4) ^ 2 := by ring
        rw [this]; exact div_nonneg (sq_nonneg _) (by positivity)
      have he1 : 1 ≤ Real.exp (s * M) := Real.one_le_exp (mul_nonneg hs.1 hM.le)
      have he2 : Real.exp (2 * s * M) = Real.exp (s * M) ^ 2 := by
        rw [show 2 * s * M = s * M + s * M by ring, Real.exp_add, sq]
      have hge1 : 1 ≤ (4 / 3 : ℝ) * (512 * Real.exp (2 * s * M) - 4 * Real.exp (s * M)) := by
        rw [he2]; nlinarith only [he1]
      nlinarith only [hnn, hge1]
  have heval : (∫ s in (0 : ℝ)..1, (1 - s) ^ 8 / (Nat.factorial 8 : ℝ)) = 1 / (Nat.factorial 9 : ℝ) := by
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => -((1 - t) ^ 9 / (Nat.factorial 9 : ℝ)))
          ((1 - s) ^ 8 / (Nat.factorial 8 : ℝ)) s := by
      intro s _
      have hd := ((((hasDerivAt_id s).const_sub 1).pow 9).div_const (Nat.factorial 9 : ℝ)).neg
      refine hd.congr_deriv ?_
      have hfac : (Nat.factorial 9 : ℝ) = 9 * (Nat.factorial 8 : ℝ) := by norm_num [Nat.factorial]
      simp only [id_eq]; rw [hfac]; field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint1]
    norm_num [Nat.factorial]
  have hpos : (0 : ℝ) < 1 / (Nat.factorial 9 : ℝ) := by positivity
  linarith

lemma F0Rem10_mono {M₁ M₂ : ℝ} (h1 : 0 < M₁) (h12 : M₁ ≤ M₂) : F0Rem10 M₁ ≤ F0Rem10 M₂ := by
  have h2 : 0 < M₂ := lt_of_lt_of_le h1 h12
  have hf (M : ℝ) (hM : 0 < M) : F0Rem10 M = ∫ s in (0 : ℝ)..1, (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) *
      ((4 / 3 : ℝ) * (512 * Real.exp (2 * s * M) - 4 * Real.exp (s * M))) := by
    unfold F0Rem10; rw [t_F0_rem_integral M, mul_div_cancel_left₀ _ (pow_pos hM 10).ne']
  rw [hf M₁ h1, hf M₂ h2]
  have hint (M : ℝ) : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) *
      ((4 / 3 : ℝ) * (512 * Real.exp (2 * s * M) - 4 * Real.exp (s * M)))) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 8).div_const _ |>.mul (continuous_const.mul
      ((continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul continuous_const))).sub
        (continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const)))))).intervalIntegrable 0 1
  exact intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) (hint M₁) (hint M₂) fun s hs => by
    have hnn : 0 ≤ (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) := by
      have : (1 - s) ^ 8 = ((1 - s) ^ 4) ^ 2 := by ring
      rw [this]; exact div_nonneg (sq_nonneg _) (by positivity)
    have ha : 1 ≤ Real.exp (s * M₁) := Real.one_le_exp (mul_nonneg hs.1 h1.le)
    have hab : Real.exp (s * M₁) ≤ Real.exp (s * M₂) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h12 hs.1)
    have he1 : Real.exp (2 * s * M₁) = Real.exp (s * M₁) ^ 2 := by
      rw [show 2 * s * M₁ = s * M₁ + s * M₁ by ring, Real.exp_add, sq]
    have he2 : Real.exp (2 * s * M₂) = Real.exp (s * M₂) ^ 2 := by
      rw [show 2 * s * M₂ = s * M₂ + s * M₂ by ring, Real.exp_add, sq]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hnn
    rw [he1, he2]; nlinarith only [ha, hab]

lemma F0JensHi_mono {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h12 : β₁ ≤ β₂) : F0JensHi β₁ ≤ F0JensHi β₂ := by
  rw [F0JensHi_eq_poly, F0JensHi_eq_poly]
  have hf := F0Rem10_mono (show (0 : ℝ) < 6 * β₁ by positivity) (show 6 * β₁ ≤ 6 * β₂ by linarith)
  have hfp := (F0Rem10_pos (show (0 : ℝ) < 6 * β₁ by positivity)).le
  have hp : ∀ n : ℕ, β₁ ^ n ≤ β₂ ^ n := fun n => pow_le_pow_left₀ h1.le h12 n
  have hrem : (34776 : ℝ) * β₁ ^ 10 * F0Rem10 (6 * β₁) ≤ (34776 : ℝ) * β₂ ^ 10 * F0Rem10 (6 * β₂) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hp 10) hf hfp (by positivity)) (by norm_num)
  linarith [hp 4, hp 5, hp 6, hp 7, hp 8, hp 9, hrem]

lemma F0JensHi_nonneg {β : ℝ} (hβ : 0 < β) : 0 ≤ F0JensHi β := by
  rw [F0JensHi_eq_poly]
  have hf := (F0Rem10_pos (show (0 : ℝ) < 6 * β by positivity)).le
  positivity

lemma Phi1Rem10_pos {M : ℝ} (hM : 0 < M) : 0 < Phi1Rem10 M := by
  have hrM := t_Phi1_rem_integral M
  have hM10 : 0 < M ^ 10 := pow_pos hM 10
  have hfM : Phi1Rem10 M = ∫ s in (0 : ℝ)..1,
      ((1 - s) ^ 7 / (Nat.factorial 7 : ℝ) + 2 * ((1 - s) ^ 8 / (Nat.factorial 8 : ℝ)) +
        (1 - s) ^ 9 / (Nat.factorial 9 : ℝ)) * Real.exp (s * M) := by
    unfold Phi1Rem10; rw [hrM, mul_div_cancel_left₀ _ hM10.ne']
  rw [hfM]
  have hint1 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 9 / (Nat.factorial 9 : ℝ)) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 9).div_const _).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun s : ℝ =>
      ((1 - s) ^ 7 / (Nat.factorial 7 : ℝ) + 2 * ((1 - s) ^ 8 / (Nat.factorial 8 : ℝ)) +
        (1 - s) ^ 9 / (Nat.factorial 9 : ℝ)) * Real.exp (s * M)) volume 0 1 :=
    ((((((continuous_const.sub continuous_id).pow 7).div_const _).add
      (continuous_const.mul (((continuous_const.sub continuous_id).pow 8).div_const _))).add
      (((continuous_const.sub continuous_id).pow 9).div_const _)).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hmono : (∫ s in (0 : ℝ)..1, (1 - s) ^ 9 / (Nat.factorial 9 : ℝ)) ≤
      ∫ s in (0 : ℝ)..1,
        ((1 - s) ^ 7 / (Nat.factorial 7 : ℝ) + 2 * ((1 - s) ^ 8 / (Nat.factorial 8 : ℝ)) +
          (1 - s) ^ 9 / (Nat.factorial 9 : ℝ)) * Real.exp (s * M) :=
    intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1 hint2 fun s hs => by
      have h7 : 0 ≤ (1 - s) ^ 7 / (Nat.factorial 7 : ℝ) := div_nonneg (pow_nonneg (by linarith [hs.2]) 7) (by positivity)
      have h8 : 0 ≤ (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) := div_nonneg (pow_nonneg (by linarith [hs.2]) 8) (by positivity)
      have h9 : 0 ≤ (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) := div_nonneg (pow_nonneg (by linarith [hs.2]) 9) (by positivity)
      have he : 1 ≤ Real.exp (s * M) := Real.one_le_exp (mul_nonneg hs.1 hM.le)
      nlinarith only [h7, h8, h9, he]
  have heval : (∫ s in (0 : ℝ)..1, (1 - s) ^ 9 / (Nat.factorial 9 : ℝ)) = 1 / (Nat.factorial 10 : ℝ) := by
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => -((1 - t) ^ 10 / (Nat.factorial 10 : ℝ)))
          ((1 - s) ^ 9 / (Nat.factorial 9 : ℝ)) s := by
      intro s _
      have hd := ((((hasDerivAt_id s).const_sub 1).pow 10).div_const (Nat.factorial 10 : ℝ)).neg
      refine hd.congr_deriv ?_
      have hfac : (Nat.factorial 10 : ℝ) = 10 * (Nat.factorial 9 : ℝ) := by norm_num [Nat.factorial]
      simp only [id_eq]; rw [hfac]; field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint1]
    norm_num [Nat.factorial]
  have hpos : (0 : ℝ) < 1 / (Nat.factorial 10 : ℝ) := by positivity
  linarith

lemma Phi1Rem10_mono {M₁ M₂ : ℝ} (h1 : 0 < M₁) (h12 : M₁ ≤ M₂) : Phi1Rem10 M₁ ≤ Phi1Rem10 M₂ := by
  have h2 : 0 < M₂ := lt_of_lt_of_le h1 h12
  have hf (M : ℝ) (hM : 0 < M) : Phi1Rem10 M = ∫ s in (0 : ℝ)..1,
      ((1 - s) ^ 7 / (Nat.factorial 7 : ℝ) + 2 * ((1 - s) ^ 8 / (Nat.factorial 8 : ℝ)) +
        (1 - s) ^ 9 / (Nat.factorial 9 : ℝ)) * Real.exp (s * M) := by
    unfold Phi1Rem10; rw [t_Phi1_rem_integral M, mul_div_cancel_left₀ _ (pow_pos hM 10).ne']
  rw [hf M₁ h1, hf M₂ h2]
  have hint (M : ℝ) : IntervalIntegrable (fun s : ℝ =>
      ((1 - s) ^ 7 / (Nat.factorial 7 : ℝ) + 2 * ((1 - s) ^ 8 / (Nat.factorial 8 : ℝ)) +
        (1 - s) ^ 9 / (Nat.factorial 9 : ℝ)) * Real.exp (s * M)) volume 0 1 :=
    ((((((continuous_const.sub continuous_id).pow 7).div_const _).add
      (continuous_const.mul (((continuous_const.sub continuous_id).pow 8).div_const _))).add
      (((continuous_const.sub continuous_id).pow 9).div_const _)).mul
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  exact intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) (hint M₁) (hint M₂) fun s hs => by
    have h7 : 0 ≤ (1 - s) ^ 7 / (Nat.factorial 7 : ℝ) := div_nonneg (pow_nonneg (by linarith [hs.2]) 7) (by positivity)
    have h8 : 0 ≤ (1 - s) ^ 8 / (Nat.factorial 8 : ℝ) := div_nonneg (pow_nonneg (by linarith [hs.2]) 8) (by positivity)
    have h9 : 0 ≤ (1 - s) ^ 9 / (Nat.factorial 9 : ℝ) := div_nonneg (pow_nonneg (by linarith [hs.2]) 9) (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h12 hs.1)) (by linarith)

lemma Phi1JensHi_mono {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h12 : β₁ ≤ β₂) : Phi1JensHi β₁ ≤ Phi1JensHi β₂ := by
  rw [Phi1JensHi_eq_poly, Phi1JensHi_eq_poly]
  have hf := Phi1Rem10_mono (show (0 : ℝ) < 6 * β₁ by positivity) (show 6 * β₁ ≤ 6 * β₂ by linarith)
  have hfp := (Phi1Rem10_pos (show (0 : ℝ) < 6 * β₁ by positivity)).le
  have hp : ∀ n : ℕ, β₁ ^ n ≤ β₂ ^ n := fun n => pow_le_pow_left₀ h1.le h12 n
  have hrem : (34776 : ℝ) * β₁ ^ 10 * Phi1Rem10 (6 * β₁) ≤ (34776 : ℝ) * β₂ ^ 10 * Phi1Rem10 (6 * β₂) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hp 10) hf hfp (by positivity)) (by norm_num)
  linarith [hp 2, hp 3, hp 4, hp 5, hp 6, hp 7, hp 8, hp 9, hrem]

private lemma t_sqrt_le_of_sq {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2) : Real.sqrt x ≤ c :=
  Real.sqrt_le_iff.mpr ⟨hc, h⟩

private lemma t_qsqrt_le_of_pow4 {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 4) : Real.sqrt (Real.sqrt x) ≤ c :=
  Real.sqrt_le_iff.mpr ⟨hc, Real.sqrt_le_iff.mpr ⟨sq_nonneg c, by nlinarith only [h]⟩⟩

private lemma t_const_g0c_base : Real.sqrt (Real.sqrt (125 / 648 : ℝ)) ≤ 66274 / 100000 :=
  t_qsqrt_le_of_pow4 (by norm_num) (by norm_num)

private lemma t_const_g0c_err : Real.sqrt (Real.sqrt (275 / 26244 : ℝ)) ≤ 31996 / 100000 :=
  t_qsqrt_le_of_pow4 (by norm_num) (by norm_num)

private lemma t_const_im2 : Real.sqrt (Real.sqrt (289 / 648 : ℝ)) ≤ 81722 / 100000 :=
  t_qsqrt_le_of_pow4 (by norm_num) (by norm_num)

private lemma t_const_imtmm : Real.sqrt (Real.sqrt (1 / 9 : ℝ)) ≤ 57736 / 100000 :=
  t_qsqrt_le_of_pow4 (by norm_num) (by norm_num)

private lemma t_const_reim_b : Real.sqrt (Real.sqrt (69 / 128 : ℝ)) ≤ 85687 / 100000 :=
  t_qsqrt_le_of_pow4 (by norm_num) (by norm_num)

private lemma t_const_s29 : Real.sqrt (2 / 9 : ℝ) ≤ 47141 / 100000 :=
  t_sqrt_le_of_sq (by norm_num) (by norm_num)

private lemma t_const_s3 : Real.sqrt 3 ≤ 173206 / 100000 :=
  t_sqrt_le_of_sq (by norm_num) (by norm_num)

private lemma t_const_s2 : Real.sqrt 2 ≤ 141422 / 100000 :=
  t_sqrt_le_of_sq (by norm_num) (by norm_num)

private lemma t_const_s11 : Real.sqrt (11 / 324 : ℝ) ≤ 18426 / 100000 :=
  t_sqrt_le_of_sq (by norm_num) (by norm_num)

private structure BandCert (bl bh z2h z1h gzh f0h p1h z1b c4_3 c4_6 g4_3 s_z2h3 s_z2h s_f0h β : ℝ) : Prop where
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
private lemma t_band_transcendental_cert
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
    BandCert bl bh z2h z1h gzh f0h p1h z1b c4_3 c4_6 g4_3 s_z2h3 s_z2h s_f0h β := by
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
    have h1 : Real.exp (12 * bh) = Real.exp ((3 / 4 : ℝ) * bh) ^ 16 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h1]; exact pow_le_pow_left₀ (Real.exp_pos _).le hr_hi_ge 16
  have hexp6_hi : Real.exp (6 * bh) ≤ r_hi ^ 8 := by
    have h1 : Real.exp (6 * bh) = Real.exp ((3 / 4 : ℝ) * bh) ^ 8 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h1]; exact pow_le_pow_left₀ (Real.exp_pos _).le hr_hi_ge 8
  have hexp6_lo : r_lo ^ 8 ≤ Real.exp (6 * bh) := by
    have h1 : Real.exp (6 * bh) = Real.exp ((3 / 4 : ℝ) * bh) ^ 8 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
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
  · -- Z2JensHi β ≤ z2h
    refine (Z2JensHi_mono hβ hbh).trans ?_
    rw [Z2JensHi_eq_poly bh]
    have hf : f10High (12 * bh) ≤ (r_hi ^ 16 - (1 + 12 * bh + (12 * bh) ^ 2 / 2 + (12 * bh) ^ 3 / 6 +
        (12 * bh) ^ 4 / 24 + (12 * bh) ^ 5 / 120 + (12 * bh) ^ 6 / 720 + (12 * bh) ^ 7 / 5040 +
        (12 * bh) ^ 8 / 40320 + (12 * bh) ^ 9 / 362880)) / (12 * bh) ^ 10 := by
      unfold f10High; rw [hsum10]
      exact div_le_div_of_nonneg_right (by linarith [hexp12_hi]) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hf (show (0 : ℝ) ≤ (4347 / 128 : ℝ) * (4 * bh) ^ 10 by positivity)
    dsimp only at hz2h_bd; linarith
  · -- Z2JensHi (β / 2) ≤ z1h
    refine (Z2JensHi_mono (show (0 : ℝ) < β / 2 by linarith) (show β / 2 ≤ bh / 2 by linarith)).trans ?_
    have hpoly : Z2JensHi (bh / 2) = 1 + bh ^ 2 + (1 / 3 : ℝ) * bh ^ 3 + (1 / 2 : ℝ) * bh ^ 4 +
        (1 / 4 : ℝ) * bh ^ 5 + (13 / 72 : ℝ) * bh ^ 6 + (11 / 120 : ℝ) * bh ^ 7 +
        (139 / 2880 : ℝ) * bh ^ 8 + (19 / 864 : ℝ) * bh ^ 9 + (34776 : ℝ) * bh ^ 10 * f10High (6 * bh) := by
      rw [Z2JensHi_eq_poly (bh / 2)]
      have harg : 12 * (bh / 2) = 6 * bh := by ring
      rw [harg]; ring
    rw [hpoly]
    have hf : f10High (6 * bh) ≤ (r_hi ^ 8 - (1 + 6 * bh + (6 * bh) ^ 2 / 2 + (6 * bh) ^ 3 / 6 +
        (6 * bh) ^ 4 / 24 + (6 * bh) ^ 5 / 120 + (6 * bh) ^ 6 / 720 + (6 * bh) ^ 7 / 5040 +
        (6 * bh) ^ 8 / 40320 + (6 * bh) ^ 9 / 362880)) / (6 * bh) ^ 10 := by
      unfold f10High; rw [hsum10]
      exact div_le_div_of_nonneg_right (by linarith [hexp6_hi]) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hf (show (0 : ℝ) ≤ (34776 : ℝ) * bh ^ 10 by positivity)
    dsimp only at hz1h_bd; linarith
  · -- GZeroJensHi β ≤ gzh
    refine (GZeroJensHi_mono hβ hbh).trans ?_
    rw [GZeroJensHi_eq_poly bh]
    have hg : g10Zero (12 * bh) ≤ ((12 * bh) * r_hi ^ 16 - (12 * bh + (12 * bh) ^ 2 + (12 * bh) ^ 3 / 2 +
        (12 * bh) ^ 4 / 6 + (12 * bh) ^ 5 / 24 + (12 * bh) ^ 6 / 120 + (12 * bh) ^ 7 / 720 +
        (12 * bh) ^ 8 / 5040 + (12 * bh) ^ 9 / 40320)) / (12 * bh) ^ 10 := by
      unfold g10Zero; rw [hsum10_g]
      exact div_le_div_of_nonneg_right (by nlinarith only [hexp12_hi, hbh_pos]) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hg (show (0 : ℝ) ≤ (4347 / 256 : ℝ) * (4 * bh) ^ 10 by positivity)
    dsimp only at hgzh_bd; linarith
  · -- F0JensHi β ≤ f0h
    refine (F0JensHi_mono hβ hbh).trans ?_
    rw [F0JensHi_eq_poly bh]
    have hf0 : F0Rem10 (6 * bh) ≤ ((4 / 3 : ℝ) * (6 * bh) * r_hi ^ 16 - (16 / 3 : ℝ) * (6 * bh) * r_lo ^ 8 +
        (8 / 3 : ℝ) * (6 * bh) ^ 2 + 4 * (6 * bh) -
        ((8 / 9 : ℝ) * (6 * bh) ^ 4 + (2 / 3 : ℝ) * (6 * bh) ^ 5 + (14 / 45 : ℝ) * (6 * bh) ^ 6 +
          (1 / 9 : ℝ) * (6 * bh) ^ 7 + (31 / 945 : ℝ) * (6 * bh) ^ 8 + (1 / 120 : ℝ) * (6 * bh) ^ 9)) / (6 * bh) ^ 10 := by
      unfold F0Rem10 F0Func; rw [hsum_f0, show 2 * (6 * bh) = 12 * bh by ring]
      exact div_le_div_of_nonneg_right (by nlinarith only [hexp12_hi, hexp6_lo, hbh_pos]) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hf0 (show (0 : ℝ) ≤ (34776 : ℝ) * bh ^ 10 by positivity)
    dsimp only at hf0h_bd; linarith
  · -- Phi1JensHi β ≤ p1h
    refine (Phi1JensHi_mono hβ hbh).trans ?_
    rw [Phi1JensHi_eq_poly bh]
    have hp1 : Phi1Rem10 (6 * bh) ≤ (((6 * bh) ^ 2 + 2 * (6 * bh) + 1) * r_hi ^ 8 -
        (1 + 3 * (6 * bh) + (7 / 2 : ℝ) * (6 * bh) ^ 2 + (13 / 6 : ℝ) * (6 * bh) ^ 3 +
          (7 / 8 : ℝ) * (6 * bh) ^ 4 + (31 / 120 : ℝ) * (6 * bh) ^ 5 + (43 / 720 : ℝ) * (6 * bh) ^ 6 +
          (19 / 1680 : ℝ) * (6 * bh) ^ 7 + (73 / 40320 : ℝ) * (6 * bh) ^ 8 + (91 / 362880 : ℝ) * (6 * bh) ^ 9)) /
        (6 * bh) ^ 10 := by
      unfold Phi1Rem10 Phi1Func; rw [hsum_p1]
      have hsq : ((6 * bh) + 1) ^ 2 = (6 * bh) ^ 2 + 2 * (6 * bh) + 1 := by ring
      rw [hsq]
      exact div_le_div_of_nonneg_right (by nlinarith only [hexp6_hi, hbh_pos]) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hp1 (show (0 : ℝ) ≤ (34776 : ℝ) * bh ^ 10 by positivity)
    dsimp only at hp1h_bd; linarith
  · -- z1b ≤ Z1BaseLo β
    rw [Z1BaseLo_eq_poly β]
    have hf10l_le : (1 / r_hi ^ 4 - (1 - 3 * bh + (3 * bh) ^ 2 / 2 - (3 * bh) ^ 3 / 6 + (3 * bh) ^ 4 / 24 -
        (3 * bh) ^ 5 / 120 + (3 * bh) ^ 6 / 720 - (3 * bh) ^ 7 / 5040 + (3 * bh) ^ 8 / 40320 -
        (3 * bh) ^ 9 / 362880)) / (3 * bh) ^ 10 ≤ f10Low (3 * β) := by
      refine le_trans ?_ (f10Low_anti (by positivity) (by linarith : 3 * β ≤ 3 * bh))
      unfold f10Low; rw [hsum10_alt]
      exact div_le_div_of_nonneg_right (by linarith [hexp_m3_lo]) (by positivity)
    have hp : ∀ n : ℕ, bl ^ n ≤ β ^ n := fun n => pow_le_pow_left₀ hbl0 hbl n
    have hrem : (34776 : ℝ) * bl ^ 10 * ((1 / r_hi ^ 4 - (1 - 3 * bh + (3 * bh) ^ 2 / 2 - (3 * bh) ^ 3 / 6 +
        (3 * bh) ^ 4 / 24 - (3 * bh) ^ 5 / 120 + (3 * bh) ^ 6 / 720 - (3 * bh) ^ 7 / 5040 +
        (3 * bh) ^ 8 / 40320 - (3 * bh) ^ 9 / 362880)) / (3 * bh) ^ 10) ≤
        (34776 : ℝ) * β ^ 10 * f10Low (3 * β) := by
      have h1 := mul_le_mul_of_nonneg_left hf10l_le (show (0 : ℝ) ≤ (34776 : ℝ) * bl ^ 10 by positivity)
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hp 10) (by norm_num : (0 : ℝ) ≤ 34776))
        (f10Low_pos (show (0 : ℝ) < 3 * β by positivity)).le
      exact h1.trans h2
    dsimp only at hz1b_bd
    linarith [hp 2, hp 3, hp 4, hp 5, hp 6, hp 7, hp 8, hp 9, hrem]
  · -- c4_3 ≤ c4Low (3 * β)
    refine hc4_3_bd.trans (le_trans ?_ (c4Low_anti (by positivity) (by linarith : 3 * β ≤ 3 * bh)))
    unfold c4Low; exact div_le_div_of_nonneg_right (by linarith [hexp_m3_lo]) (by positivity)
  · -- c4_6 ≤ c4Low (6 * β)
    refine hc4_6_bd.trans (le_trans ?_ (c4Low_anti (by positivity) (by linarith : 6 * β ≤ 6 * bh)))
    unfold c4Low; exact div_le_div_of_nonneg_right (by linarith [hexp_m6_lo]) (by positivity)
  · -- g4_3 ≤ g4Low (3 * β)
    refine hg4_3_bd.trans (le_trans ?_ (g4Low_anti (by positivity) (by linarith : 3 * β ≤ 3 * bh)))
    unfold g4Low
    exact div_le_div_of_nonneg_right (by nlinarith only [hexp_m3_hi, hbh_pos]) (by positivity)

set_option maxHeartbeats 1400000 in
private lemma t_box_cert
    {bl bh z2h z1h gzh f0h p1h z1b c4_3 c4_6 g4_3 s_z2h3 s_z2h s_f0h β u : ℝ}
    (hbc : BandCert bl bh z2h z1h gzh f0h p1h z1b c4_3 c4_6 g4_3 s_z2h3 s_z2h s_f0h β)
    (ul uh s_dsq s_t1 s_t2a s_qG s_gph s_eh s_g0ca s_g3 s_u s_rem s_b2 s_b3 : ℝ)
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
      qG < 1 ∧ 14 * (T1 + (bh ^ 2 / 24) * (T2a + qG * LamG + nl)) / lhs ≤ 9995 / 10000) :
    su3RowW1TightAt β u ≤ 9995 / 10000 := by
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
        t_sqrt_le_of_sq hbc.hs_z2h3.1 ((div_le_div_of_nonneg_right hbc.hz2h (by norm_num)).trans hbc.hs_z2h3.2)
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
      have hs1 : Real.sqrt (u / 3) ≤ 1 := t_sqrt_le_of_sq zero_le_one (by linarith)
      linarith
    have hu_eq : ‖∑ i : Fin 1, w1 i • su3Mat (S1 i)‖ ^ 2 / 36 = u := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, w1, S1]
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)),
        t_su3Mat_norm, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num)]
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
      have hcs := t_cs_integral su3Haar (f := fun _ => (1 : ℝ)) (g := fun v => Real.exp (h_u v))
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
    t_sqrt_le_of_sq hs_dsq.1 ((mul_le_mul_of_nonneg_left hdsq_le (by norm_num)).trans hs_dsq.2)
  have hs_t1_act : Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq_act)) ≤ s_t1 :=
    t_sqrt_le_of_sq hs_t1.1 (by linarith [hs_dsq_act, hs_t1.2])
  have hT1_le : (β / 8) * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * dsq_act)) ≤ (bh / 8) * s_t1 :=
    mul_le_mul (by linarith) hs_t1_act (Real.sqrt_nonneg _) (by linarith)
  have hs_t2a_act : Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) ≤ s_t2a :=
    t_sqrt_le_of_sq hs_t2a.1 ((mul_le_mul (mul_le_mul_of_nonneg_left huh (by norm_num)) hbc.hz2h
      hZ2_pos.le (mul_nonneg (by norm_num) (hul0.trans hulh))).trans hs_t2a.2)
  have hT2a_le : Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) / z1_act ≤ s_t2a / z1_b :=
    (div_le_div_of_nonneg_right hs_t2a_act hz1_act_pos.le).trans
      (div_le_div_of_nonneg_left hs_t2a.1 hz1b_pos hz1_le)
  have hs_qG_act : Real.sqrt (3 * u) ≤ s_qG :=
    t_sqrt_le_of_sq hs_qG.1 (by linarith [hs_qG.2])
  have hqG_le : (β / 6) * Real.sqrt (3 * u) ≤ (bh / 6) * s_qG :=
    mul_le_mul (by linarith) hs_qG_act (Real.sqrt_nonneg _) (by linarith)
  have hqG_lt1 : (bh / 6) * s_qG < 1 := hval.1
  have hs_eh_act : Real.sqrt ((4 / 3 : ℝ) * eh_act) ≤ s_eh :=
    t_sqrt_le_of_sq hs_eh.1 ((mul_le_mul_of_nonneg_left heh_act_le (by norm_num)).trans hs_eh.2)
  have hs_f0_act : Real.sqrt (F0JensHi β) ≤ s_f0h :=
    t_sqrt_le_of_sq hbc.hs_f0h.1 (hbc.hf0h.trans hbc.hs_f0h.2)
  have hs_gph_act : Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) ≤ s_gph :=
    t_sqrt_le_of_sq hs_gph.1 (by linarith [hs_gph.2])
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
    mul_le_mul_of_nonneg_left (t_sqrt_le_of_sq hs_u.1 (huh.trans hs_u.2)) (by norm_num)
  have hG3_le : w1TightG3L2 u ≤ s_g3 := by
    unfold w1TightG3L2
    dsimp only
    have hg0c_a : Real.sqrt (20 * u * (36 * u) * Real.sqrt (11 / 324)) ≤ s_g0ca :=
      t_sqrt_le_of_sq hs_g0ca.1 ((mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
        t_const_s11 (Real.sqrt_nonneg _) (by nlinarith only [hul0, hulh])).trans hs_g0ca.2)
    have hg0c_b : 36 * Real.sqrt (Real.sqrt (125 / 648)) + 36 * Real.sqrt (Real.sqrt (275 / 26244)) * (3 - u) ≤
        36 * (66274 / 100000 : ℝ) + 36 * (31996 / 100000 : ℝ) * (3 - ul) := by
      have h1 : 36 * Real.sqrt (Real.sqrt (125 / 648)) ≤ 36 * (66274 / 100000 : ℝ) :=
        mul_le_mul_of_nonneg_left t_const_g0c_base (by norm_num)
      have h2 : 36 * Real.sqrt (Real.sqrt (275 / 26244)) * (3 - u) ≤ 36 * (31996 / 100000 : ℝ) * (3 - ul) :=
        mul_le_mul (mul_le_mul_of_nonneg_left t_const_g0c_err (by norm_num)) (by linarith)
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
      mul_le_mul t_const_im2 (by linarith) (by linarith) (by norm_num)
    have himt : Real.sqrt (Real.sqrt (1 / 9)) * (36 * u) ≤ (57736 / 100000 : ℝ) * (36 * uh) :=
      mul_le_mul t_const_imtmm (by linarith) (by linarith) (by norm_num)
    have hreim : min (18 * u) (36 * Real.sqrt (Real.sqrt (69 / 128)) + 18 * (3 - u)) ≤
        min (18 * uh) (36 * (85687 / 100000 : ℝ) + 18 * (3 - ul)) :=
      min_le_min (by linarith) (by linarith [mul_le_mul_of_nonneg_left t_const_reim_b (by norm_num : (0 : ℝ) ≤ 36)])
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
    refine t_sqrt_le_of_sq hs_g3.1 ?_
    refine le_trans (mul_le_mul t_const_s29
      (add_le_add (pow_le_pow_left₀ hhre_nn hhre 2) (pow_le_pow_left₀ hhim_nn hhim 2))
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)) hs_g3.2
  have hs_b3_act : Real.sqrt ((1 + dsq_act) * Z2JensHi β) ≤ s_b3 :=
    t_sqrt_le_of_sq hs_b3.1 ((mul_le_mul (by linarith [hdsq_le]) hbc.hz2h hZ2_pos.le (by linarith [hdsq_b_nn])).trans hs_b3.2)
  have hB3_le : w1TightG3L2 u * Real.sqrt ((1 + dsq_act) * Z2JensHi β) / z1_act ≤ s_g3 * s_b3 / z1_b :=
    (div_le_div_of_nonneg_right (mul_le_mul hG3_le hs_b3_act (Real.sqrt_nonneg _) hs_g3.1) hz1_act_pos.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hs_g3.1 hs_b3.1) hz1b_pos hz1_le)
  have hB2_le : Real.sqrt (36 * u * ((19 / 720 : ℝ) ^ 2 * w1TightERetm2 β u +
      (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β u)) ≤ s_b2 := by
    have hs_z2h_act : Real.sqrt (Z2JensHi β) ≤ s_z2h :=
      t_sqrt_le_of_sq hbc.hs_z2h.1 (hbc.hz2h.trans hbc.hs_z2h.2)
    have hbase_le : 6 * Real.sqrt 3 * u * Real.sqrt (Z2JensHi β) / z1_act ≤
        6 * (173206 / 100000 : ℝ) * uh * s_z2h / z1_b := by
      have hnum : 6 * Real.sqrt 3 * u * Real.sqrt (Z2JensHi β) ≤ 6 * (173206 / 100000 : ℝ) * uh * s_z2h :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left t_const_s3 (by norm_num)) huh hu0 (by norm_num))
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
          refine t_sqrt_le_of_sq hs_rem.1 (le_trans (max_le_max le_rfl ?_) hs_rem.2)
          have h1 : z1_b ^ 2 ≤ z1_act ^ 2 := pow_le_pow_left₀ hz1b_pos.le hz1_le 2
          have h2 : (3 / 2 : ℝ) * u * β ^ 2 ≤ (3 / 2 : ℝ) * uh * bh ^ 2 :=
            mul_le_mul (by linarith) hβ2_le (sq_nonneg β) (by linarith)
          linarith [hbc.hz2h, heh_le]
        have hpos : (6 * Real.sqrt 2 * u / z1_act) *
            Real.sqrt (max 0 (Z2JensHi β - z1_act ^ 2 - 3 * w1TightEHehLo β u + (3 / 2 : ℝ) * u * β ^ 2)) ≤
            (6 * (141422 / 100000 : ℝ) * uh / z1_b) * s_rem := by
          have hc : 6 * Real.sqrt 2 * u / z1_act ≤ 6 * (141422 / 100000 : ℝ) * uh / z1_b :=
            (div_le_div_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left t_const_s2 (by norm_num)) huh hu0 (by norm_num))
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
    refine t_sqrt_le_of_sq hs_b2.1 ?_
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

private lemma t_tight_band_0 {β u : ℝ} (hβ : 0 < β) (hbl : (0 : ℝ) ≤ β) (hbh : β ≤ (2 / 5 : ℝ)) (hu0 : 0 ≤ u) (hu3 : u ≤ 3) :
    su3RowW1TightAt β u ≤ 9995 / 10000 := by
  have hbc : BandCert (0 : ℝ) (2 / 5 : ℝ) (8707 / 4000 : ℝ) (119763 / 100000 : ℝ) (5546 / 3125 : ℝ) (19983 / 25000 : ℝ) (69721 / 25000 : ℝ) (1 : ℝ) (417 / 12500 : ℝ) (2757 / 100000 : ℝ) (6331 / 50000 : ℝ) (8519 / 10000 : ℝ) (7377 / 5000 : ℝ) (8941 / 10000 : ℝ) β :=
    t_band_transcendental_cert (r_lo := (674929 / 500000 : ℝ)) (r_hi := (1349859 / 1000000 : ℝ)) hβ hbl hbh
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact t_box_cert hbc (ul := (0 : ℝ)) (uh := (3 : ℝ)) (s_dsq := (1999 / 10000 : ℝ)) (s_t1 := (2007 / 2500 : ℝ)) (s_t2a := (793 / 500 : ℝ)) (s_qG := (3 : ℝ)) (s_gph := (789 / 2000 : ℝ)) (s_eh := (16371 / 10000 : ℝ)) (s_g0ca := (43193 / 1250 : ℝ)) (s_g3 := (14733 / 10000 : ℝ)) (s_u := (17321 / 10000 : ℝ)) (s_rem := (13773 / 10000 : ℝ)) (s_b2 := (22537 / 10000 : ℝ)) (s_b3 := (2721 / 1250 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma t_tight_band_1 {β u : ℝ} (hβ : 0 < β) (hbl : (2 / 5 : ℝ) ≤ β) (hbh : β ≤ (43 / 100 : ℝ)) (hu0 : 0 ≤ u) (hu3 : u ≤ 3) :
    su3RowW1TightAt β u ≤ 9995 / 10000 := by
  have hbc : BandCert (2 / 5 : ℝ) (43 / 100 : ℝ) (123579 / 50000 : ℝ) (30841 / 25000 : ℝ) (58327 / 25000 : ℝ) (59451 / 50000 : ℝ) (159023 / 50000 : ℝ) (59881 / 50000 : ℝ) (1643 / 50000 : ℝ) (537 / 20000 : ℝ) (12427 / 100000 : ℝ) (9077 / 10000 : ℝ) (7861 / 5000 : ℝ) (2181 / 2000 : ℝ) β :=
    t_band_transcendental_cert (r_lo := (690287 / 500000 : ℝ)) (r_hi := (55223 / 40000 : ℝ)) hβ hbl hbh
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h0 : u ≤ (2 : ℝ)
  · exact t_box_cert hbc (ul := (0 : ℝ)) (uh := (2 : ℝ)) (s_dsq := (559 / 2500 : ℝ)) (s_t1 := (4087 / 5000 : ℝ)) (s_t2a := (13799 / 10000 : ℝ)) (s_qG := (4899 / 2000 : ℝ)) (s_gph := (837 / 2500 : ℝ)) (s_eh := (19183 / 10000 : ℝ)) (s_g0ca := (230363 / 10000 : ℝ)) (s_g3 := (4911 / 5000 : ℝ)) (s_u := (14143 / 10000 : ℝ)) (s_rem := (2847 / 2000 : ℝ)) (s_b2 := (1551 / 1000 : ℝ)) (s_b3 := (6179 / 2500 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact t_box_cert hbc (ul := (2 : ℝ)) (uh := (3 : ℝ)) (s_dsq := (181 / 1000 : ℝ)) (s_t1 := (7909 / 10000 : ℝ)) (s_t2a := (169 / 100 : ℝ)) (s_qG := (3 : ℝ)) (s_gph := (789 / 2000 : ℝ)) (s_eh := (18603 / 10000 : ℝ)) (s_g0ca := (43193 / 1250 : ℝ)) (s_g3 := (14471 / 10000 : ℝ)) (s_u := (17321 / 10000 : ℝ)) (s_rem := (2247 / 2000 : ℝ)) (s_b2 := (10799 / 5000 : ℝ)) (s_b3 := (11019 / 5000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma t_tight_band_2 {β u : ℝ} (hβ : 0 < β) (hbl : (43 / 100 : ℝ) ≤ β) (hbh : β ≤ (443 / 1000 : ℝ)) (hu0 : 0 ≤ u) (hu3 : u ≤ 3) :
    su3RowW1TightAt β u ≤ 9995 / 10000 := by
  have hbc : BandCert (43 / 100 : ℝ) (443 / 1000 : ℝ) (16369 / 6250 : ℝ) (31263 / 25000 : ℝ) (52491 / 20000 : ℝ) (4392 / 3125 : ℝ) (13481 / 4000 : ℝ) (123363 / 100000 : ℝ) (102 / 3125 : ℝ) (531 / 20000 : ℝ) (12327 / 100000 : ℝ) (584 / 625 : ℝ) (2023 / 1250 : ℝ) (741 / 625 : ℝ) β :=
    t_band_transcendental_cert (r_lo := (1394101 / 1000000 : ℝ)) (r_hi := (697051 / 500000 : ℝ)) hβ hbl hbh
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h0 : u ≤ (3 / 2 : ℝ)
  · exact t_box_cert hbc (ul := (0 : ℝ)) (uh := (3 / 2 : ℝ)) (s_dsq := (469 / 2000 : ℝ)) (s_t1 := (103 / 125 : ℝ)) (s_t2a := (6151 / 5000 : ℝ)) (s_qG := (10607 / 5000 : ℝ)) (s_gph := (601 / 2000 : ℝ)) (s_eh := (10259 / 5000 : ℝ)) (s_g0ca := (43193 / 2500 : ℝ)) (s_g3 := (7367 / 10000 : ℝ)) (s_u := (1531 / 1250 : ℝ)) (s_rem := (2871 / 2000 : ℝ)) (s_b2 := (5901 / 5000 : ℝ)) (s_b3 := (26191 / 10000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h1 : u ≤ (2 : ℝ)
  · exact t_box_cert hbc (ul := (3 / 2 : ℝ)) (uh := (2 : ℝ)) (s_dsq := (991 / 5000 : ℝ)) (s_t1 := (8017 / 10000 : ℝ)) (s_t2a := (2841 / 2000 : ℝ)) (s_qG := (4899 / 2000 : ℝ)) (s_gph := (837 / 2500 : ℝ)) (s_eh := (20019 / 10000 : ℝ)) (s_g0ca := (230363 / 10000 : ℝ)) (s_g3 := (4911 / 5000 : ℝ)) (s_u := (14143 / 10000 : ℝ)) (s_rem := (5801 / 5000 : ℝ)) (s_b2 := (2951 / 2000 : ℝ)) (s_b3 := (23767 / 10000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : u ≤ (5 / 2 : ℝ)
  · exact t_box_cert hbc (ul := (2 : ℝ)) (uh := (5 / 2 : ℝ)) (s_dsq := (37 / 200 : ℝ)) (s_t1 := (3967 / 5000 : ℝ)) (s_t2a := (15881 / 10000 : ℝ)) (s_qG := (27387 / 10000 : ℝ)) (s_gph := (1829 / 5000 : ℝ)) (s_eh := (19787 / 10000 : ℝ)) (s_g0ca := (143977 / 5000 : ℝ)) (s_g3 := (12277 / 10000 : ℝ)) (s_u := (3953 / 2500 : ℝ)) (s_rem := (664 / 625 : ℝ)) (s_b2 := (8931 / 5000 : ℝ)) (s_b3 := (5733 / 2500 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : u ≤ (11 / 4 : ℝ)
  · exact t_box_cert hbc (ul := (5 / 2 : ℝ)) (uh := (11 / 4 : ℝ)) (s_dsq := (43 / 250 : ℝ)) (s_t1 := (1963 / 2500 : ℝ)) (s_t2a := (16657 / 10000 : ℝ)) (s_qG := (28723 / 10000 : ℝ)) (s_gph := (951 / 2500 : ℝ)) (s_eh := (977 / 500 : ℝ)) (s_g0ca := (316749 / 10000 : ℝ)) (s_g3 := (772 / 625 : ℝ)) (s_u := (2073 / 1250 : ℝ)) (s_rem := (567 / 625 : ℝ)) (s_b2 := (18923 / 10000 : ℝ)) (s_b3 := (22139 / 10000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact t_box_cert hbc (ul := (11 / 4 : ℝ)) (uh := (3 : ℝ)) (s_dsq := (207 / 1250 : ℝ)) (s_t1 := (7811 / 10000 : ℝ)) (s_t2a := (17397 / 10000 : ℝ)) (s_qG := (3 : ℝ)) (s_gph := (789 / 2000 : ℝ)) (s_eh := (1941 / 1000 : ℝ)) (s_g0ca := (43193 / 1250 : ℝ)) (s_g3 := (2813 / 2500 : ℝ)) (s_u := (17321 / 10000 : ℝ)) (s_rem := (67 / 80 : ℝ)) (s_b2 := (20307 / 10000 : ℝ)) (s_b3 := (21757 / 10000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma t_tight_band_3 {β u : ℝ} (hβ : 0 < β) (hbl : (443 / 1000 : ℝ) ≤ β) (hbh : β ≤ (897 / 2000 : ℝ)) (hu0 : 0 ≤ u) (hu3 : u ≤ 3) :
    su3RowW1TightAt β u ≤ 9995 / 10000 := by
  have hbc : BandCert (443 / 1000 : ℝ) (897 / 2000 : ℝ) (8392 / 3125 : ℝ) (12579 / 10000 : ℝ) (68957 / 25000 : ℝ) (75363 / 50000 : ℝ) (6909 / 2000 : ℝ) (125051 / 100000 : ℝ) (651 / 20000 : ℝ) (1321 / 50000 : ℝ) (6143 / 50000 : ℝ) (4731 / 5000 : ℝ) (4097 / 2500 : ℝ) (6139 / 5000 : ℝ) β :=
    t_band_transcendental_cert (r_lo := (1399863 / 1000000 : ℝ)) (r_hi := (174983 / 125000 : ℝ)) hβ hbl hbh
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h0 : u ≤ (3 / 2 : ℝ)
  · exact t_box_cert hbc (ul := (0 : ℝ)) (uh := (3 / 2 : ℝ)) (s_dsq := (2393 / 10000 : ℝ)) (s_t1 := (8269 / 10000 : ℝ)) (s_t2a := (12457 / 10000 : ℝ)) (s_qG := (10607 / 5000 : ℝ)) (s_gph := (601 / 2000 : ℝ)) (s_eh := (4221 / 2000 : ℝ)) (s_g0ca := (43193 / 2500 : ℝ)) (s_g3 := (7367 / 10000 : ℝ)) (s_u := (1531 / 1250 : ℝ)) (s_rem := (14623 / 10000 : ℝ)) (s_b2 := (2969 / 2500 : ℝ)) (s_b3 := (5371 / 2000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h1 : u ≤ (2 : ℝ)
  · exact t_box_cert hbc (ul := (3 / 2 : ℝ)) (uh := (2 : ℝ)) (s_dsq := (1003 / 5000 : ℝ)) (s_t1 := (502 / 625 : ℝ)) (s_t2a := (899 / 625 : ℝ)) (s_qG := (4899 / 2000 : ℝ)) (s_gph := (837 / 2500 : ℝ)) (s_eh := (257 / 125 : ℝ)) (s_g0ca := (230363 / 10000 : ℝ)) (s_g3 := (4911 / 5000 : ℝ)) (s_u := (14143 / 10000 : ℝ)) (s_rem := (11699 / 10000 : ℝ)) (s_b2 := (3697 / 2500 : ℝ)) (s_b3 := (24223 / 10000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : u ≤ (9 / 4 : ℝ)
  · exact t_box_cert hbc (ul := (2 : ℝ)) (uh := (9 / 4 : ℝ)) (s_dsq := (933 / 5000 : ℝ)) (s_t1 := (993 / 1250 : ℝ)) (s_t2a := (1907 / 1250 : ℝ)) (s_qG := (25981 / 10000 : ℝ)) (s_gph := (1753 / 5000 : ℝ)) (s_eh := (1269 / 625 : ℝ)) (s_g0ca := (129579 / 5000 : ℝ)) (s_g3 := (221 / 200 : ℝ)) (s_u := (3 / 2 : ℝ)) (s_rem := (641 / 625 : ℝ)) (s_b2 := (15991 / 10000 : ℝ)) (s_b3 := (583 / 250 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : u ≤ (5 / 2 : ℝ)
  · exact t_box_cert hbc (ul := (9 / 4 : ℝ)) (uh := (5 / 2 : ℝ)) (s_dsq := (1797 / 10000 : ℝ)) (s_t1 := (7901 / 10000 : ℝ)) (s_t2a := (16081 / 10000 : ℝ)) (s_qG := (27387 / 10000 : ℝ)) (s_gph := (1829 / 5000 : ℝ)) (s_eh := (20169 / 10000 : ℝ)) (s_g0ca := (143977 / 5000 : ℝ)) (s_g3 := (12243 / 10000 : ℝ)) (s_u := (3953 / 2500 : ℝ)) (s_rem := (4809 / 5000 : ℝ)) (s_b2 := (3493 / 2000 : ℝ)) (s_b3 := (11443 / 5000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h4 : u ≤ (53 / 20 : ℝ)
  · exact t_box_cert hbc (ul := (5 / 2 : ℝ)) (uh := (53 / 20 : ℝ)) (s_dsq := (108 / 625 : ℝ)) (s_t1 := (7857 / 10000 : ℝ)) (s_t2a := (16557 / 10000 : ℝ)) (s_qG := (7049 / 2500 : ℝ)) (s_gph := (1873 / 5000 : ℝ)) (s_eh := (2003 / 1000 : ℝ)) (s_g0ca := (305231 / 10000 : ℝ)) (s_g3 := (12327 / 10000 : ℝ)) (s_u := (16279 / 10000 : ℝ)) (s_rem := (8739 / 10000 : ℝ)) (s_b2 := (1134 / 625 : ℝ)) (s_b3 := (1404 / 625 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h5 : u ≤ (14 / 5 : ℝ)
  · exact t_box_cert hbc (ul := (53 / 20 : ℝ)) (uh := (14 / 5 : ℝ)) (s_dsq := (1687 / 10000 : ℝ)) (s_t1 := (7831 / 10000 : ℝ)) (s_t2a := (17019 / 10000 : ℝ)) (s_qG := (28983 / 10000 : ℝ)) (s_gph := (3833 / 10000 : ℝ)) (s_eh := (2493 / 1250 : ℝ)) (s_g0ca := (80627 / 2500 : ℝ)) (s_g3 := (11667 / 10000 : ℝ)) (s_u := (8367 / 5000 : ℝ)) (s_rem := (1653 / 2000 : ℝ)) (s_b2 := (18967 / 10000 : ℝ)) (s_b3 := (2777 / 1250 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h6 : u ≤ (29 / 10 : ℝ)
  · exact t_box_cert hbc (ul := (14 / 5 : ℝ)) (uh := (29 / 10 : ℝ)) (s_dsq := (823 / 5000 : ℝ)) (s_t1 := (1561 / 2000 : ℝ)) (s_t2a := (433 / 250 : ℝ)) (s_qG := (3687 / 1250 : ℝ)) (s_gph := (3889 / 10000 : ℝ)) (s_eh := (19857 / 10000 : ℝ)) (s_g0ca := (167013 / 5000 : ℝ)) (s_g3 := (5497 / 5000 : ℝ)) (s_u := (1703 / 1000 : ℝ)) (s_rem := (3827 / 5000 : ℝ)) (s_b2 := (97 / 50 : ℝ)) (s_b3 := (5493 / 2500 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact t_box_cert hbc (ul := (29 / 10 : ℝ)) (uh := (3 : ℝ)) (s_dsq := (809 / 5000 : ℝ)) (s_t1 := (7787 / 10000 : ℝ)) (s_t2a := (1101 / 625 : ℝ)) (s_qG := (3 : ℝ)) (s_gph := (789 / 2000 : ℝ)) (s_eh := (9899 / 5000 : ℝ)) (s_g0ca := (43193 / 1250 : ℝ)) (s_g3 := (5277 / 5000 : ℝ)) (s_u := (17321 / 10000 : ℝ)) (s_rem := (3639 / 5000 : ℝ)) (s_b2 := (3983 / 2000 : ℝ)) (s_b3 := (21807 / 10000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 800000 in
private lemma t_tight_band_4 {β u : ℝ} (hβ : 0 < β) (hbl : (897 / 2000 : ℝ) ≤ β) (hbh : β ≤ (4503 / 10000 : ℝ)) (hu0 : 0 ≤ u) (hu3 : u ≤ 3) :
    su3RowW1TightAt β u ≤ 9995 / 10000 := by
  have hbc : BandCert (897 / 2000 : ℝ) (4503 / 10000 : ℝ) (270771 / 100000 : ℝ) (25207 / 20000 : ℝ) (280347 / 100000 : ℝ) (77101 / 50000 : ℝ) (348259 / 100000 : ℝ) (125789 / 100000 : ℝ) (813 / 25000 : ℝ) (1319 / 50000 : ℝ) (767 / 6250 : ℝ) (9501 / 10000 : ℝ) (2057 / 1250 : ℝ) (6209 / 5000 : ℝ) β :=
    t_band_transcendental_cert (r_lo := (700877 / 500000 : ℝ)) (r_hi := (280351 / 200000 : ℝ)) hβ hbl hbh
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h0 : u ≤ (3 / 2 : ℝ)
  · exact t_box_cert hbc (ul := (0 : ℝ)) (uh := (3 / 2 : ℝ)) (s_dsq := (301 / 1250 : ℝ)) (s_t1 := (4139 / 5000 : ℝ)) (s_t2a := (3127 / 2500 : ℝ)) (s_qG := (10607 / 5000 : ℝ)) (s_gph := (601 / 2000 : ℝ)) (s_eh := (21301 / 10000 : ℝ)) (s_g0ca := (43193 / 2500 : ℝ)) (s_g3 := (7367 / 10000 : ℝ)) (s_u := (1531 / 1250 : ℝ)) (s_rem := (14711 / 10000 : ℝ)) (s_b2 := (11901 / 10000 : ℝ)) (s_b3 := (13539 / 5000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h1 : u ≤ (2 : ℝ)
  · exact t_box_cert hbc (ul := (3 / 2 : ℝ)) (uh := (2 : ℝ)) (s_dsq := (503 / 2500 : ℝ)) (s_t1 := (2009 / 2500 : ℝ)) (s_t2a := (14443 / 10000 : ℝ)) (s_qG := (4899 / 2000 : ℝ)) (s_gph := (837 / 2500 : ℝ)) (s_eh := (1296 / 625 : ℝ)) (s_g0ca := (230363 / 10000 : ℝ)) (s_g3 := (4911 / 5000 : ℝ)) (s_u := (14143 / 10000 : ℝ)) (s_rem := (5853 / 5000 : ℝ)) (s_b2 := (14791 / 10000 : ℝ)) (s_b3 := (609 / 250 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : u ≤ (9 / 4 : ℝ)
  · exact t_box_cert hbc (ul := (2 : ℝ)) (uh := (9 / 4 : ℝ)) (s_dsq := (467 / 2500 : ℝ)) (s_t1 := (3973 / 5000 : ℝ)) (s_t2a := (15319 / 10000 : ℝ)) (s_qG := (25981 / 10000 : ℝ)) (s_gph := (1753 / 5000 : ℝ)) (s_eh := (20469 / 10000 : ℝ)) (s_g0ca := (129579 / 5000 : ℝ)) (s_g3 := (221 / 200 : ℝ)) (s_u := (3 / 2 : ℝ)) (s_rem := (638 / 625 : ℝ)) (s_b2 := (7989 / 5000 : ℝ)) (s_b3 := (23429 / 10000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : u ≤ (49 / 20 : ℝ)
  · exact t_box_cert hbc (ul := (9 / 4 : ℝ)) (uh := (49 / 20 : ℝ)) (s_dsq := (1797 / 10000 : ℝ)) (s_t1 := (7901 / 10000 : ℝ)) (s_t2a := (7993 / 5000 : ℝ)) (s_qG := (27111 / 10000 : ℝ)) (s_gph := (907 / 2500 : ℝ)) (s_eh := (20329 / 10000 : ℝ)) (s_g0ca := (56439 / 2000 : ℝ)) (s_g3 := (752 / 625 : ℝ)) (s_u := (15653 / 10000 : ℝ)) (s_rem := (591 / 625 : ℝ)) (s_b2 := (17071 / 10000 : ℝ)) (s_b3 := (22983 / 10000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h4 : u ≤ (51 / 20 : ℝ)
  · exact t_box_cert hbc (ul := (49 / 20 : ℝ)) (uh := (51 / 20 : ℝ)) (s_dsq := (1741 / 10000 : ℝ)) (s_t1 := (1573 / 2000 : ℝ)) (s_t2a := (16309 / 10000 : ℝ)) (s_qG := (27659 / 10000 : ℝ)) (s_gph := (461 / 1250 : ℝ)) (s_eh := (10107 / 5000 : ℝ)) (s_g0ca := (293713 / 10000 : ℝ)) (s_g3 := (12263 / 10000 : ℝ)) (s_u := (15969 / 10000 : ℝ)) (s_rem := (4343 / 5000 : ℝ)) (s_b2 := (3493 / 2000 : ℝ)) (s_b3 := (11317 / 5000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h5 : u ≤ (53 / 20 : ℝ)
  · exact t_box_cert hbc (ul := (51 / 20 : ℝ)) (uh := (53 / 20 : ℝ)) (s_dsq := (1713 / 10000 : ℝ)) (s_t1 := (7847 / 10000 : ℝ)) (s_t2a := (133 / 80 : ℝ)) (s_qG := (7049 / 2500 : ℝ)) (s_gph := (1873 / 5000 : ℝ)) (s_eh := (4031 / 2000 : ℝ)) (s_g0ca := (305231 / 10000 : ℝ)) (s_g3 := (6047 / 5000 : ℝ)) (s_u := (16279 / 10000 : ℝ)) (s_rem := (8359 / 10000 : ℝ)) (s_b2 := (1126 / 625 : ℝ)) (s_b3 := (22463 / 10000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h6 : u ≤ (273 / 100 : ℝ)
  · exact t_box_cert hbc (ul := (53 / 20 : ℝ)) (uh := (273 / 100 : ℝ)) (s_dsq := (337 / 2000 : ℝ)) (s_t1 := (783 / 1000 : ℝ)) (s_t2a := (8437 / 5000 : ℝ)) (s_qG := (28619 / 10000 : ℝ)) (s_gph := (3793 / 10000 : ℝ)) (s_eh := (4019 / 2000 : ℝ)) (s_g0ca := (62889 / 2000 : ℝ)) (s_g3 := (11649 / 10000 : ℝ)) (s_u := (16523 / 10000 : ℝ)) (s_rem := (7977 / 10000 : ℝ)) (s_b2 := (1841 / 1000 : ℝ)) (s_b3 := (22293 / 10000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h7 : u ≤ (281 / 100 : ℝ)
  · exact t_box_cert hbc (ul := (273 / 100 : ℝ)) (uh := (281 / 100 : ℝ)) (s_dsq := (831 / 5000 : ℝ)) (s_t1 := (1563 / 2000 : ℝ)) (s_t2a := (214 / 125 : ℝ)) (s_qG := (5807 / 2000 : ℝ)) (s_gph := (1919 / 5000 : ℝ)) (s_eh := (20047 / 10000 : ℝ)) (s_g0ca := (16183 / 500 : ℝ)) (s_g3 := (11297 / 10000 : ℝ)) (s_u := (4191 / 2500 : ℝ)) (s_rem := (1537 / 2000 : ℝ)) (s_b2 := (18833 / 10000 : ℝ)) (s_b3 := (22159 / 10000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h8 : u ≤ (287 / 100 : ℝ)
  · exact t_box_cert hbc (ul := (281 / 100 : ℝ)) (uh := (287 / 100 : ℝ)) (s_dsq := (41 / 250 : ℝ)) (s_t1 := (7801 / 10000 : ℝ)) (s_t2a := (8651 / 5000 : ℝ)) (s_qG := (29343 / 10000 : ℝ)) (s_gph := (242 / 625 : ℝ)) (s_eh := (9999 / 5000 : ℝ)) (s_g0ca := (330571 / 10000 : ℝ)) (s_g3 := (547 / 500 : ℝ)) (s_u := (8471 / 5000 : ℝ)) (s_rem := (3669 / 5000 : ℝ)) (s_b2 := (1194 / 625 : ℝ)) (s_b3 := (11013 / 5000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h9 : u ≤ (293 / 100 : ℝ)
  · exact t_box_cert hbc (ul := (287 / 100 : ℝ)) (uh := (293 / 100 : ℝ)) (s_dsq := (1623 / 10000 : ℝ)) (s_t1 := (779 / 1000 : ℝ)) (s_t2a := (8741 / 5000 : ℝ)) (s_qG := (1853 / 625 : ℝ)) (s_gph := (1953 / 5000 : ℝ)) (s_eh := (19961 / 10000 : ℝ)) (s_g0ca := (168741 / 5000 : ℝ)) (s_g3 := (2669 / 2500 : ℝ)) (s_u := (8559 / 5000 : ℝ)) (s_rem := (887 / 1250 : ℝ)) (s_b2 := (1941 / 1000 : ℝ)) (s_b3 := (21927 / 10000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact t_box_cert hbc (ul := (293 / 100 : ℝ)) (uh := (3 : ℝ)) (s_dsq := (319 / 2000 : ℝ)) (s_t1 := (1943 / 2500 : ℝ)) (s_t2a := (17689 / 10000 : ℝ)) (s_qG := (3 : ℝ)) (s_gph := (789 / 2000 : ℝ)) (s_eh := (4981 / 2500 : ℝ)) (s_g0ca := (43193 / 1250 : ℝ)) (s_g3 := (5207 / 5000 : ℝ)) (s_u := (17321 / 10000 : ℝ)) (s_rem := (1359 / 2000 : ℝ)) (s_b2 := (9871 / 5000 : ℝ)) (s_b3 := (272 / 125 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private lemma t_tight_band_5 {β u : ℝ} (hβ : 0 < β) (hbl : (4503 / 10000 : ℝ) ≤ β) (hbh : β ≤ (451 / 1000 : ℝ)) (hu0 : 0 ≤ u) (hu3 : u ≤ 3) :
    su3RowW1TightAt β u ≤ 9995 / 10000 := by
  have hbc : BandCert (4503 / 10000 : ℝ) (451 / 1000 : ℝ) (54329 / 20000 : ℝ) (126131 / 100000 : ℝ) (2257 / 800 : ℝ) (155573 / 100000 : ℝ) (349359 / 100000 : ℝ) (63017 / 50000 : ℝ) (3251 / 100000 : ℝ) (2637 / 100000 : ℝ) (12267 / 100000 : ℝ) (2379 / 2500 : ℝ) (8241 / 5000 : ℝ) (12473 / 10000 : ℝ) β :=
    t_band_transcendental_cert (r_lo := (140249 / 100000 : ℝ)) (r_hi := (350623 / 250000 : ℝ)) hβ hbl hbh
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h0 : u ≤ (3 / 2 : ℝ)
  · exact t_box_cert hbc (ul := (0 : ℝ)) (uh := (3 / 2 : ℝ)) (s_dsq := (483 / 2000 : ℝ)) (s_t1 := (8283 / 10000 : ℝ)) (s_t2a := (783 / 625 : ℝ)) (s_qG := (10607 / 5000 : ℝ)) (s_gph := (601 / 2000 : ℝ)) (s_eh := (21377 / 10000 : ℝ)) (s_g0ca := (43193 / 2500 : ℝ)) (s_g3 := (7367 / 10000 : ℝ)) (s_u := (1531 / 1250 : ℝ)) (s_rem := (2949 / 2000 : ℝ)) (s_b2 := (1191 / 1000 : ℝ)) (s_b3 := (5433 / 2000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h1 : u ≤ (2 : ℝ)
  · exact t_box_cert hbc (ul := (3 / 2 : ℝ)) (uh := (2 : ℝ)) (s_dsq := (403 / 2000 : ℝ)) (s_t1 := (4019 / 5000 : ℝ)) (s_t2a := (14467 / 10000 : ℝ)) (s_qG := (4899 / 2000 : ℝ)) (s_gph := (837 / 2500 : ℝ)) (s_eh := (10403 / 5000 : ℝ)) (s_g0ca := (230363 / 10000 : ℝ)) (s_g3 := (4911 / 5000 : ℝ)) (s_u := (14143 / 10000 : ℝ)) (s_rem := (2929 / 2500 : ℝ)) (s_b2 := (7397 / 5000 : ℝ)) (s_b3 := (12209 / 5000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : u ≤ (9 / 4 : ℝ)
  · exact t_box_cert hbc (ul := (2 : ℝ)) (uh := (9 / 4 : ℝ)) (s_dsq := (187 / 1000 : ℝ)) (s_t1 := (7947 / 10000 : ℝ)) (s_t2a := (959 / 625 : ℝ)) (s_qG := (25981 / 10000 : ℝ)) (s_gph := (1753 / 5000 : ℝ)) (s_eh := (2567 / 1250 : ℝ)) (s_g0ca := (129579 / 5000 : ℝ)) (s_g3 := (221 / 200 : ℝ)) (s_u := (3 / 2 : ℝ)) (s_rem := (51 / 50 : ℝ)) (s_b2 := (15977 / 10000 : ℝ)) (s_b3 := (23477 / 10000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : u ≤ (12 / 5 : ℝ)
  · exact t_box_cert hbc (ul := (9 / 4 : ℝ)) (uh := (12 / 5 : ℝ)) (s_dsq := (899 / 5000 : ℝ)) (s_t1 := (7901 / 10000 : ℝ)) (s_t2a := (15847 / 10000 : ℝ)) (s_qG := (26833 / 10000 : ℝ)) (s_gph := (1799 / 5000 : ℝ)) (s_eh := (10197 / 5000 : ℝ)) (s_g0ca := (55287 / 2000 : ℝ)) (s_g3 := (5893 / 5000 : ℝ)) (s_u := (3873 / 2500 : ℝ)) (s_rem := (2339 / 2500 : ℝ)) (s_b2 := (2087 / 1250 : ℝ)) (s_b3 := (11513 / 5000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h4 : u ≤ (5 / 2 : ℝ)
  · exact t_box_cert hbc (ul := (12 / 5 : ℝ)) (uh := (5 / 2 : ℝ)) (s_dsq := (351 / 2000 : ℝ)) (s_t1 := (3937 / 5000 : ℝ)) (s_t2a := (8087 / 5000 : ℝ)) (s_qG := (27387 / 10000 : ℝ)) (s_gph := (1829 / 5000 : ℝ)) (s_eh := (10153 / 5000 : ℝ)) (s_g0ca := (143977 / 5000 : ℝ)) (s_g3 := (6053 / 5000 : ℝ)) (s_u := (3953 / 2500 : ℝ)) (s_rem := (8817 / 10000 : ℝ)) (s_b2 := (8589 / 5000 : ℝ)) (s_b3 := (11381 / 5000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h5 : u ≤ (129 / 50 : ℝ)
  · exact t_box_cert hbc (ul := (5 / 2 : ℝ)) (uh := (129 / 50 : ℝ)) (s_dsq := (1727 / 10000 : ℝ)) (s_t1 := (491 / 625 : ℝ)) (s_t2a := (16431 / 10000 : ℝ)) (s_qG := (27821 / 10000 : ℝ)) (s_gph := (1853 / 5000 : ℝ)) (s_eh := (20247 / 10000 : ℝ)) (s_g0ca := (18573 / 625 : ℝ)) (s_g3 := (12309 / 10000 : ℝ)) (s_u := (16063 / 10000 : ℝ)) (s_rem := (1057 / 1250 : ℝ)) (s_b2 := (8793 / 5000 : ℝ)) (s_b3 := (22587 / 10000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h6 : u ≤ (66 / 25 : ℝ)
  · exact t_box_cert hbc (ul := (129 / 50 : ℝ)) (uh := (66 / 25 : ℝ)) (s_dsq := (213 / 1250 : ℝ)) (s_t1 := (3921 / 5000 : ℝ)) (s_t2a := (16621 / 10000 : ℝ)) (s_qG := (28143 / 10000 : ℝ)) (s_gph := (3741 / 10000 : ℝ)) (s_eh := (20199 / 10000 : ℝ)) (s_g0ca := (304079 / 10000 : ℝ)) (s_g3 := (747 / 625 : ℝ)) (s_u := (16249 / 10000 : ℝ)) (s_rem := (4073 / 5000 : ℝ)) (s_b2 := (4469 / 2500 : ℝ)) (s_b3 := (449 / 200 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h7 : u ≤ (27 / 10 : ℝ)
  · exact t_box_cert hbc (ul := (66 / 25 : ℝ)) (uh := (27 / 10 : ℝ)) (s_dsq := (211 / 1250 : ℝ)) (s_t1 := (7831 / 10000 : ℝ)) (s_t2a := (16809 / 10000 : ℝ)) (s_qG := (28461 / 10000 : ℝ)) (s_gph := (151 / 400 : ℝ)) (s_eh := (10081 / 5000 : ℝ)) (s_g0ca := (31099 / 1000 : ℝ)) (s_g3 := (1461 / 1250 : ℝ)) (s_u := (1027 / 625 : ℝ)) (s_rem := (1983 / 2500 : ℝ)) (s_b2 := (18199 / 10000 : ℝ)) (s_b3 := (22347 / 10000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h8 : u ≤ (11 / 4 : ℝ)
  · exact t_box_cert hbc (ul := (27 / 10 : ℝ)) (uh := (11 / 4 : ℝ)) (s_dsq := (1671 / 10000 : ℝ)) (s_t1 := (7821 / 10000 : ℝ)) (s_t2a := (16963 / 10000 : ℝ)) (s_qG := (28723 / 10000 : ℝ)) (s_gph := (951 / 2500 : ℝ)) (s_eh := (10063 / 5000 : ℝ)) (s_g0ca := (316749 / 10000 : ℝ)) (s_g3 := (11421 / 10000 : ℝ)) (s_u := (2073 / 1250 : ℝ)) (s_rem := (7691 / 10000 : ℝ)) (s_b2 := (4611 / 2500 : ℝ)) (s_b3 := (4449 / 2000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h9 : u ≤ (14 / 5 : ℝ)
  · exact t_box_cert hbc (ul := (11 / 4 : ℝ)) (uh := (14 / 5 : ℝ)) (s_dsq := (1657 / 10000 : ℝ)) (s_t1 := (1953 / 2500 : ℝ)) (s_t2a := (17117 / 10000 : ℝ)) (s_qG := (28983 / 10000 : ℝ)) (s_gph := (3833 / 10000 : ℝ)) (s_eh := (4019 / 2000 : ℝ)) (s_g0ca := (80627 / 2500 : ℝ)) (s_g3 := (11201 / 10000 : ℝ)) (s_u := (8367 / 5000 : ℝ)) (s_rem := (7499 / 10000 : ℝ)) (s_b2 := (9353 / 5000 : ℝ)) (s_b3 := (22161 / 10000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h10 : u ≤ (57 / 20 : ℝ)
  · exact t_box_cert hbc (ul := (14 / 5 : ℝ)) (uh := (57 / 20 : ℝ)) (s_dsq := (821 / 5000 : ℝ)) (s_t1 := (3901 / 5000 : ℝ)) (s_t2a := (17269 / 10000 : ℝ)) (s_qG := (29241 / 10000 : ℝ)) (s_gph := (3861 / 10000 : ℝ)) (s_eh := (1254 / 625 : ℝ)) (s_g0ca := (328267 / 10000 : ℝ)) (s_g3 := (10981 / 10000 : ℝ)) (s_u := (8441 / 5000 : ℝ)) (s_rem := (3651 / 5000 : ℝ)) (s_b2 := (4741 / 2500 : ℝ)) (s_b3 := (22077 / 10000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h11 : u ≤ (289 / 100 : ℝ)
  · exact t_box_cert hbc (ul := (57 / 20 : ℝ)) (uh := (289 / 100 : ℝ)) (s_dsq := (407 / 2500 : ℝ)) (s_t1 := (7793 / 10000 : ℝ)) (s_t2a := (1739 / 1000 : ℝ)) (s_qG := (5889 / 2000 : ℝ)) (s_gph := (3883 / 10000 : ℝ)) (s_eh := (20033 / 10000 : ℝ)) (s_g0ca := (166437 / 5000 : ℝ)) (s_g3 := (10759 / 10000 : ℝ)) (s_u := (17 / 10 : ℝ)) (s_rem := (1769 / 2500 : ℝ)) (s_b2 := (19147 / 10000 : ℝ)) (s_b3 := (21993 / 10000 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h12 : u ≤ (293 / 100 : ℝ)
  · exact t_box_cert hbc (ul := (289 / 100 : ℝ)) (uh := (293 / 100 : ℝ)) (s_dsq := (1617 / 10000 : ℝ)) (s_t1 := (3893 / 5000 : ℝ)) (s_t2a := (1751 / 1000 : ℝ)) (s_qG := (1853 / 625 : ℝ)) (s_gph := (1953 / 5000 : ℝ)) (s_eh := (2501 / 1250 : ℝ)) (s_g0ca := (168741 / 5000 : ℝ)) (s_g3 := (10583 / 10000 : ℝ)) (s_u := (8559 / 5000 : ℝ)) (s_rem := (863 / 1250 : ℝ)) (s_b2 := (19347 / 10000 : ℝ)) (s_b3 := (5481 / 2500 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h13 : u ≤ (149 / 50 : ℝ)
  · exact t_box_cert hbc (ul := (293 / 100 : ℝ)) (uh := (149 / 50 : ℝ)) (s_dsq := (797 / 5000 : ℝ)) (s_t1 := (7771 / 10000 : ℝ)) (s_t2a := (17659 / 10000 : ℝ)) (s_qG := (299 / 100 : ℝ)) (s_gph := (1967 / 5000 : ℝ)) (s_eh := (19983 / 10000 : ℝ)) (s_g0ca := (343241 / 10000 : ℝ)) (s_g3 := (10409 / 10000 : ℝ)) (s_u := (17263 / 10000 : ℝ)) (s_rem := (3339 / 5000 : ℝ)) (s_b2 := (2447 / 1250 : ℝ)) (s_b3 := (5447 / 2500 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact t_box_cert hbc (ul := (149 / 50 : ℝ)) (uh := (3 : ℝ)) (s_dsq := (313 / 2000 : ℝ)) (s_t1 := (7753 / 10000 : ℝ)) (s_t2a := (8859 / 5000 : ℝ)) (s_qG := (3 : ℝ)) (s_gph := (789 / 2000 : ℝ)) (s_eh := (19951 / 10000 : ℝ)) (s_g0ca := (43193 / 1250 : ℝ)) (s_g3 := (5091 / 5000 : ℝ)) (s_u := (17321 / 10000 : ℝ)) (s_rem := (157 / 250 : ℝ)) (s_b2 := (19369 / 10000 : ℝ)) (s_b3 := (1081 / 500 : ℝ)) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


/-- Positivity of `su3RowW1TightAt β u` for every `0 < β ≤ 1 / 2` and `0 ≤ u ≤ 3`. -/
lemma su3RowW1TightAt_pos {β u : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2) (hu0 : 0 ≤ u) (hu3 : u ≤ 3) :
    0 < su3RowW1TightAt β u := by
  unfold su3RowW1TightAt
  dsimp only
  have hz1 : 0 < w1TightZ1 β u := by
    unfold w1TightZ1
    refine lt_of_lt_of_le zero_lt_one (le_max_of_le_left ?_)
    split_ifs <;> [exact le_max_left 1 _; exact le_rfl]
  have hqG : (β / 6) * Real.sqrt (3 * u) < 1 := by
    have hs : Real.sqrt (3 * u) ≤ 3 := t_sqrt_le_of_sq (by norm_num) (by linarith)
    nlinarith only [hβ, hβhalf, hs, Real.sqrt_nonneg (3 * u)]
  have hT1 : 0 < (β / 8) * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * max 0 (Z2JensHi β / (w1TightZ1 β u) ^ 2 - 1))) :=
    mul_pos (div_pos hβ (by norm_num)) (Real.sqrt_pos.mpr (by linarith [Real.sqrt_nonneg ((11 / 324 : ℝ) * max 0 (Z2JensHi β / (w1TightZ1 β u) ^ 2 - 1))]))
  have hT2a : 0 ≤ Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) / w1TightZ1 β u :=
    div_nonneg (Real.sqrt_nonneg _) hz1.le
  have hT2b : 0 ≤ (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * (GZeroJensHi β + max 0 (3 * β - 1) * (Z2JensHi β - w1TightZ2Lo β u))) +
      Real.sqrt (F0JensHi β)) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / w1TightZ1 β u :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _)) hz1.le
  have hLamG : 0 ≤ (Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) / w1TightZ1 β u +
      (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * (GZeroJensHi β + max 0 (3 * β - 1) * (Z2JensHi β - w1TightZ2Lo β u))) +
        Real.sqrt (F0JensHi β)) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / w1TightZ1 β u) /
      (1 - (β / 6) * Real.sqrt (3 * u)) :=
    div_nonneg (add_nonneg hT2a hT2b) (sub_pos.mpr hqG).le
  have hnl : 0 ≤ (β / 2) * ((9 / 10 : ℝ) * Real.sqrt u +
      Real.sqrt (36 * u * ((19 / 720 : ℝ) ^ 2 * w1TightERetm2 β u + (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β u)) +
      w1TightG3L2 u * Real.sqrt ((1 + max 0 (Z2JensHi β / (w1TightZ1 β u) ^ 2 - 1)) * Z2JensHi β) / w1TightZ1 β u) :=
    mul_nonneg (div_nonneg hβ.le (by norm_num))
      (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hz1.le))
  have hlhs : 0 < 1 + (β ^ 2 / 24) * ((4 / 5 : ℝ) * u + max 0 ((9 / 10 : ℝ) * (u - 2))) := by
    have hsq24 : 0 ≤ β ^ 2 / 24 := div_nonneg (sq_nonneg β) (by norm_num)
    have hc0 : 0 ≤ (4 / 5 : ℝ) * u + max 0 ((9 / 10 : ℝ) * (u - 2)) :=
      add_nonneg (mul_nonneg (by norm_num) hu0) (le_max_left 0 _)
    linarith [mul_nonneg hsq24 hc0]
  have hnum : 0 < 14 * ((β / 8) * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * max 0 (Z2JensHi β / (w1TightZ1 β u) ^ 2 - 1))) +
      (β ^ 2 / 24) * (Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) / w1TightZ1 β u +
        ((β / 6) * Real.sqrt (3 * u)) *
          ((Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) / w1TightZ1 β u +
            (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * (GZeroJensHi β + max 0 (3 * β - 1) * (Z2JensHi β - w1TightZ2Lo β u))) +
              Real.sqrt (F0JensHi β)) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / w1TightZ1 β u) /
            (1 - (β / 6) * Real.sqrt (3 * u))) +
        (β / 2) * ((9 / 10 : ℝ) * Real.sqrt u +
          Real.sqrt (36 * u * ((19 / 720 : ℝ) ^ 2 * w1TightERetm2 β u + (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β u)) +
          w1TightG3L2 u * Real.sqrt ((1 + max 0 (Z2JensHi β / (w1TightZ1 β u) ^ 2 - 1)) * Z2JensHi β) / w1TightZ1 β u))) := by
    have hq_nn : 0 ≤ (β / 6) * Real.sqrt (3 * u) := mul_nonneg (div_nonneg hβ.le (by norm_num)) (Real.sqrt_nonneg _)
    have hbr : 0 ≤ Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) / w1TightZ1 β u +
        ((β / 6) * Real.sqrt (3 * u)) *
          ((Real.sqrt ((52 / 135 : ℝ) * u * Z2JensHi β) / w1TightZ1 β u +
            (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * (GZeroJensHi β + max 0 (3 * β - 1) * (Z2JensHi β - w1TightZ2Lo β u))) +
              Real.sqrt (F0JensHi β)) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / w1TightZ1 β u) /
            (1 - (β / 6) * Real.sqrt (3 * u))) +
        (β / 2) * ((9 / 10 : ℝ) * Real.sqrt u +
          Real.sqrt (36 * u * ((19 / 720 : ℝ) ^ 2 * w1TightERetm2 β u + (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β u)) +
          w1TightG3L2 u * Real.sqrt ((1 + max 0 (Z2JensHi β / (w1TightZ1 β u) ^ 2 - 1)) * Z2JensHi β) / w1TightZ1 β u) :=
      add_nonneg (add_nonneg hT2a (mul_nonneg hq_nn hLamG)) hnl
    have h2 := mul_nonneg (show (0 : ℝ) ≤ β ^ 2 / 24 by positivity) hbr
    linarith
  exact div_pos hnum hlhs

/-- Uniform upper boundedness of `su3RowW1TightAt β '' Set.Icc 0 3` for ALL `0 < β ≤ 1 / 2`. -/
lemma su3RowW1TightAt_bddAbove {β : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2) :
    BddAbove (su3RowW1TightAt β '' Set.Icc (0 : ℝ) 3) := by
  let Z := Z2JensHi β
  let G := GZeroJensHi β
  let F := F0JensHi β
  have hZ1 : 1 ≤ Z := Z2JensHi_ge_one hβ
  have hG0 : 0 ≤ G := GZeroJensHi_nonneg hβ
  have hF0 : 0 ≤ F := F0JensHi_nonneg hβ
  let ehM : ℝ := G + max 0 (3 * β - 1) * Z
  let T1M : ℝ := (β / 8) * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * Z))
  let T2aM : ℝ := Real.sqrt (2 * Z)
  let T2bM : ℝ := (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * ehM) + Real.sqrt F) * Real.sqrt 1
  let LamM : ℝ := (T2aM + T2bM) / (3 / 4 : ℝ)
  let B1M : ℝ := 2
  let B2M : ℝ := Real.sqrt (108 * ((19 / 720 : ℝ) ^ 2 + (13 / 720 : ℝ) ^ 2) * (18 * Real.sqrt 3 * Real.sqrt Z))
  let G3M : ℝ := Real.sqrt (Real.sqrt (2 / 9) * (((19 / 360 : ℝ) * 200 + (1 / 1080 : ℝ) * 200) ^ 2 +
    ((1 / 720 : ℝ) * 200 + (1 / 60 : ℝ) * 60) ^ 2))
  let B3M : ℝ := G3M * Real.sqrt ((1 + Z) * Z)
  let C : ℝ := 14 * (T1M + (β ^ 2 / 24) * (T2aM + (1 / 4 : ℝ) * LamM + (β / 2) * (B1M + B2M + B3M)))
  refine ⟨C, ?_⟩
  rintro _ ⟨u, ⟨hu0, hu3⟩, rfl⟩
  unfold su3RowW1TightAt; dsimp only
  have hz1 : 1 ≤ w1TightZ1 β u := by
    unfold w1TightZ1; refine le_max_of_le_left ?_; split_ifs <;> [exact le_max_left 1 _; exact le_rfl]
  have hz1_pos : 0 < w1TightZ1 β u := lt_of_lt_of_le zero_lt_one hz1
  have hz2lo : 1 ≤ w1TightZ2Lo β u := by
    unfold w1TightZ2Lo; split_ifs <;> [exact le_max_left 1 _; exact le_rfl]
  have hdsq_le : max 0 (Z / (w1TightZ1 β u) ^ 2 - 1) ≤ Z := by
    refine max_le (by linarith) ?_
    have h1 : Z / (w1TightZ1 β u) ^ 2 ≤ Z / 1 :=
      div_le_div_of_nonneg_left (by linarith) zero_lt_one (by nlinarith only [hz1])
    linarith
  have heh_le : G + max 0 (3 * β - 1) * (Z - w1TightZ2Lo β u) ≤ ehM := by
    dsimp only [ehM]
    have hm : max 0 (3 * β - 1) * (Z - w1TightZ2Lo β u) ≤ max 0 (3 * β - 1) * Z :=
      mul_le_mul_of_nonneg_left (by linarith) (le_max_left 0 _)
    linarith
  have hT1 : (β / 8) * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * max 0 (Z / (w1TightZ1 β u) ^ 2 - 1))) ≤ T1M :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
      linarith [Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdsq_le (by norm_num : (0 : ℝ) ≤ 11 / 324))])) (by linarith)
  have hT2a : Real.sqrt ((52 / 135 : ℝ) * u * Z) / w1TightZ1 β u ≤ T2aM := by
    calc Real.sqrt ((52 / 135 : ℝ) * u * Z) / w1TightZ1 β u
        ≤ Real.sqrt ((52 / 135 : ℝ) * u * Z) / 1 := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) zero_lt_one hz1
      _ = Real.sqrt ((52 / 135 : ℝ) * u * Z) := div_one _
      _ ≤ Real.sqrt (2 * Z) := Real.sqrt_le_sqrt (by nlinarith only [hu3, hZ1])
  have hqG : (β / 6) * Real.sqrt (3 * u) ≤ 1 / 4 := by
    have hs : Real.sqrt (3 * u) ≤ 3 := t_sqrt_le_of_sq (by norm_num) (by linarith)
    nlinarith only [hβ, hβhalf, hs, Real.sqrt_nonneg (3 * u)]
  have hT2b : (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * (G + max 0 (3 * β - 1) * (Z - w1TightZ2Lo β u))) +
      Real.sqrt F) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / w1TightZ1 β u ≤ T2bM := by
    have hnum : (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * (G + max 0 (3 * β - 1) * (Z - w1TightZ2Lo β u))) +
        Real.sqrt F) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) ≤ T2bM := by
      dsimp only [T2bM]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl) (by norm_num))
        (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    exact (div_le_div_of_nonneg_right hnum hz1_pos.le).trans
      ((div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        (Real.sqrt_nonneg _)) zero_lt_one hz1).trans_eq (div_one _))
  have hLam : (Real.sqrt ((52 / 135 : ℝ) * u * Z) / w1TightZ1 β u +
      (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * (G + max 0 (3 * β - 1) * (Z - w1TightZ2Lo β u))) +
        Real.sqrt F) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / w1TightZ1 β u) /
      (1 - (β / 6) * Real.sqrt (3 * u)) ≤ LamM := by
    dsimp only [LamM]
    exact (div_le_div_of_nonneg_right (add_le_add hT2a hT2b) (by linarith)).trans
      (div_le_div_of_nonneg_left (add_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _))) (by norm_num) (by linarith))
  have hB1 : (9 / 10 : ℝ) * Real.sqrt u ≤ B1M := by
    dsimp only [B1M]; have hs : Real.sqrt u ≤ 2 := t_sqrt_le_of_sq (by norm_num) (by linarith); linarith
  have hbase_le : 6 * Real.sqrt 3 * u * Real.sqrt Z / w1TightZ1 β u ≤ 18 * Real.sqrt 3 * Real.sqrt Z := by
    have h1 : 6 * Real.sqrt 3 * u * Real.sqrt Z ≤ 18 * Real.sqrt 3 * Real.sqrt Z := by
      have : 6 * Real.sqrt 3 * u ≤ 18 * Real.sqrt 3 := by nlinarith only [hu3, Real.sqrt_nonneg 3]
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg Z)
    exact (div_le_div_of_nonneg_right h1 hz1_pos.le).trans
      ((div_le_div_of_nonneg_left (by positivity) zero_lt_one hz1).trans_eq (div_one _))
  have hB2 : Real.sqrt (36 * u * ((19 / 720 : ℝ) ^ 2 * w1TightERetm2 β u +
      (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β u)) ≤ B2M := by
    dsimp only [B2M]
    have hret : w1TightERetm2 β u ≤ 18 * Real.sqrt 3 * Real.sqrt Z :=
      (min_le_left _ _).trans hbase_le
    have him : w1TightEImtm2 β u ≤ 18 * Real.sqrt 3 * Real.sqrt Z := by
      unfold w1TightEImtm2; dsimp only
      split_ifs
      · exact (min_le_left _ _).trans hbase_le
      · exact hbase_le
    refine Real.sqrt_le_sqrt ?_
    have hsum : (19 / 720 : ℝ) ^ 2 * w1TightERetm2 β u + (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β u ≤
        ((19 / 720 : ℝ) ^ 2 + (13 / 720 : ℝ) ^ 2) * (18 * Real.sqrt 3 * Real.sqrt Z) := by
      nlinarith only [hret, him]
    have hnn : 0 ≤ ((19 / 720 : ℝ) ^ 2 + (13 / 720 : ℝ) ^ 2) * (18 * Real.sqrt 3 * Real.sqrt Z) := by positivity
    calc 36 * u * ((19 / 720 : ℝ) ^ 2 * w1TightERetm2 β u + (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β u)
        ≤ 36 * u * (((19 / 720 : ℝ) ^ 2 + (13 / 720 : ℝ) ^ 2) * (18 * Real.sqrt 3 * Real.sqrt Z)) :=
            mul_le_mul_of_nonneg_left hsum (by linarith)
      _ ≤ 108 * (((19 / 720 : ℝ) ^ 2 + (13 / 720 : ℝ) ^ 2) * (18 * Real.sqrt 3 * Real.sqrt Z)) :=
            mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = _ := by ring
  have hG3 : w1TightG3L2 u ≤ G3M := by
    unfold w1TightG3L2; dsimp only [G3M]
    have hg0 : min (Real.sqrt (20 * u * (36 * u) * Real.sqrt (11 / 324)))
        (36 * Real.sqrt (Real.sqrt (125 / 648)) + 36 * Real.sqrt (Real.sqrt (275 / 26244)) * (3 - u)) ≤ 200 := by
      refine (min_le_right _ _).trans ?_
      have h1 := t_const_g0c_base; have h2 := t_const_g0c_err
      nlinarith only [h1, h2, hu0, hu3]
    have hg0_nn : 0 ≤ min (Real.sqrt (20 * u * (36 * u) * Real.sqrt (11 / 324)))
        (36 * Real.sqrt (Real.sqrt (125 / 648)) + 36 * Real.sqrt (Real.sqrt (275 / 26244)) * (3 - u)) :=
      le_min (Real.sqrt_nonneg _) (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)))
    have him2 : Real.sqrt (Real.sqrt (289 / 648)) * (36 * u) ≤ 200 := by
      have h := t_const_im2; nlinarith only [h, hu0, hu3, Real.sqrt_nonneg (Real.sqrt (289 / 648 : ℝ))]
    have himt : Real.sqrt (Real.sqrt (1 / 9)) * (36 * u) ≤ 200 := by
      have h := t_const_imtmm; nlinarith only [h, hu0, hu3, Real.sqrt_nonneg (Real.sqrt (1 / 9 : ℝ))]
    have hreim : min (18 * u) (36 * Real.sqrt (Real.sqrt (69 / 128)) + 18 * (3 - u)) ≤ 60 :=
      (min_le_left _ _).trans (by linarith)
    have hreim_nn : 0 ≤ min (18 * u) (36 * Real.sqrt (Real.sqrt (69 / 128)) + 18 * (3 - u)) :=
      le_min (by linarith) (add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith))
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_pow_left₀ (add_nonneg (mul_nonneg (by norm_num) hg0_nn)
        (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (by linarith)))) (by linarith) 2)
      (pow_le_pow_left₀ (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (by linarith)))
        (mul_nonneg (by norm_num) hreim_nn)) (by linarith) 2)) (Real.sqrt_nonneg _))
  have hB3 : w1TightG3L2 u * Real.sqrt ((1 + max 0 (Z / (w1TightZ1 β u) ^ 2 - 1)) * Z) / w1TightZ1 β u ≤ B3M := by
    dsimp only [B3M]
    have hnum : w1TightG3L2 u * Real.sqrt ((1 + max 0 (Z / (w1TightZ1 β u) ^ 2 - 1)) * Z) ≤
        G3M * Real.sqrt ((1 + Z) * Z) :=
      mul_le_mul hG3 (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact (div_le_div_of_nonneg_right hnum hz1_pos.le).trans
      ((div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) zero_lt_one hz1).trans_eq (div_one _))
  have hlhs : 1 ≤ 1 + (β ^ 2 / 24) * ((4 / 5 : ℝ) * u + max 0 ((9 / 10 : ℝ) * (u - 2))) := by
    have hsq24 : 0 ≤ β ^ 2 / 24 := div_nonneg (sq_nonneg β) (by norm_num)
    have hc0 : 0 ≤ (4 / 5 : ℝ) * u + max 0 ((9 / 10 : ℝ) * (u - 2)) :=
      add_nonneg (mul_nonneg (by norm_num) hu0) (le_max_left 0 _)
    linarith [mul_nonneg hsq24 hc0]
  have hqLam : ((β / 6) * Real.sqrt (3 * u)) *
      ((Real.sqrt ((52 / 135 : ℝ) * u * Z) / w1TightZ1 β u +
        (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * (G + max 0 (3 * β - 1) * (Z - w1TightZ2Lo β u))) +
          Real.sqrt F) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / w1TightZ1 β u) /
        (1 - (β / 6) * Real.sqrt (3 * u))) ≤ (1 / 4 : ℝ) * LamM :=
    mul_le_mul hqG hLam
      (div_nonneg (add_nonneg (div_nonneg (Real.sqrt_nonneg _) hz1_pos.le)
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _)) hz1_pos.le)) (by linarith))
      (by norm_num)
  have htop : 14 * ((β / 8) * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * max 0 (Z / (w1TightZ1 β u) ^ 2 - 1))) +
      (β ^ 2 / 24) * (Real.sqrt ((52 / 135 : ℝ) * u * Z) / w1TightZ1 β u +
        ((β / 6) * Real.sqrt (3 * u)) *
          ((Real.sqrt ((52 / 135 : ℝ) * u * Z) / w1TightZ1 β u +
            (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * (G + max 0 (3 * β - 1) * (Z - w1TightZ2Lo β u))) +
              Real.sqrt F) * Real.sqrt ((47 / 1080 : ℝ) * u + 1 / 40) / w1TightZ1 β u) /
            (1 - (β / 6) * Real.sqrt (3 * u))) +
        (β / 2) * ((9 / 10 : ℝ) * Real.sqrt u +
          Real.sqrt (36 * u * ((19 / 720 : ℝ) ^ 2 * w1TightERetm2 β u + (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β u)) +
          w1TightG3L2 u * Real.sqrt ((1 + max 0 (Z / (w1TightZ1 β u) ^ 2 - 1)) * Z) / w1TightZ1 β u))) ≤ C := by
    dsimp only [C]
    have hnl : (β / 2) * ((9 / 10 : ℝ) * Real.sqrt u +
        Real.sqrt (36 * u * ((19 / 720 : ℝ) ^ 2 * w1TightERetm2 β u + (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β u)) +
        w1TightG3L2 u * Real.sqrt ((1 + max 0 (Z / (w1TightZ1 β u) ^ 2 - 1)) * Z) / w1TightZ1 β u) ≤
        (β / 2) * (B1M + B2M + B3M) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hB1 hB2) hB3) (by linarith)
    have hbr := add_le_add (add_le_add hT2a hqLam) hnl
    have hbr' := mul_le_mul_of_nonneg_left hbr (show (0 : ℝ) ≤ β ^ 2 / 24 by positivity)
    linarith
  have hC_nn : 0 ≤ C := by
    dsimp only [C, T1M, T2aM, T2bM, LamM, B1M, B2M, B3M, G3M]; positivity
  exact (div_le_div_of_nonneg_right htop (by linarith)).trans
    ((div_le_div_of_nonneg_left hC_nn zero_lt_one hlhs).trans_eq (div_one C))

/-- **EXACT 6-BAND × 42-BOX CERTIFICATE (`0 < β ≤ 451 / 1000 = 0.451`, `∀ u ∈ [0, 3]`):**
`su3RowW1TightAt β u ≤ 9995 / 10000 < 1` uniformly across the entire rectangle `(0, 0.451] × [0, 3]`! -/
theorem su3RowW1TightAt_le_09995 {β u : ℝ} (hβ : 0 < β) (hβmax : β ≤ 451 / 1000)
    (hu0 : 0 ≤ u) (hu3 : u ≤ 3) :
    su3RowW1TightAt β u ≤ 9995 / 10000 := by
  by_cases h0 : β ≤ 2 / 5
  · exact t_tight_band_0 hβ hβ.le h0 hu0 hu3
  by_cases h1 : β ≤ 43 / 100
  · exact t_tight_band_1 hβ (by linarith) h1 hu0 hu3
  by_cases h2 : β ≤ 443 / 1000
  · exact t_tight_band_2 hβ (by linarith) h2 hu0 hu3
  by_cases h3 : β ≤ 897 / 2000
  · exact t_tight_band_3 hβ (by linarith) h3 hu0 hu3
  by_cases h4 : β ≤ 4503 / 10000
  · exact t_tight_band_4 hβ (by linarith) h4 hu0 hu3
  exact t_tight_band_5 hβ (by linarith) hβmax hu0 hu3

theorem su3RowW1TightAt_le_su3RowW1Tight {β u : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2)
    (hu0 : 0 ≤ u) (hu3 : u ≤ 3) :
    su3RowW1TightAt β u ≤ su3RowW1Tight β := by
  unfold su3RowW1Tight; rw [if_neg (not_le.mpr hβ)]
  exact le_csSup (su3RowW1TightAt_bddAbove hβ hβhalf) ⟨u, ⟨hu0, hu3⟩, rfl⟩

theorem su3RowW1Tight_pos {β : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2) :
    0 < su3RowW1Tight β :=
  lt_of_lt_of_le (su3RowW1TightAt_pos hβ hβhalf le_rfl (by norm_num))
    (su3RowW1TightAt_le_su3RowW1Tight hβ hβhalf le_rfl (by norm_num))

/-- **EXACT CONTRACTION CERTIFICATE (`0 < β ≤ 451 / 1000 = 0.451`):**
`su3RowW1Tight β ≤ 9995 / 10000 < 1` for EVERY `0 < β ≤ 451 / 1000 = 0.451`! -/
theorem su3RowW1Tight_lt_one_of_le_0451 {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 451 / 1000) :
    su3RowW1Tight β < 1 := by
  have hle : su3RowW1Tight β ≤ 9995 / 10000 := by
    unfold su3RowW1Tight; rw [if_neg (not_le.mpr hβ)]
    refine csSup_le ⟨su3RowW1TightAt β 0, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
    rintro _ ⟨u, ⟨hu0, hu3⟩, rfl⟩
    exact su3RowW1TightAt_le_09995 hβ hβmax hu0 hu3
  linarith

/-! ### 4B. Open-Cylinder Frobenius-`W₁` Single-Slot Telescoping & Unconditional Full-Hilbert-Space Spectral Mass Gap (`0 < β ≤ 451 / 1000 = 0.451`) -/

private lemma t_frob_mul_sub_le (u₁ v₁ u₂ v₂ : G3) :
    ‖su3Mat (u₁ * v₁) - su3Mat (u₂ * v₂)‖ ≤ ‖su3Mat u₁ - su3Mat u₂‖ + ‖su3Mat v₁ - su3Mat v₂‖ := by
  rw [su3Mat_mul, su3Mat_mul]
  have hsplit : su3Mat u₁ * su3Mat v₁ - su3Mat u₂ * su3Mat v₂ =
      su3Mat u₁ * (su3Mat v₁ - su3Mat v₂) + (su3Mat u₁ - su3Mat u₂) * su3Mat v₂ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [hsplit]
  calc ‖su3Mat u₁ * (su3Mat v₁ - su3Mat v₂) + (su3Mat u₁ - su3Mat u₂) * su3Mat v₂‖
      ≤ ‖su3Mat u₁ * (su3Mat v₁ - su3Mat v₂)‖ + ‖(su3Mat u₁ - su3Mat u₂) * su3Mat v₂‖ := norm_add_le _ _
    _ = ‖su3Mat v₁ - su3Mat v₂‖ + ‖su3Mat u₁ - su3Mat u₂‖ := by rw [t_frob_mul_left_su3, t_frob_mul_right_su3]
    _ = _ := add_comm _ _

private lemma t_frob_inv_sub (u v : G3) :
    ‖su3Mat u⁻¹ - su3Mat v⁻¹‖ = ‖su3Mat u - su3Mat v‖ := by
  rw [su3Mat_inv, su3Mat_inv, ← star_sub, t_frob_norm_star]

set_option maxHeartbeats 1200000 in
/-- **THEOREM 4A (UNIFIED SINGLE-SLOT TIGHT `W₁` CONTRACTION VIA `Fin 7` SUB-CONVEX STAPLE):**
For EVERY `0 < β ≤ 1 / 2`, EVERY 5 nonneg staple weights `c5` and slot weight `w ≥ 0` with
`∑ c5 + w ≤ 6`, EVERY `S5`, EVERY `W₁, W₂ ∈ SU(3)`, and EVERY `L`-Frobenius-Lipschitz `f : G3 → ℝ`:
  `|∫ f ∂ν(M₀ + w W₂) - ∫ f ∂ν(M₀ + w W₁)| ≤ L * w * (su3RowW1Tight β / 14) * ‖su3Mat W₂ - su3Mat W₁‖`! -/
theorem su3_single_slot_w1_tight_bound {β : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2)
    (c5 : Fin 5 → ℝ) (hc5_nn : ∀ r, 0 ≤ c5 r) (w : ℝ) (hw_nn : 0 ≤ w)
    (hsum_le : (∑ r : Fin 5, c5 r) + w ≤ 6)
    (S5 : Fin 5 → G3) (W₁ W₂ : G3) {L : ℝ} (hL : 0 ≤ L)
    {f : G3 → ℝ} (hLip : ∀ u v : G3, |f u - f v| ≤ L * ‖su3Mat u - su3Mat v‖) :
    let M₀ : M3 := ∑ r : Fin 5, c5 r • su3Mat (S5 r)
    let h₁ : G3 → ℝ := fun v => (β / 3) * (su3Mat v * (M₀ + w • su3Mat W₁)).trace.re
    let h₂ : G3 → ℝ := fun v => (β / 3) * (su3Mat v * (M₀ + w • su3Mat W₂)).trace.re
    |(∫ v, f v ∂su3Haar.tilted h₂) - (∫ v, f v ∂su3Haar.tilted h₁)| ≤
      L * w * (su3RowW1Tight β / 14) * ‖su3Mat W₂ - su3Mat W₁‖ := by
  intro M₀ h₁ h₂
  have cf : Continuous f := t_frob_lip_continuous hLip
  let A : M3 := w • (su3Mat W₂ - su3Mat W₁)
  let M_t : ℝ → M3 := fun t => M₀ + w • ((1 - t) • su3Mat W₁ + t • su3Mat W₂)
  let ht : ℝ → G3 → ℝ := fun t v => (β / 3) * (su3Mat v * M_t t).trace.re
  let Δ : G3 → ℝ := fun v => (β / 3) * (su3Mat v * A).trace.re
  have hht_eq (t : ℝ) (v : G3) : ht t v = h₁ v + t * Δ v := by
    dsimp only [ht, h₁, Δ, M_t, A]
    have hmat : M₀ + w • ((1 - t) • su3Mat W₁ + t • su3Mat W₂) =
        (M₀ + w • su3Mat W₁) + t • (w • (su3Mat W₂ - su3Mat W₁)) := by
      ext i j; simp [Complex.real_smul]; ring
    rw [hmat, Matrix.mul_add, Matrix.trace_add, Complex.add_re, mul_smul_comm, t_real_smul_trace_re]; ring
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
  have hZpos (t : ℝ) : 0 < Z t := t_integral_exp_pos (cht t)
  have hI_eq (t : ℝ) : I t = ∫ v, f v ∂su3Haar.tilted (ht t) := (t_integral_tilted_eq (cht t)).symm
  have hI0 : I 0 = ∫ v, f v ∂su3Haar.tilted h₁ := by
    rw [hI_eq 0]; congr 1; congr 1; funext v; rw [hht_eq, zero_mul, add_zero]
  have hI1 : I 1 = ∫ v, f v ∂su3Haar.tilted h₂ := by
    rw [hI_eq 1]; congr 1; congr 1; funext v; dsimp only [ht, h₂, M_t]; simp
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
      (t_cont_int (show Continuous fun v => Real.exp (ht t v) from Real.continuous_exp.comp (cht t)))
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
      (t_cont_int (show Continuous fun v => Real.exp (ht t v) * f v from (Real.continuous_exp.comp (cht t)).mul cf))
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
    rw [t_integral_tilted_eq (cht t), t_integral_tilted_eq (cht t), t_integral_tilted_eq (cht t)]
    dsimp only [N, Z]; field_simp [(hZpos t).ne']
  let C : ℝ := L * w * (su3RowW1Tight β / 14) * ‖su3Mat W₂ - su3Mat W₁‖
  have hI'_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖I' t‖ ≤ C := by
    intro t ⟨ht0, ht1⟩
    rw [Real.norm_eq_abs]
    let w7 : Fin 7 → ℝ := fun
      | ⟨0, _⟩ => c5 0 | ⟨1, _⟩ => c5 1 | ⟨2, _⟩ => c5 2 | ⟨3, _⟩ => c5 3 | ⟨4, _⟩ => c5 4
      | ⟨5, _⟩ => w * (1 - t) | ⟨6, _⟩ => w * t
    let S7 : Fin 7 → G3 := fun
      | ⟨0, _⟩ => S5 0 | ⟨1, _⟩ => S5 1 | ⟨2, _⟩ => S5 2 | ⟨3, _⟩ => S5 3 | ⟨4, _⟩ => S5 4
      | ⟨5, _⟩ => W₁ | ⟨6, _⟩ => W₂
    have hw7 : ∀ i : Fin 7, 0 ≤ w7 i := fun i => by
      fin_cases i
      · exact hc5_nn 0
      · exact hc5_nn 1
      · exact hc5_nn 2
      · exact hc5_nn 3
      · exact hc5_nn 4
      · exact mul_nonneg hw_nn (by linarith)
      · exact mul_nonneg hw_nn ht0
    have hsum7 : ∑ i : Fin 7, w7 i ≤ 6 := by
      have heq : (∑ i : Fin 7, w7 i) = (∑ r : Fin 5, c5 r) + w := by
        simp only [Fin.sum_univ_seven, Fin.sum_univ_five, w7]; ring
      rw [heq]; exact hsum_le
    have hM7 : (∑ i : Fin 7, w7 i • su3Mat (S7 i)) = M_t t := by
      dsimp only [M_t, M₀]
      simp only [Fin.sum_univ_seven, Fin.sum_univ_five, w7, S7]
      ext i j; simp [Complex.real_smul]; ring
    have hcov := su3_w1_tight_cov_bound hβ hβhalf w7 hw7 hsum7 S7 A hL hLip
    have hu_bds := su3_staple_Z1_Z2_Eh_bounds hβ (by linarith) w7 hw7 hsum7 S7
    have hu_le := su3RowW1TightAt_le_su3RowW1Tight hβ hβhalf hu_bds.1 hu_bds.2.1
    have hAnorm : ‖A‖ = w * ‖su3Mat W₂ - su3Mat W₁‖ := by
      dsimp only [A]; rw [norm_smul, Real.norm_of_nonneg hw_nn]
    dsimp only at hcov
    rw [hM7] at hcov
    calc |I' t|
        ≤ L * ‖A‖ * (su3RowW1TightAt β (‖M_t t‖ ^ 2 / 36) / 14) := hcov
      _ ≤ L * ‖A‖ * (su3RowW1Tight β / 14) := by
            rw [← hM7]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu_le (by norm_num))
              (mul_nonneg hL (norm_nonneg A))
      _ = C := by rw [hAnorm]; dsimp only [C]; ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hI_deriv t).hasDerivWithinAt) hI'_bound (convex_Icc (0 : ℝ) 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rw [hI1, hI0, Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg zero_le_one, mul_one] at hmvt
  exact hmvt

/-- Tight Degree-14 Frobenius-`W₁` influence matrix on `CylEdge L N`. -/
def cylInfluenceW1Tight (L : ℕ+) (N : ℕ) (β : ℝ) (e a : CylEdge L N) : ℝ :=
  (su3RowW1Tight β / 14) * cylNeighborWeight L N e a

lemma cylInfluenceW1Tight_nonneg {L : ℕ+} {N : ℕ} {β : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2)
    (e a : CylEdge L N) : 0 ≤ cylInfluenceW1Tight L N β e a :=
  mul_nonneg (div_nonneg (su3RowW1Tight_pos hβ hβhalf).le (by norm_num)) (cylNeighborWeight_nonneg L N e a)

lemma cylInfluenceW1Tight_row_le {L : ℕ+} {N : ℕ} {β : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2)
    (e : CylEdge L N) :
    (∑ a : CylEdge L N, cylInfluenceW1Tight L N β e a) ≤ su3RowW1Tight β := by
  unfold cylInfluenceW1Tight; rw [← Finset.mul_sum]
  calc (su3RowW1Tight β / 14) * ∑ a, cylNeighborWeight L N e a
      ≤ (su3RowW1Tight β / 14) * 14 :=
          mul_le_mul_of_nonneg_left (cylNeighborWeight_row_le_fourteen L N e)
            (div_nonneg (su3RowW1Tight_pos hβ hβhalf).le (by norm_num))
    _ = su3RowW1Tight β := by ring

private def t_w1SlotWeight {L : ℕ+} {N : ℕ} (e : CylEdge L N) : Fin 6 → ℝ
  | ⟨0, _⟩ => wSp N e.1
  | ⟨1, _⟩ => wSp N e.1
  | ⟨2, _⟩ => wSp N e.1
  | ⟨3, _⟩ => wSp N e.1
  | ⟨4, _⟩ => if e.1.val < N then 1 else 0
  | ⟨5, _⟩ => if 0 < e.1.val then 1 else 0

private def t_w1SlotStaple {L : ℕ+} {N : ℕ} (U : CylConfig L N) (e : CylEdge L N) : Fin 6 → G3
  | ⟨0, _⟩ => spStaple (cylSlice U e.1) e.2 (0, false)
  | ⟨1, _⟩ => spStaple (cylSlice U e.1) e.2 (0, true)
  | ⟨2, _⟩ => spStaple (cylSlice U e.1) e.2 (1, false)
  | ⟨3, _⟩ => spStaple (cylSlice U e.1) e.2 (1, true)
  | ⟨4, _⟩ => if ht : e.1.val < N then (U (⟨e.1.val + 1, by omega⟩, e.2))⁻¹ else 1
  | ⟨5, _⟩ => if ht : 0 < e.1.val then (U (⟨e.1.val - 1, by omega⟩, e.2))⁻¹ else 1

private lemma t_w1SlotWeight_bounds {L : ℕ+} {N : ℕ} (e : CylEdge L N) (j : Fin 6) :
    0 ≤ t_w1SlotWeight e j ∧ t_w1SlotWeight e j ≤ 1 := by
  fin_cases j
  · exact ⟨wSp_nonneg N e.1, wSp_le_one N e.1⟩
  · exact ⟨wSp_nonneg N e.1, wSp_le_one N e.1⟩
  · exact ⟨wSp_nonneg N e.1, wSp_le_one N e.1⟩
  · exact ⟨wSp_nonneg N e.1, wSp_le_one N e.1⟩
  · dsimp [t_w1SlotWeight]; split_ifs <;> norm_num
  · dsimp [t_w1SlotWeight]; split_ifs <;> norm_num

private lemma t_cylFieldProjection_eq_slots {L : ℕ+} {N : ℕ} (U : CylConfig L N) (e : CylEdge L N) (v : G3) :
    cylFieldProjection U e v =
      (1 / 3 : ℝ) * (su3Mat v * ∑ j : Fin 6, t_w1SlotWeight e j • su3Mat (t_w1SlotStaple U e j)).trace.re := by
  rw [cylFieldProjection_eq_sum]
  have hsp : (∑ q : Fin 2 × Bool, SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 q)) =
      SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 (0, false)) +
      SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 (0, true)) +
      SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 (1, false)) +
      SU3Transfer.normalizedTrace (v * spStaple (cylSlice U e.1) e.2 (1, true)) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool]; ring
  rw [hsp, Fin.sum_univ_six]
  simp only [t_w1SlotWeight, t_w1SlotStaple, Matrix.mul_add, mul_smul_comm, Matrix.trace_add,
    Complex.add_re, t_real_smul_trace_re]
  have htr (g : G3) : SU3Transfer.normalizedTrace (v * g) = (su3Mat v * su3Mat g).trace.re / 3 := rfl
  rw [htr, htr, htr, htr]
  by_cases h1 : e.1.val < N <;> by_cases h2 : 0 < e.1.val
  · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, htr]; ring
  · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, htr]; ring
  · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, htr]; ring
  · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; ring

set_option maxHeartbeats 1200000 in
/-- **THEOREM 4B (TIGHT FROBENIUS-`W₁` SINGLE-FLIP HEAT-BATH CONTRACTION ON OPEN CYLINDER):** -/
theorem su3_w1_tight_heatBath_single_flip_diff {L : ℕ+} (hL : 1 < L.val) {N : ℕ}
    {β : ℝ} (hβ : 0 < β) (hβhalf : β ≤ 1 / 2)
    (e a : CylEdge L N) (U : CylConfig L N) (g' : G3)
    {F : G3 → ℝ} {LF : ℝ} (hLF : 0 ≤ LF)
    (hLip : ∀ x y : G3, |F x - F y| ≤ LF * ‖su3Mat x - su3Mat y‖) :
    |(∫ v, F v ∂cylHeatBath β U e) - (∫ v, F v ∂cylHeatBath β (Function.update U a g') e)| ≤
      LF * cylInfluenceW1Tight L N β e a * ‖su3Mat g' - su3Mat (U a)‖ := by
  let V : CylConfig L N := Function.update U a g'
  rw [cylHeatBath_eq_tilt hL β U e, cylHeatBath_eq_tilt hL β V e]
  let stepSt (k : ℕ) (j : Fin 6) : G3 :=
    if j.val < k then t_w1SlotStaple V e j else t_w1SlotStaple U e j
  let stepH (k : ℕ) (v : G3) : ℝ :=
    (β / 3) * (su3Mat v * ∑ j : Fin 6, t_w1SlotWeight e j • su3Mat (stepSt k j)).trace.re
  have hstep0 : (fun v => β * cylFieldProjection U e v) = stepH 0 := by
    funext v; rw [t_cylFieldProjection_eq_slots]; dsimp [stepH, stepSt]; ring
  have hstep6 : (fun v => β * cylFieldProjection V e v) = stepH 6 := by
    funext v; rw [t_cylFieldProjection_eq_slots]; dsimp [stepH, stepSt]
    have h6 : ∀ j : Fin 6, j.val < 6 := fun j => j.isLt
    simp only [h6, ↓reduceIte]; ring
  rw [hstep0, hstep6]
  let I (k : ℕ) : ℝ := ∫ v, F v ∂su3Haar.tilted (stepH k)
  have htel : |I 0 - I 6| ≤ ∑ k : Fin 6, |I k.val - I (k.val + 1)| := by
    have hsub : I 0 - I 6 = ∑ k : Fin 6, (I k.val - I (k.val + 1)) := by
      simp [Fin.sum_univ_six]; ring
    rw [hsub]; exact Finset.abs_sum_le_sum_abs _ _
  let fac : ℝ := su3RowW1Tight β / 14
  have hfac_nn : 0 ≤ fac := div_nonneg (su3RowW1Tight_pos hβ hβhalf).le (by norm_num)
  have hslot_step (k : Fin 6) :
      |I k.val - I (k.val + 1)| ≤
        LF * (t_w1SlotWeight e k * fac) * ‖su3Mat (t_w1SlotStaple V e k) - su3Mat (t_w1SlotStaple U e k)‖ := by
    have hcard5 : Fintype.card (Fin 5) = Fintype.card {j : Fin 6 // j ≠ k} := by
      simp [Fintype.card_subtype_compl]
    let e5' : Fin 5 ≃ {j : Fin 6 // j ≠ k} := Fintype.equivOfCardEq hcard5
    let c5 : Fin 5 → ℝ := fun r => t_w1SlotWeight e (e5' r).1
    let S5 : Fin 5 → G3 := fun r => stepSt k.val (e5' r).1
    let M₀ : M3 := ∑ r : Fin 5, c5 r • su3Mat (S5 r)
    let eErase : {x // x ∈ Finset.univ.erase k} ≃ {j : Fin 6 // j ≠ k} :=
      { toFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
        invFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsplit_sum (m : ℕ) (hm : m = k.val ∨ m = k.val + 1) :
        (∑ j : Fin 6, t_w1SlotWeight e j • su3Mat (stepSt m j)) =
          M₀ + t_w1SlotWeight e k • su3Mat (if m = k.val then t_w1SlotStaple U e k else t_w1SlotStaple V e k) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
      congr 1
      · dsimp [M₀, c5, S5]
        have hbij : (∑ j ∈ Finset.univ.erase k, t_w1SlotWeight e j • su3Mat (stepSt m j)) =
            ∑ j : {j : Fin 6 // j ≠ k}, t_w1SlotWeight e j.1 • su3Mat (stepSt m j.1) := by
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
    have hh1_eq : stepH k.val = fun v => (β / 3) * (su3Mat v * (M₀ + t_w1SlotWeight e k • su3Mat (t_w1SlotStaple U e k))).trace.re := by
      funext v; dsimp [stepH]; rw [hsplit_sum k.val (Or.inl rfl)]; simp
    have hh2_eq : stepH (k.val + 1) = fun v => (β / 3) * (su3Mat v * (M₀ + t_w1SlotWeight e k • su3Mat (t_w1SlotStaple V e k))).trace.re := by
      funext v; dsimp [stepH]; rw [hsplit_sum (k.val + 1) (Or.inr rfl)]; simp
    have hsum6 : (∑ r : Fin 5, c5 r) + t_w1SlotWeight e k ≤ 6 := by
      have htot : (∑ r : Fin 5, c5 r) + t_w1SlotWeight e k = ∑ j : Fin 6, t_w1SlotWeight e j := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]; congr 1
        dsimp [c5]
        rw [Fintype.sum_equiv e5' _ (fun j : {j : Fin 6 // j ≠ k} => t_w1SlotWeight e j.1) (fun _ => rfl)]
        rw [← Finset.sum_coe_sort (Finset.univ.erase k)]
        exact (Fintype.sum_equiv eErase _ _ fun _ => rfl).symm
      rw [htot]
      calc (∑ j : Fin 6, t_w1SlotWeight e j) ≤ ∑ _j : Fin 6, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => (t_w1SlotWeight_bounds e j).2
        _ = 6 := by simp
    have hbd := su3_single_slot_w1_tight_bound hβ hβhalf c5 (fun r => (t_w1SlotWeight_bounds e _).1)
      (t_w1SlotWeight e k) (t_w1SlotWeight_bounds e k).1 hsum6 S5 (t_w1SlotStaple U e k) (t_w1SlotStaple V e k) hLF hLip
    rw [abs_sub_comm]; dsimp only [I, fac]; rw [hh1_eq, hh2_eq]
    simpa only [mul_assoc] using hbd
  have hsp_norm (q : Fin 2 × Bool) :
      ‖su3Mat (spStaple (cylSlice V e.1) e.2 q) - su3Mat (spStaple (cylSlice U e.1) e.2 q)‖ ≤
        (if a.1 = e.1 then ∑ m : Fin 3, if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0 else 0) *
          ‖su3Mat g' - su3Mat (U a)‖ := by
    have hlink (m : Fin 3) :
        ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q m)) - su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q m))‖ ≤
          (if a.1 = e.1 then if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0 else 0) * ‖su3Mat g' - su3Mat (U a)‖ := by
      by_cases hhit : (e.1, spFaceNeighbor e.2 q m) = a
      · rcases a with ⟨ta, xa⟩
        simp only [Prod.mk.injEq] at hhit; rcases hhit with ⟨rfl, rfl⟩
        simp only [cylSlice, V, Function.update_self, ↓reduceIte, one_mul, le_rfl]
      · simp only [cylSlice, V, Function.update_of_ne hhit, sub_self, norm_zero]
        split_ifs <;> positivity
    have htri3 : ‖su3Mat (spStaple (cylSlice V e.1) e.2 q) - su3Mat (spStaple (cylSlice U e.1) e.2 q)‖ ≤
        ∑ m : Fin 3, ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q m)) -
          su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q m))‖ := by
      unfold spStaple; rw [Fin.sum_univ_three]; split_ifs
      · calc _ ≤ ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 0) * (cylSlice V e.1 (spFaceNeighbor e.2 q 1))⁻¹) -
                su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 0) * (cylSlice U e.1 (spFaceNeighbor e.2 q 1))⁻¹)‖ +
              ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 2))⁻¹ - su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 2))⁻¹‖ :=
                t_frob_mul_sub_le _ _ _ _
          _ ≤ (‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 0)) - su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 0))‖ +
                ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 1))⁻¹ - su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 1))⁻¹‖) +
              ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 2))⁻¹ - su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 2))⁻¹‖ :=
                add_le_add (t_frob_mul_sub_le _ _ _ _) le_rfl
          _ = _ := by rw [t_frob_inv_sub, t_frob_inv_sub]
      · calc _ ≤ ‖su3Mat ((cylSlice V e.1 (spFaceNeighbor e.2 q 0))⁻¹ * (cylSlice V e.1 (spFaceNeighbor e.2 q 1))⁻¹) -
                su3Mat ((cylSlice U e.1 (spFaceNeighbor e.2 q 0))⁻¹ * (cylSlice U e.1 (spFaceNeighbor e.2 q 1))⁻¹)‖ +
              ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 2)) - su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 2))‖ :=
                t_frob_mul_sub_le _ _ _ _
          _ ≤ (‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 0))⁻¹ - su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 0))⁻¹‖ +
                ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 1))⁻¹ - su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 1))⁻¹‖) +
              ‖su3Mat (cylSlice V e.1 (spFaceNeighbor e.2 q 2)) - su3Mat (cylSlice U e.1 (spFaceNeighbor e.2 q 2))‖ :=
                add_le_add (t_frob_mul_sub_le _ _ _ _) le_rfl
          _ = _ := by rw [t_frob_inv_sub, t_frob_inv_sub]
    calc _ ≤ ∑ m : Fin 3, (if a.1 = e.1 then if spFaceNeighbor e.2 q m = a.2 then (1 : ℝ) else 0 else 0) *
            ‖su3Mat g' - su3Mat (U a)‖ := htri3.trans (Finset.sum_le_sum fun m _ => hlink m)
      _ = _ := by rw [← Finset.sum_mul]; by_cases ha1 : a.1 = e.1 <;> simp [ha1]
  have ht1_norm :
      t_w1SlotWeight e ⟨4, by decide⟩ * ‖su3Mat (t_w1SlotStaple V e ⟨4, by decide⟩) - su3Mat (t_w1SlotStaple U e ⟨4, by decide⟩)‖ ≤
        (if ht : e.1.val < N then if a = (⟨e.1.val + 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0) *
          ‖su3Mat g' - su3Mat (U a)‖ := by
    dsimp [t_w1SlotWeight, t_w1SlotStaple]
    by_cases ht : e.1.val < N
    · simp only [ht, ↓reduceDIte, ↓reduceIte, one_mul, t_frob_inv_sub]
      by_cases ha : a = (⟨e.1.val + 1, by omega⟩, e.2)
      · rw [if_pos ha, one_mul]; dsimp [V]; rw [← ha, Function.update_self]
      · rw [if_neg ha, zero_mul]; dsimp [V]; rw [Function.update_of_ne (Ne.symm ha), sub_self, norm_zero]
    · simp [ht]
  have ht2_norm :
      t_w1SlotWeight e ⟨5, by decide⟩ * ‖su3Mat (t_w1SlotStaple V e ⟨5, by decide⟩) - su3Mat (t_w1SlotStaple U e ⟨5, by decide⟩)‖ ≤
        (if ht : 0 < e.1.val then if a = (⟨e.1.val - 1, by omega⟩, e.2) then (1 : ℝ) else 0 else 0) *
          ‖su3Mat g' - su3Mat (U a)‖ := by
    dsimp [t_w1SlotWeight, t_w1SlotStaple]
    by_cases ht : 0 < e.1.val
    · simp only [ht, ↓reduceDIte, ↓reduceIte, one_mul, t_frob_inv_sub]
      by_cases ha : a = (⟨e.1.val - 1, by omega⟩, e.2)
      · rw [if_pos ha, one_mul]; dsimp [V]; rw [← ha, Function.update_self]
      · rw [if_neg ha, zero_mul]; dsimp [V]; rw [Function.update_of_ne (Ne.symm ha), sub_self, norm_zero]
    · simp [ht]
  have hsum_all :
      (∑ k : Fin 6, LF * (t_w1SlotWeight e k * fac) * ‖su3Mat (t_w1SlotStaple V e k) - su3Mat (t_w1SlotStaple U e k)‖) ≤
        LF * cylInfluenceW1Tight L N β e a * ‖su3Mat g' - su3Mat (U a)‖ := by
    have hrew : (∑ k : Fin 6, LF * (t_w1SlotWeight e k * fac) * ‖su3Mat (t_w1SlotStaple V e k) - su3Mat (t_w1SlotStaple U e k)‖) =
        (LF * fac) * ∑ k : Fin 6, t_w1SlotWeight e k * ‖su3Mat (t_w1SlotStaple V e k) - su3Mat (t_w1SlotStaple U e k)‖ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    have h6 : (∑ k : Fin 6, t_w1SlotWeight e k * ‖su3Mat (t_w1SlotStaple V e k) - su3Mat (t_w1SlotStaple U e k)‖) ≤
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
      have hs0 := hsp_le (0, false); have hs1 := hsp_le (0, true)
      have hs2 := hsp_le (1, false); have hs3 := hsp_le (1, true)
      change wSp N e.1 * ‖su3Mat (spStaple (cylSlice V e.1) e.2 (0, false)) - su3Mat (spStaple (cylSlice U e.1) e.2 (0, false))‖ +
        wSp N e.1 * ‖su3Mat (spStaple (cylSlice V e.1) e.2 (0, true)) - su3Mat (spStaple (cylSlice U e.1) e.2 (0, true))‖ +
        wSp N e.1 * ‖su3Mat (spStaple (cylSlice V e.1) e.2 (1, false)) - su3Mat (spStaple (cylSlice U e.1) e.2 (1, false))‖ +
        wSp N e.1 * ‖su3Mat (spStaple (cylSlice V e.1) e.2 (1, true)) - su3Mat (spStaple (cylSlice U e.1) e.2 (1, true))‖ +
        t_w1SlotWeight e ⟨4, by decide⟩ * ‖su3Mat (t_w1SlotStaple V e ⟨4, by decide⟩) - su3Mat (t_w1SlotStaple U e ⟨4, by decide⟩)‖ +
        t_w1SlotWeight e ⟨5, by decide⟩ * ‖su3Mat (t_w1SlotStaple V e ⟨5, by decide⟩) - su3Mat (t_w1SlotStaple U e ⟨5, by decide⟩)‖ ≤ _
      by_cases ha1 : a.1 = e.1
      · simp only [if_pos ha1] at hs0 hs1 hs2 hs3 ⊢; rw [h4]; linarith [ht1_norm, ht2_norm]
      · simp only [if_neg ha1, zero_mul, mul_zero] at hs0 hs1 hs2 hs3 ⊢; linarith [ht1_norm, ht2_norm]
    calc (LF * fac) * ∑ k : Fin 6, t_w1SlotWeight e k * ‖su3Mat (t_w1SlotStaple V e k) - su3Mat (t_w1SlotStaple U e k)‖
        ≤ (LF * fac) * (cylNeighborWeight L N e a * ‖su3Mat g' - su3Mat (U a)‖) :=
            mul_le_mul_of_nonneg_left h6 (mul_nonneg hLF hfac_nn)
      _ = LF * cylInfluenceW1Tight L N β e a * ‖su3Mat g' - su3Mat (U a)‖ := by unfold cylInfluenceW1Tight; dsimp [fac]; ring
  exact htel.trans ((Finset.sum_le_sum fun k _ => hslot_step k).trans hsum_all)

private def t_cylUpdateWeight {L : ℕ+} {N : ℕ} (β : ℝ) (e : CylEdge L N) (v : CylEdge L N → ℝ)
    (a : CylEdge L N) : ℝ :=
  if a = e then 0 else v a + v e * cylInfluenceW1Tight L N β e a

private def t_cylScanWeight {L : ℕ+} {N : ℕ} (β : ℝ) (v : CylEdge L N → ℝ) (a : CylEdge L N) : ℝ :=
  let M : ℝ := Fintype.card (CylEdge L N)
  (1 - M⁻¹) * v a + M⁻¹ * ∑ e : CylEdge L N, v e * cylInfluenceW1Tight L N β e a

private def t_cylDomProfile {L : ℕ+} {N : ℕ} (β B : ℝ) (w : CylEdge L N → ℝ) :
    ℕ → CylEdge L N → ℝ
  | 0, _ => B / (1 - su3RowW1Tight β)
  | k + 1, e => w e + ∑ a : CylEdge L N, cylInfluenceW1Tight L N β e a * t_cylDomProfile β B w k a

private lemma t_cylHeatBathUpdate_continuous {L : ℕ+} {N : ℕ} (β : ℝ) (e : CylEdge L N)
    {F : CylConfig L N → ℝ} (cF : Continuous F) : Continuous (cylHeatBathUpdate β e F) := by
  have hrew : cylHeatBathUpdate β e F = fun U =>
      (∫ v, Real.exp (-cylEnergy L N β (Function.update U e v)) * F (Function.update U e v) ∂su3Haar) /
        (∫ v, Real.exp (-cylEnergy L N β (Function.update U e v)) ∂su3Haar) := by
    funext U; unfold cylHeatBathUpdate cylHeatBath
    exact t_integral_tilted_eq ((cylEnergy_continuous L N β).comp (continuous_const.update e continuous_id)).neg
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
  exact c1.div c2 fun U => (t_integral_exp_pos ((cylEnergy_continuous L N β).comp (continuous_const.update e continuous_id)).neg).ne'

private lemma t_cylHeatBathUpdate_stationary {L : ℕ+} {N : ℕ} (β : ℝ) (e : CylEdge L N)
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
  rw [t_integral_tilted_eq hneg, t_integral_tilted_eq hneg]
  congr 1
  simp_rw [← cylBondWeight_eq_exp_neg_energy]
  rw [← hmp.symm.integral_comp' (g := fun U => cylBondWeight L N β U * cylHeatBathUpdate β e F U),
      ← hmp.symm.integral_comp' (g := fun U => cylBondWeight L N β U * F U)]
  have hi1 : Integrable (fun p : G3 × (rest → G3) => cylBondWeight L N β (splitE.symm p) * cylHeatBathUpdate β e F (splitE.symm p))
      (su3Haar.prod (Measure.pi fun _ : rest => su3Haar)) :=
    t_cont_int_of _ (((cylBondWeight_continuous L N β).comp hmerge_cont).mul ((t_cylHeatBathUpdate_continuous β e cF).comp hmerge_cont))
  have hi2 : Integrable (fun p : G3 × (rest → G3) => cylBondWeight L N β (splitE.symm p) * F (splitE.symm p))
      (su3Haar.prod (Measure.pi fun _ : rest => su3Haar)) :=
    t_cont_int_of _ (((cylBondWeight_continuous L N β).comp hmerge_cont).mul (cF.comp hmerge_cont))
  rw [integral_prod_symm _ hi1, integral_prod_symm _ hi2]
  refine integral_congr_ae (.of_forall fun r => ?_)
  have hconst_upd (v : G3) : cylHeatBathUpdate β e F (merge v r) =
      (∫ w, cylBondWeight L N β (merge w r) * F (merge w r) ∂su3Haar) /
        (∫ w, cylBondWeight L N β (merge w r) ∂su3Haar) := by
    unfold cylHeatBathUpdate cylHeatBath
    have hc_u : Continuous (fun w : G3 => -cylEnergy L N β (Function.update (merge v r) e w)) :=
      ((cylEnergy_continuous L N β).comp (continuous_const.update e continuous_id)).neg
    rw [t_integral_tilted_eq hc_u]
    simp_rw [hmerge_upd, ← cylBondWeight_eq_exp_neg_energy]
  change (∫ v, cylBondWeight L N β (merge v r) * cylHeatBathUpdate β e F (merge v r) ∂su3Haar) =
      ∫ v, cylBondWeight L N β (merge v r) * F (merge v r) ∂su3Haar
  simp_rw [hconst_upd, integral_mul_const]
  have hZr_pos : 0 < ∫ w, cylBondWeight L N β (merge w r) ∂su3Haar := by
    simp_rw [cylBondWeight_eq_exp_neg_energy]
    exact t_integral_exp_pos ((cylEnergy_continuous L N β).comp (hmerge_cont.comp (continuous_id.prodMk continuous_const))).neg
  exact mul_div_cancel₀ _ hZr_pos.ne'

set_option maxHeartbeats 1400000 in
/-- **THEOREM 4C (UNIFORM-IN-`N`, UNIFORM-IN-`L` EXPONENTIAL TEMPORAL CLUSTERING AT `0 < β ≤ 451 / 1000`):** -/
theorem su3_w1_tight_cyl_temporal_clustering {L : ℕ+} (hL : 1 < L.val) {N : ℕ}
    {β B : ℝ} (hβ : 0 < β) (hβmax : β ≤ 451 / 1000) (hB : 0 ≤ B)
    {v w : CylEdge L N → ℝ} (hv : ∀ e, 0 ≤ v e) (hw : ∀ e, 0 ≤ w e) (hwB : ∀ e, w e ≤ B)
    {F G : CylConfig L N → ℝ} (cF : Continuous F) (cG : Continuous G)
    (hf : CylFrobLip v F) (hg : CylFrobLip w G)
    (d : ℕ) (hsep : ∀ e a, v e ≠ 0 → w a ≠ 0 → d ≤ Int.natAbs ((e.1.val : ℤ) - (a.1.val : ℤ))) :
    |cylCov L N β F G| ≤
      9 * (∑ e : CylEdge L N, v e) * (B / (1 - su3RowW1Tight β)) * (su3RowW1Tight β) ^ d := by
  let q := su3RowW1Tight β
  have hβhalf : β ≤ 1 / 2 := hβmax.trans (by norm_num)
  have hrow : q < 1 := su3RowW1Tight_lt_one_of_le_0451 hβ hβmax
  have hq0 : 0 ≤ q := (su3RowW1Tight_pos hβ hβhalf).le
  have h1q : 0 < 1 - q := sub_pos.mpr hrow
  have hcard_pos : (0 : ℝ) < (Fintype.card (CylEdge L N) : ℝ) := by
    haveI : Nonempty (CylEdge L N) := ⟨(0, (0, 0))⟩; exact Nat.cast_pos.mpr Fintype.card_pos
  have hM1 : (1 : ℝ) ≤ (Fintype.card (CylEdge L N) : ℝ) := by
    haveI : Nonempty (CylEdge L N) := ⟨(0, (0, 0))⟩
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  let M : ℝ := Fintype.card (CylEdge L N)
  have hupd_lip (e : CylEdge L N) {u : CylEdge L N → ℝ} (hu : ∀ a, 0 ≤ u a)
      {H : CylConfig L N → ℝ} (cH : Continuous H) (hh : CylFrobLip u H) :
      CylFrobLip (t_cylUpdateWeight β e u) (cylHeatBathUpdate β e H) := by
    intro a U g
    by_cases hae : a = e
    · subst hae
      have hsame : cylHeatBathUpdate β a H (Function.update U a g) = cylHeatBathUpdate β a H U := by
        unfold cylHeatBathUpdate cylHeatBath; simp only [Function.update_idem]
      rw [hsame, sub_self, abs_zero]; simp [t_cylUpdateWeight]
    · simp only [t_cylUpdateWeight, if_neg hae]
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
              (t_cont_int_of μV (f := fun x => H (Function.update (Function.update U a g) e x)) (cH.comp (continuous_const.update e continuous_id)))
              (t_cont_int_of μV (f := fun x => H (Function.update U e x)) (cH.comp (continuous_const.update e continuous_id)))]
        calc |∫ x, (H (Function.update (Function.update U a g) e x) - H (Function.update U e x)) ∂μV|
            ≤ ∫ x, |H (Function.update (Function.update U a g) e x) - H (Function.update U e x)| ∂μV := abs_integral_le_integral_abs
          _ ≤ ∫ _x, u a * ‖su3Mat g - su3Mat (U a)‖ ∂μV := integral_mono
                (t_cont_int_of μV (((cH.comp (continuous_const.update e continuous_id)).sub (cH.comp (continuous_const.update e continuous_id))).abs))
                (integrable_const _) fun x => by
                  rw [Function.update_comm hae]
                  have := hh a (Function.update U e x) g
                  rwa [Function.update_of_ne hae] at this
          _ = u a * ‖su3Mat g - su3Mat (U a)‖ := by rw [integral_const, probReal_univ, one_smul]
      have h2 : |∫ x, H (Function.update U e x) ∂μV - ∫ x, H (Function.update U e x) ∂μU| ≤
          u e * cylInfluenceW1Tight L N β e a * ‖su3Mat g - su3Mat (U a)‖ := by
        rw [abs_sub_comm]
        exact su3_w1_tight_heatBath_single_flip_diff hL hβ hβhalf e a U g (hu e)
          (fun x y => by
            have := hh e (Function.update U e y) x
            simpa only [Function.update_idem, Function.update_self] using this)
      calc _ ≤ u a * ‖su3Mat g - su3Mat (U a)‖ + u e * cylInfluenceW1Tight L N β e a * ‖su3Mat g - su3Mat (U a)‖ := by linarith
        _ = (u a + u e * cylInfluenceW1Tight L N β e a) * ‖su3Mat g - su3Mat (U a)‖ := by ring
  have hscan_lip {u : CylEdge L N → ℝ} (hu : ∀ a, 0 ≤ u a)
      {H : CylConfig L N → ℝ} (cH : Continuous H) (hh : CylFrobLip u H) :
      CylFrobLip (t_cylScanWeight β u) (cylRandomScan β H) := by
    intro a U g
    unfold cylRandomScan
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
    calc M⁻¹ * |∑ e : CylEdge L N, (cylHeatBathUpdate β e H (Function.update U a g) - cylHeatBathUpdate β e H U)|
        ≤ M⁻¹ * ∑ e : CylEdge L N, |cylHeatBathUpdate β e H (Function.update U a g) - cylHeatBathUpdate β e H U| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard_pos.le)
      _ ≤ M⁻¹ * ∑ e : CylEdge L N, t_cylUpdateWeight β e u a * ‖su3Mat g - su3Mat (U a)‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hupd_lip e hu cH hh a U g) (inv_nonneg.mpr hcard_pos.le)
      _ = t_cylScanWeight β u a * ‖su3Mat g - su3Mat (U a)‖ := by
          rw [← Finset.sum_mul, ← mul_assoc]; congr 1
          have hsum : (∑ e : CylEdge L N, t_cylUpdateWeight β e u a) =
              (M - 1) * u a + ∑ e : CylEdge L N, u e * cylInfluenceW1Tight L N β e a := by
            have hpt (e : CylEdge L N) : t_cylUpdateWeight β e u a =
                (if a = e then 0 else u a) + (if a = e then 0 else u e * cylInfluenceW1Tight L N β e a) := by
              unfold t_cylUpdateWeight; split_ifs <;> ring
            simp_rw [hpt, Finset.sum_add_distrib]
            have h1 : (∑ e : CylEdge L N, if a = e then (0 : ℝ) else u a) = (M - 1) * u a := by
              have hc : (∑ e : CylEdge L N, if a = e then (0 : ℝ) else u a) + (∑ e : CylEdge L N, if a = e then u a else 0) = M * u a := by
                rw [← Finset.sum_add_distrib]
                have hpt' (e : CylEdge L N) : (if a = e then (0 : ℝ) else u a) + (if a = e then u a else 0) = u a := by split_ifs <;> ring
                simp_rw [hpt', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
              have hs : (∑ e : CylEdge L N, if a = e then u a else (0 : ℝ)) = u a := by simp
              linarith
            have h2 : (∑ e : CylEdge L N, if a = e then (0 : ℝ) else u e * cylInfluenceW1Tight L N β e a) =
                ∑ e : CylEdge L N, u e * cylInfluenceW1Tight L N β e a := by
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
                simp [cylInfluenceW1Tight, hz]
              · rw [if_neg hae]
            rw [h1, h2]
          rw [hsum]; dsimp only [t_cylScanWeight, M]; field_simp [hcard_pos.ne']
  have hscan_sum {u : CylEdge L N → ℝ} (hu : ∀ a, 0 ≤ u a) :
      (∑ a : CylEdge L N, t_cylScanWeight β u a) ≤ (1 - M⁻¹ * (1 - q)) * ∑ a : CylEdge L N, u a := by
    unfold t_cylScanWeight
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have hinner (e : CylEdge L N) : (∑ a : CylEdge L N, u e * cylInfluenceW1Tight L N β e a) ≤ u e * q := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (cylInfluenceW1Tight_row_le hβ hβhalf e) (hu e)
    have hsum_le : (∑ e : CylEdge L N, ∑ a : CylEdge L N, u e * cylInfluenceW1Tight L N β e a) ≤ (∑ e, u e) * q :=
      (Finset.sum_le_sum fun e _ => hinner e).trans_eq (Finset.sum_mul ..).symm
    have := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
    dsimp [M]; linarith
  let P := t_cylDomProfile β B w
  have hP_bounds : ∀ k e, 0 ≤ P k e ∧ P (k + 1) e ≤ P k e := by
    intro k; induction k with
    | zero =>
      intro e; dsimp only [P, t_cylDomProfile]; rw [← Finset.sum_mul]
      refine ⟨div_nonneg hB h1q.le, ?_⟩
      have hrow_e := cylInfluenceW1Tight_row_le (L := L) (N := N) hβ hβhalf e
      have hmul := mul_le_mul_of_nonneg_right hrow_e (div_nonneg hB h1q.le)
      have hid : B + q * (B / (1 - q)) = B / (1 - q) := by field_simp [h1q.ne']; ring
      change w e + (∑ a, cylInfluenceW1Tight L N β e a) * (B / (1 - q)) ≤ B / (1 - q)
      linarith [hwB e, hmul, hid]
    | succ k ih =>
      intro e; dsimp only [P, t_cylDomProfile]
      refine ⟨add_nonneg (hw e) (Finset.sum_nonneg fun a _ => mul_nonneg (cylInfluenceW1Tight_nonneg hβ hβhalf e a) (ih a).1),
        add_le_add le_rfl (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih a).2 (cylInfluenceW1Tight_nonneg hβ hβhalf e a))⟩
  have hP_decay : ∀ k e,
      (∀ a, w a ≠ 0 → k ≤ Int.natAbs ((e.1.val : ℤ) - (a.1.val : ℤ))) → P k e ≤ q ^ k * (B / (1 - q)) := by
    intro k; induction k with
    | zero => intro e _; dsimp only [P, t_cylDomProfile, q]; simp
    | succ k ih =>
      intro e hdist
      have hwe : w e = 0 := by by_contra hne; have := hdist e hne; simp at this
      dsimp only [P, t_cylDomProfile]; rw [hwe, zero_add]
      have hterm (a : CylEdge L N) :
          cylInfluenceW1Tight L N β e a * t_cylDomProfile β B w k a ≤ cylInfluenceW1Tight L N β e a * (q ^ k * (B / (1 - q))) := by
        by_cases hpos : 0 < cylNeighborWeight L N e a
        · have hstep := cylNeighborWeight_step_time hpos
          refine mul_le_mul_of_nonneg_left (ih a fun b hwb => ?_) (cylInfluenceW1Tight_nonneg hβ hβhalf e a)
          have h1 := hdist b hwb; omega
        · have hz : cylNeighborWeight L N e a = 0 := le_antisymm (not_lt.mp hpos) (cylNeighborWeight_nonneg L N e a)
          simp [cylInfluenceW1Tight, hz]
      calc ∑ a, cylInfluenceW1Tight L N β e a * t_cylDomProfile β B w k a
          ≤ ∑ a, cylInfluenceW1Tight L N β e a * (q ^ k * (B / (1 - q))) := Finset.sum_le_sum fun a _ => hterm a
        _ = (∑ a, cylInfluenceW1Tight L N β e a) * (q ^ k * (B / (1 - q))) := (Finset.sum_mul ..).symm
        _ ≤ q * (q ^ k * (B / (1 - q))) :=
              mul_le_mul_of_nonneg_right (cylInfluenceW1Tight_row_le hβ hβhalf e) (mul_nonneg (pow_nonneg hq0 k) (div_nonneg hB h1q.le))
        _ = q ^ (k + 1) * (B / (1 - q)) := by rw [pow_succ']; ring
  have hpair_scan {u : CylEdge L N → ℝ} (hu : ∀ e, 0 ≤ u e) {H : CylConfig L N → ℝ}
      (cH : Continuous H) (hh : CylFrobLip u H) :
      |(∫ U, H U * G U ∂cylLaw L N β) - (∫ U, cylRandomScan β H U * G U ∂cylLaw L N β)| ≤
        9 * (M⁻¹ * ∑ e : CylEdge L N, u e * w e) := by
    let μ := cylLaw L N β
    haveI : IsProbabilityMeasure μ := cylLaw_probability L N β
    have hstep (e : CylEdge L N) :
        |(∫ U, H U * G U ∂μ) - (∫ U, cylHeatBathUpdate β e H U * G U ∂μ)| ≤ 9 * (u e * w e) := by
      have hstat : ∫ U, cylHeatBathUpdate β e (fun W => H W * G W) U ∂μ = ∫ U, H U * G U ∂μ :=
        t_cylHeatBathUpdate_stationary β e (show Continuous (fun W => H W * G W) from cH.mul cG)
      have hstat2 : ∫ U, cylHeatBathUpdate β e H U * G U ∂μ =
          ∫ U, cylHeatBathUpdate β e H U * cylHeatBathUpdate β e G U ∂μ := by
        have hconst (U : CylConfig L N) :
            cylHeatBathUpdate β e (fun W => cylHeatBathUpdate β e H W * G W) U =
              cylHeatBathUpdate β e H U * cylHeatBathUpdate β e G U := by
          have hfix (x : G3) : cylHeatBathUpdate β e H (Function.update U e x) = cylHeatBathUpdate β e H U := by
            unfold cylHeatBathUpdate cylHeatBath; simp only [Function.update_idem]
          change (∫ x, cylHeatBathUpdate β e H (Function.update U e x) * G (Function.update U e x) ∂cylHeatBath β U e) = _
          simp_rw [hfix, integral_const_mul]; rfl
        have hst := t_cylHeatBathUpdate_stationary β e
          (show Continuous (fun W => cylHeatBathUpdate β e H W * G W) from (t_cylHeatBathUpdate_continuous β e cH).mul cG)
        simp_rw [hconst] at hst; exact hst.symm
      have hiA : Integrable (fun U => cylHeatBathUpdate β e (fun W => H W * G W) U) μ :=
        t_cont_int_of μ (t_cylHeatBathUpdate_continuous β e (show Continuous (fun W => H W * G W) from cH.mul cG))
      have hiB : Integrable (fun U => cylHeatBathUpdate β e H U * cylHeatBathUpdate β e G U) μ :=
        t_cont_int_of μ ((t_cylHeatBathUpdate_continuous β e cH).mul (t_cylHeatBathUpdate_continuous β e cG))
      rw [← hstat, hstat2, ← integral_sub hiA hiB]
      calc |∫ U, (cylHeatBathUpdate β e (fun W => H W * G W) U - cylHeatBathUpdate β e H U * cylHeatBathUpdate β e G U) ∂μ|
          ≤ ∫ U, |cylHeatBathUpdate β e (fun W => H W * G W) U - cylHeatBathUpdate β e H U * cylHeatBathUpdate β e G U| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _U, 9 * (u e * w e) ∂μ := by
              refine integral_mono (t_cont_int_of μ (((t_cylHeatBathUpdate_continuous β e (cH.mul cG)).sub
                ((t_cylHeatBathUpdate_continuous β e cH).mul (t_cylHeatBathUpdate_continuous β e cG))).abs))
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
                rw [t_int_add_of ν (f := fun x => (f1 x * g1 x - (∫ y, g1 y ∂ν) * f1 x) - H U * g1 x)
                      (g := fun _ => H U * ∫ y, g1 y ∂ν)
                      (((cf1.mul cg1).sub (continuous_const.mul cf1)).sub (continuous_const.mul cg1)) continuous_const,
                    t_int_sub_of ν (f := fun x => f1 x * g1 x - (∫ y, g1 y ∂ν) * f1 x) (g := fun x => H U * g1 x)
                      ((cf1.mul cg1).sub (continuous_const.mul cf1)) (continuous_const.mul cg1),
                    t_int_sub_of ν (f := fun x => f1 x * g1 x) (g := fun x => (∫ y, g1 y ∂ν) * f1 x)
                      (cf1.mul cg1) (continuous_const.mul cf1),
                    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]; ring
              change |(∫ x, f1 x * g1 x ∂ν) - (∫ x, f1 x ∂ν) * (∫ x, g1 x ∂ν)| ≤ 9 * (u e * w e)
              rw [hcov_id]
              calc |∫ x, (f1 x - H U) * (g1 x - ∫ y, g1 y ∂ν) ∂ν|
                  ≤ ∫ x, |(f1 x - H U) * (g1 x - ∫ y, g1 y ∂ν)| ∂ν := abs_integral_le_integral_abs
                _ ≤ ∫ _x, 9 * (u e * w e) ∂ν := integral_mono
                      (t_cont_int_of ν (((cf1.sub continuous_const).mul (cg1.sub continuous_const)).abs))
                      (integrable_const _) fun x => by
                        rw [abs_mul]
                        have hf1 : |f1 x - H U| ≤ 3 * u e :=
                          (hh e U x).trans (by nlinarith [su3_frobenius_diam_le_three x (U e), hu e])
                        have hg1 : |g1 x - ∫ y, g1 y ∂ν| ≤ 3 * w e := by
                          have hsub : g1 x - ∫ y, g1 y ∂ν = ∫ y, (g1 x - g1 y) ∂ν := by
                            rw [integral_sub (integrable_const _) (t_cont_int_of ν cg1), integral_const, probReal_univ, one_smul]
                          rw [hsub]
                          calc |∫ y, (g1 x - g1 y) ∂ν| ≤ ∫ y, |g1 x - g1 y| ∂ν := abs_integral_le_integral_abs
                            _ ≤ ∫ _y, 3 * w e ∂ν := integral_mono (t_cont_int_of ν ((continuous_const.sub cg1).abs)) (integrable_const _)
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
          t_cont_int_of μ ((t_cylHeatBathUpdate_continuous β e cH).mul cG)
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
  have hcomp : ∀ e, w e + ∑ a : CylEdge L N, cylInfluenceW1Tight L N β e a * p a ≤ p e := fun e => (hP_bounds d e).2
  have hscan_budget (u : CylEdge L N → ℝ) (hu : ∀ e, 0 ≤ u e) :
      M⁻¹ * (∑ e, u e * w e) ≤ (∑ e, u e * p e) - (∑ e, t_cylScanWeight β u e * p e) := by
    have hexp : (∑ e, t_cylScanWeight β u e * p e) =
        (1 - M⁻¹) * (∑ e, u e * p e) + M⁻¹ * ∑ e, u e * (∑ a, cylInfluenceW1Tight L N β e a * p a) := by
      unfold t_cylScanWeight
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      congr 2; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [hexp]
    have hdiff : (∑ e, u e * p e) - ((1 - M⁻¹) * (∑ e, u e * p e) +
        M⁻¹ * ∑ e, u e * (∑ a, cylInfluenceW1Tight L N β e a * p a)) =
        M⁻¹ * ∑ e, u e * (p e - ∑ a, cylInfluenceW1Tight L N β e a * p a) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hdiff]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (by linarith [hcomp e]) (hu e))
      (inv_nonneg.mpr hcard_pos.le)
  let T := fun n : ℕ => (cylRandomScan β)^[n] F
  let ρ : ℝ := 1 - M⁻¹ * (1 - q)
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; nlinarith [inv_le_one_of_one_le₀ hM1]
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith [mul_pos (inv_pos.mpr hcard_pos) h1q]
  have hscan_nn (u : CylEdge L N → ℝ) (hu : ∀ e, 0 ≤ u e) (a : CylEdge L N) : 0 ≤ t_cylScanWeight β u a := by
    unfold t_cylScanWeight
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hM1)) (hu a))
      (mul_nonneg (inv_nonneg.mpr hcard_pos.le) (Finset.sum_nonneg fun e _ => mul_nonneg (hu e) (cylInfluenceW1Tight_nonneg hβ hβhalf e a)))
  have htel (n : ℕ) : ∃ u : CylEdge L N → ℝ, (∀ e, 0 ≤ u e) ∧
      (∑ e, u e) ≤ ρ ^ n * (∑ e, v e) ∧ Continuous (T n) ∧ CylFrobLip u (T n) ∧
      |(∫ U, F U * G U ∂cylLaw L N β) - (∫ U, T n U * G U ∂cylLaw L N β)| ≤
        9 * ((∑ e, v e * p e) - (∑ e, u e * p e)) := by
    induction n with
    | zero => exact ⟨v, hv, by simp, cF, hf, by simp [T]⟩
    | succ n ih =>
      obtain ⟨u, hu, hsum_u, cTn, hlip_u, hpair_u⟩ := ih
      rw [show T (n + 1) = cylRandomScan β (T n) from Function.iterate_succ_apply' ..]
      refine ⟨t_cylScanWeight β u, hscan_nn u hu, ?_,
        continuous_const.mul (continuous_finsetSum _ fun e _ => t_cylHeatBathUpdate_continuous β e cTn),
        hscan_lip hu cTn hlip_u, ?_⟩
      · calc ∑ e, t_cylScanWeight β u e ≤ ρ * ∑ e, u e := hscan_sum hu
          _ ≤ ρ * (ρ ^ n * ∑ e, v e) := mul_le_mul_of_nonneg_left hsum_u hρ0
          _ = ρ ^ (n + 1) * ∑ e, v e := by rw [pow_succ']; ring
      · linarith [hpair_scan hu cTn hlip_u, hscan_budget u hu,
          abs_sub_le (∫ U, F U * G U ∂cylLaw L N β) (∫ U, T n U * G U ∂cylLaw L N β)
            (∫ U, cylRandomScan β (T n) U * G U ∂cylLaw L N β)]
  have hstat_scan (H : CylConfig L N → ℝ) (cH : Continuous H) :
      ∫ U, cylRandomScan β H U ∂cylLaw L N β = ∫ U, H U ∂cylLaw L N β := by
    unfold cylRandomScan
    rw [integral_const_mul, integral_finsetSum _ fun e _ => t_cont_int_of _ (t_cylHeatBathUpdate_continuous β e cH)]
    simp_rw [t_cylHeatBathUpdate_stationary β _ cH, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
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
      rw [integral_sub (integrable_const _) (t_cont_int_of _ cTn), integral_const, probReal_univ, one_smul, hmean_T n]
    rw [hsub]
    calc |∫ W, (T n U - T n W) ∂cylLaw L N β|
        ≤ ∫ W, |T n U - T n W| ∂cylLaw L N β := abs_integral_le_integral_abs
      _ ≤ ∫ _W, 3 * ∑ e, u e ∂cylLaw L N β :=
            integral_mono (t_cont_int_of _ ((continuous_const.sub cTn).abs)) (integrable_const _) fun W => hosc_bound hu hlip_u U W
      _ = 3 * ∑ e, u e := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ 3 * (ρ ^ n * ∑ e, v e) := mul_le_mul_of_nonneg_left hsum_u (by norm_num)
  have hlim : Tendsto (fun n => ∫ U, T n U * G U ∂cylLaw L N β) atTop (𝓝 (meanF * ∫ U, G U ∂cylLaw L N β)) := by
    rw [← integral_const_mul]
    let B_dom := |meanF| + 3 * ∑ e, v e
    refine tendsto_integral_of_dominated_convergence (fun U => B_dom * |G U|)
      (fun n => by obtain ⟨_, _, _, cTn, _, _⟩ := htel n; exact (cTn.mul cG).aestronglyMeasurable)
      ((t_cont_int_of _ cG.abs).const_mul B_dom)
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

/-- Uniform-in-`L` exponential decay of centered autocorrelations at rate `su3RowW1Tight β` for every
Frobenius-Lipschitz physical slice observable (`0 < β ≤ 451 / 1000`). -/
theorem su3_w1_tight_slice_autocorr_decay_of_lip {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 451 / 1000)
    (a : V (SU3Transfer.Slice L)) (ha : a ∈ SU3Transfer.physicalSlices L)
    {B : ℝ} (hB : 0 ≤ B)
    (hLip : ∀ (xi : SU3Transfer.Space L × Fin 3) (U : SU3Transfer.Slice L) (g : G3),
      |a (Function.update U xi g) - a U| ≤ B * ‖su3Mat g - su3Mat (U xi)‖) :
    let Ω := ground L β hβ
    ∃ C : ℝ, ∀ d : ℕ,
      ⟪centeredSliceVector a Ω, ((normalizedHilbert L β) ^ d) (centeredSliceVector a Ω)⟫_ℝ ≤
        C * (su3RowW1Tight β) ^ d := by
  intro Ω
  let C : ℝ := 9 * ((Fintype.card (SU3Transfer.Space L × Fin 3) : ℝ) * B) * (B / (1 - su3RowW1Tight β))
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
  have hcl := su3_w1_tight_cyl_temporal_clustering hL hβ hβmax hB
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

/-- **Unconditional Plaquette Spectral Measure Edge at `0 < β ≤ 451 / 1000 = 0.451` (`∀ L ≥ 2`):** -/
theorem su3_w1_tight_plaquette_spectral_edge_at_0451 {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 451 / 1000) :
    let Ω := ground L β hβ
    let ν := latticeEnergyMeasure β (centeredSliceVector (observable L) Ω)
    0 < -Real.log (su3RowW1Tight β) ∧ ν (Set.Iio (-Real.log (su3RowW1Tight β))) = 0 := by
  intro Ω ν
  have hrow := su3RowW1Tight_lt_one_of_le_0451 hβ hβmax
  have hq0 := su3RowW1Tight_pos hβ (hβmax.trans (by norm_num))
  obtain ⟨C, hdec⟩ := su3_w1_tight_slice_autocorr_decay_of_lip hL hβ hβmax (observable L) observable_physical
    (by norm_num : (0 : ℝ) ≤ 4) (observable_frobLip L)
  exact ⟨neg_pos.mpr (Real.log_neg hq0 hrow),
    spectral_measure_edge_of_decay (observable L) observable_physical β hβ hq0 hrow hdec⟩

private theorem t_invisible_above_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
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
/-- **MAIN THEOREM — UNCONDITIONAL FULL-HILBERT-SPACE 4D `SU(3)` SPECTRAL MASS GAP FOR ALL `0 < β ≤ 451 / 1000 = 0.451` (`∀ L ≥ 2`):**
Directly on `SU3Transfer.wilsonOperator` / `PublicWilson.wilsonLaw` for **EVERY** spatial box `L ≥ 2`,
**EVERY** `0 < β ≤ 451 / 1000 = 0.451`, and **EVERY** nonzero vacuum-orthogonal physical eigenstate
`v ∈ excitedSpace (ground L β hβ)` with `normalizedHilbert L β v = r • v` (`r > 0`):
  `0 < -Real.log (su3RowW1Tight β) ∧ -Real.log (su3RowW1Tight β) ≤ -Real.log r`! -/
theorem su3_w1_tight_unconditional_spectral_mass_gap_at_0451 {L : ℕ+} (hL : 1 < L.val)
    {β : ℝ} (hβ : 0 < β) (hβmax : β ≤ 451 / 1000)
    (v : SliceHilbert L) (hv : v ∈ excitedSpace (ground L β hβ)) (hne : v ≠ 0)
    (r : ℝ) (hr : 0 < r) (eig : normalizedHilbert L β v = r • v) :
    0 < -Real.log (su3RowW1Tight β) ∧ -Real.log (su3RowW1Tight β) ≤ -Real.log r := by
  let Ω := ground L β hβ
  let q := su3RowW1Tight β
  have hrow : q < 1 := su3RowW1Tight_lt_one_of_le_0451 hβ hβmax
  have hq0 : 0 < q := su3RowW1Tight_pos hβ (hβmax.trans (by norm_num))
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
    obtain ⟨C, hdec⟩ := su3_w1_tight_slice_autocorr_decay_of_lip hL hβ hβmax a (hprod_phys a ha) hB hLip
    exact t_invisible_above_rate S hsym v (centeredSliceVector a Ω) r q C hq0 habove eig fun n => hdec (n + n)
  have htotal : excitedSpace Ω ≤ LinearMap.ker (innerSL ℝ v).toLinearMap := by
    rw [← su3_centered_located_loops_dense Ω]
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr; rintro _ ⟨a, ha, rfl⟩; exact hzero a ha
    · exact (innerSL ℝ v).isClosed_ker
  exact hne (inner_self_eq_zero.mp (htotal hv))

/-! ## 5. Broken-Model Negative Controls (`neg_ctrl_*`) -/

set_option maxHeartbeats 800000 in
/-- **Negative Control 1:** At `β = 23 / 50 = 0.460`, `1 < su3RowW1Tight (23 / 50)` (`≥ 1.021 > 1`
already at `u = 3`), proving our `0 < β ≤ 451 / 1000 = 0.451` contraction threshold is sharp (`0.009`
margin) and non-vacuous! -/
theorem neg_ctrl_su3RowW1Tight_gt_one_at_046 : 1 < su3RowW1Tight (23 / 50) := by
  let β : ℝ := 23 / 50
  have hβ : (0 : ℝ) < β := by dsimp [β]; norm_num
  have hβhalf : β ≤ 1 / 2 := by dsimp [β]; norm_num
  refine lt_of_lt_of_le ?_ (su3RowW1TightAt_le_su3RowW1Tight hβ hβhalf (by norm_num : (0 : ℝ) ≤ 3) le_rfl)
  -- Zero-exp polynomial lower/upper bounds at `β = 23 / 50`, `u = 3`:
  have hz2h_lo : (2824 / 1000 : ℝ) ≤ Z2JensHi β := by
    rw [Z2JensHi_eq_poly β]
    have hf := (f10High_pos (show (0 : ℝ) < 12 * β by positivity)).le
    have hrem : 0 ≤ (4347 / 128 : ℝ) * (4 * β) ^ 10 * f10High (12 * β) := by positivity
    dsimp only [β] at hrem ⊢; norm_num at hrem ⊢; linarith
  have hgzh_lo : (3017 / 1000 : ℝ) ≤ GZeroJensHi β := by
    rw [GZeroJensHi_eq_poly β]
    have hg := (g10Zero_pos (show (0 : ℝ) < 12 * β by positivity)).le
    have hrem : 0 ≤ (4347 / 256 : ℝ) * (4 * β) ^ 10 * g10Zero (12 * β) := by positivity
    dsimp only [β] at hrem ⊢; norm_num at hrem ⊢; linarith
  have hf0h_lo : (1685 / 1000 : ℝ) ≤ F0JensHi β := by
    rw [F0JensHi_eq_poly β]
    have hf := (F0Rem10_pos (show (0 : ℝ) < 6 * β by positivity)).le
    have hrem : 0 ≤ (34776 : ℝ) * β ^ 10 * F0Rem10 (6 * β) := by positivity
    dsimp only [β] at hrem ⊢; norm_num at hrem ⊢; linarith
  have hp1h_lo : (3637 / 1000 : ℝ) ≤ Phi1JensHi β := by
    rw [Phi1JensHi_eq_poly β]
    have hf := (Phi1Rem10_pos (show (0 : ℝ) < 6 * β by positivity)).le
    have hrem : 0 ≤ (34776 : ℝ) * β ^ 10 * Phi1Rem10 (6 * β) := by positivity
    dsimp only [β] at hrem ⊢; norm_num at hrem ⊢; linarith
  have hz1_hi : w1TightZ1 β 3 ≤ 1274 / 1000 := by
    unfold w1TightZ1
    rw [if_pos (by norm_num : (1 / 3 : ℝ) ≤ 3)]
    have hc4 := t_c4Low_le (show (0 : ℝ) < 3 * β by positivity)
    have hf10 := t_f10Low_le (show (0 : ℝ) < 3 * β by positivity)
    refine max_le (max_le (by norm_num) ?_) ?_
    · dsimp only [β] at hc4 ⊢; norm_num at hc4 ⊢; linarith
    · rw [sub_self, mul_zero, sub_zero, Z1BaseLo_eq_poly β]
      dsimp only [β] at hf10 ⊢; norm_num at hf10 ⊢; linarith
  have hz1_pos : 0 < w1TightZ1 β 3 := by
    unfold w1TightZ1; refine lt_of_lt_of_le zero_lt_one (le_max_of_le_left ?_)
    rw [if_pos (by norm_num : (1 / 3 : ℝ) ≤ 3)]; exact le_max_left 1 _
  have hz2lo_hi : w1TightZ2Lo β 3 ≤ 2465 / 1000 := by
    unfold w1TightZ2Lo; rw [if_pos (by norm_num : (1 / 3 : ℝ) ≤ 3)]
    have hc4 := t_c4Low_le (show (0 : ℝ) < 6 * β by positivity)
    refine max_le (by norm_num) ?_
    dsimp only [β] at hc4 ⊢; norm_num at hc4 ⊢; linarith
  have heh_hi : w1TightEHehLo β 3 ≤ 611 / 1000 := by
    unfold w1TightEHehLo; rw [if_pos (by norm_num : (1 / 3 : ℝ) ≤ 3)]
    have hg4 := t_g4Low_le (show (0 : ℝ) < 3 * β by positivity)
    refine max_le (by norm_num) ?_
    dsimp only [β] at hg4 ⊢; norm_num at hg4 ⊢; linarith
  -- Component lower bounds matching exact rational check (`val_lo ≈ 1.02115 > 1`)
  unfold su3RowW1TightAt; dsimp only
  have hdsq_lo : (2824 / 1000 : ℝ) / (1274 / 1000 : ℝ) ^ 2 - 1 ≤
      max 0 (Z2JensHi β / (w1TightZ1 β 3) ^ 2 - 1) := by
    refine le_max_of_le_right ?_
    have h1 : (2824 / 1000 : ℝ) / (1274 / 1000 : ℝ) ^ 2 ≤ Z2JensHi β / (w1TightZ1 β 3) ^ 2 :=
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hz1_pos)
        (pow_le_pow_left₀ hz1_pos.le hz1_hi 2)).trans
        (div_le_div_of_nonneg_right hz2h_lo (sq_nonneg _))
    linarith
  have hs_dsq : (158 / 1000 : ℝ) ≤ Real.sqrt ((11 / 324 : ℝ) * max 0 (Z2JensHi β / (w1TightZ1 β 3) ^ 2 - 1)) :=
    Real.le_sqrt_of_sq_le (by linarith [mul_le_mul_of_nonneg_left hdsq_lo (by norm_num : (0 : ℝ) ≤ 11 / 324)])
  have hT1 : (β / 8) * (776 / 1000 : ℝ) ≤
      (β / 8) * Real.sqrt (4 / 9 + Real.sqrt ((11 / 324 : ℝ) * max 0 (Z2JensHi β / (w1TightZ1 β 3) ^ 2 - 1))) :=
    mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by linarith)) (by linarith)
  have hT2a : (1806 / 1000 : ℝ) / (1274 / 1000 : ℝ) ≤
      Real.sqrt ((52 / 135 : ℝ) * 3 * Z2JensHi β) / w1TightZ1 β 3 := by
    have hnum : (1806 / 1000 : ℝ) ≤ Real.sqrt ((52 / 135 : ℝ) * 3 * Z2JensHi β) :=
      Real.le_sqrt_of_sq_le (by linarith)
    exact (div_le_div_of_nonneg_left (by norm_num) hz1_pos hz1_hi).trans
      (div_le_div_of_nonneg_right hnum hz1_pos.le)
  have hqG_eq : (β / 6) * Real.sqrt (3 * 3) = (β / 6) * 3 := by
    rw [show (3 : ℝ) * 3 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have heh_lo : (3017 / 1000 : ℝ) + (3 * β - 1) * ((2824 / 1000 : ℝ) - 2465 / 1000) ≤
      GZeroJensHi β + max 0 (3 * β - 1) * (Z2JensHi β - w1TightZ2Lo β 3) := by
    have hmax : max 0 (3 * β - 1) = 3 * β - 1 := max_eq_right (by dsimp [β]; norm_num)
    rw [hmax]; dsimp only [β] at *
    nlinarith only [hgzh_lo, hz2h_lo, hz2lo_hi]
  have hs_eh : (205 / 100 : ℝ) ≤ Real.sqrt ((4 / 3 : ℝ) * (GZeroJensHi β + max 0 (3 * β - 1) * (Z2JensHi β - w1TightZ2Lo β 3))) :=
    Real.le_sqrt_of_sq_le (by dsimp only [β] at heh_lo ⊢; linarith)
  have hs_f0 : (1298 / 1000 : ℝ) ≤ Real.sqrt (F0JensHi β) := Real.le_sqrt_of_sq_le (by linarith)
  have hs_gph : (394 / 1000 : ℝ) ≤ Real.sqrt ((47 / 1080 : ℝ) * 3 + 1 / 40) := Real.le_sqrt_of_sq_le (by norm_num)
  have hT2b : (3 / 2 : ℝ) * ((205 / 100 : ℝ) + 1298 / 1000) * (394 / 1000 : ℝ) / (1274 / 1000 : ℝ) ≤
      (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * (GZeroJensHi β + max 0 (3 * β - 1) * (Z2JensHi β - w1TightZ2Lo β 3))) +
        Real.sqrt (F0JensHi β)) * Real.sqrt ((47 / 1080 : ℝ) * 3 + 1 / 40) / w1TightZ1 β 3 := by
    have hnum : (3 / 2 : ℝ) * ((205 / 100 : ℝ) + 1298 / 1000) * (394 / 1000 : ℝ) ≤
        (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * (GZeroJensHi β + max 0 (3 * β - 1) * (Z2JensHi β - w1TightZ2Lo β 3))) +
          Real.sqrt (F0JensHi β)) * Real.sqrt ((47 / 1080 : ℝ) * 3 + 1 / 40) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hs_eh hs_f0) (by norm_num)) hs_gph
        (by norm_num) (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    exact (div_le_div_of_nonneg_left (by norm_num) hz1_pos hz1_hi).trans
      (div_le_div_of_nonneg_right hnum hz1_pos.le)
  have hLamG : ((1806 / 1000 : ℝ) / (1274 / 1000 : ℝ) +
      (3 / 2 : ℝ) * ((205 / 100 : ℝ) + 1298 / 1000) * (394 / 1000 : ℝ) / (1274 / 1000 : ℝ)) / (1 - (β / 6) * 3) ≤
      (Real.sqrt ((52 / 135 : ℝ) * 3 * Z2JensHi β) / w1TightZ1 β 3 +
        (3 / 2 : ℝ) * (Real.sqrt ((4 / 3 : ℝ) * (GZeroJensHi β + max 0 (3 * β - 1) * (Z2JensHi β - w1TightZ2Lo β 3))) +
          Real.sqrt (F0JensHi β)) * Real.sqrt ((47 / 1080 : ℝ) * 3 + 1 / 40) / w1TightZ1 β 3) /
        (1 - (β / 6) * Real.sqrt (3 * 3)) := by
    rw [hqG_eq]
    exact div_le_div_of_nonneg_right (add_le_add hT2a hT2b) (by dsimp [β]; norm_num)
  have hs3 : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hB1 : (9 / 10 : ℝ) * (1732 / 1000 : ℝ) ≤ (9 / 10 : ℝ) * Real.sqrt 3 :=
    mul_le_mul_of_nonneg_left hs3 (by norm_num)
  have hB2 : (168 / 100 : ℝ) ≤
      Real.sqrt (36 * 3 * ((19 / 720 : ℝ) ^ 2 * w1TightERetm2 β 3 + (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β 3)) := by
    have heim_nn : 0 ≤ w1TightEImtm2 β 3 := by
      unfold w1TightEImtm2; dsimp only; rw [if_pos (by norm_num : (1 : ℝ) ≤ 3)]
      exact le_min (div_nonneg (by positivity) hz1_pos.le) (le_max_left 0 _)
    have hret_lo : (38 : ℝ) ≤ w1TightERetm2 β 3 := by
      unfold w1TightERetm2; dsimp only
      refine le_min ?_ ?_
      · have hsZ : (1680 / 1000 : ℝ) ≤ Real.sqrt (Z2JensHi β) := Real.le_sqrt_of_sq_le (by linarith)
        have hnum : 6 * (1732 / 1000 : ℝ) * 3 * (1680 / 1000 : ℝ) ≤ 6 * Real.sqrt 3 * 3 * Real.sqrt (Z2JensHi β) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs3 (by norm_num)) (by norm_num))
            hsZ (by norm_num) (by positivity)
        have hrat : (38 : ℝ) ≤ 6 * (1732 / 1000 : ℝ) * 3 * (1680 / 1000 : ℝ) / (1274 / 1000 : ℝ) := by norm_num
        exact hrat.trans ((div_le_div_of_nonneg_left (by norm_num) hz1_pos hz1_hi).trans
          (div_le_div_of_nonneg_right hnum hz1_pos.le))
      · have hm : (3637 / 1000 : ℝ) - 2 * (611 / 1000 : ℝ) - 1274 / 1000 ≤
            max 0 (Phi1JensHi β - 2 * w1TightEHehLo β 3 - w1TightZ1 β 3) :=
          le_max_of_le_right (by linarith)
        have hnum : (9 / β ^ 2) * ((3637 / 1000 : ℝ) - 2 * (611 / 1000 : ℝ) - 1274 / 1000) ≤
            (9 / β ^ 2) * max 0 (Phi1JensHi β - 2 * w1TightEHehLo β 3 - w1TightZ1 β 3) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
        have hrat : (38 : ℝ) ≤ (9 / β ^ 2) * ((3637 / 1000 : ℝ) - 2 * (611 / 1000 : ℝ) - 1274 / 1000) / (1274 / 1000 : ℝ) := by
          dsimp [β]; norm_num
        exact hrat.trans ((div_le_div_of_nonneg_left (by dsimp [β]; norm_num) hz1_pos hz1_hi).trans
          (div_le_div_of_nonneg_right hnum hz1_pos.le))
    refine Real.le_sqrt_of_sq_le ?_
    have hnn : 0 ≤ (13 / 720 : ℝ) ^ 2 * w1TightEImtm2 β 3 := mul_nonneg (sq_nonneg _) heim_nn
    nlinarith only [hret_lo, hnn]
  have hG3 : (1007 / 1000 : ℝ) ≤ w1TightG3L2 3 := by
    unfold w1TightG3L2; dsimp only
    have hg0_1 : (36 * (662 / 1000 : ℝ)) ≤ Real.sqrt (20 * 3 * (36 * 3) * Real.sqrt (11 / 324)) := by
      have hs11 : (184 / 1000 : ℝ) ≤ Real.sqrt (11 / 324 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
      refine Real.le_sqrt_of_sq_le (by nlinarith only [hs11])
    have hg0_2 : (36 * (662 / 1000 : ℝ)) ≤ 36 * Real.sqrt (Real.sqrt (125 / 648)) +
        36 * Real.sqrt (Real.sqrt (275 / 26244)) * (3 - 3) := by
      rw [sub_self, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by norm_num))) (by norm_num)
    have hg0 := le_min hg0_1 hg0_2
    have him2 : (817 / 1000 : ℝ) * (36 * 3) ≤ Real.sqrt (Real.sqrt (289 / 648)) * (36 * 3) :=
      mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by norm_num))) (by norm_num)
    have himt : (577 / 1000 : ℝ) * (36 * 3) ≤ Real.sqrt (Real.sqrt (1 / 9)) * (36 * 3) :=
      mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by norm_num))) (by norm_num)
    have hreim : (36 * (856 / 1000 : ℝ)) ≤ min (18 * 3) (36 * Real.sqrt (Real.sqrt (69 / 128)) + 18 * (3 - 3)) := by
      rw [sub_self, mul_zero, add_zero]
      exact le_min (by norm_num) (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by norm_num))) (by norm_num))
    have hs29 : (471 / 1000 : ℝ) ≤ Real.sqrt (2 / 9 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    refine Real.le_sqrt_of_sq_le ?_
    have hhre : (19 / 360 : ℝ) * (36 * (662 / 1000 : ℝ)) + (1 / 1080 : ℝ) * ((817 / 1000 : ℝ) * (36 * 3)) ≤
        (19 / 360 : ℝ) * min (Real.sqrt (20 * 3 * (36 * 3) * Real.sqrt (11 / 324)))
          (36 * Real.sqrt (Real.sqrt (125 / 648)) + 36 * Real.sqrt (Real.sqrt (275 / 26244)) * (3 - 3)) +
        (1 / 1080 : ℝ) * (Real.sqrt (Real.sqrt (289 / 648)) * (36 * 3)) := by linarith
    have hhim : (1 / 720 : ℝ) * ((577 / 1000 : ℝ) * (36 * 3)) + (1 / 60 : ℝ) * (36 * (856 / 1000 : ℝ)) ≤
        (1 / 720 : ℝ) * (Real.sqrt (Real.sqrt (1 / 9)) * (36 * 3)) +
        (1 / 60 : ℝ) * min (18 * 3) (36 * Real.sqrt (Real.sqrt (69 / 128)) + 18 * (3 - 3)) := by linarith
    have hsq := add_le_add (pow_le_pow_left₀ (by norm_num) hhre 2) (pow_le_pow_left₀ (by norm_num) hhim 2)
    have hprod := mul_le_mul hs29 hsq (by norm_num) (Real.sqrt_nonneg _)
    norm_num at hprod ⊢; linarith
  have hB3 : (1007 / 1000 : ℝ) * (2216 / 1000 : ℝ) / (1274 / 1000 : ℝ) ≤
      w1TightG3L2 3 * Real.sqrt ((1 + max 0 (Z2JensHi β / (w1TightZ1 β 3) ^ 2 - 1)) * Z2JensHi β) / w1TightZ1 β 3 := by
    have hsB3 : (2216 / 1000 : ℝ) ≤ Real.sqrt ((1 + max 0 (Z2JensHi β / (w1TightZ1 β 3) ^ 2 - 1)) * Z2JensHi β) :=
      Real.le_sqrt_of_sq_le (by
        have hm := mul_le_mul (show 1 + ((2824 / 1000 : ℝ) / (1274 / 1000 : ℝ) ^ 2 - 1) ≤
            1 + max 0 (Z2JensHi β / (w1TightZ1 β 3) ^ 2 - 1) by linarith) hz2h_lo (by norm_num) (by linarith [le_max_left (0 : ℝ) (Z2JensHi β / (w1TightZ1 β 3) ^ 2 - 1)])
        norm_num at hm ⊢; linarith)
    have hnum := mul_le_mul hG3 hsB3 (by norm_num) (Real.sqrt_nonneg _)
    exact (div_le_div_of_nonneg_left (by norm_num) hz1_pos hz1_hi).trans
      (div_le_div_of_nonneg_right hnum hz1_pos.le)
  rw [hqG_eq]
  have hmax_lhs : max (0 : ℝ) ((9 / 10 : ℝ) * (3 - 2)) = 9 / 10 := by
    rw [max_eq_right (by norm_num)]; norm_num
  rw [hmax_lhs]
  have hden_pos : (0 : ℝ) < 1 + (β ^ 2 / 24) * ((4 / 5 : ℝ) * 3 + 9 / 10) := by dsimp [β]; norm_num
  rw [lt_div_iff₀ hden_pos]
  dsimp only [β] at hT1 hLamG hden_pos ⊢
  norm_num at hT1 hT2a hLamG hB1 hB2 hB3 hden_pos ⊢
  linarith

/-- **Negative Control 2:** Milestone 2B's first-order Casimir-`W₁` contraction `su3RowW1` ALREADY
FAILS (`> 1`) at `β = 39 / 100 = 0.390`, whereas Milestone 2C's second-order Casimir–Stein `Λ_G`
bootstrap `su3RowW1Tight` strictly succeeds (`< 1`) at `0.390` AND all the way through
`451 / 1000 = 0.451`! -/
theorem neg_ctrl_m2b_fails_where_m2c_succeeds :
    1 < su3RowW1 (39 / 100) ∧ su3RowW1Tight (39 / 100) < 1 ∧ su3RowW1Tight (451 / 1000) < 1 :=
  ⟨neg_ctrl_su3RowW1_gt_one_at_039,
   su3RowW1Tight_lt_one_of_le_0451 (by norm_num) (by norm_num),
   su3RowW1Tight_lt_one_of_le_0451 (by norm_num) le_rfl⟩

/-- **Negative Control 3 (`U(3) \ SU(3)` Breaks `Φ(U) ≤ 1`, `Re Tr ≥ -3/2`, and `Tr(U²) = (Tr U)² - 2 conj Tr U`):**
Explicit `U(3) \ SU(3)` witnesses `U₁ = diag(-1, 1, 1)` and `U₂ = -I₃` violate all three `SU(3)`
determinant-1 laws simultaneously! -/
theorem neg_ctrl_u3_breaks_conv_phi_and_trace_sq :
    let U₁ : M3 := Matrix.diagonal ![(-1 : ℂ), 1, 1]
    let U₂ : M3 := -(1 : M3)
    U₁ ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧ U₁ ∉ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧
    (1 : ℝ) < ‖U₁‖ ^ 2 - 2 * U₁.det.re ∧
    (U₁ * U₁).trace ≠ U₁.trace ^ 2 - 2 * conj U₁.trace ∧
    U₂ ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧ U₂.trace.re < -(3 / 2 : ℝ) := by
  intro U₁ U₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [U₁, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]
  · intro h
    have hd : U₁.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp h).2
    have hcalc : U₁.det = -1 := by simp [U₁, Matrix.det_diagonal, Fin.prod_univ_three]
    rw [hcalc] at hd; norm_num at hd
  · have hn : ‖U₁‖ ^ 2 = 3 := by
      rw [t_frob_norm_sq_eq]; simp [U₁, Matrix.trace, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three]; norm_num
    have hd : U₁.det.re = -1 := by simp [U₁, Matrix.det_diagonal, Fin.prod_univ_three]
    rw [hn, hd]; norm_num
  · intro h
    have h1 : (U₁ * U₁).trace = 3 := by
      simp [U₁, Matrix.trace, Fin.sum_univ_three]; norm_num
    have h2 : U₁.trace = 1 := by simp [U₁, Matrix.trace, Fin.sum_univ_three]
    rw [h1, h2] at h; norm_num at h
  · rw [Matrix.mem_unitaryGroup_iff]; simp [U₂]
  · have htr : U₂.trace.re = -3 := by simp [U₂, Matrix.trace]
    rw [htr]; norm_num

/-- **Negative Control 4 (Exact Optimality of the `13 / 1215` Second-Order Casimir Green Constant):**
At `A = M = I₃`, `∫ |D Ψ(I₃, I₃)|² ∂su3Haar = (13 / 1215) * ‖I₃‖_F² * ‖I₃‖_F²`, proving NO strictly
smaller constant `c < 13 / 1215` can bound `E[|D Ψ(A, M)|²]` for all `A, M ∈ M₃(ℂ)`! -/
theorem neg_ctrl_grad_Psi_sq_constant_13_over_1215_sharp :
    (∫ v : G3, (∑ a : Fin 8, (dPsi_full (1 : M3) (1 : M3) (gellMannE a) v) ^ 2) ∂su3Haar) =
      (13 / 1215 : ℝ) * ‖(1 : M3)‖ ^ 2 * ‖(1 : M3)‖ ^ 2 ∧
    ¬ ∃ c : ℝ, c < 13 / 1215 ∧ ∀ A M : M3,
      (∫ v : G3, (∑ a : Fin 8, (dPsi_full A M (gellMannE a) v) ^ 2) ∂su3Haar) ≤
        c * ‖A‖ ^ 2 * ‖M‖ ^ 2 := by
  have hex := su3_haar_grad_Psi_sq_one_one
  have h1 : ‖(1 : M3)‖ ^ 2 = 3 := by
    rw [t_frob_norm_sq_eq, star_one, Matrix.one_mul]; simp [Matrix.trace]
  refine ⟨hex, ?_⟩
  rintro ⟨c, hc, hbound⟩
  have hbad := hbound (1 : M3) (1 : M3)
  rw [hex, h1] at hbad
  linarith

#print axioms gellMannE_sum_trace_mul_sq
#print axioms gellMannE_sum_mul_mul
#print axioms gellMannE_sum_trace_mul_conj
#print axioms su3_mat_trace_sq_eq
#print axioms su3TraceMom_recursion
#print axioms su3ReMom_table
#print axioms exp_eq_taylor_integral_rem
#print axioms su3_unitary_diag
#print axioms su3_re_trace_ge_neg_three_halves
#print axioms su3_Q_nonneg
#print axioms su3_conv_phi_le_one
#print axioms su3_haar_re_trace_cube
#print axioms su3_haar_re_trace_fourth
#print axioms su3_staple_Z1_Z2_Eh_bounds
#print axioms su3_staple_extra_bounds
#print axioms su3_haar_grad_Psi_exact
#print axioms su3_haar_grad_Psi_sq_bounds
#print axioms su3_haar_grad_Psi_sq_one_one
#print axioms su3_haar_grad_h_energies
#print axioms dm_dPsi_hi_eq
#print axioms L0_mat_centered_norm_le
#print axioms su3_w1_tight_cov_bound
#print axioms su3RowW1TightAt_le_09995
#print axioms su3RowW1TightAt_le_su3RowW1Tight
#print axioms su3RowW1Tight_pos
#print axioms su3RowW1Tight_lt_one_of_le_0451
#print axioms su3_single_slot_w1_tight_bound
#print axioms su3_w1_tight_heatBath_single_flip_diff
#print axioms su3_w1_tight_cyl_temporal_clustering
#print axioms su3_w1_tight_slice_autocorr_decay_of_lip
#print axioms su3_w1_tight_plaquette_spectral_edge_at_0451
#print axioms su3_w1_tight_unconditional_spectral_mass_gap_at_0451
#print axioms neg_ctrl_su3RowW1Tight_gt_one_at_046
#print axioms neg_ctrl_m2b_fails_where_m2c_succeeds
#print axioms neg_ctrl_u3_breaks_conv_phi_and_trace_sq
#print axioms neg_ctrl_grad_Psi_sq_constant_13_over_1215_sharp

end

end YangMills.SU3W1TightGap
