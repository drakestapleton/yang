-- SPDX-License-Identifier: Apache-2.0
import SU3ThreeOpTransferGap

/-! # Universal Negative-Adjoint Reflection-Positivity No-Go Theorem and Explicit 7-Edge
Gauge-Invariant Physical Negative-Eigenvalue Obstruction for 4D `SU(3)` Lattice Gauge Theory

Completes Track 1 Milestone 1E by establishing the exact boundary of single-step Lüscher
reflection positivity in the 4D `SU(3)` fundamental–adjoint–sextet `(β_3, β_8, β_6)` action
directly over the actual Haar measure `su3Haar` and the concrete 4D transfer operator
`wilsonOperator3Op` from `SU3ThreeOpTransferGap.lean`:

1. **Universal Reflection-Positivity No-Go Theorem (`su3_threeOp_not_posDef_of_three_b8_add_four_b6_neg`):**
   For EVERY `(β_3, β_8, β_6) ∈ ℝ³` with `3 * β_8 + 4 * β_6 < 0` (and in particular EVERY
   `β_3 ∈ ℝ` and EVERY `β_8 < 0` at `β_6 = 0`, no matter how small `|β_8| > 0` or how large
   `β_3 > 0`!), the Boltzmann kernel `threeOpWeight β_3 β_8 β_6` is NEVER finite-sum
   positive-definite (`¬ IsPosDefSU3`) and NEVER `L²`-integral positive-definite
   (`¬ IsIntegralPosDefSU3`) on `SU(3)`.
   Proof: restrict to `D(θ) = diag(e^{iθ}, e^{-iθ}, 1) ∈ SU(3)`, where the weight equals
   `C₀ exp(a cos θ + b cos(2θ))` with `b = (3 β_8 + 4 β_6) / 12 < 0`. Positive-definiteness
   implies all Laurent/Fourier coefficients `q_n ≥ 0` (`q_0 > 0`), forcing
   `q_0 ≤ ∑ q_n e^{nt} = exp(a cosh t + b cosh(2t))` for ALL `t ∈ ℝ` — contradicting
   `exp(a cosh t + b cosh(2t)) → 0` as `t → +∞`!

2. **Exact Fundamental–Adjoint Positive-Definiteness Dichotomy (`su3_fund_adj_posDef_iff`):**
   For ALL `β_3 ≥ 0` and `β_8 ∈ ℝ`,
     `IsPosDefSU3 (threeOpWeight β_3 β_8 0) ↔ 0 ≤ β_8`
   and `IsIntegralPosDefSU3 (threeOpWeight β_3 β_8 0) ↔ 0 ≤ β_8`.
   Explicitly certifies failure at ALL FIVE Track 3 & Wave 7 negative-adjoint points:
   `(7.50, -2.00)`, `(3.96, -0.242)`, `(0.233, -0.007)`, `(0.1676, -0.036)`, `(0.12, -0.008)`.

3. **Explicit 7-Edge Gauge-Invariant Physical Negative-Eigenvalue Obstruction (`∀ L ≥ 2`):**
   Constructs the locally gauge-invariant 7-edge adjoint-bridge observable
     `g_adj(U) = Re(Tr(P_{01}(U)) * conj(Tr(P_{02}(U))) - (1/3) Tr(P_{01}(U) P_{02}(U)⁻¹))`
   sharing ONE spatial link `(0, 0)` on ANY periodic spatial box `L³` (`L ≥ 2`), proves
   exact single-link class-function convolutions on `3` (`c_3 / 3`) and `8` (`c_8 / 8`)
   directly from `su3_haar_entry_two_two`, and proves that whenever `c_3 ≠ 0` and `c_8 < 0`,
   the gauge-invariant physical slice state `f_phys(U) = exp(spatial3Op(U) / 2) * g_adj(U)`
   has a **STRICTLY NEGATIVE 4D transfer-matrix quadratic form**:
     `pairing (sliceLaw L) f_phys (wilsonOperator3Op L β_3 β_8 β_6 1 f_phys) < 0`!

4. **Certified `c_8 < 0` & `c_3 > 0` Regions:**
   - Pure negative adjoint (`β_3 = 0, ∀ β_8 < 0`): `c_8 < 0` unconditionally.
   - 2nd-order Taylor + exact Haar moments (`∫ Φ_8² = 1/64`, `∫ Φ_8 Φ_3² = 1/144`):
     certifies `c_8 < 0 ∧ c_3 > 0` and hence a strictly negative physical 4D transfer
     eigenvalue for ALL `L ≥ 2` at BOTH:
     - Wave 7 Open Ball 2 `(0.12, -0.008)` (exact negative mirror of `(0.12, +0.008, +0.006)`!),
     - Track 3 `k = 3` blocked crossover bypass `(0.1676, -0.036)`!

5. **Broken-Model Negative Controls (`neg_ctrl_*`):**
   - Positive mirror `(0.12, +0.008, +0.006)` has strictly positive quadratic form on the EXACT
     SAME `adjBridgePhys` state for ALL `L ≥ 2`!
   - `cos(2θ)` with `b > 0` (`a ≥ 0, b ≥ 0`) IS positive-definite (proving `b < 0` is sharp).
   - Single-plaquette 4-edge adjoint observable yields `(c_8 / 8)^4 ≥ 0` even when `c_8 < 0`,
     confirming why the odd-adjoint 7-edge bridge is structurally necessary.
-/

set_option autoImplicit false

namespace YangMills.SU3AdjointRP

open Filter MeasureTheory YangMills.FundamentalSU3 YangMills.PlaquetteTransfer
open YangMills.SU3Transfer YangMills.SU3Weingarten YangMills.SU3Clustering YangMills.SU3Gap
open YangMills.SU3SharpGap YangMills.SU3MultiLoop YangMills.SU3ThreeOp
open scoped Topology BigOperators InnerProductSpace RealInnerProductSpace ENNReal ComplexConjugate

noncomputable section

private lemma cont_int {α E : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
    [BorelSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma int_re {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
  (ContinuousLinearMap.integral_comp_comm Complex.reCLM hf).symm

private lemma int_im {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : (∫ x, f x ∂μ).im = ∫ x, (f x).im ∂μ :=
  (ContinuousLinearMap.integral_comp_comm Complex.imCLM hf).symm

private lemma su3_entry_cont (a b : Fin 3) : Continuous (fun u : G3 => su3Mat u a b) :=
  (continuous_apply b).comp ((continuous_apply a).comp (continuous_subtype_val.comp continuous_subtype_val))

private lemma su3_trace_cont : Continuous (fun u : G3 => (su3Mat u).trace) :=
  continuous_finsetSum _ fun i _ => su3_entry_cont i i

private lemma su3_int_mul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : G3 → E) (hf : Continuous f) (V : G3) :
    (∫ U : G3, f (U * V) ∂su3Haar) = ∫ U : G3, f U ∂su3Haar := by
  have mp : MeasurePreserving (fun U : G3 => U * V) su3Haar su3Haar :=
    ⟨(continuous_mul_const V).measurable, PhaseFour.gaugeImage_haar_map_mul_right _ _⟩
  have hm := integral_map mp.measurable.aemeasurable (hf.aestronglyMeasurable (μ := su3Haar.map _))
  rw [mp.map_eq] at hm
  exact hm.symm

private lemma su3_int_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : G3 → E) (hf : Continuous f) (g : G3) :
    (∫ W : G3, f (g * W * g⁻¹) ∂su3Haar) = ∫ W : G3, f W ∂su3Haar := by
  have h1 : (∫ W : G3, f (g * W * g⁻¹) ∂su3Haar) = ∫ W : G3, f (g * W) ∂su3Haar := by
    have h := su3_int_mul_right (fun W : G3 => f (W * g⁻¹)) (hf.comp (continuous_mul_const _)) g⁻¹
    -- Wait: shift W -> g * W first using left Haar invariance!
    have hL := integral_mul_left_eq_self (μ := su3Haar) (fun W : G3 => f (W * g⁻¹)) g
    have hR := su3_int_mul_right f hf g⁻¹
    rw [hL, hR]
    have hL2 := integral_mul_left_eq_self (μ := su3Haar) f g
    exact hL2.symm
  rw [h1]
  exact integral_mul_left_eq_self (μ := su3Haar) f g

private lemma su3_int_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : G3 → E) : (∫ W : G3, f W⁻¹ ∂su3Haar) = ∫ W : G3, f W ∂su3Haar := by
  letI : su3Haar.IsMulRightInvariant := ⟨fun g => by
    letI := Measure.isProbabilityMeasure_map (μ := su3Haar) (continuous_mul_const g).measurable.aemeasurable
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  letI : su3Haar.inv.IsHaarMeasure := {}
  letI : IsProbabilityMeasure su3Haar.inv := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  letI : su3Haar.IsInvInvariant := ⟨Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  exact integral_inv_eq_self f su3Haar

/-! ## 1. Positive-Definite Kernels on `SU(3)` & Positive-Orthant Sufficiency -/

/-- Finite-sum (Bochner / Schur) positive-definiteness of a real kernel `F : G3 → ℝ` on `SU(3)`. -/
def IsPosDefSU3 (F : G3 → ℝ) : Prop :=
  ∀ (n : ℕ) (g : Fin n → G3) (c : Fin n → ℝ),
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * F (g i * (g j)⁻¹)

/-- Continuous `L²(SU(3), su3Haar)` integral positive-definiteness of a kernel `F : G3 → ℝ`. -/
def IsIntegralPosDefSU3 (F : G3 → ℝ) : Prop :=
  ∀ h : C(G3, ℝ),
    0 ≤ ∫ U : G3, ∫ V : G3, h U * h V * F (U * V⁻¹) ∂su3Haar ∂su3Haar

/-- Continuous `L²`-integral positive-definiteness implies finite-sum positive-definiteness on `SU(3)`
via a continuous approximate identity around `1 : G3`. -/
theorem isIntegralPosDef_imp_isPosDef {F : G3 → ℝ} (hF : Continuous F)
    (hI : IsIntegralPosDefSU3 F) : IsPosDefSU3 F := by
  intro n g c
  let S : ℝ := ∑ i : Fin n, ∑ j : Fin n, c i * c j * F (g i * (g j)⁻¹)
  let M : ℝ := ∑ i : Fin n, |c i|
  by_contra hneg
  push Not at hneg
  have hSneg : 0 < -S := by linarith
  let ε : ℝ := (-S) / (2 * (M ^ 2 + 1))
  have hε : 0 < ε := div_pos hSneg (by positivity)
  have hmat_cont : Continuous (fun u : G3 => (su3Mat u : M3)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hnhds : ∀ p : Fin n × Fin n,
      {q : G3 × G3 | |F (g p.1 * q.1 * (g p.2 * q.2)⁻¹) - F (g p.1 * (g p.2)⁻¹)| < ε} ∈
        𝓝 ((1 : G3), (1 : G3)) := by
    intro p
    have hcont_p : Continuous (fun q : G3 × G3 =>
        |F (g p.1 * q.1 * (g p.2 * q.2)⁻¹) - F (g p.1 * (g p.2)⁻¹)|) := by
      refine Continuous.abs ((hF.comp ?_).sub continuous_const)
      exact ((continuous_const.mul continuous_fst).mul
        ((continuous_const.mul continuous_snd).inv))
    have hval0 : |F (g p.1 * (1 : G3) * (g p.2 * (1 : G3))⁻¹) - F (g p.1 * (g p.2)⁻¹)| < ε := by
      simpa using hε
    exact (isOpen_lt hcont_p continuous_const).mem_nhds hval0
  have hinter : (⋂ p : Fin n × Fin n,
      {q : G3 × G3 | |F (g p.1 * q.1 * (g p.2 * q.2)⁻¹) - F (g p.1 * (g p.2)⁻¹)| < ε}) ∈
      𝓝 ((1 : G3), (1 : G3)) :=
    Filter.iInter_mem.mpr hnhds
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hinter
  obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := hinter
  have hU12 : U₁ ∩ U₂ ∈ 𝓝 (1 : G3) := Filter.inter_mem hU₁ hU₂
  obtain ⟨O, hO_sub, hO_open, h1O⟩ := mem_nhds_iff.mp hU12
  let d1 : G3 → ℝ := fun u => ∑ a : Fin 3, ∑ b : Fin 3, ‖su3Mat u a b - (1 : M3) a b‖
  have hd1_cont : Continuous d1 :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_norm.comp ((su3_entry_cont a b).sub continuous_const)
  have hd1_one : d1 1 = 0 := by
    simp [d1, su3Mat_one]
  have hd1_pos {u : G3} (hu : u ≠ 1) : 0 < d1 u := by
    have hne : ∃ a b : Fin 3, su3Mat u a b ≠ (1 : M3) a b := by
      by_contra hall; push Not at hall
      apply hu; apply Subtype.ext; apply Subtype.ext; ext a b; exact hall a b
    obtain ⟨a, b, hab⟩ := hne
    have hp : 0 < ‖su3Mat u a b - (1 : M3) a b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
    have h1 : ‖su3Mat u a b - (1 : M3) a b‖ ≤ ∑ b' : Fin 3, ‖su3Mat u a b' - (1 : M3) a b'‖ :=
      Finset.single_le_sum (f := fun b' => ‖su3Mat u a b' - (1 : M3) a b'‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
    have h2 : (∑ b' : Fin 3, ‖su3Mat u a b' - (1 : M3) a b'‖) ≤ d1 u :=
      Finset.single_le_sum (f := fun a' => ∑ b' : Fin 3, ‖su3Mat u a' b' - (1 : M3) a' b'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    linarith
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ u : G3, d1 u < δ → u ∈ U₁ ∩ U₂ := by
    by_cases hK : (Oᶜ : Set G3).Nonempty
    · obtain ⟨u₀, hu₀K, hmin⟩ := hO_open.isClosed_compl.isCompact.exists_isMinOn hK hd1_cont.continuousOn
      have hu₀_ne : u₀ ≠ 1 := fun h => hu₀K (h ▸ h1O)
      refine ⟨d1 u₀, hd1_pos hu₀_ne, fun u hu => hO_sub ?_⟩
      by_contra huO
      have hge : d1 u₀ ≤ d1 u := hmin huO
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hK
      refine ⟨1, zero_lt_one, fun u _ => hO_sub ?_⟩
      by_contra huO
      have : u ∈ (Oᶜ : Set G3) := huO
      rw [hK] at this; exact this
  obtain ⟨δ, hδ, hδ_sub⟩ := hδ_ex
  let rawBump : G3 → ℝ := fun u => max 0 (δ - d1 u)
  have hraw_cont : Continuous rawBump :=
    continuous_const.max (continuous_const.sub hd1_cont)
  have hraw_nn (u : G3) : 0 ≤ rawBump u := le_max_left 0 _
  have hraw_one : rawBump 1 = δ := by
    simp [rawBump, hd1_one, hδ.le]
  have hZpos : 0 < ∫ u : G3, rawBump u ∂su3Haar :=
    hraw_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) hraw_nn (by rw [hraw_one]; exact hδ.ne')
  let φ : G3 → ℝ := fun u => rawBump u / (∫ w : G3, rawBump w ∂su3Haar)
  have hφ_cont : Continuous φ := hraw_cont.div_const _
  have hφ_nn (u : G3) : 0 ≤ φ u := div_nonneg (hraw_nn u) hZpos.le
  have hφ_int1 : ∫ u : G3, φ u ∂su3Haar = 1 := by
    simp only [φ, integral_div, div_self hZpos.ne']
  have hφ_supp (u : G3) (hu : φ u ≠ 0) : u ∈ U₁ ∩ U₂ := by
    have hr : 0 < rawBump u := lt_of_le_of_ne (hraw_nn u) (fun hz => hu (by simp [φ, ← hz]))
    have hlt : d1 u < δ := by
      have : 0 < δ - d1 u := by
        by_contra hle; push Not at hle
        have : rawBump u = 0 := max_eq_left hle
        linarith
      linarith
    exact hδ_sub u hlt
  let h : C(G3, ℝ) := ⟨fun U => ∑ i : Fin n, c i * φ ((g i)⁻¹ * U),
    continuous_finsetSum _ fun i _ => continuous_const.mul (hφ_cont.comp (continuous_const.mul continuous_id))⟩
  have hnonneg : 0 ≤ ∫ U : G3, ∫ V : G3, h U * h V * F (U * V⁻¹) ∂su3Haar ∂su3Haar := hI h
  -- Expand the double integral over i, j and shift U = g i * u, V = g j * v by left Haar invariance
  have hterm (i j : Fin n) :
      (∫ U : G3, ∫ V : G3, (c i * φ ((g i)⁻¹ * U)) * (c j * φ ((g j)⁻¹ * V)) * F (U * V⁻¹) ∂su3Haar ∂su3Haar) =
        c i * c j * ∫ u : G3, ∫ v : G3, φ u * φ v * F (g i * u * (g j * v)⁻¹) ∂su3Haar ∂su3Haar := by
    have hinner (U : G3) :
        (∫ V : G3, (c i * φ ((g i)⁻¹ * U)) * (c j * φ ((g j)⁻¹ * V)) * F (U * V⁻¹) ∂su3Haar) =
          ∫ v : G3, (c i * φ ((g i)⁻¹ * U)) * (c j * φ v) * F (U * (g j * v)⁻¹) ∂su3Haar := by
      have hsh := integral_mul_left_eq_self (μ := su3Haar)
        (fun V : G3 => (c i * φ ((g i)⁻¹ * U)) * (c j * φ ((g j)⁻¹ * V)) * F (U * V⁻¹)) (g j)
      simpa only [inv_mul_cancel_left] using hsh.symm
    simp_rw [hinner]
    have houter := integral_mul_left_eq_self (μ := su3Haar)
      (fun U : G3 => ∫ v : G3, (c i * φ ((g i)⁻¹ * U)) * (c j * φ v) * F (U * (g j * v)⁻¹) ∂su3Haar) (g i)
    rw [← houter]
    simp only [inv_mul_cancel_left]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v => ?_); ring
  have hexpand :
      (∫ U : G3, ∫ V : G3, h U * h V * F (U * V⁻¹) ∂su3Haar ∂su3Haar) =
        ∑ i : Fin n, ∑ j : Fin n, c i * c j *
          ∫ u : G3, ∫ v : G3, φ u * φ v * F (g i * u * (g j * v)⁻¹) ∂su3Haar ∂su3Haar := by
    have hpt (U V : G3) : h U * h V * F (U * V⁻¹) =
        ∑ i : Fin n, ∑ j : Fin n, (c i * φ ((g i)⁻¹ * U)) * (c j * φ ((g j)⁻¹ * V)) * F (U * V⁻¹) := by
      change (∑ i : Fin n, c i * φ ((g i)⁻¹ * U)) * (∑ j : Fin n, c j * φ ((g j)⁻¹ * V)) * F (U * V⁻¹) = _
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    simp_rw [hpt]
    have hc_inner (U : G3) (i j : Fin n) : Continuous (fun V : G3 =>
        (c i * φ ((g i)⁻¹ * U)) * (c j * φ ((g j)⁻¹ * V)) * F (U * V⁻¹)) :=
      (continuous_const.mul (continuous_const.mul (hφ_cont.comp (continuous_const.mul continuous_id)))).mul
        (hF.comp (continuous_const.mul continuous_inv))
    have hc_outer (i j : Fin n) : Continuous (fun U : G3 =>
        ∫ V : G3, (c i * φ ((g i)⁻¹ * U)) * (c j * φ ((g j)⁻¹ * V)) * F (U * V⁻¹) ∂su3Haar) := by
      have h2 : Continuous (Function.uncurry fun U V : G3 =>
          (c i * φ ((g i)⁻¹ * U)) * (c j * φ ((g j)⁻¹ * V)) * F (U * V⁻¹)) :=
        ((continuous_const.mul (hφ_cont.comp (continuous_const.mul continuous_fst))).mul
          (continuous_const.mul (hφ_cont.comp (continuous_const.mul continuous_snd)))).mul
          (hF.comp (continuous_fst.mul continuous_snd.inv))
      simpa only [MeasureTheory.setIntegral_univ] using
        continuous_parametric_integral_of_continuous h2 isCompact_univ
    have hswap1 (U : G3) :
        (∫ V : G3, ∑ i : Fin n, ∑ j : Fin n,
            (c i * φ ((g i)⁻¹ * U)) * (c j * φ ((g j)⁻¹ * V)) * F (U * V⁻¹) ∂su3Haar) =
          ∑ i : Fin n, ∑ j : Fin n,
            ∫ V : G3, (c i * φ ((g i)⁻¹ * U)) * (c j * φ ((g j)⁻¹ * V)) * F (U * V⁻¹) ∂su3Haar := by
      rw [integral_finsetSum _ fun i _ =>
        (continuous_finsetSum _ fun j _ => hc_inner U i j).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      refine Finset.sum_congr rfl fun i _ =>
        integral_finsetSum _ fun j _ =>
          (hc_inner U i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [hswap1]
    rw [integral_finsetSum _ fun i _ =>
      (continuous_finsetSum _ fun j _ => hc_outer i j).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ =>
      (hc_outer i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun j _ => hterm i j
  -- Bound each pair integral within ε of F (g i * (g j)⁻¹)
  have hpair_err (i j : Fin n) :
      |∫ u : G3, ∫ v : G3, φ u * φ v * F (g i * u * (g j * v)⁻¹) ∂su3Haar ∂su3Haar -
        F (g i * (g j)⁻¹)| ≤ ε := by
    have hconst : F (g i * (g j)⁻¹) =
        ∫ u : G3, ∫ v : G3, φ u * φ v * F (g i * (g j)⁻¹) ∂su3Haar ∂su3Haar := by
      have hin (u : G3) : (∫ v : G3, φ u * φ v * F (g i * (g j)⁻¹) ∂su3Haar) =
          φ u * F (g i * (g j)⁻¹) := by
        rw [integral_mul_const, integral_const_mul, hφ_int1, mul_one]
      simp_rw [hin, integral_mul_const, hφ_int1, one_mul]
    rw [hconst]
    have hc1 : Continuous (Function.uncurry fun u v : G3 => φ u * φ v * F (g i * u * (g j * v)⁻¹)) :=
      ((hφ_cont.comp continuous_fst).mul (hφ_cont.comp continuous_snd)).mul
        (hF.comp ((continuous_const.mul continuous_fst).mul (continuous_const.mul continuous_snd).inv))
    have hc2 : Continuous (Function.uncurry fun u v : G3 => φ u * φ v * F (g i * (g j)⁻¹)) :=
      ((hφ_cont.comp continuous_fst).mul (hφ_cont.comp continuous_snd)).mul continuous_const
    have hci1 : Continuous (fun u : G3 => ∫ v : G3, φ u * φ v * F (g i * u * (g j * v)⁻¹) ∂su3Haar) := by
      simpa only [MeasureTheory.setIntegral_univ] using
        continuous_parametric_integral_of_continuous hc1 isCompact_univ
    have hci2 : Continuous (fun u : G3 => ∫ v : G3, φ u * φ v * F (g i * (g j)⁻¹) ∂su3Haar) := by
      simpa only [MeasureTheory.setIntegral_univ] using
        continuous_parametric_integral_of_continuous hc2 isCompact_univ
    have hsub_eq :
        (∫ u : G3, ∫ v : G3, φ u * φ v * F (g i * u * (g j * v)⁻¹) ∂su3Haar ∂su3Haar) -
        (∫ u : G3, ∫ v : G3, φ u * φ v * F (g i * (g j)⁻¹) ∂su3Haar ∂su3Haar) =
          ∫ u : G3, ∫ v : G3, φ u * φ v * (F (g i * u * (g j * v)⁻¹) - F (g i * (g j)⁻¹)) ∂su3Haar ∂su3Haar := by
      have hc1u (u : G3) : Continuous (fun v : G3 => φ u * φ v * F (g i * u * (g j * v)⁻¹)) :=
        (continuous_const.mul hφ_cont).mul
          (hF.comp (continuous_const.mul (continuous_const.mul continuous_id).inv))
      have hc2u (u : G3) : Continuous (fun v : G3 => φ u * φ v * F (g i * (g j)⁻¹)) :=
        (continuous_const.mul hφ_cont).mul continuous_const
      rw [← integral_sub (cont_int hci1) (cont_int hci2)]
      refine integral_congr_ae (.of_forall fun u => ?_)
      dsimp only
      rw [← integral_sub (cont_int (hc1u u)) (cont_int (hc2u u))]
      refine integral_congr_ae (.of_forall fun v => ?_); ring
    rw [hsub_eq]
    have hpt_le (u v : G3) :
        |φ u * φ v * (F (g i * u * (g j * v)⁻¹) - F (g i * (g j)⁻¹))| ≤ φ u * φ v * ε := by
      by_cases hu : φ u = 0
      · simp [hu]
      · by_cases hv : φ v = 0
        · simp [hv]
        · have hmem : (u, v) ∈ U₁ ×ˢ U₂ := ⟨(hφ_supp u hu).1, (hφ_supp v hv).2⟩
          have hball_uv : |F (g i * u * (g j * v)⁻¹) - F (g i * (g j)⁻¹)| < ε :=
            Set.mem_iInter.mp (hsub hmem) (i, j)
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hφ_nn u) (hφ_nn v))]
          exact mul_le_mul_of_nonneg_left hball_uv.le (mul_nonneg (hφ_nn u) (hφ_nn v))
    have hinner_le (u : G3) :
        |∫ v : G3, φ u * φ v * (F (g i * u * (g j * v)⁻¹) - F (g i * (g j)⁻¹)) ∂su3Haar| ≤
          φ u * ε := by
      have hc3u : Continuous (fun v : G3 => |φ u * φ v * (F (g i * u * (g j * v)⁻¹) - F (g i * (g j)⁻¹))|) :=
        ((continuous_const.mul hφ_cont).mul
          ((hF.comp (continuous_const.mul (continuous_const.mul continuous_id).inv)).sub continuous_const)).abs
      calc _ ≤ ∫ v : G3, |φ u * φ v * (F (g i * u * (g j * v)⁻¹) - F (g i * (g j)⁻¹))| ∂su3Haar :=
              abs_integral_le_integral_abs
        _ ≤ ∫ v : G3, φ u * φ v * ε ∂su3Haar :=
              integral_mono (cont_int hc3u) (cont_int ((continuous_const.mul hφ_cont).mul continuous_const))
                (fun v => hpt_le u v)
        _ = φ u * ε := by
              simp_rw [integral_mul_const, integral_const_mul, hφ_int1, mul_one]
    calc |∫ u : G3, ∫ v : G3, φ u * φ v * (F (g i * u * (g j * v)⁻¹) - F (g i * (g j)⁻¹)) ∂su3Haar ∂su3Haar|
        ≤ ∫ u : G3, |∫ v : G3, φ u * φ v * (F (g i * u * (g j * v)⁻¹) - F (g i * (g j)⁻¹)) ∂su3Haar| ∂su3Haar :=
            abs_integral_le_integral_abs
      _ ≤ ∫ u : G3, φ u * ε ∂su3Haar := by
            have hc3 : Continuous (Function.uncurry fun u v : G3 =>
                φ u * φ v * (F (g i * u * (g j * v)⁻¹) - F (g i * (g j)⁻¹))) :=
              ((hφ_cont.comp continuous_fst).mul (hφ_cont.comp continuous_snd)).mul
                ((hF.comp ((continuous_const.mul continuous_fst).mul (continuous_const.mul continuous_snd).inv)).sub
                  continuous_const)
            have hci3 : Continuous (fun u : G3 =>
                ∫ v : G3, φ u * φ v * (F (g i * u * (g j * v)⁻¹) - F (g i * (g j)⁻¹)) ∂su3Haar) := by
              simpa only [MeasureTheory.setIntegral_univ] using
                continuous_parametric_integral_of_continuous hc3 isCompact_univ
            exact integral_mono (cont_int hci3.abs) (cont_int (hφ_cont.mul continuous_const)) hinner_le
      _ = ε := by rw [integral_mul_const, hφ_int1, one_mul]
  -- Combine into contradiction: 0 ≤ S + M^2 * ε < 0
  rw [hexpand] at hnonneg
  have hdiff :
      (∑ i : Fin n, ∑ j : Fin n, c i * c j *
          ∫ u : G3, ∫ v : G3, φ u * φ v * F (g i * u * (g j * v)⁻¹) ∂su3Haar ∂su3Haar) - S ≤
        M ^ 2 * ε := by
    have hsub_sum :
        (∑ i : Fin n, ∑ j : Fin n, c i * c j *
            ∫ u : G3, ∫ v : G3, φ u * φ v * F (g i * u * (g j * v)⁻¹) ∂su3Haar ∂su3Haar) - S =
          ∑ i : Fin n, ∑ j : Fin n, c i * c j *
            ((∫ u : G3, ∫ v : G3, φ u * φ v * F (g i * u * (g j * v)⁻¹) ∂su3Haar ∂su3Haar) -
              F (g i * (g j)⁻¹)) := by
      simp only [S, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hsub_sum]
    calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, |c i * c j *
              ((∫ u : G3, ∫ v : G3, φ u * φ v * F (g i * u * (g j * v)⁻¹) ∂su3Haar ∂su3Haar) -
                F (g i * (g j)⁻¹))| :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_abs_self _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |c i| * |c j| * ε := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hpair_err i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = M ^ 2 * ε := by
            simp only [M, sq, ← Finset.sum_mul, ← Finset.mul_sum]
  have hMε : M ^ 2 * ε < -S := by
    dsimp [ε]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg M, hSneg]
  linarith

/-- Positive-orthant sufficiency: for ALL `β3 ≥ 0, β8 ≥ 0, β6 ≥ 0`, the 3-operator Boltzmann
kernel `threeOpWeight β3 β8 β6` is BOTH finite-sum AND `L²`-integral positive-definite on `SU(3)`! -/
theorem threeOpWeight_posDef_of_nonneg {β3 β8 β6 : ℝ} (hβ3 : 0 ≤ β3) (hβ8 : 0 ≤ β8) (hβ6 : 0 ≤ β6) :
    IsPosDefSU3 (threeOpWeight β3 β8 β6) ∧ IsIntegralPosDefSU3 (threeOpWeight β3 β8 β6) := by
  let I := EntryCoord ⊕ (AdjCoord ⊕ Sym2Coord)
  let ψ : I → C(G3, ℝ) := fun idx =>
    match idx with
    | Sum.inl k => ⟨fun u => Real.sqrt (β3 / 3) * coord u k, continuous_const.mul (coord_cont k)⟩
    | Sum.inr (Sum.inl k) => ⟨fun u => Real.sqrt (β8 / 8) * coord8 u k, continuous_const.mul (coord8_cont k)⟩
    | Sum.inr (Sum.inr k) => ⟨fun u => Real.sqrt (β6 / 24) * coord6 u k, continuous_const.mul (coord6_cont k)⟩
  have hgram (u v : G3) :
      threeOpWeight β3 β8 β6 (u * v⁻¹) =
        Real.exp (-(β8 / 8)) * Real.exp (1 * ∑ i : I, ψ i u * ψ i v) := by
    have hs3 : Real.sqrt (β3 / 3) * Real.sqrt (β3 / 3) = β3 / 3 := Real.mul_self_sqrt (by linarith)
    have hs8 : Real.sqrt (β8 / 8) * Real.sqrt (β8 / 8) = β8 / 8 := Real.mul_self_sqrt (by linarith)
    have hs6 : Real.sqrt (β6 / 24) * Real.sqrt (β6 / 24) = β6 / 24 := Real.mul_self_sqrt (by linarith)
    have hsum : (∑ i : I, ψ i u * ψ i v) =
        β3 * phi3 (u * v⁻¹) + β8 * (phi8 (u * v⁻¹) + 1 / 8) + β6 * phi6 (u * v⁻¹) := by
      simp only [I, Fintype.sum_sum_type, ψ, ContinuousMap.coe_mk]
      have h3 : (∑ k : EntryCoord, (Real.sqrt (β3 / 3) * coord u k) * (Real.sqrt (β3 / 3) * coord v k)) =
          β3 * phi3 (u * v⁻¹) := by
        have hf (k : EntryCoord) :
            (Real.sqrt (β3 / 3) * coord u k) * (Real.sqrt (β3 / 3) * coord v k) =
              (β3 / 3) * (coord u k * coord v k) := by
          calc _ = (Real.sqrt (β3 / 3) * Real.sqrt (β3 / 3)) * (coord u k * coord v k) := by ring
            _ = _ := by rw [hs3]
        simp_rw [hf, ← Finset.mul_sum]; change (β3 / 3) * _ = β3 * normalizedTrace (u * v⁻¹)
        rw [trace_inner]; ring
      have h8 : (∑ k : AdjCoord, (Real.sqrt (β8 / 8) * coord8 u k) * (Real.sqrt (β8 / 8) * coord8 v k)) =
          β8 * (phi8 (u * v⁻¹) + 1 / 8) := by
        have hf (k : AdjCoord) :
            (Real.sqrt (β8 / 8) * coord8 u k) * (Real.sqrt (β8 / 8) * coord8 v k) =
              (β8 / 8) * (coord8 u k * coord8 v k) := by
          calc _ = (Real.sqrt (β8 / 8) * Real.sqrt (β8 / 8)) * (coord8 u k * coord8 v k) := by ring
            _ = _ := by rw [hs8]
        simp_rw [hf, ← Finset.mul_sum, phi8_gram_eq]; ring
      have h6 : (∑ k : Sym2Coord, (Real.sqrt (β6 / 24) * coord6 u k) * (Real.sqrt (β6 / 24) * coord6 v k)) =
          β6 * phi6 (u * v⁻¹) := by
        have hf (k : Sym2Coord) :
            (Real.sqrt (β6 / 24) * coord6 u k) * (Real.sqrt (β6 / 24) * coord6 v k) =
              (β6 / 24) * (coord6 u k * coord6 v k) := by
          calc _ = (Real.sqrt (β6 / 24) * Real.sqrt (β6 / 24)) * (coord6 u k * coord6 v k) := by ring
            _ = _ := by rw [hs6]
        simp_rw [hf, ← Finset.mul_sum, phi6_sym2_gram_eq]; ring
      rw [h3, h8, h6]; ring
    rw [one_mul, hsum, ← Real.exp_add]
    unfold threeOpWeight; congr 1; ring
  have hInt : IsIntegralPosDefSU3 (threeOpWeight β3 β8 β6) := by
    intro h
    have heq : (∫ U : G3, ∫ V : G3, h U * h V * threeOpWeight β3 β8 β6 (U * V⁻¹) ∂su3Haar ∂su3Haar) =
        Real.exp (-(β8 / 8)) *
          ∫ p : G3 × G3, (h p.1 * h p.2) * Real.exp (1 * ∑ i : I, ψ i p.1 * ψ i p.2)
            ∂su3Haar.prod su3Haar := by
      have hc : Continuous (fun p : G3 × G3 =>
          (h p.1 * h p.2) * Real.exp (1 * ∑ i : I, ψ i p.1 * ψ i p.2)) :=
        ((h.continuous.comp continuous_fst).mul (h.continuous.comp continuous_snd)).mul
          (Real.continuous_exp.comp (continuous_const.mul
            (continuous_finsetSum _ fun i _ =>
              ((ψ i).continuous.comp continuous_fst).mul ((ψ i).continuous.comp continuous_snd))))
      rw [integral_prod _ (cont_int hc), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun U => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun V => ?_)
      dsimp only; rw [hgram U V]; ring
    rw [heq]
    exact mul_nonneg (Real.exp_pos _).le (exp_gram_nonneg su3Haar ψ h 1 zero_le_one)
  exact ⟨isIntegralPosDef_imp_isPosDef (threeOpWeight_continuous β3 β8 β6) hInt, hInt⟩

/-! ## 2. Universal Reflection-Positivity No-Go Theorem (`3 β_8 + 4 β_6 < 0`, ALL `β_3 ∈ ℝ`) -/

/-- The 1-parameter subgroup `D(θ) = diag(e^{iθ}, e^{-iθ}, 1) ∈ SU(3)`. -/
def diagRot (θ : ℝ) : G3 :=
  diagPhaseG (Complex.exp (Complex.I * θ)) (Complex.exp (-(Complex.I * θ)))
    (by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ)
    (by rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I (-θ))

private lemma diagRot_entry (θ : ℝ) (a b : Fin 3) :
    su3Mat (diagRot θ) a b =
      Matrix.diagonal ![Complex.exp (Complex.I * θ), Complex.exp (-(Complex.I * θ)), 1] a b := by
  have hprod : starRingEnd ℂ (Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, map_one]
  change Matrix.diagonal ![Complex.exp (Complex.I * θ), Complex.exp (-(Complex.I * θ)),
    starRingEnd ℂ (Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ)))] a b = _
  rw [hprod]

theorem diagRot_mul_inv (θ₁ θ₂ : ℝ) :
    diagRot θ₁ * (diagRot θ₂)⁻¹ = diagRot (θ₁ - θ₂) := by
  apply Subtype.ext; apply Subtype.ext
  change su3Mat (diagRot θ₁) * star (su3Mat (diagRot θ₂)) = su3Mat (diagRot (θ₁ - θ₂))
  ext a b
  have h1 : su3Mat (diagRot θ₁) =
      Matrix.diagonal ![Complex.exp (Complex.I * θ₁), Complex.exp (-(Complex.I * θ₁)), 1] := by
    ext p q; exact diagRot_entry θ₁ p q
  have h2 : su3Mat (diagRot θ₂) =
      Matrix.diagonal ![Complex.exp (Complex.I * θ₂), Complex.exp (-(Complex.I * θ₂)), 1] := by
    ext p q; exact diagRot_entry θ₂ p q
  have h3 : su3Mat (diagRot (θ₁ - θ₂)) =
      Matrix.diagonal ![Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)),
        Complex.exp (-(Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ))), 1] := by
    ext p q; exact diagRot_entry (θ₁ - θ₂) p q
  rw [h1, h2, h3]
  change (Matrix.diagonal ![Complex.exp (Complex.I * (θ₁ : ℂ)), Complex.exp (-(Complex.I * (θ₁ : ℂ))), 1] *
    (Matrix.diagonal ![Complex.exp (Complex.I * (θ₂ : ℂ)), Complex.exp (-(Complex.I * (θ₂ : ℂ))), 1]).conjTranspose) a b = _
  have hv (θ : ℝ) (i : Fin 3) :
      (![Complex.exp (Complex.I * (θ : ℂ)), Complex.exp (-(Complex.I * (θ : ℂ))), 1] : Fin 3 → ℂ) i =
      if i.val = 0 then Complex.exp (Complex.I * (θ : ℂ))
      else if i.val = 1 then Complex.exp (-(Complex.I * (θ : ℂ)))
      else 1 := by fin_cases i <;> rfl
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq, Pi.star_apply, hv]
    fin_cases a <;> simp
    · have hc : (starRingEnd ℂ) (Complex.exp (Complex.I * (θ₂ : ℂ))) = Complex.exp (-(Complex.I * (θ₂ : ℂ))) := by
        rw [← Complex.exp_conj]; simp [mul_comm]
      rw [hc, ← Complex.exp_add]; congr 1; ring
    · have hc : (starRingEnd ℂ) (Complex.exp (-(Complex.I * (θ₂ : ℂ)))) = Complex.exp (Complex.I * (θ₂ : ℂ)) := by
        rw [← Complex.exp_conj]; simp [mul_comm]
      rw [hc, ← Complex.exp_add]; congr 1; ring
  · rw [Matrix.diagonal_apply, Matrix.diagonal_apply, if_neg hab, if_neg hab]

private lemma diagRot_trace (θ : ℝ) :
    (su3Mat (diagRot θ)).trace = ((1 + 2 * Real.cos θ : ℝ) : ℂ) := by
  have h1 : su3Mat (diagRot θ) =
      Matrix.diagonal ![Complex.exp (Complex.I * θ), Complex.exp (-(Complex.I * θ)), 1] := by
    ext p q; exact diagRot_entry θ p q
  rw [h1, Matrix.trace_diagonal, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  have hcos : Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) =
      2 * Complex.cos (θ : ℂ) := by
    rw [mul_comm Complex.I (θ : ℂ), ← neg_mul, Complex.cos]; ring
  push_cast
  linear_combination hcos

private lemma diagRot_sq_trace (θ : ℝ) :
    (su3Mat (diagRot θ) * su3Mat (diagRot θ)).trace = ((1 + 2 * Real.cos (2 * θ) : ℝ) : ℂ) := by
  have h1 : su3Mat (diagRot θ) =
      Matrix.diagonal ![Complex.exp (Complex.I * θ), Complex.exp (-(Complex.I * θ)), 1] := by
    ext p q; exact diagRot_entry θ p q
  rw [h1, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, mul_one, ← Complex.exp_add]
  have he1 : Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = Complex.I * ((2 * θ : ℝ) : ℂ) := by
    push_cast; ring
  have he2 : -(Complex.I * (θ : ℂ)) + -(Complex.I * (θ : ℂ)) = -(Complex.I * ((2 * θ : ℝ) : ℂ)) := by
    push_cast; ring
  rw [he1, he2]
  have htr := diagRot_trace (2 * θ)
  have h2 : su3Mat (diagRot (2 * θ)) =
      Matrix.diagonal ![Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)),
        Complex.exp (-(Complex.I * ((2 * θ : ℝ) : ℂ))), 1] := by
    ext p q; exact diagRot_entry (2 * θ) p q
  rw [h2, Matrix.trace_diagonal, Fin.sum_univ_three] at htr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at htr
  exact htr

theorem phi3_diagRot (θ : ℝ) : phi3 (diagRot θ) = 1 / 3 + (2 / 3 : ℝ) * Real.cos θ := by
  change (su3Mat (diagRot θ)).trace.re / 3 = _
  rw [diagRot_trace, Complex.ofReal_re]; ring

theorem phi8_diagRot (θ : ℝ) :
    phi8 (diagRot θ) = 1 / 4 + (1 / 2 : ℝ) * Real.cos θ + (1 / 4 : ℝ) * Real.cos (2 * θ) := by
  unfold phi8
  rw [diagRot_trace, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 := Real.cos_two_mul θ
  linarith

theorem phi6_diagRot (θ : ℝ) :
    phi6 (diagRot θ) = 1 / 3 + (1 / 3 : ℝ) * Real.cos θ + (1 / 3 : ℝ) * Real.cos (2 * θ) := by
  unfold phi6
  rw [diagRot_trace, diagRot_sq_trace]
  have hre : (((1 + 2 * Real.cos θ : ℝ) : ℂ) ^ 2 + ((1 + 2 * Real.cos (2 * θ) : ℝ) : ℂ)).re =
      (1 + 2 * Real.cos θ) ^ 2 + (1 + 2 * Real.cos (2 * θ)) := by
    norm_cast
  rw [hre]
  have h2 := Real.cos_two_mul θ
  linarith

theorem threeOpWeight_diagRot (β3 β8 β6 θ : ℝ) :
    threeOpWeight β3 β8 β6 (diagRot θ) =
      Real.exp (β3 / 3 + β8 / 4 + β6 / 3) *
        Real.exp (((2 / 3 : ℝ) * β3 + (1 / 2 : ℝ) * β8 + (1 / 3 : ℝ) * β6) * Real.cos θ +
          ((3 * β8 + 4 * β6) / 12) * Real.cos (2 * θ)) := by
  unfold threeOpWeight
  rw [phi3_diagRot, phi8_diagRot, phi6_diagRot, ← Real.exp_add]
  congr 1; ring

/-- Helper bijection `ℕ × ℕ ≃ ℤ × ℕ` sending `(j, k) ↦ (j - k, min j k)` for Laurent grouping. -/
private def natProdEquivIntNat : ℕ × ℕ ≃ ℤ × ℕ where
  toFun p := ((p.1 : ℤ) - (p.2 : ℤ), min p.1 p.2)
  invFun q := if 0 ≤ q.1 then (q.2 + q.1.natAbs, q.2) else (q.2, q.2 + q.1.natAbs)
  left_inv p := by
    rcases p with ⟨j, k⟩
    by_cases h : k ≤ j
    · have h0 : (0 : ℤ) ≤ (j : ℤ) - (k : ℤ) := by omega
      simp only [h0, ↓reduceIte, min_eq_right h]
      exact Prod.ext (by omega) (by omega)
    · have h0 : ¬ ((0 : ℤ) ≤ (j : ℤ) - (k : ℤ)) := by omega
      simp only [h0, ↓reduceIte, min_eq_left (Nat.le_of_not_ge h)]
      exact Prod.ext (by omega) (by omega)
  right_inv q := by
    rcases q with ⟨n, m⟩
    by_cases h : 0 ≤ n
    · simp only [h, ↓reduceIte]
      ext <;> dsimp <;> omega
    · simp only [h, ↓reduceIte]
      ext <;> dsimp <;> omega

/-- Elementary proof that `f(θ) = exp(a cos θ + b cos(2θ))` is NEVER finite-sum positive-definite
on `(ℝ, +)` whenever `b < 0` (for ANY `a ∈ ℝ`!). -/
theorem not_posDef_exp_cos_cos2 {a b : ℝ} (hb : b < 0)
    (hpd : ∀ (n : ℕ) (x : Fin n → ℝ) (c : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j *
        Real.exp (a * Real.cos (x i - x j) + b * Real.cos (2 * (x i - x j)))) :
    False := by
  let f : ℝ → ℝ := fun θ => Real.exp (a * Real.cos θ + b * Real.cos (2 * θ))
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp
      ((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
  have hf_per (θ : ℝ) : f (θ + 2 * Real.pi) = f θ := by
    simp only [f, Real.cos_add_two_pi]
    have h2 : 2 * (θ + 2 * Real.pi) = 2 * θ + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [h2, Real.cos_add_nat_mul_two_pi]
  have hf_per_int (θ : ℝ) (m : ℤ) : f (θ + m * (2 * Real.pi)) = f θ := by
    simp only [f, Real.cos_add_int_mul_two_pi]
    have h2 : 2 * (θ + m * (2 * Real.pi)) = 2 * θ + (2 * m : ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [h2, Real.cos_add_int_mul_two_pi]
  -- Step 1: Nonnegativity of all Fourier cosine integrals ∫_0^{2π} f(θ) cos(k θ) dθ ≥ 0
  have hfourier_nn (k : ℤ) : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * Real.cos (k * θ) := by
    let g : ℝ → ℝ := fun θ => f θ * Real.cos (k * θ)
    have hg_cont : Continuous g :=
      hf_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hg_per_int (θ : ℝ) (m : ℤ) : g (θ + m * (2 * Real.pi)) = g θ := by
      simp only [g, hf_per_int]
      have harg : (k : ℝ) * (θ + m * (2 * Real.pi)) = (k : ℝ) * θ + (k * m : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    -- For every M ≥ 1, the uniform Riemann sum (2π/M) ∑_{r < M} g(2π r / M) ≥ 0
    have hriem (M : ℕ) (hM : 0 < M) :
        0 ≤ (2 * Real.pi / M) * ∑ r ∈ Finset.range M, g (2 * Real.pi * r / M) := by
      let x : Fin M → ℝ := fun j => 2 * Real.pi * (j.val : ℝ) / M
      have h1 := hpd M x (fun j => Real.cos (k * x j))
      have h2 := hpd M x (fun j => Real.sin (k * x j))
      have hsum_nn : 0 ≤ ∑ i : Fin M, ∑ j : Fin M, g (x i - x j) := by
        have hadd : 0 ≤ (∑ i : Fin M, ∑ j : Fin M,
            Real.cos (k * x i) * Real.cos (k * x j) * f (x i - x j)) +
            (∑ i : Fin M, ∑ j : Fin M,
            Real.sin (k * x i) * Real.sin (k * x j) * f (x i - x j)) := add_nonneg h1 h2
        refine hadd.trans_eq ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcos : Real.cos (k * x i) * Real.cos (k * x j) +
            Real.sin (k * x i) * Real.sin (k * x j) = Real.cos (k * (x i - x j)) := by
          rw [mul_sub, Real.cos_sub]
        dsimp [g]; linear_combination f (x i - x j) * hcos
      have hinner (j : Fin M) :
          (∑ i : Fin M, g (x i - x j)) = ∑ r ∈ Finset.range M, g (2 * Real.pi * r / M) := by
        letI : NeZero M := ⟨hM.ne'⟩
        let e : Fin M ≃ Fin M := Equiv.addRight j
        rw [← Equiv.sum_comp e (fun i => g (x i - x j))]
        have hpt (r : Fin M) : g (x (e r) - x j) = g (2 * Real.pi * r.val / M) := by
          have hval : (e r).val = (r.val + j.val) % M := rfl
          have hmod : ((r.val + j.val : ℕ) : ℝ) = ((r.val + j.val) % M : ℕ) + M * ((r.val + j.val) / M : ℕ) := by
            have := Nat.mod_add_div (r.val + j.val) M
            exact_mod_cast this.symm
          let mInt : ℤ := -(((r.val + j.val) / M : ℕ) : ℤ)
          have hdiff : x (e r) - x j = 2 * Real.pi * r.val / M + (mInt : ℝ) * (2 * Real.pi) := by
            dsimp [x, mInt]; rw [hval]
            have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
            have hlin : (((r.val + j.val) % M : ℕ) : ℝ) - (j.val : ℝ) =
                (r.val : ℝ) - (M : ℝ) * (((r.val + j.val) / M : ℕ) : ℝ) := by
              push_cast at hmod; linarith
            push_cast
            calc 2 * Real.pi * ↑((r.val + j.val) % M) / ↑M - 2 * Real.pi * ↑j.val / ↑M
                = 2 * Real.pi * (↑((r.val + j.val) % M) - ↑j.val) / ↑M := by ring
              _ = 2 * Real.pi * (↑r.val - ↑M * ↑((r.val + j.val) / M)) / ↑M := by rw [hlin]
              _ = 2 * Real.pi * ↑r.val / ↑M + -↑((r.val + j.val) / M) * (2 * Real.pi) := by
                    field_simp [hMne]; ring
          rw [hdiff, hg_per_int]
        simp_rw [hpt]
        rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => g (2 * Real.pi * r / M)) M]
      rw [Finset.sum_comm] at hsum_nn
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_nn
      have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      have hsr_nn : 0 ≤ ∑ r ∈ Finset.range M, g (2 * Real.pi * r / M) :=
        nonneg_of_mul_nonneg_right hsum_nn hMpos
      exact mul_nonneg (div_nonneg (by positivity) hMpos.le) hsr_nn
    -- Pass from uniform Riemann sums to the interval integral via uniform continuity on [0, 2π]
    by_contra hlt
    push Not at hlt
    let I0 := ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ
    have hI0 : 0 < -I0 := by linarith
    let ε : ℝ := (-I0) / (4 * Real.pi)
    have hε : 0 < ε := div_pos hI0 (by positivity)
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hg_cont.continuousOn (s := Set.Icc 0 (2 * Real.pi)))
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδ_prop⟩ := huc ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (2 * Real.pi / δ)
    have hMpos : 0 < M := by
      have : (0 : ℝ) < M := lt_trans (div_pos (by positivity) hδ) hM_gt
      exact_mod_cast this
    have hstep_lt : 2 * Real.pi / M < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hMpos)]
      have h1 := (div_lt_iff₀ hδ).mp hM_gt
      linarith
    let pt : ℕ → ℝ := fun r => 2 * Real.pi * r / M
    have hsplit : I0 = ∑ r ∈ Finset.range M, ∫ θ in pt r..pt (r + 1), g θ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g) (a := pt) (n := M)
        (fun r _ => hg_cont.intervalIntegrable _ _)
      have hp0 : pt 0 = 0 := by simp [pt]
      have hpM : pt M = 2 * Real.pi := by
        dsimp [pt]; exact mul_div_cancel_right₀ (2 * Real.pi) (Nat.cast_ne_zero.mpr hMpos.ne')
      rw [hp0, hpM] at h
      exact h.symm
    have hsub_ge (r : ℕ) (hr : r ∈ Finset.range M) :
        (2 * Real.pi / M) * (g (pt r) - ε) ≤ ∫ θ in pt r..pt (r + 1), g θ := by
      have hrM : r < M := Finset.mem_range.mp hr
      have hle : pt r ≤ pt (r + 1) := by
        dsimp [pt]
        have : (r : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.le_succ r
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity))
          (Nat.cast_nonneg M)
      have hwidth : pt (r + 1) - pt r = 2 * Real.pi / M := by
        dsimp [pt]; push_cast; ring
      have hpt_r_mem : pt r ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        refine ⟨div_nonneg (by positivity) (Nat.cast_nonneg M), ?_⟩
        dsimp [pt]
        rw [div_le_iff₀ (Nat.cast_pos.mpr hMpos)]
        have hrle : (r : ℝ) ≤ M := by exact_mod_cast hrM.le
        nlinarith [Real.pi_pos]
      have hconst_int : ∫ _θ in pt r..pt (r + 1), (g (pt r) - ε) = (2 * Real.pi / M) * (g (pt r) - ε) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hwidth]
      rw [← hconst_int]
      refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
        (hg_cont.intervalIntegrable _ _) fun θ hθ => ?_
      have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        refine ⟨le_trans hpt_r_mem.1 hθ.1, le_trans hθ.2 ?_⟩
        dsimp [pt]
        rw [div_le_iff₀ (Nat.cast_pos.mpr hMpos)]
        have hr1 : ((r + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.succ_le_of_lt hrM
        nlinarith [Real.pi_pos]
      have hdist : dist θ (pt r) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hθ.1)]
        have : θ - pt r ≤ pt (r + 1) - pt r := sub_le_sub_right hθ.2 _
        linarith [hwidth, hstep_lt]
      have hdiff := hδ_prop θ hθ_mem (pt r) hpt_r_mem hdist
      rw [Real.dist_eq, abs_lt] at hdiff
      linarith
    have htot : (2 * Real.pi / M) * ∑ r ∈ Finset.range M, g (pt r) - 2 * Real.pi * ε ≤ I0 := by
      rw [hsplit]
      have h1 := Finset.sum_le_sum hsub_ge
      have h2 : (∑ r ∈ Finset.range M, (2 * Real.pi / M) * (g (pt r) - ε)) =
          (2 * Real.pi / M) * ∑ r ∈ Finset.range M, g (pt r) - 2 * Real.pi * ε := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_sub]
        congr 1
        have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
        field_simp [hMne]
      linarith
    have hriemM := hriem M hMpos
    have h2piε : 2 * Real.pi * ε = -I0 / 2 := by
      dsimp [ε]; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]; ring
    linarith
  -- Step 2: Explicit entire Laurent expansion of G(w) = exp((a/2)(w + w⁻¹) + (b/2)(w² + w⁻²))
  -- Build H(z) = exp((a/2) z) * exp((b/2) z²) = ∑' k : ℕ, α k * z ^ k
  let e1 (j : ℕ) : ℝ := (a / 2) ^ j / (j.factorial : ℝ)
  let e2 (m : ℕ) : ℝ := if m % 2 = 0 then (b / 2) ^ (m / 2) / ((m / 2).factorial : ℝ) else 0
  let α (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), e1 j * e2 (k - j)
  have he1_sum (r : ℝ) : Summable (fun j : ℕ => ‖(e1 j : ℂ) * ((r : ℂ) ^ j)‖) := by
    have h := Real.summable_pow_div_factorial (|a / 2| * |r|)
    refine h.congr fun j => ?_
    simp only [e1, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_div, Nat.abs_cast, mul_pow, mul_div_right_comm]
  have he2_sum (r : ℝ) : Summable (fun m : ℕ => ‖(e2 m : ℂ) * ((r : ℂ) ^ m)‖) := by
    have h0 := Real.summable_pow_div_factorial (|b / 2| * (|r| ^ 2))
    have hinj2 : Function.Injective (fun n : ℕ => 2 * n) := fun x y h => by dsimp at h; omega
    have hcomp : Summable (fun m : ℕ => if m % 2 = 0 then
        (|b / 2| * |r| ^ 2) ^ (m / 2) / ((m / 2).factorial : ℝ) else 0) := by
      rw [← hinj2.summable_iff (by
        intro m hm
        simp only [Set.mem_range, not_exists] at hm
        have hmod : m % 2 ≠ 0 := fun h0 => hm (m / 2) (by omega)
        simp [hmod])]
      refine h0.congr fun n => ?_
      dsimp only [Function.comp_apply]
      have hmod : (2 * n) % 2 = 0 := by omega
      have hdiv : (2 * n) / 2 = n := by omega
      simp [hmod, hdiv]
    refine hcomp.congr fun m => ?_
    by_cases hm : m % 2 = 0
    · have hm2 : 2 * (m / 2) = m := by omega
      simp only [e2, hm, ↓reduceIte, norm_mul, norm_div, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_div, Nat.abs_cast, mul_pow, ← pow_mul, hm2, mul_div_right_comm]
    · simp [e2, hm]
  have hα_sum (r : ℝ) : Summable (fun k : ℕ => |α k| * |r| ^ k) := by
    have h1 : Summable (fun j : ℕ => |e1 j| * |r| ^ j) := (he1_sum r).congr fun j => by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    have h2 : Summable (fun m : ℕ => |e2 m| * |r| ^ m) := (he2_sum r).congr fun m => by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    have hanti : Summable (fun k : ℕ => ∑ j ∈ Finset.range (k + 1),
        (|e1 j| * |r| ^ j) * (|e2 (k - j)| * |r| ^ (k - j))) := by
      have h1n : Summable (fun j : ℕ => ‖|e1 j| * |r| ^ j‖) :=
        h1.congr fun j => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg (e1 j)) (pow_nonneg (abs_nonneg r) j))]
      have h2n : Summable (fun m : ℕ => ‖|e2 m| * |r| ^ m‖) :=
        h2.congr fun m => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg (e2 m)) (pow_nonneg (abs_nonneg r) m))]
      have hnn := summable_norm_sum_mul_range_of_summable_norm h1n h2n
      refine hnn.congr fun k => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hanti
    calc |α k| * |r| ^ k
        ≤ (∑ j ∈ Finset.range (k + 1), |e1 j * e2 (k - j)|) * |r| ^ k :=
            mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg (abs_nonneg _) _)
      _ = ∑ j ∈ Finset.range (k + 1), |e1 j * e2 (k - j)| * |r| ^ k := Finset.sum_mul ..
      _ = ∑ j ∈ Finset.range (k + 1), (|e1 j| * |r| ^ j) * (|e2 (k - j)| * |r| ^ (k - j)) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hpow : |r| ^ j * |r| ^ (k - j) = |r| ^ k := by
              rw [← pow_add, Nat.add_sub_cancel' hle]
            rw [abs_mul, ← hpow]; ring
  have hH_eq (z : ℂ) :
      Complex.exp ((a / 2 : ℂ) * z + (b / 2 : ℂ) * z ^ 2) = ∑' k : ℕ, (α k : ℂ) * z ^ k := by
    rw [Complex.exp_add]
    have h1 : Complex.exp ((a / 2 : ℂ) * z) = ∑' j : ℕ, (e1 j : ℂ) * z ^ j := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      refine tsum_congr fun j => ?_
      simp only [e1, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
        Complex.ofReal_ofNat, div_mul_eq_mul_div]
      rw [← mul_pow]; ring
    have h2 : Complex.exp ((b / 2 : ℂ) * z ^ 2) = ∑' m : ℕ, (e2 m : ℂ) * z ^ m := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      have hinj : Function.Injective (fun n : ℕ => 2 * n) := fun x y h => by dsimp at h; omega
      have hsupp : Function.support (fun m : ℕ => (e2 m : ℂ) * z ^ m) ⊆ Set.range (fun n : ℕ => 2 * n) := by
        intro m hm
        simp only [Function.mem_support, ne_eq] at hm
        have hmod : m % 2 = 0 := by
          by_contra hne; apply hm; simp [e2, hne]
        exact ⟨m / 2, by dsimp; omega⟩
      rw [← hinj.tsum_eq hsupp]
      refine tsum_congr fun n => ?_
      have hmod : (2 * n) % 2 = 0 := by omega
      have hdiv : (2 * n) / 2 = n := by omega
      simp only [e2, hmod, hdiv, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_natCast, Complex.ofReal_ofNat, div_mul_eq_mul_div]
      rw [mul_div_right_comm, mul_pow, ← pow_mul]
    have hs1 : Summable (fun j : ℕ => ‖(e1 j : ℂ) * z ^ j‖) := by
      simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm] using he1_sum ‖z‖
    have hs2 : Summable (fun m : ℕ => ‖(e2 m : ℂ) * z ^ m‖) := by
      simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm] using he2_sum ‖z‖
    rw [h1, h2, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs1 hs2]
    refine tsum_congr fun k => ?_
    simp only [α, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : z ^ j * z ^ (k - j) = z ^ k := by rw [← pow_add, Nat.add_sub_cancel' hle]
    linear_combination ((e1 j : ℂ) * (e2 (k - j) : ℂ)) * hpow
  -- Step 3: Define the real Laurent coefficients q(n) = ∑' m, α(m + |n|) * α(m)
  let q (n : ℤ) : ℝ := ∑' m : ℕ, α (m + n.natAbs) * α m
  have hG_laurent (w : ℂ) (hw : w ≠ 0) :
      Summable (fun n : ℤ => ‖(q n : ℂ) * w ^ n‖) ∧
      Complex.exp ((a / 2 : ℂ) * (w + w⁻¹) + (b / 2 : ℂ) * (w ^ 2 + w⁻¹ ^ 2)) =
        ∑' n : ℤ, (q n : ℂ) * w ^ n := by

    have hα_w : Summable (fun j : ℕ => ‖(α j : ℂ) * w ^ j‖) := by
      refine (hα_sum ‖w‖).congr fun j => ?_
      simp [Complex.norm_real, Real.norm_eq_abs, abs_norm]
    have hα_winv : Summable (fun k : ℕ => ‖(α k : ℂ) * (w⁻¹) ^ k‖) := by
      refine (hα_sum ‖w⁻¹‖).congr fun k => ?_
      simp [Complex.norm_real, Real.norm_eq_abs, abs_norm]
    have hprod_norm : Summable (fun p : ℕ × ℕ => ‖((α p.1 : ℂ) * w ^ p.1) * ((α p.2 : ℂ) * (w⁻¹) ^ p.2)‖) := by
      have hmul := summable_mul_of_summable_norm hα_w hα_winv
      exact hmul.norm
    have hprod_eq :
        Complex.exp ((a / 2 : ℂ) * (w + w⁻¹) + (b / 2 : ℂ) * (w ^ 2 + w⁻¹ ^ 2)) =
          ∑' p : ℕ × ℕ, ((α p.1 : ℂ) * w ^ p.1) * ((α p.2 : ℂ) * (w⁻¹) ^ p.2) := by
      have hsplit : (a / 2 : ℂ) * (w + w⁻¹) + (b / 2 : ℂ) * (w ^ 2 + w⁻¹ ^ 2) =
          ((a / 2 : ℂ) * w + (b / 2 : ℂ) * w ^ 2) + ((a / 2 : ℂ) * w⁻¹ + (b / 2 : ℂ) * (w⁻¹) ^ 2) := by
        ring
      rw [hsplit, Complex.exp_add, hH_eq w, hH_eq w⁻¹,
        tsum_mul_tsum_of_summable_norm hα_w hα_winv]
    -- Reindex via natProdEquivIntNat : ℕ × ℕ ≃ ℤ × ℕ
    have hpt_z (p : ℕ × ℕ) :
        ((α p.1 : ℂ) * w ^ p.1) * ((α p.2 : ℂ) * (w⁻¹) ^ p.2) =
          ((α p.1 * α p.2 : ℝ) : ℂ) * w ^ ((p.1 : ℤ) - (p.2 : ℤ)) := by
      rw [zpow_sub₀ hw, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
      push_cast; ring
    let term : ℤ × ℕ → ℂ := fun nm =>
      ((α (nm.2 + nm.1.natAbs) * α nm.2 : ℝ) : ℂ) * w ^ nm.1
    have hreidx (nm : ℤ × ℕ) :
        (((α (natProdEquivIntNat.symm nm).1 : ℂ) * w ^ (natProdEquivIntNat.symm nm).1) *
         ((α (natProdEquivIntNat.symm nm).2 : ℂ) * (w⁻¹) ^ (natProdEquivIntNat.symm nm).2)) =
          term nm := by
      rw [hpt_z]
      rcases nm with ⟨n, m⟩
      dsimp only [term, natProdEquivIntNat, Equiv.coe_fn_symm_mk]
      by_cases h0 : 0 ≤ n
      · simp only [h0, ↓reduceIte]
        congr 1; congr 1; omega
      · simp only [h0, ↓reduceIte]
        have hcomm : α m * α (m + n.natAbs) = α (m + n.natAbs) * α m := mul_comm _ _
        rw [hcomm]; congr 1; congr 1; omega
    have hterm_norm : Summable (fun nm : ℤ × ℕ => ‖term nm‖) := by
      have h := (natProdEquivIntNat.symm.summable_iff).mpr hprod_norm
      exact h.congr fun nm => congrArg norm (hreidx nm)
    have hterm_sum : Summable term := hterm_norm.of_norm
    have hinner_sum (n : ℤ) : Summable (fun m : ℕ => α (m + n.natAbs) * α m) := by
      have h1 : Summable (fun m : ℕ => ‖term (n, m)‖) := hterm_norm.comp_injective (fun x y h => by simpa using h)
      have hwne : ‖w ^ n‖ ≠ 0 := norm_ne_zero_iff.mpr (zpow_ne_zero n hw)
      have h2 : Summable (fun m : ℕ => |α (m + n.natAbs) * α m|) := by
        have h3 := h1.mul_right (‖w ^ n‖)⁻¹
        refine h3.congr fun m => ?_
        simp only [term, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_inv_cancel_right₀ hwne,
          ← abs_mul]
      exact h2.of_abs
    have hq_norm_sum : Summable (fun n : ℤ => ‖(q n : ℂ) * w ^ n‖) := by
      have houter : Summable (fun n : ℤ => ∑' m : ℕ, ‖term (n, m)‖) :=
        hterm_norm.prod
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) houter
      have heq_inner : (q n : ℂ) * w ^ n = ∑' m : ℕ, term (n, m) := by
        dsimp [q, term]
        rw [Complex.ofReal_tsum, ← tsum_mul_right]
      rw [heq_inner]
      exact norm_tsum_le_tsum_norm (hterm_norm.comp_injective (fun x y h => by simpa using h))
    refine ⟨hq_norm_sum, ?_⟩
    rw [hprod_eq, ← Equiv.tsum_eq natProdEquivIntNat.symm]
    simp_rw [hreidx]
    rw [hterm_sum.tsum_prod]
    refine tsum_congr fun n => ?_
    dsimp [q, term]
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
  -- Step 4: Identify q(k) = (1/(2π)) ∫_0^{2π} f(θ) cos(k θ) dθ ≥ 0 and q(0) > 0
  have hq_eq_fourier (k : ℤ) :
      2 * Real.pi * q k = ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * Real.cos (k * θ) := by
    have h1 := hG_laurent 1 one_ne_zero
    have hq_abs_sum : Summable (fun n : ℤ => |q n|) := by
      refine h1.1.congr fun n => ?_
      simp [Complex.norm_real, Real.norm_eq_abs]
    let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    let F_term (n : ℤ) (θ : ℝ) : ℂ :=
      (q n : ℂ) * Complex.exp (Complex.I * ((n - k : ℤ) : ℂ) * (θ : ℂ))
    have hF_norm (n : ℤ) (θ : ℝ) : ‖F_term n θ‖ = |q n| := by
      dsimp [F_term]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show Complex.I * ((n - k : ℤ) : ℂ) * (θ : ℂ) = (((n - k : ℤ) * θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hF_cont (n : ℤ) : Continuous (F_term n) :=
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
    have hF_int (n : ℤ) : Integrable (F_term n) μ :=
      (hF_cont n).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hF_int_sum : Summable (fun n : ℤ => ∫ θ, ‖F_term n θ‖ ∂μ) := by
      have hmeas : μ.real Set.univ = 2 * Real.pi := by
        simp [μ, Measure.real, Real.volume_Ioc, Real.pi_pos.le]
      have heq (n : ℤ) : (∫ θ, ‖F_term n θ‖ ∂μ) = (2 * Real.pi) * |q n| := by
        simp_rw [hF_norm]
        rw [integral_const, smul_eq_mul, hmeas]
      simp_rw [heq]
      exact hq_abs_sum.mul_left (2 * Real.pi)
    have hswap := integral_tsum_of_summable_integral_norm hF_int hF_int_sum
    -- Pointwise ∑' n, F_term n θ = (f θ : ℂ) * exp(-i k θ)
    have hpt_sum (θ : ℝ) :
        (∑' n : ℤ, F_term n θ) = (f θ : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) := by
      let w := Complex.exp (Complex.I * (θ : ℂ))
      have hw : w ≠ 0 := Complex.exp_ne_zero _
      have hL := (hG_laurent w hw).2
      have hw_add : w + w⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
        dsimp [w]
        rw [← Complex.exp_neg, mul_comm Complex.I (θ : ℂ), ← neg_mul,
          Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
        ring
      have hw2_add : w ^ 2 + w⁻¹ ^ 2 = ((2 * Real.cos (2 * θ) : ℝ) : ℂ) := by
        dsimp [w]
        rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul]
        have h1 : (2 : ℕ) * (Complex.I * (θ : ℂ)) = (2 * (θ : ℂ)) * Complex.I := by push_cast; ring
        have h2 : (2 : ℕ) * -(Complex.I * (θ : ℂ)) = -(2 * (θ : ℂ)) * Complex.I := by push_cast; ring
        rw [h1, h2]
        push_cast
        rw [Complex.cos]; ring
      have hGval : Complex.exp ((a / 2 : ℂ) * (w + w⁻¹) + (b / 2 : ℂ) * (w ^ 2 + w⁻¹ ^ 2)) = (f θ : ℂ) := by
        rw [hw_add, hw2_add]
        dsimp [f]
        rw [Complex.ofReal_exp]
        congr 1; push_cast; ring
      rw [hGval] at hL
      rw [hL, ← tsum_mul_right]
      refine tsum_congr fun n => ?_
      dsimp [F_term, w]
      rw [← Complex.exp_int_mul, mul_assoc (q n : ℂ), ← Complex.exp_add]
      congr 2; push_cast; ring
    -- Compute each orthogonality integral ∫_0^{2π} exp(i m θ) dθ = if m = 0 then 2π else 0
    have horth (m : ℤ) :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
          if m = 0 then (2 * Real.pi : ℂ) else 0 := by
      by_cases hm : m = 0
      · subst hm; simp [intervalIntegral.integral_const]
      · simp only [hm, ↓reduceIte]
        have hcne : Complex.I * (m : ℂ) ≠ 0 :=
          mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
        let G_anti : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) / (Complex.I * (m : ℂ))
        have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
            HasDerivAt G_anti (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := by
          intro θ _
          have h1 : HasDerivAt (fun t : ℝ => Complex.I * (m : ℂ) * (t : ℂ)) (Complex.I * (m : ℂ)) θ := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (m : ℂ))
          have h2 := h1.cexp.div_const (Complex.I * (m : ℂ))
          simpa only [G_anti, mul_div_cancel_right₀ _ hcne] using h2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
        have h2pi : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
          rw [show Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
              (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
          exact Complex.exp_int_mul_two_pi_mul_I m
        dsimp only [G_anti]
        rw [h2pi]
        simp
    have hterm_int (n : ℤ) :
        (∫ θ, F_term n θ ∂μ) = if n = k then (2 * Real.pi : ℂ) * (q k : ℂ) else 0 := by
      have h0le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      rw [← intervalIntegral.integral_of_le h0le]
      dsimp [F_term]
      rw [intervalIntegral.integral_const_mul, horth (n - k)]
      by_cases hnk : n = k
      · subst hnk; simp [mul_comm]
      · have hsub : n - k ≠ 0 := sub_ne_zero.mpr hnk
        simp [hnk, hsub]
    have htsum_eq : (∑' n : ℤ, ∫ θ, F_term n θ ∂μ) = (2 * Real.pi : ℂ) * (q k : ℂ) := by
      simp_rw [hterm_int]
      exact tsum_ite_eq k (fun _ => (2 * Real.pi : ℂ) * (q k : ℂ))
    rw [htsum_eq] at hswap
    simp_rw [hpt_sum] at hswap
    have h0le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [← intervalIntegral.integral_of_le h0le] at hswap
    have hre := congrArg Complex.re hswap
    have hre_lhs : ((2 * Real.pi : ℂ) * (q k : ℂ)).re = 2 * Real.pi * q k := by norm_cast
    rw [hre_lhs] at hre
    rw [hre]
    have hre_int :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))).re =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ((f θ : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))).re := by
      have hcont : Continuous (fun θ : ℝ => (f θ : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))) :=
        (Complex.continuous_ofReal.comp hf_cont).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg)
      exact (ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
        (hcont.intervalIntegrable _ _)).symm
    rw [hre_int]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      show -(Complex.I * (k : ℂ) * (θ : ℂ)) = ((-(k * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hq_nn (n : ℤ) : 0 ≤ q n := by
    have h := hfourier_nn n
    rw [← hq_eq_fourier n] at h
    exact nonneg_of_mul_nonneg_right h (by positivity)
  have hq0_pos : 0 < q 0 := by
    have h := hq_eq_fourier 0
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one] at h
    have hint_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ :=
      intervalIntegral.integral_pos (by positivity) hf_cont.continuousOn
        (fun _ _ => (Real.exp_pos _).le) ⟨0, ⟨le_rfl, by positivity⟩, Real.exp_pos _⟩
    rw [← h] at hint_pos
    exact pos_of_mul_pos_right hint_pos (by positivity)
  -- Step 5: Evaluate G(e^t) at large real t > 0 → contradiction between q_0 ≤ G(e^t) and G(e^t) → 0!
  let u₀ : ℝ := max 1 ((|a| + (-b) + |Real.log (q 0)| + 1) / (-b))
  have hu₀_ge1 : 1 ≤ u₀ := le_max_left _ _
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le zero_lt_one hu₀_ge1
  let t : ℝ := Real.log (2 * u₀)
  have ht_exp : Real.exp t = 2 * u₀ := Real.exp_log (by positivity)
  have hcosh_ge : u₀ ≤ Real.cosh t := by
    rw [Real.cosh_eq, ht_exp]
    have hinv_pos : 0 < Real.exp (-t) := Real.exp_pos _
    linarith
  let w : ℂ := ((Real.exp t : ℝ) : ℂ)
  have hw : w ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t)
  have hL := hG_laurent w hw
  have hG_real :
      Complex.exp ((a / 2 : ℂ) * (w + w⁻¹) + (b / 2 : ℂ) * (w ^ 2 + w⁻¹ ^ 2)) =
        ((Real.exp (a * Real.cosh t + b * Real.cosh (2 * t)) : ℝ) : ℂ) := by
    have h1 : w + w⁻¹ = ((2 * Real.cosh t : ℝ) : ℂ) := by
      dsimp [w]; rw [Real.cosh_eq, Real.exp_neg]; push_cast; ring
    have h2 : w ^ 2 + (w⁻¹) ^ 2 = ((2 * Real.cosh (2 * t) : ℝ) : ℂ) := by
      dsimp [w]; rw [Real.cosh_eq, Real.exp_neg, show (2 : ℝ) * t = t + t by ring, Real.exp_add]
      push_cast; field_simp [Real.exp_ne_zero t]
    rw [h1, h2, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hhasSum_real :
      HasSum (fun n : ℤ => q n * (Real.exp t) ^ n) (Real.exp (a * Real.cosh t + b * Real.cosh (2 * t))) := by
    have hc_has : HasSum (fun n : ℤ => (q n : ℂ) * w ^ n)
        ((Real.exp (a * Real.cosh t + b * Real.cosh (2 * t)) : ℝ) : ℂ) := by
      rw [← hG_real, hL.2]
      exact hL.1.of_norm.hasSum
    have hr_has := Complex.reCLM.hasSum hc_has
    refine hr_has.congr_fun fun n => ?_
    dsimp only [w, Complex.reCLM_apply]
    rw [← Complex.ofReal_zpow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hq0_le : q 0 ≤ Real.exp (a * Real.cosh t + b * Real.cosh (2 * t)) := by
    have h0 := hhasSum_real.summable.le_tsum (0 : ℤ) (fun n _ =>
      mul_nonneg (hq_nn n) (zpow_nonneg (Real.exp_pos t).le n))
    rw [hhasSum_real.tsum_eq, zpow_zero, mul_one] at h0
    exact h0
  -- Yet a * cosh t + b * cosh (2t) < log (q 0) since b < 0!
  have hcosh2 : Real.cosh (2 * t) = 2 * (Real.cosh t) ^ 2 - 1 := by
    have h := Real.cosh_two_mul t
    have h2 := Real.cosh_sq_sub_sinh_sq t
    linarith
  have hneg_b : 0 < -b := by linarith
  have hu_ge_frac : (|a| + (-b) + |Real.log (q 0)| + 1) / (-b) ≤ Real.cosh t :=
    le_trans (le_max_right _ _) hcosh_ge
  have hu_mul : |a| + (-b) + |Real.log (q 0)| + 1 ≤ (-b) * Real.cosh t := by
    rwa [div_le_iff₀ hneg_b, mul_comm] at hu_ge_frac
  have hu_ge1 : 1 ≤ Real.cosh t := le_trans hu₀_ge1 hcosh_ge
  have hexp_lt : a * Real.cosh t + b * Real.cosh (2 * t) < Real.log (q 0) := by
    rw [hcosh2]
    have ha_le : a * Real.cosh t ≤ |a| * Real.cosh t :=
      mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith)
    have hlog_ge : -|Real.log (q 0)| ≤ Real.log (q 0) := neg_abs_le _
    have hmul : (|a| + (-b) + |Real.log (q 0)| + 1) * Real.cosh t ≤ (-b) * (Real.cosh t) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hu_mul (by linarith : (0 : ℝ) ≤ Real.cosh t)
      nlinarith
    have hpos_rest : 0 ≤ (-b) + |Real.log (q 0)| + 1 := by positivity
    have hrest_mul : (-b) + |Real.log (q 0)| + 1 ≤ ((-b) + |Real.log (q 0)| + 1) * Real.cosh t := by
      nlinarith
    nlinarith [sq_nonneg (Real.cosh t - 1)]
  have hlt_q0 : Real.exp (a * Real.cosh t + b * Real.cosh (2 * t)) < q 0 := by
    have := Real.exp_lt_exp.mpr hexp_lt
    rwa [Real.exp_log hq0_pos] at this
  linarith

/-- **GRAND UNIVERSAL NO-GO THEOREM (3-Op Half-Space `3 β_8 + 4 β_6 < 0`, ALL `β_3 ∈ ℝ`):**
For EVERY `β_3, β_8, β_6 ∈ ℝ` with `3 * β_8 + 4 * β_6 < 0`, the 4D `SU(3)` single-plaquette
Boltzmann kernel `threeOpWeight β_3 β_8 β_6` is NEVER finite-sum positive-definite AND
NEVER `L²`-integral positive-definite on `SU(3)`! -/
theorem su3_threeOp_not_posDef_of_three_b8_add_four_b6_neg (β3 β8 β6 : ℝ)
    (hneg : 3 * β8 + 4 * β6 < 0) :
    ¬ IsPosDefSU3 (threeOpWeight β3 β8 β6) ∧ ¬ IsIntegralPosDefSU3 (threeOpWeight β3 β8 β6) := by
  have h1 : ¬ IsPosDefSU3 (threeOpWeight β3 β8 β6) := by
    intro hpd
    let C₀ : ℝ := Real.exp (β3 / 3 + β8 / 4 + β6 / 3)
    have hC₀ : 0 < C₀ := Real.exp_pos _
    apply not_posDef_exp_cos_cos2 (a := (2 / 3 : ℝ) * β3 + (1 / 2 : ℝ) * β8 + (1 / 3 : ℝ) * β6)
      (b := (3 * β8 + 4 * β6) / 12) (by linarith)
    intro n x c
    have h := hpd n (fun i => diagRot (x i)) c
    have hrew : (∑ i : Fin n, ∑ j : Fin n, c i * c j *
        threeOpWeight β3 β8 β6 (diagRot (x i) * (diagRot (x j))⁻¹)) =
        C₀ * ∑ i : Fin n, ∑ j : Fin n, c i * c j *
          Real.exp (((2 / 3 : ℝ) * β3 + (1 / 2 : ℝ) * β8 + (1 / 3 : ℝ) * β6) * Real.cos (x i - x j) +
            ((3 * β8 + 4 * β6) / 12) * Real.cos (2 * (x i - x j))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [diagRot_mul_inv, threeOpWeight_diagRot]; ring
    rw [hrew] at h
    exact nonneg_of_mul_nonneg_right h hC₀
  exact ⟨h1, fun hI => h1 (isIntegralPosDef_imp_isPosDef (threeOpWeight_continuous β3 β8 β6) hI)⟩

/-- **Universal Negative-Adjoint No-Go Corollary (`∀ β_3 ∈ ℝ, ∀ β_8 < 0`):**
For EVERY `β_3 ∈ ℝ` and EVERY strictly negative `β_8 < 0` (regardless of how small `|β_8| > 0`
or how large `β_3 > 0`!), the fundamental–adjoint `SU(3)` Boltzmann kernel is NEVER
positive-definite on `SU(3)`. -/
theorem su3_fund_adj_not_posDef_of_neg_b8 (β3 β8 : ℝ) (hβ8 : β8 < 0) :
    ¬ IsPosDefSU3 (threeOpWeight β3 β8 0) ∧ ¬ IsIntegralPosDefSU3 (threeOpWeight β3 β8 0) :=
  su3_threeOp_not_posDef_of_three_b8_add_four_b6_neg β3 β8 0 (by linarith)

/-- **EXACT REFLECTION-POSITIVITY DICHOTOMY FOR FUNDAMENTAL–ADJOINT `SU(3)` (`β_3 ≥ 0`):**
For EVERY `β_3 ≥ 0` and EVERY `β_8 ∈ ℝ`, the fundamental–adjoint Boltzmann kernel
`threeOpWeight β_3 β_8 0` is positive-definite on `SU(3)` IF AND ONLY IF `β_8 ≥ 0`! -/
theorem su3_fund_adj_posDef_iff {β3 : ℝ} (hβ3 : 0 ≤ β3) (β8 : ℝ) :
    (IsPosDefSU3 (threeOpWeight β3 β8 0) ↔ 0 ≤ β8) ∧
    (IsIntegralPosDefSU3 (threeOpWeight β3 β8 0) ↔ 0 ≤ β8) := by
  constructor
  · constructor
    · intro hpd; by_contra hlt; push Not at hlt
      exact (su3_fund_adj_not_posDef_of_neg_b8 β3 β8 hlt).1 hpd
    · intro hβ8; exact (threeOpWeight_posDef_of_nonneg hβ3 hβ8 le_rfl).1
  · constructor
    · intro hI; by_contra hlt; push Not at hlt
      exact (su3_fund_adj_not_posDef_of_neg_b8 β3 β8 hlt).2 hI
    · intro hβ8; exact (threeOpWeight_posDef_of_nonneg hβ3 hβ8 le_rfl).2

/-- **Explicit Failure of Positive-Definiteness at ALL FIVE Track 3 & Wave 7 Negative-Adjoint Points:**
Bare bypass `(7.50, -2.00)`, `k=1` `(3.96, -0.242)`, `k=2` `(0.233, -0.007)`,
`k=3` `(0.1676, -0.036)`, and Wave 7 Open Ball 2 `(0.12, -0.008)`. -/
theorem su3_track3_bypass_points_not_posDef :
    ¬ IsPosDefSU3 (threeOpWeight (15 / 2) (-2) 0) ∧
    ¬ IsPosDefSU3 (threeOpWeight (396 / 100) (-(242 / 1000)) 0) ∧
    ¬ IsPosDefSU3 (threeOpWeight (233 / 1000) (-(7 / 1000)) 0) ∧
    ¬ IsPosDefSU3 (threeOpWeight (1676 / 10000) (-(36 / 1000)) 0) ∧
    ¬ IsPosDefSU3 (threeOpWeight (3 / 25) (-(8 / 1000)) 0) :=
  ⟨(su3_fund_adj_not_posDef_of_neg_b8 _ _ (by norm_num)).1,
   (su3_fund_adj_not_posDef_of_neg_b8 _ _ (by norm_num)).1,
   (su3_fund_adj_not_posDef_of_neg_b8 _ _ (by norm_num)).1,
   (su3_fund_adj_not_posDef_of_neg_b8 _ _ (by norm_num)).1,
   (su3_fund_adj_not_posDef_of_neg_b8 _ _ (by norm_num)).1⟩

/-! ## 3. Exact `SU(3)` Class-Function Convolutions & 7-Edge Physical Negative-Eigenvalue Witness -/

/-- Exact singlet (`1`), fundamental (`3`), and adjoint (`8`) character projections of `F : G3 → ℝ`. -/
def c1Coeff (F : G3 → ℝ) : ℝ := ∫ W : G3, F W ∂su3Haar
def c3Coeff (F : G3 → ℝ) : ℝ := ∫ W : G3, F W * (3 * phi3 W) ∂su3Haar
def c8Coeff (F : G3 → ℝ) : ℝ := ∫ W : G3, F W * (8 * phi8 W) ∂su3Haar

/-- Traceless adjoint matrix element `ψ_{ijkl}(U) = U_{ij} conj(U_{kl}) - (1/3) δ_{ik} δ_{jl}`. -/
def adjElem (U : G3) (i j k l : Fin 3) : ℂ :=
  su3Mat U i j * conj (su3Mat U k l) - (if i = k ∧ j = l then (1 / 3 : ℂ) else 0)

/-- Exact `SU(3)` Haar entry orthogonality `∫ g_{ia} conj(g_{pb}) dg = (1/3) δ_{ip} δ_{ab}`. -/
private theorem su3_haar_entry_one_one (i a p b : Fin 3) :
    (∫ g : G3, su3Mat g i a * conj (su3Mat g p b) ∂su3Haar) =
      if i = p ∧ a = b then (1 / 3 : ℂ) else 0 := by
  have hunit (g : G3) : (∑ r : Fin 3, su3Mat g r 0 * conj (su3Mat g r 0)) = 1 := by
    have hmul : (star (su3Mat g) * su3Mat g) 0 0 = 1 := by
      have h : star (su3Mat g) * su3Mat g = 1 := Matrix.mem_unitaryGroup_iff'.mp g.val.prop
      have h0 := congrFun (congrFun h 0) 0
      simpa only [Matrix.one_apply_eq] using h0
    rw [Matrix.mul_apply] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Matrix.star_apply, mul_comm]
  have hexp (g : G3) : su3Mat g i a * conj (su3Mat g p b) =
      ∑ r : Fin 3, su3Mat g i a * su3Mat g r 0 * conj (su3Mat g p b) * conj (su3Mat g r 0) := by
    have h := congrArg (fun z => su3Mat g i a * conj (su3Mat g p b) * z) (hunit g)
    rw [mul_one, Finset.mul_sum] at h
    rw [← h]; refine Finset.sum_congr rfl fun r _ => by ring
  simp_rw [hexp]
  have hc (r : Fin 3) : Continuous (fun g : G3 =>
      su3Mat g i a * su3Mat g r 0 * conj (su3Mat g p b) * conj (su3Mat g r 0)) :=
    (((su3_entry_cont i a).mul (su3_entry_cont r 0)).mul
      (Complex.continuous_conj.comp (su3_entry_cont p b))).mul
      (Complex.continuous_conj.comp (su3_entry_cont r 0))
  rw [integral_finsetSum _ fun r _ => cont_int (hc r)]
  simp_rw [su3_haar_entry_two_two]
  fin_cases i <;> fin_cases a <;> fin_cases p <;> fin_cases b <;>
    simp [Fin.sum_univ_three] <;> norm_num

/-- Pointwise conjugation average on the fundamental representation:
`∫ g, (g W g⁻¹)_{ip} dg = (1/3) δ_{ip} Tr(W)`. -/
theorem su3_conj_avg_entry (W : G3) (i p : Fin 3) :
    (∫ g : G3, su3Mat (g * W * g⁻¹) i p ∂su3Haar) =
      if i = p then (su3Mat W).trace / 3 else 0 := by
  have hexp (g : G3) : su3Mat (g * W * g⁻¹) i p =
      ∑ a : Fin 3, ∑ b : Fin 3, (su3Mat g i a * conj (su3Mat g p b)) * su3Mat W a b := by
    change (su3Mat g * su3Mat W * star (su3Mat g)) i p = _
    simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul, Complex.star_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hexp]
  have hcb (a b : Fin 3) : Continuous (fun g : G3 => (su3Mat g i a * conj (su3Mat g p b)) * su3Mat W a b) :=
    ((su3_entry_cont i a).mul (Complex.continuous_conj.comp (su3_entry_cont p b))).mul continuous_const
  have hca (a : Fin 3) : Continuous (fun g : G3 => ∑ b : Fin 3, (su3Mat g i a * conj (su3Mat g p b)) * su3Mat W a b) :=
    continuous_finsetSum _ fun b _ => hcb a b
  rw [integral_finsetSum _ fun a _ => cont_int (hca a)]
  have hstep (a : Fin 3) :
      (∫ g : G3, ∑ b : Fin 3, (su3Mat g i a * conj (su3Mat g p b)) * su3Mat W a b ∂su3Haar) =
        ∑ b : Fin 3, (if i = p ∧ a = b then (1 / 3 : ℂ) else 0) * su3Mat W a b := by
    rw [integral_finsetSum _ fun b _ => cont_int (hcb a b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_mul_const, su3_haar_entry_one_one]
  simp_rw [hstep]
  by_cases hip : i = p
  · subst hip
    simp only [true_and, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply]
    ring
  · simp [hip]

/-- **Exact Single-Link Class-Function Convolution on the Fundamental Representation (`3`):**
For any continuous class-invariant, inversion-invariant `F : G3 → ℝ`,
  `∫ U, F(U V⁻¹) U_{ab} dU = (c_3(F) / 3) * V_{ab}`. -/
theorem su3_class_conv_fund {F : G3 → ℝ} (hF : Continuous F)
    (hconj : ∀ g W, F (g * W * g⁻¹) = F W) (hinv : ∀ W, F W⁻¹ = F W)
    (V : G3) (a b : Fin 3) :
    (∫ U : G3, (F (U * V⁻¹) : ℂ) * su3Mat U a b ∂su3Haar) =
      ((c3Coeff F / 3 : ℝ) : ℂ) * su3Mat V a b := by
  have hc1 : Continuous (fun U : G3 => (F (U * V⁻¹) : ℂ) * su3Mat U a b) :=
    (Complex.continuous_ofReal.comp (hF.comp (continuous_mul_const V⁻¹))).mul (su3_entry_cont a b)
  have hshift : (∫ U : G3, (F (U * V⁻¹) : ℂ) * su3Mat U a b ∂su3Haar) =
      ∫ W : G3, (F W : ℂ) * su3Mat (W * V) a b ∂su3Haar := by
    have hm := su3_int_mul_right (fun U : G3 => (F (U * V⁻¹) : ℂ) * su3Mat U a b) hc1 V
    simpa [mul_inv_cancel_right] using hm.symm
  rw [hshift]
  have havg : (∫ W : G3, (F W : ℂ) * su3Mat (W * V) a b ∂su3Haar) =
      ∫ W : G3, (F W : ℂ) * (∫ g : G3, su3Mat (g * W * g⁻¹ * V) a b ∂su3Haar) ∂su3Haar := by
    have hconj_eq (g : G3) :
        (∫ W : G3, (F W : ℂ) * su3Mat (W * V) a b ∂su3Haar) =
          ∫ W : G3, (F W : ℂ) * su3Mat (g * W * g⁻¹ * V) a b ∂su3Haar := by
      have hcw : Continuous (fun W : G3 => (F W : ℂ) * su3Mat (W * V) a b) :=
        (Complex.continuous_ofReal.comp hF).mul ((su3_entry_cont a b).comp (continuous_mul_const V))
      have hm := su3_int_conj (fun W : G3 => (F W : ℂ) * su3Mat (W * V) a b) hcw g
      simpa only [hconj] using hm.symm
    calc (∫ W : G3, (F W : ℂ) * su3Mat (W * V) a b ∂su3Haar)
        = ∫ g : G3, (∫ W : G3, (F W : ℂ) * su3Mat (g * W * g⁻¹ * V) a b ∂su3Haar) ∂su3Haar := by
            simp_rw [← hconj_eq]; simp
      _ = ∫ W : G3, ∫ g : G3, (F W : ℂ) * su3Mat (g * W * g⁻¹ * V) a b ∂su3Haar ∂su3Haar := by
            have h2 : Continuous (fun p : G3 × G3 => (F p.2 : ℂ) * su3Mat (p.1 * p.2 * p.1⁻¹ * V) a b) :=
              (Complex.continuous_ofReal.comp (hF.comp continuous_snd)).mul
                ((su3_entry_cont a b).comp
                  (((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_const))
            exact integral_integral_swap (h2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      _ = ∫ W : G3, (F W : ℂ) * (∫ g : G3, su3Mat (g * W * g⁻¹ * V) a b ∂su3Haar) ∂su3Haar := by
            refine integral_congr_ae (.of_forall fun W => integral_const_mul _ _)
  rw [havg]
  have hinner (W : G3) :
      (∫ g : G3, su3Mat (g * W * g⁻¹ * V) a b ∂su3Haar) =
        ((su3Mat W).trace / 3) * su3Mat V a b := by
    have hexp (g : G3) : su3Mat (g * W * g⁻¹ * V) a b =
        ∑ p : Fin 3, su3Mat (g * W * g⁻¹) a p * su3Mat V p b := by
      change (su3Mat (g * W * g⁻¹) * su3Mat V) a b = _; rw [Matrix.mul_apply]
    simp_rw [hexp]
    have hcp (p : Fin 3) : Continuous (fun g : G3 => su3Mat (g * W * g⁻¹) a p * su3Mat V p b) :=
      ((su3_entry_cont a p).comp ((continuous_id.mul continuous_const).mul continuous_inv)).mul continuous_const
    rw [integral_finsetSum _ fun p _ => cont_int (hcp p)]
    simp_rw [integral_mul_const, su3_conj_avg_entry]
    simp
  simp_rw [hinner, ← mul_assoc, integral_mul_const]
  congr 1
  have htr_im : (∫ W : G3, F W * (su3Mat W).trace.im ∂su3Haar) = 0 := by
    have hm := su3_int_inv (fun W : G3 => F W * (su3Mat W).trace.im)
    have htr_inv (W : G3) : (su3Mat W⁻¹).trace.im = -(su3Mat W).trace.im := by
      have h : su3Mat W⁻¹ = (su3Mat W).conjTranspose := rfl
      rw [h, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_im]
    simp only [hinv, htr_inv, mul_neg, integral_neg] at hm
    linarith
  have htr_c : (∫ W : G3, (F W : ℂ) * ((su3Mat W).trace / 3) ∂su3Haar) =
      ((c3Coeff F / 3 : ℝ) : ℂ) := by
    have hcont : Continuous (fun W : G3 => (F W : ℂ) * ((su3Mat W).trace / 3)) :=
      (Complex.continuous_ofReal.comp hF).mul (su3_trace_cont.div_const 3)
    apply Complex.ext
    · rw [int_re (cont_int hcont)]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.div_ofNat_re, c3Coeff, phi3, normalizedTrace]
      rw [← integral_div]
      refine integral_congr_ae (.of_forall fun W => ?_)
      dsimp only
      change F W * ((su3Mat W).trace.re / 3) = F W * (3 * ((su3Mat W).trace.re / 3)) / 3
      ring
    · rw [int_im (cont_int hcont)]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.div_ofNat_im]
      rw [show (fun W : G3 => F W * ((su3Mat W).trace.im / 3)) =
          fun W => (F W * (su3Mat W).trace.im) / 3 by funext W; ring,
        integral_div, htr_im, zero_div]
  simpa only [mul_div_assoc] using htr_c

/-- Conjugate fundamental convolution `∫ U, F(U V⁻¹) conj(U_{ab}) dU = (c_3(F) / 3) * conj(V_{ab})`. -/
theorem su3_class_conv_fund_conj {F : G3 → ℝ} (hF : Continuous F)
    (hconj : ∀ g W, F (g * W * g⁻¹) = F W) (hinv : ∀ W, F W⁻¹ = F W)
    (V : G3) (a b : Fin 3) :
    (∫ U : G3, (F (U * V⁻¹) : ℂ) * conj (su3Mat U a b) ∂su3Haar) =
      ((c3Coeff F / 3 : ℝ) : ℂ) * conj (su3Mat V a b) := by
  have h := congrArg (starRingEnd ℂ) (su3_class_conv_fund hF hconj hinv V a b)
  have hcont : Continuous (fun U : G3 => (F (U * V⁻¹) : ℂ) * su3Mat U a b) :=
    (Complex.continuous_ofReal.comp (hF.comp (continuous_mul_const V⁻¹))).mul (su3_entry_cont a b)
  have hconj_int : starRingEnd ℂ (∫ U : G3, (F (U * V⁻¹) : ℂ) * su3Mat U a b ∂su3Haar) =
      ∫ U : G3, starRingEnd ℂ ((F (U * V⁻¹) : ℂ) * su3Mat U a b) ∂su3Haar :=
    (ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  rw [hconj_int] at h
  simpa only [map_mul, Complex.conj_ofReal] using h

/-- Pointwise `SU(3)` conjugation average on `W_{ip} conj(W_{kq})` via `su3_haar_entry_two_two`! -/
theorem su3_conj_avg_two_entry (W : G3) (i p k q : Fin 3) :
    (∫ g : G3, su3Mat (g * W * g⁻¹) i p * conj (su3Mat (g * W * g⁻¹) k q) ∂su3Haar) =
      (1 / 8 : ℂ) *
        ((if i = p ∧ k = q then ((‖(su3Mat W).trace‖ ^ 2 - 1 : ℝ) : ℂ) else 0) +
         (if i = k ∧ p = q then ((3 - ‖(su3Mat W).trace‖ ^ 2 / 3 : ℝ) : ℂ) else 0)) := by
  have hexp (g : G3) :
      su3Mat (g * W * g⁻¹) i p * conj (su3Mat (g * W * g⁻¹) k q) =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          (su3Mat g i a * su3Mat g q d * conj (su3Mat g p b) * conj (su3Mat g k c)) *
            (su3Mat W a b * conj (su3Mat W c d)) := by
    have h1 : su3Mat (g * W * g⁻¹) i p =
        ∑ a : Fin 3, ∑ b : Fin 3, (su3Mat g i a * conj (su3Mat g p b)) * su3Mat W a b := by
      change (su3Mat g * su3Mat W * star (su3Mat g)) i p = _
      simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul, Complex.star_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have h2 : conj (su3Mat (g * W * g⁻¹) k q) =
        ∑ c : Fin 3, ∑ d : Fin 3, (conj (su3Mat g k c) * su3Mat g q d) * conj (su3Mat W c d) := by
      change conj ((su3Mat g * su3Mat W * star (su3Mat g)) k q) = _
      simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul, map_sum,
        map_mul, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rw [h1, h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hexp]
  -- Swap integral and 4 finite sums, apply su3_haar_entry_two_two!
  have hci (a b c d : Fin 3) : Continuous (fun g : G3 =>
      (su3Mat g i a * su3Mat g q d * conj (su3Mat g p b) * conj (su3Mat g k c)) *
        (su3Mat W a b * conj (su3Mat W c d))) :=
    ((((su3_entry_cont i a).mul (su3_entry_cont q d)).mul
      (Complex.continuous_conj.comp (su3_entry_cont p b))).mul
      (Complex.continuous_conj.comp (su3_entry_cont k c))).mul continuous_const
  rw [integral_finsetSum _ fun a _ =>
    (continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun c _ =>
      continuous_finsetSum _ fun d _ => hci a b c d).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  have h4 (a : Fin 3) :
      (∫ g : G3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        (su3Mat g i a * su3Mat g q d * conj (su3Mat g p b) * conj (su3Mat g k c)) *
          (su3Mat W a b * conj (su3Mat W c d)) ∂su3Haar) =
      ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ((1 / 8 : ℂ) * ((if i = p ∧ q = k ∧ a = b ∧ d = c then 1 else 0) +
                        (if i = k ∧ q = p ∧ a = c ∧ d = b then 1 else 0)) -
         (1 / 24 : ℂ) * ((if i = p ∧ q = k ∧ a = c ∧ d = b then 1 else 0) +
                         (if i = k ∧ q = p ∧ a = b ∧ d = c then 1 else 0))) *
          (su3Mat W a b * conj (su3Mat W c d)) := by
    rw [integral_finsetSum _ fun b _ =>
      (continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ =>
        hci a b c d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun c _ =>
      (continuous_finsetSum _ fun d _ => hci a b c d).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finsetSum _ fun d _ =>
      (hci a b c d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_mul_const, su3_haar_entry_two_two]
  simp_rw [h4]
  -- Evaluate the two matrix invariants: ∑_{a,c} W_{aa} conj(W_{cc}) = |Tr W|² and ∑_{a,b} |W_{ab}|² = 3!
  have htr_sq : (∑ a : Fin 3, ∑ c : Fin 3, su3Mat W a a * conj (su3Mat W c c)) =
      ((‖(su3Mat W).trace‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.sum_mul_sum]
    have htr : (su3Mat W).trace = ∑ a : Fin 3, su3Mat W a a := rfl
    rw [← map_sum, ← htr, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hfrob : (∑ a : Fin 3, ∑ b : Fin 3, su3Mat W a b * conj (su3Mat W a b)) = 3 := by
    have hunit : (su3Mat W * star (su3Mat W)).trace = 3 := by
      have h := W.val.prop.2
      change (su3Mat W * star (su3Mat W)) = 1 at h
      rw [h, Matrix.trace_one, Fintype.card_fin]; norm_num
    rw [← hunit]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.star_def]
  have hS1 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      (if a = b ∧ d = c then (1 : ℂ) else 0) * (su3Mat W a b * conj (su3Mat W c d))) =
      ((‖(su3Mat W).trace‖ ^ 2 : ℝ) : ℂ) := by
    rw [← htr_sq]
    refine Finset.sum_congr rfl fun a _ => ?_
    fin_cases a <;> simp [Fin.sum_univ_three]
  have hS2 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      (if a = c ∧ d = b then (1 : ℂ) else 0) * (su3Mat W a b * conj (su3Mat W c d))) = 3 := by
    rw [← hfrob]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three]
  -- Factor the (i,p,k,q) indicators outside the (a,b,c,d) sums
  have hsplit (a b c d : Fin 3) :
      ((1 / 8 : ℂ) * ((if i = p ∧ q = k ∧ a = b ∧ d = c then 1 else 0) +
                      (if i = k ∧ q = p ∧ a = c ∧ d = b then 1 else 0)) -
       (1 / 24 : ℂ) * ((if i = p ∧ q = k ∧ a = c ∧ d = b then 1 else 0) +
                       (if i = k ∧ q = p ∧ a = b ∧ d = c then 1 else 0))) *
        (su3Mat W a b * conj (su3Mat W c d)) =
      (1 / 8 : ℂ) * (if i = p ∧ k = q then 1 else 0) *
          ((if a = b ∧ d = c then 1 else 0) * (su3Mat W a b * conj (su3Mat W c d))) +
      (1 / 8 : ℂ) * (if i = k ∧ p = q then 1 else 0) *
          ((if a = c ∧ d = b then 1 else 0) * (su3Mat W a b * conj (su3Mat W c d))) -
      (1 / 24 : ℂ) * (if i = p ∧ k = q then 1 else 0) *
          ((if a = c ∧ d = b then 1 else 0) * (su3Mat W a b * conj (su3Mat W c d))) -
      (1 / 24 : ℂ) * (if i = k ∧ p = q then 1 else 0) *
          ((if a = b ∧ d = c then 1 else 0) * (su3Mat W a b * conj (su3Mat W c d))) := by
    have hite (P Q : Prop) [Decidable P] [Decidable Q] :
        (if P ∧ Q then (1 : ℂ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
      by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
    have he1 : (i = p ∧ q = k ∧ a = b ∧ d = c) ↔ (i = p ∧ k = q) ∧ (a = b ∧ d = c) :=
      ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2.symm⟩, ⟨h3, h4⟩⟩,
       fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨h1, h2.symm, h3, h4⟩⟩
    have he2 : (i = k ∧ q = p ∧ a = c ∧ d = b) ↔ (i = k ∧ p = q) ∧ (a = c ∧ d = b) :=
      ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2.symm⟩, ⟨h3, h4⟩⟩,
       fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨h1, h2.symm, h3, h4⟩⟩
    have he3 : (i = p ∧ q = k ∧ a = c ∧ d = b) ↔ (i = p ∧ k = q) ∧ (a = c ∧ d = b) :=
      ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2.symm⟩, ⟨h3, h4⟩⟩,
       fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨h1, h2.symm, h3, h4⟩⟩
    have he4 : (i = k ∧ q = p ∧ a = b ∧ d = c) ↔ (i = k ∧ p = q) ∧ (a = b ∧ d = c) :=
      ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2.symm⟩, ⟨h3, h4⟩⟩,
       fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨h1, h2.symm, h3, h4⟩⟩
    simp only [he1, he2, he3, he4, hite]
    ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hS1, hS2]
  by_cases h1 : i = p ∧ k = q
  · by_cases h2 : i = k ∧ p = q
    · simp only [if_pos h1, if_pos h2]; push_cast; ring
    · simp only [if_pos h1, if_neg h2]; push_cast; ring
  · by_cases h2 : i = k ∧ p = q
    · simp only [if_neg h1, if_pos h2]; push_cast; ring
    · simp only [if_neg h1, if_neg h2]; push_cast; ring

/-- **Exact Single-Link Class-Function Convolution on the Adjoint Representation (`8`):**
For ANY continuous class-invariant `F : G3 → ℝ`,
  `∫ U, F(U V⁻¹) adjElem U i j k l dU = (c_8(F) / 8) * adjElem V i j k l`! -/
theorem su3_class_conv_adj {F : G3 → ℝ} (hF : Continuous F)
    (hconj : ∀ g W, F (g * W * g⁻¹) = F W) (V : G3) (i j k l : Fin 3) :
    (∫ U : G3, (F (U * V⁻¹) : ℂ) * adjElem U i j k l ∂su3Haar) =
      ((c8Coeff F / 8 : ℝ) : ℂ) * adjElem V i j k l := by
  have hadj_c0 : Continuous (fun u : G3 => adjElem u i j k l) :=
    ((su3_entry_cont i j).mul (Complex.continuous_conj.comp (su3_entry_cont k l))).sub continuous_const
  have hc1 : Continuous (fun U : G3 => (F (U * V⁻¹) : ℂ) * adjElem U i j k l) :=
    (Complex.continuous_ofReal.comp (hF.comp (continuous_mul_const V⁻¹))).mul hadj_c0
  have hshift : (∫ U : G3, (F (U * V⁻¹) : ℂ) * adjElem U i j k l ∂su3Haar) =
      ∫ W : G3, (F W : ℂ) * adjElem (W * V) i j k l ∂su3Haar := by
    have hm := su3_int_mul_right (fun U : G3 => (F (U * V⁻¹) : ℂ) * adjElem U i j k l) hc1 V
    simpa [mul_inv_cancel_right] using hm.symm
  rw [hshift]
  have havg : (∫ W : G3, (F W : ℂ) * adjElem (W * V) i j k l ∂su3Haar) =
      ∫ W : G3, (F W : ℂ) * (∫ g : G3, adjElem (g * W * g⁻¹ * V) i j k l ∂su3Haar) ∂su3Haar := by
    have hconj_eq (g : G3) :
        (∫ W : G3, (F W : ℂ) * adjElem (W * V) i j k l ∂su3Haar) =
          ∫ W : G3, (F W : ℂ) * adjElem (g * W * g⁻¹ * V) i j k l ∂su3Haar := by
      have hcw : Continuous (fun W : G3 => (F W : ℂ) * adjElem (W * V) i j k l) :=
        (Complex.continuous_ofReal.comp hF).mul (hadj_c0.comp (continuous_mul_const V))
      have hm := su3_int_conj (fun W : G3 => (F W : ℂ) * adjElem (W * V) i j k l) hcw g
      simpa only [hconj] using hm.symm
    calc (∫ W : G3, (F W : ℂ) * adjElem (W * V) i j k l ∂su3Haar)
        = ∫ g : G3, (∫ W : G3, (F W : ℂ) * adjElem (g * W * g⁻¹ * V) i j k l ∂su3Haar) ∂su3Haar := by
            simp_rw [← hconj_eq]; simp
      _ = ∫ W : G3, ∫ g : G3, (F W : ℂ) * adjElem (g * W * g⁻¹ * V) i j k l ∂su3Haar ∂su3Haar := by
            have hadj_c : Continuous (fun u : G3 => adjElem u i j k l) :=
              ((su3_entry_cont i j).mul (Complex.continuous_conj.comp (su3_entry_cont k l))).sub
                continuous_const
            have h2 : Continuous (fun p : G3 × G3 => (F p.2 : ℂ) * adjElem (p.1 * p.2 * p.1⁻¹ * V) i j k l) :=
              (Complex.continuous_ofReal.comp (hF.comp continuous_snd)).mul
                (hadj_c.comp (((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_const))
            exact integral_integral_swap (h2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      _ = ∫ W : G3, (F W : ℂ) * (∫ g : G3, adjElem (g * W * g⁻¹ * V) i j k l ∂su3Haar) ∂su3Haar := by
            refine integral_congr_ae (.of_forall fun W => integral_const_mul _ _)
  rw [havg]
  -- Pointwise inner average: ∫ g, adjElem (g W g⁻¹ V) i j k l dg = (phi8 W : ℂ) * adjElem V i j k l!!
  have hinner (W : G3) :
      (∫ g : G3, adjElem (g * W * g⁻¹ * V) i j k l ∂su3Haar) =
        ((phi8 W : ℝ) : ℂ) * adjElem V i j k l := by
    unfold adjElem
    have hexp (g : G3) :
        su3Mat (g * W * g⁻¹ * V) i j * conj (su3Mat (g * W * g⁻¹ * V) k l) =
          ∑ p : Fin 3, ∑ q : Fin 3,
            (su3Mat (g * W * g⁻¹) i p * conj (su3Mat (g * W * g⁻¹) k q)) *
              (su3Mat V p j * conj (su3Mat V q l)) := by
      have h1 : su3Mat (g * W * g⁻¹ * V) i j = ∑ p : Fin 3, su3Mat (g * W * g⁻¹) i p * su3Mat V p j := by
        change (su3Mat (g * W * g⁻¹) * su3Mat V) i j = _; rw [Matrix.mul_apply]
      have h2 : conj (su3Mat (g * W * g⁻¹ * V) k l) =
          ∑ q : Fin 3, conj (su3Mat (g * W * g⁻¹) k q) * conj (su3Mat V q l) := by
        change conj ((su3Mat (g * W * g⁻¹) * su3Mat V) k l) = _
        rw [Matrix.mul_apply, map_sum]; simp_rw [map_mul]
      rw [h1, h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    have hcont_m : Continuous (fun g : G3 =>
        su3Mat (g * W * g⁻¹ * V) i j * conj (su3Mat (g * W * g⁻¹ * V) k l)) :=
      ((su3_entry_cont i j).comp (((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const)).mul
        (Complex.continuous_conj.comp
          ((su3_entry_cont k l).comp (((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const)))
    rw [integral_sub (hcont_m.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _), integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    simp_rw [hexp]
    have hcpq (p q : Fin 3) : Continuous (fun g : G3 =>
        (su3Mat (g * W * g⁻¹) i p * conj (su3Mat (g * W * g⁻¹) k q)) *
          (su3Mat V p j * conj (su3Mat V q l))) :=
      (((su3_entry_cont i p).comp ((continuous_id.mul continuous_const).mul continuous_inv)).mul
        (Complex.continuous_conj.comp
          ((su3_entry_cont k q).comp ((continuous_id.mul continuous_const).mul continuous_inv)))).mul continuous_const
    rw [integral_finsetSum _ fun p _ =>
      (continuous_finsetSum _ fun q _ => hcpq p q).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    have hstep (p : Fin 3) :
        (∫ g : G3, ∑ q : Fin 3,
          (su3Mat (g * W * g⁻¹) i p * conj (su3Mat (g * W * g⁻¹) k q)) *
            (su3Mat V p j * conj (su3Mat V q l)) ∂su3Haar) =
        ∑ q : Fin 3,
          (1 / 8 : ℂ) *
            ((if i = p ∧ k = q then ((‖(su3Mat W).trace‖ ^ 2 - 1 : ℝ) : ℂ) else 0) +
             (if i = k ∧ p = q then ((3 - ‖(su3Mat W).trace‖ ^ 2 / 3 : ℝ) : ℂ) else 0)) *
            (su3Mat V p j * conj (su3Mat V q l)) := by
      rw [integral_finsetSum _ fun q _ =>
        (hcpq p q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [integral_mul_const, su3_conj_avg_two_entry]
    simp_rw [hstep]
    have hVunit : (∑ p : Fin 3, su3Mat V p j * conj (su3Mat V p l)) = if j = l then 1 else 0 := by
      have h : star (su3Mat V) * su3Mat V = 1 := Matrix.mem_unitaryGroup_iff'.mp V.val.prop
      have hlj := congrFun (congrFun h l) j
      have h1 : (star (su3Mat V) * su3Mat V) l j = if l = j then 1 else 0 := by
        simpa [Matrix.one_apply] using hlj
      rw [Matrix.mul_apply] at h1
      have heq_jl : (j = l) ↔ (l = j) := eq_comm
      simp only [heq_jl, ← h1]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [Matrix.star_apply, mul_comm]
    have hsum_A :
        (∑ p : Fin 3, ∑ q : Fin 3,
          (if i = p ∧ k = q then ((‖(su3Mat W).trace‖ ^ 2 - 1 : ℝ) : ℂ) else 0) *
            (su3Mat V p j * conj (su3Mat V q l))) =
        ((‖(su3Mat W).trace‖ ^ 2 - 1 : ℝ) : ℂ) * (su3Mat V i j * conj (su3Mat V k l)) := by
      simp only [Fin.sum_univ_three]
      fin_cases i <;> fin_cases k <;> simp
    have hsum_B :
        (∑ p : Fin 3, ∑ q : Fin 3,
          (if i = k ∧ p = q then ((3 - ‖(su3Mat W).trace‖ ^ 2 / 3 : ℝ) : ℂ) else 0) *
            (su3Mat V p j * conj (su3Mat V q l))) =
        (if i = k ∧ j = l then ((3 - ‖(su3Mat W).trace‖ ^ 2 / 3 : ℝ) : ℂ) else 0) := by
      by_cases hik : i = k
      · subst hik
        have hdiag :
            (∑ p : Fin 3, ∑ q : Fin 3,
              (if i = i ∧ p = q then ((3 - ‖(su3Mat W).trace‖ ^ 2 / 3 : ℝ) : ℂ) else 0) *
                (su3Mat V p j * conj (su3Mat V q l))) =
            ((3 - ‖(su3Mat W).trace‖ ^ 2 / 3 : ℝ) : ℂ) *
              (∑ p : Fin 3, su3Mat V p j * conj (su3Mat V p l)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [true_and, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hdiag, hVunit]
        by_cases hjl : j = l <;> simp [hjl]
      · simp [hik]
    have hdist :
        (∑ p : Fin 3, ∑ q : Fin 3,
          (1 / 8 : ℂ) *
            ((if i = p ∧ k = q then ((‖(su3Mat W).trace‖ ^ 2 - 1 : ℝ) : ℂ) else 0) +
             (if i = k ∧ p = q then ((3 - ‖(su3Mat W).trace‖ ^ 2 / 3 : ℝ) : ℂ) else 0)) *
            (su3Mat V p j * conj (su3Mat V q l))) =
        (1 / 8 : ℂ) * (∑ p : Fin 3, ∑ q : Fin 3,
            (if i = p ∧ k = q then ((‖(su3Mat W).trace‖ ^ 2 - 1 : ℝ) : ℂ) else 0) *
              (su3Mat V p j * conj (su3Mat V q l))) +
        (1 / 8 : ℂ) * (∑ p : Fin 3, ∑ q : Fin 3,
            (if i = k ∧ p = q then ((3 - ‖(su3Mat W).trace‖ ^ 2 / 3 : ℝ) : ℂ) else 0) *
              (su3Mat V p j * conj (su3Mat V q l))) := by
      simp_rw [mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hdist, hsum_A, hsum_B]
    unfold phi8
    by_cases h1 : i = k ∧ j = l
    · rw [if_pos h1, if_pos h1]; push_cast; ring
    · rw [if_neg h1, if_neg h1]; push_cast; ring
  simp_rw [hinner, ← mul_assoc, integral_mul_const]
  congr 1
  have hreal_int : (∫ W : G3, (F W : ℂ) * ((phi8 W : ℝ) : ℂ) ∂su3Haar) =
      ((∫ W : G3, F W * phi8 W ∂su3Haar : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]
    exact integral_ofReal
  rw [hreal_int]
  unfold c8Coeff
  have h8 : ∫ W : G3, F W * (8 * phi8 W) ∂su3Haar = 8 * ∫ W : G3, F W * phi8 W ∂su3Haar := by
    simp_rw [← mul_assoc, mul_comm (F _) 8, mul_assoc, integral_const_mul]
  rw [h8]; push_cast; ring

/-- The **7-edge locally gauge-invariant adjoint-bridge observable** on a 3D spatial slice `L³`:
  `g_adj(U) = Tr(P_{01}(U)) * conj(Tr(P_{02}(U))) - (1/3) Tr(P_{01}(U) P_{02}(U)⁻¹)`
built from two adjacent spatial plaquettes sharing ONE spatial link `(0, 0)`. -/
def adjBridgeComplex (L : ℕ+) (U : Slice L) : ℂ :=
  (su3Mat (faceHol U 0 0 1)).trace * conj ((su3Mat (faceHol U 0 0 2)).trace) -
    (1 / 3 : ℂ) * (su3Mat (faceHol U 0 0 1 * (faceHol U 0 0 2)⁻¹)).trace

/-- Real-valued continuous 7-edge gauge-invariant adjoint-bridge slice observable. -/
def adjBridgeObs (L : ℕ+) : V (Slice L) :=
  ⟨fun U => (adjBridgeComplex L U).re, by
    have htr (h : Slice L → G3) (hc : Continuous h) : Continuous (fun U => (su3Mat (h U)).trace) :=
      su3_trace_cont.comp hc
    have c1 := htr _ (faceHol_continuous (L := L) 0 0 1)
    have c2 := htr _ (faceHol_continuous (L := L) 0 0 2)
    have c3 := htr _ ((faceHol_continuous (L := L) 0 0 1).mul (faceHol_continuous (L := L) 0 0 2).inv)
    exact Complex.continuous_re.comp
      ((c1.mul (Complex.continuous_conj.comp c2)).sub (continuous_const.mul c3))⟩

theorem adjBridgeObs_physical (L : ℕ+) : adjBridgeObs L ∈ physicalSlices L := by
  intro g U
  change (adjBridgeComplex L (changeGauge g U)).re = (adjBridgeComplex L U).re
  congr 1
  unfold adjBridgeComplex
  have htr_conj (h W : G3) : (su3Mat (h * W * h⁻¹)).trace = (su3Mat W).trace := by
    change (su3Mat h * su3Mat W * star (su3Mat h)).trace = _
    have hu : star (su3Mat h) * su3Mat h = 1 := Matrix.mem_unitaryGroup_iff'.mp h.val.prop
    rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul]
  have h1 : faceHol (changeGauge g U) 0 0 1 = g 0 * faceHol U 0 0 1 * (g 0)⁻¹ :=
    faceHol_gauge g U 0 0 1
  have h2 : faceHol (changeGauge g U) 0 0 2 = g 0 * faceHol U 0 0 2 * (g 0)⁻¹ :=
    faceHol_gauge g U 0 0 2
  have h12 : faceHol (changeGauge g U) 0 0 1 * (faceHol (changeGauge g U) 0 0 2)⁻¹ =
      g 0 * (faceHol U 0 0 1 * (faceHol U 0 0 2)⁻¹) * (g 0)⁻¹ := by
    rw [h1, h2]; group
  rw [h12, h1, h2, htr_conj, htr_conj, htr_conj]

/-- `adjBridgeObs L` is nonzero everywhere near the identity: `adjBridgeObs L (fun _ => 1) = 8`! -/
theorem adjBridgeObs_at_one (L : ℕ+) : adjBridgeObs L (fun _ => (1 : G3)) = 8 := by
  change (adjBridgeComplex L (fun _ => 1)).re = 8
  unfold adjBridgeComplex faceHol
  simp only [inv_one, mul_one, su3Mat_one, Matrix.trace_one, Fintype.card_fin]
  norm_num

theorem adjBridgeObs_norm_sq_pos (L : ℕ+) :
    0 < ∫ U : Slice L, (adjBridgeObs L U) ^ 2 ∂sliceLaw L := by
  have hc : Continuous (fun U : Slice L => (adjBridgeObs L U) ^ 2) := (adjBridgeObs L).continuous.pow 2
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _)
    (by rw [adjBridgeObs_at_one]; norm_num)

/-- The 7 distinct spatial links carrying the adjoint bridge on `L³` (`L ≥ 2`). -/
private def bridgeEdge (L : ℕ+) : Fin 7 → SU3Transfer.Space L × Fin 3
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (shift (0 : SU3Transfer.Space L) 0, 1)
  | ⟨2, _⟩ => (shift (0 : SU3Transfer.Space L) 1, 0)
  | ⟨3, _⟩ => (0, 1)
  | ⟨4, _⟩ => (shift (0 : SU3Transfer.Space L) 0, 2)
  | ⟨5, _⟩ => (shift (0 : SU3Transfer.Space L) 2, 0)
  | ⟨6, _⟩ => (0, 2)

private lemma bridgeEdge_injective {L : ℕ+} (hL : 1 < L.val) : Function.Injective (bridgeEdge L) := by
  have h1ne0 : (1 : ZMod L.val) ≠ 0 := by
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff 1 L.val).mp (by simpa using h)
    exact Nat.not_lt.mpr (Nat.le_of_dvd Nat.zero_lt_one hdvd) hL
  have hsh_ne (i : Fin 3) : shift (0 : SU3Transfer.Space L) i ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp [shift] at hi
    exact h1ne0 hi
  have hsh_ne_sh {i j : Fin 3} (hij : i ≠ j) :
      shift (0 : SU3Transfer.Space L) i ≠ shift (0 : SU3Transfer.Space L) j := by
    intro h
    have hi := congrFun h i
    simp [shift, hij] at hi
    exact h1ne0 hi
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp only [bridgeEdge, Prod.mk.injEq] at hab <;>
    first
    | rfl
    | exact absurd hab.2 (by decide)
    | exact absurd hab.1 (hsh_ne _)
    | exact absurd hab.1.symm (hsh_ne _)
    | exact absurd hab.1 (hsh_ne_sh (by decide))

/-- Exact eigenfunction equation of `adjBridgeObs L` under the pure temporal product kernel
`∏ e, F (U e * (W e)⁻¹)` for EVERY `L ≥ 2` and EVERY continuous class+inv-invariant `F : G3 → ℝ`! -/
theorem adjBridge_temporal_eigen {L : ℕ+} (hL : 1 < L.val)
    {F : G3 → ℝ} (hF : Continuous F) (hconj : ∀ g W, F (g * W * g⁻¹) = F W)
    (hinv : ∀ W, F W⁻¹ = F W) (U : Slice L) :
    (∫ W : Slice L, (∏ e : SU3Transfer.Space L × Fin 3, F (U e * (W e)⁻¹)) * adjBridgeObs L W ∂sliceLaw L) =
      (c1Coeff F) ^ (Fintype.card (SU3Transfer.Space L × Fin 3) - 7) *
        (c3Coeff F / 3) ^ 6 * (c8Coeff F / 8) * adjBridgeObs L U := by
  -- Prove the complex eigenfunction equation for `adjBridgeComplex L`, then take `.re`!
  have hcomplex :
      (∫ W : Slice L, ((∏ e : SU3Transfer.Space L × Fin 3, F (U e * (W e)⁻¹) : ℝ) : ℂ) *
          adjBridgeComplex L W ∂sliceLaw L) =
        (((c1Coeff F) ^ (Fintype.card (SU3Transfer.Space L × Fin 3) - 7) *
          (c3Coeff F / 3) ^ 6 * (c8Coeff F / 8) : ℝ) : ℂ) * adjBridgeComplex L U := by
    -- Express adjBridgeComplex as sum over 10 Fin 3 indices (i,j,k,l,a1,a2,b1,b2) of pure 7-edge products!
    let e0 := bridgeEdge L 0; let e1 := bridgeEdge L 1; let e2 := bridgeEdge L 2; let e3 := bridgeEdge L 3
    let e4 := bridgeEdge L 4; let e5 := bridgeEdge L 5; let e6 := bridgeEdge L 6
    let Idx := Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3
    let edgeFactor (idx : Idx) (W : Slice L) (e : SU3Transfer.Space L × Fin 3) : ℂ :=
      let (i, j, k, l, p1, p2, q1, q2) := idx
      if e = e0 then adjElem (W e) i j k l
      else if e = e1 then su3Mat (W e) j p1
      else if e = e2 then conj (su3Mat (W e) p2 p1)
      else if e = e3 then conj (su3Mat (W e) i p2)
      else if e = e4 then conj (su3Mat (W e) l q1)
      else if e = e5 then su3Mat (W e) q2 q1
      else if e = e6 then su3Mat (W e) k q2
      else 1
    have hinj := bridgeEdge_injective hL
    have hne_be {a b : Fin 7} (hab : a ≠ b) : bridgeEdge L a ≠ bridgeEdge L b :=
      fun h => hab (hinj h)
    have hcard7 : (Finset.univ.image (bridgeEdge L)).card = 7 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hbridge_expand (W : Slice L) :
        adjBridgeComplex L W = ∑ idx : Idx, ∏ e : SU3Transfer.Space L × Fin 3, edgeFactor idx W e := by
      -- For each idx, the product over all edges collapses to the 7 bridge edges!
      have hprod7 (idx : Idx) :
          (∏ e : SU3Transfer.Space L × Fin 3, edgeFactor idx W e) =
            adjElem (W e0) idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 *
            su3Mat (W e1) idx.2.1 idx.2.2.2.2.1 *
            conj (su3Mat (W e2) idx.2.2.2.2.2.1 idx.2.2.2.2.1) *
            conj (su3Mat (W e3) idx.1 idx.2.2.2.2.2.1) *
            conj (su3Mat (W e4) idx.2.2.2.1 idx.2.2.2.2.2.2.1) *
            su3Mat (W e5) idx.2.2.2.2.2.2.2 idx.2.2.2.2.2.2.1 *
            su3Mat (W e6) idx.2.2.1 idx.2.2.2.2.2.2.2 := by
        have hsub : (∏ e : SU3Transfer.Space L × Fin 3, edgeFactor idx W e) =
            ∏ e ∈ Finset.univ.image (bridgeEdge L), edgeFactor idx W e := by
          symm; apply Finset.prod_subset (Finset.subset_univ _)
          intro e _ he
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at he
          rcases idx with ⟨i, j, k, l, p1, p2, q1, q2⟩
          dsimp only [edgeFactor]
          rw [if_neg (Ne.symm (he 0)), if_neg (Ne.symm (he 1)), if_neg (Ne.symm (he 2)),
            if_neg (Ne.symm (he 3)), if_neg (Ne.symm (he 4)), if_neg (Ne.symm (he 5)),
            if_neg (Ne.symm (he 6))]
        rw [hsub, Finset.prod_image (fun a _ b _ h => hinj h), Fin.prod_univ_seven]
        rcases idx with ⟨i, j, k, l, p1, p2, q1, q2⟩
        dsimp only [edgeFactor]
        have h01 : e1 ≠ e0 := hne_be (by decide)
        have h02 : e2 ≠ e0 := hne_be (by decide); have h12 : e2 ≠ e1 := hne_be (by decide)
        have h03 : e3 ≠ e0 := hne_be (by decide); have h13 : e3 ≠ e1 := hne_be (by decide); have h23 : e3 ≠ e2 := hne_be (by decide)
        have h04 : e4 ≠ e0 := hne_be (by decide); have h14 : e4 ≠ e1 := hne_be (by decide); have h24 : e4 ≠ e2 := hne_be (by decide); have h34 : e4 ≠ e3 := hne_be (by decide)
        have h05 : e5 ≠ e0 := hne_be (by decide); have h15 : e5 ≠ e1 := hne_be (by decide); have h25 : e5 ≠ e2 := hne_be (by decide); have h35 : e5 ≠ e3 := hne_be (by decide); have h45 : e5 ≠ e4 := hne_be (by decide)
        have h06 : e6 ≠ e0 := hne_be (by decide); have h16 : e6 ≠ e1 := hne_be (by decide); have h26 : e6 ≠ e2 := hne_be (by decide); have h36 : e6 ≠ e3 := hne_be (by decide); have h46 : e6 ≠ e4 := hne_be (by decide); have h56 : e6 ≠ e5 := hne_be (by decide)
        simp only [e0, e1, e2, e3, e4, e5, e6] at h01 h02 h12 h03 h13 h23 h04 h14 h24 h34 h05 h15 h25 h35 h45 h06 h16 h26 h36 h46 h56 ⊢
        simp [h01, h02, h12, h03, h13, h23, h04, h14, h24, h34, h05, h15, h25, h35, h45, h06, h16, h26, h36, h46, h56, mul_assoc]
      simp_rw [hprod7]
      -- Expand LHS: A = W e1 * (W e2)⁻¹ * (W e3)⁻¹, B = W e4 * (W e5)⁻¹ * (W e6)⁻¹
      let A : G3 := W e1 * (W e2)⁻¹ * (W e3)⁻¹
      let B : G3 := W e4 * (W e5)⁻¹ * (W e6)⁻¹
      have hP1 : faceHol W 0 0 1 = W e0 * A := by
        unfold faceHol; simp only [A, e0, e1, e2, e3, bridgeEdge, mul_assoc]
      have hP2 : faceHol W 0 0 2 = W e0 * B := by
        unfold faceHol; simp only [B, e0, e4, e5, e6, bridgeEdge, mul_assoc]
      have hP12 : faceHol W 0 0 1 * (faceHol W 0 0 2)⁻¹ = W e0 * (A * B⁻¹) * (W e0)⁻¹ := by
        rw [hP1, hP2]; group
      have htr12 : (su3Mat (faceHol W 0 0 1 * (faceHol W 0 0 2)⁻¹)).trace =
          (su3Mat A * star (su3Mat B)).trace := by
        rw [hP12]
        have htr_c (h X : G3) : (su3Mat (h * X * h⁻¹)).trace = (su3Mat X).trace := by
          change (su3Mat h * su3Mat X * star (su3Mat h)).trace = _
          have hu : star (su3Mat h) * su3Mat h = 1 := Matrix.mem_unitaryGroup_iff'.mp h.val.prop
          rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul]
        rw [htr_c]; rfl
      have hA_ent (j i : Fin 3) : su3Mat A j i =
          ∑ p1 : Fin 3, ∑ p2 : Fin 3, su3Mat (W e1) j p1 * conj (su3Mat (W e2) p2 p1) * conj (su3Mat (W e3) i p2) := by
        change (su3Mat (W e1) * star (su3Mat (W e2)) * star (su3Mat (W e3))) j i = _
        simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul, Complex.star_def]
        rw [Finset.sum_comm]
      have hB_conj_ent (l k : Fin 3) : conj (su3Mat B l k) =
          ∑ q1 : Fin 3, ∑ q2 : Fin 3, conj (su3Mat (W e4) l q1) * su3Mat (W e5) q2 q1 * su3Mat (W e6) k q2 := by
        change conj ((su3Mat (W e4) * star (su3Mat (W e5)) * star (su3Mat (W e6))) l k) = _
        simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul, map_sum,
          map_mul, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
        rw [Finset.sum_comm]
      have hlhs : adjBridgeComplex L W =
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            adjElem (W e0) i j k l * su3Mat A j i * conj (su3Mat B l k) := by
        unfold adjBridgeComplex
        rw [htr12, hP1, hP2]
        have h1 : (su3Mat (W e0 * A)).trace = ∑ i : Fin 3, ∑ j : Fin 3, su3Mat (W e0) i j * su3Mat A j i := by
          change (su3Mat (W e0) * su3Mat A).trace = _
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        have h2 : conj ((su3Mat (W e0 * B)).trace) =
            ∑ k : Fin 3, ∑ l : Fin 3, conj (su3Mat (W e0) k l) * conj (su3Mat B l k) := by
          change conj ((su3Mat (W e0) * su3Mat B).trace) = _
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, map_mul]
        have h3 : (su3Mat A * star (su3Mat B)).trace =
            ∑ i : Fin 3, ∑ j : Fin 3, su3Mat A j i * conj (su3Mat B j i) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.star_def]
          rw [Finset.sum_comm]
        rw [h1, h2, h3]
        simp_rw [adjElem, sub_mul, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Fin.sum_univ_three]
          fin_cases i <;> fin_cases j <;> simp [mul_assoc]
      rw [hlhs]
      simp only [Idx, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      have hA' : adjElem (W e0) i j k l * su3Mat A j i =
          ∑ p1 : Fin 3, ∑ p2 : Fin 3, adjElem (W e0) i j k l *
            (su3Mat (W e1) j p1 * conj (su3Mat (W e2) p2 p1) * conj (su3Mat (W e3) i p2)) := by
        rw [hA_ent j i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p1 _ => by rw [Finset.mul_sum]
      rw [hA', hB_conj_ent l k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p1 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p2 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q2 _ => by ring
    -- Now integrate each idx-product term-by-term using `integral_fintype_prod_eq_prod` on `sliceLaw L`!
    simp_rw [hbridge_expand]
    have hcont_idx (idx : Idx) : Continuous (fun W : Slice L =>
        ((∏ e : SU3Transfer.Space L × Fin 3, F (U e * (W e)⁻¹) : ℝ) : ℂ) *
          ∏ e : SU3Transfer.Space L × Fin 3, edgeFactor idx W e) := by
      have h1 : Continuous (fun W : Slice L => ((∏ e : SU3Transfer.Space L × Fin 3, F (U e * (W e)⁻¹) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_finsetProd _ fun e _ => hF.comp (continuous_const.mul (continuous_apply e).inv))
      have h2 : Continuous (fun W : Slice L => ∏ e : SU3Transfer.Space L × Fin 3, edgeFactor idx W e) := by
        refine continuous_finsetProd _ fun e _ => ?_
        rcases idx with ⟨i, j, k, l, p1, p2, q1, q2⟩
        dsimp only [edgeFactor]
        split_ifs
        · exact (((su3_entry_cont i j).comp (continuous_apply e)).mul
            (Complex.continuous_conj.comp ((su3_entry_cont k l).comp (continuous_apply e)))).sub continuous_const
        · exact (su3_entry_cont j p1).comp (continuous_apply e)
        · exact Complex.continuous_conj.comp ((su3_entry_cont p2 p1).comp (continuous_apply e))
        · exact Complex.continuous_conj.comp ((su3_entry_cont i p2).comp (continuous_apply e))
        · exact Complex.continuous_conj.comp ((su3_entry_cont l q1).comp (continuous_apply e))
        · exact (su3_entry_cont q2 q1).comp (continuous_apply e)
        · exact (su3_entry_cont k q2).comp (continuous_apply e)
        · exact continuous_const
      exact h1.mul h2
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun idx _ => cont_int (hcont_idx idx)]
    refine Finset.sum_congr rfl fun idx _ => ?_
    -- Factor product across all edges e : Space L × Fin 3!
    have hfactor (W : Slice L) :
        ((∏ e : SU3Transfer.Space L × Fin 3, F (U e * (W e)⁻¹) : ℝ) : ℂ) *
          (∏ e : SU3Transfer.Space L × Fin 3, edgeFactor idx W e) =
        ∏ e : SU3Transfer.Space L × Fin 3, (F (W e * (U e)⁻¹) : ℂ) * edgeFactor idx W e := by
      rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      have hi : F (U e * (W e)⁻¹) = F (W e * (U e)⁻¹) := by
        rw [← hinv (U e * (W e)⁻¹), mul_inv_rev, inv_inv]
      rw [hi]
    simp_rw [hfactor]
    -- Apply integral_fintype_prod_eq_prod on sliceLaw L!
    let singleEdge (e : SU3Transfer.Space L × Fin 3) (u : G3) : ℂ :=
      let (i, j, k, l, p1, p2, q1, q2) := idx
      (F (u * (U e)⁻¹) : ℂ) *
        (if e = e0 then adjElem u i j k l
         else if e = e1 then su3Mat u j p1
         else if e = e2 then conj (su3Mat u p2 p1)
         else if e = e3 then conj (su3Mat u i p2)
         else if e = e4 then conj (su3Mat u l q1)
         else if e = e5 then su3Mat u q2 q1
         else if e = e6 then su3Mat u k q2
         else 1)
    have hse_eq (W : Slice L) :
        (∏ e : SU3Transfer.Space L × Fin 3, (F (W e * (U e)⁻¹) : ℂ) * edgeFactor idx W e) =
          ∏ e : SU3Transfer.Space L × Fin 3, singleEdge e (W e) := rfl
    simp_rw [hse_eq]
    rw [integral_fintype_prod_eq_prod]
    -- Evaluate each single-edge integral using su3_class_conv_adj / su3_class_conv_fund / c1Coeff!
    let lamEdge (e : SU3Transfer.Space L × Fin 3) : ℂ :=
      if e = e0 then ((c8Coeff F / 8 : ℝ) : ℂ)
      else if e = e1 ∨ e = e2 ∨ e = e3 ∨ e = e4 ∨ e = e5 ∨ e = e6 then ((c3Coeff F / 3 : ℝ) : ℂ)
      else ((c1Coeff F : ℝ) : ℂ)
    have heval (e : SU3Transfer.Space L × Fin 3) :
        (∫ u : G3, singleEdge e u ∂su3Haar) = lamEdge e * edgeFactor idx U e := by
      rcases idx with ⟨i, j, k, l, p1, p2, q1, q2⟩
      dsimp only [singleEdge, lamEdge, edgeFactor]
      by_cases h0 : e = e0
      · subst h0; simp only [↓reduceIte]; exact su3_class_conv_adj hF hconj (U e0) i j k l
      · simp only [h0, ↓reduceIte]
        by_cases h1 : e = e1
        · subst h1; simp only [↓reduceIte, true_or]; exact su3_class_conv_fund hF hconj hinv (U e1) j p1
        · simp only [h1, ↓reduceIte, false_or]
          by_cases h2 : e = e2
          · subst h2; simp only [↓reduceIte, true_or]; exact su3_class_conv_fund_conj hF hconj hinv (U e2) p2 p1
          · simp only [h2, ↓reduceIte, false_or]
            by_cases h3 : e = e3
            · subst h3; simp only [↓reduceIte, true_or]; exact su3_class_conv_fund_conj hF hconj hinv (U e3) i p2
            · simp only [h3, ↓reduceIte, false_or]
              by_cases h4 : e = e4
              · subst h4; simp only [↓reduceIte, true_or]; exact su3_class_conv_fund_conj hF hconj hinv (U e4) l q1
              · simp only [h4, ↓reduceIte, false_or]
                by_cases h5 : e = e5
                · subst h5; simp only [↓reduceIte, true_or]; exact su3_class_conv_fund hF hconj hinv (U e5) q2 q1
                · simp only [h5, ↓reduceIte, false_or]
                  by_cases h6 : e = e6
                  · subst h6; simp only [↓reduceIte]; exact su3_class_conv_fund hF hconj hinv (U e6) k q2
                  · simp only [h6, ↓reduceIte, mul_one]
                    rw [su3_int_mul_right (fun W : G3 => (F W : ℂ)) (Complex.continuous_ofReal.comp hF) (U e)⁻¹]
                    exact integral_ofReal
    simp_rw [heval, Finset.prod_mul_distrib]
    congr 1
    -- Compute ∏ e, lamEdge e = c1^(card - 7) * (c3/3)^6 * (c8/8)
    let S7 := Finset.univ.image (bridgeEdge L)
    rw [← Finset.prod_mul_prod_compl S7]
    have hprod_S7 : (∏ e ∈ S7, lamEdge e) = ((c8Coeff F / 8 : ℝ) : ℂ) * ((c3Coeff F / 3 : ℝ) : ℂ) ^ 6 := by
      dsimp only [S7]
      rw [Finset.prod_image (fun a _ b _ h => hinj h), Fin.prod_univ_seven]
      have h01 : e1 ≠ e0 := hne_be (by decide)
      have h02 : e2 ≠ e0 := hne_be (by decide)
      have h03 : e3 ≠ e0 := hne_be (by decide)
      have h04 : e4 ≠ e0 := hne_be (by decide)
      have h05 : e5 ≠ e0 := hne_be (by decide)
      have h06 : e6 ≠ e0 := hne_be (by decide)
      simp only [lamEdge, e0, e1, e2, e3, e4, e5, e6] at h01 h02 h03 h04 h05 h06 ⊢
      simp [h01, h02, h03, h04, h05, h06]; ring
    have hprod_compl : (∏ e ∈ S7ᶜ, lamEdge e) = ((c1Coeff F : ℝ) : ℂ) ^ (Fintype.card (SU3Transfer.Space L × Fin 3) - 7) := by
      have hcard_c : S7ᶜ.card = Fintype.card (SU3Transfer.Space L × Fin 3) - 7 := by
        rw [Finset.card_compl, hcard7]
      rw [← hcard_c, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun e he => ?_
      rw [Finset.mem_compl] at he
      simp only [S7, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at he
      dsimp only [lamEdge]
      rw [if_neg (Ne.symm (he 0)), if_neg (by
        push Not
        exact ⟨Ne.symm (he 1), Ne.symm (he 2), Ne.symm (he 3), Ne.symm (he 4), Ne.symm (he 5), Ne.symm (he 6)⟩)]
    rw [hprod_S7, hprod_compl]
    push_cast; ring
  -- Take real part of `hcomplex`!
  have hre := congrArg Complex.re hcomplex
  have hcont_c : Continuous (fun W : Slice L =>
      ((∏ e : SU3Transfer.Space L × Fin 3, F (U e * (W e)⁻¹) : ℝ) : ℂ) * adjBridgeComplex L W) := by
    have h1 : Continuous (fun W : Slice L => ((∏ e : SU3Transfer.Space L × Fin 3, F (U e * (W e)⁻¹) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_finsetProd _ fun e _ => hF.comp (continuous_const.mul (continuous_apply e).inv))
    have htr (h : Slice L → G3) (hc : Continuous h) : Continuous (fun W => (su3Mat (h W)).trace) :=
      su3_trace_cont.comp hc
    have h2 : Continuous (adjBridgeComplex L) :=
      ((htr _ (faceHol_continuous (L := L) 0 0 1)).mul
        (Complex.continuous_conj.comp (htr _ (faceHol_continuous (L := L) 0 0 2)))).sub
        (continuous_const.mul (htr _ ((faceHol_continuous (L := L) 0 0 1).mul (faceHol_continuous (L := L) 0 0 2).inv)))
    exact h1.mul h2
  rw [int_re (cont_int hcont_c)] at hre
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, adjBridgeObs, ContinuousMap.coe_mk] using hre

/-- Physical gauge-invariant slice state `f_phys(U) = exp(spatial3Op(U) / 2) * adjBridgeObs(U)`
cancelling the spatial-plaquette factor in the full 4D transfer matrix `wilsonOperator3Op`. -/
def adjBridgePhys (L : ℕ+) (β3 β8 β6 : ℝ) : V (Slice L) :=
  ⟨fun U => Real.exp (spatial3Op β3 β8 β6 U / 2) * adjBridgeObs L U,
    (Real.continuous_exp.comp ((spatial3Op_continuous β3 β8 β6).div_const 2)).mul
      (adjBridgeObs L).continuous⟩

theorem adjBridgePhys_physical (L : ℕ+) (β3 β8 β6 : ℝ) :
    adjBridgePhys L β3 β8 β6 ∈ physicalSlices L := by
  intro g U
  change Real.exp (spatial3Op β3 β8 β6 (changeGauge g U) / 2) * adjBridgeObs L (changeGauge g U) =
    Real.exp (spatial3Op β3 β8 β6 U / 2) * adjBridgeObs L U
  rw [spatial3Op_gauge, adjBridgeObs_physical L g U]

/-- **EXACT 4D PHYSICAL TRANSFER-MATRIX OBSTRUCTION THEOREM (`∀ L ≥ 2`):**
For EVERY spatial box `L ≥ 2` and EVERY `(β_3, β_8, β_6) ∈ ℝ³` whose single-plaquette
Boltzmann weight `F := threeOpWeight β_3 β_8 β_6` satisfies `c_3(F) ≠ 0` and `c_8(F) < 0`,
the locally gauge-invariant physical 7-edge state `f_phys := adjBridgePhys L β_3 β_8 β_6`
has a **STRICTLY NEGATIVE** 4D transfer-matrix quadratic form:
  `pairing (sliceLaw L) f_phys (wilsonOperator3Op L β_3 β_8 β_6 1 f_phys) < 0`! -/
theorem su3_threeOp_physical_transfer_neg_of_c8_neg {L : ℕ+} (hL : 1 < L.val)
    (β3 β8 β6 : ℝ)
    (hc3 : c3Coeff (threeOpWeight β3 β8 β6) ≠ 0)
    (hc8 : c8Coeff (threeOpWeight β3 β8 β6) < 0) :
    pairing (sliceLaw L) (adjBridgePhys L β3 β8 β6)
      (wilsonOperator3Op L β3 β8 β6 1 (adjBridgePhys L β3 β8 β6)) < 0 := by
  let F := threeOpWeight β3 β8 β6
  let f := adjBridgePhys L β3 β8 β6
  let C_shift : ℝ := Real.exp (-((Fintype.card (SU3Transfer.Space L × Fin 3) : ℝ) * (β3 + β8 + β6)))
  have hC_pos : 0 < C_shift := Real.exp_pos _
  -- Cancel the spatial weight factor identically via operator3Op_on_physical_raw!
  have hact (U : Slice L) :
      f U * wilsonOperator3Op L β3 β8 β6 1 f U =
        C_shift * adjBridgeObs L U *
          ∫ W : Slice L, (∏ e : SU3Transfer.Space L × Fin 3, F (U e * (W e)⁻¹)) * adjBridgeObs L W ∂sliceLaw L := by
    rw [operator3Op_on_physical_raw β3 β8 β6 f (adjBridgePhys_physical L β3 β8 β6) U]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun W => ?_)
    have hbond :
        bond3Op β3 β8 β6 U W (fun _ => 1) =
          Real.exp (-(spatial3Op β3 β8 β6 U / 2)) * Real.exp (-(spatial3Op β3 β8 β6 W / 2)) *
            C_shift * ∏ e : SU3Transfer.Space L × Fin 3, F (U e * (W e)⁻¹) := by
      unfold bond3Op temporal3Op C_shift F threeOpWeight threeOpPlaq
      rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hpair :
          (∑ x : SU3Transfer.Space L, ∑ i : Fin 3,
            (β3 * (1 - phi3 (U (x, i) * 1 * (W (x, i))⁻¹ * (1 : G3)⁻¹)) +
             β8 * (1 - phi8 (U (x, i) * 1 * (W (x, i))⁻¹ * (1 : G3)⁻¹)) +
             β6 * (1 - phi6 (U (x, i) * 1 * (W (x, i))⁻¹ * (1 : G3)⁻¹)))) =
          (Fintype.card (SU3Transfer.Space L × Fin 3) : ℝ) * (β3 + β8 + β6) -
            ∑ e : SU3Transfer.Space L × Fin 3,
              (β3 * phi3 (U e * (W e)⁻¹) + β8 * phi8 (U e * (W e)⁻¹) + β6 * phi6 (U e * (W e)⁻¹)) := by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ e : SU3Transfer.Space L × Fin 3,
            β3 * (1 - phi3 (U e * 1 * (W e)⁻¹ * (1 : G3)⁻¹)) +
            β8 * (1 - phi8 (U e * 1 * (W e)⁻¹ * (1 : G3)⁻¹)) +
            β6 * (1 - phi6 (U e * 1 * (W e)⁻¹ * (1 : G3)⁻¹)) =
            (β3 + β8 + β6) - (β3 * phi3 (U e * (W e)⁻¹) + β8 * phi8 (U e * (W e)⁻¹) + β6 * phi6 (U e * (W e)⁻¹)) := by
          intro e; simp only [mul_one, inv_one]; ring
        have h2 : (∑ x : SU3Transfer.Space L, ∑ i : Fin 3,
            (β3 * (1 - phi3 (U (x, i) * 1 * (W (x, i))⁻¹ * (1 : G3)⁻¹)) +
             β8 * (1 - phi8 (U (x, i) * 1 * (W (x, i))⁻¹ * (1 : G3)⁻¹)) +
             β6 * (1 - phi6 (U (x, i) * 1 * (W (x, i))⁻¹ * (1 : G3)⁻¹)))) =
            ∑ e : SU3Transfer.Space L × Fin 3,
              ((β3 + β8 + β6) - (β3 * phi3 (U e * (W e)⁻¹) + β8 * phi8 (U e * (W e)⁻¹) + β6 * phi6 (U e * (W e)⁻¹))) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => h1 (x, i)
        rw [h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.sum_prod_type]
      rw [hpair]; ring
    dsimp only
    rw [hbond]
    change (Real.exp (spatial3Op β3 β8 β6 U / 2) * adjBridgeObs L U) *
        (Real.exp (-(spatial3Op β3 β8 β6 U / 2)) * Real.exp (-(spatial3Op β3 β8 β6 W / 2)) *
          C_shift * (∏ e, F (U e * (W e)⁻¹)) *
          (Real.exp (spatial3Op β3 β8 β6 W / 2) * adjBridgeObs L W)) = _
    have hcanU : Real.exp (spatial3Op β3 β8 β6 U / 2) * Real.exp (-(spatial3Op β3 β8 β6 U / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hcanW : Real.exp (-(spatial3Op β3 β8 β6 W / 2)) * Real.exp (spatial3Op β3 β8 β6 W / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc _ = (Real.exp (spatial3Op β3 β8 β6 U / 2) * Real.exp (-(spatial3Op β3 β8 β6 U / 2))) *
              (Real.exp (-(spatial3Op β3 β8 β6 W / 2)) * Real.exp (spatial3Op β3 β8 β6 W / 2)) *
              (C_shift * (adjBridgeObs L U * ((∏ e, F (U e * (W e)⁻¹)) * adjBridgeObs L W))) := by ring
      _ = _ := by rw [hcanU, hcanW, one_mul, one_mul]; ring
  unfold pairing
  have hact' (U : Slice L) :
      f U * wilsonOperator3Op L β3 β8 β6 1 f U =
        C_shift * adjBridgeObs L U *
          ((c1Coeff F) ^ (Fintype.card (SU3Transfer.Space L × Fin 3) - 7) *
            (c3Coeff F / 3) ^ 6 * (c8Coeff F / 8) * adjBridgeObs L U) := by
    rw [hact U, adjBridge_temporal_eigen hL (threeOpWeight_continuous β3 β8 β6)
      (threeOpWeight_conj_inv β3 β8 β6) (threeOpWeight_inv β3 β8 β6) U]
  change (∫ U : Slice L, f U * wilsonOperator3Op L β3 β8 β6 1 f U ∂sliceLaw L) < 0
  simp_rw [hact']
  have hpull :
      (∫ U : Slice L, C_shift * adjBridgeObs L U *
        ((c1Coeff F) ^ (Fintype.card (SU3Transfer.Space L × Fin 3) - 7) *
          (c3Coeff F / 3) ^ 6 * (c8Coeff F / 8) * adjBridgeObs L U) ∂sliceLaw L) =
      (C_shift * (c1Coeff F) ^ (Fintype.card (SU3Transfer.Space L × Fin 3) - 7) *
        (c3Coeff F / 3) ^ 6 * (c8Coeff F / 8)) *
        ∫ U : Slice L, (adjBridgeObs L U) ^ 2 ∂sliceLaw L := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun U => by ring)
  rw [hpull]
  have hc1_pos : 0 < c1Coeff F :=
    (threeOpWeight_continuous β3 β8 β6).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun W => (threeOpWeight_pos β3 β8 β6 W).le)
      (threeOpWeight_pos β3 β8 β6 1).ne'
  have hc3_pow_pos : 0 < (c3Coeff F / 3) ^ 6 := by
    have hne : c3Coeff F / 3 ≠ 0 := div_ne_zero hc3 (by norm_num)
    have hsq : 0 < (c3Coeff F / 3) ^ 2 := sq_pos_of_ne_zero hne
    have h6 : (c3Coeff F / 3) ^ 6 = ((c3Coeff F / 3) ^ 2) ^ 3 := by ring
    rw [h6]; exact pow_pos hsq 3
  have hnorm_pos := adjBridgeObs_norm_sq_pos L
  have hpos_part : 0 < C_shift * (c1Coeff F) ^ (Fintype.card (SU3Transfer.Space L × Fin 3) - 7) *
      (c3Coeff F / 3) ^ 6 := by
    exact mul_pos (mul_pos hC_pos (pow_pos hc1_pos _)) hc3_pow_pos
  have hneg_coeff : C_shift * (c1Coeff F) ^ (Fintype.card (SU3Transfer.Space L × Fin 3) - 7) *
      (c3Coeff F / 3) ^ 6 * (c8Coeff F / 8) < 0 :=
    mul_neg_of_pos_of_neg hpos_part (by linarith)
  exact mul_neg_of_neg_of_pos hneg_coeff hnorm_pos

/-! ## 4. Certified `c_8 < 0` & `c_3 > 0` Regions (Pure Negative Adjoint + Open Ball 2 + Track 3 `k=3`) -/

/-- **Pure Negative Adjoint (`β_3 = 0, ∀ β_8 < 0`):** `c_8 < 0` unconditionally via strict covariance! -/
theorem su3_pure_neg_adj_c8_neg {β8 : ℝ} (hβ8 : β8 < 0) :
    c8Coeff (threeOpWeight 0 β8 0) < 0 := by
  unfold c8Coeff threeOpWeight
  simp only [zero_mul, zero_add, add_zero]
  have hmean : ∫ W : G3, 8 * phi8 W ∂su3Haar = 0 := by
    rw [integral_const_mul]
    have h0 := phi8_haar_mean_zero (1 : G3)
    simp only [mul_one] at h0
    rw [h0, mul_zero]
  have heq : (∫ W : G3, Real.exp (β8 * phi8 W) * (8 * phi8 W) ∂su3Haar) =
      -∫ W : G3, (1 - Real.exp (β8 * phi8 W)) * (8 * phi8 W) ∂su3Haar := by
    rw [← integral_neg]
    have hsub : (∫ W : G3, (Real.exp (β8 * phi8 W) - 1) * (8 * phi8 W) ∂su3Haar) =
        ∫ W : G3, Real.exp (β8 * phi8 W) * (8 * phi8 W) ∂su3Haar := by
      simp_rw [sub_mul, one_mul]
      have c1 : Continuous (fun W : G3 => Real.exp (β8 * phi8 W) * (8 * phi8 W)) :=
        (Real.continuous_exp.comp (continuous_const.mul phi8_continuous)).mul (continuous_const.mul phi8_continuous)
      have c2 : Continuous (fun W : G3 => 8 * phi8 W) := continuous_const.mul phi8_continuous
      rw [integral_sub (cont_int c1) (cont_int c2), hmean, sub_zero]
    rw [← hsub]
    refine integral_congr_ae (.of_forall fun W => by ring)
  rw [heq]
  apply neg_lt_zero.mpr
  have hc : Continuous (fun W : G3 => (1 - Real.exp (β8 * phi8 W)) * (8 * phi8 W)) :=
    (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul phi8_continuous))).mul
      (continuous_const.mul phi8_continuous)
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1 : G3))
    (HasCompactSupport.of_compactSpace _) (fun W => ?_) ?_
  · by_cases hp : 0 ≤ phi8 W
    · have hle : β8 * phi8 W ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβ8.le hp
      have hexp : Real.exp (β8 * phi8 W) ≤ 1 := Real.exp_le_one_iff.mpr hle
      exact mul_nonneg (by linarith) (by linarith)
    · push Not at hp
      have hge : 0 ≤ β8 * phi8 W := mul_nonneg_of_nonpos_of_nonpos hβ8.le hp.le
      have hexp : 1 ≤ Real.exp (β8 * phi8 W) := Real.one_le_exp hge
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hp1 : phi8 (1 : G3) = 1 := by
      unfold phi8; rw [su3Mat_one, Matrix.trace_one, Fintype.card_fin]; norm_num
    rw [hp1, mul_one]
    have hlt : Real.exp β8 < 1 := Real.exp_lt_one_iff.mpr hβ8
    nlinarith

/-- Exact `SU(3)` Haar second moment `∫ (phi8 W)^2 dW = 1 / 64`. -/
theorem su3_haar_phi8_sq : (∫ W : G3, (phi8 W) ^ 2 ∂su3Haar) = 1 / 64 := by
  -- Use su3_haar_entry_two_two to evaluate ∫ |Tr W|^4 = 2 and ∫ |Tr W|^2 = 1!
  have htr2 : (∫ W : G3, ‖(su3Mat W).trace‖ ^ 2 ∂su3Haar) = 1 := by
    have h0 := phi8_haar_mean_zero (1 : G3)
    simp only [mul_one, phi8] at h0
    have c2 : Continuous (fun W : G3 => ‖(su3Mat W).trace‖ ^ 2) := (continuous_norm.comp su3_trace_cont).pow 2
    rw [integral_div, integral_sub (cont_int c2) (integrable_const _), integral_const] at h0
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one] at h0
    linarith
  have htr4_c : (∫ W : G3, ((‖(su3Mat W).trace‖ ^ 4 : ℝ) : ℂ) ∂su3Haar) = 2 := by
    have hexp (W : G3) : ((‖(su3Mat W).trace‖ ^ 4 : ℝ) : ℂ) =
        ∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
          su3Mat W a₁ a₁ * su3Mat W a₂ a₂ * conj (su3Mat W c₁ c₁) * conj (su3Mat W c₂ c₂) := by
      have hsq : ((‖(su3Mat W).trace‖ ^ 2 : ℝ) : ℂ) = (su3Mat W).trace * conj ((su3Mat W).trace) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h4 : ((‖(su3Mat W).trace‖ ^ 4 : ℝ) : ℂ) =
          ((su3Mat W).trace * (su3Mat W).trace) * (conj ((su3Mat W).trace) * conj ((su3Mat W).trace)) := by
        have : ((‖(su3Mat W).trace‖ ^ 4 : ℝ) : ℂ) = (((‖(su3Mat W).trace‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by
          push_cast; ring
        rw [this, sq, hsq]; ring
      rw [h4]
      have htr : (su3Mat W).trace = ∑ a : Fin 3, su3Mat W a a := rfl
      have htrc : conj ((su3Mat W).trace) = ∑ c : Fin 3, conj (su3Mat W c c) := by rw [htr, map_sum]
      rw [htrc, htr]
      have hL : (∑ a : Fin 3, su3Mat W a a) * (∑ a : Fin 3, su3Mat W a a) =
          ∑ a₁ : Fin 3, ∑ a₂ : Fin 3, su3Mat W a₁ a₁ * su3Mat W a₂ a₂ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₁ _ => by rw [Finset.mul_sum]
      have hR : (∑ c : Fin 3, conj (su3Mat W c c)) * (∑ c : Fin 3, conj (su3Mat W c c)) =
          ∑ c₁ : Fin 3, ∑ c₂ : Fin 3, conj (su3Mat W c₁ c₁) * conj (su3Mat W c₂ c₂) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c₁ _ => by rw [Finset.mul_sum]
      rw [hL, hR, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ _ => by ring
    simp_rw [hexp]
    have hci (a₁ a₂ c₁ c₂ : Fin 3) : Continuous (fun W : G3 =>
        su3Mat W a₁ a₁ * su3Mat W a₂ a₂ * conj (su3Mat W c₁ c₁) * conj (su3Mat W c₂ c₂)) :=
      (((su3_entry_cont a₁ a₁).mul (su3_entry_cont a₂ a₂)).mul
        (Complex.continuous_conj.comp (su3_entry_cont c₁ c₁))).mul
        (Complex.continuous_conj.comp (su3_entry_cont c₂ c₂))
    rw [integral_finsetSum _ fun a₁ _ =>
      (continuous_finsetSum _ fun a₂ _ => continuous_finsetSum _ fun c₁ _ =>
        continuous_finsetSum _ fun c₂ _ => hci a₁ a₂ c₁ c₂).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    have hstep (a₁ : Fin 3) :
        (∫ W : G3, ∑ a₂ : Fin 3, ∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
          su3Mat W a₁ a₁ * su3Mat W a₂ a₂ * conj (su3Mat W c₁ c₁) * conj (su3Mat W c₂ c₂) ∂su3Haar) =
        ∑ a₂ : Fin 3, ∑ c₁ : Fin 3, ∑ c₂ : Fin 3,
          ((1 / 8 : ℂ) * ((if a₁ = c₁ ∧ a₂ = c₂ ∧ a₁ = c₁ ∧ a₂ = c₂ then 1 else 0) +
                          (if a₁ = c₂ ∧ a₂ = c₁ ∧ a₁ = c₂ ∧ a₂ = c₁ then 1 else 0)) -
           (1 / 24 : ℂ) * ((if a₁ = c₁ ∧ a₂ = c₂ ∧ a₁ = c₂ ∧ a₂ = c₁ then 1 else 0) +
                           (if a₁ = c₂ ∧ a₂ = c₁ ∧ a₁ = c₁ ∧ a₂ = c₂ then 1 else 0))) := by
      rw [integral_finsetSum _ fun a₂ _ =>
        (continuous_finsetSum _ fun c₁ _ => continuous_finsetSum _ fun c₂ _ =>
          hci a₁ a₂ c₁ c₂).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [integral_finsetSum _ fun c₁ _ =>
        (continuous_finsetSum _ fun c₂ _ => hci a₁ a₂ c₁ c₂).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [integral_finsetSum _ fun c₂ _ =>
        (hci a₁ a₂ c₁ c₂).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
      refine Finset.sum_congr rfl fun c₂ _ => su3_haar_entry_two_two a₁ a₁ a₂ a₂ c₁ c₁ c₂ c₂
    simp_rw [hstep]
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    norm_num
  have htr4 : (∫ W : G3, ‖(su3Mat W).trace‖ ^ 4 ∂su3Haar) = 2 := by
    have hre := congrArg Complex.re htr4_c
    have hc4 : Continuous (fun W : G3 => ((‖(su3Mat W).trace‖ ^ 4 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_norm.comp su3_trace_cont).pow 4)
    rw [int_re (cont_int hc4)] at hre
    simpa only [Complex.ofReal_re, Complex.re_ofNat] using hre
  have hexp_sq (W : G3) : (phi8 W) ^ 2 = (‖(su3Mat W).trace‖ ^ 4 - 2 * ‖(su3Mat W).trace‖ ^ 2 + 1) / 64 := by
    unfold phi8; ring
  simp_rw [hexp_sq]
  have hc_tr : Continuous (fun W : G3 => ‖(su3Mat W).trace‖) := continuous_norm.comp su3_trace_cont
  have c4 : Continuous (fun W : G3 => ‖(su3Mat W).trace‖ ^ 4) := hc_tr.pow 4
  have c2 : Continuous (fun W : G3 => 2 * ‖(su3Mat W).trace‖ ^ 2) := continuous_const.mul (hc_tr.pow 2)
  have c42 : Continuous (fun W : G3 => ‖(su3Mat W).trace‖ ^ 4 - 2 * ‖(su3Mat W).trace‖ ^ 2) := c4.sub c2
  rw [integral_div, integral_add (cont_int c42) (integrable_const _),
    integral_sub (cont_int c4) (cont_int c2),
    integral_const_mul, integral_const, htr4, htr2]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
  norm_num

/-- Exact `SU(3)` Haar moments `∫ (phi3 W)^2 dW = 1 / 18`, `∫ phi8 W * phi3 W dW = 0`,
`∫ phi8 W * (phi3 W)^2 dW = 1 / 144`, and `∫ (phi8 W)^2 * phi3 W dW = 0` via `Z₃` center `omegaG`! -/
private lemma phi8_omegaG_mul (W : G3) : phi8 (omegaG * W) = phi8 W := by
  unfold phi8
  have htr : (su3Mat (omegaG * W)).trace = omega * (su3Mat W).trace := by
    change (su3Mat omegaG * su3Mat W).trace = _
    have hom : su3Mat omegaG = omega • (1 : M3) := rfl
    rw [hom, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  rw [htr, norm_mul]
  have hnorm : ‖omega‖ = 1 := by
    unfold omega
    rw [Complex.norm_def, Complex.normSq_apply]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hval : (-(1 / 2 : ℝ)) * (-(1 / 2 : ℝ)) + (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 1 := by
      nlinarith [hsq]
    simp only [hval, Real.sqrt_one]
  rw [hnorm, one_mul]

private lemma trace_omegaG_mul (W : G3) : (su3Mat (omegaG * W)).trace = omega * (su3Mat W).trace := by
  change (su3Mat omegaG * su3Mat W).trace = _
  have hom : su3Mat omegaG = omega • (1 : M3) := rfl
  rw [hom, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

private lemma omega_ne_one : omega ≠ 1 := by
  intro h; have hre := congrArg Complex.re h
  simp [omega] at hre; norm_num at hre

private lemma omega_sq_ne_one : omega ^ 2 ≠ 1 := by
  intro h; have him := congrArg Complex.im h
  simp only [omega, sq, Complex.mul_im, Complex.one_im] at him
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

theorem su3_haar_phi3_sq : (∫ W : G3, (phi3 W) ^ 2 ∂su3Haar) = 1 / 18 := by
  -- (phi3 W)^2 = ((Tr W)^2 + 2 |Tr W|^2 + conj(Tr W)^2) / 36, and ∫ (Tr W)^2 = 0 by Z₃ center!
  have htr2_zero : (∫ W : G3, (su3Mat W).trace ^ 2 ∂su3Haar) = 0 := by
    have h := integral_mul_left_eq_self (μ := su3Haar) (fun W : G3 => (su3Mat W).trace ^ 2) omegaG
    simp_rw [trace_omegaG_mul, mul_pow, integral_const_mul] at h
    have hsub : (omega ^ 2 - 1) * (∫ W : G3, (su3Mat W).trace ^ 2 ∂su3Haar) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr omega_sq_ne_one)
  have htr2_re_zero : (∫ W : G3, ((su3Mat W).trace ^ 2).re ∂su3Haar) = 0 := by
    have hc : Continuous (fun W : G3 => (su3Mat W).trace ^ 2) := su3_trace_cont.pow 2
    have h := congrArg Complex.re htr2_zero
    rw [int_re (cont_int hc)] at h
    simpa using h
  have htr_abs2 : (∫ W : G3, ‖(su3Mat W).trace‖ ^ 2 ∂su3Haar) = 1 := by
    have h0 := phi8_haar_mean_zero (1 : G3)
    simp only [mul_one, phi8] at h0
    have c2 : Continuous (fun W : G3 => ‖(su3Mat W).trace‖ ^ 2) := (continuous_norm.comp su3_trace_cont).pow 2
    rw [integral_div, integral_sub (cont_int c2) (integrable_const _), integral_const] at h0
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one] at h0
    linarith
  have hexp (W : G3) : (phi3 W) ^ 2 = (‖(su3Mat W).trace‖ ^ 2 + ((su3Mat W).trace ^ 2).re) / 18 := by
    change ((su3Mat W).trace.re / 3) ^ 2 = _
    have h1 : ‖(su3Mat W).trace‖ ^ 2 = (su3Mat W).trace.re ^ 2 + (su3Mat W).trace.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h2 : ((su3Mat W).trace ^ 2).re = (su3Mat W).trace.re ^ 2 - (su3Mat W).trace.im ^ 2 := by
      rw [sq, Complex.mul_re]; ring
    rw [h1, h2]; ring
  simp_rw [hexp]
  have cA : Continuous (fun W : G3 => ‖(su3Mat W).trace‖ ^ 2) := (continuous_norm.comp su3_trace_cont).pow 2
  have cB : Continuous (fun W : G3 => ((su3Mat W).trace ^ 2).re) := Complex.continuous_re.comp (su3_trace_cont.pow 2)
  rw [integral_div, integral_add (cont_int cA) (cont_int cB), htr_abs2, htr2_re_zero, add_zero]

theorem su3_haar_phi8_mul_phi3 : (∫ W : G3, phi8 W * phi3 W ∂su3Haar) = 0 := by
  have hc_zero : (∫ W : G3, (phi8 W : ℂ) * (su3Mat W).trace ∂su3Haar) = 0 := by
    have h := integral_mul_left_eq_self (μ := su3Haar)
      (fun W : G3 => (phi8 W : ℂ) * (su3Mat W).trace) omegaG
    simp_rw [phi8_omegaG_mul, trace_omegaG_mul, mul_left_comm (phi8 _ : ℂ) omega, integral_const_mul] at h
    have hsub : (omega - 1) * (∫ W : G3, (phi8 W : ℂ) * (su3Mat W).trace ∂su3Haar) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr omega_ne_one)
  have hc : Continuous (fun W : G3 => (phi8 W : ℂ) * (su3Mat W).trace) :=
    (Complex.continuous_ofReal.comp phi8_continuous).mul su3_trace_cont
  have hre := congrArg Complex.re hc_zero
  rw [int_re (cont_int hc)] at hre
  have hrew : (fun W : G3 => phi8 W * phi3 W) = fun W => (phi8 W * (su3Mat W).trace.re) / 3 := by
    funext W; change phi8 W * ((su3Mat W).trace.re / 3) = _; ring
  rw [hrew, integral_div]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hre
  rw [hre, zero_div]

theorem su3_haar_phi8_sq_mul_phi3 : (∫ W : G3, (phi8 W) ^ 2 * phi3 W ∂su3Haar) = 0 := by
  have hc_zero : (∫ W : G3, ((phi8 W) ^ 2 : ℂ) * (su3Mat W).trace ∂su3Haar) = 0 := by
    have h := integral_mul_left_eq_self (μ := su3Haar)
      (fun W : G3 => ((phi8 W) ^ 2 : ℂ) * (su3Mat W).trace) omegaG
    simp_rw [phi8_omegaG_mul, trace_omegaG_mul, mul_left_comm _ omega, integral_const_mul] at h
    have hsub : (omega - 1) * (∫ W : G3, ((phi8 W) ^ 2 : ℂ) * (su3Mat W).trace ∂su3Haar) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr omega_ne_one)
  have hc : Continuous (fun W : G3 => ((phi8 W) ^ 2 : ℂ) * (su3Mat W).trace) :=
    ((Complex.continuous_ofReal.comp phi8_continuous).pow 2).mul su3_trace_cont
  have hre := congrArg Complex.re hc_zero
  rw [int_re (cont_int hc)] at hre
  have hrew : (fun W : G3 => (phi8 W) ^ 2 * phi3 W) = fun W => ((phi8 W) ^ 2 * (su3Mat W).trace.re) / 3 := by
    funext W; change (phi8 W) ^ 2 * ((su3Mat W).trace.re / 3) = _; ring
  rw [hrew, integral_div]
  have hsimp : (fun W : G3 => (((phi8 W : ℂ) ^ 2 * (su3Mat W).trace).re)) =
      fun W => (phi8 W) ^ 2 * (su3Mat W).trace.re := by
    funext W; rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  simp only [Complex.zero_re] at hre
  rw [hsimp] at hre
  rw [hre, zero_div]

/-- **Exact Cross-Moment `∫ Φ_8 Φ_3² dW = 1 / 144`** (yielding the exact `c_8 = 0` slope `β_8^* = -(2/9) β_3²`!). -/
theorem su3_haar_phi8_mul_phi3_sq : (∫ W : G3, phi8 W * (phi3 W) ^ 2 ∂su3Haar) = 1 / 144 := by
  have hc_zero : (∫ W : G3, (phi8 W : ℂ) * (su3Mat W).trace ^ 2 ∂su3Haar) = 0 := by
    have h := integral_mul_left_eq_self (μ := su3Haar)
      (fun W : G3 => (phi8 W : ℂ) * (su3Mat W).trace ^ 2) omegaG
    simp_rw [phi8_omegaG_mul, trace_omegaG_mul, mul_pow, mul_left_comm (phi8 _ : ℂ) (omega ^ 2),
      integral_const_mul] at h
    have hsub : (omega ^ 2 - 1) * (∫ W : G3, (phi8 W : ℂ) * (su3Mat W).trace ^ 2 ∂su3Haar) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr omega_sq_ne_one)
  have hc : Continuous (fun W : G3 => (phi8 W : ℂ) * (su3Mat W).trace ^ 2) :=
    (Complex.continuous_ofReal.comp phi8_continuous).mul (su3_trace_cont.pow 2)
  have hre_zero : (∫ W : G3, phi8 W * ((su3Mat W).trace ^ 2).re ∂su3Haar) = 0 := by
    have h := congrArg Complex.re hc_zero
    rw [int_re (cont_int hc)] at h
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] using h
  have hexp (W : G3) :
      phi8 W * (phi3 W) ^ 2 =
        (8 * (phi8 W) ^ 2 + phi8 W + phi8 W * ((su3Mat W).trace ^ 2).re) / 18 := by
    have hnorm : ‖(su3Mat W).trace‖ ^ 2 = 8 * phi8 W + 1 := by unfold phi8; ring
    have h1 : (phi3 W) ^ 2 = (‖(su3Mat W).trace‖ ^ 2 + ((su3Mat W).trace ^ 2).re) / 18 := by
      change ((su3Mat W).trace.re / 3) ^ 2 = _
      have ha : ‖(su3Mat W).trace‖ ^ 2 = (su3Mat W).trace.re ^ 2 + (su3Mat W).trace.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hb : ((su3Mat W).trace ^ 2).re = (su3Mat W).trace.re ^ 2 - (su3Mat W).trace.im ^ 2 := by
        rw [sq, Complex.mul_re]; ring
      rw [ha, hb]; ring
    rw [h1, hnorm]; ring
  simp_rw [hexp]
  have hmean8 : ∫ W : G3, phi8 W ∂su3Haar = 0 := by
    simpa using phi8_haar_mean_zero (1 : G3)
  have cA : Continuous (fun W : G3 => 8 * (phi8 W) ^ 2) := continuous_const.mul (phi8_continuous.pow 2)
  have cAB : Continuous (fun W : G3 => 8 * (phi8 W) ^ 2 + phi8 W) := cA.add phi8_continuous
  have cC : Continuous (fun W : G3 => phi8 W * ((su3Mat W).trace ^ 2).re) :=
    phi8_continuous.mul (Complex.continuous_re.comp (su3_trace_cont.pow 2))
  rw [integral_div, integral_add (cont_int cAB) (cont_int cC),
    integral_add (cont_int cA) (cont_int phi8_continuous),
    integral_const_mul, su3_haar_phi8_sq, hmean8, hre_zero]
  norm_num

/-- General 2nd-order Taylor certificate for `c_8 < 0` and `c_3 > 0` in the `(β_3, β_8)` plane! -/
theorem su3_fund_adj_c8_neg_and_c3_pos_taylor {β3 β8 eHi : ℝ}
    (_hR1 : |β3| + |β8| ≤ 1)
    (heHi : Real.exp (|β3| + |β8|) ≤ eHi)
    (hc8_bnd : β8 / 64 + β3 ^ 2 / 288 + β8 ^ 2 / 128 +
      (|β3| + |β8|) ^ 3 * eHi / 48 < 0)
    (hc3_bnd : 0 < β3 / 18 - (|β3| + |β8|) ^ 2 * eHi / 8) :
    c8Coeff (threeOpWeight β3 β8 0) < 0 ∧ 0 < c3Coeff (threeOpWeight β3 β8 0) := by
  let R : ℝ := |β3| + |β8|
  let X : G3 → ℝ := fun W => β3 * phi3 W + β8 * phi8 W
  have hX_cont : Continuous X :=
    (continuous_const.mul phi3_continuous).add (continuous_const.mul phi8_continuous)
  have hphi3_abs (W : G3) : |phi3 W| ≤ 1 := by
    have h := phi3_range W; rw [abs_le]; constructor <;> linarith
  have hphi8_abs (W : G3) : |phi8 W| ≤ 1 := by
    have h := phi8_range W; rw [abs_le]; constructor <;> linarith
  have hX_abs (W : G3) : |X W| ≤ R := by
    calc |β3 * phi3 W + β8 * phi8 W|
        ≤ |β3 * phi3 W| + |β8 * phi8 W| := abs_add_le _ _
      _ = |β3| * |phi3 W| + |β8| * |phi8 W| := by rw [abs_mul, abs_mul]
      _ ≤ |β3| * 1 + |β8| * 1 := add_le_add
            (mul_le_mul_of_nonneg_left (hphi3_abs W) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hphi8_abs W) (abs_nonneg _))
      _ = R := by ring
  -- Cauchy-Schwarz bounds: ∫ |phi8| ≤ 1/8 and ∫ |phi3| ≤ 1/4!
  have habs8_le : (∫ W : G3, |phi8 W| ∂su3Haar) ≤ 1 / 8 := by
    have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := su3Haar)
      (p := 2) (q := 2) (Real.HolderConjugate.two_two)
      (.of_forall fun W => abs_nonneg (phi8 W)) (.of_forall fun _ => zero_le_one)
      (MemLp.of_bound phi8_continuous.abs.aestronglyMeasurable 1 (.of_forall fun W => by
        simpa [Real.norm_eq_abs] using hphi8_abs W))
      (memLp_const (1 : ℝ))
    have hsq : ∫ W : G3, |phi8 W| ^ (2 : ℝ) ∂su3Haar = 1 / 64 := by
      simp_rw [Real.rpow_two, sq_abs]; exact su3_haar_phi8_sq
    simp only [mul_one, Real.one_rpow, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, smul_eq_mul] at hcs
    rw [hsq] at hcs
    have h18 : (1 / 64 : ℝ) ^ (1 / 2 : ℝ) = 1 / 8 := by
      rw [← Real.sqrt_eq_rpow, show (1 / 64 : ℝ) = (1 / 8 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    linarith [hcs, h18]
  have habs3_le : (∫ W : G3, |phi3 W| ∂su3Haar) ≤ 1 / 4 := by
    have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := su3Haar)
      (p := 2) (q := 2) (Real.HolderConjugate.two_two)
      (.of_forall fun W => abs_nonneg (phi3 W)) (.of_forall fun _ => zero_le_one)
      (MemLp.of_bound phi3_continuous.abs.aestronglyMeasurable 1 (.of_forall fun W => by
        simpa [Real.norm_eq_abs] using hphi3_abs W))
      (memLp_const (1 : ℝ))
    have hsq : ∫ W : G3, |phi3 W| ^ (2 : ℝ) ∂su3Haar = 1 / 18 := by
      simp_rw [Real.rpow_two, sq_abs]; exact su3_haar_phi3_sq
    simp only [mul_one, Real.one_rpow, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, smul_eq_mul] at hcs
    rw [hsq] at hcs
    have h14 : (1 / 18 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / 4 := by
      rw [← Real.sqrt_eq_rpow]
      have : (1 / 18 : ℝ) ≤ (1 / 4 : ℝ) ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by norm_num))
    linarith
  -- Elementary Taylor remainders for exp x (|x| ≤ R ≤ 1):
  --   |exp x - (1 + x + x^2/2)| ≤ R^3 * exp R / 6
  --   |exp x - (1 + x)| ≤ R^2 * exp R / 2
  have hrem2 (x : ℝ) (hx : |x| ≤ R) : |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ R ^ 3 * eHi / 6 := by
    -- Use Real.exp_bound'? Even better: exact power series tail bound!
    have hexp_s := Real.exp_eq_exp_ℝ ▸ NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
    have hts : Real.exp x - (1 + x + x ^ 2 / 2) =
        ∑' k : ℕ, x ^ (k + 3) / ((k + 3).factorial : ℝ) := by
      have hsum : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
        refine hexp_s.congr_fun fun n => ?_
        simp [smul_eq_mul, div_eq_inv_mul]
      have hdrop := (hasSum_nat_add_iff' 3).mpr hsum
      have h3 : (∑ i ∈ Finset.range 3, x ^ i / (i.factorial : ℝ)) = 1 + x + x ^ 2 / 2 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      rw [h3] at hdrop
      exact hdrop.tsum_eq.symm
    rw [hts]
    have hdom_sum : Summable (fun k : ℕ => (R ^ 3 / 6) * (R ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial R).mul_left (R ^ 3 / 6)
    have hterm_le (k : ℕ) : |x ^ (k + 3) / ((k + 3).factorial : ℝ)| ≤ (R ^ 3 / 6) * (R ^ k / (k.factorial : ℝ)) := by
      rw [abs_div, abs_pow, Nat.abs_cast]
      have hfact : (6 : ℝ) * (k.factorial : ℝ) ≤ ((k + 3).factorial : ℝ) := by
        have hnat : 6 * k.factorial ≤ (k + 3).factorial := by
          have : (k + 3).factorial = (k + 3) * (k + 2) * (k + 1) * k.factorial := by
            simp [Nat.factorial_succ]; ring
          rw [this]
          have h12 : 6 ≤ (k + 3) * (k + 2) := by nlinarith
          have h6 : 6 ≤ (k + 3) * (k + 2) * (k + 1) :=
            le_trans h12 (Nat.le_mul_of_pos_right _ (by omega))
          exact Nat.mul_le_mul_right _ h6
        exact_mod_cast hnat
      have hpow : |x| ^ (k + 3) ≤ R ^ 3 * R ^ k := by
        calc |x| ^ (k + 3) ≤ R ^ (k + 3) := pow_le_pow_left₀ (abs_nonneg x) hx (k + 3)
          _ = R ^ 3 * R ^ k := by rw [pow_add, mul_comm]
      rw [show (R ^ 3 / 6) * (R ^ k / (k.factorial : ℝ)) = (R ^ 3 * R ^ k) / (6 * (k.factorial : ℝ)) by ring]
      exact div_le_div₀ (by positivity) hpow (by positivity) hfact
    have hnorm_sum : Summable (fun k : ℕ => ‖x ^ (k + 3) / ((k + 3).factorial : ℝ)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by rw [Real.norm_eq_abs]; exact hterm_le k) hdom_sum
    calc |∑' k : ℕ, x ^ (k + 3) / ((k + 3).factorial : ℝ)|
        ≤ ∑' k : ℕ, |x ^ (k + 3) / ((k + 3).factorial : ℝ)| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, (R ^ 3 / 6) * (R ^ k / (k.factorial : ℝ)) :=
            (hnorm_sum.congr fun _ => Real.norm_eq_abs _).tsum_le_tsum hterm_le hdom_sum
      _ = (R ^ 3 / 6) * Real.exp R := by
            rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      _ ≤ R ^ 3 * eHi / 6 := by
            have : (R ^ 3 / 6) * Real.exp R ≤ (R ^ 3 / 6) * eHi :=
              mul_le_mul_of_nonneg_left heHi (by positivity)
            linarith
  have hrem1 (x : ℝ) (hx : |x| ≤ R) : |Real.exp x - (1 + x)| ≤ R ^ 2 * eHi / 2 := by
    have hexp_s := Real.exp_eq_exp_ℝ ▸ NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
    have hts : Real.exp x - (1 + x) = ∑' k : ℕ, x ^ (k + 2) / ((k + 2).factorial : ℝ) := by
      have hsum : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
        refine hexp_s.congr_fun fun n => ?_
        simp [smul_eq_mul, div_eq_inv_mul]
      have hdrop := (hasSum_nat_add_iff' 2).mpr hsum
      have h2 : (∑ i ∈ Finset.range 2, x ^ i / (i.factorial : ℝ)) = 1 + x := by
        simp [Finset.sum_range_succ, Nat.factorial]
      rw [h2] at hdrop
      exact hdrop.tsum_eq.symm
    rw [hts]
    have hdom_sum : Summable (fun k : ℕ => (R ^ 2 / 2) * (R ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial R).mul_left (R ^ 2 / 2)
    have hterm_le (k : ℕ) : |x ^ (k + 2) / ((k + 2).factorial : ℝ)| ≤ (R ^ 2 / 2) * (R ^ k / (k.factorial : ℝ)) := by
      rw [abs_div, abs_pow, Nat.abs_cast]
      have hfact : (2 : ℝ) * (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
        have hnat : 2 * k.factorial ≤ (k + 2).factorial := by
          have : (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
            simp [Nat.factorial_succ]; ring
          rw [this]
          have h2 : 2 ≤ (k + 2) * (k + 1) := by nlinarith
          exact Nat.mul_le_mul_right _ h2
        exact_mod_cast hnat
      have hpow : |x| ^ (k + 2) ≤ R ^ 2 * R ^ k := by
        calc |x| ^ (k + 2) ≤ R ^ (k + 2) := pow_le_pow_left₀ (abs_nonneg x) hx (k + 2)
          _ = R ^ 2 * R ^ k := by rw [pow_add, mul_comm]
      rw [show (R ^ 2 / 2) * (R ^ k / (k.factorial : ℝ)) = (R ^ 2 * R ^ k) / (2 * (k.factorial : ℝ)) by ring]
      exact div_le_div₀ (by positivity) hpow (by positivity) hfact
    have hnorm_sum : Summable (fun k : ℕ => ‖x ^ (k + 2) / ((k + 2).factorial : ℝ)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by rw [Real.norm_eq_abs]; exact hterm_le k) hdom_sum
    calc |∑' k : ℕ, x ^ (k + 2) / ((k + 2).factorial : ℝ)|
        ≤ ∑' k : ℕ, |x ^ (k + 2) / ((k + 2).factorial : ℝ)| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, (R ^ 2 / 2) * (R ^ k / (k.factorial : ℝ)) :=
            (hnorm_sum.congr fun _ => Real.norm_eq_abs _).tsum_le_tsum hterm_le hdom_sum
      _ = (R ^ 2 / 2) * Real.exp R := by
            rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      _ ≤ R ^ 2 * eHi / 2 := by
            have : (R ^ 2 / 2) * Real.exp R ≤ (R ^ 2 / 2) * eHi :=
              mul_le_mul_of_nonneg_left heHi (by positivity)
            linarith
  -- Part A: Bound c8Coeff < 0
  have hc8 : c8Coeff (threeOpWeight β3 β8 0) < 0 := by
    have h8 : c8Coeff (threeOpWeight β3 β8 0) = 8 * ∫ W : G3, Real.exp (X W) * phi8 W ∂su3Haar := by
      unfold c8Coeff threeOpWeight X
      simp only [zero_mul, add_zero, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun W => by ring)
    rw [h8]
    suffices hlt : ∫ W : G3, Real.exp (X W) * phi8 W ∂su3Haar < 0 by linarith
    have hpt (W : G3) :
        Real.exp (X W) * phi8 W ≤
          (1 + X W + (X W) ^ 2 / 2) * phi8 W + |phi8 W| * (R ^ 3 * eHi / 6) := by
      have h := (abs_le.mp (hrem2 (X W) (hX_abs W)))
      have hmul : (Real.exp (X W) - (1 + X W + (X W) ^ 2 / 2)) * phi8 W ≤
          |phi8 W| * (R ^ 3 * eHi / 6) := by
        calc _ ≤ |(Real.exp (X W) - (1 + X W + (X W) ^ 2 / 2)) * phi8 W| := le_abs_self _
          _ = |Real.exp (X W) - (1 + X W + (X W) ^ 2 / 2)| * |phi8 W| := abs_mul _ _
          _ ≤ (R ^ 3 * eHi / 6) * |phi8 W| :=
                mul_le_mul_of_nonneg_right (hrem2 (X W) (hX_abs W)) (abs_nonneg _)
          _ = |phi8 W| * (R ^ 3 * eHi / 6) := mul_comm _ _
      linarith
    have hcube_le (W : G3) : (phi8 W) ^ 3 ≤ (phi8 W) ^ 2 := by
      have hle1 : phi8 W ≤ 1 := (phi8_range W).2
      have hsq_nn : 0 ≤ (phi8 W) ^ 2 := sq_nonneg _
      nlinarith
    have hpt2 (W : G3) :
        Real.exp (X W) * phi8 W ≤
          phi8 W + β3 * (phi8 W * phi3 W) + β8 * (phi8 W) ^ 2 +
          (β3 ^ 2 / 2) * (phi8 W * (phi3 W) ^ 2) + (β3 * β8) * ((phi8 W) ^ 2 * phi3 W) +
          (β8 ^ 2 / 2) * (phi8 W) ^ 2 + |phi8 W| * (R ^ 3 * eHi / 6) := by
      have h1 := hpt W
      have hexp : (1 + X W + (X W) ^ 2 / 2) * phi8 W =
          phi8 W + β3 * (phi8 W * phi3 W) + β8 * (phi8 W) ^ 2 +
          (β3 ^ 2 / 2) * (phi8 W * (phi3 W) ^ 2) + (β3 * β8) * ((phi8 W) ^ 2 * phi3 W) +
          (β8 ^ 2 / 2) * (phi8 W) ^ 3 := by dsimp [X]; ring
      have hc := mul_le_mul_of_nonneg_left (hcube_le W) (show 0 ≤ β8 ^ 2 / 2 by positivity)
      linarith
    have hint_le : (∫ W : G3, Real.exp (X W) * phi8 W ∂su3Haar) ≤
        β8 / 64 + β3 ^ 2 / 288 + β8 ^ 2 / 128 + R ^ 3 * eHi / 48 := by
      have c1 : Continuous (fun W : G3 => Real.exp (X W) * phi8 W) :=
        (Real.continuous_exp.comp hX_cont).mul phi8_continuous
      have c_p8 : Continuous phi8 := phi8_continuous
      have c_p8p3 : Continuous (fun W => phi8 W * phi3 W) := phi8_continuous.mul phi3_continuous
      have c_p8sq : Continuous (fun W => (phi8 W) ^ 2) := phi8_continuous.pow 2
      have c_p8p3sq : Continuous (fun W => phi8 W * (phi3 W) ^ 2) := phi8_continuous.mul (phi3_continuous.pow 2)
      have c_p8sqp3 : Continuous (fun W => (phi8 W) ^ 2 * phi3 W) := (phi8_continuous.pow 2).mul phi3_continuous
      have c_abs : Continuous (fun W => |phi8 W| * (R ^ 3 * eHi / 6)) := phi8_continuous.abs.mul continuous_const
      have c_rhs : Continuous (fun W : G3 =>
          phi8 W + β3 * (phi8 W * phi3 W) + β8 * (phi8 W) ^ 2 +
          (β3 ^ 2 / 2) * (phi8 W * (phi3 W) ^ 2) + (β3 * β8) * ((phi8 W) ^ 2 * phi3 W) +
          (β8 ^ 2 / 2) * (phi8 W) ^ 2 + |phi8 W| * (R ^ 3 * eHi / 6)) :=
        (((((c_p8.add (continuous_const.mul c_p8p3)).add (continuous_const.mul c_p8sq)).add
          (continuous_const.mul c_p8p3sq)).add (continuous_const.mul c_p8sqp3)).add
          (continuous_const.mul c_p8sq)).add c_abs
      have hmono := integral_mono (μ := su3Haar) (cont_int c1) (cont_int c_rhs) hpt2
      have hi_add {f g : G3 → ℝ} (hf : Continuous f) (hg : Continuous g) :
          (∫ W, (f W + g W) ∂su3Haar) = (∫ W, f W ∂su3Haar) + (∫ W, g W ∂su3Haar) :=
        integral_add (cont_int hf) (cont_int hg)
      have hmean8 : ∫ W : G3, phi8 W ∂su3Haar = 0 := by simpa using phi8_haar_mean_zero (1 : G3)
      have hrhs_eval :
          (∫ W : G3, (phi8 W + β3 * (phi8 W * phi3 W) + β8 * (phi8 W) ^ 2 +
            (β3 ^ 2 / 2) * (phi8 W * (phi3 W) ^ 2) + (β3 * β8) * ((phi8 W) ^ 2 * phi3 W) +
            (β8 ^ 2 / 2) * (phi8 W) ^ 2 + |phi8 W| * (R ^ 3 * eHi / 6)) ∂su3Haar) =
          β8 / 64 + β3 ^ 2 / 288 + β8 ^ 2 / 128 +
            (∫ W : G3, |phi8 W| ∂su3Haar) * (R ^ 3 * eHi / 6) := by
        have cm1 : Continuous (fun W : G3 => β3 * (phi8 W * phi3 W)) := continuous_const.mul c_p8p3
        have cm2 : Continuous (fun W : G3 => β8 * (phi8 W) ^ 2) := continuous_const.mul c_p8sq
        have cm3 : Continuous (fun W : G3 => (β3 ^ 2 / 2) * (phi8 W * (phi3 W) ^ 2)) := continuous_const.mul c_p8p3sq
        have cm4 : Continuous (fun W : G3 => (β3 * β8) * ((phi8 W) ^ 2 * phi3 W)) := continuous_const.mul c_p8sqp3
        have cm5 : Continuous (fun W : G3 => (β8 ^ 2 / 2) * (phi8 W) ^ 2) := continuous_const.mul c_p8sq
        have s1 : Continuous (fun W : G3 => phi8 W + β3 * (phi8 W * phi3 W)) := c_p8.add cm1
        have s2 : Continuous (fun W : G3 => phi8 W + β3 * (phi8 W * phi3 W) + β8 * (phi8 W) ^ 2) := s1.add cm2
        have s3 : Continuous (fun W : G3 => phi8 W + β3 * (phi8 W * phi3 W) + β8 * (phi8 W) ^ 2 +
            (β3 ^ 2 / 2) * (phi8 W * (phi3 W) ^ 2)) := s2.add cm3
        have s4 : Continuous (fun W : G3 => phi8 W + β3 * (phi8 W * phi3 W) + β8 * (phi8 W) ^ 2 +
            (β3 ^ 2 / 2) * (phi8 W * (phi3 W) ^ 2) + (β3 * β8) * ((phi8 W) ^ 2 * phi3 W)) := s3.add cm4
        have s5 : Continuous (fun W : G3 => phi8 W + β3 * (phi8 W * phi3 W) + β8 * (phi8 W) ^ 2 +
            (β3 ^ 2 / 2) * (phi8 W * (phi3 W) ^ 2) + (β3 * β8) * ((phi8 W) ^ 2 * phi3 W) +
            (β8 ^ 2 / 2) * (phi8 W) ^ 2) := s4.add cm5
        rw [hi_add s5 c_abs, hi_add s4 cm5, hi_add s3 cm4, hi_add s2 cm3, hi_add s1 cm2, hi_add c_p8 cm1,
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
            integral_const_mul, integral_mul_const,
            hmean8, su3_haar_phi8_mul_phi3, su3_haar_phi8_sq, su3_haar_phi8_mul_phi3_sq,
            su3_haar_phi8_sq_mul_phi3]
        ring
      have hrem_nn : 0 ≤ R ^ 3 * eHi / 6 := by
        have : 0 ≤ eHi := le_trans (Real.exp_pos _).le heHi
        positivity
      have hcs_mul : (∫ W : G3, |phi8 W| ∂su3Haar) * (R ^ 3 * eHi / 6) ≤ R ^ 3 * eHi / 48 := by
        have := mul_le_mul_of_nonneg_right habs8_le hrem_nn
        linarith
      linarith [hmono, hrhs_eval, hcs_mul]
    linarith [hint_le, hc8_bnd]
  -- Part B: Bound c3Coeff > 0
  have hc3 : 0 < c3Coeff (threeOpWeight β3 β8 0) := by
    have h3 : c3Coeff (threeOpWeight β3 β8 0) = 3 * ∫ W : G3, Real.exp (X W) * phi3 W ∂su3Haar := by
      unfold c3Coeff threeOpWeight X
      simp only [zero_mul, add_zero, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun W => by ring)
    rw [h3]
    suffices hpos : 0 < ∫ W : G3, Real.exp (X W) * phi3 W ∂su3Haar by linarith
    have hpt (W : G3) :
        phi3 W + β3 * (phi3 W) ^ 2 + β8 * (phi8 W * phi3 W) - |phi3 W| * (R ^ 2 * eHi / 2) ≤
          Real.exp (X W) * phi3 W := by
      have hmul : (Real.exp (X W) - (1 + X W)) * phi3 W ≥ -(|phi3 W| * (R ^ 2 * eHi / 2)) := by
        have habs : |(Real.exp (X W) - (1 + X W)) * phi3 W| ≤ |phi3 W| * (R ^ 2 * eHi / 2) := by
          rw [abs_mul, mul_comm |phi3 W|]
          exact mul_le_mul_of_nonneg_right (hrem1 (X W) (hX_abs W)) (abs_nonneg _)
        linarith [(abs_le.mp habs).1]
      have hexp : (1 + X W) * phi3 W = phi3 W + β3 * (phi3 W) ^ 2 + β8 * (phi8 W * phi3 W) := by
        dsimp [X]; ring
      linarith
    have c1 : Continuous (fun W : G3 => Real.exp (X W) * phi3 W) :=
      (Real.continuous_exp.comp hX_cont).mul phi3_continuous
    have c_p3 : Continuous phi3 := phi3_continuous
    have c_p3sq : Continuous (fun W => (phi3 W) ^ 2) := phi3_continuous.pow 2
    have c_p8p3 : Continuous (fun W => phi8 W * phi3 W) := phi8_continuous.mul phi3_continuous
    have c_abs : Continuous (fun W => |phi3 W| * (R ^ 2 * eHi / 2)) := phi3_continuous.abs.mul continuous_const
    have c_lhs : Continuous (fun W : G3 =>
        phi3 W + β3 * (phi3 W) ^ 2 + β8 * (phi8 W * phi3 W) - |phi3 W| * (R ^ 2 * eHi / 2)) :=
      ((c_p3.add (continuous_const.mul c_p3sq)).add (continuous_const.mul c_p8p3)).sub c_abs
    have hmono := integral_mono (μ := su3Haar) (cont_int c_lhs) (cont_int c1) hpt
    have hmean3 : ∫ W : G3, phi3 W ∂su3Haar = 0 := by simpa using phi3_haar_mean_zero (1 : G3)
    have hlhs_eval :
        (∫ W : G3, (phi3 W + β3 * (phi3 W) ^ 2 + β8 * (phi8 W * phi3 W) -
          |phi3 W| * (R ^ 2 * eHi / 2)) ∂su3Haar) =
        β3 / 18 - (∫ W : G3, |phi3 W| ∂su3Haar) * (R ^ 2 * eHi / 2) := by
      have cm1 : Continuous (fun W : G3 => β3 * (phi3 W) ^ 2) := continuous_const.mul c_p3sq
      have cm2 : Continuous (fun W : G3 => β8 * (phi8 W * phi3 W)) := continuous_const.mul c_p8p3
      have s1 : Continuous (fun W : G3 => phi3 W + β3 * (phi3 W) ^ 2) := c_p3.add cm1
      have s2 : Continuous (fun W : G3 => phi3 W + β3 * (phi3 W) ^ 2 + β8 * (phi8 W * phi3 W)) := s1.add cm2
      rw [integral_sub (cont_int s2) (cont_int c_abs),
        integral_add (cont_int s1) (cont_int cm2),
        integral_add (cont_int c_p3) (cont_int cm1),
        integral_const_mul, integral_const_mul, integral_mul_const,
        hmean3, su3_haar_phi3_sq, su3_haar_phi8_mul_phi3]
      ring
    have hrem_nn : 0 ≤ R ^ 2 * eHi / 2 := by
      have : 0 ≤ eHi := le_trans (Real.exp_pos _).le heHi
      positivity
    have hcs_mul : (∫ W : G3, |phi3 W| ∂su3Haar) * (R ^ 2 * eHi / 2) ≤ R ^ 2 * eHi / 8 := by
      have := mul_le_mul_of_nonneg_right habs3_le hrem_nn
      linarith
    linarith [hmono, hlhs_eval, hcs_mul, hc3_bnd]
  exact ⟨hc8, hc3⟩

/-- **EXPLICIT PHYSICAL NEGATIVE-EIGENVALUE WITNESS AT WAVE 7 OPEN BALL 2 `(0.12, -0.008)` (`∀ L ≥ 2`):**
At `(β_3, β_8, β_6) = (3/25, -8/1000, 0)` (where Wave 7 proved Dobrushin exponential clustering
AND `su3_threeOp_twoStep_posSemidef_all_real` proves `K² ≥ 0`), the 7-edge gauge-invariant state
`adjBridgePhys L (3/25) (-8/1000) 0 ∈ physicalSlices L` has a STRICTLY NEGATIVE 4D transfer
quadratic form for EVERY spatial size `L ≥ 2`! -/
theorem su3_fund_adj_physical_transfer_neg_at_012_neg008 {L : ℕ+} (hL : 1 < L.val) :
    pairing (sliceLaw L) (adjBridgePhys L (3 / 25) (-(8 / 1000)) 0)
      (wilsonOperator3Op L (3 / 25) (-(8 / 1000)) 0 1
        (adjBridgePhys L (3 / 25) (-(8 / 1000)) 0)) < 0 := by
  have heHi : Real.exp (|(3 / 25 : ℝ)| + |(-(8 / 1000 : ℝ))|) ≤ 114 / 100 := by
    have hR : |(3 / 25 : ℝ)| + |(-(8 / 1000 : ℝ))| = 128 / 1000 := by norm_num
    rw [hR]
    have h1 := Real.exp_bound (x := (128 / 1000 : ℝ)) (n := 4)
      (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, zero_add] at h1
    have hab := (abs_le.mp h1).2
    norm_num at hab ⊢; linarith
  have ⟨hc8, hc3⟩ := su3_fund_adj_c8_neg_and_c3_pos_taylor
    (β3 := 3 / 25) (β8 := -(8 / 1000)) (eHi := 114 / 100)
    (by norm_num) heHi (by norm_num) (by norm_num)
  exact su3_threeOp_physical_transfer_neg_of_c8_neg hL _ _ 0 hc3.ne' hc8

/-- **EXPLICIT PHYSICAL NEGATIVE-EIGENVALUE WITNESS AT TRACK 3 `k = 3` BYPASS `(0.1676, -0.036)` (`∀ L ≥ 2`):**
At Track 3's measured `k = 3` blocked negative-adjoint bypass point `(β_3, β_8, β_6) = (1676/10000, -36/1000, 0)`,
the 7-edge gauge-invariant physical slice state has a STRICTLY NEGATIVE 4D transfer quadratic form
for EVERY spatial size `L ≥ 2`! -/
theorem su3_fund_adj_physical_transfer_neg_at_k3_bypass {L : ℕ+} (hL : 1 < L.val) :
    pairing (sliceLaw L) (adjBridgePhys L (1676 / 10000) (-(36 / 1000)) 0)
      (wilsonOperator3Op L (1676 / 10000) (-(36 / 1000)) 0 1
        (adjBridgePhys L (1676 / 10000) (-(36 / 1000)) 0)) < 0 := by
  have heHi : Real.exp (|(1676 / 10000 : ℝ)| + |(-(36 / 1000 : ℝ))|) ≤ 123 / 100 := by
    have hR : |(1676 / 10000 : ℝ)| + |(-(36 / 1000 : ℝ))| = 2036 / 10000 := by norm_num
    rw [hR]
    have h1 := Real.exp_bound (x := (2036 / 10000 : ℝ)) (n := 4)
      (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one, zero_add] at h1
    have hab := (abs_le.mp h1).2
    norm_num at hab ⊢; linarith
  have ⟨hc8, hc3⟩ := su3_fund_adj_c8_neg_and_c3_pos_taylor
    (β3 := 1676 / 10000) (β8 := -(36 / 1000)) (eHi := 123 / 100)
    (by norm_num) heHi (by norm_num) (by norm_num)
  exact su3_threeOp_physical_transfer_neg_of_c8_neg hL _ _ 0 hc3.ne' hc8

/-! ## 5. Broken-Model Negative Controls -/

/-- **Negative Control 1 (Positive Mirror `(0.12, +0.008, +0.006)` Restores Strict Positivity):**
Flipping ONLY the sign of `β_8` from `-0.008` to `+0.008` (with `β_6 = +0.006`) makes the
EXACT SAME 7-edge physical slice state `adjBridgePhys` have a STRICTLY POSITIVE 4D transfer
quadratic form for ALL `L ≥ 2` (and enters the unconditional 3-op mass-gap regime)! -/
theorem neg_ctrl_pos_mirror_012_008_006_strictly_pos {L : ℕ+} :
    0 < pairing (sliceLaw L) (adjBridgePhys L (3 / 25) (8 / 1000) (6 / 1000))
      (wilsonOperator3Op L (3 / 25) (8 / 1000) (6 / 1000) 1
        (adjBridgePhys L (3 / 25) (8 / 1000) (6 / 1000))) := by
  apply su3_threeOp_quadratic_pos (by norm_num) (by norm_num) (by norm_num)
    _ (adjBridgePhys_physical L _ _ _)
  intro hz
  have h1 := DFunLike.congr_fun hz (fun _ => (1 : G3))
  change Real.exp (spatial3Op (3 / 25) (8 / 1000) (6 / 1000) (fun _ => 1) / 2) *
      adjBridgeObs L (fun _ => 1) = 0 at h1
  rw [adjBridgeObs_at_one] at h1
  exact mul_ne_zero (Real.exp_ne_zero _) (by norm_num) h1

/-- **Negative Control 2 (`b ≥ 0` Escapes the `cos(2θ)` No-Go Theorem):**
When `a ≥ 0` and `b ≥ 0`, `exp(a cos θ + b cos(2θ))` IS finite-sum positive-definite on `(ℝ, +)`
(restricting `threeOpWeight` at `β_3 = 0, β_8 = 0, β_6 = 3 * b ≥ 0` to `diagRot θ`), confirming
that `b < 0` in `not_posDef_exp_cos_cos2` is razor-sharp! -/
theorem neg_ctrl_cos2_pos_b_is_posDef {b : ℝ} (hb : 0 ≤ b) :
    ∀ (n : ℕ) (x : Fin n → ℝ) (c : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j *
        Real.exp (b * Real.cos (x i - x j) + b * Real.cos (2 * (x i - x j))) := by
  have hpd := (threeOpWeight_posDef_of_nonneg (β3 := 0) (β8 := 0) (β6 := 3 * b)
    le_rfl le_rfl (by linarith)).1
  intro n x c
  have h := hpd n (fun i => diagRot (x i)) c
  have hC : 0 < Real.exp ((0 : ℝ) / 3 + 0 / 4 + 3 * b / 3) := Real.exp_pos _
  have hrew : (∑ i : Fin n, ∑ j : Fin n, c i * c j *
      threeOpWeight 0 0 (3 * b) (diagRot (x i) * (diagRot (x j))⁻¹)) =
      Real.exp ((0 : ℝ) / 3 + 0 / 4 + 3 * b / 3) *
        ∑ i : Fin n, ∑ j : Fin n, c i * c j *
          Real.exp (b * Real.cos (x i - x j) + b * Real.cos (2 * (x i - x j))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diagRot_mul_inv, threeOpWeight_diagRot]
    have harg : ((2 / 3 : ℝ) * 0 + (1 / 2 : ℝ) * 0 + (1 / 3 : ℝ) * (3 * b)) * Real.cos (x i - x j) +
        ((3 * 0 + 4 * (3 * b)) / 12) * Real.cos (2 * (x i - x j)) =
        b * Real.cos (x i - x j) + b * Real.cos (2 * (x i - x j)) := by ring
    rw [harg]; ring
  rw [hrew] at h
  exact nonneg_of_mul_nonneg_right h hC

/-- **Negative Control 3 (Single 4-Edge Adjoint Plaquette Misses `c_8 < 0`):**
Even when `c_8(F) < 0` and `c_1(F) > 0`, the 4-edge adjoint plaquette eigenvalue factor
`(c_1)^m * (c_8 / 8)^4` is ALWAYS nonnegative (`≥ 0`), confirming why an odd-adjoint 7-edge
bridge (`(c_3 / 3)^6 * (c_8 / 8)`) is structurally required to witness the negative eigenvalue! -/
theorem neg_ctrl_single_adj_plaquette_even_power_nonneg (β3 β8 β6 : ℝ) (m : ℕ) :
    0 ≤ (c1Coeff (threeOpWeight β3 β8 β6)) ^ m * (c8Coeff (threeOpWeight β3 β8 β6) / 8) ^ 4 := by
  have hc1 : 0 ≤ c1Coeff (threeOpWeight β3 β8 β6) :=
    integral_nonneg fun W => (threeOpWeight_pos β3 β8 β6 W).le
  have h4 : 0 ≤ (c8Coeff (threeOpWeight β3 β8 β6) / 8) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _
  exact mul_nonneg (pow_nonneg hc1 m) h4

#print axioms isIntegralPosDef_imp_isPosDef
#print axioms threeOpWeight_posDef_of_nonneg
#print axioms not_posDef_exp_cos_cos2
#print axioms su3_threeOp_not_posDef_of_three_b8_add_four_b6_neg
#print axioms su3_fund_adj_not_posDef_of_neg_b8
#print axioms su3_fund_adj_posDef_iff
#print axioms su3_track3_bypass_points_not_posDef
#print axioms su3_class_conv_fund
#print axioms su3_class_conv_adj
#print axioms adjBridgeObs_physical
#print axioms adjBridge_temporal_eigen
#print axioms su3_threeOp_physical_transfer_neg_of_c8_neg
#print axioms su3_pure_neg_adj_c8_neg
#print axioms su3_haar_phi8_sq
#print axioms su3_haar_phi3_sq
#print axioms su3_haar_phi8_mul_phi3_sq
#print axioms su3_fund_adj_c8_neg_and_c3_pos_taylor
#print axioms su3_fund_adj_physical_transfer_neg_at_012_neg008
#print axioms su3_fund_adj_physical_transfer_neg_at_k3_bypass
#print axioms neg_ctrl_pos_mirror_012_008_006_strictly_pos
#print axioms neg_ctrl_cos2_pos_b_is_posDef
#print axioms neg_ctrl_single_adj_plaquette_even_power_nonneg

end
end YangMills.SU3AdjointRP
