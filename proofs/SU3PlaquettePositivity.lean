-- SPDX-License-Identifier: Apache-2.0
import SU3PlaquetteTransfer
import PlaquettePositiveKernel

/-! # Strict Positivity of the 4D SU(3) Wilson Transfer Quadratic Form

Proves strict positivity of the 4D `SU(3)` Wilson transfer form for ALL `β > 0`
and ALL spatial sizes `L ≥ 1` on every nonzero gauge-invariant slice observable,
using the 18 real matrix-entry coordinates `(Re U_{ab}, Im U_{ab})` plugged into
`PlaquetteTransfer.exp_gram_pos`.
-/

set_option autoImplicit false

namespace YangMills.SU3Transfer

open MeasureTheory YangMills.FundamentalSU3 YangMills.PlaquetteTransfer
open scoped Topology BigOperators ComplexConjugate

noncomputable section

variable {L : ℕ+}

/-- Index for the 18 real coordinates `(Re U_{ab}, Im U_{ab})` of a 3×3 complex matrix. -/
abbrev EntryCoord := Fin 3 × Fin 3 × Bool

/-- The 18 real matrix-entry coordinates of `u ∈ SU(3)`. -/
def coord (u : G3) (idx : EntryCoord) : ℝ :=
  if idx.2.2 then (u.val.val idx.1 idx.2.1).im else (u.val.val idx.1 idx.2.1).re

theorem coord_cont (idx : EntryCoord) : Continuous (fun u : G3 => coord u idx) := by
  have hm : Continuous (fun u : G3 => (u.val.val : M3)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hc : Continuous (fun u : G3 => u.val.val idx.1 idx.2.1) :=
    (continuous_apply idx.2.1).comp ((continuous_apply idx.1).comp hm)
  unfold coord
  cases idx.2.2
  · exact Complex.continuous_re.comp hc
  · exact Complex.continuous_im.comp hc

/-- Exact Gram decomposition of the `SU(3)` normalized fundamental trace over the 18 real entries:
`(1/3) Re Tr(U V†) = (1/3) ∑_{a,b} (Re U_{ab} Re V_{ab} + Im U_{ab} Im V_{ab})`. -/
theorem trace_inner (u v : G3) :
    normalizedTrace (u * v⁻¹) = (1 / 3 : ℝ) * ∑ idx : EntryCoord, coord u idx * coord v idx := by
  unfold normalizedTrace
  let A : M3 := u.val.val
  let B : M3 := v.val.val
  have hmul : (u * v⁻¹).val.val = A * star B := rfl
  rw [hmul, one_div_mul_eq_div]
  congr 1
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, coord, ↓reduceIte, Bool.false_eq_true]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (A i j).re * (B i j).re + (A i j).im * (B i j).im =
    (A i j).im * (B i j).im + (A i j).re * (B i j).re
  ring

abbrev Feature (L : ℕ+) := (Space L × Fin 3) × EntryCoord

def features (j : Feature L) : V (Slice L) :=
  ⟨fun U => coord (U j.1) j.2, (coord_cont j.2).comp (continuous_apply j.1)⟩

/-- The 18 matrix-entry coordinates per link trivially separate all distinct `SU(3)` slices. -/
theorem features_separate (U W : Slice L) (hne : U ≠ W) :
    ∃ j : Feature L, features j U ≠ features j W := by
  by_contra! h
  apply hne
  funext e
  apply Subtype.ext
  apply Subtype.ext
  ext a b
  exact Complex.ext (h (e, (a, b, false))) (h (e, (a, b, true)))

private theorem temporal_gram (U W : Slice L) (h : Vertical L) :
    temporal U W h = (Fintype.card (Space L × Fin 3) : ℝ) -
      (1 / 3 : ℝ) * ∑ j : Feature L, features j U * features j (changeGauge h W) := by
  have he (x : Space L) (i : Fin 3) :
      U (x, i) * h (shift x i) * (W (x, i))⁻¹ * (h x)⁻¹ = U (x, i) * (changeGauge h W (x, i))⁻¹ := by
    simp only [changeGauge]; group
  simp only [temporal, he, trace_inner, Finset.sum_sub_distrib, Fintype.sum_prod_type,
    features, ContinuousMap.coe_mk, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum]
  simp [Fintype.card_prod]

def amplitude (β : ℝ) : V (Slice L) :=
  ⟨fun U => Real.exp (-β * (spatial U + Fintype.card (Space L × Fin 3)) / 2), by
    have hs : Continuous (spatial (L := L)) := by
      unfold spatial
      apply continuous_finsetSum
      intro x _
      apply Continuous.add
      · apply Continuous.add <;> exact continuous_const.sub (face_continuous _ _ _)
      · exact continuous_const.sub (face_continuous _ _ _)
    fun_prop⟩

private def freeBond (β : ℝ) (U W : Slice L) :=
  amplitude β U * amplitude β W *
    Real.exp ((β / 3) * ∑ j : Feature L, features j U * features j W)

private theorem free_cont (β : ℝ) :
    Continuous (fun p : Slice L × Slice L => freeBond β p.1 p.2) := by
  unfold freeBond
  fun_prop

private theorem bond_eq_free (β : ℝ) (U W : Slice L) (h : Vertical L) :
    bond β U W h = freeBond β U (changeGauge h W) := by
  have hs : spatial (changeGauge h W) = spatial W := by simp [spatial, face_gauge]
  simp only [bond, freeBond, amplitude, ContinuousMap.coe_mk, hs, temporal_gram,
    ← Real.exp_add]
  congr 1
  ring

private theorem gauge_preserves_prior (g : Vertical L) :
    MeasurePreserving (changeGauge g) (sliceLaw L) (sliceLaw L) := by
  refine measurePreserving_pi (fun _ : Space L × Fin 3 => su3Haar)
    (fun _ => su3Haar) (f := fun e u => g e.1 * u * (g (shift e.1 e.2))⁻¹) ?_
  intro e
  have right (k : G3) : MeasurePreserving (fun u : G3 => u * k) su3Haar su3Haar :=
    ⟨(continuous_mul_const _).measurable, PhaseFour.gaugeImage_haar_map_mul_right _ _⟩
  exact (right _).comp (measurePreserving_mul_left _ _)

private theorem operator_on_physical (β : ℝ) (f : V (Slice L)) (hf : f ∈ physicalSlices L) (U : Slice L) :
    wilsonOperator L β 1 f U = ∫ W, freeBond β U W * f W ∂sliceLaw L := by
  let ν := Measure.pi (fun _ : Space L => su3Haar)
  change (∫ W, ((∫ h, bond β U W h ∂ν) / 1) * f W ∂sliceLaw L) = _
  simp only [div_one, ← integral_mul_const]
  have hc : Continuous (fun p : Slice L × Vertical L => bond β U p.1 p.2 * f p.1) := by
    have hp : Continuous (fun p : Slice L × Vertical L => ((U, p.1), p.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    exact ((bond_continuous (L := L) β).comp hp).mul (f.continuous.comp continuous_fst)
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  let a := fun W => freeBond β U W * f W
  have ha : Continuous a := ((free_cont (L := L) β).comp (continuous_const.prodMk continuous_id)).mul f.continuous
  have he (h : Vertical L) : (∫ W, bond β U W h * f W ∂sliceLaw L) = ∫ W, a W ∂sliceLaw L := by
    simp_rw [bond_eq_free]
    have mp := gauge_preserves_prior h
    have hm := integral_map mp.measurable.aemeasurable
      (ha.aestronglyMeasurable (μ := (sliceLaw L).map (changeGauge h)))
    rw [mp.map_eq] at hm
    simp only [a, hf h _] at hm
    exact hm.symm
  simp_rw [he]
  simp [a]

private theorem wilson_quadratic (β : ℝ) (f : V (Slice L)) (hf : f ∈ physicalSlices L) :
    let g := amplitude β * f
    pairing (sliceLaw L) f (wilsonOperator L β 1 f) =
      ∫ p : Slice L × Slice L, (g p.1 * g p.2) *
        Real.exp ((β / 3) * ∑ j : Feature L, features j p.1 * features j p.2)
          ∂(sliceLaw L).prod (sliceLaw L) := by
  intro g
  have hcont : Continuous (fun p : Slice L × Slice L =>
      (g p.1 * g p.2) * Real.exp ((β / 3) * ∑ j : Feature L, features j p.1 * features j p.2)) := by
    fun_prop
  rw [integral_prod _ (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  unfold pairing
  simp_rw [operator_on_physical β f hf, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  apply integral_congr_ae
  filter_upwards with W
  simp only [g, freeBond, ContinuousMap.mul_apply]
  ring

/-- The 4D `SU(3)` Wilson transfer form is positive semidefinite on the physical sector
for all `β ≥ 0` and all `L ≥ 1`. -/
theorem su3_wilson_quadratic_nonneg (β : ℝ) (hβ : 0 ≤ β) (f : V (Slice L)) (hf : f ∈ physicalSlices L) :
    0 ≤ pairing (sliceLaw L) f (wilsonOperator L β 1 f) := by
  rw [wilson_quadratic β f hf]
  exact exp_gram_nonneg _ _ _ _ (by linarith)

/-- **Theorem 1B-Pos (Strict Positivity of the 4D `SU(3)` Wilson Transfer Matrix):**
For ALL `β > 0` and ALL `L ≥ 1`, every nonzero gauge-invariant `SU(3)` slice observable
has strictly positive Wilson transfer quadratic form. -/
theorem su3_wilson_quadratic_pos (β : ℝ) (hβ : 0 < β) (f : V (Slice L)) (hf : f ∈ physicalSlices L)
    (hn : f ≠ 0) :
    0 < pairing (sliceLaw L) f (wilsonOperator L β 1 f) := by
  rw [wilson_quadratic β f hf]
  apply exp_gram_pos _ _ features_separate _ _ _ (by linarith)
  intro hz
  apply hn
  ext U
  have he := DFunLike.congr_fun hz U
  exact (mul_eq_zero.mp he).resolve_left (Real.exp_ne_zero _)

theorem word_overlap_bound (β : ℝ) (hβ : 0 < β) (f : V (Slice L)) (hf : f ∈ physicalSlices L)
    (n : ℕ) (w : Fin n → Feature L) :
    (n.factorial : ℝ)⁻¹ * (β / 3) ^ n * (pairing (sliceLaw L) (amplitude β * word features w) f) ^ 2 ≤
      pairing (sliceLaw L) f (wilsonOperator L β 1 f) := by
  let g := amplitude β * f
  have hβ3 : 0 < β / 3 := by linarith
  have hs := exp_gram_series (sliceLaw L) features g (β / 3)
  have h₁ := hs.summable.le_tsum n (fun _ _ => by positivity)
  rw [hs.tsum_eq] at h₁
  rw [wilson_quadratic β f hf]
  apply le_trans _ h₁
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : pairing (sliceLaw L) (amplitude β * word features w) f =
      ∫ x, (g * word features w) x ∂sliceLaw L := by
    unfold pairing
    simp only [g, ContinuousMap.mul_apply]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [he]
  exact Finset.single_le_sum (f := fun i : Fin n → Feature L => (∫ x, (g * word features i) x ∂sliceLaw L) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ w)

/-! ## Broken-Model Negative Control -/

/-- Negative control: at `β = 0`, strict positivity fails — there is a nonzero physical
observable `f ∈ physicalSlices L` with `pairing f (wilsonOperator L 0 1 f) = 0`. -/
theorem neg_ctrl_beta_zero_not_strictly_positive :
    ∃ f : V (Slice L), f ∈ physicalSlices L ∧ f ≠ 0 ∧
      pairing (sliceLaw L) f (wilsonOperator L 0 1 f) = 0 := by
  let m : ℝ := ∫ W, observable L W ∂sliceLaw L
  let f : V (Slice L) := observable L - ContinuousMap.const (Slice L) m
  have hf_phys : f ∈ physicalSlices L :=
    (physicalSlices L).sub_mem observable_physical (fun _ _ => rfl)
  have hf_mean : ∫ W, f W ∂sliceLaw L = 0 := by
    have hi1 : Integrable (fun W => observable L W) (sliceLaw L) :=
      (observable L).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change ∫ W, (observable L W - m) ∂sliceLaw L = 0
    rw [integral_sub hi1 (integrable_const m)]
    simp [m]
  -- Construct two slices with distinct `plaquette01` values (works for ALL `L : ℕ+`, even `L = 1`!)
  let A_mat : M3 := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
  let B_mat : M3 := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
  have hA_u : A_mat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A_mat, Matrix.mul_apply, Fin.sum_univ_three]
  have hB_u : B_mat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [B_mat, Matrix.mul_apply, Fin.sum_univ_three]
  have hA_det : A_mat.det = 1 := by simp [A_mat, Matrix.det_fin_three]
  have hB_det : B_mat.det = 1 := by simp [B_mat, Matrix.det_fin_three]
  let gA : G3 := ⟨⟨A_mat, hA_u⟩, hA_det⟩
  let gB : G3 := ⟨⟨B_mat, hB_u⟩, hB_det⟩
  let U1 : Slice L := fun _ => 1
  let U2 : Slice L := fun e => if e.2 = 0 then gA else if e.2 = 1 then gB else 1
  have hface1 (x : Space L) : face U1 x 0 1 = 1 := by
    simp [face, U1, normalizedTrace_one]
  have hcomm_tr : normalizedTrace (gA * gB * gA⁻¹ * gB⁻¹) = -(1 / 3 : ℝ) := by
    have hstarA : star A_mat = A_mat := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A_mat, Matrix.star_apply]
    have hstarB : star B_mat = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B_mat, Matrix.star_apply]
    change ((A_mat * B_mat * star A_mat * star B_mat).trace.re) / 3 = -(1 / 3 : ℝ)
    rw [hstarA, hstarB]
    simp [A_mat, B_mat, Matrix.trace, Fin.sum_univ_three]
    norm_num
  have hface2 (x : Space L) : face U2 x 0 1 = -(1 / 3 : ℝ) := by
    simpa [face, U2] using hcomm_tr
  have hobs1 : observable L U1 = 1 := by
    change (∑ x : Space L, face U1 x 0 1) / Fintype.card (Space L) = 1
    simp [hface1]
  have hobs2 : observable L U2 = -(1 / 3 : ℝ) := by
    change (∑ x : Space L, face U2 x 0 1) / Fintype.card (Space L) = -(1 / 3 : ℝ)
    simp only [hface2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast (Fintype.card_pos (α := Space L)).ne')]
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 : observable L U1 - m = 0 := DFunLike.congr_fun h0 U1
    have h2 : observable L U2 - m = 0 := DFunLike.congr_fun h0 U2
    rw [hobs1] at h1
    rw [hobs2] at h2
    linarith
  refine ⟨f, hf_phys, hf_ne, ?_⟩
  have hker0 (U W : Slice L) : kernel 0 su3Haar U W = 1 := by
    simp [kernel, bond]
  have hop0 (U : Slice L) : wilsonOperator L 0 1 f U = 0 := by
    change ∫ W, (kernel 0 su3Haar U W / 1) * f W ∂sliceLaw L = 0
    simp only [hker0, div_one, one_mul, hf_mean]
  unfold pairing
  simp [hop0]

#print axioms trace_inner
#print axioms features_separate
#print axioms su3_wilson_quadratic_nonneg
#print axioms su3_wilson_quadratic_pos
#print axioms word_overlap_bound
#print axioms neg_ctrl_beta_zero_not_strictly_positive

end
end YangMills.SU3Transfer
