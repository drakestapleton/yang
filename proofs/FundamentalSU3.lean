-- SPDX-License-Identifier: Apache-2.0
import PublicWilson
import PhaseFourBridge
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue

/-! # First-Principles Formalization of 4D SU(3) Gauge Group, Simplicity, and Haar Wilson Law

Constructs the fundamental 3×3 special unitary gauge group `su3GaugeGroup : GaugeGroup`
directly over `PublicTheory.lean` and `PublicWilson.lean`:
- `su3Subgroup : Subgroup (UnitaryRepresentation 2)` (`det = 1`, `U†U = I`, closed & compact)
- `su3LieAlgebra : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℂ)` (traceless skew-Hermitian 3×3)
- Exact one-parameter generation `exp (t • X) ∈ SU(3) ↔ X ∈ su(3)` via 3×3 Jacobi determinant ODE
- Real Lie-algebra simplicity `su3GaugeGroup.IsSimple`
- Normalized left/right/inversion-invariant Haar probability measure `su3Haar`
- Instantiation of `wilsonLaw su3GaugeGroup l β su3Haar` + exact gauge invariance
- Explicit broken-model negative controls (`neg_ctrl_*`)
-/

set_option autoImplicit false

namespace YangMills.FundamentalSU3

open Matrix Filter MeasureTheory
open scoped Matrix.Norms.Frobenius Topology ComplexConjugate BigOperators

noncomputable section

abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

/-- The special unitary subgroup `SU(3) ⊂ U(3)` defined by `det U = 1`. -/
def su3Subgroup : Subgroup (UnitaryRepresentation 2) where
  carrier := {u | u.val.det = 1}
  one_mem' := Matrix.det_one
  mul_mem' {a b} ha hb := by
    change (a.val * b.val).det = 1
    rw [Matrix.det_mul, ha, hb, mul_one]
  inv_mem' {a} ha := by
    change (a.valᴴ).det = 1
    rw [Matrix.det_conjTranspose, ha, star_one]

/-- `SU(3)` is closed inside `U(3)` as the determinant-one fiber. -/
theorem su3Subgroup_isClosed : IsClosed (su3Subgroup : Set (UnitaryRepresentation 2)) := by
  have hdet : Continuous (fun u : UnitaryRepresentation 2 => u.val.det) :=
    continuous_id.matrix_det.comp continuous_subtype_val
  exact isClosed_singleton.preimage hdet

/-- The real Lie algebra `su(3)` of 3×3 traceless skew-Hermitian complex matrices. -/
def su3LieAlgebra : Submodule ℝ M3 where
  carrier := {X | star X = -X ∧ X.trace = 0}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {X Y} hX hY := ⟨by simp [hX.1, hY.1, add_comm], by simp [hX.2, hY.2]⟩
  smul_mem' c X hX := ⟨by simp [hX.1], by simp [Matrix.trace_smul, hX.2]⟩

private def entryCLM (i j : Fin 3) : M3 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_exp_smul_zero (X : M3) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
  simpa using! hasDerivAt_exp_smul_const X (0 : ℝ)

private theorem hasDerivAt_exp_entry_zero (X : M3) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) i j) (X i j) 0 :=
  (entryCLM i j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul_zero X)

private theorem hasDerivAt_det_exp_zero (X : M3) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X)).det) X.trace 0 := by
  have hfn : (fun t : ℝ => (NormedSpace.exp (t • X)).det) = fun t : ℝ =>
      let A := NormedSpace.exp (t • X)
      A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
      A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 := by
    funext t
    exact Matrix.det_fin_three (NormedSpace.exp (t • X))
  rw [hfn]
  have hd := hasDerivAt_exp_entry_zero X
  have h0 (i j : Fin 3) : NormedSpace.exp ((0 : ℝ) • X) i j = if i = j then 1 else 0 := by
    rw [zero_smul, NormedSpace.exp_zero]
    simp [Matrix.one_apply]
  have t1 := ((hd 0 0).mul (hd 1 1)).mul (hd 2 2)
  have t2 := ((hd 0 0).mul (hd 1 2)).mul (hd 2 1)
  have t3 := ((hd 0 1).mul (hd 1 0)).mul (hd 2 2)
  have t4 := ((hd 0 1).mul (hd 1 2)).mul (hd 2 0)
  have t5 := ((hd 0 2).mul (hd 1 0)).mul (hd 2 1)
  have t6 := ((hd 0 2).mul (hd 1 1)).mul (hd 2 0)
  have hall := ((((t1.sub t2).sub t3).add t4).add t5).sub t6
  refine hall.congr_deriv ?_
  simp only [Pi.mul_apply, h0, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
  norm_num [Fin.ext_iff]

set_option backward.isDefEq.respectTransparency false in
private theorem det_exp_add_smul (X : M3) (t s : ℝ) :
    (NormedSpace.exp ((t + s) • X)).det =
      (NormedSpace.exp (t • X)).det * (NormedSpace.exp (s • X)).det := by
  have hc : Commute (t • X) (s • X) := by
    simp [Commute, SemiconjBy, smul_smul, mul_comm]
  rw [add_smul, NormedSpace.exp_add_of_commute hc, Matrix.det_mul]

private theorem hasDerivAt_det_exp (X : M3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • X)).det)
      ((NormedSpace.exp (t • X)).det * X.trace) t := by
  let g : ℝ → ℝ := fun s => s - t
  have hg : HasDerivAt g 1 t := (hasDerivAt_id' t).sub_const t
  have h1 : HasDerivAt (fun h : ℝ => (NormedSpace.exp (t • X)).det * (NormedSpace.exp (h • X)).det)
      ((NormedSpace.exp (t • X)).det * X.trace) (g t) := by
    simpa [g] using (hasDerivAt_det_exp_zero X).const_mul (NormedSpace.exp (t • X)).det
  have h2 := h1.scomp t hg
  simp only [one_smul] at h2
  have hfun : ((fun h : ℝ => (NormedSpace.exp (t • X)).det * (NormedSpace.exp (h • X)).det) ∘ g) =
      (fun s : ℝ => (NormedSpace.exp (s • X)).det) := by
    funext s
    simp only [Function.comp_apply, g]
    rw [← det_exp_add_smul X t (s - t), add_sub_cancel]
  rwa [hfun] at h2

/-- Jacobi's determinant formula for 3×3 complex matrix exponentials along real rays. -/
theorem det_exp_smul_eq_exp_trace (X : M3) (t : ℝ) :
    (NormedSpace.exp (t • X)).det = Complex.exp ((t : ℂ) * X.trace) := by
  let g : ℝ → ℂ := fun s => Complex.exp (-((s : ℂ) * X.trace)) * (NormedSpace.exp (s • X)).det
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hlin : HasDerivAt (fun u : ℝ => -((u : ℂ) * X.trace)) (-X.trace) s := by
      have hc : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
      have hm := (hc.mul_const X.trace).neg
      refine hm.congr_deriv ?_
      ring
    have hexp : HasDerivAt (fun u : ℝ => Complex.exp (-((u : ℂ) * X.trace)))
        (Complex.exp (-((s : ℂ) * X.trace)) * (-X.trace)) s := hlin.cexp
    refine (hexp.mul (hasDerivAt_det_exp X s)).congr_deriv ?_
    ring
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
      (fun s => (hg_deriv s).deriv) t 0
  have h0 : g 0 = 1 := by simp [g]
  rw [h0] at hconst
  calc
    (NormedSpace.exp (t • X)).det
        = Complex.exp ((t : ℂ) * X.trace) * g t := by
            dsimp [g]
            rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp ((t : ℂ) * X.trace) := by rw [hconst, mul_one]

/-- Exact one-parameter generation for `SU(3)` and `su(3)`. -/
theorem su3_generates (X : M3) :
    X ∈ su3LieAlgebra ↔
      ∀ t : ℝ, NormedSpace.exp (t • X) ∈
        Set.range (fun u : su3Subgroup => (u.1 : M3)) := by
  constructor
  · rintro ⟨hskew, htr⟩ t
    have hx : t • X ∈ skewAdjoint M3 := by simp [skewAdjoint.mem_iff, hskew]
    have hu : NormedSpace.exp (t • X) ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
      NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hx
    have hdet : (NormedSpace.exp (t • X)).det = 1 := by
      rw [det_exp_smul_eq_exp_trace, htr, mul_zero, Complex.exp_zero]
    exact ⟨⟨⟨NormedSpace.exp (t • X), hu⟩, hdet⟩, rfl⟩
  · intro h
    let f : ℝ → M3 := fun t => NormedSpace.exp (t • X)
    have hf (t : ℝ) : star (f t) * f t = 1 ∧ (f t).det = 1 := by
      obtain ⟨u, hu⟩ := h t
      change star (NormedSpace.exp (t • X)) * NormedSpace.exp (t • X) = 1 ∧
        (NormedSpace.exp (t • X)).det = 1
      rw [← hu]
      exact ⟨u.val.prop.1, u.prop⟩
    have hd : HasDerivAt f X 0 := hasDerivAt_exp_smul_zero X
    have hc : (fun t => star (f t) * f t) = (fun _ => (1 : M3)) := funext fun t => (hf t).1
    have hh := hd.star.mul hd
    change HasDerivAt (fun t => star (f t) * f t) _ 0 at hh
    rw [hc] at hh
    have hz := hh.unique (hasDerivAt_const (0 : ℝ) (1 : M3))
    simp only [f, zero_smul, NormedSpace.exp_zero, star_one, mul_one, one_mul] at hz
    have hdet_const : (fun t : ℝ => (f t).det) = (fun _ => (1 : ℂ)) := funext fun t => (hf t).2
    have hdet_deriv : HasDerivAt (fun t : ℝ => (f t).det) X.trace 0 := hasDerivAt_det_exp_zero X
    rw [hdet_const] at hdet_deriv
    have htr := hdet_deriv.unique (hasDerivAt_const (0 : ℝ) (1 : ℂ))
    exact ⟨eq_neg_of_add_eq_zero_left hz, htr⟩

/-- The fundamental `SU(3)` gauge group in the `PublicTheory` / `PublicWilson` API. -/
def su3GaugeGroup : GaugeGroup where
  n := 2
  image := su3Subgroup
  imageClosed := su3Subgroup_isClosed
  lieAlgebra := su3LieAlgebra
  generates := su3_generates

/-! ## Simplicity of `su(3)` as a Real Lie Algebra -/

private def br (A B : M3) : M3 := A * B - B * A

private def H1 : M3 := Matrix.diagonal ![Complex.I, -Complex.I, 0]
private def H2 : M3 := Matrix.diagonal ![0, Complex.I, -Complex.I]
private def H3 : M3 := Matrix.diagonal ![Complex.I, 0, -Complex.I]
private def R01 : M3 := !![0, 1, 0; -1, 0, 0; 0, 0, 0]
private def I01 : M3 := !![0, Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]
private def R02 : M3 := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
private def I02 : M3 := !![0, 0, Complex.I; 0, 0, 0; Complex.I, 0, 0]
private def R12 : M3 := !![0, 0, 0; 0, 0, 1; 0, -1, 0]
private def I12 : M3 := !![0, 0, 0; 0, 0, Complex.I; 0, Complex.I, 0]

private theorem H1_mem : H1 ∈ su3LieAlgebra := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [H1, Matrix.star_apply]
  · simp [H1, Matrix.trace, Fin.sum_univ_three]

private theorem H2_mem : H2 ∈ su3LieAlgebra := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [H2, Matrix.star_apply]
  · simp [H2, Matrix.trace, Fin.sum_univ_three]

private theorem H3_mem : H3 ∈ su3LieAlgebra := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [H3, Matrix.star_apply]
  · simp [H3, Matrix.trace, Fin.sum_univ_three]

private theorem R01_mem : R01 ∈ su3LieAlgebra := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [R01, Matrix.star_apply]
  · simp [R01, Matrix.trace, Fin.sum_univ_three]

private theorem I01_mem : I01 ∈ su3LieAlgebra := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [I01, Matrix.star_apply]
  · simp [I01, Matrix.trace, Fin.sum_univ_three]

private theorem R02_mem : R02 ∈ su3LieAlgebra := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [R02, Matrix.star_apply]
  · simp [R02, Matrix.trace, Fin.sum_univ_three]

private theorem I02_mem : I02 ∈ su3LieAlgebra := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [I02, Matrix.star_apply]
  · simp [I02, Matrix.trace, Fin.sum_univ_three]

private theorem R12_mem : R12 ∈ su3LieAlgebra := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [R12, Matrix.star_apply]
  · simp [R12, Matrix.trace, Fin.sum_univ_three]

private theorem I12_mem : I12 ∈ su3LieAlgebra := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [I12, Matrix.star_apply]
  · simp [I12, Matrix.trace, Fin.sum_univ_three]

private lemma br_diagonal_apply (d : Fin 3 → ℂ) (Y : M3) (i j : Fin 3) :
    br (Matrix.diagonal d) Y i j = (d i - d j) * Y i j := by
  simp only [br, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

private lemma br_diagonal_proj_apply (d : Fin 3 → ℂ) (Y : M3) (i j : Fin 3) :
    (br (Matrix.diagonal d) (br (Matrix.diagonal d) Y) +
     br (Matrix.diagonal d) (br (Matrix.diagonal d)
       (br (Matrix.diagonal d) (br (Matrix.diagonal d) Y)))) i j =
      ((d i - d j) ^ 2 + (d i - d j) ^ 4) * Y i j := by
  simp only [Matrix.add_apply, br_diagonal_apply]
  ring

private theorem br_H1_R01 : br H1 R01 = (2 : ℝ) • I01 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [H1, R01, I01, br_diagonal_apply, Complex.real_smul] <;> ring

private theorem br_H1_I01 : br H1 I01 = (-2 : ℝ) • R01 := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [H1, R01, I01, br_diagonal_apply, Complex.real_smul] <;> ring

private theorem br_R01_I01 : br R01 I01 = (2 : ℝ) • H1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [br, H1, R01, I01, Complex.real_smul] <;> ring

private theorem br_H2_R12 : br H2 R12 = (2 : ℝ) • I12 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [H2, R12, I12, br_diagonal_apply, Complex.real_smul] <;> ring

private theorem br_H2_I12 : br H2 I12 = (-2 : ℝ) • R12 := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [H2, R12, I12, br_diagonal_apply, Complex.real_smul] <;> ring

private theorem br_R12_I12 : br R12 I12 = (2 : ℝ) • H2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [br, H2, R12, I12, Complex.real_smul] <;> ring

private theorem br_H3_R02 : br H3 R02 = (2 : ℝ) • I02 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [H3, R02, I02, br_diagonal_apply, Complex.real_smul] <;> ring

private theorem br_H3_I02 : br H3 I02 = (-2 : ℝ) • R02 := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [H3, R02, I02, br_diagonal_apply, Complex.real_smul] <;> ring

private theorem br_R02_I02 : br R02 I02 = (2 : ℝ) • H3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [br, H3, R02, I02, Complex.real_smul] <;> ring

private theorem br_R01_R12 : br R01 R12 = R02 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [br, R01, R12, R02]

private theorem br_R02_R01 : br R02 R01 = R12 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [br, R01, R12, R02]

private theorem br_R12_R02 : br R12 R02 = R01 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [br, R01, R12, R02]

private theorem H3_eq_add : H3 = H1 + H2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H1, H2, H3]

private theorem decomp_su3 {Y : M3} (hY : Y ∈ su3LieAlgebra) :
    Y = (Y 0 0).im • H1 + (-(Y 2 2).im) • H2 +
        (Y 0 1).re • R01 + (Y 0 1).im • I01 +
        (Y 0 2).re • R02 + (Y 0 2).im • I02 +
        (Y 1 2).re • R12 + (Y 1 2).im • I12 := by
  obtain ⟨hskew, htr⟩ := hY
  have hstar (i j : Fin 3) : conj (Y j i) = -Y i j := by
    have h := congrArg (fun A : M3 => A i j) hskew
    simpa [Matrix.star_apply] using h
  have hd_re (i : Fin 3) : (Y i i).re = 0 := by
    have h := congrArg Complex.re (hstar i i)
    simp at h
    linarith
  have htr_im : (Y 0 0).im + (Y 1 1).im + (Y 2 2).im = 0 := by
    have h := congrArg Complex.im htr
    simpa [Matrix.trace, Fin.sum_univ_three] using h
  have hoff_re (i j : Fin 3) : (Y j i).re = -(Y i j).re := by
    have h := congrArg Complex.re (hstar i j)
    simpa using h
  have hoff_im (i j : Fin 3) : (Y j i).im = (Y i j).im := by
    have h := congrArg Complex.im (hstar i j)
    simp at h
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [H1, H2, R01, I01, R02, I02, R12, I12, Complex.real_smul] <;>
    linarith [hd_re 0, hd_re 1, hd_re 2, htr_im,
      hoff_re 0 1, hoff_im 0 1, hoff_re 0 2, hoff_im 0 2, hoff_re 1 2, hoff_im 1 2]

private theorem proj_01 {Y : M3} (hY : Y ∈ su3LieAlgebra) :
    br H1 (br H1 Y) + br H1 (br H1 (br H1 (br H1 Y))) =
      (12 : ℝ) • ((Y 0 1).re • R01 + (Y 0 1).im • I01) := by
  obtain ⟨hskew, _⟩ := hY
  have h10 : Y 1 0 = -conj (Y 0 1) := by
    have h := congrArg (fun A : M3 => A 0 1) hskew
    simp only [Matrix.star_apply, Matrix.neg_apply] at h
    have h2 := congrArg (starRingEnd ℂ) h
    simpa using h2
  let d : Fin 3 → ℂ := ![Complex.I, -Complex.I, 0]
  have hcoeff (i j : Fin 3) :
      (d i - d j) ^ 2 + (d i - d j) ^ 4 =
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (12 : ℂ) else 0 := by
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;> simp [d, pow_succ, Complex.mul_re, Complex.mul_im] <;> norm_num
  ext i j
  change (br (Matrix.diagonal d) (br (Matrix.diagonal d) Y) +
    br (Matrix.diagonal d) (br (Matrix.diagonal d)
      (br (Matrix.diagonal d) (br (Matrix.diagonal d) Y)))) i j = _
  rw [br_diagonal_proj_apply, hcoeff]
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [R01, I01, Complex.real_smul, h10]

private theorem proj_12 {Y : M3} (hY : Y ∈ su3LieAlgebra) :
    br H2 (br H2 Y) + br H2 (br H2 (br H2 (br H2 Y))) =
      (12 : ℝ) • ((Y 1 2).re • R12 + (Y 1 2).im • I12) := by
  obtain ⟨hskew, _⟩ := hY
  have h21 : Y 2 1 = -conj (Y 1 2) := by
    have h := congrArg (fun A : M3 => A 1 2) hskew
    simp only [Matrix.star_apply, Matrix.neg_apply] at h
    have h2 := congrArg (starRingEnd ℂ) h
    simpa using h2
  let d : Fin 3 → ℂ := ![0, Complex.I, -Complex.I]
  have hcoeff (i j : Fin 3) :
      (d i - d j) ^ 2 + (d i - d j) ^ 4 =
        if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (12 : ℂ) else 0 := by
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;> simp [d, pow_succ, Complex.mul_re, Complex.mul_im] <;> norm_num
  ext i j
  change (br (Matrix.diagonal d) (br (Matrix.diagonal d) Y) +
    br (Matrix.diagonal d) (br (Matrix.diagonal d)
      (br (Matrix.diagonal d) (br (Matrix.diagonal d) Y)))) i j = _
  rw [br_diagonal_proj_apply, hcoeff]
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [R12, I12, Complex.real_smul, h21]

private theorem proj_02 {Y : M3} (hY : Y ∈ su3LieAlgebra) :
    br H3 (br H3 Y) + br H3 (br H3 (br H3 (br H3 Y))) =
      (12 : ℝ) • ((Y 0 2).re • R02 + (Y 0 2).im • I02) := by
  obtain ⟨hskew, _⟩ := hY
  have h20 : Y 2 0 = -conj (Y 0 2) := by
    have h := congrArg (fun A : M3 => A 0 2) hskew
    simp only [Matrix.star_apply, Matrix.neg_apply] at h
    have h2 := congrArg (starRingEnd ℂ) h
    simpa using h2
  let d : Fin 3 → ℂ := ![Complex.I, 0, -Complex.I]
  have hcoeff (i j : Fin 3) :
      (d i - d j) ^ 2 + (d i - d j) ^ 4 =
        if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (12 : ℂ) else 0 := by
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;> simp [d, pow_succ, Complex.mul_re, Complex.mul_im] <;> norm_num
  ext i j
  change (br (Matrix.diagonal d) (br (Matrix.diagonal d) Y) +
    br (Matrix.diagonal d) (br (Matrix.diagonal d)
      (br (Matrix.diagonal d) (br (Matrix.diagonal d) Y)))) i j = _
  rw [br_diagonal_proj_apply, hcoeff]
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [R02, I02, Complex.real_smul, h20]

private theorem br_diag_R01 (a b : ℝ) : br (a • H1 + b • H2) R01 = (2 * a - b) • I01 := by
  have hH2_R01 : br H2 R01 = (-1 : ℝ) • I01 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H2, R01, I01, br_diagonal_apply]
  have hlin : br (a • H1 + b • H2) R01 = a • br H1 R01 + b • br H2 R01 := by
    unfold br
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    abel
  rw [hlin, br_H1_R01, hH2_R01, smul_smul, smul_smul, ← add_smul]
  congr 1; ring

private theorem br_diag_R12 (a b : ℝ) : br (a • H1 + b • H2) R12 = (2 * b - a) • I12 := by
  have hH1_R12 : br H1 R12 = (-1 : ℝ) • I12 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H1, R12, I12, br_diagonal_apply]
  have hlin : br (a • H1 + b • H2) R12 = a • br H1 R12 + b • br H2 R12 := by
    unfold br
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    abel
  rw [hlin, hH1_R12, br_H2_R12, smul_smul, smul_smul, ← add_smul]
  congr 1; ring

private theorem ideal_full_of_R01 {ideal : Submodule ℝ M3}
    (hle : ideal ≤ su3LieAlgebra)
    (hideal : ∀ X ∈ su3LieAlgebra, ∀ Y ∈ ideal, br X Y ∈ ideal)
    (hR01 : R01 ∈ ideal) : ideal = su3LieAlgebra := by
  have hbr_right : ∀ X ∈ su3LieAlgebra, ∀ Y ∈ ideal, br Y X ∈ ideal := by
    intro X hX Y hY
    have heq : br Y X = -(br X Y) := by unfold br; abel
    rw [heq]
    exact ideal.neg_mem (hideal X hX Y hY)
  have hI01 : I01 ∈ ideal := by
    have h := hideal H1 H1_mem R01 hR01
    rw [br_H1_R01] at h
    simpa using ideal.smul_mem (2 : ℝ)⁻¹ h
  have hH1 : H1 ∈ ideal := by
    have h := hbr_right I01 I01_mem R01 hR01
    rw [br_R01_I01] at h
    simpa using ideal.smul_mem (2 : ℝ)⁻¹ h
  have hR02 : R02 ∈ ideal := by
    have h := hbr_right R12 R12_mem R01 hR01
    rwa [br_R01_R12] at h
  have hI02 : I02 ∈ ideal := by
    have h := hideal H3 H3_mem R02 hR02
    rw [br_H3_R02] at h
    simpa using ideal.smul_mem (2 : ℝ)⁻¹ h
  have hH3 : H3 ∈ ideal := by
    have h := hbr_right I02 I02_mem R02 hR02
    rw [br_R02_I02] at h
    simpa using ideal.smul_mem (2 : ℝ)⁻¹ h
  have hH2 : H2 ∈ ideal := by
    have heq : H2 = H3 - H1 := by rw [H3_eq_add]; abel
    rw [heq]
    exact ideal.sub_mem hH3 hH1
  have hR12 : R12 ∈ ideal := by
    have h := hideal R02 R02_mem R01 hR01
    rwa [br_R02_R01] at h
  have hI12 : I12 ∈ ideal := by
    have h := hideal H2 H2_mem R12 hR12
    rw [br_H2_R12] at h
    simpa using ideal.smul_mem (2 : ℝ)⁻¹ h
  apply le_antisymm hle
  intro Y hY
  rw [decomp_su3 hY]
  exact ideal.add_mem (ideal.add_mem (ideal.add_mem (ideal.add_mem (ideal.add_mem
    (ideal.add_mem (ideal.add_mem (ideal.smul_mem _ hH1) (ideal.smul_mem _ hH2))
      (ideal.smul_mem _ hR01)) (ideal.smul_mem _ hI01))
      (ideal.smul_mem _ hR02)) (ideal.smul_mem _ hI02))
      (ideal.smul_mem _ hR12)) (ideal.smul_mem _ hI12)

private theorem extract_root {ideal : Submodule ℝ M3} {H R Im : M3}
    (hH : H ∈ su3LieAlgebra)
    (hHR : br H R = (2 : ℝ) • Im) (hHI : br H Im = (-2 : ℝ) • R)
    (hideal : ∀ X ∈ su3LieAlgebra, ∀ Y ∈ ideal, br X Y ∈ ideal)
    {r s : ℝ} (hne : r ≠ 0 ∨ s ≠ 0) (hU : r • R + s • Im ∈ ideal) : R ∈ ideal := by
  have hbrU : br H (r • R + s • Im) = (2 * r) • Im + (-2 * s) • R := by
    have hlin : br H (r • R + s • Im) = r • br H R + s • br H Im := by
      unfold br
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    rw [hlin, hHR, hHI, smul_smul, smul_smul]
    congr 1 <;> ring_nf
  have hV : (-s) • R + r • Im ∈ ideal := by
    have h := hideal H hH _ hU
    rw [hbrU] at h
    have h2 := ideal.smul_mem (2 : ℝ)⁻¹ h
    have heq : (2 : ℝ)⁻¹ • ((2 * r) • Im + (-2 * s) • R) = (-s) • R + r • Im := by
      rw [smul_add, smul_smul, smul_smul]
      have h1 : (2 : ℝ)⁻¹ * (2 * r) = r := by ring
      have h2' : (2 : ℝ)⁻¹ * (-2 * s) = -s := by ring
      rw [h1, h2', add_comm]
    rwa [heq] at h2
  have hcomb : (r ^ 2 + s ^ 2) • R ∈ ideal := by
    have h := ideal.sub_mem (ideal.smul_mem r hU) (ideal.smul_mem s hV)
    have heq : r • (r • R + s • Im) - s • ((-s) • R + r • Im) = (r ^ 2 + s ^ 2) • R := by
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_smul]
      have h1 : r * r = r ^ 2 := by ring
      have h2 : s * -s = -(s ^ 2) := by ring
      have h3 : s * r = r * s := mul_comm s r
      rw [h1, h2, h3, neg_smul]
      abel
    rwa [heq] at h
  have hpos : r ^ 2 + s ^ 2 ≠ 0 := by
    rcases hne with hr | hs
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr) (sq_nonneg s)).ne'
    · exact (add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_of_ne_zero hs)).ne'
  have hfin := ideal.smul_mem (r ^ 2 + s ^ 2)⁻¹ hcomb
  rwa [smul_smul, inv_mul_cancel₀ hpos, one_smul] at hfin

private theorem su3LieAlgebra_simple_aux (ideal : Submodule ℝ M3)
    (hle : ideal ≤ su3LieAlgebra)
    (hideal : ∀ X ∈ su3LieAlgebra, ∀ Y ∈ ideal, br X Y ∈ ideal) :
    ideal = ⊥ ∨ ideal = su3LieAlgebra := by
  have hbr_right : ∀ X ∈ su3LieAlgebra, ∀ Y ∈ ideal, br Y X ∈ ideal := by
    intro X hX Y hY
    have heq : br Y X = -(br X Y) := by unfold br; abel
    rw [heq]
    exact ideal.neg_mem (hideal X hX Y hY)
  by_cases hbot : ideal = ⊥
  · exact Or.inl hbot
  · right
    have hne : ∃ Y ∈ ideal, Y ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbot
      ext Y
      simp only [Submodule.mem_bot]
      exact ⟨fun hY => hall Y hY, fun h0 => h0 ▸ ideal.zero_mem⟩
    obtain ⟨Y, hY_ideal, hY_ne⟩ := hne
    have hY_su3 : Y ∈ su3LieAlgebra := hle hY_ideal
    by_cases h01 : (Y 0 1).re ≠ 0 ∨ (Y 0 1).im ≠ 0
    · have hproj := ideal.add_mem (hideal H1 H1_mem _ (hideal H1 H1_mem Y hY_ideal))
        (hideal H1 H1_mem _ (hideal H1 H1_mem _ (hideal H1 H1_mem _ (hideal H1 H1_mem Y hY_ideal))))
      rw [proj_01 hY_su3] at hproj
      have hU : (Y 0 1).re • R01 + (Y 0 1).im • I01 ∈ ideal := by
        have h := ideal.smul_mem (12 : ℝ)⁻¹ hproj
        rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at h
      exact ideal_full_of_R01 hle hideal
        (extract_root H1_mem br_H1_R01 br_H1_I01 hideal h01 hU)
    · by_cases h12 : (Y 1 2).re ≠ 0 ∨ (Y 1 2).im ≠ 0
      · have hproj := ideal.add_mem (hideal H2 H2_mem _ (hideal H2 H2_mem Y hY_ideal))
          (hideal H2 H2_mem _ (hideal H2 H2_mem _ (hideal H2 H2_mem _ (hideal H2 H2_mem Y hY_ideal))))
        rw [proj_12 hY_su3] at hproj
        have hU : (Y 1 2).re • R12 + (Y 1 2).im • I12 ∈ ideal := by
          have h := ideal.smul_mem (12 : ℝ)⁻¹ hproj
          rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at h
        have hR12 : R12 ∈ ideal := extract_root H2_mem br_H2_R12 br_H2_I12 hideal h12 hU
        have hR01 : R01 ∈ ideal := by
          have h := hbr_right R02 R02_mem R12 hR12
          rwa [br_R12_R02] at h
        exact ideal_full_of_R01 hle hideal hR01
      · by_cases h02 : (Y 0 2).re ≠ 0 ∨ (Y 0 2).im ≠ 0
        · have hproj := ideal.add_mem (hideal H3 H3_mem _ (hideal H3 H3_mem Y hY_ideal))
            (hideal H3 H3_mem _ (hideal H3 H3_mem _ (hideal H3 H3_mem _ (hideal H3 H3_mem Y hY_ideal))))
          rw [proj_02 hY_su3] at hproj
          have hU : (Y 0 2).re • R02 + (Y 0 2).im • I02 ∈ ideal := by
            have h := ideal.smul_mem (12 : ℝ)⁻¹ hproj
            rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at h
          have hR02 : R02 ∈ ideal := extract_root H3_mem br_H3_R02 br_H3_I02 hideal h02 hU
          have hR01 : R01 ∈ ideal := by
            have h := hideal R12 R12_mem R02 hR02
            rwa [br_R12_R02] at h
          exact ideal_full_of_R01 hle hideal hR01
        · push Not at h01 h12 h02
          have hYdiag : Y = (Y 0 0).im • H1 + (-(Y 2 2).im) • H2 := by
            have hdec := decomp_su3 hY_su3
            rw [h01.1, h01.2, h02.1, h02.2, h12.1, h12.2] at hdec
            simpa using hdec
          set a : ℝ := (Y 0 0).im
          set b : ℝ := -(Y 2 2).im
          have hab : 2 * a - b ≠ 0 ∨ 2 * b - a ≠ 0 := by
            by_contra hboth
            push Not at hboth
            have ha0 : a = 0 := by linarith
            have hb0 : b = 0 := by linarith
            apply hY_ne
            rw [hYdiag, ha0, hb0, zero_smul, zero_smul, add_zero]
          rcases hab with h1 | h2
          · have hI : (2 * a - b) • I01 ∈ ideal := by
              have h := hbr_right R01 R01_mem Y hY_ideal
              rwa [hYdiag, br_diag_R01] at h
            have hI01 : I01 ∈ ideal := by
              have h := ideal.smul_mem (2 * a - b)⁻¹ hI
              rwa [smul_smul, inv_mul_cancel₀ h1, one_smul] at h
            have hR01 : R01 ∈ ideal := by
              have h := hideal H1 H1_mem I01 hI01
              rw [br_H1_I01] at h
              have h' := ideal.smul_mem (-2 : ℝ)⁻¹ h
              rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at h'
            exact ideal_full_of_R01 hle hideal hR01
          · have hI : (2 * b - a) • I12 ∈ ideal := by
              have h := hbr_right R12 R12_mem Y hY_ideal
              rwa [hYdiag, br_diag_R12] at h
            have hI12 : I12 ∈ ideal := by
              have h := ideal.smul_mem (2 * b - a)⁻¹ hI
              rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at h
            have hR12 : R12 ∈ ideal := by
              have h := hideal H2 H2_mem I12 hI12
              rw [br_H2_I12] at h
              have h' := ideal.smul_mem (-2 : ℝ)⁻¹ h
              rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at h'
            have hR01 : R01 ∈ ideal := by
              have h := hbr_right R02 R02_mem R12 hR12
              rwa [br_R12_R02] at h
            exact ideal_full_of_R01 hle hideal hR01

/-- **Theorem 1A (Real Simplicity of `su(3)`):**
`su3GaugeGroup` satisfies `PublicTheory.GaugeGroup.IsSimple` — it is nonabelian and
contains no proper nontrivial real Lie ideals. -/
theorem su3_isSimple : su3GaugeGroup.IsSimple := by
  constructor
  · refine ⟨H1, H1_mem, R01, R01_mem, ?_⟩
    change br H1 R01 ≠ 0
    rw [br_H1_R01]
    intro h
    have h01 := congrArg (fun A : M3 => A 0 1) h
    simp [I01] at h01
  · exact su3LieAlgebra_simple_aux

/-! ## Normalized Haar Measure & 4D SU(3) Wilson Law -/

abbrev G3 := su3GaugeGroup.image

/-- Normalized Haar probability measure on compact `SU(3)`. -/
def su3Haar : Measure G3 := Measure.haarMeasure ⊤

instance : su3Haar.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _

instance : IsProbabilityMeasure su3Haar := by
  constructor
  change Measure.haarMeasure (G := G3) ⊤ Set.univ = 1
  rw [← TopologicalSpace.PositiveCompacts.coe_top]
  exact Measure.haarMeasure_self

/-- The concrete 4D periodic `SU(3)` Wilson lattice gauge measure on `PublicWilson`. -/
def su3WilsonLaw (l : ℕ+) (β : ℝ) : Measure (Configuration su3GaugeGroup l) :=
  wilsonLaw su3GaugeGroup l β su3Haar

theorem su3_wilsonEnergy_continuous (l : ℕ+) :
    Continuous (wilsonEnergy (g := su3GaugeGroup) (l := l)) := by
  unfold wilsonEnergy
  apply continuous_finsetSum
  intro p _
  have h : Continuous (fun U : Configuration su3GaugeGroup l => plaquette U p.1 p.2.val.1 p.2.val.2) := by
    unfold plaquette
    fun_prop
  exact continuous_const.sub ((Complex.continuous_re.comp
    ((continuous_subtype_val.comp (continuous_subtype_val.comp h)).matrix_trace)).div_const _)

theorem su3WilsonLaw_isProbability (l : ℕ+) (β : ℝ) :
    IsProbabilityMeasure (su3WilsonLaw l β) := by
  unfold su3WilsonLaw wilsonLaw
  let prior : Measure (Configuration su3GaugeGroup l) := Measure.pi fun _ => su3Haar
  have hcont : Continuous (fun U : Configuration su3GaugeGroup l => Real.exp (-β * wilsonEnergy U)) :=
    Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_continuous l))
  have hint : Integrable (fun U : Configuration su3GaugeGroup l => Real.exp (-β * wilsonEnergy U)) prior :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZpos : 0 < ∫ V, Real.exp (-β * wilsonEnergy V) ∂prior :=
    integral_exp_pos hint
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hlint : ∫⁻ U, ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) /
      ∫ V, Real.exp (-β * wilsonEnergy V) ∂prior) ∂prior =
      ENNReal.ofReal (∫ U, Real.exp (-β * wilsonEnergy U) /
        ∫ V, Real.exp (-β * wilsonEnergy V) ∂prior ∂prior) :=
    (ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (ae_of_all _ fun U => div_nonneg (Real.exp_pos _).le hZpos.le)).symm
  rw [hlint, integral_div, div_self hZpos.ne', ENNReal.ofReal_one]

/-- Exact local gauge invariance of the 4D `SU(3)` Wilson measure `wilsonLaw`. -/
theorem su3WilsonLaw_gauge_invariant (l : ℕ+) (β : ℝ) (Ω : Site l → G3) :
    Measure.map (WilsonPolymer.gaugeAct Ω) (su3WilsonLaw l β) = su3WilsonLaw l β :=
  PhaseFour.wilsonLaw_map_gaugeAct β su3Haar Ω

/-! ## Broken-Model Negative Controls (Non-Vacuity) -/

/-- Negative control 1: `diag(1, 1, -1)` is unitary (`U(3)`) with `det = -1 ≠ 1`,
so it is NOT in `su3Subgroup`. -/
theorem neg_ctrl_det_minus_one_not_su3 :
    ∃ u : UnitaryRepresentation 2, u ∉ su3Subgroup := by
  let A : M3 := !![1, 0, 0; 0, 1, 0; 0, 0, -1]
  have hU : A ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨⟨A, hU⟩, ?_⟩
  change A.det ≠ 1
  have hdet : A.det = -1 := by simp [A, Matrix.det_fin_three]
  rw [hdet]
  norm_num

/-- Negative control 2: `i • I₃` is skew-Hermitian (`u(3)`) with nonzero trace `3i`,
so it is NOT in `su3LieAlgebra`. -/
theorem neg_ctrl_central_u3_not_su3 :
    let Z : M3 := Complex.I • (1 : M3)
    star Z = -Z ∧ Z ∉ su3LieAlgebra := by
  dsimp only
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  · intro h
    have htr : (Complex.I • (1 : M3)).trace = 0 := h.2
    simp [Matrix.trace] at htr

/-- Negative control 3: The full unitary Lie algebra `u(3)` (dropping `trace = 0`)
is NOT simple — the real span of `i • I₃` is a proper nontrivial Lie ideal. -/
theorem neg_ctrl_u3_not_simple :
    let u3 : Submodule ℝ M3 :=
      { carrier := {X | star X = -X}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          change star (a + b) = -(a + b)
          rw [star_add, show star a = -a from ha, show star b = -b from hb]
          abel
        smul_mem' := fun c X hX => by
          change star (c • X) = -(c • X)
          rw [star_smul, star_trivial, show star X = -X from hX, smul_neg] }
    ∃ ideal : Submodule ℝ M3,
      ideal ≤ u3 ∧
      (∀ X ∈ u3, ∀ Y ∈ ideal, X * Y - Y * X ∈ ideal) ∧
      ideal ≠ ⊥ ∧ ideal ≠ u3 := by
  intro u3
  let Z : M3 := Complex.I • (1 : M3)
  let ideal : Submodule ℝ M3 := Submodule.span ℝ {Z}
  have hZ_u3 : Z ∈ u3 := by
    change star Z = -Z
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z, Matrix.star_apply]
  refine ⟨ideal, ?_, ?_, ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro X rfl
    exact hZ_u3
  · intro X _ Y hY
    rw [Submodule.mem_span_singleton] at hY
    obtain ⟨c, rfl⟩ := hY
    have hcomm : X * (c • Z) - (c • Z) * X = 0 := by
      simp only [Z, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, sub_self]
    rw [hcomm]
    exact ideal.zero_mem
  · intro hbot
    have hmem : Z ∈ ideal := Submodule.subset_span (Set.mem_singleton Z)
    rw [hbot, Submodule.mem_bot] at hmem
    have h00 := congrArg (fun A : M3 => A 0 0) hmem
    simp [Z] at h00
  · intro htop
    have hH1_u3 : H1 ∈ u3 := H1_mem.1
    rw [← htop, Submodule.mem_span_singleton] at hH1_u3
    obtain ⟨c, hc⟩ := hH1_u3
    have h00 := congrArg (fun A : M3 => (A 0 0).im) hc
    have h22 := congrArg (fun A : M3 => (A 2 2).im) hc
    simp [Z, H1, Complex.real_smul] at h00 h22
    linarith

#print axioms su3GaugeGroup
#print axioms su3_isSimple
#print axioms det_exp_smul_eq_exp_trace
#print axioms su3Haar
#print axioms su3WilsonLaw_isProbability
#print axioms su3WilsonLaw_gauge_invariant
#print axioms neg_ctrl_det_minus_one_not_su3
#print axioms neg_ctrl_central_u3_not_su3
#print axioms neg_ctrl_u3_not_simple

end
end YangMills.FundamentalSU3
