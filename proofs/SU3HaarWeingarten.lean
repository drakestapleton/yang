-- SPDX-License-Identifier: Apache-2.0
import FundamentalSU3
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Exact SU(3) Haar Weingarten Second Moments and Sharp Frobenius Diameter

Proves directly from `su3Haar` (left/right Haar invariance on `SU(3)`):
1. First moment vanishing: `∫ v, (su3Mat v * A).trace.re ∂su3Haar = 0`
2. Exact SU(3) Weingarten 2nd moment: `∫ v, ((su3Mat v * A).trace.re)^2 ∂su3Haar = (1 / 6) * ‖A‖_F^2`
3. Sharp SU(3) trace lower bound: `-(3 / 2) ≤ (su3Mat u).trace.re` (via `3 + 2 Re(z₁ + z₂ + z₃) = (x₁+x₂+1)² + (y₁-y₂)² ≥ 0`)
4. Sharp SU(3) Frobenius chord diameter: `‖su3Mat u - su3Mat v‖_F ≤ 3` (attained at `u = I, v = ω I`)
5. Broken-model negative control: `U(3)` violates `Re Tr U ≥ -3/2` and `‖I - U‖_F ≤ 3` (at `-I ∈ U(3) \ SU(3)`).
-/

set_option autoImplicit false

namespace YangMills.SU3Weingarten

open MeasureTheory Matrix YangMills.FundamentalSU3
open scoped BigOperators Matrix.Norms.Frobenius ComplexConjugate

noncomputable section

/-- Underlying 3×3 complex matrix of an `SU(3)` element, typed directly as `M3 = Matrix (Fin 3) (Fin 3) ℂ`. -/
def su3Mat (u : G3) : M3 := u.val.val

theorem su3Mat_one : su3Mat 1 = 1 := rfl

theorem su3Mat_mul (u v : G3) : su3Mat (u * v) = su3Mat u * su3Mat v := rfl

theorem su3Mat_inv (u : G3) : su3Mat u⁻¹ = star (su3Mat u) := rfl

theorem su3Mat_continuous : Continuous su3Mat :=
  continuous_subtype_val.comp continuous_subtype_val

theorem su3Mat_unitary (u : G3) : su3Mat u ∈ Matrix.unitaryGroup (Fin 3) ℂ := u.val.prop

theorem su3Mat_det (u : G3) : (su3Mat u).det = 1 := u.prop

/-- Squared Frobenius norm of a 3×3 complex matrix as an explicit finite sum of entry squares. -/
theorem frobenius_norm_sq (X : M3) :
    ‖X‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, ‖X i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Smart constructor for `G3` typed directly over `M3 = Matrix (Fin 3) (Fin 3) ℂ`. -/
def mkG3 (A : M3) (hU : A ∈ Matrix.unitaryGroup (Fin 3) ℂ) (hdet : A.det = 1) : G3 :=
  ⟨⟨A, hU⟩, hdet⟩

/-- Primitive cube root of unity `ω = -1/2 + i √3/2` (purely algebraic, no transcendentals). -/
def omega : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

theorem omega_mul_conj : omega * conj omega = 1 := by
  apply Complex.ext
  · simp [omega, Complex.mul_re]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp [omega, Complex.mul_im]
    ring

theorem omega_sq_eq_conj : omega ^ 2 = conj omega := by
  apply Complex.ext
  · simp [pow_two, omega, Complex.mul_re]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp [pow_two, omega, Complex.mul_im]
    ring

theorem omega_pow_three : omega ^ 3 = 1 := by
  calc
    omega ^ 3 = omega * omega ^ 2 := by ring
    _ = omega * conj omega := by rw [omega_sq_eq_conj]
    _ = 1 := omega_mul_conj

theorem omega_sq_ne_one : omega ^ 2 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp [pow_two, omega, Complex.mul_im] at him
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Central `SU(3)` element `ω I₃ ∈ Z(SU(3))`. -/
def omegaG : G3 :=
  mkG3 (omega • (1 : M3)) (by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, Complex.star_def, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, star_one, Matrix.mul_one, mul_comm (conj omega) omega, omega_mul_conj, one_smul]) (by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, omega_pow_three])

/-- Diagonal `SU(3)` sign matrix with `+1` at index `c` and `-1` at the other two indices. -/
def diagSignG (c : Fin 3) : G3 :=
  let d : Fin 3 → ℂ := fun i => if i = c then 1 else -1
  mkG3 (Matrix.diagonal d) (by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, d]
      by_cases hic : i = c <;> simp [hic]
    · simp [hij]
      exact Or.inr fun hji => (hij hji.symm).elim) (by
    rw [Matrix.det_diagonal]
    fin_cases c <;> simp [d, Fin.prod_univ_three])

/-- Cyclic permutation matrix `P ∈ SU(3)` sending row `i` to row `i + 1`. -/
def cycG : G3 :=
  let P : M3 := !![0, 1, 0; 0, 0, 1; 1, 0, 0]
  mkG3 P (by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.star_apply]) (by
    simp [P, Matrix.det_fin_three])

private theorem diagSign_mul_entry (c a b : Fin 3) (v : G3) :
    su3Mat (diagSignG c * v) a b = (if a = c then (1 : ℂ) else -1) * su3Mat v a b := by
  change (Matrix.diagonal (fun i : Fin 3 => if i = c then (1 : ℂ) else -1) * su3Mat v) a b = _
  rw [Matrix.diagonal_mul]

private theorem mul_diagSign_entry (c a b : Fin 3) (v : G3) :
    su3Mat (v * diagSignG c) a b = su3Mat v a b * (if b = c then (1 : ℂ) else -1) := by
  change (su3Mat v * Matrix.diagonal (fun i : Fin 3 => if i = c then (1 : ℂ) else -1)) a b = _
  rw [Matrix.mul_diagonal]

private theorem omegaG_mul_entry (a b : Fin 3) (v : G3) :
    su3Mat (omegaG * v) a b = omega * su3Mat v a b := by
  change ((omega • (1 : M3)) * su3Mat v) a b = _
  simp

private theorem cycG_mul_entry (a b : Fin 3) (v : G3) :
    su3Mat (cycG * v) a b = su3Mat v (a + 1) b := by
  change (!![(0 : ℂ), 1, 0; 0, 0, 1; 1, 0, 0] * su3Mat v) a b = _
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases a <;> simp

private theorem mul_cycG_inv_entry (a b : Fin 3) (v : G3) :
    su3Mat (v * cycG⁻¹) a b = su3Mat v a (b + 1) := by
  change (su3Mat v * star !![(0 : ℂ), 1, 0; 0, 0, 1; 1, 0, 0]) a b = _
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases b <;> simp [Matrix.star_apply]

private theorem su3_haar_integral_mul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : G3 → E) (hf : Continuous f) (g : G3) :
    (∫ v, f (v * g) ∂su3Haar) = ∫ v, f v ∂su3Haar := by
  have mp : MeasurePreserving (fun v : G3 => v * g) su3Haar su3Haar :=
    ⟨(continuous_mul_const g).measurable, PhaseFour.gaugeImage_haar_map_mul_right su3Haar g⟩
  have h := integral_map mp.measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := su3Haar.map (fun v => v * g)))
  rw [mp.map_eq] at h
  exact h.symm

private theorem entry_cont (a b : Fin 3) : Continuous (fun v : G3 => su3Mat v a b) :=
  (continuous_apply b).comp ((continuous_apply a).comp su3Mat_continuous)

/-- Every single matrix entry has zero Haar expectation on `SU(3)`. -/
theorem su3_haar_entry_zero (a b : Fin 3) :
    (∫ v : G3, su3Mat v a b ∂su3Haar) = 0 := by
  let c : Fin 3 := a + 1
  have hac : a ≠ c := by fin_cases a <;> decide
  have h := integral_mul_left_eq_self (μ := su3Haar) (fun v : G3 => su3Mat v a b) (diagSignG c)
  have hfn : (fun v : G3 => su3Mat (diagSignG c * v) a b) = (fun v : G3 => -(su3Mat v a b)) := by
    funext v
    rw [diagSign_mul_entry, if_neg hac, neg_one_mul]
  rw [hfn, integral_neg] at h
  have h2 : (2 : ℂ) * (∫ v : G3, su3Mat v a b ∂su3Haar) = 0 := by
    linear_combination -h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Every quadratic product `v_{ab} v_{cd}` (without conjugation) integrates to `0` on `SU(3)`. -/
theorem su3_haar_entry_mul_zero (a b c d : Fin 3) :
    (∫ v : G3, su3Mat v a b * su3Mat v c d ∂su3Haar) = 0 := by
  have h := integral_mul_left_eq_self (μ := su3Haar)
    (fun v : G3 => su3Mat v a b * su3Mat v c d) omegaG
  have hsimp : (fun v : G3 => su3Mat (omegaG * v) a b * su3Mat (omegaG * v) c d) =
      (fun v : G3 => omega ^ 2 * (su3Mat v a b * su3Mat v c d)) := by
    funext v
    simp only [omegaG_mul_entry]
    ring
  rw [hsimp, integral_const_mul] at h
  have hfac : (omega ^ 2 - 1) * (∫ v : G3, su3Mat v a b * su3Mat v c d ∂su3Haar) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr omega_sq_ne_one)

/-- Exact `SU(3)` Weingarten orthogonal relation: `∫ v_{ab} conj(v_{cd}) dμ = (1/3) δ_{ac} δ_{bd}`. -/
theorem su3_haar_entry_conj_mul (a b c d : Fin 3) :
    (∫ v : G3, su3Mat v a b * conj (su3Mat v c d) ∂su3Haar) =
      if a = c ∧ b = d then (1 / 3 : ℂ) else 0 := by
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd
      rw [if_pos ⟨rfl, rfl⟩]
      let E : Fin 3 → Fin 3 → ℂ := fun i j => ∫ v : G3, su3Mat v i j * conj (su3Mat v i j) ∂su3Haar
      have hrow (i j : Fin 3) : E (i + 1) j = E i j := by
        have h := integral_mul_left_eq_self (μ := su3Haar)
          (fun v : G3 => su3Mat v i j * conj (su3Mat v i j)) cycG
        simpa only [E, cycG_mul_entry] using h
      have hcol (i j : Fin 3) : E i (j + 1) = E i j := by
        have h := su3_haar_integral_mul_right
          (fun v : G3 => su3Mat v i j * conj (su3Mat v i j))
          ((entry_cont i j).mul (Complex.continuous_conj.comp (entry_cont i j))) cycG⁻¹
        simpa only [E, mul_cycG_inv_entry] using h
      have hall (i j : Fin 3) : E i j = E 0 0 := by
        have h1 : E i j = E 0 j := by
          fin_cases i
          · rfl
          · exact hrow 0 j
          · exact (hrow 1 j).trans (hrow 0 j)
        rw [h1]
        fin_cases j
        · rfl
        · exact hcol 0 0
        · exact (hcol 0 1).trans (hcol 0 0)
      have hsum : ∑ j : Fin 3, E 0 j = 1 := by
        have hint (j : Fin 3) : Integrable (fun v : G3 => su3Mat v 0 j * conj (su3Mat v 0 j)) su3Haar :=
          ((entry_cont 0 j).mul (Complex.continuous_conj.comp (entry_cont 0 j))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        change (∑ j : Fin 3, ∫ v : G3, su3Mat v 0 j * conj (su3Mat v 0 j) ∂su3Haar) = 1
        rw [← integral_finsetSum _ (fun j _ => hint j)]
        have hunit (v : G3) : ∑ j : Fin 3, su3Mat v 0 j * conj (su3Mat v 0 j) = 1 := by
          have hr : (su3Mat v * star (su3Mat v)) 0 0 = 1 := by
            rw [(su3Mat_unitary v).2]; simp
          simpa [Matrix.mul_apply, Matrix.star_apply] using hr
        simp only [hunit, integral_const, probReal_univ, one_smul]
      have h3 : (3 : ℂ) * E 0 0 = 1 := by
        rw [Fin.sum_univ_three, hall 0 0, hall 0 1, hall 0 2] at hsum
        linear_combination hsum
      change E a b = 1 / 3
      rw [hall a b]
      apply mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0)
      rw [h3]; ring
    · rw [if_neg (by simp [hbd])]
      have h := su3_haar_integral_mul_right
        (fun v : G3 => su3Mat v a b * conj (su3Mat v a d))
        ((entry_cont a b).mul (Complex.continuous_conj.comp (entry_cont a d))) (diagSignG d)
      have hfn : (fun v : G3 => su3Mat (v * diagSignG d) a b * conj (su3Mat (v * diagSignG d) a d)) =
          (fun v : G3 => -(su3Mat v a b * conj (su3Mat v a d))) := by
        funext v
        rw [mul_diagSign_entry, mul_diagSign_entry, if_neg hbd, if_pos rfl]
        simp
      rw [hfn, integral_neg] at h
      have h2 : (2 : ℂ) * (∫ v : G3, su3Mat v a b * conj (su3Mat v a d) ∂su3Haar) = 0 := by
        linear_combination -h
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · rw [if_neg (by simp [hac])]
    have h := integral_mul_left_eq_self (μ := su3Haar)
      (fun v : G3 => su3Mat v a b * conj (su3Mat v c d)) (diagSignG c)
    have hfn : (fun v : G3 => su3Mat (diagSignG c * v) a b * conj (su3Mat (diagSignG c * v) c d)) =
        (fun v : G3 => -(su3Mat v a b * conj (su3Mat v c d))) := by
      funext v
      rw [diagSign_mul_entry, diagSign_mul_entry, if_neg hac, if_pos rfl]
      simp
    rw [hfn, integral_neg] at h
    have h2 : (2 : ℂ) * (∫ v : G3, su3Mat v a b * conj (su3Mat v c d) ∂su3Haar) = 0 := by
      linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Zero Haar mean of `Re Tr(v * A)` on `SU(3)` for every 3×3 complex matrix `A`. -/
theorem su3_haar_re_trace_zero (A : M3) :
    (∫ v : G3, (su3Mat v * A).trace.re ∂su3Haar) = 0 := by
  have hint (a b : Fin 3) : Integrable (fun v : G3 => su3Mat v a b * A b a) su3Haar :=
    ((entry_cont a b).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htr : (∫ v : G3, (su3Mat v * A).trace ∂su3Haar) = 0 := by
    have heq (v : G3) : (su3Mat v * A).trace = ∑ a : Fin 3, ∑ b : Fin 3, su3Mat v a b * A b a := by
      simp [Matrix.trace, Matrix.mul_apply]
    simp_rw [heq]
    rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hint a b))]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_finsetSum _ (fun b _ => hint a b)]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [integral_mul_const, su3_haar_entry_zero, zero_mul]
  have hint_tr : Integrable (fun v : G3 => (su3Mat v * A).trace) su3Haar :=
    ((su3Mat_continuous.mul continuous_const).matrix_trace).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre := Complex.reCLM.integral_comp_comm hint_tr
  simpa [htr] using hre

/-- **Exact `SU(3)` Weingarten Second-Moment Identity:**
For every 3×3 complex matrix `A`,
`∫_{SU(3)} (Re Tr(v * A))² dμ_Haar(v) = (1 / 6) * ‖A‖_F²`. -/
theorem su3_haar_re_trace_sq (A : M3) :
    (∫ v : G3, ((su3Mat v * A).trace.re) ^ 2 ∂su3Haar) = (1 / 6 : ℝ) * ‖A‖ ^ 2 := by
  have htr_cont : Continuous (fun v : G3 => (su3Mat v * A).trace) :=
    (su3Mat_continuous.mul continuous_const).matrix_trace
  have hsq_id (z : ℂ) : z.re ^ 2 = ((z * z).re + (z * conj z).re) / 2 := by
    simp [Complex.mul_re]
    ring
  have hzz : (∫ v : G3, (su3Mat v * A).trace * (su3Mat v * A).trace ∂su3Haar) = 0 := by
    have hexp (v : G3) : (su3Mat v * A).trace * (su3Mat v * A).trace =
        ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (su3Mat v p.1.1 p.1.2 * su3Mat v p.2.1 p.2.2) * (A p.1.2 p.1.1 * A p.2.2 p.2.1) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ (fun p _ =>
      (((entry_cont p.1.1 p.1.2).mul (entry_cont p.2.1 p.2.2)).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [integral_mul_const, su3_haar_entry_mul_zero, zero_mul]
  have hzconj : (∫ v : G3, (su3Mat v * A).trace * conj ((su3Mat v * A).trace) ∂su3Haar) =
      ((1 / 3 : ℝ) * ‖A‖ ^ 2 : ℂ) := by
    have hexp (v : G3) : (su3Mat v * A).trace * conj ((su3Mat v * A).trace) =
        ∑ p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3),
          (su3Mat v p.1.1 p.1.2 * conj (su3Mat v p.2.1 p.2.2)) *
            (A p.1.2 p.1.1 * conj (A p.2.2 p.2.1)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, map_mul,
        Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ (fun p _ =>
      (((entry_cont p.1.1 p.1.2).mul (Complex.continuous_conj.comp (entry_cont p.2.1 p.2.2))).mul
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp_rw [integral_mul_const, su3_haar_entry_conj_mul]
    simp only [Fintype.sum_prod_type, ite_mul, zero_mul]
    have hcollapse :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          if a = c ∧ b = d then (1 / 3 : ℂ) * (A b a * conj (A d c)) else 0) =
        (1 / 3 : ℂ) * ∑ b : Fin 3, ∑ a : Fin 3, ((‖A b a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hinner : (∑ c : Fin 3, ∑ d : Fin 3,
          if a = c ∧ b = d then (1 / 3 : ℂ) * (A b a * conj (A d c)) else 0) =
          (1 / 3 : ℂ) * (A b a * conj (A b a)) := by
        trans ∑ c : Fin 3, if a = c then (1 / 3 : ℂ) * (A b a * conj (A b c)) else 0
        · refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hac : a = c
          · subst hac; simp
          · simp [hac]
        · simp
      rw [hinner, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hcollapse]
    have hf : ((‖A‖ ^ 2 : ℝ) : ℂ) = ∑ b : Fin 3, ∑ a : Fin 3, ((‖A b a‖ ^ 2 : ℝ) : ℂ) := by
      rw [frobenius_norm_sq A]
      push_cast
      rfl
    rw [← hf]
    push_cast
    rfl
  have hint1 : Integrable (fun v : G3 => (su3Mat v * A).trace * (su3Mat v * A).trace) su3Haar :=
    (htr_cont.mul htr_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun v : G3 => (su3Mat v * A).trace * conj ((su3Mat v * A).trace)) su3Haar :=
    (htr_cont.mul (Complex.continuous_conj.comp htr_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre1 : (∫ v : G3, ((su3Mat v * A).trace * (su3Mat v * A).trace).re ∂su3Haar) = 0 := by
    have h := Complex.reCLM.integral_comp_comm hint1
    simpa [hzz] using h
  have hre2 : (∫ v : G3, ((su3Mat v * A).trace * conj ((su3Mat v * A).trace)).re ∂su3Haar) =
      (1 / 3 : ℝ) * ‖A‖ ^ 2 := by
    have h := Complex.reCLM.integral_comp_comm hint2
    change (∫ v : G3, ((su3Mat v * A).trace * conj ((su3Mat v * A).trace)).re ∂su3Haar) =
      (∫ v : G3, (su3Mat v * A).trace * conj ((su3Mat v * A).trace) ∂su3Haar).re at h
    rw [h, hzconj, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hint1_re : Integrable (fun v : G3 => ((su3Mat v * A).trace * (su3Mat v * A).trace).re) su3Haar :=
    (Complex.continuous_re.comp (htr_cont.mul htr_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2_re : Integrable (fun v : G3 => ((su3Mat v * A).trace * conj ((su3Mat v * A).trace)).re) su3Haar :=
    (Complex.continuous_re.comp (htr_cont.mul (Complex.continuous_conj.comp htr_cont))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hsq_id]
  rw [integral_div, integral_add hint1_re hint2_re, hre1, hre2]
  ring

/-! ## Sharp `SU(3)` Trace Lower Bound & Frobenius Chord Diameter `‖u - v‖_F ≤ 3` -/

/-- Purely algebraic sum-of-squares proof that three unit-circle complex numbers with
product `1` satisfy `Re(z₁ + z₂ + z₃) ≥ -3/2`. -/
lemma unit_circle_triple_re_ge (z₁ z₂ z₃ : ℂ)
    (h1 : ‖z₁‖ = 1) (h2 : ‖z₂‖ = 1) (hprod : z₁ * z₂ * z₃ = 1) :
    -(3 / 2 : ℝ) ≤ (z₁ + z₂ + z₃).re := by
  have h1sq : z₁.re ^ 2 + z₁.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) h1
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    nlinarith
  have h2sq : z₂.re ^ 2 + z₂.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) h2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    nlinarith
  have hz1_conj : conj z₁ * z₁ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; norm_num
  have hz2_conj : conj z₂ * z₂ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]; norm_num
  have hz3 : z₃ = conj z₁ * conj z₂ := by
    calc
      z₃ = conj z₂ * (conj z₁ * (z₁ * z₂ * z₃)) := by
            rw [← mul_assoc (conj z₁), ← mul_assoc (conj z₁), hz1_conj, one_mul,
              ← mul_assoc, hz2_conj, one_mul]
      _ = conj z₂ * (conj z₁ * 1) := by rw [hprod]
      _ = conj z₁ * conj z₂ := by ring
  rw [hz3]
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (z₁.re + z₂.re + 1), sq_nonneg (z₁.im - z₂.im)]

private lemma unitary_eigenvalue_norm_one {A : M3} (hU : A ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    {μ : ℂ} (hroot : Polynomial.IsRoot A.charpoly μ) : ‖μ‖ = 1 := by
  have hdet0 : (μ • (1 : M3) - A).det = 0 := by
    have h := Matrix.eval_charpoly A μ
    rw [Polynomial.IsRoot.def] at hroot
    rw [hroot] at h
    have hsc : Matrix.scalar (Fin 3) μ = μ • (1 : M3) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hsc] at h
    exact h.symm
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hAv : A *ᵥ v = μ • v := by
    have hsub : (μ • (1 : M3)) *ᵥ v - A *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec] using hv_eq
    have h1 : (μ • (1 : M3)) *ᵥ v = μ • v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1, sub_eq_zero] at hsub
    exact hsub.symm
  have hinner : dotProduct (star v) v = dotProduct (star (A *ᵥ v)) (A *ᵥ v) := by
    have hl : Aᴴ * A = 1 := hU.1
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hl, Matrix.vecMul_one]
  rw [hAv] at hinner
  have hscale : dotProduct (star (μ • v)) (μ • v) = (conj μ * μ) * dotProduct (star v) v := by
    simp [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hscale] at hinner
  have hv_pos : dotProduct (star v) v ≠ 0 := by
    intro h0
    apply hv_ne
    ext i
    have hre := congrArg Complex.re h0
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
    have hterm (j : Fin 3) : (star (v j) * v j).re = ‖v j‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [hterm] at hre
    have hsq0 : ‖v i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖v j‖)).mp hre i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hconj : conj μ * μ = 1 := by
    have hfac : (conj μ * μ - 1) * dotProduct (star v) v = 0 := by linear_combination -hinner
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hv_pos)
  have hnsq : ‖μ‖ ^ 2 = 1 := by
    have h := congrArg Complex.re hconj
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.one_re] at h
    exact h
  nlinarith [norm_nonneg μ]

/-- **Sharp `SU(3)` Trace Lower Bound:** Every `g ∈ SU(3)` satisfies `Re Tr(g) ≥ -3/2`
(attained at the center elements `ω I₃, ω² I₃`). -/
theorem su3_re_trace_ge_neg_three_halves (g : G3) :
    -(3 / 2 : ℝ) ≤ (su3Mat g).trace.re := by
  let A : M3 := su3Mat g
  have hcard : A.charpoly.roots.card = 3 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]
    simp
  obtain ⟨z₁, z₂, z₃, hroots⟩ : ∃ z₁ z₂ z₃ : ℂ, A.charpoly.roots = {z₁, z₂, z₃} := by
    rcases Multiset.card_eq_three.mp hcard with ⟨z₁, z₂, z₃, h⟩
    exact ⟨z₁, z₂, z₃, h⟩
  have hmem1 : Polynomial.IsRoot A.charpoly z₁ :=
    Polynomial.isRoot_of_mem_roots (by rw [hroots]; simp)
  have hmem2 : Polynomial.IsRoot A.charpoly z₂ :=
    Polynomial.isRoot_of_mem_roots (by rw [hroots]; simp)
  have hn1 : ‖z₁‖ = 1 := unitary_eigenvalue_norm_one (su3Mat_unitary g) hmem1
  have hn2 : ‖z₂‖ = 1 := unitary_eigenvalue_norm_one (su3Mat_unitary g) hmem2
  have htr : A.trace = z₁ + z₂ + z₃ := by
    have h := Matrix.trace_eq_sum_roots_charpoly A
    rw [hroots] at h
    simpa [add_assoc] using h
  have hdet : z₁ * z₂ * z₃ = 1 := by
    have h := Matrix.det_eq_prod_roots_charpoly A
    rw [hroots] at h
    have h1 : A.det = 1 := su3Mat_det g
    rw [h1] at h
    simpa [mul_assoc] using h.symm
  change -(3 / 2 : ℝ) ≤ A.trace.re
  rw [htr]
  exact unit_circle_triple_re_ge z₁ z₂ z₃ hn1 hn2 hdet

/-- **Sharp `SU(3)` Frobenius Diameter:** For all `u, v ∈ SU(3)`, `‖u - v‖_F ≤ 3`
(strictly sharper than the `U(3)` triangle bound `2√3 ≈ 3.464`, and sharp at `u = I, v = ω I`). -/
theorem su3_frobenius_diam_le_three (u v : G3) :
    ‖su3Mat u - su3Mat v‖ ≤ 3 := by
  have hsq : ‖su3Mat u - su3Mat v‖ ^ 2 = 6 - 2 * (su3Mat (u⁻¹ * v)).trace.re := by
    let A : M3 := su3Mat u
    let B : M3 := su3Mat v
    have hfrob : ‖A - B‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j - B i j‖ ^ 2 :=
      frobenius_norm_sq (A - B)
    have htr : ((star A) * B).trace.re = ∑ i : Fin 3, ∑ j : Fin 3, (conj (A j i) * B j i).re := by
      simp [Matrix.trace, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum]
    have hA1 : ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ 2 = 3 := by
      have hrow (i : Fin 3) : ∑ j : Fin 3, ‖A i j‖ ^ 2 = 1 := by
        have h := congrArg (fun M : M3 => (M i i).re) (su3Mat_unitary u).2
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
          Complex.re_sum] at h
        simpa [A, Complex.mul_re, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq] using h
      simp [hrow]
    have hB1 : ∑ i : Fin 3, ∑ j : Fin 3, ‖B i j‖ ^ 2 = 3 := by
      have hrow (i : Fin 3) : ∑ j : Fin 3, ‖B i j‖ ^ 2 = 1 := by
        have h := congrArg (fun M : M3 => (M i i).re) (su3Mat_unitary v).2
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
          Complex.re_sum] at h
        simpa [B, Complex.mul_re, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq] using h
      simp [hrow]
    have hterm (i j : Fin 3) :
        ‖A i j - B i j‖ ^ 2 = ‖A i j‖ ^ 2 + ‖B i j‖ ^ 2 - 2 * (conj (A i j) * B i j).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, Complex.mul_re]
      ring
    change ‖A - B‖ ^ 2 = 6 - 2 * ((star A) * B).trace.re
    rw [hfrob, htr, Finset.sum_comm (f := fun i j => (conj (A j i) * B j i).re)]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hA1, hB1]
    ring
  have htr_ge := su3_re_trace_ge_neg_three_halves (u⁻¹ * v)
  have hle9 : ‖su3Mat u - su3Mat v‖ ^ 2 ≤ 9 := by linarith
  nlinarith [norm_nonneg (su3Mat u - su3Mat v)]

/-- Right- and left-unitary invariance of the Frobenius norm on `M3`. -/
theorem frobenius_norm_mul_unitary (A : M3) (u : G3) :
    ‖A * su3Mat u‖ = ‖A‖ ∧ ‖su3Mat u * A‖ = ‖A‖ := by
  have hsq_eq (X : M3) : ‖X‖ ^ 2 = ((star X) * X).trace.re := by
    rw [frobenius_norm_sq X]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hterm (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    exact hterm (X j i)
  have h1 : ‖A * su3Mat u‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [hsq_eq, hsq_eq]
    have hst : star (A * su3Mat u) * (A * su3Mat u) = star (su3Mat u) * (star A * A) * su3Mat u := by
      simp [Matrix.mul_assoc]
    rw [hst, Matrix.trace_mul_cycle, (su3Mat_unitary u).2, Matrix.one_mul]
  have h2 : ‖su3Mat u * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [hsq_eq, hsq_eq]
    have hst : star (su3Mat u * A) * (su3Mat u * A) = star A * (star (su3Mat u) * su3Mat u) * A := by
      simp [Matrix.mul_assoc]
    rw [hst, (su3Mat_unitary u).1, Matrix.mul_one]
  exact ⟨by nlinarith [norm_nonneg (A * su3Mat u), norm_nonneg A],
    by nlinarith [norm_nonneg (su3Mat u * A), norm_nonneg A]⟩

/-! ## Broken-Model Negative Control -/

/-- Negative control: in `U(3)` (dropping `det = 1`), `-I₃` violates BOTH `Re Tr ≥ -3/2`
and `‖I - (-I)‖_F ≤ 3` (`‖2 I₃‖_F = 2√3 > 3`). -/
theorem neg_ctrl_u3_violates_su3_trace_and_diam :
    ∃ u : UnitaryRepresentation 2, u.val.trace.re < -(3 / 2 : ℝ) ∧ (3 : ℝ) < ‖(1 : M3) - u.val‖ := by
  let A : M3 := -(1 : M3)
  have hU : A ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simp [A]
  refine ⟨⟨A, hU⟩, ?_, ?_⟩
  · have ht : (-(1 : M3)).trace.re = -3 := by simp [Matrix.trace]
    change (-(1 : M3)).trace.re < -(3 / 2 : ℝ)
    linarith
  · have hdiff : (1 : M3) - A = (2 : ℝ) • (1 : M3) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
    change (3 : ℝ) < ‖(1 : M3) - A‖
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h1 : ‖(1 : M3)‖ ^ 2 = 3 := by
      rw [frobenius_norm_sq]
      simp [Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg (1 : M3)]

#print axioms su3_haar_entry_zero
#print axioms su3_haar_entry_conj_mul
#print axioms su3_haar_re_trace_zero
#print axioms su3_haar_re_trace_sq
#print axioms su3_re_trace_ge_neg_three_halves
#print axioms su3_frobenius_diam_le_three
#print axioms neg_ctrl_u3_violates_su3_trace_and_diam

end
end YangMills.SU3Weingarten
