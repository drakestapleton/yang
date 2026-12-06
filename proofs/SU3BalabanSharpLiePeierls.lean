-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import SU3BalabanMultiStepInduct

/-! # Foundational Balaban Lemma #4: First-Principles 8D `SU(3)` Covering, Sharp `2⁴`-Block Axial-Gauge Peierls Bounds, Exact `Q₄` BFS Chord Hessian (`λ_min(H_BFS) > 1/4`), & 9-Clique Fernández–Procacci Polymer Convergence

Upgrades Foundational Balaban Lemmas #1–#3 (`SU3LargeFieldPeierls`, `SU3BalabanBlockStep`,
`SU3BalabanMultiStepInduct`) directly on `PublicWilson.wilsonLaw su3GaugeGroup` in Mathlib Lean 4.
-/

set_option autoImplicit false

namespace YangMills.SU3BalabanSharp

open MeasureTheory Filter Topology Real Set
open YangMills.FundamentalSU3 YangMills.SU3Weingarten
open YangMills.SU3Transfer YangMills.PlaquetteTransfer
open YangMills.SU3Peierls YangMills.SU3BalabanBlock
open YangMills.SU3BalabanMultiStep
open YangMills.WilsonPolymer
open scoped BigOperators Matrix.Norms.Frobenius ComplexConjugate ENNReal

noncomputable section

/-! ## 1. First-Principles 8D Pythagorean Two-Factor `SU(3)` Covering & `su3Haar` Ball Lower Bound -/

/-- Elementary phase-angle quadratic inequality: `2 (1 - cos x) ≤ x²` for all `x : ℝ`. -/
lemma two_mul_one_sub_cos_le_sq (x : ℝ) : 2 * (1 - Real.cos x) ≤ x ^ 2 := by
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (x / 2)
    have h2 := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h1
    linarith
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  linarith

/-- Exact complex unit-phase chord-length identity:
`‖exp(i a) - exp(i b)‖² = 2 (1 - cos(a - b))`. -/
lemma norm_cexp_sub_cexp_sq (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ^ 2 =
      2 * (1 - Real.cos (a - b)) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.sin_sq_add_cos_sq b
  have hsub := Real.cos_sub a b
  linear_combination h1 + h2 + 2 * hsub

/-- Exact polar-chord identity:
`‖r₁ exp(i a) - r₂ exp(i b)‖² = r₁² + r₂² - 2 r₁ r₂ cos(a - b)`. -/
lemma norm_polar_sub_polar_sq (r₁ r₂ a b : ℝ) :
    ‖(r₁ : ℂ) * Complex.exp ((a : ℂ) * Complex.I) -
        (r₂ : ℂ) * Complex.exp ((b : ℂ) * Complex.I)‖ ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (a - b) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    zero_mul, sub_zero, add_zero]
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.sin_sq_add_cos_sq b
  have hsub := Real.cos_sub a b
  linear_combination r₁ ^ 2 * h1 + r₂ ^ 2 * h2 + 2 * r₁ * r₂ * hsub

/-- Wrap any real angle `x` into `[0, 2π)` modulo `2π`. -/
def wrap2pi (x : ℝ) : ℝ :=
  x - (Int.floor (x / (2 * Real.pi)) : ℝ) * (2 * Real.pi)

lemma wrap2pi_nonneg (x : ℝ) : 0 ≤ wrap2pi x := by
  unfold wrap2pi
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hfl : (Int.floor (x / (2 * Real.pi)) : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
  have hmul := mul_le_mul_of_nonneg_right hfl h2pi.le
  rw [div_mul_cancel₀ _ h2pi.ne'] at hmul
  linarith

lemma wrap2pi_lt (x : ℝ) : wrap2pi x < 2 * Real.pi := by
  unfold wrap2pi
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hfl : x / (2 * Real.pi) < (Int.floor (x / (2 * Real.pi)) : ℝ) + 1 := Int.lt_floor_add_one _
  have hmul := mul_lt_mul_of_pos_right hfl h2pi
  rw [div_mul_cancel₀ _ h2pi.ne'] at hmul
  linarith

lemma cexp_wrap2pi (x : ℝ) :
    Complex.exp ((wrap2pi x : ℂ) * Complex.I) = Complex.exp ((x : ℂ) * Complex.I) := by
  unfold wrap2pi
  set k : ℤ := Int.floor (x / (2 * Real.pi))
  have hrew : (((x - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      (x : ℂ) * Complex.I - (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hrew, Complex.exp_sub]
  have h1 : Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I k
  rw [h1, div_one]

/-- Helper: `‖su3Mat g - su3Mat h‖² = 6 - 2 Re Tr(g^* h)` for any `g, h ∈ SU(3)`. -/
lemma frob_sub_sq_eq_six_sub_two_re_trace (g h : G3) :
    ‖su3Mat g - su3Mat h‖ ^ 2 = 6 - 2 * (star (su3Mat g) * su3Mat h).trace.re := by
  have htr : ‖su3Mat g - su3Mat h‖ ^ 2 = (star (su3Mat g - su3Mat h) * (su3Mat g - su3Mat h)).trace.re := by
    rw [Matrix.frobenius_norm_def]
    have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖(su3Mat g - su3Mat h) i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
    simp only [Real.rpow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
      Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [htr]
  have hg : star (su3Mat g) * su3Mat g = 1 := g.val.prop.1
  have hh : star (su3Mat h) * su3Mat h = 1 := h.val.prop.1
  have hexp : star (su3Mat g - su3Mat h) * (su3Mat g - su3Mat h) =
      2 • (1 : M3) - star (su3Mat g) * su3Mat h - star (su3Mat h) * su3Mat g := by
    rw [star_sub, sub_mul, mul_sub, mul_sub, hg, hh, two_nsmul]
    abel
  rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  have hconj : (star (su3Mat h) * su3Mat g).trace.re = (star (su3Mat g) * su3Mat h).trace.re := by
    have hst : star (star (su3Mat g) * su3Mat h) = star (su3Mat h) * su3Mat g := by
      rw [star_mul, star_star]
    rw [← hst]
    change (Matrix.conjTranspose (star (su3Mat g) * su3Mat h)).trace.re = _
    rw [Matrix.trace_conjTranspose]; rfl
  simp only [Complex.sub_re, hconj, nsmul_eq_mul, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  norm_num; ring

/-- Right multiplication by `g ∈ SU(3)` preserves Frobenius norm. -/
lemma frob_norm_mul_right_su3' (A : M3) (g : G3) : ‖A * su3Mat g‖ = ‖A‖ := by
  have hst (M : M3) : ‖star M‖ = ‖M‖ := by
    rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.star_apply]
  rw [← hst (A * su3Mat g), star_mul]
  have hgi : star (su3Mat g) = su3Mat g⁻¹ := rfl
  rw [hgi, frob_norm_mul_left_su3, hst]

/-- Triangle inequality for Frobenius distance of `SU(3)` products:
`‖A₁ B₁ - A₂ B₂‖ ≤ ‖A₁ - A₂‖ + ‖B₁ - B₂‖`. -/
lemma frob_mul_sub_mul_le (A₁ A₂ B₁ B₂ : G3) :
    ‖su3Mat (A₁ * B₁) - su3Mat (A₂ * B₂)‖ ≤
      ‖su3Mat A₁ - su3Mat A₂‖ + ‖su3Mat B₁ - su3Mat B₂‖ := by
  have hsplit : su3Mat (A₁ * B₁) - su3Mat (A₂ * B₂) =
      (su3Mat A₁ - su3Mat A₂) * su3Mat B₁ + su3Mat A₂ * (su3Mat B₁ - su3Mat B₂) := by
    change su3Mat A₁ * su3Mat B₁ - su3Mat A₂ * su3Mat B₂ = _
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (by rw [frob_norm_mul_right_su3', frob_norm_mul_left_su3])

/-- Helper: build a `3 × 3` complex matrix via direct pattern matching (fast `rfl` entry reduction). -/
def mkM3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) : M3 :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22

/-- Maximal-torus diagonal element `diag(e^{i(s+d)}, e^{i(s-d)}, e^{-2is}) ∈ SU(3)`. -/
def su3DiagT (s d : ℝ) : G3 :=
  let e0 : ℂ := Complex.exp (((s + d : ℝ) : ℂ) * Complex.I)
  let e1 : ℂ := Complex.exp (((s - d : ℝ) : ℂ) * Complex.I)
  let e2 : ℂ := Complex.exp (((-2 * s : ℝ) : ℂ) * Complex.I)
  let M : M3 := mkM3 e0 0 0 0 e1 0 0 0 e2
  have hunit (z : ℝ) : Complex.exp ((z : ℂ) * Complex.I) * star (Complex.exp ((z : ℂ) * Complex.I)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  ⟨⟨M, by
    rw [Matrix.mem_unitaryGroup_iff]
    change M * star M = 1
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp only [M, mkM3, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply,
        Fin.isValue, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, star_zero, mul_zero, zero_mul, add_zero, zero_add]
    · exact hunit (s + d)
    · exact hunit (s - d)
    · exact hunit (-2 * s)⟩, by
    show M.det = 1
    rw [Matrix.det_fin_three]
    dsimp [M, mkM3, e0, e1, e2]
    simp only [mul_zero, zero_mul, sub_zero, add_zero]
    rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : ((s + d : ℝ) : ℂ) * Complex.I + (((s - d : ℝ) : ℂ) * Complex.I +
        ((-2 * s : ℝ) : ℂ) * Complex.I) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]⟩

/-- Elementary `(1, 2)`-plane real rotation `R₁₂(t) ∈ SO(3) ⊂ SU(3)`. -/
def su3Rot12 (t : ℝ) : G3 :=
  let c : ℂ := (Real.cos t : ℂ)
  let s : ℂ := (Real.sin t : ℂ)
  let M : M3 := mkM3 1 0 0 0 c (-s) 0 s c
  have hsc : c * c + s * s = 1 := by
    have h : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
      have := Real.sin_sq_add_cos_sq t; linarith
    dsimp [c, s]; exact_mod_cast h
  ⟨⟨M, by
    rw [Matrix.mem_unitaryGroup_iff]
    change M * star M = 1
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    have hc : star c = c := Complex.conj_ofReal _
    have hs : star s = s := Complex.conj_ofReal _
    fin_cases i <;> fin_cases j <;>
      simp only [M, mkM3, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply,
        Fin.isValue, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, star_zero, star_one, star_neg, hc, hs,
        mul_zero, zero_mul, mul_one, add_zero, zero_add] <;>
      first | rfl | linear_combination hsc | ring⟩, by
    show M.det = 1
    rw [Matrix.det_fin_three]
    dsimp [M, mkM3]
    linear_combination hsc⟩

/-- Elementary `(0, 1)`-plane real rotation `R₀₁(t) ∈ SO(3) ⊂ SU(3)`. -/
def su3Rot01 (t : ℝ) : G3 :=
  let c : ℂ := (Real.cos t : ℂ)
  let s : ℂ := (Real.sin t : ℂ)
  let M : M3 := mkM3 c (-s) 0 s c 0 0 0 1
  have hsc : c * c + s * s = 1 := by
    have h : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
      have := Real.sin_sq_add_cos_sq t; linarith
    dsimp [c, s]; exact_mod_cast h
  ⟨⟨M, by
    rw [Matrix.mem_unitaryGroup_iff]
    change M * star M = 1
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    have hc : star c = c := Complex.conj_ofReal _
    have hs : star s = s := Complex.conj_ofReal _
    fin_cases i <;> fin_cases j <;>
      simp only [M, mkM3, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply,
        Fin.isValue, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, star_zero, star_one, star_neg, hc, hs,
        mul_zero, zero_mul, mul_one, add_zero, zero_add] <;>
      first | rfl | linear_combination hsc | ring⟩, by
    show M.det = 1
    rw [Matrix.det_fin_three]
    dsimp [M, mkM3]
    linear_combination hsc⟩

/-- Factor A of the 8D `SU(3)` parametrization: `su3FactorA s d t₁ t₂ = T(s+d, s-d) · R₁₂(t₂) · R₀₁(t₁) ∈ SU(3)`. -/
def su3FactorA (s d t₁ t₂ : ℝ) : G3 :=
  su3DiagT s d * (su3Rot12 t₂ * su3Rot01 t₁)

/-- Factor B of the 8D `SU(3)` parametrization (centered-phase `U(2)` block with `det = 1`). -/
def su3FactorB (c φ bt gt : ℝ) : G3 :=
  let cp : ℂ := (Real.cos φ : ℂ)
  let sp : ℂ := (Real.sin φ : ℂ)
  let ec : ℂ := Complex.exp ((c : ℂ) * Complex.I)
  let eb1 : ℂ := Complex.exp (((bt - c / 2 : ℝ) : ℂ) * Complex.I)
  let eg2 : ℂ := Complex.exp (((-(gt + c / 2) : ℝ) : ℂ) * Complex.I)
  let eg1 : ℂ := Complex.exp (((gt - c / 2 : ℝ) : ℂ) * Complex.I)
  let eb2 : ℂ := Complex.exp (((-(bt + c / 2) : ℝ) : ℂ) * Complex.I)
  let M : M3 := mkM3 ec 0 0 0 (cp * eb1) (-(sp * eg2)) 0 (sp * eg1) (cp * eb2)
  have hunit (z : ℝ) : Complex.exp ((z : ℂ) * Complex.I) * star (Complex.exp ((z : ℂ) * Complex.I)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hsc : cp * cp + sp * sp = 1 := by
    have h : Real.cos φ * Real.cos φ + Real.sin φ * Real.sin φ = 1 := by
      have := Real.sin_sq_add_cos_sq φ; linarith
    dsimp [cp, sp]; exact_mod_cast h
  have hstar_cexp (z : ℝ) : conj (Complex.exp ((z : ℂ) * Complex.I)) = Complex.exp (((-z : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
  have hdet1 : ec * (eb1 * eb2) = 1 := by
    dsimp [ec, eb1, eb2]; rw [← Complex.exp_add, ← Complex.exp_add]
    have h0 : (c : ℂ) * Complex.I + (((bt - c / 2 : ℝ) : ℂ) * Complex.I +
        ((-(bt + c / 2) : ℝ) : ℂ) * Complex.I) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  have hdet2 : ec * (eg1 * eg2) = 1 := by
    dsimp [ec, eg1, eg2]; rw [← Complex.exp_add, ← Complex.exp_add]
    have h0 : (c : ℂ) * Complex.I + (((gt - c / 2 : ℝ) : ℂ) * Complex.I +
        ((-(gt + c / 2) : ℝ) : ℂ) * Complex.I) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  have hcross : eb1 * star eg1 = eg2 * star eb2 := by
    dsimp [eb1, eg1, eg2, eb2]
    change Complex.exp _ * conj (Complex.exp _) = Complex.exp _ * conj (Complex.exp _)
    rw [hstar_cexp, hstar_cexp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  ⟨⟨M, by
    rw [Matrix.mem_unitaryGroup_iff]
    change M * star M = 1
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    have hcp : star cp = cp := Complex.conj_ofReal _
    have hsp : star sp = sp := Complex.conj_ofReal _
    have hu_c : ec * star ec = 1 := hunit c
    have hu_b1 : eb1 * star eb1 = 1 := hunit (bt - c / 2)
    have hu_b2 : eb2 * star eb2 = 1 := hunit (-(bt + c / 2))
    have hu_g1 : eg1 * star eg1 = 1 := hunit (gt - c / 2)
    have hu_g2 : eg2 * star eg2 = 1 := hunit (-(gt + c / 2))
    have hcross' : eg1 * star eb1 = eb2 * star eg2 := by
      have := congrArg star hcross
      simpa [star_mul, star_star] using this
    fin_cases i <;> fin_cases j <;>
      simp only [M, mkM3, Matrix.of_apply, Matrix.star_apply, Matrix.one_apply,
        Fin.isValue, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, star_zero, star_neg, star_mul, hcp, hsp,
        mul_zero, zero_mul, add_zero, zero_add]
    · exact hu_c
    · calc cp * eb1 * (star eb1 * cp) + -(sp * eg2) * -(star eg2 * sp)
          = cp * cp * (eb1 * star eb1) + sp * sp * (eg2 * star eg2) := by ring
        _ = 1 := by rw [hu_b1, hu_g2]; linear_combination hsc
    · calc cp * eb1 * (star eg1 * sp) + -(sp * eg2) * (star eb2 * cp)
          = cp * sp * (eb1 * star eg1 - eg2 * star eb2) := by ring
        _ = 0 := by rw [hcross, sub_self, mul_zero]
    · calc sp * eg1 * (star eb1 * cp) + cp * eb2 * -(star eg2 * sp)
          = cp * sp * (eg1 * star eb1 - eb2 * star eg2) := by ring
        _ = 0 := by rw [hcross', sub_self, mul_zero]
    · calc sp * eg1 * (star eg1 * sp) + cp * eb2 * (star eb2 * cp)
          = sp * sp * (eg1 * star eg1) + cp * cp * (eb2 * star eb2) := by ring
        _ = 1 := by rw [hu_g1, hu_b2]; linear_combination hsc⟩, by
    show M.det = 1
    rw [Matrix.det_fin_three]
    dsimp [M, mkM3]
    calc ec * (cp * eb1) * (cp * eb2) - ec * -(sp * eg2) * (sp * eg1) -
            0 * 0 * (cp * eb2) + 0 * -(sp * eg2) * 0 + 0 * 0 * (sp * eg1) - 0 * (cp * eb1) * 0
        = cp * cp * (ec * (eb1 * eb2)) + sp * sp * (ec * (eg1 * eg2)) := by ring
      _ = 1 := by rw [hdet1, hdet2]; linear_combination hsc⟩

/-- Explicit entry formula for `su3Mat (su3FactorA a b u v)`. -/
lemma su3FactorA_entries (a b u v : ℝ) :
    su3Mat (su3FactorA a b u v) =
      mkM3
        (Complex.exp (((a + b : ℝ) : ℂ) * Complex.I) * (Real.cos u : ℂ))
        (-(Complex.exp (((a + b : ℝ) : ℂ) * Complex.I) * (Real.sin u : ℂ)))
        0
        (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) * ((Real.sin u : ℂ) * (Real.cos v : ℂ)))
        (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) * ((Real.cos u : ℂ) * (Real.cos v : ℂ)))
        (-(Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) * (Real.sin v : ℂ)))
        (Complex.exp (((-2 * a : ℝ) : ℂ) * Complex.I) * ((Real.sin u : ℂ) * (Real.sin v : ℂ)))
        (Complex.exp (((-2 * a : ℝ) : ℂ) * Complex.I) * ((Real.cos u : ℂ) * (Real.sin v : ℂ)))
        (Complex.exp (((-2 * a : ℝ) : ℂ) * Complex.I) * (Real.cos v : ℂ)) := by
  ext i j
  change (su3Mat (su3DiagT a b) * (su3Mat (su3Rot12 v) * su3Mat (su3Rot01 u))) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [su3DiagT, su3Rot12, su3Rot01, su3Mat, mkM3, Matrix.of_apply,
      Fin.isValue, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add] <;>
    ring

/-- Bundled 8-angle coordinates on the compact `SU(3)` parameter box. -/
structure Su3Params8 where
  s : ℝ
  d : ℝ
  t₁ : ℝ
  t₂ : ℝ
  c : ℝ
  φ : ℝ
  bt : ℝ
  gt : ℝ
  hs : 0 ≤ s ∧ s ≤ 2 * Real.pi
  hd : 0 ≤ d ∧ d ≤ Real.pi
  ht₁ : 0 ≤ t₁ ∧ t₁ ≤ Real.pi / 2
  ht₂ : 0 ≤ t₂ ∧ t₂ ≤ Real.pi / 2
  hc : 0 ≤ c ∧ c ≤ 2 * Real.pi / 3
  hφ : 0 ≤ φ ∧ φ ≤ Real.pi / 2
  hbt : 0 ≤ bt ∧ bt ≤ 2 * Real.pi
  hgt : 0 ≤ gt ∧ gt ≤ 2 * Real.pi

/-- **Theorem 1A (Exact 8D Two-Factor Surjectivity onto `SU(3)`):**
EVERY `u ∈ SU(3)` lies in the image of the compact 8-dimensional box `Su3Params8` under
`p ↦ su3FactorA p.s p.d p.t₁ p.t₂ * su3FactorB p.c p.φ p.bt p.gt`! -/
theorem su3_two_factor_surjective (u : G3) :
    ∃ p : Su3Params8, u = su3FactorA p.s p.d p.t₁ p.t₂ * su3FactorB p.c p.φ p.bt p.gt := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- Step 1: Polar decomposition of column 0 of `u`
  let z0 : ℂ := su3Mat u 0 0
  let z1 : ℂ := su3Mat u 1 0
  let z2 : ℂ := su3Mat u 2 0
  let r0 : ℝ := ‖z0‖
  let r1 : ℝ := ‖z1‖
  let r2 : ℝ := ‖z2‖
  have hcol0_sq : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 = 1 := by
    have hu_mat : star (su3Mat u) * su3Mat u = 1 := u.val.prop.1
    have hu := congrFun (congrFun hu_mat 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_three] at hu
    have hre := congrArg Complex.re hu
    simp only [Matrix.star_apply, Matrix.one_apply_eq, Complex.add_re, Complex.one_re, Complex.star_def] at hre
    have hterm (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    change (conj z0 * z0).re + (conj z1 * z1).re + (conj z2 * z2).re = 1 at hre
    rw [hterm z0, hterm z1, hterm z2] at hre
    exact hre
  have hr0_nn : 0 ≤ r0 := norm_nonneg _
  have hr1_nn : 0 ≤ r1 := norm_nonneg _
  have hr2_nn : 0 ≤ r2 := norm_nonneg _
  have hr0_le1 : r0 ≤ 1 := by nlinarith [sq_nonneg r1, sq_nonneg r2]
  let t₁ : ℝ := Real.arccos r0
  have ht1_mem : 0 ≤ t₁ ∧ t₁ ≤ Real.pi / 2 :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hr0_nn⟩
  have hcos_t1 : Real.cos t₁ = r0 := Real.cos_arccos (by linarith) hr0_le1
  have hsin_t1 : Real.sin t₁ = Real.sqrt (r1 ^ 2 + r2 ^ 2) := by
    rw [Real.sin_arccos]; congr 1; linarith
  let r12 : ℝ := Real.sqrt (r1 ^ 2 + r2 ^ 2)
  let t₂ : ℝ := if r12 = 0 then 0 else Real.arccos (r1 / r12)
  have ht2_mem : 0 ≤ t₂ ∧ t₂ ≤ Real.pi / 2 := by
    dsimp [t₂]; split_ifs
    · exact ⟨le_rfl, by positivity⟩
    · exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (div_nonneg hr1_nn (Real.sqrt_nonneg _))⟩
  have hsin_cos_t2 : Real.sin t₁ * Real.cos t₂ = r1 := by
    rw [hsin_t1]
    change r12 * Real.cos t₂ = r1
    by_cases h0 : r12 = 0
    · have hr12sq : r1 ^ 2 + r2 ^ 2 = 0 := by
        have := congrArg (· ^ 2) h0
        rwa [Real.sq_sqrt (by positivity), zero_pow (by decide)] at this
      have hr10 : r1 = 0 := by nlinarith [sq_nonneg r1, sq_nonneg r2]
      rw [h0, zero_mul, hr10]
    · have hr12_pos : 0 < r12 := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hdiv_le : r1 / r12 ≤ 1 := by
        rw [div_le_one hr12_pos]
        have hle : r1 ^ 2 ≤ r12 ^ 2 := by rw [Real.sq_sqrt (by positivity)]; nlinarith
        nlinarith [Real.sqrt_nonneg (r1 ^ 2 + r2 ^ 2)]
      simp only [t₂, h0, ↓reduceIte]
      rw [Real.cos_arccos (by linarith [div_nonneg hr1_nn hr12_pos.le]) hdiv_le, mul_div_cancel₀ _ h0]
  have hsin_sin_t2 : Real.sin t₁ * Real.sin t₂ = r2 := by
    rw [hsin_t1]
    change r12 * Real.sin t₂ = r2
    by_cases h0 : r12 = 0
    · have hr12sq : r1 ^ 2 + r2 ^ 2 = 0 := by
        have := congrArg (· ^ 2) h0
        rwa [Real.sq_sqrt (by positivity), zero_pow (by decide)] at this
      have hr20 : r2 = 0 := by nlinarith [sq_nonneg r1, sq_nonneg r2]
      rw [h0, zero_mul, hr20]
    · have hr12_pos : 0 < r12 := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      simp only [t₂, h0, ↓reduceIte]
      rw [Real.sin_arccos]
      have hsq : 1 - (r1 / r12) ^ 2 = (r2 / r12) ^ 2 := by
        have hr12sq : r12 ^ 2 = r1 ^ 2 + r2 ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [h0]; linarith
      rw [hsq, Real.sqrt_sq (div_nonneg hr2_nn hr12_pos.le), mul_div_cancel₀ _ h0]
  let a0 : ℝ := wrap2pi (Complex.arg z0)
  let a1 : ℝ := wrap2pi (Complex.arg z1)
  let a2 : ℝ := wrap2pi (Complex.arg z2)
  have hz_polar (z : ℂ) : (‖z‖ : ℂ) * Complex.exp ((wrap2pi (Complex.arg z) : ℂ) * Complex.I) = z := by
    rw [cexp_wrap2pi]; exact Complex.norm_mul_exp_arg_mul_I z
  let k : ℤ := Int.floor ((a0 + a1 + a2) / (2 * Real.pi))
  let a0' : ℝ := a0 - (k : ℝ) * (2 * Real.pi)
  let c : ℝ := (a0' + a1 + a2) / 3
  have hc_mem : 0 ≤ c ∧ c ≤ 2 * Real.pi / 3 := by
    have hfl1 : (k : ℝ) ≤ (a0 + a1 + a2) / (2 * Real.pi) := Int.floor_le _
    have hfl2 : (a0 + a1 + a2) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hm1 := mul_le_mul_of_nonneg_right hfl1 h2pi_pos.le
    have hm2 := mul_lt_mul_of_pos_right hfl2 h2pi_pos
    rw [div_mul_cancel₀ _ h2pi_pos.ne'] at hm1 hm2
    dsimp [c, a0']; constructor <;> linarith
  let p : ℝ := a0' - c
  let q : ℝ := a1 - c
  let d0 : ℝ := wrap2pi ((p - q) / 2)
  let s0 : ℝ := (p + q) / 2
  let d : ℝ := if d0 < Real.pi then d0 else d0 - Real.pi
  let s : ℝ := if d0 < Real.pi then wrap2pi s0 else wrap2pi (s0 + Real.pi)
  have hd_mem : 0 ≤ d ∧ d ≤ Real.pi := by
    dsimp [d]; split_ifs with hlt
    · exact ⟨wrap2pi_nonneg _, hlt.le⟩
    · exact ⟨by linarith, by linarith [wrap2pi_lt ((p - q) / 2)]⟩
  have hs_mem : 0 ≤ s ∧ s ≤ 2 * Real.pi := by
    dsimp [s]; split_ifs
    · exact ⟨wrap2pi_nonneg _, (wrap2pi_lt _).le⟩
    · exact ⟨wrap2pi_nonneg _, (wrap2pi_lt _).le⟩
  have hcexp_s_add_d : Complex.exp (((s + d : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((p : ℂ) * Complex.I) := by
    have hshift : Complex.exp (((s + d : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((s0 + d0 : ℝ) : ℂ) * Complex.I) := by
      dsimp [s, d]; split_ifs
      · rw [show ((wrap2pi s0 + d0 : ℝ) : ℂ) * Complex.I =
            (wrap2pi s0 : ℂ) * Complex.I + (d0 : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_add, cexp_wrap2pi, ← Complex.exp_add]
        congr 1; push_cast; ring
      · rw [show ((wrap2pi (s0 + Real.pi) + (d0 - Real.pi) : ℝ) : ℂ) * Complex.I =
            (wrap2pi (s0 + Real.pi) : ℂ) * Complex.I + ((d0 - Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_add, cexp_wrap2pi, ← Complex.exp_add]
        congr 1; push_cast; ring
    rw [hshift]
    rw [show ((s0 + d0 : ℝ) : ℂ) * Complex.I =
          (s0 : ℂ) * Complex.I + (d0 : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, show d0 = wrap2pi ((p - q) / 2) from rfl, cexp_wrap2pi, ← Complex.exp_add]
    congr 1; dsimp [s0]; push_cast; ring
  have hcexp_s_sub_d : Complex.exp (((s - d : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((q : ℂ) * Complex.I) := by
    have hshift : Complex.exp (((s - d : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((s0 - d0 : ℝ) : ℂ) * Complex.I) := by
      dsimp [s, d]; split_ifs
      · rw [show ((wrap2pi s0 - d0 : ℝ) : ℂ) * Complex.I =
            (wrap2pi s0 : ℂ) * Complex.I - (d0 : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_sub, cexp_wrap2pi, ← Complex.exp_sub]
        congr 1; push_cast; ring
      · rw [show ((wrap2pi (s0 + Real.pi) - (d0 - Real.pi) : ℝ) : ℂ) * Complex.I =
            (wrap2pi (s0 + Real.pi) : ℂ) * Complex.I - ((d0 - Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_sub, cexp_wrap2pi, ← Complex.exp_sub,
          show (((s0 + Real.pi : ℝ) : ℂ) * Complex.I - ((d0 - Real.pi : ℝ) : ℂ) * Complex.I) =
            ((s0 - d0 : ℝ) : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hshift]
    rw [show ((s0 - d0 : ℝ) : ℂ) * Complex.I =
          (s0 : ℂ) * Complex.I - (d0 : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub, show d0 = wrap2pi ((p - q) / 2) from rfl, cexp_wrap2pi, ← Complex.exp_sub]
    congr 1; dsimp [s0]; push_cast; ring
  have hcexp_neg2s : Complex.exp (((-2 * s : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((a2 - c : ℝ) : ℂ) * Complex.I) := by
    have hprod : Complex.exp (((s + d : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((s - d : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-2 * s : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have h0 : ((s + d : ℝ) : ℂ) * Complex.I + ((s - d : ℝ) : ℂ) * Complex.I +
          ((-2 * s : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    rw [hcexp_s_add_d, hcexp_s_sub_d] at hprod
    have hsum : p + q + (a2 - c) = 0 := by dsimp [p, q, c]; ring
    have hprod2 : Complex.exp ((p : ℂ) * Complex.I) * Complex.exp ((q : ℂ) * Complex.I) *
        Complex.exp (((a2 - c : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have h0 : (p : ℂ) * Complex.I + (q : ℂ) * Complex.I + ((a2 - c : ℝ) : ℂ) * Complex.I = 0 := by
        have := congrArg (fun x : ℝ => (x : ℂ) * Complex.I) hsum
        simpa [add_mul] using this
      rw [h0, Complex.exp_zero]
    have hne : Complex.exp ((p : ℂ) * Complex.I) * Complex.exp ((q : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    exact mul_left_cancel₀ hne (hprod.trans hprod2.symm)
  -- Step 2: Check column 0 of `A := su3FactorA s d t₁ t₂`
  let A : G3 := su3FactorA s d t₁ t₂
  let ec : ℂ := Complex.exp ((c : ℂ) * Complex.I)
  have hAmat := su3FactorA_entries s d t₁ t₂
  have hcolA0 : su3Mat A 0 0 * ec = z0 := by
    have hA00 : su3Mat A 0 0 = Complex.exp (((s + d : ℝ) : ℂ) * Complex.I) * (Real.cos t₁ : ℂ) := by
      dsimp [A]; rw [hAmat]; rfl
    rw [hA00, hcexp_s_add_d, hcos_t1]
    have hexp : Complex.exp ((p : ℂ) * Complex.I) * ec = Complex.exp ((a0 : ℂ) * Complex.I) := by
      dsimp [ec, p, a0']
      rw [← Complex.exp_add, show (((a0 - (k : ℝ) * (2 * Real.pi) - c : ℝ) : ℂ) * Complex.I + (c : ℂ) * Complex.I) =
          (a0 : ℂ) * Complex.I - (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    calc Complex.exp ((p : ℂ) * Complex.I) * (r0 : ℂ) * ec
        = (r0 : ℂ) * (Complex.exp ((p : ℂ) * Complex.I) * ec) := by ring
      _ = (r0 : ℂ) * Complex.exp ((a0 : ℂ) * Complex.I) := by rw [hexp]
      _ = z0 := hz_polar z0
  have hcolA1 : su3Mat A 1 0 * ec = z1 := by
    have hA10 : su3Mat A 1 0 = Complex.exp (((s - d : ℝ) : ℂ) * Complex.I) *
        ((Real.sin t₁ : ℂ) * (Real.cos t₂ : ℂ)) := by
      dsimp [A]; rw [hAmat]; rfl
    rw [hA10, hcexp_s_sub_d]
    have hsc1 : (Real.sin t₁ : ℂ) * (Real.cos t₂ : ℂ) = (r1 : ℂ) := by exact_mod_cast hsin_cos_t2
    rw [hsc1]
    have hexp : Complex.exp ((q : ℂ) * Complex.I) * ec = Complex.exp ((a1 : ℂ) * Complex.I) := by
      dsimp [ec, q]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp ((q : ℂ) * Complex.I) * (r1 : ℂ) * ec
        = (r1 : ℂ) * (Complex.exp ((q : ℂ) * Complex.I) * ec) := by ring
      _ = (r1 : ℂ) * Complex.exp ((a1 : ℂ) * Complex.I) := by rw [hexp]
      _ = z1 := hz_polar z1
  have hcolA2 : su3Mat A 2 0 * ec = z2 := by
    have hA20 : su3Mat A 2 0 = Complex.exp (((-2 * s : ℝ) : ℂ) * Complex.I) *
        ((Real.sin t₁ : ℂ) * (Real.sin t₂ : ℂ)) := by
      dsimp [A]; rw [hAmat]; rfl
    rw [hA20, hcexp_neg2s]
    have hsc2 : (Real.sin t₁ : ℂ) * (Real.sin t₂ : ℂ) = (r2 : ℂ) := by exact_mod_cast hsin_sin_t2
    rw [hsc2]
    have hexp : Complex.exp (((a2 - c : ℝ) : ℂ) * Complex.I) * ec = Complex.exp ((a2 : ℂ) * Complex.I) := by
      dsimp [ec]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (((a2 - c : ℝ) : ℂ) * Complex.I) * (r2 : ℂ) * ec
        = (r2 : ℂ) * (Complex.exp (((a2 - c : ℝ) : ℂ) * Complex.I) * ec) := by ring
      _ = (r2 : ℂ) * Complex.exp ((a2 : ℂ) * Complex.I) := by rw [hexp]
      _ = z2 := hz_polar z2
  -- Step 3: Set `V := A⁻¹ * u ∈ SU(3)` and show col 0 & row 0 are `(ec, 0, 0)`
  let V : G3 := A⁻¹ * u
  have hVcol0 (i : Fin 3) : su3Mat V i 0 = if i = 0 then ec else 0 := by
    have hprod : su3Mat V i 0 = star (su3Mat A 0 i) * z0 + star (su3Mat A 1 i) * z1 +
        star (su3Mat A 2 i) * z2 := by
      change (star (su3Mat A) * su3Mat u) i 0 = _
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.star_apply]; rfl
    rw [hprod, ← hcolA0, ← hcolA1, ← hcolA2]
    have hA_mat : star (su3Mat A) * su3Mat A = 1 := A.val.prop.1
    have horth := congrFun (congrFun hA_mat i) 0
    rw [Matrix.mul_apply, Fin.sum_univ_three] at horth
    simp only [Matrix.star_apply, Matrix.one_apply] at horth
    have hfac : star (su3Mat A 0 i) * (su3Mat A 0 0 * ec) +
        star (su3Mat A 1 i) * (su3Mat A 1 0 * ec) +
        star (su3Mat A 2 i) * (su3Mat A 2 0 * ec) =
        (star (su3Mat A 0 i) * su3Mat A 0 0 + star (su3Mat A 1 i) * su3Mat A 1 0 +
          star (su3Mat A 2 i) * su3Mat A 2 0) * ec := by ring
    rw [hfac, horth]
    split_ifs <;> simp
  have hV_mat1 : star (su3Mat V) * su3Mat V = 1 := V.val.prop.1
  have hV_mat2 : su3Mat V * star (su3Mat V) = 1 := V.val.prop.2
  have hVrow0_sq : ‖su3Mat V 0 0‖ ^ 2 + ‖su3Mat V 0 1‖ ^ 2 + ‖su3Mat V 0 2‖ ^ 2 = 1 := by
    have hV2 := congrFun (congrFun hV_mat2 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_three] at hV2
    have hre := congrArg Complex.re hV2
    simp only [Matrix.star_apply, Matrix.one_apply_eq, Complex.add_re, Complex.one_re, Complex.star_def] at hre
    have hterm (z : ℂ) : (z * conj z).re = ‖z‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    change (su3Mat V 0 0 * conj (su3Mat V 0 0)).re + (su3Mat V 0 1 * conj (su3Mat V 0 1)).re +
      (su3Mat V 0 2 * conj (su3Mat V 0 2)).re = 1 at hre
    rw [hterm, hterm, hterm] at hre
    exact hre
  have hV00 : su3Mat V 0 0 = ec := by simpa using hVcol0 0
  have hV10 : su3Mat V 1 0 = 0 := by simpa using hVcol0 1
  have hV20 : su3Mat V 2 0 = 0 := by simpa using hVcol0 2
  have hnorm_ec : ‖ec‖ = 1 := Complex.norm_exp_ofReal_mul_I c
  have hV01 : su3Mat V 0 1 = 0 := by
    rw [hV00, hnorm_ec, one_pow] at hVrow0_sq
    exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖su3Mat V 0 1‖, sq_nonneg ‖su3Mat V 0 2‖])
  have hV02 : su3Mat V 0 2 = 0 := by
    rw [hV00, hnorm_ec, one_pow] at hVrow0_sq
    exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖su3Mat V 0 1‖, sq_nonneg ‖su3Mat V 0 2‖])
  -- Step 4: Polar decomposition of the lower-right `2 × 2` block of `V`
  let w00 : ℂ := su3Mat V 1 1
  let w10 : ℂ := su3Mat V 2 1
  let w01 : ℂ := su3Mat V 1 2
  let w11 : ℂ := su3Mat V 2 2
  have hcol1_sq : ‖w00‖ ^ 2 + ‖w10‖ ^ 2 = 1 := by
    have h1 := congrFun (congrFun hV_mat1 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h1
    have hre := congrArg Complex.re h1
    simp only [Matrix.star_apply, Matrix.one_apply_eq, Complex.add_re, Complex.one_re, Complex.star_def] at hre
    have hterm (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    change (conj (su3Mat V 0 1) * su3Mat V 0 1).re + (conj w00 * w00).re + (conj w10 * w10).re = 1 at hre
    rw [hV01, hterm, hterm, hterm, norm_zero, zero_pow (by decide), zero_add] at hre
    exact hre
  have hcol1_sq_c : conj w00 * w00 + conj w10 * w10 = 1 := by
    have h1 := congrFun (congrFun hV_mat1 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h1
    simp only [Matrix.star_apply, Matrix.one_apply_eq, Complex.star_def] at h1
    change conj (su3Mat V 0 1) * su3Mat V 0 1 + conj w00 * w00 + conj w10 * w10 = 1 at h1
    rw [hV01, map_zero, zero_mul, zero_add] at h1
    exact h1
  have horth12 : conj w00 * w01 + conj w10 * w11 = 0 := by
    have h1 := congrFun (congrFun hV_mat1 1) 2
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h1
    simp only [Matrix.star_apply, Complex.star_def] at h1
    have hne : ((1 : Fin 3) ≠ 2) := by decide
    rw [Matrix.one_apply_ne hne] at h1
    change conj (su3Mat V 0 1) * su3Mat V 0 2 + conj w00 * w01 + conj w10 * w11 = 0 at h1
    rw [hV01, hV02, map_zero, zero_mul, zero_add] at h1
    exact h1
  have hdetW : w00 * w11 - w10 * w01 = Complex.exp (((-c : ℝ) : ℂ) * Complex.I) := by
    have hdetV : (su3Mat V).det = 1 := V.prop
    rw [Matrix.det_fin_three] at hdetV
    have hdetV' : ec * (w00 * w11 - w10 * w01) = 1 := by
      change su3Mat V 0 0 * w00 * w11 - su3Mat V 0 0 * w01 * w10 -
          su3Mat V 0 1 * su3Mat V 1 0 * w11 + su3Mat V 0 1 * w01 * su3Mat V 2 0 +
          su3Mat V 0 2 * su3Mat V 1 0 * w10 - su3Mat V 0 2 * w00 * su3Mat V 2 0 = 1 at hdetV
      rw [hV00, hV01, hV02] at hdetV
      linear_combination hdetV
    have hinv : ec * Complex.exp (((-c : ℝ) : ℂ) * Complex.I) = 1 := by
      dsimp [ec]; rw [← Complex.exp_add]
      have : (c : ℂ) * Complex.I + ((-c : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [this, Complex.exp_zero]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hdetV'.trans hinv.symm)
  have hw11 : w11 = Complex.exp (((-c : ℝ) : ℂ) * Complex.I) * conj w00 := by
    calc w11 = (conj w00 * w00 + conj w10 * w10) * w11 := by rw [hcol1_sq_c, one_mul]
      _ = conj w00 * (w00 * w11 - w10 * w01) + w10 * (conj w00 * w01 + conj w10 * w11) := by ring
      _ = conj w00 * Complex.exp (((-c : ℝ) : ℂ) * Complex.I) + w10 * 0 := by rw [hdetW, horth12]
      _ = Complex.exp (((-c : ℝ) : ℂ) * Complex.I) * conj w00 := by ring
  have hw01 : w01 = -Complex.exp (((-c : ℝ) : ℂ) * Complex.I) * conj w10 := by
    calc w01 = (conj w00 * w00 + conj w10 * w10) * w01 := by rw [hcol1_sq_c, one_mul]
      _ = -conj w10 * (w00 * w11 - w10 * w01) + w00 * (conj w00 * w01 + conj w10 * w11) := by ring
      _ = -conj w10 * Complex.exp (((-c : ℝ) : ℂ) * Complex.I) + w00 * 0 := by rw [hdetW, horth12]
      _ = -Complex.exp (((-c : ℝ) : ℂ) * Complex.I) * conj w10 := by ring
  let φ : ℝ := Real.arccos ‖w00‖
  have hφ_mem : 0 ≤ φ ∧ φ ≤ Real.pi / 2 :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (norm_nonneg _)⟩
  have hcos_φ : Real.cos φ = ‖w00‖ := Real.cos_arccos (by linarith [norm_nonneg w00])
    (by nlinarith [norm_nonneg w00, sq_nonneg ‖w10‖])
  have hsin_φ : Real.sin φ = ‖w10‖ := by
    rw [Real.sin_arccos]
    have : 1 - ‖w00‖ ^ 2 = ‖w10‖ ^ 2 := by linarith
    rw [this, Real.sqrt_sq (norm_nonneg _)]
  let b : ℝ := Complex.arg w00
  let g : ℝ := Complex.arg w10
  let bt : ℝ := wrap2pi (b + c / 2)
  let gt : ℝ := wrap2pi (g + c / 2)
  have hbt_mem : 0 ≤ bt ∧ bt ≤ 2 * Real.pi := ⟨wrap2pi_nonneg _, (wrap2pi_lt _).le⟩
  have hgt_mem : 0 ≤ gt ∧ gt ≤ 2 * Real.pi := ⟨wrap2pi_nonneg _, (wrap2pi_lt _).le⟩
  have hcexp_b1 : Complex.exp (((bt - c / 2 : ℝ) : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) := by
    rw [show ((bt - c / 2 : ℝ) : ℂ) * Complex.I = (bt : ℂ) * Complex.I - ((c / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub, show bt = wrap2pi (b + c / 2) from rfl, cexp_wrap2pi, ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hcexp_g1 : Complex.exp (((gt - c / 2 : ℝ) : ℂ) * Complex.I) = Complex.exp ((g : ℂ) * Complex.I) := by
    rw [show ((gt - c / 2 : ℝ) : ℂ) * Complex.I = (gt : ℂ) * Complex.I - ((c / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub, show gt = wrap2pi (g + c / 2) from rfl, cexp_wrap2pi, ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hcexp_b2 : Complex.exp (((-(bt + c / 2) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-c : ℝ) : ℂ) * Complex.I) * conj (Complex.exp ((b : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj, show conj ((b : ℂ) * Complex.I) = ((-b : ℝ) : ℂ) * Complex.I by simp [Complex.conj_I],
      ← Complex.exp_add,
      show ((-(bt + c / 2) : ℝ) : ℂ) * Complex.I = -((bt : ℂ) * Complex.I) - ((c / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_neg, show bt = wrap2pi (b + c / 2) from rfl, cexp_wrap2pi,
      ← Complex.exp_neg, ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hcexp_g2 : Complex.exp (((-(gt + c / 2) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-c : ℝ) : ℂ) * Complex.I) * conj (Complex.exp ((g : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj, show conj ((g : ℂ) * Complex.I) = ((-g : ℝ) : ℂ) * Complex.I by simp [Complex.conj_I],
      ← Complex.exp_add,
      show ((-(gt + c / 2) : ℝ) : ℂ) * Complex.I = -((gt : ℂ) * Complex.I) - ((c / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_neg, show gt = wrap2pi (g + c / 2) from rfl, cexp_wrap2pi,
      ← Complex.exp_neg, ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hV_eq_B : V = su3FactorB c φ bt gt := by
    apply Subtype.ext; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j
    · exact hV00
    · exact hV01
    · exact hV02
    · exact hV10
    · change w00 = (Real.cos φ : ℂ) * Complex.exp (((bt - c / 2 : ℝ) : ℂ) * Complex.I)
      rw [hcos_φ, hcexp_b1]; exact (Complex.norm_mul_exp_arg_mul_I w00).symm
    · change w01 = -((Real.sin φ : ℂ) * Complex.exp (((-(gt + c / 2) : ℝ) : ℂ) * Complex.I))
      rw [hw01, hsin_φ, hcexp_g2]
      have hconj_w10 : conj w10 = (‖w10‖ : ℂ) * conj (Complex.exp ((g : ℂ) * Complex.I)) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w10]
        rw [map_mul, Complex.conj_ofReal]
      rw [hconj_w10]; ring
    · exact hV20
    · change w10 = (Real.sin φ : ℂ) * Complex.exp (((gt - c / 2 : ℝ) : ℂ) * Complex.I)
      rw [hsin_φ, hcexp_g1]; exact (Complex.norm_mul_exp_arg_mul_I w10).symm
    · change w11 = (Real.cos φ : ℂ) * Complex.exp (((-(bt + c / 2) : ℝ) : ℂ) * Complex.I)
      rw [hw11, hcos_φ, hcexp_b2]
      have hconj_w00 : conj w00 = (‖w00‖ : ℂ) * conj (Complex.exp ((b : ℂ) * Complex.I)) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w00]
        rw [map_mul, Complex.conj_ofReal]
      rw [hconj_w00]; ring
  refine ⟨⟨s, d, t₁, t₂, c, φ, bt, gt, hs_mem, hd_mem, ht1_mem, ht2_mem, hc_mem, hφ_mem, hbt_mem, hgt_mem⟩, ?_⟩
  rw [← hV_eq_B]; dsimp [V, A]; group

/-- **Theorem 1B (Exact Pythagorean Frobenius Distance Bound for Factor A):** -/
theorem su3FactorA_frob_sq_le (s d t₁ t₂ s' d' t₁' t₂' : ℝ)
    (ht2 : 0 ≤ t₂ ∧ t₂ ≤ Real.pi / 2) (ht2' : 0 ≤ t₂' ∧ t₂' ≤ Real.pi / 2) :
    ‖su3Mat (su3FactorA s d t₁ t₂) - su3Mat (su3FactorA s' d' t₁' t₂')‖ ^ 2 ≤
      6 * (s - s') ^ 2 + 2 * (d - d') ^ 2 + 2 * (t₁ - t₁') ^ 2 + 2 * (t₂ - t₂') ^ 2 := by
  rw [frob_sub_sq_eq_six_sub_two_re_trace]
  let ds : ℝ := s' - s
  let dd : ℝ := d' - d
  let dt₁ : ℝ := t₁' - t₁
  let dt₂ : ℝ := t₂' - t₂
  let x0 : ℝ := Real.cos dt₁
  let x1 : ℝ := Real.cos dt₁ * Real.cos t₂ * Real.cos t₂' + Real.sin t₂ * Real.sin t₂'
  let x2 : ℝ := Real.cos dt₁ * Real.sin t₂ * Real.sin t₂' + Real.cos t₂ * Real.cos t₂'
  have htr_eq : (star (su3Mat (su3FactorA s d t₁ t₂)) * su3Mat (su3FactorA s' d' t₁' t₂')).trace.re =
      Real.cos (ds + dd) * x0 + Real.cos (ds - dd) * x1 + Real.cos (-2 * ds) * x2 := by
    rw [su3FactorA_entries s d t₁ t₂, su3FactorA_entries s' d' t₁' t₂']
    rw [Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply,
      mkM3, Matrix.of_apply, Fin.isValue, mul_zero, zero_add,
      neg_mul, mul_neg, map_neg, Complex.star_def, Complex.add_re, Complex.neg_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      zero_mul, mul_zero, sub_zero, add_zero]
    have hc1 := Real.cos_sub t₁' t₁
    have hc_sd := Real.cos_sub (s' + d') (s + d)
    have hc_smd := Real.cos_sub (s' - d') (s - d)
    have hc_2s := Real.cos_sub (-(2 * s')) (-(2 * s))
    dsimp [ds, dd, dt₁, x0, x1, x2]
    have e1 : s' - s + (d' - d) = s' + d' - (s + d) := by ring
    have e2 : s' - s - (d' - d) = s' - d' - (s - d) := by ring
    have e3 : -(2 * (s' - s)) = -(2 * s') - -(2 * s) := by ring
    rw [e1, e2, e3, hc1, hc_sd, hc_smd, hc_2s]
    ring
  rw [htr_eq]
  have hx0_le : x0 ≤ 1 := Real.cos_le_one dt₁
  have hc2_nn : 0 ≤ Real.cos t₂ * Real.cos t₂' :=
    mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht2.1], ht2.2⟩)
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht2'.1], ht2'.2⟩)
  have hs2_nn : 0 ≤ Real.sin t₂ * Real.sin t₂' :=
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht2.1 (by linarith [ht2.2]))
      (Real.sin_nonneg_of_nonneg_of_le_pi ht2'.1 (by linarith [ht2'.2]))
  have hc2_diff : Real.cos t₂ * Real.cos t₂' + Real.sin t₂ * Real.sin t₂' = Real.cos dt₂ := by
    dsimp [dt₂]; rw [Real.cos_sub]; ring
  have hx1_le : x1 ≤ 1 := by
    dsimp [x1]
    have h1 : Real.cos dt₁ * (Real.cos t₂ * Real.cos t₂') ≤ 1 * (Real.cos t₂ * Real.cos t₂') :=
      mul_le_mul_of_nonneg_right (Real.cos_le_one dt₁) hc2_nn
    linarith [Real.cos_le_one dt₂]
  have hx2_le : x2 ≤ 1 := by
    dsimp [x2]
    have h1 : Real.cos dt₁ * (Real.sin t₂ * Real.sin t₂') ≤ 1 * (Real.sin t₂ * Real.sin t₂') :=
      mul_le_mul_of_nonneg_right (Real.cos_le_one dt₁) hs2_nn
    linarith [Real.cos_le_one dt₂]
  have hstep (α x : ℝ) (hx : x ≤ 1) : 1 - Real.cos α * x ≤ (1 - x) + (1 - Real.cos α) := by
    have hnn : 0 ≤ 1 - Real.cos α := by linarith [Real.cos_le_one α]
    nlinarith
  have hsum_x : x0 + x1 + x2 = Real.cos dt₁ + Real.cos dt₁ * Real.cos dt₂ + Real.cos dt₂ := by
    dsimp [x0, x1, x2]; linear_combination (Real.cos dt₁ + 1) * hc2_diff
  have hrot : 2 * ((1 - x0) + (1 - x1) + (1 - x2)) ≤ 2 * dt₁ ^ 2 + 2 * dt₂ ^ 2 := by
    have heq : 2 * ((1 - x0) + (1 - x1) + (1 - x2)) =
        2 * (1 - Real.cos dt₁) * (1 + Real.cos dt₂) + 4 * (1 - Real.cos dt₂) := by
      linarith [hsum_x]
    rw [heq]
    have hc2_le2 : 1 + Real.cos dt₂ ≤ 2 := by linarith [Real.cos_le_one dt₂]
    have h1_nn : 0 ≤ 1 - Real.cos dt₁ := by linarith [Real.cos_le_one dt₁]
    have h1 := two_mul_one_sub_cos_le_sq dt₁
    have h2 := two_mul_one_sub_cos_le_sq dt₂
    nlinarith
  have htor : 2 * ((1 - Real.cos (ds + dd)) + (1 - Real.cos (ds - dd)) + (1 - Real.cos (-2 * ds))) ≤
      6 * ds ^ 2 + 2 * dd ^ 2 := by
    have h1 := two_mul_one_sub_cos_le_sq (ds + dd)
    have h2 := two_mul_one_sub_cos_le_sq (ds - dd)
    have h3 := two_mul_one_sub_cos_le_sq (-2 * ds)
    linarith [show (ds + dd) ^ 2 + (ds - dd) ^ 2 + (-2 * ds) ^ 2 = 6 * ds ^ 2 + 2 * dd ^ 2 by ring]
  have h0 := hstep (ds + dd) x0 hx0_le
  have h1 := hstep (ds - dd) x1 hx1_le
  have h2 := hstep (-2 * ds) x2 hx2_le
  have hsq_eq : 6 * ds ^ 2 + 2 * dd ^ 2 + 2 * dt₁ ^ 2 + 2 * dt₂ ^ 2 =
      6 * (s - s') ^ 2 + 2 * (d - d') ^ 2 + 2 * (t₁ - t₁') ^ 2 + 2 * (t₂ - t₂') ^ 2 := by
    dsimp [ds, dd, dt₁, dt₂]; ring
  linarith

/-- **Theorem 1C (Exact Centered-Phase Pythagorean Frobenius Distance Bound for Factor B):** -/
theorem su3FactorB_frob_sq_le (c φ bt gt c' φ' bt' gt' h : ℝ)
    (hφ : 0 ≤ φ ∧ φ ≤ Real.pi / 2) (hφ' : 0 ≤ φ' ∧ φ' ≤ Real.pi / 2)
    (hb : |bt - bt'| ≤ h) (hg : |gt - gt'| ≤ h) :
    ‖su3Mat (su3FactorB c φ bt gt) - su3Mat (su3FactorB c' φ' bt' gt')‖ ^ 2 ≤
      (3 / 2 : ℝ) * (c - c') ^ 2 + 2 * h ^ 2 + 2 * (φ - φ') ^ 2 := by
  have hfrob : ‖su3Mat (su3FactorB c φ bt gt) - su3Mat (su3FactorB c' φ' bt' gt')‖ ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, ‖(su3Mat (su3FactorB c φ bt gt) - su3Mat (su3FactorB c' φ' bt' gt')) i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def]
    have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3,
        ‖(su3Mat (su3FactorB c φ bt gt) - su3Mat (su3FactorB c' φ' bt' gt')) i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Real.rpow_two _
  rw [hfrob]
  simp only [Fin.sum_univ_three, Matrix.sub_apply, su3FactorB, su3Mat, mkM3, Matrix.of_apply,
    Fin.isValue, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add]
  have h12_eq : ‖-((Real.sin φ : ℂ) * Complex.exp (((-(gt + c / 2) : ℝ) : ℂ) * Complex.I)) -
        -((Real.sin φ' : ℂ) * Complex.exp (((-(gt' + c' / 2) : ℝ) : ℂ) * Complex.I))‖ ^ 2 =
      ‖(Real.sin φ : ℂ) * Complex.exp (((-(gt + c / 2) : ℝ) : ℂ) * Complex.I) -
        (Real.sin φ' : ℂ) * Complex.exp (((-(gt' + c' / 2) : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    rw [show -((Real.sin φ : ℂ) * Complex.exp (((-(gt + c / 2) : ℝ) : ℂ) * Complex.I)) -
        -((Real.sin φ' : ℂ) * Complex.exp (((-(gt' + c' / 2) : ℝ) : ℂ) * Complex.I)) =
      -((Real.sin φ : ℂ) * Complex.exp (((-(gt + c / 2) : ℝ) : ℂ) * Complex.I) -
        (Real.sin φ' : ℂ) * Complex.exp (((-(gt' + c' / 2) : ℝ) : ℂ) * Complex.I)) by ring, norm_neg]
  rw [h12_eq, norm_cexp_sub_cexp_sq, norm_polar_sub_polar_sq, norm_polar_sub_polar_sq,
    norm_polar_sub_polar_sq, norm_polar_sub_polar_sq]
  have hsc1 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq φ
  have hsc2 : Real.cos φ' ^ 2 + Real.sin φ' ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq φ'
  have hc_nn : 0 ≤ Real.cos φ * Real.cos φ' :=
    mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], hφ.2⟩)
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ'.1], hφ'.2⟩)
  have hs_nn : 0 ≤ Real.sin φ * Real.sin φ' :=
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2]))
      (Real.sin_nonneg_of_nonneg_of_le_pi hφ'.1 (by linarith [hφ'.2]))
  have hcs_sum : Real.cos φ * Real.cos φ' + Real.sin φ * Real.sin φ' = Real.cos (φ - φ') :=
    (Real.cos_sub φ φ').symm
  have hcs_le1 : Real.cos φ * Real.cos φ' + Real.sin φ * Real.sin φ' ≤ 1 := by
    rw [hcs_sum]; exact Real.cos_le_one _
  have hdb_sq : (bt - bt') ^ 2 ≤ h ^ 2 := by
    rw [← sq_abs (bt - bt')]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hdg_sq : (gt - gt') ^ 2 ≤ h ^ 2 := by
    rw [← sq_abs (gt - gt')]; exact pow_le_pow_left₀ (abs_nonneg _) hg 2
  have hc0 := two_mul_one_sub_cos_le_sq (c - c')
  have hφ0 := two_mul_one_sub_cos_le_sq (φ - φ')
  have hb1 := two_mul_one_sub_cos_le_sq ((bt - c / 2) - (bt' - c' / 2))
  have hb2 := two_mul_one_sub_cos_le_sq (-(bt + c / 2) - -(bt' + c' / 2))
  have hg1 := two_mul_one_sub_cos_le_sq ((gt - c / 2) - (gt' - c' / 2))
  have hg2 := two_mul_one_sub_cos_le_sq (-(gt + c / 2) - -(gt' + c' / 2))
  have hb_sum : 2 * (1 - Real.cos ((bt - c / 2) - (bt' - c' / 2))) +
      2 * (1 - Real.cos (-(bt + c / 2) - -(bt' + c' / 2))) ≤ 2 * h ^ 2 + (1 / 2 : ℝ) * (c - c') ^ 2 := by
    have hiden : ((bt - c / 2) - (bt' - c' / 2)) ^ 2 + (-(bt + c / 2) - -(bt' + c' / 2)) ^ 2 =
        2 * (bt - bt') ^ 2 + (1 / 2 : ℝ) * (c - c') ^ 2 := by ring
    linarith
  have hg_sum : 2 * (1 - Real.cos ((gt - c / 2) - (gt' - c' / 2))) +
      2 * (1 - Real.cos (-(gt + c / 2) - -(gt' + c' / 2))) ≤ 2 * h ^ 2 + (1 / 2 : ℝ) * (c - c') ^ 2 := by
    have hiden : ((gt - c / 2) - (gt' - c' / 2)) ^ 2 + (-(gt + c / 2) - -(gt' + c' / 2)) ^ 2 =
        2 * (gt - gt') ^ 2 + (1 / 2 : ℝ) * (c - c') ^ 2 := by ring
    linarith
  have hweighted :
      Real.cos φ * Real.cos φ' *
        (2 * (1 - Real.cos ((bt - c / 2) - (bt' - c' / 2))) +
          2 * (1 - Real.cos (-(bt + c / 2) - -(bt' + c' / 2)))) +
      Real.sin φ * Real.sin φ' *
        (2 * (1 - Real.cos ((gt - c / 2) - (gt' - c' / 2))) +
          2 * (1 - Real.cos (-(gt + c / 2) - -(gt' + c' / 2)))) ≤
      2 * h ^ 2 + (1 / 2 : ℝ) * (c - c') ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hb_sum hc_nn
    have h2 := mul_le_mul_of_nonneg_left hg_sum hs_nn
    have hnn : 0 ≤ 2 * h ^ 2 + (1 / 2 : ℝ) * (c - c') ^ 2 := by positivity
    nlinarith
  have halg :
      (Real.cos φ ^ 2 + Real.cos φ' ^ 2 - 2 * Real.cos φ * Real.cos φ' * Real.cos ((bt - c / 2) - (bt' - c' / 2))) +
      (Real.sin φ ^ 2 + Real.sin φ' ^ 2 - 2 * Real.sin φ * Real.sin φ' * Real.cos (-(gt + c / 2) - -(gt' + c' / 2))) +
      (Real.sin φ ^ 2 + Real.sin φ' ^ 2 - 2 * Real.sin φ * Real.sin φ' * Real.cos ((gt - c / 2) - (gt' - c' / 2))) +
      (Real.cos φ ^ 2 + Real.cos φ' ^ 2 - 2 * Real.cos φ * Real.cos φ' * Real.cos (-(bt + c / 2) - -(bt' + c' / 2))) =
      4 * (1 - Real.cos (φ - φ')) +
      Real.cos φ * Real.cos φ' *
        (2 * (1 - Real.cos ((bt - c / 2) - (bt' - c' / 2))) +
          2 * (1 - Real.cos (-(bt + c / 2) - -(bt' + c' / 2)))) +
      Real.sin φ * Real.sin φ' *
        (2 * (1 - Real.cos ((gt - c / 2) - (gt' - c' / 2))) +
          2 * (1 - Real.cos (-(gt + c / 2) - -(gt' + c' / 2)))) := by
    linear_combination 2 * hsc1 + 2 * hsc2 - 4 * hcs_sum
  linarith

/-- Uniform interval binning on `[0, L]` into `m ≥ 1` subintervals of width `L / m`. -/
private def intervalBin (L : ℝ) (m : ℕ) (hm : 0 < m) (x : ℝ) : Fin m :=
  ⟨min (m - 1) (Nat.floor (x * (m : ℝ) / L)), by omega⟩

private lemma intervalBin_diff {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 0 < m) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ L) (hy : 0 ≤ y ∧ y ≤ L)
    (heq : intervalBin L m hm x = intervalBin L m hm y) :
    |x - y| ≤ L / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let fx : ℝ := x * (m : ℝ) / L
  let fy : ℝ := y * (m : ℝ) / L
  have hfx_nn : 0 ≤ fx := div_nonneg (mul_nonneg hx.1 hm_pos.le) hL.le
  have hfy_nn : 0 ≤ fy := div_nonneg (mul_nonneg hy.1 hm_pos.le) hL.le
  have hfx_le : fx ≤ (m : ℝ) := by
    dsimp [fx]; rw [div_le_iff₀ hL]; nlinarith [hx.2]
  have hfy_le : fy ≤ (m : ℝ) := by
    dsimp [fy]; rw [div_le_iff₀ hL]; nlinarith [hy.2]
  have hval : min (m - 1) (Nat.floor fx) = min (m - 1) (Nat.floor fy) := congrArg Fin.val heq
  have hk_bounds (t : ℝ) (ht0 : 0 ≤ t) (htm : t ≤ (m : ℝ)) :
      ((min (m - 1) (Nat.floor t) : ℕ) : ℝ) ≤ t ∧
        t ≤ ((min (m - 1) (Nat.floor t) : ℕ) : ℝ) + 1 := by
    by_cases hlt : Nat.floor t < m - 1
    · rw [min_eq_right hlt.le]
      exact ⟨Nat.floor_le ht0, (Nat.lt_floor_add_one t).le⟩
    · push Not at hlt
      rw [min_eq_left hlt]
      have h1 : ((m - 1 : ℕ) : ℝ) ≤ (Nat.floor t : ℝ) := by exact_mod_cast hlt
      have h2 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        have : (m - 1) + 1 = m := Nat.sub_add_cancel hm
        exact_mod_cast this
      exact ⟨h1.trans (Nat.floor_le ht0), htm.trans_eq h2.symm⟩
  obtain ⟨h1x, h2x⟩ := hk_bounds fx hfx_nn hfx_le
  obtain ⟨h1y, h2y⟩ := hk_bounds fy hfy_nn hfy_le
  rw [hval] at h1x h2x
  have hdiff_f : |fx - fy| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hrew : fx - fy = (x - y) * ((m : ℝ) / L) := by dsimp [fx, fy]; ring
  rw [hrew, abs_mul, abs_of_pos (div_pos hm_pos hL)] at hdiff_f
  rw [le_div_iff₀ hm_pos]
  have hmul := mul_le_mul_of_nonneg_right hdiff_f hL.le
  have hsimp : |x - y| * ((m : ℝ) / L) * L = |x - y| * (m : ℝ) := by
    rw [mul_assoc, div_mul_cancel₀ _ hL.ne']
  linarith

/-- **Theorem 1D (General 8D Grid Covering Lower Bound Directly on `su3Haar`):** -/
theorem su3Haar_frobBall_ge_of_8d_grid {ε : ℝ} (hε : 0 < ε)
    (ms md mt₁ mt₂ mc mφ mb : ℕ)
    (hms : 0 < ms) (hmd : 0 < md) (hmt1 : 0 < mt₁) (hmt2 : 0 < mt₂)
    (hmc : 0 < mc) (hmφ : 0 < mφ) (hmb : 0 < mb)
    (hA : 6 * (2 * Real.pi / (ms : ℝ)) ^ 2 + 2 * (Real.pi / (md : ℝ)) ^ 2 +
          2 * (Real.pi / 2 / (mt₁ : ℝ)) ^ 2 + 2 * (Real.pi / 2 / (mt₂ : ℝ)) ^ 2 ≤ (ε / 2) ^ 2)
    (hB : (3 / 2 : ℝ) * (2 * Real.pi / 3 / (mc : ℝ)) ^ 2 +
          2 * (2 * Real.pi / (mb : ℝ)) ^ 2 + 2 * (Real.pi / 2 / (mφ : ℝ)) ^ 2 ≤ (ε / 2) ^ 2) :
    ((ms * md * mt₁ * mt₂ * mc * mφ * mb * mb : ℕ) : ℝ)⁻¹ ≤ (su3Haar (frobBall ε)).toReal := by
  classical
  let Grid := Fin ms × Fin md × Fin mt₁ × Fin mt₂ × Fin mc × Fin mφ × Fin mb × Fin mb
  have hcardG : Fintype.card Grid = ms * md * mt₁ * mt₂ * mc * mφ * mb * mb := by
    dsimp [Grid]; simp only [Fintype.card_prod, Fintype.card_fin]; ring
  let P (u : G3) : Su3Params8 := Classical.choose (su3_two_factor_surjective u)
  have hP (u : G3) : u = su3FactorA (P u).s (P u).d (P u).t₁ (P u).t₂ *
      su3FactorB (P u).c (P u).φ (P u).bt (P u).gt :=
    Classical.choose_spec (su3_two_factor_surjective u)
  let cell (u : G3) : Grid :=
    (intervalBin (2 * Real.pi) ms hms (P u).s,
     intervalBin Real.pi md hmd (P u).d,
     intervalBin (Real.pi / 2) mt₁ hmt1 (P u).t₁,
     intervalBin (Real.pi / 2) mt₂ hmt2 (P u).t₂,
     intervalBin (2 * Real.pi / 3) mc hmc (P u).c,
     intervalBin (Real.pi / 2) mφ hmφ (P u).φ,
     intervalBin (2 * Real.pi) mb hmb (P u).bt,
     intervalBin (2 * Real.pi) mb hmb (P u).gt)
  let S_cells : Finset Grid := Finset.univ.filter fun c => ∃ u : G3, cell u = c
  let rep (c : Grid) : G3 :=
    if h : ∃ u : G3, cell u = c then Classical.choose h else 1
  have hrep_cell {c : Grid} (hc : c ∈ S_cells) : cell (rep c) = c := by
    have h : ∃ u : G3, cell u = c := (Finset.mem_filter.mp hc).2
    simp only [rep, dif_pos h]; exact Classical.choose_spec h
  have hcover : (Set.univ : Set G3) ⊆ ⋃ c ∈ S_cells, (fun w => rep c * w) '' frobBall ε := by
    intro u _
    have hc : cell u ∈ S_cells := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩
    refine Set.mem_biUnion hc ?_
    let v : G3 := rep (cell u)
    have hcell : cell u = cell v := (hrep_cell hc).symm
    refine ⟨v⁻¹ * u, ?_, ?_⟩
    swap
    · dsimp [v]; group
    change ‖su3Mat (v⁻¹ * u) - 1‖ ≤ ε
    have hmul : su3Mat v * (su3Mat (v⁻¹ * u) - 1) = su3Mat u - su3Mat v := by
      have hm : su3Mat v * su3Mat (v⁻¹ * u) = su3Mat u := by
        change (v * (v⁻¹ * u)).val.val = u.val.val; simp
      rw [Matrix.mul_sub, Matrix.mul_one, hm]
    rw [← frob_norm_mul_left_su3 v, hmul]
    set pu := P u
    set pv := P v
    have hu_eq : u = su3FactorA pu.s pu.d pu.t₁ pu.t₂ * su3FactorB pu.c pu.φ pu.bt pu.gt := hP u
    have hv_eq : v = su3FactorA pv.s pv.d pv.t₁ pv.t₂ * su3FactorB pv.c pv.φ pv.bt pv.gt := hP v
    rw [hu_eq, hv_eq]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hds := intervalBin_diff (by positivity) hms pu.hs pv.hs (congrArg Prod.fst hcell)
    have hdd := intervalBin_diff hpi hmd pu.hd pv.hd (congrArg (fun x => x.2.1) hcell)
    have hdt1 := intervalBin_diff (by positivity) hmt1 pu.ht₁ pv.ht₁ (congrArg (fun x => x.2.2.1) hcell)
    have hdt2 := intervalBin_diff (by positivity) hmt2 pu.ht₂ pv.ht₂ (congrArg (fun x => x.2.2.2.1) hcell)
    have hdc := intervalBin_diff (by positivity) hmc pu.hc pv.hc (congrArg (fun x => x.2.2.2.2.1) hcell)
    have hdφ := intervalBin_diff (by positivity) hmφ pu.hφ pv.hφ (congrArg (fun x => x.2.2.2.2.2.1) hcell)
    have hdbt := intervalBin_diff (by positivity) hmb pu.hbt pv.hbt (congrArg (fun x => x.2.2.2.2.2.2.1) hcell)
    have hdgt := intervalBin_diff (by positivity) hmb pu.hgt pv.hgt (congrArg (fun x => x.2.2.2.2.2.2.2) hcell)
    have hsq_le {a b : ℝ} (hab : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
      rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    set dA : ℝ := ‖su3Mat (su3FactorA pu.s pu.d pu.t₁ pu.t₂) - su3Mat (su3FactorA pv.s pv.d pv.t₁ pv.t₂)‖
    set dB : ℝ := ‖su3Mat (su3FactorB pu.c pu.φ pu.bt pu.gt) - su3Mat (su3FactorB pv.c pv.φ pv.bt pv.gt)‖
    have hdistA_sq : dA ^ 2 ≤ (ε / 2) ^ 2 := by
      have h1 := su3FactorA_frob_sq_le pu.s pu.d pu.t₁ pu.t₂ pv.s pv.d pv.t₁ pv.t₂ pu.ht₂ pv.ht₂
      have h2 : 6 * (pu.s - pv.s) ^ 2 ≤ 6 * (2 * Real.pi / (ms : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (hsq_le hds) (by norm_num)
      have h3 : 2 * (pu.d - pv.d) ^ 2 ≤ 2 * (Real.pi / (md : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (hsq_le hdd) (by norm_num)
      have h4 : 2 * (pu.t₁ - pv.t₁) ^ 2 ≤ 2 * (Real.pi / 2 / (mt₁ : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (hsq_le hdt1) (by norm_num)
      have h5 : 2 * (pu.t₂ - pv.t₂) ^ 2 ≤ 2 * (Real.pi / 2 / (mt₂ : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (hsq_le hdt2) (by norm_num)
      linarith
    have hdistB_sq : dB ^ 2 ≤ (ε / 2) ^ 2 := by
      have h1 := su3FactorB_frob_sq_le pu.c pu.φ pu.bt pu.gt pv.c pv.φ pv.bt pv.gt
        (2 * Real.pi / (mb : ℝ)) pu.hφ pv.hφ hdbt hdgt
      have h2 : (3 / 2 : ℝ) * (pu.c - pv.c) ^ 2 ≤ (3 / 2 : ℝ) * (2 * Real.pi / 3 / (mc : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (hsq_le hdc) (by norm_num)
      have h3 : 2 * (pu.φ - pv.φ) ^ 2 ≤ 2 * (Real.pi / 2 / (mφ : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (hsq_le hdφ) (by norm_num)
      linarith
    have hdistA : dA ≤ ε / 2 := by nlinarith [norm_nonneg (su3Mat (su3FactorA pu.s pu.d pu.t₁ pu.t₂) - su3Mat (su3FactorA pv.s pv.d pv.t₁ pv.t₂))]
    have hdistB : dB ≤ ε / 2 := by nlinarith [norm_nonneg (su3Mat (su3FactorB pu.c pu.φ pu.bt pu.gt) - su3Mat (su3FactorB pv.c pv.φ pv.bt pv.gt))]
    exact (frob_mul_sub_mul_le _ _ _ _).trans (by linarith)
  have h1 : (1 : ℝ≥0∞) ≤ ∑ c ∈ S_cells, su3Haar ((fun w => rep c * w) '' frobBall ε) := by
    calc (1 : ℝ≥0∞) = su3Haar Set.univ := measure_univ.symm
      _ ≤ su3Haar (⋃ c ∈ S_cells, (fun w => rep c * w) '' frobBall ε) := measure_mono hcover
      _ ≤ ∑ c ∈ S_cells, su3Haar ((fun w => rep c * w) '' frobBall ε) := measure_biUnion_finset_le _ _
  have hshift (g : G3) : su3Haar ((fun w => g * w) '' frobBall ε) = su3Haar (frobBall ε) := by
    have hpre : (fun w => g * w) '' frobBall ε = (fun w => g⁻¹ * w) ⁻¹' frobBall ε := by
      ext x; constructor
      · rintro ⟨w, hw, rfl⟩; simpa [Set.mem_preimage] using hw
      · intro hx; exact ⟨g⁻¹ * x, hx, by group⟩
    rw [hpre]
    exact (measurePreserving_mul_left su3Haar g⁻¹).measure_preimage (frobBall_measurableSet ε).nullMeasurableSet
  simp_rw [hshift, Finset.sum_const, nsmul_eq_mul] at h1
  set Ntot : ℕ := ms * md * mt₁ * mt₂ * mc * mφ * mb * mb
  have hcard : S_cells.card ≤ Ntot := by
    calc S_cells.card ≤ Fintype.card Grid := Finset.card_le_univ S_cells
      _ = Ntot := hcardG
  have hNpos : 0 < Ntot := by dsimp [Ntot]; positivity
  have h1' : (1 : ℝ≥0∞) ≤ (Ntot : ℝ≥0∞) * su3Haar (frobBall ε) :=
    h1.trans (mul_le_mul_left (Nat.cast_le.mpr hcard) _)
  have h1_real : (1 : ℝ) ≤ (Ntot : ℝ) * (su3Haar (frobBall ε)).toReal := by
    have hfin : (Ntot : ℝ≥0∞) * su3Haar (frobBall ε) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
    have htr := ENNReal.toReal_mono hfin h1'
    simp only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast] at htr
    exact htr
  rw [inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr hNpos)]
  linarith

/-- General `Θ(ε⁸)` constructive Haar Frobenius-ball lower bound from our 8D Pythagorean cover. -/
def haarBallFloor8D (ε : ℝ) : ℝ :=
  let ms : ℕ := Nat.ceil (62 / ε)
  let md : ℕ := Nat.ceil (18 / ε)
  let mt : ℕ := Nat.ceil (9 / ε)
  let mc : ℕ := Nat.ceil (11 / ε)
  let mb : ℕ := Nat.ceil (26 / ε)
  ((ms * md * mt * mt * mc * mt * mb * mb : ℕ) : ℝ)⁻¹

theorem haarBallFloor8D_pos {ε : ℝ} (hε : 0 < ε) : 0 < haarBallFloor8D ε := by
  unfold haarBallFloor8D
  have h1 : 0 < Nat.ceil (62 / ε) := Nat.ceil_pos.mpr (by positivity)
  have h2 : 0 < Nat.ceil (18 / ε) := Nat.ceil_pos.mpr (by positivity)
  have h3 : 0 < Nat.ceil (9 / ε) := Nat.ceil_pos.mpr (by positivity)
  have h4 : 0 < Nat.ceil (11 / ε) := Nat.ceil_pos.mpr (by positivity)
  have h5 : 0 < Nat.ceil (26 / ε) := Nat.ceil_pos.mpr (by positivity)
  have hprod : 0 < Nat.ceil (62 / ε) * Nat.ceil (18 / ε) * Nat.ceil (9 / ε) * Nat.ceil (9 / ε) *
      Nat.ceil (11 / ε) * Nat.ceil (9 / ε) * Nat.ceil (26 / ε) * Nat.ceil (26 / ε) := by positivity
  exact inv_pos.mpr (Nat.cast_pos.mpr hprod)

/-- **Theorem 1E (Universal `Θ(ε⁸)` `su3Haar` Ball Lower Bound for EVERY `ε > 0`):** -/
theorem su3Haar_frobBall_ge_8d {ε : ℝ} (hε : 0 < ε) :
    haarBallFloor8D ε ≤ (su3Haar (frobBall ε)).toReal := by
  unfold haarBallFloor8D
  have hpi_lt : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set ms := Nat.ceil (62 / ε)
  set md := Nat.ceil (18 / ε)
  set mt := Nat.ceil (9 / ε)
  set mc := Nat.ceil (11 / ε)
  set mb := Nat.ceil (26 / ε)
  have hms : 0 < ms := Nat.ceil_pos.mpr (by positivity)
  have hmd : 0 < md := Nat.ceil_pos.mpr (by positivity)
  have hmt : 0 < mt := Nat.ceil_pos.mpr (by positivity)
  have hmc : 0 < mc := Nat.ceil_pos.mpr (by positivity)
  have hmb : 0 < mb := Nat.ceil_pos.mpr (by positivity)
  have hdiv_sq (K C : ℝ) (n : ℕ) (hK : 0 < K) (hC : 0 ≤ C) (hn : K / ε ≤ (n : ℝ)) :
      (C / (n : ℝ)) ^ 2 ≤ (C / K) ^ 2 * ε ^ 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (div_pos hK hε) hn
    have h1 : C / (n : ℝ) ≤ (C / K) * ε := by
      rw [div_le_iff₀ hn_pos]
      have hKε : K ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn
      calc C = (C / K) * K := by field_simp [hK.ne']
        _ ≤ (C / K) * ((n : ℝ) * ε) := mul_le_mul_of_nonneg_left hKε (div_nonneg hC hK.le)
        _ = (C / K) * ε * (n : ℝ) := by ring
    have hsq := pow_le_pow_left₀ (div_nonneg hC hn_pos.le) h1 2
    linarith [show ((C / K) * ε) ^ 2 = (C / K) ^ 2 * ε ^ 2 by ring]
  apply su3Haar_frobBall_ge_of_8d_grid hε ms md mt mt mc mt mb hms hmd hmt hmt hmc hmt hmb
  · have hs := hdiv_sq 62 (2 * Real.pi) ms (by norm_num) (by positivity) (Nat.le_ceil _)
    have hd := hdiv_sq 18 Real.pi md (by norm_num) hpi_pos.le (Nat.le_ceil _)
    have ht := hdiv_sq 9 (Real.pi / 2) mt (by norm_num) (by positivity) (Nat.le_ceil _)
    have hpi2 : Real.pi ^ 2 < (31416 / 10000 : ℝ) ^ 2 := by nlinarith
    have hcoeff : 6 * (2 * Real.pi / 62) ^ 2 + 2 * (Real.pi / 18) ^ 2 +
        2 * (Real.pi / 2 / 9) ^ 2 + 2 * (Real.pi / 2 / 9) ^ 2 ≤ 1 / 4 := by
      have heq : 6 * (2 * Real.pi / 62) ^ 2 + 2 * (Real.pi / 18) ^ 2 +
          2 * (Real.pi / 2 / 9) ^ 2 + 2 * (Real.pi / 2 / 9) ^ 2 =
          (24 / 3844 + 2 / 324 + 1 / 81) * Real.pi ^ 2 := by ring
      rw [heq]; nlinarith
    nlinarith [sq_nonneg ε]
  · have hc := hdiv_sq 11 (2 * Real.pi / 3) mc (by norm_num) (by positivity) (Nat.le_ceil _)
    have hb := hdiv_sq 26 (2 * Real.pi) mb (by norm_num) (by positivity) (Nat.le_ceil _)
    have ht := hdiv_sq 9 (Real.pi / 2) mt (by norm_num) (by positivity) (Nat.le_ceil _)
    have hpi2 : Real.pi ^ 2 < (31416 / 10000 : ℝ) ^ 2 := by nlinarith
    have hcoeff : (3 / 2 : ℝ) * (2 * Real.pi / 3 / 11) ^ 2 + 2 * (2 * Real.pi / 26) ^ 2 +
        2 * (Real.pi / 2 / 9) ^ 2 ≤ 1 / 4 := by
      have heq : (3 / 2 : ℝ) * (2 * Real.pi / 3 / 11) ^ 2 + 2 * (2 * Real.pi / 26) ^ 2 +
          2 * (Real.pi / 2 / 9) ^ 2 =
          (2 / 363 + 8 / 676 + 1 / 162) * Real.pi ^ 2 := by ring
      rw [heq]; nlinarith
    nlinarith [sq_nonneg ε]

/-! ## 2. Exact `2⁴`-Block Axial-Gauge Partition Floor & 4.3×–9.0× Sharper Unconditional Peierls Theorems -/

/-- Flip bit `μ` of a `2⁴`-block local offset `ω : BlockOffset`. -/
def flipOffsetBit (ω : BlockOffset) (μ : Axis) : BlockOffset :=
  Function.update ω μ (if ω μ = 0 then 1 else 0)

/-- Number `k ∈ {1, 2, 3, 4}` of non-tree (dynamical) links in fine plaquette `(ω, d)` in
`2⁴`-block spanning-tree axial gauge (strictly independent of coarse block `y` and volume `M⁴`!). -/
def blockPlaqDynCount (q : BlockOffset × Directions) : ℕ :=
  let ω := q.1
  let α := q.2.val.1
  let γ := q.2.val.2
  (if isTreeOffsetEdge ω α then 0 else 1) +
  (if isTreeOffsetEdge (flipOffsetBit ω α) γ then 0 else 1) +
  (if isTreeOffsetEdge (flipOffsetBit ω γ) α then 0 else 1) +
  (if isTreeOffsetEdge ω γ then 0 else 1)

/-- Exact finite-combinatorial block energy sum: `∑_{96 plaqs} k(q)² = 1018` (vs naive `96 × 16 = 1536`). -/
theorem sum_blockPlaqDynCount_sq :
    ∑ q : BlockOffset × Directions, (blockPlaqDynCount q) ^ 2 = 1018 := by
  decide

/-- Offset of `blockFineSite M y ω + Pi.single μ 1` is ALWAYS `flipOffsetBit ω μ` for every `M ≥ 1`. -/
lemma fineSiteOffset_blockFineSite_step (M : ℕ+) (y : Site M) (ω : BlockOffset) (μ : Axis) :
    fineSiteOffset M (blockFineSite M y ω + Pi.single μ 1) = flipOffsetBit ω μ := by
  have hbit : ω μ = 0 ∨ ω μ = 1 := by
    have hlt := (ω μ).isLt
    by_cases h0 : (ω μ).val = 0
    · left; exact Fin.ext h0
    · right; exact Fin.ext (by omega)
  rcases hbit with h0 | h1
  · rw [blockFineSite_step_zero M y ω μ h0, fineSiteOffset_blockFineSite]
    unfold flipOffsetBit; simp [h0]
  · rw [blockFineSite_step_one M y ω μ h1, fineSiteOffset_blockFineSite]
    unfold flipOffsetBit; simp [h1]

/-- Exact site-count identity `Fintype.card (Site (evenSide M)) = 16 * Fintype.card (Site M)`. -/
lemma card_site_evenSide (M : ℕ+) :
    Fintype.card (Site (evenSide M)) = 16 * Fintype.card (Site M) := by
  have h4 : Fintype.card Axis = 4 := by decide
  change Fintype.card (Axis → ZMod (evenSide M).val) = 16 * Fintype.card (Axis → ZMod M.val)
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card, h4]
  have he : (evenSide M).val = 2 * M.val := by simp [evenSide]
  rw [he]; ring

/-- Exact cardinality `Fintype.card (BlockDynEdge M) = 49 * Fintype.card (Site M)`. -/
lemma card_blockDynEdge (M : ℕ+) :
    Fintype.card (BlockDynEdge M) = 49 * Fintype.card (Site M) := by
  have hsum := Fintype.card_subtype_compl (isBlockTreeEdge M)
  have htotal : Fintype.card (Site (evenSide M) × Axis) = 64 * Fintype.card (Site M) := by
    rw [Fintype.card_prod, show Fintype.card Axis = 4 by decide, card_site_evenSide]
    ring
  have htree : Fintype.card {e : Site (evenSide M) × Axis // isBlockTreeEdge M e} =
      15 * Fintype.card (Site M) := by
    let eTree : (Site M × {p : BlockOffset × Axis // isTreeOffsetEdge p.1 p.2}) ≃
        {e : Site (evenSide M) × Axis // isBlockTreeEdge M e} :=
      { toFun := fun ⟨y, ⟨⟨ω, μ⟩, hT⟩⟩ => ⟨(blockFineSite M y ω, μ), by
          unfold isBlockTreeEdge; rwa [fineSiteOffset_blockFineSite]⟩
        invFun := fun ⟨⟨x, μ⟩, hT⟩ => ⟨fineSiteBlock M x, ⟨(fineSiteOffset M x, μ), hT⟩⟩
        left_inv := fun ⟨y, ⟨⟨ω, μ⟩, hT⟩⟩ => by
          ext <;> simp [fineSiteBlock_blockFineSite, fineSiteOffset_blockFineSite]
        right_inv := fun ⟨⟨x, μ⟩, hT⟩ =>
          Subtype.ext (Prod.ext (blockFineSite_fineSite M x) rfl) }
    rw [← Fintype.card_congr eTree, Fintype.card_prod]
    have h15 : Fintype.card {p : BlockOffset × Axis // isTreeOffsetEdge p.1 p.2} = 15 := by decide
    rw [h15, mul_comm]
  change Fintype.card {e : Site (evenSide M) × Axis // ¬ isBlockTreeEdge M e} = _
  omega

/-- Helper: exact `2⁴`-block axial-gauge energy upper bound on the `49 M⁴`-link ball `frobBall ε`. -/
private lemma axial_wilsonEnergy_le (M : ℕ+) {ε : ℝ} (_hε : 0 < ε)
    (W : BlockAxialConfig M) (hW : ∀ e : BlockDynEdge M, W e ∈ frobBall ε) :
    wilsonEnergy (embedAxial M W) ≤ (509 / 3 : ℝ) * (Fintype.card (Site M) : ℝ) * ε ^ 2 := by
  have hlink_norm (x : Site (evenSide M)) (μ : Axis) :
      ‖su3Mat (embedAxial M W (x, μ)) - 1‖ ≤
        ((if isTreeOffsetEdge (fineSiteOffset M x) μ then 0 else 1 : ℕ) : ℝ) * ε := by
    unfold embedAxial
    by_cases hT : isBlockTreeEdge M (x, μ)
    · have hT' : isTreeOffsetEdge (fineSiteOffset M x) μ := hT
      simp only [dif_pos hT, if_pos hT', Nat.cast_zero, zero_mul]
      rw [show su3Mat (1 : G3) = 1 from rfl, sub_self, norm_zero]
    · have hT' : ¬ isTreeOffsetEdge (fineSiteOffset M x) μ := hT
      simp only [dif_neg hT, if_neg hT', Nat.cast_one, one_mul]
      exact hW ⟨(x, μ), hT⟩
  rw [wilsonEnergy_eq_sum_plaqDefect, Fintype.sum_prod_type]
  rw [← Equiv.sum_comp (blockSiteEquiv M), Fintype.sum_prod_type]
  have hblk (y : Site M) :
      ∑ ω : BlockOffset, ∑ d : Directions,
          plaqDefect (embedAxial M W) (blockFineSite M y ω) d.val.1 d.val.2 ≤
        (509 / 3 : ℝ) * ε ^ 2 := by
    have hterm (q : BlockOffset × Directions) :
        plaqDefect (embedAxial M W) (blockFineSite M y q.1) q.2.val.1 q.2.val.2 ≤
          (((blockPlaqDynCount q) ^ 2 : ℕ) : ℝ) / 6 * ε ^ 2 := by
      unfold plaqDefect
      rw [one_sub_normalizedTrace_eq_frob_sq]
      let x := blockFineSite M y q.1
      let α := q.2.val.1
      let γ := q.2.val.2
      have hnorm : ‖su3Mat (plaquette (embedAxial M W) x α γ) - 1‖ ≤
          (blockPlaqDynCount q : ℝ) * ε := by
        unfold plaquette
        have h1 := hlink_norm x α
        have h2 := hlink_norm (x + Pi.single α 1) γ
        have h3 := hlink_norm (x + Pi.single γ 1) α
        have h4 := hlink_norm x γ
        rw [fineSiteOffset_blockFineSite] at h1 h4
        rw [fineSiteOffset_blockFineSite_step] at h2 h3
        have htri : ‖su3Mat (embedAxial M W (x, α) * (embedAxial M W (x + Pi.single α 1, γ) *
            ((embedAxial M W (x + Pi.single γ 1, α))⁻¹ * (embedAxial M W (x, γ))⁻¹))) - 1‖ ≤
            ‖su3Mat (embedAxial M W (x, α)) - 1‖ +
            ‖su3Mat (embedAxial M W (x + Pi.single α 1, γ)) - 1‖ +
            ‖su3Mat (embedAxial M W (x + Pi.single γ 1, α)) - 1‖ +
            ‖su3Mat (embedAxial M W (x, γ)) - 1‖ := by
          calc _ ≤ ‖su3Mat (embedAxial M W (x, α)) - 1‖ +
                ‖su3Mat (embedAxial M W (x + Pi.single α 1, γ) *
                  ((embedAxial M W (x + Pi.single γ 1, α))⁻¹ * (embedAxial M W (x, γ))⁻¹)) - 1‖ :=
                frob_mul_sub_one_le _ _
            _ ≤ ‖su3Mat (embedAxial M W (x, α)) - 1‖ +
                (‖su3Mat (embedAxial M W (x + Pi.single α 1, γ)) - 1‖ +
                 ‖su3Mat ((embedAxial M W (x + Pi.single γ 1, α))⁻¹ * (embedAxial M W (x, γ))⁻¹) - 1‖) :=
                add_le_add le_rfl (frob_mul_sub_one_le _ _)
            _ ≤ ‖su3Mat (embedAxial M W (x, α)) - 1‖ +
                (‖su3Mat (embedAxial M W (x + Pi.single α 1, γ)) - 1‖ +
                 (‖su3Mat (embedAxial M W (x + Pi.single γ 1, α))⁻¹ - 1‖ +
                  ‖su3Mat (embedAxial M W (x, γ))⁻¹ - 1‖)) :=
                add_le_add le_rfl (add_le_add le_rfl (frob_mul_sub_one_le _ _))
            _ = _ := by rw [frob_inv_sub_one, frob_inv_sub_one]; ring
        have hsum_c : (blockPlaqDynCount q : ℝ) * ε =
            ((if isTreeOffsetEdge q.1 α then 0 else 1 : ℕ) : ℝ) * ε +
            ((if isTreeOffsetEdge (flipOffsetBit q.1 α) γ then 0 else 1 : ℕ) : ℝ) * ε +
            ((if isTreeOffsetEdge (flipOffsetBit q.1 γ) α then 0 else 1 : ℕ) : ℝ) * ε +
            ((if isTreeOffsetEdge q.1 γ then 0 else 1 : ℕ) : ℝ) * ε := by
          unfold blockPlaqDynCount; push_cast; ring
        linarith
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      push_cast; nlinarith
    calc ∑ ω : BlockOffset, ∑ d : Directions,
            plaqDefect (embedAxial M W) (blockFineSite M y ω) d.val.1 d.val.2
        = ∑ q : BlockOffset × Directions,
            plaqDefect (embedAxial M W) (blockFineSite M y q.1) q.2.val.1 q.2.val.2 :=
          (Fintype.sum_prod_type (fun q : BlockOffset × Directions =>
            plaqDefect (embedAxial M W) (blockFineSite M y q.1) q.2.val.1 q.2.val.2)).symm
      _ ≤ ∑ q : BlockOffset × Directions, (((blockPlaqDynCount q) ^ 2 : ℕ) : ℝ) / 6 * ε ^ 2 :=
          Finset.sum_le_sum fun q _ => hterm q
      _ = (∑ q : BlockOffset × Directions, (((blockPlaqDynCount q) ^ 2 : ℕ) : ℝ)) / 6 * ε ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.sum_div]
      _ = ((1018 : ℕ) : ℝ) / 6 * ε ^ 2 := by
          rw [← Nat.cast_sum, sum_blockPlaqDynCount_sq]
      _ = (509 / 3 : ℝ) * ε ^ 2 := by norm_num
  calc ∑ y : Site M, ∑ ω : BlockOffset, ∑ d : Directions,
          plaqDefect (embedAxial M W) (blockFineSite M y ω) d.val.1 d.val.2
      ≤ ∑ _y : Site M, ((509 / 3 : ℝ) * ε ^ 2) := Finset.sum_le_sum fun y _ => hblk y
    _ = (Fintype.card (Site M) : ℝ) * ((509 / 3 : ℝ) * ε ^ 2) := by simp [Finset.sum_const]
    _ = (509 / 3 : ℝ) * (Fintype.card (Site M) : ℝ) * ε ^ 2 := by ring

/-- **Theorem 2A (Exact `2⁴`-Block Axial-Gauge Normalized Partition Function Lower Bound):** -/
theorem su3_wilson_partition_lower_bound_axial (M : ℕ+) {β ε c : ℝ}
    (hβ : 0 ≤ β) (hε : 0 < ε) (hc_pos : 0 < c)
    (hc : c ≤ (su3Haar (frobBall ε)).toReal) :
    (c ^ 49 * Real.exp (-(509 / 3 : ℝ) * β * ε ^ 2)) ^ Fintype.card (Site M) ≤
      ∫ U : Configuration su3GaugeGroup (evenSide M),
        Real.exp (-β * wilsonEnergy U) ∂wilsonPrior (evenSide M) := by
  have hcontE : Continuous (fun U : Configuration su3GaugeGroup (evenSide M) =>
      Real.exp (-β * wilsonEnergy U)) :=
    Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_continuous (evenSide M)))
  have hZ_eq : ∫ U, Real.exp (-β * wilsonEnergy U) ∂wilsonPrior (evenSide M) =
      ∫ W, Real.exp (-β * wilsonEnergy (embedAxial M W)) ∂axialPrior M := by
    have hpt : (fun U => Real.exp (-β * wilsonEnergy U)) =
        fun U => Real.exp (-β * wilsonEnergy (blockAxialFix M U)) := by
      funext U; rw [blockAxialFix_preserves_wilsonEnergy]
    rw [hpt]
    exact blockAxialFix_haar_zero_jacobian M hcontE
  rw [hZ_eq]
  let B : Set (BlockAxialConfig M) := Set.univ.pi fun _ => frobBall ε
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => frobBall_measurableSet ε
  have hint : Integrable (fun W : BlockAxialConfig M =>
      Real.exp (-β * wilsonEnergy (embedAxial M W))) (axialPrior M) :=
    (hcontE.comp (embedAxial_continuous M)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have henergy_le (W : BlockAxialConfig M) (hW : W ∈ B) :
      wilsonEnergy (embedAxial M W) ≤ (509 / 3 : ℝ) * (Fintype.card (Site M) : ℝ) * ε ^ 2 :=
    axial_wilsonEnergy_le M hε W fun e => hW e (Set.mem_univ _)
  have hmeas_B : (c ^ 49) ^ Fintype.card (Site M) ≤ (axialPrior M B).toReal := by
    have hpi : axialPrior M B = ∏ _e : BlockDynEdge M, su3Haar (frobBall ε) := by
      unfold axialPrior B
      exact Measure.pi_pi (fun _ : BlockDynEdge M => su3Haar) (fun _ => frobBall ε)
    rw [hpi, Finset.prod_const, Finset.card_univ, card_blockDynEdge, ENNReal.toReal_pow, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hc_pos.le hc 49) _
  let c_exp : ℝ := Real.exp (-β * ((509 / 3 : ℝ) * (Fintype.card (Site M) : ℝ) * ε ^ 2))
  have hc_eq : c_exp = (Real.exp (-(509 / 3 : ℝ) * β * ε ^ 2)) ^ Fintype.card (Site M) := by
    dsimp [c_exp]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hrestrict : (axialPrior M B).toReal * c_exp ≤
      ∫ W : BlockAxialConfig M, Real.exp (-β * wilsonEnergy (embedAxial M W)) ∂axialPrior M := by
    calc (axialPrior M B).toReal * c_exp
        = ∫ _W in B, c_exp ∂axialPrior M := by rw [setIntegral_const, smul_eq_mul]; rfl
      _ ≤ ∫ W in B, Real.exp (-β * wilsonEnergy (embedAxial M W)) ∂axialPrior M := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn hB_meas ?_
            intro W hW
            exact Real.exp_le_exp.mpr (by nlinarith [henergy_le W hW])
      _ ≤ ∫ W, Real.exp (-β * wilsonEnergy (embedAxial M W)) ∂axialPrior M :=
            setIntegral_le_integral hint (ae_of_all _ fun _ => (Real.exp_pos _).le)
  calc (c ^ 49 * Real.exp (-(509 / 3 : ℝ) * β * ε ^ 2)) ^ Fintype.card (Site M)
      = (c ^ 49) ^ Fintype.card (Site M) *
          (Real.exp (-(509 / 3 : ℝ) * β * ε ^ 2)) ^ Fintype.card (Site M) := mul_pow _ _ _
    _ = (c ^ 49) ^ Fintype.card (Site M) * c_exp := by rw [hc_eq]
    _ ≤ (axialPrior M B).toReal * c_exp := mul_le_mul_of_nonneg_right hmeas_B (Real.exp_pos _).le
    _ ≤ ∫ W, Real.exp (-β * wilsonEnergy (embedAxial M W)) ∂axialPrior M := hrestrict

/-- Sharpened `2⁴`-block axial-gauge Peierls per-plaquette factor for any Haar ball floor `c > 0`:
`peierlsFactorAxial c ε β δ = c ^ (-49/16) * exp(-β * (δ - (509/48) ε²))`. -/
def peierlsFactorAxial (c ε β δ : ℝ) : ℝ :=
  c ^ (-(49 : ℝ) / 16) * Real.exp (-β * (δ - (509 / 48 : ℝ) * ε ^ 2))

theorem peierlsFactorAxial_pos {c : ℝ} (hc : 0 < c) (ε β δ : ℝ) :
    0 < peierlsFactorAxial c ε β δ := by
  unfold peierlsFactorAxial
  exact mul_pos (Real.rpow_pos_of_pos hc _) (Real.exp_pos _)

/-- Sharpened `2⁴`-block axial-gauge large-field polymer activity:
`blockLargeFieldActivityAxial c ε β δ = 96 * (peierlsFactorAxial c ε β δ)^(1/6)`. -/
def blockLargeFieldActivityAxial (c ε β δ : ℝ) : ℝ :=
  96 * (peierlsFactorAxial c ε β δ) ^ ((1 : ℝ) / 6)

theorem blockLargeFieldActivityAxial_pos {c : ℝ} (hc : 0 < c) (ε β δ : ℝ) :
    0 < blockLargeFieldActivityAxial c ε β δ := by
  unfold blockLargeFieldActivityAxial
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (peierlsFactorAxial_pos hc ε β δ) _)

private def sharpRamp (a b x : ℝ) : ℝ :=
  max 0 (min 1 ((x - a) / (b - a)))

private lemma sharpRamp_continuous (a b : ℝ) : Continuous (sharpRamp a b) := by
  unfold sharpRamp; fun_prop

private lemma sharpRamp_nonneg (a b x : ℝ) : 0 ≤ sharpRamp a b x := le_max_left _ _

private lemma sharpRamp_le_one (a b x : ℝ) : sharpRamp a b x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma sharpRamp_eq_zero_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    sharpRamp a b x = 0 := by
  unfold sharpRamp
  have h1 : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

private lemma sharpRamp_eq_one_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    sharpRamp a b x = 1 := by
  unfold sharpRamp
  have h1 : 1 ≤ (x - a) / (b - a) := by rw [one_le_div (by linarith)]; linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

/-- **Theorem 2B (SHARPENED AXIAL-GAUGE VOLUME-UNIFORM 4D `SU(3)` PEIERLS SUPPRESSION — SINGLE ORIENTATION):** -/
theorem su3_4d_large_field_peierls_axial (M : ℕ+) {β δ ε c : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hε : 0 < ε) (hc_pos : 0 < c)
    (hc : c ≤ (su3Haar (frobBall ε)).toReal)
    (dir : Directions) (S : Finset (Site (evenSide M))) :
    (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
        {U | ∀ x ∈ S, δ ≤ plaqDefect U x dir.val.1 dir.val.2}).toReal ≤
      (peierlsFactorAxial c ε β δ) ^ S.card := by
  let l := evenSide M
  let E : Set (Configuration su3GaugeGroup l) :=
    {U | ∀ x ∈ S, δ ≤ plaqDefect U x dir.val.1 dir.val.2}
  have hE_closed : IsClosed E := by
    have heq : E = ⋂ x ∈ S, {U | δ ≤ plaqDefect U x dir.val.1 dir.val.2} := by
      ext U; simp only [E, Set.mem_setOf_eq, Set.mem_iInter]; rfl
    rw [heq]
    exact isClosed_biInter fun x _ => isClosed_le continuous_const (plaqDefect_continuous x _ _)
  have hE_meas : MeasurableSet E := hE_closed.measurableSet
  let Z : ℝ := ∫ U, Real.exp (-β * wilsonEnergy U) ∂wilsonPrior l
  have hZ_lo : (c ^ 49 * Real.exp (-(509 / 3 : ℝ) * β * ε ^ 2)) ^ Fintype.card (Site M) ≤ Z :=
    su3_wilson_partition_lower_bound_axial M hβ.le hε hc_pos hc
  have hZ_pos : 0 < Z :=
    lt_of_lt_of_le (pow_pos (mul_pos (pow_pos hc_pos 49) (Real.exp_pos _)) _) hZ_lo
  have hcont_int {f : Configuration su3GaugeGroup l → ℝ} (hf : Continuous f)
      {μ : Measure (Configuration su3GaugeGroup l)} [IsFiniteMeasure μ] : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbound_lt : ∀ δ' : ℝ, 0 < δ' → δ' < δ →
      (wilsonLaw su3GaugeGroup l β su3Haar E).toReal ≤ (peierlsFactorAxial c ε β δ') ^ S.card := by
    intro δ' _ hδ'lt
    let g : Site l → C(ℝ, ℝ) := fun x =>
      if x ∈ S then ⟨sharpRamp δ' δ, sharpRamp_continuous δ' δ⟩ else ContinuousMap.const ℝ 1
    have hg_nn (x : Site l) (r : ℝ) : 0 ≤ g x r := by
      dsimp [g]; split_ifs
      · exact sharpRamp_nonneg δ' δ r
      · norm_num
    have hprob_le : (wilsonLaw su3GaugeGroup l β su3Haar E).toReal ≤
        wilsonInt M β (plaqProd dir g) / Z := by
      have h1 : (wilsonLaw su3GaugeGroup l β su3Haar E).toReal =
          ∫ U, E.indicator (1 : Configuration su3GaugeGroup l → ℝ) U ∂wilsonLaw su3GaugeGroup l β su3Haar := by
        rw [integral_indicator_one hE_meas]; rfl
      rw [h1]
      have h2 : (∫ U, E.indicator (1 : Configuration su3GaugeGroup l → ℝ) U ∂wilsonLaw su3GaugeGroup l β su3Haar) ≤
          ∫ U, plaqProd dir g U ∂wilsonLaw su3GaugeGroup l β su3Haar := by
        haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup l β su3Haar) :=
          su3WilsonLaw_isProbability l β
        refine integral_mono ((integrable_const (1 : ℝ)).indicator hE_meas)
          (hcont_int (plaqProd_continuous dir g)) fun U => ?_
        by_cases hU : U ∈ E
        · rw [Set.indicator_of_mem hU]
          have hprod1 : plaqProd dir g U = 1 := by
            unfold plaqProd
            refine Finset.prod_eq_one fun x _ => ?_
            dsimp [g]; split_ifs with hx
            · exact sharpRamp_eq_one_of_ge hδ'lt (hU x hx)
            · rfl
          rw [hprod1]; rfl
        · rw [Set.indicator_of_notMem hU]
          exact Finset.prod_nonneg fun x _ => hg_nn x _
      have h3 : (∫ U, plaqProd dir g U ∂wilsonLaw su3GaugeGroup l β su3Haar) =
          wilsonInt M β (plaqProd dir g) / Z := by
        unfold wilsonLaw wilsonInt; dsimp only
        have hm : Measurable (fun U : Configuration su3GaugeGroup l =>
            ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z)) :=
          ((Real.continuous_exp.measurable.comp
            (measurable_const.mul (su3_wilsonEnergy_continuous l).measurable)).div_const _).ennreal_ofReal
        change (∫ U, plaqProd dir g U ∂(wilsonPrior l).withDensity
            (fun U => ENNReal.ofReal (Real.exp (-β * wilsonEnergy U) / Z))) = _
        rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        simp_rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ_pos.le), smul_eq_mul,
          div_mul_eq_mul_div, integral_div]
        congr 1; refine integral_congr_ae (.of_forall fun U => mul_comm _ _)
      exact h2.trans_eq h3
    have hall_le : wilsonInt M β (plaqProd dir (fun _ => ⟨sharpRamp δ' δ, sharpRamp_continuous δ' δ⟩)) ≤
        Real.exp (-β * δ') ^ Fintype.card (Site l) := by
      dsimp [wilsonInt]
      have hpt (U : Configuration su3GaugeGroup l) :
          plaqProd dir (fun _ => ⟨sharpRamp δ' δ, sharpRamp_continuous δ' δ⟩) U *
              Real.exp (-β * wilsonEnergy U) ≤
            Real.exp (-β * δ') ^ Fintype.card (Site l) := by
        by_cases hall : ∀ x : Site l, δ' ≤ plaqDefect U x dir.val.1 dir.val.2
        · have hprod_le : plaqProd dir (fun _ => ⟨sharpRamp δ' δ, sharpRamp_continuous δ' δ⟩) U ≤ 1 :=
            Finset.prod_le_one (fun x _ => sharpRamp_nonneg δ' δ _) (fun x _ => sharpRamp_le_one δ' δ _)
          have hen_ge : (Fintype.card (Site l) : ℝ) * δ' ≤ wilsonEnergy U := by
            rw [wilsonEnergy_eq_sum_plaqDefect, Fintype.sum_prod_type]
            calc (Fintype.card (Site l) : ℝ) * δ'
                = ∑ _x : Site l, δ' := by simp [Finset.sum_const]
              _ ≤ ∑ x : Site l, plaqDefect U x dir.val.1 dir.val.2 :=
                    Finset.sum_le_sum fun x _ => hall x
              _ ≤ ∑ x : Site l, ∑ d : Directions, plaqDefect U x d.val.1 d.val.2 :=
                    Finset.sum_le_sum fun x _ => Finset.single_le_sum
                      (fun d _ => plaqDefect_nonneg U x d.val.1 d.val.2) (Finset.mem_univ dir)
          have hexp_le : Real.exp (-β * wilsonEnergy U) ≤ Real.exp (-β * δ') ^ Fintype.card (Site l) := by
            rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
          exact (mul_le_of_le_one_left (Real.exp_pos _).le hprod_le).trans hexp_le
        · push Not at hall
          obtain ⟨x₀, hx₀⟩ := hall
          have h0 : plaqProd dir (fun _ => ⟨sharpRamp δ' δ, sharpRamp_continuous δ' δ⟩) U = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ x₀) (sharpRamp_eq_zero_of_le hδ'lt hx₀.le)
          rw [h0, zero_mul]; exact pow_nonneg (Real.exp_pos _).le _
      calc ∫ U, plaqProd dir (fun _ => ⟨sharpRamp δ' δ, sharpRamp_continuous δ' δ⟩) U *
              Real.exp (-β * wilsonEnergy U) ∂wilsonPrior l
          ≤ ∫ _U, Real.exp (-β * δ') ^ Fintype.card (Site l) ∂wilsonPrior l :=
            integral_mono (hcont_int ((plaqProd_continuous _ _).mul
              (Real.continuous_exp.comp (continuous_const.mul (su3_wilsonEnergy_continuous l)))))
              (integrable_const _) hpt
        _ = Real.exp (-β * δ') ^ Fintype.card (Site l) := by rw [integral_const, probReal_univ, one_smul]
    have hch := su3_4d_plaquette_chessboard M hβ.le dir g hg_nn
    have hrhs_prod : (∏ x : Site l, wilsonInt M β (plaqProd dir (fun _ => g x))) ≤
        (Real.exp (-β * δ') ^ Fintype.card (Site l)) ^ S.card * Z ^ (Fintype.card (Site l) - S.card) := by
      have hsplit : (∏ x : Site l, wilsonInt M β (plaqProd dir (fun _ => g x))) =
          (∏ x ∈ S, wilsonInt M β (plaqProd dir (fun _ => g x))) *
          (∏ x ∈ Finset.univ \ S, wilsonInt M β (plaqProd dir (fun _ => g x))) := by
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      rw [hsplit]
      have h1 : (∏ x ∈ S, wilsonInt M β (plaqProd dir (fun _ => g x))) ≤
          (Real.exp (-β * δ') ^ Fintype.card (Site l)) ^ S.card := by
        calc ∏ x ∈ S, wilsonInt M β (plaqProd dir (fun _ => g x))
            ≤ ∏ _x ∈ S, Real.exp (-β * δ') ^ Fintype.card (Site l) := by
              refine Finset.prod_le_prod (fun x _ => integral_nonneg fun U =>
                mul_nonneg (Finset.prod_nonneg fun _ _ => hg_nn _ _) (Real.exp_pos _).le) fun x hx => ?_
              have hgx : g x = ⟨sharpRamp δ' δ, sharpRamp_continuous δ' δ⟩ := by simp [g, hx]
              rw [hgx]; exact hall_le
          _ = (Real.exp (-β * δ') ^ Fintype.card (Site l)) ^ S.card := by rw [Finset.prod_const]
      have h2 : (∏ x ∈ Finset.univ \ S, wilsonInt M β (plaqProd dir (fun _ => g x))) =
          Z ^ (Fintype.card (Site l) - S.card) := by
        have hterm (x : Site l) (hx : x ∈ Finset.univ \ S) :
            wilsonInt M β (plaqProd dir (fun _ => g x)) = Z := by
          have hnot : x ∉ S := (Finset.mem_sdiff.mp hx).2
          have hgx : g x = ContinuousMap.const ℝ 1 := by simp [g, hnot]
          dsimp [wilsonInt, plaqProd, Z]
          simp only [hgx, ContinuousMap.const_apply, Finset.prod_const_one, one_mul]; rfl
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_sdiff,
          Finset.inter_univ, Finset.card_univ]
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hZ_pos.le _)
    have hV_pos : 0 < Fintype.card (Site l) := Fintype.card_pos
    have hS_le : S.card ≤ Fintype.card (Site l) := Finset.card_le_univ S
    have hpow_ratio : (wilsonInt M β (plaqProd dir g) / Z) ^ Fintype.card (Site l) ≤
        ((peierlsFactorAxial c ε β δ') ^ S.card) ^ Fintype.card (Site l) := by
      rw [div_pow, div_le_iff₀ (pow_pos hZ_pos _)]
      have hZ_split : Z ^ Fintype.card (Site l) = Z ^ S.card * Z ^ (Fintype.card (Site l) - S.card) := by
        rw [← pow_add, Nat.add_sub_of_le hS_le]
      have hPF_eq : ((peierlsFactorAxial c ε β δ') ^ S.card) ^ Fintype.card (Site l) * Z ^ S.card ≥
          (Real.exp (-β * δ') ^ Fintype.card (Site l)) ^ S.card := by
        have hbase : Real.exp (-β * δ') ^ Fintype.card (Site l) ≤
            (peierlsFactorAxial c ε β δ') ^ Fintype.card (Site l) * Z := by
          have h16 : (peierlsFactorAxial c ε β δ') ^ 16 * (c ^ 49 * Real.exp (-(509 / 3 : ℝ) * β * ε ^ 2)) =
              Real.exp (-β * δ') ^ 16 := by
            unfold peierlsFactorAxial
            rw [mul_pow, ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc_pos.le,
              show (-(49 : ℝ) / 16) * (16 : ℕ) = (-49 : ℝ) by norm_num,
              Real.rpow_neg hc_pos.le, show (49 : ℝ) = ((49 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have hne : c ^ 49 ≠ 0 := (pow_pos hc_pos 49).ne'
            rw [mul_assoc, ← mul_assoc (Real.exp _ ^ 16), mul_comm (Real.exp _ ^ 16),
              mul_assoc, inv_mul_cancel_left₀ hne, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
            congr 1; ring
          have hcard16 : Fintype.card (Site l) = 16 * Fintype.card (Site M) := card_site_evenSide M
          rw [hcard16, pow_mul, pow_mul]
          calc (Real.exp (-β * δ') ^ 16) ^ Fintype.card (Site M)
              = ((peierlsFactorAxial c ε β δ') ^ 16 *
                  (c ^ 49 * Real.exp (-(509 / 3 : ℝ) * β * ε ^ 2))) ^ Fintype.card (Site M) := by rw [h16]
            _ = ((peierlsFactorAxial c ε β δ') ^ 16) ^ Fintype.card (Site M) *
                  (c ^ 49 * Real.exp (-(509 / 3 : ℝ) * β * ε ^ 2)) ^ Fintype.card (Site M) := mul_pow _ _ _
            _ ≤ ((peierlsFactorAxial c ε β δ') ^ 16) ^ Fintype.card (Site M) * Z :=
                  mul_le_mul_of_nonneg_left hZ_lo (pow_nonneg (pow_nonneg (peierlsFactorAxial_pos hc_pos ε β δ').le 16) _)
        calc (Real.exp (-β * δ') ^ Fintype.card (Site l)) ^ S.card
            ≤ ((peierlsFactorAxial c ε β δ') ^ Fintype.card (Site l) * Z) ^ S.card :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ = ((peierlsFactorAxial c ε β δ') ^ S.card) ^ Fintype.card (Site l) * Z ^ S.card := by
              rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
      calc wilsonInt M β (plaqProd dir g) ^ Fintype.card (Site l)
          ≤ (Real.exp (-β * δ') ^ Fintype.card (Site l)) ^ S.card * Z ^ (Fintype.card (Site l) - S.card) :=
            hch.trans hrhs_prod
        _ ≤ (((peierlsFactorAxial c ε β δ') ^ S.card) ^ Fintype.card (Site l) * Z ^ S.card) *
              Z ^ (Fintype.card (Site l) - S.card) :=
            mul_le_mul_of_nonneg_right hPF_eq (pow_nonneg hZ_pos.le _)
        _ = ((peierlsFactorAxial c ε β δ') ^ S.card) ^ Fintype.card (Site l) * Z ^ Fintype.card (Site l) := by
            rw [mul_assoc, ← hZ_split]
    have hratio_le : wilsonInt M β (plaqProd dir g) / Z ≤ (peierlsFactorAxial c ε β δ') ^ S.card := by
      by_contra hgt; push Not at hgt
      have hpow_gt := pow_lt_pow_left₀ hgt (pow_nonneg (peierlsFactorAxial_pos hc_pos ε β δ').le _) hV_pos.ne'
      linarith
    exact hprob_le.trans hratio_le
  have hlim : Tendsto (fun n : ℕ => (peierlsFactorAxial c ε β (δ * ((n : ℝ) + 1) / ((n : ℝ) + 2))) ^ S.card)
      atTop (𝓝 ((peierlsFactorAxial c ε β δ) ^ S.card)) := by
    have hδ_lim : Tendsto (fun n : ℕ => δ * ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 δ) := by
      have hfrac : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have hrew : (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) = fun n : ℕ => 1 - 1 / ((n : ℝ) + 2) := by
          funext n; have hne : (n : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hne]; ring
        rw [hrew]
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
            dsimp only [Function.comp_def]; push_cast; ring_nf
        simpa using tendsto_const_nhds.sub h0
      simpa [mul_div_assoc] using hfrac.const_mul δ
    have hcont_pf : Continuous (fun d : ℝ => (peierlsFactorAxial c ε β d) ^ S.card) := by
      unfold peierlsFactorAxial; fun_prop
    exact (hcont_pf.tendsto δ).comp hδ_lim
  refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlt1 : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hn2]; linarith
  exact hbound_lt _ (by positivity) (by rw [mul_div_assoc]; nlinarith)

/-- **Theorem 2C (SHARPENED AXIAL-GAUGE MIXED-ORIENTATION 4D `SU(3)` PEIERLS SUPPRESSION):** -/
theorem su3_4d_large_field_peierls_mixed_axial (M : ℕ+) {β δ ε c : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hε : 0 < ε) (hc_pos : 0 < c)
    (hc : c ≤ (su3Haar (frobBall ε)).toReal)
    (hdecay : peierlsFactorAxial c ε β δ ≤ 1)
    (P_S : Finset (Site (evenSide M) × Directions)) :
    (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
        {U | ∀ p ∈ P_S, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2}).toReal ≤
      (peierlsFactorAxial c ε β δ) ^ ((P_S.card : ℝ) / 6) := by
  classical
  let sliceDir (d : Directions) : Finset (Site (evenSide M)) :=
    (P_S.filter fun p => p.2 = d).image Prod.fst
  have hsum_card : ∑ d : Directions, (sliceDir d).card = P_S.card := by
    have hcard_eq (d : Directions) : (sliceDir d).card = (P_S.filter fun p => p.2 = d).card := by
      apply Finset.card_image_of_injOn
      intro p hp q hq hfst
      exact Prod.ext hfst ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
    simp_rw [hcard_eq]
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp
    · intro d₁ _ d₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcard_dir : Fintype.card Directions = 6 := by decide
  obtain ⟨d₀, _, hd₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset Directions)
    (fun d => (sliceDir d).card) ⟨⟨(0, 1), by decide⟩, Finset.mem_univ _⟩
  have hd₀_ge : P_S.card ≤ 6 * (sliceDir d₀).card := by
    calc P_S.card = ∑ d : Directions, (sliceDir d).card := hsum_card.symm
      _ ≤ ∑ _d : Directions, (sliceDir d₀).card := Finset.sum_le_sum fun d _ => hd₀_max d (Finset.mem_univ d)
      _ = 6 * (sliceDir d₀).card := by simp [Finset.sum_const, hcard_dir]
  have hsub : {U : Configuration su3GaugeGroup (evenSide M) |
        ∀ p ∈ P_S, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2} ⊆
      {U : Configuration su3GaugeGroup (evenSide M) |
        ∀ x ∈ sliceDir d₀, δ ≤ plaqDefect U x d₀.val.1 d₀.val.2} := by
    intro U hU x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpS, hpd⟩ := Finset.mem_filter.mp hp
    have := hU p hpS; rwa [hpd] at this
  haveI : IsProbabilityMeasure (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar) :=
    su3WilsonLaw_isProbability (evenSide M) β
  have hmono : (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
        {U | ∀ p ∈ P_S, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2}).toReal ≤
      (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
        {U | ∀ x ∈ sliceDir d₀, δ ≤ plaqDefect U x d₀.val.1 d₀.val.2}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hpeierls := su3_4d_large_field_peierls_axial M hβ hδ hε hc_pos hc d₀ (sliceDir d₀)
  have hpow_le : (peierlsFactorAxial c ε β δ) ^ (sliceDir d₀).card ≤
      (peierlsFactorAxial c ε β δ) ^ ((P_S.card : ℝ) / 6) := by
    rw [← Real.rpow_natCast]
    have hexp_le : (P_S.card : ℝ) / 6 ≤ ((sliceDir d₀).card : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      have hcomm : P_S.card ≤ (sliceDir d₀).card * 6 := by linarith [hd₀_ge]
      exact_mod_cast hcomm
    exact Real.rpow_le_rpow_of_exponent_ge (peierlsFactorAxial_pos hc_pos ε β δ) hdecay hexp_le
  exact hmono.trans (hpeierls.trans hpow_le)

/-- **Theorem 2D (SHARPENED AXIAL-GAUGE `2⁴`-BLOCK LARGE-FIELD PEIERLS POLYMER BOUND):** -/
theorem su3_4d_block_large_field_peierls_axial (M : ℕ+) {β δ ε c : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hε : 0 < ε) (hc_pos : 0 < c)
    (hc : c ≤ (su3Haar (frobBall ε)).toReal)
    (hdecay : peierlsFactorAxial c ε β δ ≤ 1)
    (X : Finset (Site M)) :
    (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
        {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y}).toReal ≤
      (blockLargeFieldActivityAxial c ε β δ) ^ X.card := by
  classical
  let μ := wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
  haveI : IsProbabilityMeasure μ := su3WilsonLaw_isProbability (evenSide M) β
  let Witness := {y : Site M // y ∈ X} → BlockOffset × Directions
  let plaqOf (f : Witness) : Finset (Site (evenSide M) × Directions) :=
    X.attach.image fun y => (blockFineSite M y.1 (f y).1, (f y).2)
  have hcard_plaq (f : Witness) : (plaqOf f).card = X.card := by
    unfold plaqOf
    rw [Finset.card_image_of_injOn, Finset.card_attach]
    intro y₁ _ y₂ _ heq
    have hb := congrArg (fun p => fineSiteBlock M p.1) heq
    simp only [fineSiteBlock_blockFineSite] at hb
    exact Subtype.ext hb
  have hsub : {U : Configuration su3GaugeGroup (evenSide M) | ∀ y ∈ X, IsLargeFieldBlock M δ U y} ⊆
      ⋃ f : Witness, {U | ∀ p ∈ plaqOf f, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2} := by
    intro U hU
    have hex : ∀ y : {y : Site M // y ∈ X},
        ∃ q : BlockOffset × Directions, δ ≤ plaqDefect U (blockFineSite M y.1 q.1) q.2.val.1 q.2.val.2 := by
      intro ⟨y, hy⟩
      obtain ⟨p, hp, hdef⟩ := (isLargeFieldBlock_iff M δ U y).mp (hU y hy)
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨q, hdef⟩
    choose f hf using hex
    refine Set.mem_iUnion.mpr ⟨f, fun p hp => ?_⟩
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hp
    exact hf y
  have hunion : μ {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y} ≤
      ∑ f : Witness, μ {U | ∀ p ∈ plaqOf f, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2} := by
    calc μ {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y}
        ≤ μ (⋃ f ∈ (Finset.univ : Finset Witness),
              {U | ∀ p ∈ plaqOf f, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2}) := by
            refine measure_mono (hsub.trans ?_)
            intro U hU; obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hU
            exact Set.mem_biUnion (Finset.mem_univ f) hf
      _ ≤ ∑ f ∈ (Finset.univ : Finset Witness),
            μ {U | ∀ p ∈ plaqOf f, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2} :=
          measure_biUnion_finset_le _ _
  have htoReal : (μ {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y}).toReal ≤
      ∑ f : Witness, (μ {U | ∀ p ∈ plaqOf f, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2}).toReal := by
    have hfin : ∀ f ∈ (Finset.univ : Finset Witness),
        μ {U | ∀ p ∈ plaqOf f, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2} ≠ ⊤ :=
      fun _ _ => measure_ne_top _ _
    have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hunion
    rwa [ENNReal.toReal_sum hfin] at h1
  have hterm (f : Witness) :
      (μ {U | ∀ p ∈ plaqOf f, δ ≤ plaqDefect U p.1 p.2.val.1 p.2.val.2}).toReal ≤
        ((peierlsFactorAxial c ε β δ) ^ ((1 : ℝ) / 6)) ^ X.card := by
    have hmix := su3_4d_large_field_peierls_mixed_axial M hβ hδ hε hc_pos hc hdecay (plaqOf f)
    rw [hcard_plaq f] at hmix
    refine hmix.trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (peierlsFactorAxial_pos hc_pos ε β δ).le]
    congr 1; ring
  have hcardW : Fintype.card Witness = 96 ^ X.card := by
    dsimp [Witness]
    rw [Fintype.card_fun, Fintype.card_prod, card_blockOffset,
      show Fintype.card Directions = 6 by decide, Fintype.card_coe]
  calc (μ {U | ∀ y ∈ X, IsLargeFieldBlock M δ U y}).toReal
      ≤ ∑ _f : Witness, ((peierlsFactorAxial c ε β δ) ^ ((1 : ℝ) / 6)) ^ X.card :=
        htoReal.trans (Finset.sum_le_sum fun f _ => hterm f)
    _ = (Fintype.card Witness : ℝ) * ((peierlsFactorAxial c ε β δ) ^ ((1 : ℝ) / 6)) ^ X.card := by
        simp [Finset.sum_const]
    _ = (96 : ℝ) ^ X.card * ((peierlsFactorAxial c ε β δ) ^ ((1 : ℝ) / 6)) ^ X.card := by
        rw [hcardW, Nat.cast_pow]; norm_num
    _ = (blockLargeFieldActivityAxial c ε β δ) ^ X.card := by
        unfold blockLargeFieldActivityAxial; rw [mul_pow]

/-- Explicit 8D grid Haar ball floor at `ε = 1 / 18`. -/
def floor8D_inv18 : ℝ :=
  ((1109 * 320 * 160 * 160 * 185 * 160 * 453 * 453 : ℕ) : ℝ)⁻¹

lemma floor8D_inv18_pos : 0 < floor8D_inv18 := by
  unfold floor8D_inv18; norm_num

lemma su3Haar_frobBall_ge_inv18 : floor8D_inv18 ≤ (su3Haar (frobBall (1 / 18 : ℝ))).toReal := by
  unfold floor8D_inv18
  have hpi_lt : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hpi2 : Real.pi ^ 2 < (31416 / 10000 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
  apply su3Haar_frobBall_ge_of_8d_grid (by norm_num) 1109 320 160 160 185 160 453
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have heq : 6 * (2 * Real.pi / (1109 : ℕ)) ^ 2 + 2 * (Real.pi / (320 : ℕ)) ^ 2 +
        2 * (Real.pi / 2 / (160 : ℕ)) ^ 2 + 2 * (Real.pi / 2 / (160 : ℕ)) ^ 2 =
        (24 / (1109 : ℝ) ^ 2 + 2 / (320 : ℝ) ^ 2 + 1 / (160 : ℝ) ^ 2) * Real.pi ^ 2 := by
      push_cast; ring
    rw [heq]; nlinarith
  · have heq : (3 / 2 : ℝ) * (2 * Real.pi / 3 / (185 : ℕ)) ^ 2 +
        2 * (2 * Real.pi / (453 : ℕ)) ^ 2 + 2 * (Real.pi / 2 / (160 : ℕ)) ^ 2 =
        (2 / (3 * (185 : ℝ) ^ 2) + 8 / (453 : ℝ) ^ 2 + 1 / (2 * (160 : ℝ) ^ 2)) * Real.pi ^ 2 := by
      push_cast; ring
    rw [heq]; nlinarith

/-- Explicit 8D grid Haar ball floor at `ε = 1 / 12`. -/
def floor8D_inv12 : ℝ :=
  ((739 * 214 * 107 * 107 * 124 * 107 * 302 * 302 : ℕ) : ℝ)⁻¹

lemma floor8D_inv12_pos : 0 < floor8D_inv12 := by
  unfold floor8D_inv12; norm_num

lemma su3Haar_frobBall_ge_inv12 : floor8D_inv12 ≤ (su3Haar (frobBall (1 / 12 : ℝ))).toReal := by
  unfold floor8D_inv12
  have hpi_lt : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hpi2 : Real.pi ^ 2 < (31416 / 10000 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
  apply su3Haar_frobBall_ge_of_8d_grid (by norm_num) 739 214 107 107 124 107 302
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have heq : 6 * (2 * Real.pi / (739 : ℕ)) ^ 2 + 2 * (Real.pi / (214 : ℕ)) ^ 2 +
        2 * (Real.pi / 2 / (107 : ℕ)) ^ 2 + 2 * (Real.pi / 2 / (107 : ℕ)) ^ 2 =
        (24 / (739 : ℝ) ^ 2 + 2 / (214 : ℝ) ^ 2 + 1 / (107 : ℝ) ^ 2) * Real.pi ^ 2 := by
      push_cast; ring
    rw [heq]; nlinarith
  · have heq : (3 / 2 : ℝ) * (2 * Real.pi / 3 / (124 : ℕ)) ^ 2 +
        2 * (2 * Real.pi / (302 : ℕ)) ^ 2 + 2 * (Real.pi / 2 / (107 : ℕ)) ^ 2 =
        (2 / (3 * (124 : ℝ) ^ 2) + 8 / (302 : ℝ) ^ 2 + 1 / (2 * (107 : ℝ) ^ 2)) * Real.pi ^ 2 := by
      push_cast; ring
    rw [heq]; nlinarith

/-- **Theorem 2E (UNCONDITIONAL 8D AXIAL PEIERLS DECAY AT `δ = 1/2`: `β ≥ 370` `< exp(-1)` & `β ≥ 431` `< 321/100000`):** -/
theorem su3_block_peierls_8d_explicit_at_half (M : ℕ+) {β : ℝ} (hβ : 370 ≤ β)
    (X : Finset (Site M)) :
    blockLargeFieldActivityAxial floor8D_inv18 (1 / 18) β (1 / 2) < Real.exp (-1) ∧
    (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
        {U | ∀ y ∈ X, IsLargeFieldBlock M (1 / 2) U y}).toReal ≤
      Real.exp (-(X.card : ℝ)) ∧
    (431 ≤ β → blockLargeFieldActivityAxial floor8D_inv18 (1 / 18) β (1 / 2) < 321 / 100000) := by
  set N : ℕ := 1109 * 320 * 160 * 160 * 185 * 160 * 453 * 453
  have hNr : (0 : ℝ) < (N : ℝ) := by dsimp [N]; norm_num
  have hact_eq : blockLargeFieldActivityAxial floor8D_inv18 (1 / 18) β (1 / 2) =
      (96 * (N : ℝ) ^ ((49 : ℝ) / 96)) * Real.exp (-β * (7267 / 93312 : ℝ)) := by
    unfold blockLargeFieldActivityAxial peierlsFactorAxial floor8D_inv18
    rw [Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr hNr.le) _) (Real.exp_pos _).le,
      ← Real.rpow_mul (inv_nonneg.mpr hNr.le),
      show (-(49 : ℝ) / 16) * ((1 : ℝ) / 6) = -((49 : ℝ) / 96) by ring,
      Real.inv_rpow hNr.le, Real.rpow_neg hNr.le, inv_inv, ← Real.exp_mul, ← mul_assoc]
    congr 2; ring
  have h96 : (96 : ℝ) < Real.exp (457 / 100 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 457 / 100 by norm_num) 13
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h
    norm_num at h ⊢; linarith
  have hN10 : (N : ℝ) < Real.exp (4546 / 100 : ℝ) := by
    have hstep : (94254 / 1000 : ℝ) < Real.exp (2273 / 500 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2273 / 500 by norm_num) 18
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        Nat.cast_mul, pow_zero, pow_one, zero_add] at h
      norm_num at h ⊢; linarith
    have hpow10 : ((94254 / 1000 : ℝ)) ^ 10 < Real.exp (4546 / 100 : ℝ) := by
      calc ((94254 / 1000 : ℝ)) ^ 10 < (Real.exp (2273 / 500 : ℝ)) ^ 10 :=
            pow_lt_pow_left₀ hstep (by norm_num) (by decide)
        _ = Real.exp (4546 / 100 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
    have hnum : (N : ℝ) < ((94254 / 1000 : ℝ)) ^ 10 := by dsimp [N]; norm_num
    exact hnum.trans hpow10
  have hpref : 96 * (N : ℝ) ^ ((49 : ℝ) / 96) < Real.exp (2778 / 100 : ℝ) := by
    have hNpow : (N : ℝ) ^ ((49 : ℝ) / 96) < Real.exp ((4546 / 100 : ℝ) * (49 / 96 : ℝ)) := by
      calc (N : ℝ) ^ ((49 : ℝ) / 96)
          < (Real.exp (4546 / 100 : ℝ)) ^ ((49 : ℝ) / 96) :=
            Real.rpow_lt_rpow hNr.le hN10 (by norm_num)
        _ = Real.exp ((4546 / 100 : ℝ) * (49 / 96 : ℝ)) := (Real.exp_mul _ _).symm
    calc 96 * (N : ℝ) ^ ((49 : ℝ) / 96)
        < Real.exp (457 / 100 : ℝ) * Real.exp ((4546 / 100 : ℝ) * (49 / 96 : ℝ)) :=
          mul_lt_mul'' h96 hNpow (by norm_num) (Real.rpow_nonneg hNr.le _)
      _ = Real.exp (457 / 100 + (4546 / 100) * (49 / 96)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (2778 / 100 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
  have hlt_e1 : blockLargeFieldActivityAxial floor8D_inv18 (1 / 18) β (1 / 2) < Real.exp (-1) := by
    rw [hact_eq]
    calc (96 * (N : ℝ) ^ ((49 : ℝ) / 96)) * Real.exp (-β * (7267 / 93312 : ℝ))
        < Real.exp (2778 / 100 : ℝ) * Real.exp (-β * (7267 / 93312 : ℝ)) :=
          mul_lt_mul_of_pos_right hpref (Real.exp_pos _)
      _ = Real.exp (2778 / 100 - β * (7267 / 93312)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hpf_le1 : peierlsFactorAxial floor8D_inv18 (1 / 18) β (1 / 2) ≤ 1 := by
    have h1 : (peierlsFactorAxial floor8D_inv18 (1 / 18) β (1 / 2)) ^ ((1 : ℝ) / 6) < 1 := by
      have := hlt_e1.trans (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))
      unfold blockLargeFieldActivityAxial at this
      linarith [Real.rpow_pos_of_pos (peierlsFactorAxial_pos floor8D_inv18_pos (1 / 18) β (1 / 2)) ((1 : ℝ) / 6)]
    by_contra hgt; push Not at hgt
    have hge1 := Real.one_le_rpow hgt.le (show (0 : ℝ) ≤ 1 / 6 by norm_num)
    linarith
  have hprob : (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
      {U | ∀ y ∈ X, IsLargeFieldBlock M (1 / 2) U y}).toReal ≤ Real.exp (-(X.card : ℝ)) := by
    have hbd := su3_4d_block_large_field_peierls_axial M (by linarith) (by norm_num) (by norm_num)
      floor8D_inv18_pos su3Haar_frobBall_ge_inv18 hpf_le1 X
    have hpow : (blockLargeFieldActivityAxial floor8D_inv18 (1 / 18) β (1 / 2)) ^ X.card ≤
        Real.exp (-(X.card : ℝ)) := by
      calc _ ≤ (Real.exp (-1)) ^ X.card :=
            pow_le_pow_left₀ (blockLargeFieldActivityAxial_pos floor8D_inv18_pos _ _ _).le hlt_e1.le _
        _ = Real.exp (-(X.card : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    exact hbd.trans hpow
  refine ⟨hlt_e1, hprob, fun h431 => ?_⟩
  have hexp578 : (100000 / 321 : ℝ) < Real.exp (578 / 100 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 578 / 100 by norm_num) 17
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h
    norm_num at h ⊢; linarith
  have hexp_neg578 : Real.exp (-(578 / 100 : ℝ)) < 321 / 100000 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    simpa using hexp578
  rw [hact_eq]
  calc (96 * (N : ℝ) ^ ((49 : ℝ) / 96)) * Real.exp (-β * (7267 / 93312 : ℝ))
      < Real.exp (2778 / 100 : ℝ) * Real.exp (-β * (7267 / 93312 : ℝ)) :=
        mul_lt_mul_of_pos_right hpref (Real.exp_pos _)
    _ = Real.exp (2778 / 100 - β * (7267 / 93312)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(578 / 100 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ < 321 / 100000 := hexp_neg578

/-- **Theorem 2F (UNCONDITIONAL 8D AXIAL PEIERLS DECAY AT `δ = 1`: `β ≥ 176` `< exp(-1)` & `β ≥ 207` `< 321/100000`):** -/
theorem su3_block_peierls_8d_explicit_at_one (M : ℕ+) {β : ℝ} (hβ : 176 ≤ β)
    (X : Finset (Site M)) :
    blockLargeFieldActivityAxial floor8D_inv12 (1 / 12) β 1 < Real.exp (-1) ∧
    (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
        {U | ∀ y ∈ X, IsLargeFieldBlock M 1 U y}).toReal ≤
      Real.exp (-(X.card : ℝ)) ∧
    (207 ≤ β → blockLargeFieldActivityAxial floor8D_inv12 (1 / 12) β 1 < 321 / 100000) := by
  set N : ℕ := 739 * 214 * 107 * 107 * 124 * 107 * 302 * 302
  have hNr : (0 : ℝ) < (N : ℝ) := by dsimp [N]; norm_num
  have hact_eq : blockLargeFieldActivityAxial floor8D_inv12 (1 / 12) β 1 =
      (96 * (N : ℝ) ^ ((49 : ℝ) / 96)) * Real.exp (-β * (6403 / 41472 : ℝ)) := by
    unfold blockLargeFieldActivityAxial peierlsFactorAxial floor8D_inv12
    rw [Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.mpr hNr.le) _) (Real.exp_pos _).le,
      ← Real.rpow_mul (inv_nonneg.mpr hNr.le),
      show (-(49 : ℝ) / 16) * ((1 : ℝ) / 6) = -((49 : ℝ) / 96) by ring,
      Real.inv_rpow hNr.le, Real.rpow_neg hNr.le, inv_inv, ← Real.exp_mul, ← mul_assoc]
    congr 2; ring
  have h96 : (96 : ℝ) < Real.exp (457 / 100 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 457 / 100 by norm_num) 13
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h
    norm_num at h ⊢; linarith
  have hN10 : (N : ℝ) < Real.exp (4224 / 100 : ℝ) := by
    have hstep : (683 / 10 : ℝ) < Real.exp (4224 / 1000 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 4224 / 1000 by norm_num) 17
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        Nat.cast_mul, pow_zero, pow_one, zero_add] at h
      norm_num at h ⊢; linarith
    have hpow10 : ((683 / 10 : ℝ)) ^ 10 < Real.exp (4224 / 100 : ℝ) := by
      calc ((683 / 10 : ℝ)) ^ 10 < (Real.exp (4224 / 1000 : ℝ)) ^ 10 :=
            pow_lt_pow_left₀ hstep (by norm_num) (by decide)
        _ = Real.exp (4224 / 100 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
    have hnum : (N : ℝ) < ((683 / 10 : ℝ)) ^ 10 := by dsimp [N]; norm_num
    exact hnum.trans hpow10
  have hpref : 96 * (N : ℝ) ^ ((49 : ℝ) / 96) < Real.exp (2614 / 100 : ℝ) := by
    have hNpow : (N : ℝ) ^ ((49 : ℝ) / 96) < Real.exp ((4224 / 100 : ℝ) * (49 / 96 : ℝ)) := by
      calc (N : ℝ) ^ ((49 : ℝ) / 96)
          < (Real.exp (4224 / 100 : ℝ)) ^ ((49 : ℝ) / 96) :=
            Real.rpow_lt_rpow hNr.le hN10 (by norm_num)
        _ = Real.exp ((4224 / 100 : ℝ) * (49 / 96 : ℝ)) := (Real.exp_mul _ _).symm
    calc 96 * (N : ℝ) ^ ((49 : ℝ) / 96)
        < Real.exp (457 / 100 : ℝ) * Real.exp ((4224 / 100 : ℝ) * (49 / 96 : ℝ)) :=
          mul_lt_mul'' h96 hNpow (by norm_num) (Real.rpow_nonneg hNr.le _)
      _ = Real.exp (457 / 100 + (4224 / 100) * (49 / 96)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (2614 / 100 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
  have hlt_e1 : blockLargeFieldActivityAxial floor8D_inv12 (1 / 12) β 1 < Real.exp (-1) := by
    rw [hact_eq]
    calc (96 * (N : ℝ) ^ ((49 : ℝ) / 96)) * Real.exp (-β * (6403 / 41472 : ℝ))
        < Real.exp (2614 / 100 : ℝ) * Real.exp (-β * (6403 / 41472 : ℝ)) :=
          mul_lt_mul_of_pos_right hpref (Real.exp_pos _)
      _ = Real.exp (2614 / 100 - β * (6403 / 41472)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hpf_le1 : peierlsFactorAxial floor8D_inv12 (1 / 12) β 1 ≤ 1 := by
    have h1 : (peierlsFactorAxial floor8D_inv12 (1 / 12) β 1) ^ ((1 : ℝ) / 6) < 1 := by
      have := hlt_e1.trans (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))
      unfold blockLargeFieldActivityAxial at this
      linarith [Real.rpow_pos_of_pos (peierlsFactorAxial_pos floor8D_inv12_pos (1 / 12) β 1) ((1 : ℝ) / 6)]
    by_contra hgt; push Not at hgt
    have hge1 := Real.one_le_rpow hgt.le (show (0 : ℝ) ≤ 1 / 6 by norm_num)
    linarith
  have hprob : (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
      {U | ∀ y ∈ X, IsLargeFieldBlock M 1 U y}).toReal ≤ Real.exp (-(X.card : ℝ)) := by
    have hbd := su3_4d_block_large_field_peierls_axial M (by linarith) (by norm_num) (by norm_num)
      floor8D_inv12_pos su3Haar_frobBall_ge_inv12 hpf_le1 X
    have hpow : (blockLargeFieldActivityAxial floor8D_inv12 (1 / 12) β 1) ^ X.card ≤
        Real.exp (-(X.card : ℝ)) := by
      calc _ ≤ (Real.exp (-1)) ^ X.card :=
            pow_le_pow_left₀ (blockLargeFieldActivityAxial_pos floor8D_inv12_pos _ _ _).le hlt_e1.le _
        _ = Real.exp (-(X.card : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    exact hbd.trans hpow
  refine ⟨hlt_e1, hprob, fun h207 => ?_⟩
  have hexp578 : (100000 / 321 : ℝ) < Real.exp (578 / 100 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 578 / 100 by norm_num) 17
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h
    norm_num at h ⊢; linarith
  have hexp_neg578 : Real.exp (-(578 / 100 : ℝ)) < 321 / 100000 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    simpa using hexp578
  rw [hact_eq]
  calc (96 * (N : ℝ) ^ ((49 : ℝ) / 96)) * Real.exp (-β * (6403 / 41472 : ℝ))
      < Real.exp (2614 / 100 : ℝ) * Real.exp (-β * (6403 / 41472 : ℝ)) :=
        mul_lt_mul_of_pos_right hpref (Real.exp_pos _)
    _ = Real.exp (2614 / 100 - β * (6403 / 41472)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(578 / 100 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ < 321 / 100000 := hexp_neg578

/-- **Theorem 2G (Exact Paper `#383` Weyl-Haar 8D Lie-Ball Volume Bridge):** -/
theorem su3_block_peierls_exact_lie_volume_bridge (M : ℕ+) {β : ℝ} (hβ : 165 ≤ β)
    (hLie : ((1 - (1 / 10 : ℝ) ^ 2 / 4) / (384 * Real.sqrt 3 * Real.pi)) * (1 / 10 : ℝ) ^ 8 ≤
      (su3Haar (frobBall (1 / 10 : ℝ))).toReal)
    (X : Finset (Site M)) :
    let cLie : ℝ := ((1 - (1 / 10 : ℝ) ^ 2 / 4) / (384 * Real.sqrt 3 * Real.pi)) * (1 / 10 : ℝ) ^ 8
    blockLargeFieldActivityAxial cLie (1 / 10) β 1 < Real.exp (-1) ∧
    (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
        {U | ∀ y ∈ X, IsLargeFieldBlock M 1 U y}).toReal ≤
      Real.exp (-(X.card : ℝ)) ∧
    (200 ≤ β → blockLargeFieldActivityAxial cLie (1 / 10) β 1 < 321 / 100000) := by
  intro cLie
  have hpi_lt : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hsqrt3 : Real.sqrt 3 < 17321 / 10000 := by
    have hsq : (3 : ℝ) < (17321 / 10000 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have h2090 : 384 * Real.sqrt 3 * Real.pi < 2090 := by
    have h1 : 384 * Real.sqrt 3 < 384 * (17321 / 10000 : ℝ) := by linarith
    have h2 : 384 * Real.sqrt 3 * Real.pi < 384 * (17321 / 10000 : ℝ) * (31416 / 10000 : ℝ) :=
      mul_lt_mul'' h1 hpi_lt (by positivity) Real.pi_pos.le
    linarith [show 384 * (17321 / 10000 : ℝ) * (31416 / 10000 : ℝ) < 2090 by norm_num]
  have hcLie_pos : 0 < cLie := by dsimp [cLie]; positivity
  have hcInv_lt : cLie⁻¹ < 210 * (10 : ℝ) ^ 9 := by
    rw [inv_lt_comm₀ hcLie_pos (by norm_num)]
    dsimp [cLie]
    have hden : 384 * Real.sqrt 3 * Real.pi > 0 := by positivity
    rw [div_mul_eq_mul_div, lt_div_iff₀ hden]
    have : (210 * (10 : ℝ) ^ 9)⁻¹ * (384 * Real.sqrt 3 * Real.pi) <
        (1 - (1 / 10 : ℝ) ^ 2 / 4) * (1 / 10 : ℝ) ^ 8 := by
      have hconst : (1 - (1 / 10 : ℝ) ^ 2 / 4) * (1 / 10 : ℝ) ^ 8 = 399 / 400 * (1 / 10 : ℝ) ^ 8 := by norm_num
      rw [hconst]
      have hmul : 2090 < 210 * (10 : ℝ) ^ 9 * (399 / 400 * (1 / 10 : ℝ) ^ 8) := by norm_num
      have hpos210 : (0 : ℝ) < 210 * (10 : ℝ) ^ 9 := by norm_num
      rw [inv_mul_lt_iff₀ hpos210]; linarith
    exact this
  have hact_eq : blockLargeFieldActivityAxial cLie (1 / 10) β 1 =
      (96 * (cLie⁻¹) ^ ((49 : ℝ) / 96)) * Real.exp (-β * (4291 / 28800 : ℝ)) := by
    unfold blockLargeFieldActivityAxial peierlsFactorAxial
    rw [Real.mul_rpow (Real.rpow_nonneg hcLie_pos.le _) (Real.exp_pos _).le,
      ← Real.rpow_mul hcLie_pos.le,
      show (-(49 : ℝ) / 16) * ((1 : ℝ) / 6) = -((49 : ℝ) / 96) by ring,
      Real.rpow_neg hcLie_pos.le, ← Real.inv_rpow hcLie_pos.le, ← Real.exp_mul, ← mul_assoc]
    congr 2; ring
  have h96 : (96 : ℝ) < Real.exp (457 / 100 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 457 / 100 by norm_num) 13
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h
    norm_num at h ⊢; linarith
  have hC_lt_exp : cLie⁻¹ < Real.exp (261 / 10 : ℝ) := by
    have hstep : (1359 / 100 : ℝ) < Real.exp (261 / 100 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 261 / 100 by norm_num) 11
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        Nat.cast_mul, pow_zero, pow_one, zero_add] at h
      norm_num at h ⊢; linarith
    have hpow10 : ((1359 / 100 : ℝ)) ^ 10 < Real.exp (261 / 10 : ℝ) := by
      calc ((1359 / 100 : ℝ)) ^ 10 < (Real.exp (261 / 100 : ℝ)) ^ 10 :=
            pow_lt_pow_left₀ hstep (by norm_num) (by decide)
        _ = Real.exp (261 / 10 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
    have hnum : 210 * (10 : ℝ) ^ 9 < ((1359 / 100 : ℝ)) ^ 10 := by norm_num
    exact hcInv_lt.trans (hnum.trans hpow10)
  have hpref : 96 * (cLie⁻¹) ^ ((49 : ℝ) / 96) < Real.exp (179 / 10 : ℝ) := by
    have hpow : (cLie⁻¹) ^ ((49 : ℝ) / 96) < Real.exp ((261 / 10 : ℝ) * (49 / 96 : ℝ)) := by
      calc (cLie⁻¹) ^ ((49 : ℝ) / 96) < (Real.exp (261 / 10 : ℝ)) ^ ((49 : ℝ) / 96) :=
            Real.rpow_lt_rpow (inv_nonneg.mpr hcLie_pos.le) hC_lt_exp (by norm_num)
        _ = Real.exp ((261 / 10 : ℝ) * (49 / 96 : ℝ)) := (Real.exp_mul _ _).symm
    calc 96 * (cLie⁻¹) ^ ((49 : ℝ) / 96)
        < Real.exp (457 / 100 : ℝ) * Real.exp ((261 / 10 : ℝ) * (49 / 96 : ℝ)) :=
          mul_lt_mul'' h96 hpow (by norm_num) (Real.rpow_nonneg (inv_nonneg.mpr hcLie_pos.le) _)
      _ = Real.exp (457 / 100 + (261 / 10) * (49 / 96)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (179 / 10 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
  have hlt_e1 : blockLargeFieldActivityAxial cLie (1 / 10) β 1 < Real.exp (-1) := by
    rw [hact_eq]
    calc (96 * (cLie⁻¹) ^ ((49 : ℝ) / 96)) * Real.exp (-β * (4291 / 28800 : ℝ))
        < Real.exp (179 / 10 : ℝ) * Real.exp (-β * (4291 / 28800 : ℝ)) :=
          mul_lt_mul_of_pos_right hpref (Real.exp_pos _)
      _ = Real.exp (179 / 10 - β * (4291 / 28800)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hpf_le1 : peierlsFactorAxial cLie (1 / 10) β 1 ≤ 1 := by
    have h1 : (peierlsFactorAxial cLie (1 / 10) β 1) ^ ((1 : ℝ) / 6) < 1 := by
      have := hlt_e1.trans (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))
      unfold blockLargeFieldActivityAxial at this
      linarith [Real.rpow_pos_of_pos (peierlsFactorAxial_pos hcLie_pos (1 / 10) β 1) ((1 : ℝ) / 6)]
    by_contra hgt; push Not at hgt
    have hge1 := Real.one_le_rpow hgt.le (show (0 : ℝ) ≤ 1 / 6 by norm_num)
    linarith
  have hprob : (wilsonLaw su3GaugeGroup (evenSide M) β su3Haar
      {U | ∀ y ∈ X, IsLargeFieldBlock M 1 U y}).toReal ≤ Real.exp (-(X.card : ℝ)) := by
    have hbd := su3_4d_block_large_field_peierls_axial M (by linarith) (by norm_num) (by norm_num)
      hcLie_pos hLie hpf_le1 X
    have hpow : (blockLargeFieldActivityAxial cLie (1 / 10) β 1) ^ X.card ≤
        Real.exp (-(X.card : ℝ)) := by
      calc _ ≤ (Real.exp (-1)) ^ X.card :=
            pow_le_pow_left₀ (blockLargeFieldActivityAxial_pos hcLie_pos _ _ _).le hlt_e1.le _
        _ = Real.exp (-(X.card : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    exact hbd.trans hpow
  refine ⟨hlt_e1, hprob, fun h200 => ?_⟩
  have hexp578 : (100000 / 321 : ℝ) < Real.exp (578 / 100 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 578 / 100 by norm_num) 17
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h
    norm_num at h ⊢; linarith
  have hexp_neg578 : Real.exp (-(578 / 100 : ℝ)) < 321 / 100000 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    simpa using hexp578
  rw [hact_eq]
  calc (96 * (cLie⁻¹) ^ ((49 : ℝ) / 96)) * Real.exp (-β * (4291 / 28800 : ℝ))
      < Real.exp (179 / 10 : ℝ) * Real.exp (-β * (4291 / 28800 : ℝ)) :=
        mul_lt_mul_of_pos_right hpref (Real.exp_pos _)
    _ = Real.exp (179 / 10 - β * (4291 / 28800)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(578 / 100 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ < 321 / 100000 := hexp_neg578

/-! ## 3. Exact `17 × 17` `Q₄` BFS Chord Hessian `H_BFS`, `λ_min(H_BFS) > 1/4`, Tree-Gauge Invariance (`det = 82,944`), & Sharper Nonlinear `SU(3)` Lift on `blockInteriorEnergy` -/

/-- Helper constructor for `BlockOffset` matching `SU3BalabanBlockStep.intLoop17`. -/
private def mkOff4 (b0 b1 b2 b3 : Fin 2) : BlockOffset :=
  fun ν =>
    match ν with
    | ⟨0, _⟩ => b0
    | ⟨1, _⟩ => b1
    | ⟨2, _⟩ => b2
    | ⟨3, _⟩ => b3

/-- Explicit `17`-element vector of interior BFS chords, matching `SU3BalabanBlockStep.intLoop17` entry-for-entry. -/
def bfsChords17 : Fin 17 → BlockOffset × Axis :=
  ![(mkOff4 0 0 0 1, 2), (mkOff4 1 0 0 1, 2), (mkOff4 0 1 0 1, 2), (mkOff4 1 1 0 1, 2),
    (mkOff4 0 0 1 0, 1), (mkOff4 0 0 0 1, 1), (mkOff4 0 0 1 1, 1),
    (mkOff4 1 0 1 0, 1), (mkOff4 1 0 0 1, 1), (mkOff4 1 0 1 1, 1),
    (mkOff4 0 1 0 0, 0), (mkOff4 0 0 1 0, 0), (mkOff4 0 0 0 1, 0),
    (mkOff4 0 1 1 0, 0), (mkOff4 0 1 0 1, 0), (mkOff4 0 0 1 1, 0), (mkOff4 0 1 1 1, 0)]

/-- Explicit `17`-element vector of chords for the distinct Gray-code Hamilton-path spanning tree of `Q₄`. -/
def grayChords17 : Fin 17 → BlockOffset × Axis :=
  ![(mkOff4 0 0 0 0, 1), (mkOff4 0 0 0 1, 1), (mkOff4 0 0 1 0, 1), (mkOff4 0 0 1 1, 1),
    (mkOff4 0 0 0 0, 2), (mkOff4 0 0 0 1, 2), (mkOff4 1 0 0 0, 2), (mkOff4 1 0 0 1, 2),
    (mkOff4 1 1 0 0, 2), (mkOff4 1 1 0 1, 2), (mkOff4 0 0 0 0, 3), (mkOff4 0 1 0 0, 3),
    (mkOff4 0 1 1 0, 3), (mkOff4 1 0 0 0, 3), (mkOff4 1 0 1 0, 3), (mkOff4 1 1 0 0, 3),
    (mkOff4 1 1 1 0, 3)]

/-- Explicit `24`-element vector of all `24` interior plaquettes of a `2⁴` block (`isBlockInteriorPlaq`). -/
def intPlaq24 : Fin 24 → BlockOffset × Directions :=
  ![(mkOff4 0 0 0 0, ⟨(0, 1), by decide⟩), (mkOff4 0 0 0 1, ⟨(0, 1), by decide⟩),
    (mkOff4 0 0 1 0, ⟨(0, 1), by decide⟩), (mkOff4 0 0 1 1, ⟨(0, 1), by decide⟩),
    (mkOff4 0 0 0 0, ⟨(0, 2), by decide⟩), (mkOff4 0 0 0 1, ⟨(0, 2), by decide⟩),
    (mkOff4 0 1 0 0, ⟨(0, 2), by decide⟩), (mkOff4 0 1 0 1, ⟨(0, 2), by decide⟩),
    (mkOff4 0 0 0 0, ⟨(0, 3), by decide⟩), (mkOff4 0 0 1 0, ⟨(0, 3), by decide⟩),
    (mkOff4 0 1 0 0, ⟨(0, 3), by decide⟩), (mkOff4 0 1 1 0, ⟨(0, 3), by decide⟩),
    (mkOff4 0 0 0 0, ⟨(1, 2), by decide⟩), (mkOff4 0 0 0 1, ⟨(1, 2), by decide⟩),
    (mkOff4 1 0 0 0, ⟨(1, 2), by decide⟩), (mkOff4 1 0 0 1, ⟨(1, 2), by decide⟩),
    (mkOff4 0 0 0 0, ⟨(1, 3), by decide⟩), (mkOff4 0 0 1 0, ⟨(1, 3), by decide⟩),
    (mkOff4 1 0 0 0, ⟨(1, 3), by decide⟩), (mkOff4 1 0 1 0, ⟨(1, 3), by decide⟩),
    (mkOff4 0 0 0 0, ⟨(2, 3), by decide⟩), (mkOff4 0 1 0 0, ⟨(2, 3), by decide⟩),
    (mkOff4 1 0 0 0, ⟨(2, 3), by decide⟩), (mkOff4 1 1 0 0, ⟨(2, 3), by decide⟩)]

lemma bfsChords17_isIntLoop (i : Fin 17) : isIntLoopOffsetEdge (bfsChords17 i).1 (bfsChords17 i).2 := by
  revert i; decide

lemma bfsChords17_injective : Function.Injective bfsChords17 := by
  intro i j h
  have : ∀ a b : Fin 17, bfsChords17 a = bfsChords17 b → a = b := by decide
  exact this i j h

/-- Exact bijection `Fin 17 ≃ LocalIntLoopEdge` onto `SU3BalabanBlockStep.LocalIntLoopEdge`. -/
def bfsChordEquiv : Fin 17 ≃ LocalIntLoopEdge :=
  Equiv.ofBijective (fun i => ⟨bfsChords17 i, bfsChords17_isIntLoop i⟩)
    (by
      have hinj : Function.Injective (fun i : Fin 17 => (⟨bfsChords17 i, bfsChords17_isIntLoop i⟩ : LocalIntLoopEdge)) :=
        fun a b h => bfsChords17_injective (congrArg Subtype.val h)
      have hcard : Fintype.card (Fin 17) = Fintype.card LocalIntLoopEdge := by
        rw [Fintype.card_fin]; decide
      exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)

lemma intPlaq24_isInterior (p : Fin 24) : isBlockInteriorPlaq (intPlaq24 p).1 (intPlaq24 p).2 := by
  revert p; decide

lemma intPlaq24_injective : Function.Injective intPlaq24 := by
  intro p q h
  have : ∀ a b : Fin 24, intPlaq24 a = intPlaq24 b → a = b := by decide
  exact this p q h

lemma intPlaq24_image_eq :
    (Finset.univ.image intPlaq24) =
      Finset.univ.filter (fun q : BlockOffset × Directions => isBlockInteriorPlaq q.1 q.2) := by
  apply Finset.eq_of_subset_of_card_le
  · intro q hq
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, intPlaq24_isInterior p⟩
  · rw [Finset.card_image_of_injective _ intPlaq24_injective, Finset.card_univ, Fintype.card_fin,
      card_blockInteriorPlaq]

/-- Signed `Q₄` coboundary incidence coefficient `d₁(p, e) ∈ {-1, 0, 1}` for interior plaquette `p`
and interior edge `e = (ω, μ)`. -/
def q4EdgeIncidence (q : BlockOffset × Directions) (e : BlockOffset × Axis) : ℤ :=
  let ω := q.1
  let α := q.2.val.1
  let γ := q.2.val.2
  (if e = (ω, α) then 1 else 0) +
  (if e = (Function.update ω α 1, γ) then 1 else 0) -
  (if e = (Function.update ω γ 1, α) then 1 else 0) -
  (if e = (ω, γ) then 1 else 0)

/-- Exact `24 × 17` BFS chord coboundary matrix `d₁` on `Q₄`. -/
def q4D1BFS (p : Fin 24) (i : Fin 17) : ℤ :=
  q4EdgeIncidence (intPlaq24 p) (bfsChords17 i)

/-- Exact `24 × 17` Gray-tree chord coboundary matrix `d₁^{Gray}` on `Q₄`. -/
def q4D1Gray (p : Fin 24) (i : Fin 17) : ℤ :=
  q4EdgeIncidence (intPlaq24 p) (grayChords17 i)

/-- Exact `17 × 17` BFS chord Hessian `H_BFS = d₁ᵀ d₁` on `Q₄`. -/
def q4HBFS (i j : Fin 17) : ℤ :=
  ∑ p : Fin 24, q4D1BFS p i * q4D1BFS p j

/-- Exact `17 × 17` Gray-tree chord Hessian `H_Gray = (d₁^{Gray})ᵀ d₁^{Gray}` on `Q₄`. -/
def q4HGray (i j : Fin 17) : ℤ :=
  ∑ p : Fin 24, q4D1Gray p i * q4D1Gray p j

/-- Exact integer scaled inverse `48 H_BFS⁻¹ ∈ M₁₇(ℤ)` (verified `H_BFS · (48 H_BFS⁻¹) = 48 I₁₇`, `Tr = 716`). -/
def inv48BFS : Array (Array ℤ) := #[
  #[34, 6, 6, 2, -7, 7, -14, -1, 1, -2, 0, -7, 7, -1, 1, -14, -2],
  #[6, 34, 2, 6, -1, 1, -2, -7, 7, -14, 0, 7, -7, 1, -1, 14, 2],
  #[6, 2, 34, 6, 7, -7, 14, 1, -1, 2, 0, -1, 1, -7, 7, -2, -14],
  #[2, 6, 6, 34, 1, -1, 2, 7, -7, 14, 0, 1, -1, 7, -7, 2, 14],
  #[-7, -1, 7, 1, 34, 7, 27, 6, 1, 5, -7, 7, 0, -14, -7, 7, -14],
  #[7, 1, -7, -1, 7, 34, 13, 1, 6, 3, -7, 0, 7, -7, -14, 1, -8],
  #[-14, -2, 14, 2, 27, 13, 54, 5, 3, 10, -8, 7, 1, -15, -9, 14, -22],
  #[-1, -7, 1, 7, 6, 1, 5, 34, 7, 27, 7, -7, 0, 14, 7, -7, 14],
  #[1, 7, -1, -7, 1, 6, 3, 7, 34, 13, 7, 0, -7, 7, 14, -1, 8],
  #[-2, -14, 2, 14, 5, 3, 10, 27, 13, 54, 8, -7, -1, 15, 9, -14, 22],
  #[0, 0, 0, 0, -7, -7, -8, 7, 7, 8, 34, 7, 7, 27, 27, 8, 26],
  #[-7, 7, -1, 1, 7, 0, 7, -7, 0, -7, 7, 34, 7, 13, 8, 27, 12],
  #[7, -7, 1, -1, 0, 7, 1, 0, -7, -1, 7, 7, 34, 8, 13, 13, 10],
  #[-1, 1, -7, 7, -14, -7, -15, 14, 7, 15, 27, 13, 8, 54, 27, 13, 46],
  #[1, -1, 7, -7, -7, -14, -9, 7, 14, 9, 27, 8, 13, 27, 54, 11, 32],
  #[-14, 14, -2, 2, 7, 1, 14, -7, -1, -14, 8, 27, 13, 13, 11, 54, 18],
  #[-2, 2, -14, 14, -14, -8, -22, 14, 8, 22, 26, 12, 10, 46, 32, 18, 72]
]

def inv48BFSEntry (i j : Fin 17) : ℤ :=
  (inv48BFS.getD i.val #[]).getD j.val 0

/-- Exact integer Cholesky factor `B ∈ M₁₇(ℤ)` at scale `S = 1000` certifying
`1000000 · (4 H_BFS - I₁₇) = Bᵀ B + R` with `R` symmetric strictly diagonally dominant (slack `≥ 353`). -/
def cholB1000Arr : Array (Array ℤ) := #[
  #[3314, -1207, -1207, 0, 0, -1207, 1207, 0, 0, 0, 0, 0, -1207, 0, 0, 1207, 0],
  #[0, 3087, -472, -1296, 0, -472, 472, 0, -1296, 1296, 0, 0, 824, 0, 0, -824, 0],
  #[0, 0, 3051, -1512, 0, 761, -761, 0, -200, 200, 0, 0, -350, 0, -1311, 350, 1311],
  #[0, 0, 0, 2650, 0, 203, -203, 0, 762, -762, 0, 0, 203, 0, 762, -203, -762],
  #[0, 0, 0, 0, 3314, 0, -1207, -1207, 0, 0, 0, -1207, 0, 1207, 0, 0, 0],
  #[0, 0, 0, 0, 0, 2947, -577, 0, -1565, 208, 0, 0, -1643, 0, 1643, 286, -286],
  #[0, 0, 0, 0, 0, 0, 2626, -555, -110, -1711, 0, -555, -40, 555, 40, -1781, 1781],
  #[0, 0, 0, 0, 0, 0, 0, 3037, -20, -1630, 0, 736, -7, -736, 7, -325, 325],
  #[0, 0, 0, 0, 0, 0, 0, 0, 2494, -640, 0, -19, 908, 19, -908, -240, 240],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1627, 0, 147, 0, -147, 0, 646, -646],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3314, 0, 0, -1207, -1207, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2942, 0, -568, 0, -1648, 288],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2271, 0, -479, -479, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2622, -555, -34, -1786],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1779, -139, -1169],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1373, -383],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 254]
]

def cholB1000 (k i : Fin 17) : ℤ :=
  (cholB1000Arr.getD k.val #[]).getD i.val 0

/-- Exact integer remainder matrix `R = 10⁶ · (4 H_BFS - I₁₇) - Bᵀ B`. -/
def rem1000 (i j : Fin 17) : ℤ :=
  1000000 * (4 * q4HBFS i j - if i = j then 1 else 0) - ∑ k : Fin 17, cholB1000 k i * cholB1000 k j

/-- Fast computable integer builder for `17 × 17` chord Hessian `d₁ᵀ d₁` over `Array (Array ℤ)`. -/
def buildHessianArr (d1 : Fin 24 → Fin 17 → ℤ) : Array (Array ℤ) := Id.run do
  let mut rows : Array (Array ℤ) := #[]
  for i in List.range 17 do
    let mut row : Array ℤ := #[]
    for j in List.range 17 do
      let mut s : ℤ := 0
      if hi : i < 17 then
        if hj : j < 17 then
          for p in List.range 24 do
            if hp : p < 24 then
              s := s + d1 ⟨p, hp⟩ ⟨i, hi⟩ * d1 ⟨p, hp⟩ ⟨j, hj⟩
      row := row.push s
    rows := rows.push row
  return rows

/-- Exact integer Bareiss determinant for a `17 × 17` integer array matrix. -/
def bareissDet17Arr (mat : Array (Array ℤ)) : ℤ := Id.run do
  let mut a := mat
  let mut prev : ℤ := 1
  for k in List.range 16 do
    let piv := (a.getD k #[]).getD k 0
    let mut next := a
    for i in List.range 17 do
      if i > k then
        let mut row := next.getD i #[]
        let aik := (a.getD i #[]).getD k 0
        for j in List.range 17 do
          if j > k then
            let aij := (a.getD i #[]).getD j 0
            let akj := (a.getD k #[]).getD j 0
            row := row.set! j ((aij * piv - aik * akj) / prev)
        next := next.set! i row
    a := next
    prev := piv
  return (a.getD 16 #[]).getD 16 0

def hBFSArr : Array (Array ℤ) := buildHessianArr q4D1BFS
def hGrayArr : Array (Array ℤ) := buildHessianArr q4D1Gray

def checkInv48AndProj : Bool := Id.run do
  for i in List.range 17 do
    for j in List.range 17 do
      let mut s : ℤ := 0
      for k in List.range 17 do
        s := s + (hBFSArr.getD i #[]).getD k 0 * (inv48BFS.getD k #[]).getD j 0
      if s != (if i == j then 48 else 0) then return false
  let mut tr : ℤ := 0
  for i in List.range 17 do
    tr := tr + (inv48BFS.getD i #[]).getD i 0
  if tr != 716 then return false
  for p in List.range 24 do
    if hp : p < 24 then
      let mut s : ℤ := 0
      for i in List.range 17 do
        if hi : i < 17 then
          let di := q4D1BFS ⟨p, hp⟩ ⟨i, hi⟩
          if di != 0 then
            for j in List.range 17 do
              if hj : j < 17 then
                let dj := q4D1BFS ⟨p, hp⟩ ⟨j, hj⟩
                if dj != 0 then
                  s := s + di * dj * (inv48BFS.getD i #[]).getD j 0
      if s != 34 then return false
  return true

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
/-- **Theorem 3A (Exact `Q₄` BFS Hessian Inverse `48 H_BFS⁻¹`, Trace `179/12`, & Plaquette Projection `17/24`):** -/
theorem q4HBFS_exact_inv48_and_proj :
    (∀ i j : Fin 17, (hBFSArr.getD i.val #[]).getD j.val 0 = q4HBFS i j) ∧
    (checkInv48AndProj = true) ∧
    (∑ i : Fin 17, inv48BFSEntry i i = 716) := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
/-- **Theorem 3A' (Exact 1-Loop Spanning-Tree Gauge Invariance `det(H_BFS) = det(H_Gray) = 82,944`):** -/
theorem q4HBFS_tree_gauge_invariance_det_82944 :
    (∀ i j : Fin 17, (hGrayArr.getD i.val #[]).getD j.val 0 = q4HGray i j) ∧
    (bareissDet17Arr hBFSArr = 82944) ∧
    (bareissDet17Arr hGrayArr = 82944) := by
  decide

lemma rem1000_symm : ∀ i j : Fin 17, rem1000 i j = rem1000 j i := by decide

lemma rem1000_diag_dom :
    ∀ i : Fin 17, (∑ j : Fin 17, if j = i then (0 : ℤ) else |rem1000 i j|) + 353 ≤ rem1000 i i := by
  decide

/-- Universal symmetric diagonally-dominant quadratic form lower bound (Gershgorin):
if `R` is symmetric and `∑_{j ≠ i} |R i j| + c ≤ R i i` for all `i`, then
`c * ∑ i, (v i)² ≤ ∑ i, ∑ j, R i j * v i * v j` for EVERY `v : Fin n → ℝ`! -/
theorem symm_diag_dom_quad_ge {n : ℕ} (R : Fin n → Fin n → ℝ) (c : ℝ)
    (hSymm : ∀ i j, R i j = R j i)
    (hDom : ∀ i, (∑ j : Fin n, if j = i then 0 else |R i j|) + c ≤ R i i)
    (v : Fin n → ℝ) :
    c * ∑ i : Fin n, (v i) ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, R i j * v i * v j := by
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, R i j * v i * v j =
      (∑ i : Fin n, R i i * (v i) ^ 2) +
      ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else R i j * v i * v j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdiag : R i i * (v i) ^ 2 = ∑ j : Fin n, if j = i then R i j * v i * v j else 0 := by
      rw [Finset.sum_ite_eq' Finset.univ i (fun j => R i j * v i * v j), if_pos (Finset.mem_univ i)]
      ring
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hoff_ge :
      -(∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else |R i j| * ((v i) ^ 2 + (v j) ^ 2) / 2) ≤
        ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else R i j * v i * v j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · norm_num
    · have h1 : -|R i j * v i * v j| ≤ R i j * v i * v j := neg_abs_le _
      have h2 : |R i j * v i * v j| = |R i j| * (|v i| * |v j|) := by
        rw [abs_mul, abs_mul, mul_assoc]
      have h3 : |v i| * |v j| ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
        have hsq : 0 ≤ (|v i| - |v j|) ^ 2 := sq_nonneg _
        rw [sub_sq, sq_abs, sq_abs] at hsq
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (R i j))
      linarith
  have hsym_sum :
      (∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else |R i j| * ((v i) ^ 2 + (v j) ^ 2) / 2) =
        ∑ i : Fin n, (∑ j : Fin n, if j = i then 0 else |R i j|) * (v i) ^ 2 := by
    have hsplit2 :
        (∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else |R i j| * ((v i) ^ 2 + (v j) ^ 2) / 2) =
        (∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else |R i j| * (v i) ^ 2 / 2) +
        (∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else |R i j| * (v j) ^ 2 / 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsplit2]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else |R i j| * (v j) ^ 2 / 2) =
        ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else |R i j| * (v i) ^ 2 / 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h, hSymm j i]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have hdom_sum : c * ∑ i : Fin n, (v i) ^ 2 ≤
      ∑ i : Fin n, (R i i - ∑ j : Fin n, if j = i then 0 else |R i j|) * (v i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by linarith [hDom i]) (sq_nonneg _)
  have hsub_eq : (∑ i : Fin n, (R i i - ∑ j : Fin n, if j = i then 0 else |R i j|) * (v i) ^ 2) =
      (∑ i : Fin n, R i i * (v i) ^ 2) -
      ∑ i : Fin n, (∑ j : Fin n, if j = i then 0 else |R i j|) * (v i) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- **Theorem 3B (EXACT `Q₄` BFS CHORD HESSIAN SPECTRAL GAP `λ_min(H_BFS) > 1/4` OVER ALL `ℝ¹⁷`):**
For EVERY real vector `v : Fin 17 → ℝ`:
  `(1 / 4 + 353 / 4000000) * ∑ i, (v i)² ≤ ∑ p : Fin 24, (∑ i, (q4D1BFS p i : ℝ) * v i)²`!
In particular, `(1 / 4) * ∑ i, (v i)² ≤ ∑ p, (d₁ v)_p²` globally (strictly `>` for every `v ≠ 0`)! -/
theorem q4HBFS_spectral_gap_gt_quarter (v : Fin 17 → ℝ) :
    (1 / 4 + 353 / 4000000 : ℝ) * ∑ i : Fin 17, (v i) ^ 2 ≤
      ∑ p : Fin 24, (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v i) ^ 2 := by
  have hquad_d1 : ∑ p : Fin 24, (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v i) ^ 2 =
      ∑ i : Fin 17, ∑ j : Fin 17, (q4HBFS i j : ℝ) * v i * v j := by
    have hterm (p : Fin 24) : (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v i) ^ 2 =
        ∑ i : Fin 17, ∑ j : Fin 17, ((q4D1BFS p i : ℝ) * (q4D1BFS p j : ℝ)) * v i * v j := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold q4HBFS
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
  have hquad_B : 0 ≤ ∑ i : Fin 17, ∑ j : Fin 17,
      (∑ k : Fin 17, (cholB1000 k i : ℝ) * (cholB1000 k j : ℝ)) * v i * v j := by
    have heq : (∑ k : Fin 17, (∑ i : Fin 17, (cholB1000 k i : ℝ) * v i) ^ 2) =
        ∑ i : Fin 17, ∑ j : Fin 17,
          (∑ k : Fin 17, (cholB1000 k i : ℝ) * (cholB1000 k j : ℝ)) * v i * v j := by
      have hterm (k : Fin 17) : (∑ i : Fin 17, (cholB1000 k i : ℝ) * v i) ^ 2 =
          ∑ i : Fin 17, ∑ j : Fin 17, ((cholB1000 k i : ℝ) * (cholB1000 k j : ℝ)) * v i * v j := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      calc ∑ k : Fin 17, (∑ i : Fin 17, (cholB1000 k i : ℝ) * v i) ^ 2
          = ∑ k : Fin 17, ∑ i : Fin 17, ∑ j : Fin 17,
              ((cholB1000 k i : ℝ) * (cholB1000 k j : ℝ)) * v i * v j :=
            Finset.sum_congr rfl fun k _ => hterm k
        _ = ∑ i : Fin 17, ∑ k : Fin 17, ∑ j : Fin 17,
              ((cholB1000 k i : ℝ) * (cholB1000 k j : ℝ)) * v i * v j := Finset.sum_comm
        _ = ∑ i : Fin 17, ∑ j : Fin 17, ∑ k : Fin 17,
              ((cholB1000 k i : ℝ) * (cholB1000 k j : ℝ)) * v i * v j :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin 17, ∑ j : Fin 17,
              (∑ k : Fin 17, (cholB1000 k i : ℝ) * (cholB1000 k j : ℝ)) * v i * v j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
    rw [← heq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hquad_R : (353 : ℝ) * ∑ i : Fin 17, (v i) ^ 2 ≤
      ∑ i : Fin 17, ∑ j : Fin 17, (rem1000 i j : ℝ) * v i * v j := by
    apply symm_diag_dom_quad_ge (fun i j => (rem1000 i j : ℝ)) 353
    · intro i j; exact_mod_cast rem1000_symm i j
    · intro i
      have hdom := rem1000_diag_dom i
      have hcast : ((∑ j : Fin 17, if j = i then (0 : ℤ) else |rem1000 i j| : ℤ) : ℝ) + 353 ≤
          (rem1000 i i : ℝ) := by exact_mod_cast hdom
      have hsum_c : (∑ j : Fin 17, if j = i then (0 : ℝ) else |(rem1000 i j : ℝ)|) =
          ((∑ j : Fin 17, if j = i then (0 : ℤ) else |rem1000 i j| : ℤ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j = i
        · simp [h]
        · simp [h]
      linarith
  have hdecomp : 1000000 * (4 * (∑ i : Fin 17, ∑ j : Fin 17, (q4HBFS i j : ℝ) * v i * v j) -
      ∑ i : Fin 17, (v i) ^ 2) =
      (∑ i : Fin 17, ∑ j : Fin 17,
        (∑ k : Fin 17, (cholB1000 k i : ℝ) * (cholB1000 k j : ℝ)) * v i * v j) +
      ∑ i : Fin 17, ∑ j : Fin 17, (rem1000 i j : ℝ) * v i * v j := by
    have hI : ∑ i : Fin 17, (v i) ^ 2 =
        ∑ i : Fin 17, ∑ j : Fin 17, (if i = j then (1 : ℝ) else 0) * v i * v j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (∑ j : Fin 17, (if i = j then (1 : ℝ) else 0) * v i * v j) =
          ∑ j : Fin 17, if j = i then (1 : ℝ) * v i * v j else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j = i
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [h1, Finset.sum_ite_eq' Finset.univ i (fun j => (1 : ℝ) * v i * v j), if_pos (Finset.mem_univ i)]
      ring
    rw [hI, mul_sub, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrem : (rem1000 i j : ℝ) =
        1000000 * (4 * (q4HBFS i j : ℝ) - if i = j then (1 : ℝ) else 0) -
        ∑ k : Fin 17, (cholB1000 k i : ℝ) * (cholB1000 k j : ℝ) := by
      unfold rem1000
      push_cast
      by_cases h : i = j <;> simp [h]
    rw [hrem]; ring
  rw [hquad_d1]
  linarith

/-- **Theorem 3C (EXACT MATRIX / `su(3)` LIE-ALGEBRA LIFT OF `H_BFS ≻ (1/4) I₁₇`):**
For EVERY matrix-valued interior chord field `A : Fin 17 → M3` (in particular every `su(3)`
Lie-algebra configuration `X : LocalIntLoopEdge → su(3)`):
  `(1 / 4) * ∑ i : Fin 17, ‖A i‖² ≤ ∑ p : Fin 24, ‖∑ i : Fin 17, ((q4D1BFS p i : ℤ) : ℂ) • A i‖²`! -/
theorem q4HBFS_matrix_spectral_gap_gt_quarter (A : Fin 17 → M3) :
    (1 / 4 : ℝ) * ∑ i : Fin 17, ‖A i‖ ^ 2 ≤
      ∑ p : Fin 24, ‖∑ i : Fin 17, ((q4D1BFS p i : ℤ) : ℂ) • A i‖ ^ 2 := by
  have hfrob_sq (M : M3) : ‖M‖ ^ 2 = ∑ r : Fin 3, ∑ c : Fin 3, ((M r c).re ^ 2 + (M r c).im ^ 2) := by
    rw [Matrix.frobenius_norm_def]
    have hnn : 0 ≤ ∑ r : Fin 3, ∑ c : Fin 3, ‖M r c‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Real.rpow_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hLHS : (1 / 4 : ℝ) * ∑ i : Fin 17, ‖A i‖ ^ 2 =
      ∑ r : Fin 3, ∑ c : Fin 3, (1 / 4 : ℝ) * ∑ i : Fin 17, ((A i r c).re ^ 2 + (A i r c).im ^ 2) := by
    simp_rw [hfrob_sq]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
  have hRHS : ∑ p : Fin 24, ‖∑ i : Fin 17, ((q4D1BFS p i : ℤ) : ℂ) • A i‖ ^ 2 =
      ∑ r : Fin 3, ∑ c : Fin 3, ∑ p : Fin 24,
        (((∑ i : Fin 17, ((q4D1BFS p i : ℤ) : ℂ) • A i) r c).re ^ 2 +
         ((∑ i : Fin 17, ((q4D1BFS p i : ℤ) : ℂ) • A i) r c).im ^ 2) := by
    simp_rw [hfrob_sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
  rw [hLHS, hRHS]
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => ?_
  have hre_entry (p : Fin 24) :
      ((∑ i : Fin 17, ((q4D1BFS p i : ℤ) : ℂ) • A i) r c).re =
        ∑ i : Fin 17, (q4D1BFS p i : ℝ) * (A i r c).re := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum,
      Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
  have him_entry (p : Fin 24) :
      ((∑ i : Fin 17, ((q4D1BFS p i : ℤ) : ℂ) • A i) r c).im =
        ∑ i : Fin 17, (q4D1BFS p i : ℝ) * (A i r c).im := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.im_sum,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
  simp_rw [hre_entry, him_entry, Finset.sum_add_distrib]
  have hre := q4HBFS_spectral_gap_gt_quarter (fun i => (A i r c).re)
  have him := q4HBFS_spectral_gap_gt_quarter (fun i => (A i r c).im)
  have hnn_re : 0 ≤ ∑ i : Fin 17, (A i r c).re ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn_im : 0 ≤ ∑ i : Fin 17, (A i r c).im ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Submultiplicativity of the `3 × 3` Frobenius norm: `‖X * Y‖ ≤ ‖X‖ * ‖Y‖`. -/
lemma frob_mul_le (X Y : M3) : ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ := by
  have hsq (M : M3) : ‖M‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def]
    have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Real.rpow_two _
  have hle_sq : ‖X * Y‖ ^ 2 ≤ (‖X‖ * ‖Y‖) ^ 2 := by
    rw [mul_pow, hsq (X * Y), hsq X, hsq Y]
    have hcs (i j : Fin 3) : ‖(X * Y) i j‖ ^ 2 ≤ (∑ k : Fin 3, ‖X i k‖ ^ 2) * (∑ k : Fin 3, ‖Y k j‖ ^ 2) := by
      have h1 : ‖(X * Y) i j‖ ≤ ∑ k : Fin 3, ‖X i k‖ * ‖Y k j‖ := by
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact h2.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖X i k‖) (fun k => ‖Y k j‖))
    calc ∑ i : Fin 3, ∑ j : Fin 3, ‖(X * Y) i j‖ ^ 2
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, (∑ k : Fin 3, ‖X i k‖ ^ 2) * (∑ k : Fin 3, ‖Y k j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcs i j
      _ = (∑ i : Fin 3, ∑ k : Fin 3, ‖X i k‖ ^ 2) * (∑ j : Fin 3, ∑ k : Fin 3, ‖Y k j‖ ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ i : Fin 3, ∑ k : Fin 3, ‖X i k‖ ^ 2) * (∑ k : Fin 3, ∑ j : Fin 3, ‖Y k j‖ ^ 2) := by
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j k => ‖Y k j‖ ^ 2)]
  nlinarith [norm_nonneg (X * Y), mul_nonneg (norm_nonneg X) (norm_nonneg Y)]

/-- Frobenius norm is preserved under conjugate transpose (`‖star A‖ = ‖A‖`). -/
lemma frob_norm_star (A : M3) : ‖star A‖ = ‖A‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.star_apply]

private lemma real_four_norm_rem_le (a₁ a₂ a₃ a₄ : ℝ) :
    a₁ * a₂ + a₃ ^ 2 + a₄ ^ 2 + a₃ * a₄ + (a₁ + a₂) * (a₃ + a₄) ≤
      (5 / 2 : ℝ) * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
  nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₃ - a₄),
    sq_nonneg (a₁ - a₃), sq_nonneg (a₁ - a₄), sq_nonneg (a₂ - a₃), sq_nonneg (a₂ - a₄)]

private lemma real_quad_rev_tri {p d R : ℝ} (_hp : 0 ≤ p) (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hrev : d ≤ p + R) : d ^ 2 - 2 * d * R ≤ p ^ 2 := by
  by_cases hDR : R ≤ d
  · have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ d - R) (by linarith : d - R ≤ p) 2
    nlinarith [sq_nonneg R]
  · nlinarith [sq_nonneg p]

/-- Nonlinear `SU(3)` plaquette linearization lower bound:
for ANY `u₁ u₂ u₃ u₄ ∈ SU(3)` with `A_k := su3Mat u_k - 1` and `‖A_k‖ ≤ r`:
  `‖A₁ + A₂ - A₃ - A₄‖² - 20 r (‖A₁‖² + ‖A₂‖² + ‖A₃‖² + ‖A₄‖²) ≤ ‖su3Mat (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))) - 1‖²`! -/
lemma su3_plaq_nonlinear_linearization_lower {r : ℝ} (_hr : 0 ≤ r) (u₁ u₂ u₃ u₄ : G3)
    (h1 : ‖su3Mat u₁ - 1‖ ≤ r) (h2 : ‖su3Mat u₂ - 1‖ ≤ r)
    (h3 : ‖su3Mat u₃ - 1‖ ≤ r) (h4 : ‖su3Mat u₄ - 1‖ ≤ r) :
    ‖(su3Mat u₁ - 1) + (su3Mat u₂ - 1) - (su3Mat u₃ - 1) - (su3Mat u₄ - 1)‖ ^ 2 -
      20 * r * (‖su3Mat u₁ - 1‖ ^ 2 + ‖su3Mat u₂ - 1‖ ^ 2 + ‖su3Mat u₃ - 1‖ ^ 2 + ‖su3Mat u₄ - 1‖ ^ 2) ≤
      ‖su3Mat (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))) - 1‖ ^ 2 := by
  set A₁ : M3 := su3Mat u₁ - 1
  set A₂ : M3 := su3Mat u₂ - 1
  set A₃ : M3 := su3Mat u₃ - 1
  set A₄ : M3 := su3Mat u₄ - 1
  have hstar_id (u : G3) : star (su3Mat u - 1) = -(su3Mat u - 1) - star (su3Mat u - 1) * (su3Mat u - 1) := by
    have hu : star (su3Mat u) * su3Mat u = 1 := u.val.prop.1
    have hmul : star (su3Mat u - 1) * (su3Mat u - 1) = -(star (su3Mat u - 1) + (su3Mat u - 1)) := by
      rw [star_sub, star_one, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, hu]
      abel
    rw [hmul]; abel
  set X : M3 := su3Mat (u₁ * u₂) - 1
  set Y : M3 := su3Mat (u₃⁻¹ * u₄⁻¹) - 1
  have hX_eq : X = A₁ + A₂ + A₁ * A₂ := by
    have hm : su3Mat (u₁ * u₂) = (A₁ + 1) * (A₂ + 1) := by
      change su3Mat u₁ * su3Mat u₂ = (su3Mat u₁ - 1 + 1) * (su3Mat u₂ - 1 + 1)
      simp
    dsimp [X]; rw [hm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]; abel
  have hY_eq : Y = star A₃ + star A₄ + star A₃ * star A₄ := by
    have hm : su3Mat (u₃⁻¹ * u₄⁻¹) = (star A₃ + 1) * (star A₄ + 1) := by
      have hi3 : su3Mat u₃⁻¹ = star A₃ + 1 := by
        change star (su3Mat u₃) = star (su3Mat u₃ - 1) + 1
        rw [star_sub, star_one]; abel
      have hi4 : su3Mat u₄⁻¹ = star A₄ + 1 := by
        change star (su3Mat u₄) = star (su3Mat u₄ - 1) + 1
        rw [star_sub, star_one]; abel
      change su3Mat u₃⁻¹ * su3Mat u₄⁻¹ = _; rw [hi3, hi4]
    dsimp [Y]; rw [hm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]; abel
  have hP_eq : su3Mat (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))) - 1 = X + Y + X * Y := by
    have hm : su3Mat (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))) = (X + 1) * (Y + 1) := by
      have hassoc : u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹)) = (u₁ * u₂) * (u₃⁻¹ * u₄⁻¹) := by group
      rw [hassoc]
      change su3Mat (u₁ * u₂) * su3Mat (u₃⁻¹ * u₄⁻¹) = (su3Mat (u₁ * u₂) - 1 + 1) * (su3Mat (u₃⁻¹ * u₄⁻¹) - 1 + 1)
      simp
    rw [hm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]; abel
  set D : M3 := A₁ + A₂ - A₃ - A₄
  set R : M3 := A₁ * A₂ - star A₃ * A₃ - star A₄ * A₄ + star A₃ * star A₄ + X * Y
  have hstar3 : star A₃ = -A₃ - star A₃ * A₃ := hstar_id u₃
  have hstar4 : star A₄ = -A₄ - star A₄ * A₄ := hstar_id u₄
  have hY_eq' : Y = -A₃ - A₄ - star A₃ * A₃ - star A₄ * A₄ + star A₃ * star A₄ := by
    have hsum : star A₃ + star A₄ = -A₃ - A₄ - star A₃ * A₃ - star A₄ * A₄ := by
      calc star A₃ + star A₄
          = (-A₃ - star A₃ * A₃) + (-A₄ - star A₄ * A₄) := congrArg₂ (· + ·) hstar3 hstar4
        _ = -A₃ - A₄ - star A₃ * A₃ - star A₄ * A₄ := by abel
    rw [hY_eq, hsum]
  have hsplit : su3Mat (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))) - 1 = D + R := by
    calc su3Mat (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))) - 1
        = (X + Y) + X * Y := hP_eq
      _ = ((A₁ + A₂ + A₁ * A₂) + (-A₃ - A₄ - star A₃ * A₃ - star A₄ * A₄ + star A₃ * star A₄)) + X * Y :=
          congrArg (· + X * Y) (congrArg₂ (· + ·) hX_eq hY_eq')
      _ = D + R := by
          dsimp [D, R]
          have hab : ∀ (a₁ a₂ a₃ a₄ p₁ p₂ p₃ p₄ p₅ : M3),
              ((a₁ + a₂ + p₁) + (-a₃ - a₄ - p₂ - p₃ + p₄)) + p₅ =
              (a₁ + a₂ - a₃ - a₄) + (p₁ - p₂ - p₃ + p₄ + p₅) := fun _ _ _ _ _ _ _ _ _ => by abel
          exact hab A₁ A₂ A₃ A₄ (A₁ * A₂) (star A₃ * A₃) (star A₄ * A₄) (star A₃ * star A₄) (X * Y)
  have hX_norm : ‖X‖ ≤ ‖A₁‖ + ‖A₂‖ := frob_mul_sub_one_le u₁ u₂
  have hY_norm : ‖Y‖ ≤ ‖A₃‖ + ‖A₄‖ := by
    calc ‖Y‖ ≤ ‖su3Mat u₃⁻¹ - 1‖ + ‖su3Mat u₄⁻¹ - 1‖ := frob_mul_sub_one_le u₃⁻¹ u₄⁻¹
      _ = ‖A₃‖ + ‖A₄‖ := by rw [frob_inv_sub_one, frob_inv_sub_one]
  have hD_le : ‖D‖ ≤ ‖A₁‖ + ‖A₂‖ + ‖A₃‖ + ‖A₄‖ := by
    dsimp [D]
    calc ‖A₁ + A₂ - A₃ - A₄‖
        ≤ ‖A₁ + A₂ - A₃‖ + ‖A₄‖ := norm_sub_le _ _
      _ ≤ (‖A₁ + A₂‖ + ‖A₃‖) + ‖A₄‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖A₁‖ + ‖A₂‖) + ‖A₃‖) + ‖A₄‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ = _ := by ring
  have hD_le4r : ‖D‖ ≤ 4 * r := by linarith
  have hR_le : ‖R‖ ≤ (5 / 2 : ℝ) * (‖A₁‖ ^ 2 + ‖A₂‖ ^ 2 + ‖A₃‖ ^ 2 + ‖A₄‖ ^ 2) := by
    have htri : ‖R‖ ≤ ‖A₁ * A₂‖ + ‖star A₃ * A₃‖ + ‖star A₄ * A₄‖ + ‖star A₃ * star A₄‖ + ‖X * Y‖ := by
      dsimp [R]
      calc _ ≤ ‖A₁ * A₂ - star A₃ * A₃ - star A₄ * A₄ + star A₃ * star A₄‖ + ‖X * Y‖ := norm_add_le _ _
        _ ≤ (‖A₁ * A₂ - star A₃ * A₃ - star A₄ * A₄‖ + ‖star A₃ * star A₄‖) + ‖X * Y‖ :=
              add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ((‖A₁ * A₂ - star A₃ * A₃‖ + ‖star A₄ * A₄‖) + ‖star A₃ * star A₄‖) + ‖X * Y‖ :=
              add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
        _ ≤ (((‖A₁ * A₂‖ + ‖star A₃ * A₃‖) + ‖star A₄ * A₄‖) + ‖star A₃ * star A₄‖) + ‖X * Y‖ :=
              add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl
        _ = _ := by ring
    have m1 : ‖A₁ * A₂‖ ≤ ‖A₁‖ * ‖A₂‖ := frob_mul_le A₁ A₂
    have m2 : ‖star A₃ * A₃‖ ≤ ‖A₃‖ ^ 2 := by
      calc ‖star A₃ * A₃‖ ≤ ‖star A₃‖ * ‖A₃‖ := frob_mul_le _ _
        _ = ‖A₃‖ ^ 2 := by rw [frob_norm_star, sq]
    have m3 : ‖star A₄ * A₄‖ ≤ ‖A₄‖ ^ 2 := by
      calc ‖star A₄ * A₄‖ ≤ ‖star A₄‖ * ‖A₄‖ := frob_mul_le _ _
        _ = ‖A₄‖ ^ 2 := by rw [frob_norm_star, sq]
    have m4 : ‖star A₃ * star A₄‖ ≤ ‖A₃‖ * ‖A₄‖ := by
      calc ‖star A₃ * star A₄‖ ≤ ‖star A₃‖ * ‖star A₄‖ := frob_mul_le _ _
        _ = ‖A₃‖ * ‖A₄‖ := by rw [frob_norm_star, frob_norm_star]
    have m5 : ‖X * Y‖ ≤ (‖A₁‖ + ‖A₂‖) * (‖A₃‖ + ‖A₄‖) :=
      (frob_mul_le X Y).trans (mul_le_mul hX_norm hY_norm (norm_nonneg _) (by positivity))
    have halg := real_four_norm_rem_le ‖A₁‖ ‖A₂‖ ‖A₃‖ ‖A₄‖
    linarith
  have hrev : ‖D‖ ≤ ‖su3Mat (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))) - 1‖ + ‖R‖ := by
    have heq : D = (su3Mat (u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))) - 1) - R := by rw [hsplit]; abel
    rw [heq]; exact norm_sub_le _ _
  have hquad_tri := real_quad_rev_tri (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hrev
  have hprod_le : 2 * ‖D‖ * ‖R‖ ≤
      20 * r * (‖A₁‖ ^ 2 + ‖A₂‖ ^ 2 + ‖A₃‖ ^ 2 + ‖A₄‖ ^ 2) := by
    have h1' : 2 * ‖D‖ ≤ 8 * r := by linarith
    have h2' := mul_le_mul h1' hR_le (norm_nonneg R) (by linarith)
    linarith
  linarith

/-- Helper: every interior edge `(ω, μ)` with `ω μ = 0` is either a tree edge or a unique BFS chord `bfsChords17 i`. -/
private lemma q4_linear_sum_eq_four_edges (p : Fin 24) (f : BlockOffset × Axis → M3)
    (hTree : ∀ ω μ, isTreeOffsetEdge ω μ → f (ω, μ) = 0) :
    ∑ i : Fin 17, ((q4D1BFS p i : ℤ) : ℂ) • f (bfsChords17 i) =
      f ((intPlaq24 p).1, (intPlaq24 p).2.val.1) +
      f (Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.1 1, (intPlaq24 p).2.val.2) -
      f (Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.2 1, (intPlaq24 p).2.val.1) -
      f ((intPlaq24 p).1, (intPlaq24 p).2.val.2) := by
  have hsingle (e : BlockOffset × Axis) (he : e.1 e.2 = 0) :
      (∑ i : Fin 17, (if bfsChords17 i = e then (1 : ℂ) else 0) • f (bfsChords17 i)) = f e := by
    by_cases hT : isTreeOffsetEdge e.1 e.2
    · rw [hTree e.1 e.2 hT]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : bfsChords17 i ≠ e := fun heq => (bfsChords17_isIntLoop i).2 (heq ▸ hT)
      simp [hne]
    · let eL : LocalIntLoopEdge := ⟨e, ⟨he, hT⟩⟩
      let i₀ : Fin 17 := bfsChordEquiv.symm eL
      have hi₀ : bfsChords17 i₀ = e := congrArg Subtype.val (bfsChordEquiv.apply_symm_apply eL)
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hne
        have hne' : bfsChords17 i ≠ e := fun h => hne (bfsChords17_injective (h.trans hi₀.symm))
        simp [hne']
      · intro h; exact (h (Finset.mem_univ i₀)).elim
  have hsplit : ∑ i : Fin 17, ((q4D1BFS p i : ℤ) : ℂ) • f (bfsChords17 i) =
      (∑ i : Fin 17, (if bfsChords17 i = ((intPlaq24 p).1, (intPlaq24 p).2.val.1) then (1 : ℂ) else 0) • f (bfsChords17 i)) +
      (∑ i : Fin 17, (if bfsChords17 i = (Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.1 1, (intPlaq24 p).2.val.2) then (1 : ℂ) else 0) • f (bfsChords17 i)) -
      (∑ i : Fin 17, (if bfsChords17 i = (Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.2 1, (intPlaq24 p).2.val.1) then (1 : ℂ) else 0) • f (bfsChords17 i)) -
      (∑ i : Fin 17, (if bfsChords17 i = ((intPlaq24 p).1, (intPlaq24 p).2.val.2) then (1 : ℂ) else 0) • f (bfsChords17 i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold q4D1BFS q4EdgeIncidence
    push_cast
    simp only [add_smul, sub_smul]
  rw [hsplit]
  have hint := intPlaq24_isInterior p
  have hne : (intPlaq24 p).2.val.1 ≠ (intPlaq24 p).2.val.2 := ne_of_lt (intPlaq24 p).2.prop
  have he1 : (intPlaq24 p).1 (intPlaq24 p).2.val.1 = 0 := hint.1
  have he2 : Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.1 1 (intPlaq24 p).2.val.2 = 0 := by
    rw [Function.update_of_ne hne.symm]; exact hint.2
  have he3 : Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.2 1 (intPlaq24 p).2.val.1 = 0 := by
    rw [Function.update_of_ne hne]; exact hint.1
  have he4 : (intPlaq24 p).1 (intPlaq24 p).2.val.2 = 0 := hint.2
  rw [hsingle _ he1, hsingle _ he2, hsingle _ he3, hsingle _ he4]

/-- Exact `Q₄` interior edge-incidence degree: each of the 17 BFS chords appears in AT MOST (in fact
EXACTLY) 3 of the 24 interior plaquettes! -/
private lemma q4_chord_plaq_degree_three (i : Fin 17) :
    (∑ p : Fin 24,
      ((if bfsChords17 i = ((intPlaq24 p).1, (intPlaq24 p).2.val.1) then (1 : ℕ) else 0) +
       (if bfsChords17 i = (Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.1 1, (intPlaq24 p).2.val.2) then 1 else 0) +
       (if bfsChords17 i = (Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.2 1, (intPlaq24 p).2.val.1) then 1 else 0) +
       (if bfsChords17 i = ((intPlaq24 p).1, (intPlaq24 p).2.val.2) then 1 else 0))) = 3 := by
  revert i; decide

/-- **Theorem 3D (UNCONDITIONAL NONLINEAR `SU(3)` SHARP `2⁴`-BLOCK INTERIOR FLUCTUATION GAP DIRECTLY ON `SU3BalabanBlockStep.blockInteriorEnergy`):**
For EVERY `M ≥ 1`, EVERY coarse block `y : Site M`, EVERY small-field radius `r ≥ 0`, and EVERY
`SU(3)` configuration `U` in spanning-tree axial gauge on block `y` with all `17` interior loop
links in `frobBall r`:
  `((1 / 24) - 10 r) * ∑_{e ∈ 17 interior loop edges} ‖su3Mat (U e) - 1‖_F² ≤ blockInteriorEnergy M y U`!
This strictly sharpens `SU3BalabanBlockStep.su3_block_interior_quadratic_fluctuation_gap` (`1 / 48`)
for all `0 ≤ r < 1 / 480`, converging to the exact `1/6`-normalized `H_BFS` spectral gap `1 / 24`
(corresponding to the unnormalized Hessian gap `λ_min(H_BFS) > 1 / 4`, `12×` numerically larger than `1 / 48`)! -/
theorem su3_block_interior_sharp_nonlinear_gap (M : ℕ+) (y : Site M) {r : ℝ} (hr : 0 ≤ r)
    (U : Configuration su3GaugeGroup (evenSide M))
    (hTree : ∀ ω μ, isTreeOffsetEdge ω μ → U (blockFineSite M y ω, μ) = 1)
    (hSmall : ∀ e : LocalIntLoopEdge, ‖su3Mat (U (blockFineSite M y e.1.1, e.1.2)) - 1‖ ≤ r) :
    ((1 / 24 : ℝ) - 10 * r) *
        ∑ e : LocalIntLoopEdge, ‖su3Mat (U (blockFineSite M y e.1.1, e.1.2)) - 1‖ ^ 2 ≤
      blockInteriorEnergy M y U := by
  let f : BlockOffset × Axis → M3 := fun e => su3Mat (U (blockFineSite M y e.1, e.2)) - 1
  have hf_tree (ω : BlockOffset) (μ : Axis) (hT : isTreeOffsetEdge ω μ) : f (ω, μ) = 0 := by
    dsimp [f]; rw [hTree ω μ hT, show su3Mat (1 : G3) = 1 from rfl, sub_self]
  have hf_norm (ω : BlockOffset) (μ : Axis) (h0 : ω μ = 0) : ‖f (ω, μ)‖ ≤ r := by
    by_cases hT : isTreeOffsetEdge ω μ
    · rw [hf_tree ω μ hT, norm_zero]; exact hr
    · exact hSmall ⟨(ω, μ), ⟨h0, hT⟩⟩
  have hLHS_eq : (∑ e : LocalIntLoopEdge, ‖su3Mat (U (blockFineSite M y e.1.1, e.1.2)) - 1‖ ^ 2) =
      ∑ i : Fin 17, ‖f (bfsChords17 i)‖ ^ 2 := by
    rw [← Equiv.sum_comp bfsChordEquiv]; rfl
  have hRHS_eq : 6 * blockInteriorEnergy M y U =
      ∑ p : Fin 24, ‖su3Mat (plaquette U (blockFineSite M y (intPlaq24 p).1)
        (intPlaq24 p).2.val.1 (intPlaq24 p).2.val.2) - 1‖ ^ 2 := by
    unfold blockInteriorEnergy
    rw [← intPlaq24_image_eq, Finset.sum_image (fun a _ b _ h => intPlaq24_injective h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold plaqDefect; rw [one_sub_normalizedTrace_eq_frob_sq]; ring
  have hplaq_lb (p : Fin 24) :
      ‖∑ i : Fin 17, ((q4D1BFS p i : ℤ) : ℂ) • f (bfsChords17 i)‖ ^ 2 -
        20 * r * (‖f ((intPlaq24 p).1, (intPlaq24 p).2.val.1)‖ ^ 2 +
          ‖f (Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.1 1, (intPlaq24 p).2.val.2)‖ ^ 2 +
          ‖f (Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.2 1, (intPlaq24 p).2.val.1)‖ ^ 2 +
          ‖f ((intPlaq24 p).1, (intPlaq24 p).2.val.2)‖ ^ 2) ≤
      ‖su3Mat (plaquette U (blockFineSite M y (intPlaq24 p).1)
        (intPlaq24 p).2.val.1 (intPlaq24 p).2.val.2) - 1‖ ^ 2 := by
    rw [q4_linear_sum_eq_four_edges p f hf_tree]
    have hint := intPlaq24_isInterior p
    have hne : (intPlaq24 p).2.val.1 ≠ (intPlaq24 p).2.val.2 := ne_of_lt (intPlaq24 p).2.prop
    have he2 : Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.1 1 (intPlaq24 p).2.val.2 = 0 := by
      rw [Function.update_of_ne hne.symm]; exact hint.2
    have he3 : Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.2 1 (intPlaq24 p).2.val.1 = 0 := by
      rw [Function.update_of_ne hne]; exact hint.1
    unfold plaquette
    rw [blockFineSite_step_zero M y (intPlaq24 p).1 (intPlaq24 p).2.val.1 hint.1,
      blockFineSite_step_zero M y (intPlaq24 p).1 (intPlaq24 p).2.val.2 hint.2]
    exact su3_plaq_nonlinear_linearization_lower hr
      (U (blockFineSite M y (intPlaq24 p).1, (intPlaq24 p).2.val.1))
      (U (blockFineSite M y (Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.1 1), (intPlaq24 p).2.val.2))
      (U (blockFineSite M y (Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.2 1), (intPlaq24 p).2.val.1))
      (U (blockFineSite M y (intPlaq24 p).1, (intPlaq24 p).2.val.2))
      (hf_norm _ _ hint.1) (hf_norm _ _ he2) (hf_norm _ _ he3) (hf_norm _ _ hint.2)
  have hsum_deg :
      ∑ p : Fin 24,
        (‖f ((intPlaq24 p).1, (intPlaq24 p).2.val.1)‖ ^ 2 +
         ‖f (Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.1 1, (intPlaq24 p).2.val.2)‖ ^ 2 +
         ‖f (Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.2 1, (intPlaq24 p).2.val.1)‖ ^ 2 +
         ‖f ((intPlaq24 p).1, (intPlaq24 p).2.val.2)‖ ^ 2) =
      3 * ∑ i : Fin 17, ‖f (bfsChords17 i)‖ ^ 2 := by
    have hsingle (e : BlockOffset × Axis) (he : e.1 e.2 = 0) :
        ‖f e‖ ^ 2 = ∑ i : Fin 17, (if bfsChords17 i = e then (1 : ℝ) else 0) * ‖f (bfsChords17 i)‖ ^ 2 := by
      by_cases hT : isTreeOffsetEdge e.1 e.2
      · rw [hf_tree e.1 e.2 hT, norm_zero, zero_pow (by decide)]
        symm; refine Finset.sum_eq_zero fun i _ => ?_
        have hne : bfsChords17 i ≠ e := fun heq => (bfsChords17_isIntLoop i).2 (heq ▸ hT)
        simp [hne]
      · let eL : LocalIntLoopEdge := ⟨e, ⟨he, hT⟩⟩
        let i₀ : Fin 17 := bfsChordEquiv.symm eL
        have hi₀ : bfsChords17 i₀ = e := congrArg Subtype.val (bfsChordEquiv.apply_symm_apply eL)
        symm; rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro i _ hne
          have hne' : bfsChords17 i ≠ e := fun h => hne (bfsChords17_injective (h.trans hi₀.symm))
          simp [hne']
        · intro h; exact (h (Finset.mem_univ i₀)).elim
    have hterm (p : Fin 24) :
        (‖f ((intPlaq24 p).1, (intPlaq24 p).2.val.1)‖ ^ 2 +
         ‖f (Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.1 1, (intPlaq24 p).2.val.2)‖ ^ 2 +
         ‖f (Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.2 1, (intPlaq24 p).2.val.1)‖ ^ 2 +
         ‖f ((intPlaq24 p).1, (intPlaq24 p).2.val.2)‖ ^ 2) =
        ∑ i : Fin 17,
          (((if bfsChords17 i = ((intPlaq24 p).1, (intPlaq24 p).2.val.1) then (1 : ℕ) else 0) +
            (if bfsChords17 i = (Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.1 1, (intPlaq24 p).2.val.2) then 1 else 0) +
            (if bfsChords17 i = (Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.2 1, (intPlaq24 p).2.val.1) then 1 else 0) +
            (if bfsChords17 i = ((intPlaq24 p).1, (intPlaq24 p).2.val.2) then 1 else 0) : ℕ) : ℝ) *
            ‖f (bfsChords17 i)‖ ^ 2 := by
      have hint := intPlaq24_isInterior p
      have hne : (intPlaq24 p).2.val.1 ≠ (intPlaq24 p).2.val.2 := ne_of_lt (intPlaq24 p).2.prop
      have he2 : Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.1 1 (intPlaq24 p).2.val.2 = 0 := by
        rw [Function.update_of_ne hne.symm]; exact hint.2
      have he3 : Function.update (intPlaq24 p).1 (intPlaq24 p).2.val.2 1 (intPlaq24 p).2.val.1 = 0 := by
        rw [Function.update_of_ne hne]; exact hint.1
      rw [hsingle _ hint.1, hsingle _ he2, hsingle _ he3, hsingle _ hint.2,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, q4_chord_plaq_degree_three i]
    norm_num
  have hsum_lb := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hplaq_lb p
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_deg, ← hRHS_eq] at hsum_lb
  have hspec := q4HBFS_matrix_spectral_gap_gt_quarter (fun i => f (bfsChords17 i))
  rw [hLHS_eq]
  linarith

/-! ## 4. Exact 33-Block Conflict Neighborhood, 9-Clique Fernández–Procacci Dominance over Kotecký–Preiss, & Integration with `SU3BalabanMultiStepInduct` -/

/-- The `33` relative offsets `w ∈ {-1, 0, 1}⁴` with `‖w‖₁ ≤ 2` forming the exact `2⁴`-block
conflict neighborhood `N[0]`. -/
def n33Offsets : List (ℤ × ℤ × ℤ × ℤ) :=
  [(-1,-1,0,0), (-1,0,-1,0), (-1,0,0,-1), (-1,0,0,0), (-1,0,0,1), (-1,0,1,0), (-1,1,0,0),
   (0,-1,-1,0), (0,-1,0,-1), (0,-1,0,0), (0,-1,0,1), (0,-1,1,0),
   (0,0,-1,-1), (0,0,-1,0), (0,0,-1,1), (0,0,0,-1), (0,0,0,0), (0,0,0,1), (0,0,1,-1), (0,0,1,0), (0,0,1,1),
   (0,1,-1,0), (0,1,0,-1), (0,1,0,0), (0,1,0,1), (0,1,1,0),
   (1,-1,0,0), (1,0,-1,0), (1,0,0,-1), (1,0,0,0), (1,0,0,1), (1,0,1,0), (1,1,0,0)]

/-- Exact `L∞ ≤ 1 ∧ L₁ ≤ 2` pairwise conflict relation on `ℤ⁴` offsets. -/
def n33Conflict (u v : ℤ × ℤ × ℤ × ℤ) : Bool :=
  let da := (u.1 - v.1).natAbs
  let db := (u.2.1 - v.2.1).natAbs
  let dc := (u.2.2.1 - v.2.2.1).natAbs
  let dd := (u.2.2.2 - v.2.2.2).natAbs
  da ≤ 1 && db ≤ 1 && dc ≤ 1 && dd ≤ 1 && (da + db + dc + dd ≤ 2)

/-- Exact 9-clique partition of the `33`-block conflict neighborhood `N[0]` (sizes `5, 3, 4, 3, 3, 4, 4, 4, 3`). -/
def cliques9Partition : List (List ℕ) :=
  [[0, 1, 2, 3, 16], [4, 5, 6], [7, 8, 9, 26], [10, 11, 20],
   [12, 13, 15], [14, 17, 24, 30], [18, 19, 25, 31], [21, 22, 23, 32], [27, 28, 29]]

/-- **Theorem 4A (Exact 33-Block Conflict Neighborhood & 9-Clique Partition):** -/
theorem su3_33_block_9_clique_cover :
    n33Offsets.length = 33 ∧
    n33Offsets.Nodup ∧
    (cliques9Partition.map List.length = [5, 3, 4, 3, 3, 4, 4, 4, 3]) ∧
    (cliques9Partition.flatten.length = 33) ∧
    (∀ k : Fin 33, k.val ∈ cliques9Partition.flatten) ∧
    (∀ c ∈ cliques9Partition, ∀ i ∈ c, ∀ j ∈ c,
      n33Conflict (n33Offsets.getD i (0, 0, 0, 0)) (n33Offsets.getD j (0, 0, 0, 0)) = true) := by
  decide

/-- Apply a `ℤ⁴` offset to a coarse block site `y : Site M`. -/
def shiftBlockSite (M : ℕ+) (y : Site M) (w : ℤ × ℤ × ℤ × ℤ) : Site M :=
  fun μ =>
    y μ +
      match μ with
      | ⟨0, _⟩ => (w.1 : ZMod M.val)
      | ⟨1, _⟩ => (w.2.1 : ZMod M.val)
      | ⟨2, _⟩ => (w.2.2.1 : ZMod M.val)
      | ⟨3, _⟩ => (w.2.2.2 : ZMod M.val)

/-- Exact 33-block conflict relation on the coarse 4D torus `Site M` (`2.45×` tighter than `blockAdjacent`'s 81!). -/
def blockConflict33 (M : ℕ+) (y₁ y₂ : Site M) : Prop :=
  ∃ w ∈ n33Offsets, y₂ = shiftBlockSite M y₁ w

instance (M : ℕ+) (y₁ y₂ : Site M) : Decidable (blockConflict33 M y₁ y₂) := by
  unfold blockConflict33; infer_instance

lemma blockConflict33_refl (M : ℕ+) (y : Site M) : blockConflict33 M y y := by
  refine ⟨(0, 0, 0, 0), by decide, ?_⟩
  funext μ; fin_cases μ <;> simp [shiftBlockSite]

lemma blockConflict33_symm (M : ℕ+) (y₁ y₂ : Site M) (h : blockConflict33 M y₁ y₂) :
    blockConflict33 M y₂ y₁ := by
  obtain ⟨w, hw, rfl⟩ := h
  have hneg_mem : (-w.1, -w.2.1, -w.2.2.1, -w.2.2.2) ∈ n33Offsets := by
    have hall : ∀ u ∈ n33Offsets, (-u.1, -u.2.1, -u.2.2.1, -u.2.2.2) ∈ n33Offsets := by decide
    exact hall w hw
  refine ⟨(-w.1, -w.2.1, -w.2.2.1, -w.2.2.2), hneg_mem, ?_⟩
  funext μ; fin_cases μ <;> simp [shiftBlockSite]

/-- **Theorem 4B (Volume-Uniform 33-Block Neighborhood Cardinality Bound on EVERY `(2M)⁴` Torus):** -/
theorem card_blockConflict33_le_33 (M : ℕ+) (y : Site M) :
    (Finset.univ.filter (blockConflict33 M y)).card ≤ 33 := by
  have hsub : Finset.univ.filter (blockConflict33 M y) ⊆
      n33Offsets.toFinset.image (shiftBlockSite M y) := by
    intro y' hy'
    obtain ⟨w, hw, rfl⟩ := (Finset.mem_filter.mp hy').2
    exact Finset.mem_image.mpr ⟨w, List.mem_toFinset.mpr hw, rfl⟩
  calc (Finset.univ.filter (blockConflict33 M y)).card
      ≤ (n33Offsets.toFinset.image (shiftBlockSite M y)).card := Finset.card_le_card hsub
    _ ≤ n33Offsets.toFinset.card := Finset.card_image_le
    _ ≤ n33Offsets.length := List.toFinset_card_le n33Offsets
    _ = 33 := by decide

/-- 9-clique Fernández–Procacci tree factor `α_FP9(σ) = (1 + 5σ)(1 + 4σ)⁴(1 + 3σ)⁴`. -/
def alphaFP9 (σ : ℝ) : ℝ :=
  (1 + 5 * σ) * (1 + 4 * σ) ^ 4 * (1 + 3 * σ) ^ 4

/-- **Theorem 4C (Universal Strict Dominance of 9-Clique Fernández–Procacci Over Kotecký–Preiss):**
1. For EVERY `σ > 0`, `alphaFP9 σ < Real.exp (33 * σ)` strictly!
2. Certified all-sizes convergence radii strictly exceed Kotecký–Preiss:
   - Single-block (`D = 0`): `ρ = 1183/100000` at `σ = 1/29` (`> 1/(33 e) ≈ 1114/100000`),
   - Elementary Catalan animals (`D = 128`): `ρ = 321/100000` at `σ = 1/80`,
   - Borgs–Chayes animals (`D = 87`): `ρ = 402/100000` at `σ = 1/70`! -/
theorem su3_fp9_strictly_dominates_kp_all_sizes :
    (∀ σ : ℝ, 0 < σ → alphaFP9 σ < Real.exp (33 * σ)) ∧
    ((1183 / 100000 : ℝ) * alphaFP9 (1 / 29) < 1 / 29) ∧
    ((321 / 100000 : ℝ) * alphaFP9 (1 / 80) * (1 + 128 / 80) < 1 / 80) ∧
    ((402 / 100000 : ℝ) * alphaFP9 (1 / 70) * (1 + 87 / 70) < 1 / 70) := by
  refine ⟨fun σ hσ => ?_, by unfold alphaFP9; norm_num, by unfold alphaFP9; norm_num, by unfold alphaFP9; norm_num⟩
  unfold alphaFP9
  have h5 : 1 + 5 * σ < Real.exp (5 * σ) := by linarith [Real.add_one_lt_exp (show (5 * σ : ℝ) ≠ 0 by linarith)]
  have h4 : 1 + 4 * σ < Real.exp (4 * σ) := by linarith [Real.add_one_lt_exp (show (4 * σ : ℝ) ≠ 0 by linarith)]
  have h3 : 1 + 3 * σ < Real.exp (3 * σ) := by linarith [Real.add_one_lt_exp (show (3 * σ : ℝ) ≠ 0 by linarith)]
  have h4p : (1 + 4 * σ) ^ 4 < Real.exp (16 * σ) := by
    calc (1 + 4 * σ) ^ 4 < (Real.exp (4 * σ)) ^ 4 := pow_lt_pow_left₀ h4 (by linarith) (by decide)
      _ = Real.exp (16 * σ) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h3p : (1 + 3 * σ) ^ 4 < Real.exp (12 * σ) := by
    calc (1 + 3 * σ) ^ 4 < (Real.exp (3 * σ)) ^ 4 := pow_lt_pow_left₀ h3 (by linarith) (by decide)
      _ = Real.exp (12 * σ) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h54 : (1 + 5 * σ) * (1 + 4 * σ) ^ 4 < Real.exp (21 * σ) := by
    calc (1 + 5 * σ) * (1 + 4 * σ) ^ 4
        < Real.exp (5 * σ) * Real.exp (16 * σ) := mul_lt_mul'' h5 h4p (by linarith) (by positivity)
      _ = Real.exp (21 * σ) := by rw [← Real.exp_add]; congr 1; ring
  calc (1 + 5 * σ) * (1 + 4 * σ) ^ 4 * (1 + 3 * σ) ^ 4
      < Real.exp (21 * σ) * Real.exp (12 * σ) := mul_lt_mul'' h54 h3p (by positivity) (by positivity)
    _ = Real.exp (33 * σ) := by rw [← Real.exp_add]; congr 1; ring

/-- Sharpened `33`-block volume-uniform polymer geometry (`kappaKP = 1 / (33 e) ≈ 0.01114`, `2.45×`
larger convergence ball than `SU3BalabanMultiStepInduct.blockLargeFieldGeometry`'s `1 / (81 e)`!). -/
def blockConflict33Geometry : UniformPolymerGeometry where
  Polymer := fun M => Site M
  incompat := blockConflict33
  refl := blockConflict33_refl
  symm := blockConflict33_symm
  weight := fun _ _ => 0
  weight_nonneg := fun _ _ => le_rfl
  kpWeight := fun _ _ => 1
  kpWeight_nonneg := fun _ _ => zero_le_one
  coordBound := 33 * Real.exp 1
  coordBound_pos := by positivity
  nbhd_bound := fun M y => by
    simp only [sub_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.univ.filter (blockConflict33 M y)).card : ℝ) ≤ 33 := by
      exact_mod_cast card_blockConflict33_le_33 M y
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos 1).le

/-- Exact numeric check `321 / 100000 < kappaKP blockConflict33Geometry = (33 * exp 1)⁻¹`! -/
lemma catalan_fp_radius_lt_kappaKP33 :
    (321 / 100000 : ℝ) < kappaKP blockConflict33Geometry := by
  unfold kappaKP blockConflict33Geometry
  dsimp only
  have he1 : Real.exp 1 ≤ 272 / 100 := by
    have h := Real.exp_bound (x := (1 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, pow_zero, pow_one, zero_add] at h
    have := (abs_le.mp h).2; norm_num at this ⊢; linarith
  rw [← one_div, lt_div_iff₀ (by positivity)]
  nlinarith

/-- **Theorem 4D (EXPLICIT FINITE-`β` VOLUME-UNIFORM KOTECKÝ–PREISS CONVERGENCE ON THE 33-BLOCK CONFLICT GRAPH):**
Upgrades `SU3BalabanBlockStep.block_large_field_kotecky_preiss_exists`'s existential `∃ β_KP` to
**EXPLICIT FINITE COUPLINGS** directly on `PolymerModel (Site M)` with the `33`-block conflict graph
for EVERY `M ≥ 1`:
1. At `δ = 1/2`: EVERY `β ≥ 431` satisfies `KoteckyPreissCond Finset.univ` (`Z Λ ≠ 0` & uniform log-ratio bound).
2. At `δ = 1`: EVERY `β ≥ 207` satisfies `KoteckyPreissCond Finset.univ` (`Z Λ ≠ 0` & uniform log-ratio bound)! -/
theorem su3_block_large_field_kp_explicit_431_and_207 (M : ℕ+) :
    (∀ {β : ℝ}, 431 ≤ β → ∀ w : Site M → ℂ,
      (∀ y, ‖w y‖ ≤ blockLargeFieldActivityAxial floor8D_inv18 (1 / 18) β (1 / 2)) →
      let P : PolymerModel (Site M) :=
        { incompat := blockConflict33 M, decIncompat := inferInstance,
          refl := blockConflict33_refl M, symm := blockConflict33_symm M,
          w := w, a := fun _ => 1, a_nonneg := fun _ => zero_le_one }
      P.KoteckyPreissCond Finset.univ ∧
      (∀ Λ ⊆ (Finset.univ : Finset (Site M)),
        P.Z Λ ≠ 0 ∧ ∀ γ ∈ Λ, ‖P.Z (Λ.erase γ) / P.Z Λ‖ ≤ Real.exp ((321 / 100000 : ℝ) * Real.exp 1))) ∧
    (∀ {β : ℝ}, 207 ≤ β → ∀ w : Site M → ℂ,
      (∀ y, ‖w y‖ ≤ blockLargeFieldActivityAxial floor8D_inv12 (1 / 12) β 1) →
      let P : PolymerModel (Site M) :=
        { incompat := blockConflict33 M, decIncompat := inferInstance,
          refl := blockConflict33_refl M, symm := blockConflict33_symm M,
          w := w, a := fun _ => 1, a_nonneg := fun _ => zero_le_one }
      P.KoteckyPreissCond Finset.univ ∧
      (∀ Λ ⊆ (Finset.univ : Finset (Site M)),
        P.Z Λ ≠ 0 ∧ ∀ γ ∈ Λ, ‖P.Z (Λ.erase γ) / P.Z Λ‖ ≤ Real.exp ((321 / 100000 : ℝ) * Real.exp 1))) := by
  have hbound : (321 / 100000 : ℝ) * (33 * Real.exp 1) ≤ 1 := by
    have hlt := catalan_fp_radius_lt_kappaKP33
    unfold kappaKP blockConflict33Geometry at hlt; dsimp only at hlt
    rw [← one_div, lt_div_iff₀ (by positivity)] at hlt
    exact hlt.le
  have hbuild (ρ : ℝ) (hρ : ρ ≤ 321 / 100000) (w : Site M → ℂ) (hw : ∀ y, ‖w y‖ ≤ ρ) :
      let P : PolymerModel (Site M) :=
        { incompat := blockConflict33 M, decIncompat := inferInstance,
          refl := blockConflict33_refl M, symm := blockConflict33_symm M,
          w := w, a := fun _ => 1, a_nonneg := fun _ => zero_le_one }
      P.KoteckyPreissCond Finset.univ ∧
      (∀ Λ ⊆ (Finset.univ : Finset (Site M)),
        P.Z Λ ≠ 0 ∧ ∀ γ ∈ Λ, ‖P.Z (Λ.erase γ) / P.Z Λ‖ ≤ Real.exp ((321 / 100000 : ℝ) * Real.exp 1)) := by
    intro P
    have hKP : P.KoteckyPreissCond Finset.univ := by
      intro y _
      calc ∑ y' ∈ P.nbhd y Finset.univ, ‖P.w y'‖ * Real.exp (P.a y')
          ≤ ∑ _y' ∈ P.nbhd y Finset.univ, ((321 / 100000 : ℝ) * Real.exp 1) :=
            Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_right ((hw y').trans hρ) (Real.exp_pos 1).le
        _ = ((P.nbhd y Finset.univ).card : ℝ) * ((321 / 100000 : ℝ) * Real.exp 1) := by
            simp [Finset.sum_const]
        _ ≤ 33 * ((321 / 100000 : ℝ) * Real.exp 1) := by
            have hc : ((P.nbhd y Finset.univ).card : ℝ) ≤ 33 := by
              exact_mod_cast card_blockConflict33_le_33 M y
            exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ ≤ 1 := by linarith
    refine ⟨hKP, fun Λ hΛ => ?_⟩
    obtain ⟨hZ, hrat⟩ := P.kotecky_preiss_partition_nonvanishing_and_ratio hKP Λ hΛ
    refine ⟨hZ, fun γ hγ => (hrat γ hγ).trans (Real.exp_le_exp.mpr ?_)⟩
    exact mul_le_mul_of_nonneg_right ((hw γ).trans hρ) (Real.exp_pos 1).le
  constructor
  · intro β hβ w hw
    have hact := (su3_block_peierls_8d_explicit_at_half M (by linarith) ∅).2.2 hβ
    exact hbuild _ hact.le w hw
  · intro β hβ w hw
    have hact := (su3_block_peierls_8d_explicit_at_one M (by linarith) ∅).2.2 hβ
    exact hbuild _ hact.le w hw

/-- **Theorem 4E (INTEGRATION WITH FOUNDATIONAL BALABAN LEMMA #3 `SU3BalabanMultiStepInduct`):**
Wires the sharpened 8D axial Peierls threshold (`β ≥ 207` at `δ = 1`, `ρ_LF < 321/100000`) and
`33`-block conflict geometry (`blockConflict33Geometry`) directly into
`SU3BalabanMultiStepInduct.balaban_multistep_polymer_stability`, certifying `k`-step Banach-space
polymer invariance and uniform-in-volume KP non-vanishing across EVERY scale `j ≤ k` and EVERY `M ≥ 1`! -/
theorem su3_sharp_peierls_wires_multistep_stability
    (R : BalabanReblockOp blockConflict33Geometry)
    (β₀ : ℝ) (K₀ : UniformPolymerActivity blockConflict33Geometry)
    (k : ℕ)
    (hRho : 321 / 100000 ≤ R.rhoStar)
    (hInit : balabanPolymerNorm blockConflict33Geometry K₀ ≤ 321 / 100000)
    (hSource : ∀ j < k, R.eps (rgBeta R β₀ K₀ j) ≤ (1 - R.gamma) * R.rhoStar) :
    (∀ j ≤ k, balabanPolymerNorm blockConflict33Geometry (rgPolymer R β₀ K₀ j) ≤ R.rhoStar) ∧
    (∀ j ≤ k, ∀ M : ℕ+, (polymerModelAt blockConflict33Geometry M (rgPolymer R β₀ K₀ j)).KoteckyPreissCond Finset.univ) ∧
    (∀ β ≥ 207, blockLargeFieldActivityAxial floor8D_inv12 (1 / 12) β 1 < 321 / 100000) ∧
    (321 / 100000 : ℝ) < kappaKP blockConflict33Geometry := by
  have hstab := balaban_multistep_polymer_stability R β₀ K₀ k (hInit.trans hRho) hSource
  refine ⟨fun j hj => (hstab j hj).1, fun j hj M => ((hstab j hj).2.2 M).1, fun β hβ => ?_,
    catalan_fp_radius_lt_kappaKP33⟩
  exact (su3_block_peierls_8d_explicit_at_one (1 : ℕ+) (by linarith) ∅).2.2 hβ

/-! ## 5. Six Broken-Model Negative Controls (`neg_ctrl_01`..`neg_ctrl_06`) -/

/-- **Negative Control 1 (Old 18D Box Cover Fails at `β = 431` Where Our 8D Axial Cover Succeeds `< 321/100000`):**
At `β = 431, δ = 1/2`, Paper `#380/#382`'s 18D box activity `blockLargeFieldActivity (1/8) 431 (1/2) > 1`
(violates exponential decay completely!), whereas our 8D axial activity is `< 321/100000 < exp(-1)`! -/
theorem neg_ctrl_01_18d_box_fails_at_8d_threshold :
    1 < blockLargeFieldActivity (1 / 8) 431 (1 / 2) ∧
    blockLargeFieldActivityAxial floor8D_inv18 (1 / 18) 431 (1 / 2) < 321 / 100000 := by
  constructor
  · have hceil : Nat.ceil (9 / (1 / 8 : ℝ)) = 72 := by
      rw [show (9 / (1 / 8 : ℝ)) = ((72 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
    have hfloor : haarBallFloor (1 / 8) = ((72 : ℝ) ^ 18)⁻¹ := by
      unfold haarBallFloor; rw [hceil]; norm_num
    have hpf : peierlsFactor (1 / 8) 431 (1 / 2) = (72 : ℝ) ^ 72 * Real.exp (-(431 / 4 : ℝ)) := by
      unfold peierlsFactor
      rw [hfloor, zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, inv_pow, inv_inv, ← pow_mul]
      congr 2; ring
    have hact : blockLargeFieldActivity (1 / 8) 431 (1 / 2) =
        96 * (72 : ℝ) ^ 12 * Real.exp (-(431 / 24 : ℝ)) := by
      unfold blockLargeFieldActivity
      rw [hpf, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
      have h72r : ((72 : ℝ) ^ 72) ^ ((1 : ℝ) / 6) = (72 : ℝ) ^ 12 := by
        rw [← Real.rpow_natCast (72 : ℝ) 72, ← Real.rpow_mul (by norm_num),
          show ((72 : ℕ) : ℝ) * ((1 : ℝ) / 6) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h72r, mul_assoc]; congr 2; ring
    rw [hact]
    -- `exp(431/24) < exp(18) < 3^18 = 387420489 < 96 * 72^12`!
    have he1 : Real.exp 1 < 3 := by
      have h := Real.exp_bound (x := (1 : ℝ)) (n := 6) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        Nat.cast_mul, pow_zero, pow_one, zero_add] at h
      have := (abs_le.mp h).2; norm_num at this ⊢; linarith
    have he18 : Real.exp (431 / 24 : ℝ) < (3 : ℝ) ^ 18 := by
      calc Real.exp (431 / 24 : ℝ) ≤ Real.exp 18 := Real.exp_le_exp.mpr (by norm_num)
        _ = (Real.exp 1) ^ 18 := by rw [← Real.exp_nat_mul]; norm_num
        _ < (3 : ℝ) ^ 18 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)
    have hbig : (3 : ℝ) ^ 18 < 96 * (72 : ℝ) ^ 12 := by norm_num
    rw [Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos _)]
    exact he18.trans hbig
  · exact (su3_block_peierls_8d_explicit_at_half (1 : ℕ+) (by norm_num) ∅).2.2 (by norm_num)

/-- **Negative Control 2 (`λ_min(H_BFS) < 26/100 < 1/3`, Proving `1/4` Is Tight):**
Explicit nonzero integer vector `v₀ ∈ ℝ¹⁷` satisfying
  `∑ p, (d₁ v₀)_p² = 2604 < (26/100) * 10032 = (26/100) * ∑ i, (v₀ i)²`! -/
theorem neg_ctrl_02_h_bfs_fails_above_26_100 :
    ∃ v : Fin 17 → ℝ,
      0 < ∑ i : Fin 17, (v i) ^ 2 ∧
      ∑ p : Fin 24, (∑ i : Fin 17, (q4D1BFS p i : ℝ) * v i) ^ 2 <
        (26 / 100 : ℝ) * ∑ i : Fin 17, (v i) ^ 2 := by
  let vZ : Fin 17 → ℤ := ![1, -1, 7, -7, 14, 11, 19, -15, -11, -19, -32, -12, -12, -47, -39, -16, -57]
  have hnormZ : ∑ i : Fin 17, (vZ i) ^ 2 = 10032 := by decide
  have hquadZ : ∑ p : Fin 24, (∑ i : Fin 17, q4D1BFS p i * vZ i) ^ 2 = 2604 := by decide
  refine ⟨fun i => (vZ i : ℝ), ?_, ?_⟩
  · have h : (∑ i : Fin 17, (vZ i : ℝ) ^ 2) = 10032 := by exact_mod_cast hnormZ
    linarith
  · have h1 : (∑ i : Fin 17, (vZ i : ℝ) ^ 2) = 10032 := by exact_mod_cast hnormZ
    have h2 : (∑ p : Fin 24, (∑ i : Fin 17, (q4D1BFS p i : ℝ) * (vZ i : ℝ)) ^ 2) = 2604 := by
      exact_mod_cast hquadZ
    linarith

/-- Explicit non-identity element `diag(1, -1, -1) ∈ SU(3)` for Negative Control 3. -/
private def su3DiagNeg : G3 :=
  let A_mat : M3 := mkM3 1 0 0 0 (-1) 0 0 0 (-1)
  have hA_u : A_mat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change A_mat * star A_mat = 1
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [A_mat, mkM3, Matrix.star_apply]
  have hA_det : A_mat.det = 1 := by
    rw [Matrix.det_fin_three]; dsimp [A_mat, mkM3]; norm_num
  ⟨⟨A_mat, hA_u⟩, hA_det⟩

private lemma su3DiagNeg_ne_one : su3Mat su3DiagNeg ≠ 1 := by
  intro h1
  have h11 := congrFun (congrFun h1 1) 1
  change (-1 : ℂ) = 1 at h11
  norm_num at h11

private lemma neg_ctrl_03_aux (M : ℕ+) (y : Site M) (g : G3) (hne1 : su3Mat g ≠ 1) :
    ∃ U : Configuration su3GaugeGroup (evenSide M),
      blockInteriorEnergy M y U = 0 ∧
      0 < ∑ e : LocalIntLoopEdge, ‖su3Mat (U (blockFineSite M y e.1.1, e.1.2)) - 1‖ ^ 2 := by
  let x0 : Site (evenSide M) := blockFineSite M y (mkOff4 0 0 0 1)
  let Ω : Site (evenSide M) → G3 := fun x => if x = x0 then g else 1
  refine ⟨WilsonPolymer.gaugeAct Ω (fun _ => 1), ?_, ?_⟩
  · unfold blockInteriorEnergy
    apply Finset.sum_eq_zero; intro q _
    unfold plaqDefect
    rw [WilsonPolymer.plaquette_gauge_covariant]
    have h1 : plaquette (fun _ : Site (evenSide M) × Axis => (1 : G3))
        (blockFineSite M y q.1) q.2.val.1 q.2.val.2 = 1 := by
      unfold plaquette; simp only [inv_one, mul_one]
    rw [h1, mul_one, mul_inv_cancel, normalizedTrace_one, sub_self]
  · have hpos_term : 0 < ‖su3Mat (WilsonPolymer.gaugeAct Ω (fun _ => 1)
        (blockFineSite M y (mkOff4 0 0 0 1), (2 : Axis))) - 1‖ ^ 2 := by
      have hstep : x0 + Pi.single (2 : Axis) 1 = blockFineSite M y (mkOff4 0 0 1 1) := by
        have h := blockFineSite_step_zero M y (mkOff4 0 0 0 1) 2 (by decide)
        have hupd : Function.update (mkOff4 0 0 0 1) 2 1 = mkOff4 0 0 1 1 := by
          funext ν; fin_cases ν <;> rfl
        rwa [hupd] at h
      have hne : blockFineSite M y (mkOff4 0 0 1 1) ≠ x0 := by
        intro heq
        have hoff := congrArg (fineSiteOffset M) heq
        simp only [x0, fineSiteOffset_blockFineSite] at hoff
        have h2 := congrFun hoff 2
        exact absurd h2 (by decide)
      have hval : WilsonPolymer.gaugeAct Ω (fun _ => 1) (x0, (2 : Axis)) = g := by
        dsimp only [WilsonPolymer.gaugeAct, Ω]
        rw [if_pos rfl, hstep, if_neg hne, mul_one, inv_one, mul_one]
      change 0 < ‖su3Mat (WilsonPolymer.gaugeAct Ω (fun _ => 1) (x0, (2 : Axis))) - 1‖ ^ 2
      rw [hval]
      exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne1))
    have hsum_pos : ∀ (f : LocalIntLoopEdge → ℝ) (e0 : LocalIntLoopEdge),
        (∀ e, 0 ≤ f e) → 0 < f e0 → 0 < ∑ e : LocalIntLoopEdge, f e := by
      intro f e0 hnn h0
      exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun e _ => hnn e) (Finset.mem_univ e0))
    exact hsum_pos (fun e => ‖su3Mat (WilsonPolymer.gaugeAct Ω (fun _ => 1)
        (blockFineSite M y e.1.1, e.1.2)) - 1‖ ^ 2)
      ⟨(mkOff4 0 0 0 1, 2), by decide⟩ (fun _ => sq_nonneg _) hpos_term

/-- **Negative Control 3 (Unfixed Spanning Tree Produces a Zero Mode with `blockInteriorEnergy = 0`):**
Dropping the spanning-tree gauge-fixing hypothesis `hTree`, a pure gauge configuration `Ω` on block `y`
has strictly positive interior chord norm `∑_{17} ‖U_e - 1‖² > 0` yet `blockInteriorEnergy M y U = 0`! -/
theorem neg_ctrl_03_unfixed_tree_has_zero_mode (M : ℕ+) (y : Site M) :
    ∃ U : Configuration su3GaugeGroup (evenSide M),
      blockInteriorEnergy M y U = 0 ∧
      0 < ∑ e : LocalIntLoopEdge, ‖su3Mat (U (blockFineSite M y e.1.1, e.1.2)) - 1‖ ^ 2 :=
  neg_ctrl_03_aux M y su3DiagNeg su3DiagNeg_ne_one

/-- **Negative Control 4 (`U(3)` 9th Central Phase Lies Outside the 8D `SU(3)` Factorization):**
The unitary matrix `diag(i, 1, 1) ∈ U(3) \ SU(3)` has `det = i ≠ 1`, so it CANNOT be written as
`su3FactorA s d t₁ t₂ * su3FactorB c φ bt gt` for any 8 angles (proving `dim = 8` / `det = 1` is exact!). -/
theorem neg_ctrl_04_u3_central_phase_outside_su3 :
    ∃ M : M3,
      M ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
      ∀ (s d t₁ t₂ c φ bt gt : ℝ),
        su3Mat (su3FactorA s d t₁ t₂ * su3FactorB c φ bt gt) ≠ M := by
  let M : M3 := mkM3 Complex.I 0 0 0 1 0 0 0 1
  have hU : M ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [M, mkM3, Matrix.star_apply]
  refine ⟨M, hU, fun s d t₁ t₂ c φ bt gt heq => ?_⟩
  have hdet1 : (su3Mat (su3FactorA s d t₁ t₂ * su3FactorB c φ bt gt)).det = 1 :=
    (su3FactorA s d t₁ t₂ * su3FactorB c φ bt gt).prop
  have hdetM : M.det = Complex.I := by
    rw [Matrix.det_fin_three]; dsimp [M, mkM3]; ring
  rw [heq, hdetM] at hdet1
  have him := congrArg Complex.im hdet1
  norm_num at him

/-- **Negative Control 5 (Antipodal Face Neighbors Fail `n33Conflict` & 6 Cliques of Size `≤ 5` Undercount `33`):** -/
theorem neg_ctrl_05_antipodal_and_6clique_fail_n33 :
    n33Conflict (1, 0, 0, 0) (-1, 0, 0, 0) = false ∧
    (6 * 5 < n33Offsets.length) := by
  decide

/-- **Negative Control 6 (Oversized Radius `ε = 1/4` at `δ = 1/2` Breaks the Axial Peierls Margin):**
At `δ = 1/2, ε = 1/4`, `δ - (509 / 48) * ε² = -125 / 768 < 0`, so `peierlsFactorAxial` diverges as `β → ∞`! -/
theorem neg_ctrl_06_oversized_eps_breaks_axial_margin :
    (1 / 2 : ℝ) - (509 / 48 : ℝ) * (1 / 4 : ℝ) ^ 2 < 0 ∧
    ∀ {c : ℝ}, 0 < c → c ≤ 1 → ∀ β > 0, 1 < peierlsFactorAxial c (1 / 4) β (1 / 2) := by
  refine ⟨by norm_num, fun {c} hc hc1 β hβ => ?_⟩
  unfold peierlsFactorAxial
  have h1 : 1 ≤ c ^ (-(49 : ℝ) / 16) := by
    rw [show (-(49 : ℝ) / 16) = -((49 : ℝ) / 16) by ring, Real.rpow_neg hc.le,
      one_le_inv₀ (Real.rpow_pos_of_pos hc _)]
    exact Real.rpow_le_one hc.le hc1 (by norm_num)
  have h2 : 1 < Real.exp (-β * ((1 / 2 : ℝ) - (509 / 48 : ℝ) * (1 / 4 : ℝ) ^ 2)) :=
    Real.one_lt_exp_iff.mpr (by nlinarith)
  nlinarith

/-! ## 6. Mandatory `#print axioms` Audit (All Key Theorems & Negative Controls) -/

#print axioms su3_two_factor_surjective
#print axioms su3FactorA_frob_sq_le
#print axioms su3FactorB_frob_sq_le
#print axioms su3Haar_frobBall_ge_of_8d_grid
#print axioms su3Haar_frobBall_ge_8d
#print axioms sum_blockPlaqDynCount_sq
#print axioms su3_wilson_partition_lower_bound_axial
#print axioms su3_4d_large_field_peierls_axial
#print axioms su3_4d_large_field_peierls_mixed_axial
#print axioms su3_4d_block_large_field_peierls_axial
#print axioms su3_block_peierls_8d_explicit_at_half
#print axioms su3_block_peierls_8d_explicit_at_one
#print axioms su3_block_peierls_exact_lie_volume_bridge
#print axioms q4HBFS_exact_inv48_and_proj
#print axioms q4HBFS_tree_gauge_invariance_det_82944
#print axioms symm_diag_dom_quad_ge
#print axioms q4HBFS_spectral_gap_gt_quarter
#print axioms q4HBFS_matrix_spectral_gap_gt_quarter
#print axioms su3_block_interior_sharp_nonlinear_gap
#print axioms su3_33_block_9_clique_cover
#print axioms card_blockConflict33_le_33
#print axioms su3_fp9_strictly_dominates_kp_all_sizes
#print axioms su3_block_large_field_kp_explicit_431_and_207
#print axioms su3_sharp_peierls_wires_multistep_stability
#print axioms neg_ctrl_01_18d_box_fails_at_8d_threshold
#print axioms neg_ctrl_02_h_bfs_fails_above_26_100
#print axioms neg_ctrl_03_unfixed_tree_has_zero_mode
#print axioms neg_ctrl_04_u3_central_phase_outside_su3
#print axioms neg_ctrl_05_antipodal_and_6clique_fail_n33
#print axioms neg_ctrl_06_oversized_eps_breaks_axial_margin

end
end YangMills.SU3BalabanSharp
